// Gates G-accept, G-standard, G-opcost and G-chain (HARNESS-CHANGES task 7). Acceptance: every gate
// has an invalid fixture that fails at that gate and at no other. The fixtures are the entries of
// fixtures/gates (written by build.mjs); EXPECTED.json says where each must fail. The G-reject
// fixtures of the same directory are run by tamper.test.ts.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { loadEntry, validatePlan, type LoadedEntry } from './entry.js';
import { chainCases, firstFailure, gateAccept, gateOpcost, gateStandard, GATE_ORDER, outputShapeFindings, perRunGates, type ChainReport, type EvaluatedRun, type GateReport } from './gates.js';
import { evaluateEntry } from './pipeline.js';
import { buildRun, runPlan } from './run.js';
import { loadPublicSet } from './statements.js';
import { bytesToHex, hexToBytes, loadBenchmark, type EncodeResponse, type OutputJson, type StarkVector } from './types.js';
import { loadVector } from './vectors.js';

const b = loadBenchmark();
const sandbox = { limits: b.limits.encoder };
const F = (p: string) => fileURLToPath(new URL(`./fixtures/${p}`, import.meta.url));
interface Expected { entries: { id: string; gate: string | null; match: string | null; why: string; vectors: string[]; package?: string }[] }
const expected = JSON.parse(readFileSync(F('gates/EXPECTED.json'), 'utf8')) as Expected;
const vector = (name: string): StarkVector => loadVector(F(`layout-a/vectors/${name}.json`));
const statementsOf = (id: string) => expected.entries.find((e) => e.id === id)!.vectors.map(vector);

// ---- every fixture fails at its gate, and at that gate only ----

for (const e of expected.entries.filter((x) => x.gate !== null && x.gate !== 'reject')) {
  test(`fixture ${e.id} fails at G-${e.gate} and at no other gate (${e.why})`, async () => {
    const entry = loadEntry(F(`gates/${e.id}`), b, { requireBoardDir: false });
    const r = await evaluateEntry(entry, b, statementsOf(e.id), { sandbox, threads: 2, fullRuns: 2, stopBefore: 'reject' });
    assert.equal(r.failure?.gate, e.gate);
    // the gates that ran: accept, standard and opcost always, chain only when those three passed
    for (const rep of r.reports) assert.equal(rep.passed, rep.gate !== e.gate, `G-${rep.gate}: ${JSON.stringify(rep.findings[0])}`);
    assert.deepEqual(r.reports.map((x) => x.gate), e.gate === 'chain' ? ['accept', 'standard', 'opcost', 'chain'] : ['accept', 'standard', 'opcost']);
    const findings = r.failure!.findings;
    assert.ok(findings.some((f) => new RegExp(e.match!).test(f.detail)), `no finding matches /${e.match}/: ${findings.map((f) => f.detail).join(' | ')}`);
    assert.ok(findings.every((f) => f.gate === e.gate));
  });
}

test('the fixture list covers what task 7 names', () => {
  const ids = expected.entries.map((e) => e.id);
  for (const id of ['standard-unlocking-over-10000', 'standard-tx-over-100000', 'standard-p2sh20-locking', 'standard-fee-below-1-sat-per-byte', 'opcost-over-budget', 'chain-removable-input', 'chain-independent-second-tx', 'accept-false-script']) assert.ok(ids.includes(id), id);
  for (const gate of ['accept', 'standard', 'opcost', 'chain', 'reject']) assert.ok(expected.entries.some((e) => e.gate === gate), `no fixture for G-${gate}`);
});

test('a plan whose second transaction does not depend on the first: tampers that pass both transactions', async () => {
  const entry = loadEntry(F('gates/chain-independent-second-tx'), b, { requireBoardDir: false });
  const r = await evaluateEntry(entry, b, statementsOf('chain-independent-second-tx'), { sandbox, threads: 1, stopBefore: 'reject' });
  const chain = r.failure as ChainReport;
  assert.equal(chain.gate, 'chain');
  assert.equal(chain.mixing, 'done');
  // transaction 0 of the other run, and the other run's unlocking of its input, are accepted to the end
  assert.equal(chain.byFamily['chain:mix-transaction']!.accepted, 2);
  assert.equal(chain.byFamily['chain:mix-unlocking']!.accepted, 2);
  // an input of transaction 1 can go, too: the coin of transaction 0 is not needed
  assert.ok(chain.byFamily['chain:drop-input']!.accepted > 0);
});

// ---- a small in-memory entry, for the rules of one gate at a time ----

function synthetic(code: Record<string, string>, funding: { code: string; wrap: string; valueSats: number }[], txs: unknown[]): LoadedEntry {
  const items = Object.entries(code).map(([name, hex]) => ({ name, file: `code/${name}.hex`, sha256: createHash('sha256').update(hexToBytes(hex)).digest('hex') }));
  const plan = validatePlan({ schema: 'stark-plan-v1', id: 'synthetic', board: 'private-spend.fixed-proof.bch-2026.128', set: 'Z128+cap=5', licence: 'MIT', code: items, funding, txs }, b);
  return {
    dir: '/nonexistent', plan, claims: { schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: [], deploymentPremises: [] },
    code: new Map(Object.entries(code).map(([name, hex]) => [name, hexToBytes(hex)])), codeHashes: items.map((c) => c.sha256).sort(), planSha256: '', files: [], totalBytes: 0,
  };
}
const P2PKH: OutputJson[] = [{ lockingBytecode: '76a914' + '11'.repeat(20) + '88ac', valueSatoshis: '1000' }];
const ONE = [{ inputs: [{ from: 'funding:0' }], verdict: true }];
const evaluated = (entry: LoadedEntry, encoded: EncodeResponse, outputs = P2PKH, name = 'run'): EvaluatedRun => ({ name, ...runPlan(entry, b, outputs, encoded) });
const gates = (run: EvaluatedRun) => Object.fromEntries(perRunGates([run]).map((r) => [r.gate, r.findings.map((f) => f.detail)])) as Record<'accept' | 'standard' | 'opcost', string[]>;

test('a clean run has no finding in any of the three per-run gates', () => {
  const run = evaluated(synthetic({ T: '51' }, [{ code: 'T', wrap: 'p2sh32', valueSats: 3000 }], ONE), { txs: [{ unlockings: ['0151'] }] });
  assert.equal(run.result.accepted, true);
  assert.deepEqual(gates(run), { accept: [], standard: [], opcost: [] });
  assert.equal(firstFailure(perRunGates([run])), null);
});

test('one cause, one gate: a regime VM rejection goes to the gate that owns the cause', () => {
  // over the unlocking limit: both regime VMs reject the input, the limit-free VM accepts it -> G-standard only
  const long = evaluated(synthetic({ D: '7551' }, [{ code: 'D', wrap: 'p2s', valueSats: 30000 }], ONE), { txs: [{ unlockings: ['4d1127' + 'aa'.repeat(10001)] }] });
  assert.equal(long.result.txs[0]!.inputs[0]!.consensus.accepted, false);
  const g1 = gates(long);
  assert.deepEqual([g1.accept.length, g1.standard.length, g1.opcost.length], [0, 1, 0]);
  assert.match(g1.standard[0]!, /unlocking of 10004 B; the limit is 10000 B/);

  // over the op-cost budget -> G-opcost only. The reported figure is where the VM stopped.
  const big = '4c64' + '11'.repeat(100) + '76957695';
  const costly = evaluated(synthetic({ M: big }, [{ code: 'M', wrap: 'p2s', valueSats: 3000 }], ONE), { txs: [{ unlockings: [''] }] });
  const g2 = gates(costly);
  assert.deepEqual([g2.accept.length, g2.standard.length, g2.opcost.length], [0, 0, 1]);
  assert.ok(costly.result.txs[0]!.inputs[0]!.opCost > costly.result.txs[0]!.inputs[0]!.budget);

  // a script that says no -> G-accept only, with the script's own error
  const no = evaluated(synthetic({ F: '00' }, [{ code: 'F', wrap: 'p2s', valueSats: 3000 }], ONE), { txs: [{ unlockings: [''] }] });
  const g3 = gates(no);
  assert.deepEqual([g3.accept.length, g3.standard.length, g3.opcost.length], [1, 0, 0]);
  assert.match(g3.accept[0]!, /the script rejects/);
});

test('a limit that no other gate owns stays with G-accept', () => {
  // <100 bytes> and seven OP_DUP OP_CAT: a 12,800 B stack item. Over the 10,000 B item limit of the regime,
  // within the op-cost budget, push-only, small. The limit-free VM accepts it.
  const entry = synthetic({ C: '4c64' + '11'.repeat(100) + '767e'.repeat(7) }, [{ code: 'C', wrap: 'p2s', valueSats: 3000 }], ONE);
  const run = evaluated(entry, { txs: [{ unlockings: [''] }] });
  assert.equal(run.result.accepted, false);
  const g = gates(run);
  assert.deepEqual([g.accept.length, g.standard.length, g.opcost.length], [1, 0, 0]);
  assert.match(g.accept[0]!, /rejected by the regime's VM though the script passes without limits, and no G-standard or G-opcost rule explains it/);
  assert.equal(firstFailure(perRunGates([run]))!.gate, 'accept');
});

test('a failed input is not excused by a finding of another gate on another input', () => {
  // input 0: 10,004 B unlocking (G-standard). Input 1: a script that says no (G-accept).
  const entry = synthetic({ D: '7551', F: '00' }, [{ code: 'D', wrap: 'p2s', valueSats: 30000 }, { code: 'F', wrap: 'p2s', valueSats: 3000 }], [{ inputs: [{ from: 'funding:0' }, { from: 'funding:1' }], verdict: true }]);
  const run = evaluated(entry, { txs: [{ unlockings: ['4d1127' + 'aa'.repeat(10001), ''] }] });
  const reports = perRunGates([run]);
  const accept = reports.find((r) => r.gate === 'accept')!.findings;
  assert.deepEqual(accept.map((f) => f.input), [1]);
  assert.deepEqual(reports.find((r) => r.gate === 'standard')!.findings.map((f) => f.input), [0]);
  assert.equal(firstFailure(reports)!.gate, 'accept');
});

test('a rule that only G-standard enforces explains no rejection', () => {
  // the 12,800 B stack item again, now with a fee below 1 sat/B: the low fee is G-standard's, and it does
  // not make the VM reject anything, so the rejection stays with G-accept
  const entry = synthetic({ C: '4c64' + '11'.repeat(100) + '767e'.repeat(7) }, [{ code: 'C', wrap: 'p2s', valueSats: 1010 }], ONE);
  const g = gates(evaluated(entry, { txs: [{ unlockings: [''] }] }));
  assert.deepEqual([g.accept.length, g.standard.length, g.opcost.length], [1, 1, 0]);
  assert.match(g.standard[0]!, /fee 10 sat/);
  // outputs larger than inputs: no valid transaction at all. G-standard reports the fee, G-accept the failed check.
  const short = gates(evaluated(synthetic({ T: '51' }, [{ code: 'T', wrap: 'p2s', valueSats: 500 }], ONE), { txs: [{ unlockings: [''] }] }));
  assert.match(short.standard[0]!, /fee -500 sat/);
  assert.match(short.accept[0]!, /whole-transaction verification failed/);
  // a P2SH20 locking and a script that says no on the same input: both are reported
  const h = synthetic({ H: 'a914' + '22'.repeat(20) + '87' }, [{ code: 'H', wrap: 'p2s', valueSats: 3000 }], ONE);
  const both = gates(evaluated(h, { txs: [{ unlockings: ['0151'] }] }));
  assert.deepEqual([both.accept.length, both.standard.length], [1, 1]);
});

test('G-standard: a non-push unlocking, a P2SH20 output and a long bare output of a transaction the entry builds', () => {
  const t = synthetic({ T: '51', H: 'a914' + '22'.repeat(20) + '87', L: '51' + '61'.repeat(201) },
    [{ code: 'T', wrap: 'p2s', valueSats: 30000 }, { code: 'T', wrap: 'p2s', valueSats: 3000 }],
    [{ inputs: [{ from: 'funding:0' }] }, { inputs: [{ from: 'funding:1' }], verdict: true }]);
  const mid: OutputJson[] = [{ lockingBytecode: 'a914' + '22'.repeat(20) + '87', valueSatoshis: '1000' }, { lockingBytecode: '51' + '61'.repeat(201), valueSatoshis: '2000' }, { lockingBytecode: '51', valueSatoshis: '473' }];
  const run = evaluated(t, { txs: [{ unlockings: [''], outputs: mid }, { unlockings: [''] }] });
  const details = gateStandard(run).map((f) => f.detail);
  assert.equal(details.length, 3);
  assert.match(details[0]!, /transaction 0 output 0 is a P2SH20 locking/);
  assert.match(details[1]!, /transaction 0 output 1 is a bare script of 202 B/);
  assert.match(details[2]!, /transaction 0 output 2: 473 sat is dust; the threshold is 474 sat/);

  const ops = evaluated(synthetic({ D: '7551' }, [{ code: 'D', wrap: 'p2s', valueSats: 3000 }], ONE), { txs: [{ unlockings: ['517675' + '51'] }] });
  assert.ok(gateStandard(ops).some((f) => /not push-only/.test(f.detail)));
  // every VM refuses it, the limit-free one too, but the cause is the unlocking's bytes, which G-standard
  // owns (one cause, one gate): G-accept has no finding of its own
  assert.equal(gateAccept(ops, gateStandard(ops)).length, 0);
  // without G-standard's finding the rejection would be G-accept's (nothing explains it)
  assert.equal(gateAccept(ops, []).length, 1);
});

test('G-standard: the fee is measured per transaction', () => {
  // 85 B transaction paying 1000 sat: 1084 sat in is 84 sat of fee (too little), 1085 is enough
  for (const [value, ok] of [[1084, false], [1085, true]] as const) {
    const run = evaluated(synthetic({ T: '51' }, [{ code: 'T', wrap: 'p2s', valueSats: value }], ONE), { txs: [{ unlockings: [''] }] });
    assert.equal(run.result.txBytes[0], 85);
    assert.equal(gateStandard(run).length === 0, ok, `funding ${value}`);
  }
});

test('G-opcost: the hash-iteration limit is the relay figure', () => {
  // 20 SHA-256 calls is the limit for an empty unlocking: floor((41 + 0) / 2)
  for (const [n, ok] of [[20, true], [21, false]] as const) {
    const run = evaluated(synthetic({ S: '51' + 'a8'.repeat(n) }, [{ code: 'S', wrap: 'p2s', valueSats: 3000 }], ONE), { txs: [{ unlockings: [''] }] });
    assert.equal(gateOpcost(run).length === 0, ok, `${n} iterations`);
    assert.equal(run.result.txs[0]!.inputs[0]!.consensus.accepted, true, 'the consensus limit is higher');
    assert.equal(gateAccept(run, gateOpcost(run)).length, 0);
  }
});

test('gates are reported in a fixed order', () => {
  assert.deepEqual(GATE_ORDER, ['accept', 'standard', 'opcost', 'chain', 'reject', 'security']);
  const rep = (gate: GateReport['gate'], passed: boolean): GateReport => ({ gate, passed, findings: passed ? [] : [{ gate, detail: 'x' }] });
  assert.equal(firstFailure([rep('opcost', false), rep('standard', false), rep('accept', true)])!.gate, 'standard');
  assert.equal(firstFailure([rep('reject', false), rep('chain', false)])!.gate, 'chain');
});

// ---- G-chain: the cases ----

test('chain cases: drop, add, swap and mixing, and what is left out', () => {
  // three inputs: 0 and 1 are the same kind of coin with the same unlocking, 2 has another unlocking
  const entry = synthetic({ T: '51', D: '7551' }, [{ code: 'T', wrap: 'p2s', valueSats: 5000 }, { code: 'T', wrap: 'p2s', valueSats: 6000 }, { code: 'D', wrap: 'p2s', valueSats: 7000 }],
    [{ inputs: [{ from: 'funding:0' }, { from: 'funding:1' }, { from: 'funding:2' }], verdict: true }]);
  const a = buildRun(entry, b, P2PKH, { txs: [{ unlockings: ['', '', '52'] }] });
  const c = buildRun(entry, b, P2PKH, { txs: [{ unlockings: ['', '', '53'] }] });
  const ids = chainCases([a, c], 2).filter((x) => x.id.startsWith('r0/')).map((x) => x.id.replace('r0/chain/', ''));
  assert.deepEqual(ids, [
    'drop-input/t0.i0', 'drop-input/t0.i1', 'drop-input/t0.i2',
    'add-input/t0.harness-coin-last', 'add-input/t0.harness-coin-first', 'add-input/t0.copy-of-i0', 'add-input/t0.copy-of-i1', 'add-input/t0.copy-of-i2',
    // a coin of the harness in the place of each input's own
    'foreign-coin/t0.i0', 'foreign-coin/t0.i1', 'foreign-coin/t0.i2',
    // inputs 0 and 1: same unlocking, same locking: swapping them moves nothing but the value. Left out.
    'swap-inputs/t0.i0.i2', 'swap-unlockings/t0.i0.i2', 'swap-inputs/t0.i1.i2', 'swap-unlockings/t0.i1.i2',
    // only input 2 differs between the runs
    'mix-unlocking/t0.i2.from-r1',
  ]);
  // beyond the full runs: neighbouring pairs, copies of the first and the last input
  const light = chainCases([a, c], 0).filter((x) => x.id.startsWith('r0/')).map((x) => x.id.replace('r0/chain/', ''));
  assert.deepEqual(light.filter((x) => /^(swap|add)/.test(x)), ['add-input/t0.harness-coin-last', 'add-input/t0.harness-coin-first', 'add-input/t0.copy-of-i0', 'add-input/t0.copy-of-i2', 'swap-inputs/t0.i1.i2', 'swap-unlockings/t0.i1.i2']);
  assert.deepEqual(light.filter((x) => x.startsWith('foreign')), ['foreign-coin/t0.i0', 'foreign-coin/t0.i2']);
  // one run: no mixing; one input: nothing to drop or swap, and no foreign coin (no input of the entry would be left)
  const single = synthetic({ T: '51' }, [{ code: 'T', wrap: 'p2s', valueSats: 5000 }], ONE);
  assert.deepEqual(chainCases([buildRun(single, b, P2PKH, { txs: [{ unlockings: [''] }] })], 2).map((x) => x.family), ['chain:add-input', 'chain:add-input', 'chain:add-input']);
});

test('only token commitments and values may differ between runs (RULES §3)', () => {
  const entry = synthetic({ T: '51', U: '5151' + '75' }, [{ code: 'T', wrap: 'p2s', valueSats: 5000 }, { code: 'T', wrap: 'p2s', valueSats: 5000 }],
    [{ inputs: [{ from: 'funding:0' }] }, { inputs: [{ from: 'tx:0:0' }, { from: 'funding:1' }], verdict: true }]);
  const run = (locking: string, value: string, extra = false) => buildRun(entry, b, P2PKH, { txs: [{ unlockings: [''], outputs: [{ lockingBytecode: locking, valueSatoshis: value }, ...(extra ? [{ lockingBytecode: locking, valueSatoshis: value }] : [])] }, { unlockings: ['', ''] }] });
  const named = (...runs: ReturnType<typeof run>[]) => runs.map((built, i) => ({ name: `run${i}`, built }));
  assert.deepEqual(outputShapeFindings(named(run('51', '1000'), run('51', '1200'))), []);
  const other = outputShapeFindings(named(run('51', '1000'), run(bytesToHex(hexToBytes('515175')), '1000')));
  assert.equal(other.length, 1);
  assert.match(other[0]!.detail, /transaction 0 output 0 has another locking or token category than in run run0/);
  assert.match(outputShapeFindings(named(run('51', '1000'), run('51', '1000', true)))[0]!.detail, /has 2 output\(s\) in this run and 1 in run run0/);
});

// ---- the baseline entry: layout a' in one transaction, ROOT of T0 ----

const BASELINE = fileURLToPath(new URL('../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const pub = loadPublicSet(b, 'Z128+cap=5');

test('the baseline passes G-accept, G-standard, G-opcost and G-chain on the four output profiles', async () => {
  const entry = loadEntry(BASELINE, b);
  // public statements 0 to 3: one payment, two payments, payment plus P2SH32, payment plus a token output
  const four = pub.vectors.slice(0, 4);
  const r = await evaluateEntry(entry, b, four, { sandbox, threads: 4, fullRuns: 1, stopBefore: 'reject' });
  assert.equal(r.failure, null, JSON.stringify(r.failure?.findings.slice(0, 3)));
  assert.deepEqual(r.reports.map((x) => [x.gate, x.passed]), [['accept', true], ['standard', true], ['opcost', true], ['chain', true]]);
  // measured sizes: the transaction grows with the statement's outputs, not with the proof
  assert.deepEqual(r.runs.map((x) => x.result.txBytes[0]), [98_690, 98_724, 98_734, 98_770]);
  // the largest run: profile 3, whose funding output 0 also carries the token (46 B)
  assert.equal(r.score, 98_770 + 12 * 127 + 46);
  const chain = r.reports[3] as ChainReport;
  assert.equal(chain.mixing, 'done');
  // run 0 in full: 12 drops, 14 adds, 66 pairs (11 of them with the larger coin: unlockings swapped too), 12 mixes.
  // runs 1 to 3: 12 drops, 4 adds, 11 neighbouring pairs (1 with the larger coin), 12 mixes.
  assert.deepEqual(['chain:drop-input', 'chain:add-input', 'chain:swap-inputs', 'chain:swap-unlockings', 'chain:mix-unlocking'].map((f) => chain.byFamily[f]!.cases), [48, 14 + 3 * 4, 66 + 3 * 11, 11 + 3, 48]);
  // a foreign coin at every input of run 0, at the first and the last input of runs 1 to 3: the last code
  // blob requires every input's locking to be R, so every other input rejects
  assert.equal(chain.byFamily['chain:foreign-coin']!.cases, 12 + 3 * 2);
  for (const [family, count] of Object.entries(chain.byFamily)) {
    if (family === 'honest') assert.equal(count.accepted, 4);
    else assert.equal(count.rejected, count.cases, `${family}: every case must be rejected`);
  }
  assert.deepEqual(chain.partialCheckTransactions, []);
});

test('a statement that pays a token needs a funding output that carries it (DEVIATIONS §14)', async () => {
  // Output profile 3 of RULES §2.1 pays a token. Every input of the baseline accepts the statement on
  // both VMs either way. Without a coin that brings the token, the transaction as a whole does not
  // verify: G-accept fails on the token rules, not on Script.
  const entry = loadEntry(BASELINE, b);
  const raw = JSON.parse(readFileSync(`${BASELINE}/plan.json`, 'utf8'));
  delete raw.funding[0].statementTokens;
  const unmarked: LoadedEntry = { ...entry, plan: validatePlan(raw, b) };
  const r = await evaluateEntry(unmarked, b, [pub.vectors[3]!], { sandbox, threads: 1, stopBefore: 'chain' });
  const tx = r.runs[0]!.result.txs[0]!;
  assert.ok(tx.inputs.every((x) => x.standard.accepted && x.consensus.accepted));
  assert.equal(tx.bytes, 98_770);
  assert.equal(r.failure?.gate, 'accept');
  assert.equal(r.failure!.findings.length, 1);
  assert.match(r.failure!.findings[0]!.detail, /whole-transaction verification failed .*token validation/);
  // with the mark of the committed plan the same statement passes
  const marked = await evaluateEntry(entry, b, [pub.vectors[3]!], { sandbox, threads: 1, stopBefore: 'chain' });
  assert.equal(marked.failure, null);
  assert.deepEqual(marked.runs[0]!.result.fundingOutputBytes, [127 + 46, ...Array(11).fill(127)]);
});
