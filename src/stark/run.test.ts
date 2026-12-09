// Plan runner (HARNESS-CHANGES task 6). Acceptance: the port of layout a' on the three committed S7
// vectors gives 12 inputs, 98,690 B of transaction and, per input, the op-cost recorded as
// "BCHN-adjusted" in the verifier repo's results/grade-a.json, with nothing added by hand here.
// The recorded figures are in fixtures/layout-a/expected.json.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { encodeTransaction, hashTransactionUiOrder } from '@bitauth/libauth';
import { loadEntry, validatePlan, type LoadedEntry } from './entry.js';
import { buildRun, evaluateRun, FUNDING_BASE_OUTPOINT, p2sh32, runPlan, wrapCode, zeroPushBytes } from './run.js';
import { encodeChecked, expectEncodings, runEncoder } from './sandbox.js';
import { bytesToHex, hexToBytes, loadBenchmark, StarkFailure, type EncodeResponse, type OutputJson, type StarkVector } from './types.js';
import { loadVector } from './vectors.js';

const b = loadBenchmark();
const F = (p: string) => fileURLToPath(new URL(`./fixtures/layout-a/${p}`, import.meta.url));
interface Expected {
  runs: { entry: string; vector: string; plan: string; defineBytes: number; txs: { bytes: number; inputs: { role: string; unlocking: number; opCost: number; opCostUnpatched: number; budget: number; hashIterations: number }[] }[] }[];
}
const expected = JSON.parse(readFileSync(F('expected.json'), 'utf8')) as Expected;
const sandbox = { limits: b.limits.encoder };

const cache = new Map<string, Promise<{ entry: LoadedEntry; vector: StarkVector; encoded: EncodeResponse }>>();
/** A fixture entry, its vector and the checked encoding of the vector's proof (once per test file). */
function fixture(id: string) {
  let p = cache.get(id);
  if (!p) {
    p = (async () => {
      const exp = expected.runs.find((r) => r.entry === id)!;
      const entry = loadEntry(F(`entries/${id}`), b, { requireBoardDir: false });
      const vector = loadVector(F(`vectors/${exp.vector}.json`));
      const run = await encodeChecked(entry.dir, [{ proofHex: vector.proofHex, publicValues: vector.publicValues, outputs: vector.outputs }], sandbox);
      return { entry, vector, encoded: expectEncodings(run.outcomes)[0]! };
    })();
    cache.set(id, p);
  }
  return p;
}

for (const n of [0, 1, 2]) {
  const id = `layout-a-s7-${n}-1tx`;
  test(`layout a' on S7 vector ${n}: 1 transaction, 12 inputs, 98,690 B, recorded op-cost per input`, async () => {
    const { entry, vector, encoded } = await fixture(id);
    const { built, result } = runPlan(entry, b, vector.outputs, encoded);
    const exp = expected.runs.find((r) => r.entry === id)!;

    assert.equal(result.accepted, true);
    assert.equal(result.txs.length, 1);
    assert.equal(result.inputs, 12);
    assert.deepEqual(result.txBytes, [98_690]);
    const tx = result.txs[0]!;
    assert.equal(tx.wholeStandard, true);
    assert.equal(tx.wholeConsensus, true);
    assert.equal(tx.verdict, true);
    assert.equal(tx.inputs.length, exp.txs[0]!.inputs.length);
    tx.inputs.forEach((x, i) => {
      const e = exp.txs[0]!.inputs[i]!;
      assert.equal(x.standard.accepted && x.consensus.accepted, true, `input ${i}`);
      assert.equal(x.unlockingBytes, e.unlocking, `input ${i} (${e.role}) unlocking bytes`);
      assert.equal(x.opCost, e.opCost, `input ${i} (${e.role}) op-cost against the recorded BCHN-adjusted figure`);
      // relay policy charges 192 per hash iteration, consensus 64: the standard figure is the larger one
      assert.equal(x.standard.opCost - x.consensus.opCost, 128 * x.hashIterations, `input ${i}: standard minus consensus op-cost`);
      assert.equal(x.opCost, x.standard.opCost);
      assert.equal(x.budget, e.budget, `input ${i} budget`);
      assert.equal(x.hashIterations, e.hashIterations, `input ${i} hash iterations`);
      assert.ok(x.opCost <= x.budget && x.hashIterations <= x.hashIterationLimit);
      assert.equal(x.from, `funding:${i}`);
      assert.deepEqual([x.code, x.wrap, x.envelope, x.lockingBytes], ['R', 'p2s', 'p2s', 118]);
    });
    // score accounting (RULES §4): 12 funding outputs of 8 + 1 + 118 B
    assert.deepEqual(result.fundingOutputBytes, Array(12).fill(127));
    assert.equal(result.totalBytes, 98_690 + 12 * 127);
    // "All-zero pushes are reported as dead weight" (RULES §4). Vector 1 has one that is not padding: a PoW
    // witness whose value is 0 (8 zero bytes and the push opcode). See stark/DEVIATIONS.md, observations.
    assert.equal(result.deadWeightBytes, n === 1 ? 9 : 0);
    assert.equal(tx.feeSats, String(1_000_000 + 11 * 2_000 - 900_000));
    // the verdict transaction's outputs are the statement's, and every input spends the funding transaction
    assert.equal(bytesToHex(built.txs[0]!.transaction.outputs[0]!.lockingBytecode), vector.outputs[0]!.lockingBytecode);
    assert.deepEqual(built.funding.txid, hashTransactionUiOrder(encodeTransaction(built.funding.transaction)));
    built.txs[0]!.transaction.inputs.forEach((input, i) => {
      assert.deepEqual(input.outpointTransactionHash, built.funding.txid);
      assert.equal(input.outpointIndex, i);
    });
  });
}

test('the op-cost needs no hand-added OP_DEFINE bytes', async () => {
  // grade-a.json records the op-cost of an unpatched libauth and adds `defineBytes` (the OP_DEFINE bodies
  // an input executes) to get the BCHN-adjusted figure. The bench's patched libauth must report that
  // sum by itself, once (src/harness/define-cost.test.ts guards the patch).
  const exp = expected.runs.find((r) => r.entry === 'layout-a-s7-0-1tx')!;
  assert.equal(exp.defineBytes, 36_844);
  const { entry, vector, encoded } = await fixture('layout-a-s7-0-1tx');
  const { result } = runPlan(entry, b, vector.outputs, encoded);
  result.txs[0]!.inputs.forEach((x, i) => {
    assert.equal(x.opCost - exp.txs[0]!.inputs[i]!.opCostUnpatched, exp.defineBytes, `input ${i}`);
  });
  assert.equal(result.txs[0]!.inputs.reduce((a, x) => a + x.opCost, 0), 64_105_734);
});

test('layout a\' in two transactions: the second spends an output of the first by its real id', async () => {
  const id = 'layout-a-s7-0-2tx';
  const { entry, vector, encoded } = await fixture(id);
  const { built, result } = runPlan(entry, b, vector.outputs, encoded);
  const exp = expected.runs.find((r) => r.entry === id)!;
  assert.equal(result.accepted, true);
  assert.deepEqual(result.txBytes, [91_059, 40_497]);
  assert.equal(result.inputs, 16);
  result.txs.forEach((tx, t) => {
    assert.equal(tx.wholeStandard, true);
    assert.equal(tx.wholeConsensus, true);
    tx.inputs.forEach((x, i) => {
      const e = exp.txs[t]!.inputs[i]!;
      assert.equal(x.unlockingBytes, e.unlocking, `tx ${t} input ${i}`);
      assert.equal(x.opCost, e.opCost, `tx ${t} input ${i} (${e.role}) op-cost`);
      assert.equal(x.hashIterations, e.hashIterations, `tx ${t} input ${i} hash iterations`);
    });
  });
  // the chain: transaction 1 input 0 spends output 1 of transaction 0 (the thread NFT)
  const [t0, t1] = built.txs as [typeof built.txs[0], typeof built.txs[0]];
  assert.deepEqual(t0.txid, hashTransactionUiOrder(t0.encoded));
  assert.deepEqual(t1.transaction.inputs[0]!.outpointTransactionHash, t0.txid);
  assert.equal(t1.transaction.inputs[0]!.outpointIndex, 1);
  assert.equal(result.txs[1]!.inputs[0]!.from, 'tx:0:1');
  assert.equal(t1.sourceOutputs[0]!.token!.nft!.capability, 'none');
  assert.deepEqual(t1.transaction.inputs[1]!.outpointTransactionHash, built.funding.txid);
  // the funding transaction creates the token category by spending <category>:0
  const category = entry.plan.funding[0]!.token!.category;
  assert.deepEqual(built.funding.transaction.inputs.map((i) => [bytesToHex(i.outpointTransactionHash), i.outpointIndex]), [[bytesToHex(FUNDING_BASE_OUTPOINT.hash), 1], [category, 0]]);
  // funding output 0 carries the minting token: 8 + 1 + (1 + 32 + 1) + 118 B
  assert.deepEqual(result.fundingOutputBytes, [161, ...Array(14).fill(127)]);
  assert.equal(result.totalBytes, 91_059 + 40_497 + 161 + 14 * 127);
  assert.equal(result.txs[0]!.verdict, false);
  assert.equal(result.txs[1]!.verdict, true);
});

// ---- plain rejection tests: a changed input must be rejected ----

test('changed statement outputs are rejected', async () => {
  const { entry, vector, encoded } = await fixture('layout-a-s7-0-1tx');
  const outputs: OutputJson[] = [{ ...vector.outputs[0]!, valueSatoshis: '900001' }];
  const { result } = runPlan(entry, b, outputs, encoded);
  assert.equal(result.accepted, false);
  assert.equal(result.txs[0]!.inputs[0]!.consensus.accepted, false, 'the HEAD input computes CTX from the outputs');
  assert.notEqual(result.txs[0]!.wholeConsensus, true);
});

test('one changed byte of an unlocking is rejected', async () => {
  const { entry, vector, encoded } = await fixture('layout-a-s7-0-1tx');
  for (const [input, at] of [[0, 40], [3, 100], [7, 4000]] as const) {
    const u = hexToBytes(encoded.txs[0]!.unlockings[input]!);
    u[at] = u[at]! ^ 0x01;
    const changed: EncodeResponse = { txs: [{ unlockings: encoded.txs[0]!.unlockings.map((h, i) => (i === input ? bytesToHex(u) : h)) }] };
    const { result } = runPlan(entry, b, vector.outputs, changed);
    assert.equal(result.accepted, false, `input ${input} byte ${at}`);
    assert.equal(result.txBytes[0], 98_690);
  }
});

test('a proof for another statement is rejected by this entry\'s code', async () => {
  // entry 0 holds the ROOT of statement 0 as a script constant; vector 1 is a valid proof for another ROOT
  const { entry } = await fixture('layout-a-s7-0-1tx');
  const other = loadVector(F('vectors/m1-s7-1-Z128_cap5.json'));
  const run = await runEncoder(entry.dir, [{ proofHex: other.proofHex, publicValues: other.publicValues, outputs: other.outputs }], sandbox);
  const { result } = runPlan(entry, b, other.outputs, expectEncodings(run.outcomes)[0]!);
  assert.equal(result.accepted, false);
});

test('a dropped or swapped input is rejected', async () => {
  const { entry, vector, encoded } = await fixture('layout-a-s7-0-1tx');
  const u = encoded.txs[0]!.unlockings;
  const swapped: EncodeResponse = { txs: [{ unlockings: [...u.slice(0, 4), u[5]!, u[4]!, ...u.slice(6)] }] };
  assert.equal(runPlan(entry, b, vector.outputs, swapped).result.accepted, false);
  // dropping needs a plan with 11 inputs: the same code, one funding output less
  const raw = JSON.parse(readFileSync(F('entries/layout-a-s7-0-1tx/plan.json'), 'utf8'));
  raw.funding.pop();
  raw.txs[0].inputs.pop();
  const shorter: LoadedEntry = { ...entry, plan: validatePlan(raw, b) };
  const dropped: EncodeResponse = { txs: [{ unlockings: u.slice(0, 11) }] };
  assert.equal(runPlan(shorter, b, vector.outputs, dropped).result.accepted, false);
});

// ---- the plan and the encoder's answer must fit together ----

function planFailure(f: () => unknown, pattern: RegExp) {
  assert.throws(f, (e: unknown) => {
    assert.ok(e instanceof StarkFailure, String(e));
    assert.equal(e.failClass, 'candidate');
    assert.equal(e.gate, 'plan');
    assert.match(e.message, pattern);
    return true;
  });
}

test('an answer that does not fit the plan is a candidate failure', async () => {
  const one = await fixture('layout-a-s7-0-1tx');
  const u = one.encoded.txs[0]!.unlockings;
  planFailure(() => buildRun(one.entry, b, one.vector.outputs, { txs: [] }), /returned 0 transaction\(s\), the plan has 1/);
  planFailure(() => buildRun(one.entry, b, one.vector.outputs, { txs: [{ unlockings: u.slice(1) }] }), /11 unlocking\(s\), the plan has 12 input/);
  planFailure(() => buildRun(one.entry, b, one.vector.outputs, { txs: [{ unlockings: u, outputs: one.vector.outputs }] }), /is the verdict/);

  const two = await fixture('layout-a-s7-0-2tx');
  const [e0, e1] = two.encoded.txs as [EncodeResponse['txs'][0], EncodeResponse['txs'][0]];
  planFailure(() => buildRun(two.entry, b, two.vector.outputs, { txs: [{ unlockings: e0.unlockings }, e1] }), /returned no outputs/);
  // an output locked by something that is not declared code
  const stray = [{ ...e0.outputs![0]!, lockingBytecode: '76a914' + '00'.repeat(20) + '88ac' }, e0.outputs![1]!];
  planFailure(() => buildRun(two.entry, b, two.vector.outputs, { txs: [{ unlockings: e0.unlockings, outputs: stray }, e1] }), /output 0: the locking does not wrap a declared code item/);
  // the plan spends an output the first transaction does not have
  planFailure(() => buildRun(two.entry, b, two.vector.outputs, { txs: [{ unlockings: e0.unlockings, outputs: [e0.outputs![0]!] }, e1] }), /transaction 0 has no output 1/);
});

// ---- a small synthetic entry: P2SH32 wrap, funding accounting, limits reported not enforced ----

function synthetic(code: Record<string, string>, funding: { code: string; wrap: string; valueSats: number }[], txs: unknown[]): LoadedEntry {
  const items = Object.entries(code).map(([name, hex]) => ({ name, file: `code/${name}.hex`, sha256: createHash('sha256').update(hexToBytes(hex)).digest('hex') }));
  const plan = validatePlan({ schema: 'stark-plan-v1', id: 'synthetic', board: 'private-spend.fixed-proof.bch-2026.128', set: 'Z128+cap=5', licence: 'MIT', code: items, funding, txs }, b);
  return {
    dir: '/nonexistent', plan, claims: { schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: [], deploymentPremises: [] },
    code: new Map(Object.entries(code).map(([name, hex]) => [name, hexToBytes(hex)])), codeHashes: items.map((c) => c.sha256).sort(), planSha256: '', files: [], totalBytes: 0,
  };
}
const P2PKH: OutputJson[] = [{ lockingBytecode: '76a914' + '11'.repeat(20) + '88ac', valueSatoshis: '1000' }];

test('P2SH32 and P2S wraps, a two-transaction chain, bytes from serialization', () => {
  // T: OP_1 (anyone can spend). One P2SH32 and one P2S funding output; transaction 0 pays to T again.
  const entry = synthetic({ T: '51' }, [{ code: 'T', wrap: 'p2sh32', valueSats: 3000 }, { code: 'T', wrap: 'p2s', valueSats: 3000 }],
    [{ inputs: [{ from: 'funding:0' }] }, { inputs: [{ from: 'tx:0:0' }, { from: 'funding:1' }], verdict: true }]);
  assert.deepEqual(wrapCode(hexToBytes('51'), 'p2s'), hexToBytes('51'));
  assert.equal(p2sh32(hexToBytes('51')).length, 35);
  const mid: OutputJson = { lockingBytecode: bytesToHex(p2sh32(hexToBytes('51'))), valueSatoshis: '2000' };
  // a P2SH32 unlocking ends with the push of the redeem script (0x01 0x51); the P2S one is empty
  const built = buildRun(entry, b, P2PKH, { txs: [{ unlockings: ['0151'], outputs: [mid] }, { unlockings: ['0151', ''] }] });
  const result = evaluateRun(built);
  assert.equal(result.accepted, true, JSON.stringify(result.txs.map((t) => [t.wholeStandard, t.wholeConsensus, t.inputs.map((x) => x.standard.error)])));
  assert.deepEqual(result.fundingOutputBytes, [8 + 1 + 35, 8 + 1 + 1]);
  assert.deepEqual(result.txBytes, built.txs.map((t) => encodeTransaction(t.transaction).length));
  // 4 + 1 + (36 + 1 + 2 + 4) + 1 + (8 + 1 + 35) + 4 and 4 + 1 + (36 + 1 + 2 + 4) + (36 + 1 + 0 + 4) + 1 + (8 + 1 + 25) + 4
  assert.deepEqual(result.txBytes, [97, 128]);
  assert.equal(result.totalBytes, 97 + 128 + 44 + 10);
  assert.deepEqual(result.txs[1]!.inputs.map((x) => [x.from, x.code, x.wrap, x.envelope]), [['tx:0:0', 'T', 'p2sh32', 'p2sh32'], ['funding:1', 'T', 'p2s', 'p2s']]);
  assert.deepEqual(built.txs[1]!.transaction.inputs[0]!.outpointTransactionHash, built.txs[0]!.txid);
  assert.equal(result.txs[0]!.feeSats, '1000');
  assert.equal(result.txs[1]!.feeSats, '4000');
  assert.equal(result.txs[0]!.inputs[0]!.budget, (41 + 2) * 800);
});

test('the runner reports, the gates decide: a false script, a non-push unlocking, zero padding', () => {
  // F: OP_0 (always false)
  const falsy = synthetic({ F: '00' }, [{ code: 'F', wrap: 'p2s', valueSats: 3000 }], [{ inputs: [{ from: 'funding:0' }], verdict: true }]);
  const r1 = runPlan(falsy, b, P2PKH, { txs: [{ unlockings: [''] }] }).result;
  assert.equal(r1.accepted, false);
  assert.equal(r1.txs[0]!.inputs[0]!.consensus.accepted, false);
  assert.match(String(r1.txs[0]!.wholeConsensus), /./);

  // D: OP_DROP OP_1. An unlocking with an operation (OP_1 OP_DUP OP_DROP) is not push-only: rejected by both VMs.
  const drop = synthetic({ D: '7551' }, [{ code: 'D', wrap: 'p2s', valueSats: 3000 }], [{ inputs: [{ from: 'funding:0' }], verdict: true }]);
  const r2 = runPlan(drop, b, P2PKH, { txs: [{ unlockings: ['517675'] }] }).result;
  assert.match(String(r2.txs[0]!.inputs[0]!.standard.error), /push/i);
  assert.equal(r2.txs[0]!.inputs[0]!.consensus.accepted, false);
  assert.equal(r2.accepted, false);
  assert.equal(runPlan(drop, b, P2PKH, { txs: [{ unlockings: ['51'] }] }).result.accepted, true);

  // a 20-byte all-zero push is counted as dead weight (21 B with its push opcode)
  const r3 = runPlan(drop, b, P2PKH, { txs: [{ unlockings: ['14' + '00'.repeat(20)] }] }).result;
  assert.equal(r3.accepted, true);
  assert.equal(r3.deadWeightBytes, 21);
  assert.equal(zeroPushBytes(hexToBytes('0151')), 0);
});
