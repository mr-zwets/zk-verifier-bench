// Plan runner (HARNESS-CHANGES task 6), on the baseline entry (layout a', 1 transaction, set Z128 cap 5,
// ROOT of tree T0: stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5) and on
// the same layout in two transactions (fixtures/layout-a-2tx).
//
// What is compared with the verifier repo's own record (bch-zk-verifiers
// stark/plonky3-batch/onchain/results/grade-a.json, 24 statements of the S7 trees):
//   - bytes: 98,690 B for one P2PKH output, and the unlocking length of every role. These do not
//     depend on the proof or on ROOT, so they must be equal.
//   - op-cost: the recorded "BCHN-adjusted" range per role. The T0 statements are other proofs, so the
//     figures are close to the range, not equal. The check is wide enough for another proof and
//     narrow enough to catch OP_DEFINE bodies charged twice or not at all (36,844 B per input).
// The exact figures are checked below on the S7 statements themselves: the baseline entry with the
// code export-entry.mjs writes for each S7 ROOT (fixtures/layout-a-s7, stark/DEVIATIONS.md §16).
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { encodeTransaction, hashTransactionUiOrder } from '@bitauth/libauth';
import { loadEntry, validatePlan, type LoadedEntry } from './entry.js';
import { buildRun, evaluateRun, FUNDING_BASE_OUTPOINT, p2sh32, runPlan, wrapCode, zeroPushBytes } from './run.js';
import { encodeChecked, expectEncodings, runEncoder } from './sandbox.js';
import { loadPublicSet, PROFILE_OUTPUT_BYTES } from './statements.js';
import { bytesToHex, hexToBytes, loadBenchmark, StarkFailure, type EncodeResponse, type OutputJson, type StarkVector } from './types.js';
import { loadVector } from './vectors.js';

const b = loadBenchmark();
const ONE = fileURLToPath(new URL('../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const TWO = fileURLToPath(new URL('./fixtures/layout-a-2tx/layout-a-2tx-cap5', import.meta.url));
const pub = loadPublicSet(b, 'Z128+cap=5');
const sandbox = { limits: b.limits.encoder };

// grade-a.json `summary['1tx'].perRole` at bch-zk-verifiers 3f2c8c6: unlocking bytes, op-cost range, hash iterations
const RECORDED = {
  HEAD: { unlocking: 6454, opCost: [1_306_276, 1_307_971], hashIterations: 514 },
  CODE1: { unlocking: 9322, opCost: [5_469_141, 5_475_822], hashIterations: 513 },
  CODE2: { unlocking: 9316, opCost: [4_978_804, 4_987_495], hashIterations: 513 },
  FIN: { unlocking: 6462, opCost: [3_754_751, 3_766_116], hashIterations: 513 },
  QRY: { unlocking: 8322, opCost: [6_066_097, 6_088_611], hashIterations: 688 },
} as const;
const ROLES = ['HEAD', 'CODE1', 'CODE2', 'FIN', ...Array(8).fill('QRY')] as (keyof typeof RECORDED)[];
const RECORDED_TOTAL = [64_092_057, 64_207_225] as const;
const DEFINE_BYTES = 36_844;
/** inside the recorded range, widened by `slack` (a fraction of the range's upper end) on both sides */
const near = (x: number, [lo, hi]: readonly [number, number] | readonly number[], slack: number) => x >= lo! - slack * hi! && x <= hi! + slack * hi!;

const cache = new Map<string, Promise<{ entry: LoadedEntry; vector: StarkVector; encoded: EncodeResponse }>>();
/** An entry, public statement k and the checked encoding of its proof (once per test file). */
function fixture(dir: string, k = 0) {
  const key = `${dir}#${k}`;
  let p = cache.get(key);
  if (!p) {
    p = (async () => {
      const entry = loadEntry(dir, b, { requireBoardDir: false });
      const vector = pub.vectors[k]!;
      const run = await encodeChecked(entry.dir, [{ proofHex: vector.proofHex, publicValues: vector.publicValues, outputs: vector.outputs }], sandbox);
      return { entry, vector, encoded: expectEncodings(run.outcomes)[0]! };
    })();
    cache.set(key, p);
  }
  return p;
}

for (const k of [0, 1, 2, 3]) {
  test(`the baseline on public statement ${k} (output profile ${k}): 1 transaction, 12 inputs, recorded sizes, op-cost near the record`, async () => {
    const { entry, vector, encoded } = await fixture(ONE, k);
    const { built, result } = runPlan(entry, b, vector.outputs, encoded);

    assert.equal(result.accepted, true);
    assert.equal(result.txs.length, 1);
    assert.equal(result.inputs, 12);
    // 98,690 B with one P2PKH output (34 B); a larger output profile adds its bytes and nothing else
    const txBytes = 98_690 + PROFILE_OUTPUT_BYTES[k]! - 34;
    assert.deepEqual(result.txBytes, [txBytes]);
    const tx = result.txs[0]!;
    assert.equal(tx.wholeStandard, true);
    assert.equal(tx.wholeConsensus, true);
    assert.equal(tx.verdict, true);
    assert.equal(tx.inputs.length, 12);
    tx.inputs.forEach((x, i) => {
      const e = RECORDED[ROLES[i]!];
      assert.equal(x.standard.accepted && x.consensus.accepted, true, `input ${i}`);
      assert.equal(x.unlockingBytes, e.unlocking, `input ${i} (${ROLES[i]}) unlocking bytes`);
      assert.ok(near(x.opCost, e.opCost, 0.005), `input ${i} (${ROLES[i]}) op-cost ${x.opCost} against the recorded range ${e.opCost.join(' to ')}`);
      // relay policy charges 192 per hash iteration, consensus 64: the standard figure is the larger one
      assert.equal(x.standard.opCost - x.consensus.opCost, 128 * x.hashIterations, `input ${i}: standard minus consensus op-cost`);
      assert.equal(x.opCost, x.standard.opCost);
      assert.equal(x.budget, (41 + e.unlocking) * 800, `input ${i} budget`);
      // HEAD hashes the outputs for CTX: a longer output profile costs one or two iterations more
      assert.ok(x.hashIterations <= e.hashIterations + (i === 0 ? 2 : 0), `input ${i} hash iterations ${x.hashIterations}`);
      assert.ok(x.opCost <= x.budget && x.hashIterations <= x.hashIterationLimit);
      assert.equal(x.from, `funding:${i}`);
      assert.deepEqual([x.code, x.wrap, x.envelope, x.lockingBytes], ['R', 'p2s', 'p2s', 118]);
    });
    // score accounting (RULES §4): 12 funding outputs of 8 + 1 + 118 B. For a statement that pays a
    // token, funding output 0 carries that token: 1 + 32 + 1 + (1 + 8) + 3 more bytes (DEVIATIONS §14).
    const token = vector.outputs.find((o) => o.token)?.token;
    assert.equal(token !== undefined, k === 3);
    assert.deepEqual(result.fundingOutputBytes, [127 + (token ? 46 : 0), ...Array(11).fill(127)]);
    assert.equal(result.totalBytes, txBytes + 12 * 127 + (token ? 46 : 0));
    assert.deepEqual(built.funding.outputs[0]!.token, token ? built.txs[0]!.transaction.outputs.find((o) => o.token)!.token : undefined);
    const paid = vector.outputs.reduce((a, o) => a + Number(o.valueSatoshis), 0);
    assert.equal(tx.feeSats, String(1_000_000 + 11 * 2_000 - paid));
    // the verdict transaction's outputs are the statement's, and every input spends the funding transaction
    assert.deepEqual(built.txs[0]!.transaction.outputs.map((o) => bytesToHex(o.lockingBytecode)), vector.outputs.map((o) => o.lockingBytecode));
    assert.deepEqual(built.funding.txid, hashTransactionUiOrder(encodeTransaction(built.funding.transaction)));
    built.txs[0]!.transaction.inputs.forEach((input, i) => {
      assert.deepEqual(input.outpointTransactionHash, built.funding.txid);
      assert.equal(input.outpointIndex, i);
    });
    // the funding transaction creates the statement's token category by spending <category>:0
    assert.deepEqual(built.funding.transaction.inputs.map((i) => [bytesToHex(i.outpointTransactionHash), i.outpointIndex]),
      [[bytesToHex(FUNDING_BASE_OUTPOINT.hash), 1], ...(token ? [[token.category, 0]] : [])]);
  });
}

// ---- exact op-cost: the baseline's code built for the ROOT of S7 statements 0, 1, 2 ----
// grade-a.json records every input of the three S7 statements. The T0 entry cannot be compared
// exactly (other proofs), so the test copies the baseline entry, swaps in the code that
// export-entry.mjs writes for the ROOT of each S7 statement (fixtures/layout-a-s7/s7-<n>/, SHA-256
// bda21d7f..., 8473f3cb..., 4f573d03... for statement 0: the code the verifier repo graded), and runs
// the committed S7 vector. Encoder, layout, funding and plan are the baseline's, unchanged.
interface S7Expected {
  runs: { vector: string; txBytes: number; defineBytes: number; opTotalBchnAdjusted: number;
    inputs: { role: string; unlocking: number; opCostUnpatched: number; opBchnAdjusted: number; budget: number; hashIterations: number }[] }[];
}
const S7 = fileURLToPath(new URL('./fixtures/layout-a-s7', import.meta.url));
const s7Expected = JSON.parse(readFileSync(join(S7, 'expected.json'), 'utf8')) as S7Expected;

/** The baseline entry with the code for the ROOT of S7 statement n, in a temporary directory. */
function s7Entry(n: number): LoadedEntry {
  const dir = join(mkdtempSync(join(tmpdir(), 'stark-s7-')), `s7-${n}`);
  cpSync(ONE, dir, { recursive: true, filter: (src) => !/(score|fail)\.json$/.test(src) });
  const plan = JSON.parse(readFileSync(join(dir, 'plan.json'), 'utf8'));
  plan.id = `s7-${n}`;
  for (const c of plan.code) {
    const hex = readFileSync(join(S7, `s7-${n}`, `${c.name}.hex`), 'utf8');
    writeFileSync(join(dir, c.file), hex);
    c.sha256 = createHash('sha256').update(hexToBytes(hex.trim())).digest('hex');
  }
  writeFileSync(join(dir, 'plan.json'), JSON.stringify(plan, null, 1) + '\n');
  return loadEntry(dir, b, { requireBoardDir: false });
}

for (const n of [0, 1, 2]) {
  test(`exact op-cost: the baseline's code for the ROOT of S7 statement ${n} gives grade-a.json's figures on every input`, async () => {
    const exp = s7Expected.runs[n]!;
    assert.equal(exp.vector, `m1-s7-${n}-Z128_cap5`);
    const entry = s7Entry(n);
    try {
      const vector = loadVector(fileURLToPath(new URL(`./fixtures/layout-a/vectors/${exp.vector}.json`, import.meta.url)));
      const run = await encodeChecked(entry.dir, [{ proofHex: vector.proofHex, publicValues: vector.publicValues, outputs: vector.outputs }], sandbox);
      const { result } = runPlan(entry, b, vector.outputs, expectEncodings(run.outcomes)[0]!);
      assert.equal(result.accepted, true);
      assert.deepEqual(result.txBytes, [exp.txBytes]);
      assert.equal(result.totalBytes, exp.txBytes + 12 * 127);
      const inputs = result.txs[0]!.inputs;
      assert.equal(inputs.length, exp.inputs.length);
      inputs.forEach((x, i) => {
        const e = exp.inputs[i]!;
        assert.equal(x.unlockingBytes, e.unlocking, `input ${i} (${e.role}) unlocking bytes`);
        // OP_DEFINE bodies charged exactly once: the patched VM gives the unpatched figure plus defineBytes
        assert.equal(e.opBchnAdjusted - e.opCostUnpatched, exp.defineBytes);
        assert.equal(x.opCost, e.opBchnAdjusted, `input ${i} (${e.role}) op-cost against grade-a.json's BCHN-adjusted figure`);
        assert.equal(x.opCost, x.standard.opCost);
        assert.equal(x.budget, e.budget, `input ${i} budget`);
        assert.equal(x.hashIterations, e.hashIterations, `input ${i} hash iterations`);
      });
      assert.equal(inputs.reduce((a, x) => a + x.opCost, 0), exp.opTotalBchnAdjusted);
    } finally {
      rmSync(dirname(entry.dir), { recursive: true, force: true });
    }
  });
}

test('the op-cost needs no hand-added OP_DEFINE bytes', async () => {
  // grade-a.json records the op-cost of an unpatched libauth and adds the OP_DEFINE bodies an input
  // executes (36,844 B) to get the BCHN-adjusted figure. The bench's patched libauth must report that
  // sum by itself, once (src/harness/define-cost.test.ts guards the patch). Charging the bodies twice,
  // or not at all, moves the total of the 12 inputs by 442,128: outside the range checked here.
  const source = JSON.parse(readFileSync(`${ONE}/SOURCE.json`, 'utf8')) as { defineBytes: number };
  assert.equal(source.defineBytes, DEFINE_BYTES);
  const { entry, vector, encoded } = await fixture(ONE);
  const { result } = runPlan(entry, b, vector.outputs, encoded);
  const total = result.txs[0]!.inputs.reduce((a, x) => a + x.opCost, 0);
  assert.ok(near(total, RECORDED_TOTAL, 0.0025), `total op-cost ${total} against the recorded range ${RECORDED_TOTAL.join(' to ')}`);
  assert.ok(!near(total + 12 * DEFINE_BYTES, RECORDED_TOTAL, 0.0025) && !near(total - 12 * DEFINE_BYTES, RECORDED_TOTAL, 0.0025));
});

test('layout a\' in two transactions: the second spends an output of the first by its real id', async () => {
  const { entry, vector, encoded } = await fixture(TWO);
  const { built, result } = runPlan(entry, b, vector.outputs, encoded);
  assert.equal(result.accepted, true);
  // recorded: 91,059 + 40,497 B (grade-a.json, plan 2tx)
  assert.deepEqual(result.txBytes, [91_059, 40_497]);
  assert.equal(result.inputs, 16);
  result.txs.forEach((tx) => {
    assert.equal(tx.wholeStandard, true);
    assert.equal(tx.wholeConsensus, true);
    tx.inputs.forEach((x) => assert.ok(x.opCost <= x.budget && x.hashIterations <= x.hashIterationLimit));
  });
  assert.deepEqual(result.txs.map((tx) => tx.inputs.length), [11, 5]);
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

test('layout a\' in two transactions rejects a statement that pays a token: a property of that plan', async () => {
  // its verdict transaction burns the thread NFT and requires that no output carries a token
  const { entry, vector, encoded } = await fixture(TWO, 3);
  const { result } = runPlan(entry, b, vector.outputs, encoded);
  assert.equal(result.accepted, false);
  assert.equal(result.txs[1]!.inputs[0]!.consensus.accepted, false, 'the HEAD input of the verdict transaction');
  assert.ok(result.txs[0]!.inputs.every((x) => x.consensus.accepted));
});

// ---- plain rejection tests: a changed input must be rejected ----

test('changed statement outputs are rejected', async () => {
  const { entry, vector, encoded } = await fixture(ONE);
  const outputs: OutputJson[] = [{ ...vector.outputs[0]!, valueSatoshis: String(Number(vector.outputs[0]!.valueSatoshis) + 1) }];
  const { result } = runPlan(entry, b, outputs, encoded);
  assert.equal(result.accepted, false);
  assert.equal(result.txs[0]!.inputs[0]!.consensus.accepted, false, 'the HEAD input computes CTX from the outputs');
  assert.notEqual(result.txs[0]!.wholeConsensus, true);
});

test('one changed byte of an unlocking is rejected', async () => {
  const { entry, vector, encoded } = await fixture(ONE);
  for (const [input, at] of [[0, 40], [3, 100], [7, 4000]] as const) {
    const u = hexToBytes(encoded.txs[0]!.unlockings[input]!);
    u[at] = u[at]! ^ 0x01;
    const changed: EncodeResponse = { txs: [{ unlockings: encoded.txs[0]!.unlockings.map((h, i) => (i === input ? bytesToHex(u) : h)) }] };
    const { result } = runPlan(entry, b, vector.outputs, changed);
    assert.equal(result.accepted, false, `input ${input} byte ${at}`);
    assert.equal(result.txBytes[0], 98_690);
  }
});

test('a valid proof for another tree is rejected by this entry\'s code', async () => {
  // the code holds the ROOT of T0 as a constant; this is a valid proof for T1
  const { entry } = await fixture(ONE);
  const other = pub.otherTree;
  const run = await runEncoder(entry.dir, [{ proofHex: other.proofHex, publicValues: other.publicValues, outputs: other.outputs }], sandbox);
  const { result } = runPlan(entry, b, other.outputs, expectEncodings(run.outcomes)[0]!);
  assert.equal(result.accepted, false);
});

test('a dropped or swapped input is rejected', async () => {
  const { entry, vector, encoded } = await fixture(ONE);
  const u = encoded.txs[0]!.unlockings;
  const swapped: EncodeResponse = { txs: [{ unlockings: [...u.slice(0, 4), u[5]!, u[4]!, ...u.slice(6)] }] };
  assert.equal(runPlan(entry, b, vector.outputs, swapped).result.accepted, false);
  // dropping needs a plan with 11 inputs: the same code, one funding output less
  const raw = JSON.parse(readFileSync(`${ONE}/plan.json`, 'utf8'));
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
  const one = await fixture(ONE);
  const u = one.encoded.txs[0]!.unlockings;
  planFailure(() => buildRun(one.entry, b, one.vector.outputs, { txs: [] }), /returned 0 transaction\(s\), the plan has 1/);
  planFailure(() => buildRun(one.entry, b, one.vector.outputs, { txs: [{ unlockings: u.slice(1) }] }), /11 unlocking\(s\), the plan has 12 input/);
  planFailure(() => buildRun(one.entry, b, one.vector.outputs, { txs: [{ unlockings: u, outputs: one.vector.outputs }] }), /is the verdict/);

  const two = await fixture(TWO);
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
