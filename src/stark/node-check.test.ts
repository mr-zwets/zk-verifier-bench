// The node check (HARNESS-CHANGES task 15), the parts that need no node: the rig's key and category,
// rebasing a run onto real outpoints, the token twin, the sample of tamper cases, the comparison with
// score.json, the refusals of the command. The run against a real BCHN node is in
// full/node-check.test.ts (`pnpm test:stark:full`), because it needs the node's binary.
import assert from 'node:assert/strict';
import { cpSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { encodeTransaction, hashTransactionUiOrder, type Output } from '@bitauth/libauth';
import { createStandardVm } from '../harness/vm.js';
import { findBchn, NODE_SETTINGS, RIG_CATEGORY, RIG_CATEGORY_HEX, RIG_LOCKING, rigCoinbase, signRigInputs } from './bchn.js';
import { entryFilesSha256, loadEntry, RESULT_FILES } from './entry.js';
import { compareWithScore, extraCoins, foreignTokenIn, isScriptReason, nodeCheck, parseArgs, rebaseRun, sampleByFamily, tokenTwin } from './node-check.js';
import { assembleRun, evaluateRun, type RunSpec } from './run.js';
import type { ScoreRun } from './score.js';
import { deriveStatement, publicSeed } from './statements.js';
import type { TamperCase } from './tamper.js';
import { bytesToHex, hexToBytes, loadBenchmark, StarkFailure } from './types.js';

const b = loadBenchmark();
const BASELINE = fileURLToPath(new URL('../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const TWO_TX = fileURLToPath(new URL('./fixtures/layout-a-2tx/layout-a-2tx-cap5', import.meta.url));
const OP_1 = Uint8Array.of(0x51);

test('the rig: its category is fixed, and its signature is one the standard VM accepts', () => {
  // the token twins in the cache are proved for this category: a change here makes every twin stale
  assert.equal(RIG_CATEGORY_HEX, '9d91d6506649f86b32ada075b082e3a9b186018e0670017c32736cc7cf963416');
  assert.equal(RIG_CATEGORY_HEX, bytesToHex(hashTransactionUiOrder(rigCoinbase(1))));
  assert.notEqual(bytesToHex(rigCoinbase(1)), bytesToHex(rigCoinbase(2)));

  // a coin of the rig that carries a token, spent by a signed transaction
  const coin: Output = { lockingBytecode: RIG_LOCKING, valueSatoshis: 50_000n, token: { category: RIG_CATEGORY, amount: 7n, nft: { capability: 'minting', commitment: new Uint8Array(0) } } };
  const plain: Output = { lockingBytecode: RIG_LOCKING, valueSatoshis: 10_000n };
  const unsigned = {
    version: 2, locktime: 0,
    inputs: [1, 2].map((n) => ({ outpointTransactionHash: new Uint8Array(32).fill(n), outpointIndex: n, sequenceNumber: 0, unlockingBytecode: new Uint8Array(0) })),
    outputs: [{ lockingBytecode: RIG_LOCKING, valueSatoshis: 55_000n, token: coin.token! }],
  };
  const signed = signRigInputs(unsigned, [coin, plain]);
  const vm = createStandardVm();
  assert.equal(vm.verify({ sourceOutputs: [coin, plain], transaction: signed }), true);
  // the signature covers the outputs
  const other = { ...signed, outputs: [{ ...signed.outputs[0]!, valueSatoshis: 54_999n }] };
  assert.notEqual(vm.verify({ sourceOutputs: [coin, plain], transaction: other }), true);
});

test('the node settings: default relay policy, this machine only, the 2026 rules', () => {
  for (const line of ['regtest=1', 'acceptnonstdtxn=0', 'listen=0', 'connect=0', 'rpcbind=127.0.0.1', 'rpcallowip=127.0.0.1', 'upgrade12activationheight=0', 'maxscriptcachesize=0', 'maxsigcachesize=0']) assert.ok(NODE_SETTINGS.includes(line), line);
  // nothing that loosens relay policy
  for (const line of NODE_SETTINGS) assert.ok(!/^(minrelaytxfee|dustrelayfee|limit|maxtxfee|datacarrier|permitbaremultisig|bytespersigcheck)/.test(line), line);
});

const coinOf = (n: number, token?: Output['token']): Output => ({ lockingBytecode: Uint8Array.of(0x51, 0x75, 0x50 + n), valueSatoshis: BigInt(1000 * n), ...(token ? { token } : {}) });
const spec = (): RunSpec => ({
  regimeName: 'bch-2026', regime: b.regimes['bch-2026']!, fixed: b.transaction,
  fundingOutputs: [coinOf(1), coinOf(2)], fundingCode: [{ code: 'A', wrap: 'p2s' }, { code: 'A', wrap: 'p2s' }], fundingCategories: [], statementTokenCarrier: null,
  declared: new Map(),
  txs: [
    { verdict: false, inputs: [{ source: { kind: 'funding', index: 1 }, unlocking: Uint8Array.of(0x51) }], outputs: [coinOf(3)] },
    { verdict: true, inputs: [
      { source: { kind: 'tx', tx: 0, vout: 0 }, unlocking: Uint8Array.of(0x52) },
      { source: { kind: 'funding', index: 0 }, unlocking: Uint8Array.of(0x53) },
      { source: { kind: 'extra', outpointIndex: 2, output: coinOf(5) }, unlocking: new Uint8Array(0) },
      { source: { kind: 'extra', outpointIndex: 1, output: coinOf(4) }, unlocking: new Uint8Array(0) },
    ], outputs: [{ lockingBytecode: OP_1, valueSatoshis: 500n }] },
  ],
});

test('rebaseRun: only the transaction ids inside the outpoints change', () => {
  const built = assembleRun(spec());
  const funding = new Uint8Array(32).fill(0xf1), extras = new Uint8Array(32).fill(0xe2);
  const r = rebaseRun(built, funding, extras);
  assert.equal(r.txs.length, 2);
  const [t0, t1] = r.txs as [typeof r.txs[0], typeof r.txs[0]];
  assert.deepEqual(t0.transaction.inputs.map((i) => [bytesToHex(i.outpointTransactionHash), i.outpointIndex]), [[bytesToHex(funding), 1]]);
  assert.deepEqual(t1.transaction.inputs.map((i) => [bytesToHex(i.outpointTransactionHash), i.outpointIndex]), [
    [bytesToHex(t0.txid), 0], [bytesToHex(funding), 0], [bytesToHex(extras), 2], [bytesToHex(extras), 1],
  ]);
  // the id of transaction 0 is the id of its new bytes, not the scorer's
  assert.equal(bytesToHex(t0.txid), bytesToHex(hashTransactionUiOrder(encodeTransaction(t0.transaction))));
  assert.notEqual(bytesToHex(t0.txid), bytesToHex(built.txs[0]!.txid));
  r.txs.forEach((t, k) => {
    const h = built.txs[k]!;
    assert.equal(t.encoded.length, h.encoded.length);
    assert.deepEqual(t.transaction.inputs.map((i) => [bytesToHex(i.unlockingBytecode), i.sequenceNumber]), h.transaction.inputs.map((i) => [bytesToHex(i.unlockingBytecode), i.sequenceNumber]));
    assert.deepEqual(t.transaction.outputs, h.transaction.outputs);
    assert.deepEqual(t.sourceOutputs, h.sourceOutputs);
    // with the outpoint ids blanked the bytes are the scorer's
    const blank = (x: typeof t) => bytesToHex(encodeTransaction({ ...x.transaction, inputs: x.transaction.inputs.map((i) => ({ ...i, outpointTransactionHash: new Uint8Array(32) })) }));
    assert.equal(blank(t), blank(h));
  });
  // the scorer's run is untouched
  assert.equal(bytesToHex(built.txs[1]!.transaction.inputs[1]!.outpointTransactionHash), bytesToHex(built.funding.txid));
  // an added coin needs the transaction that creates it
  assert.throws(() => rebaseRun(built, funding), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure');
});

test('extraCoins and foreignTokenIn: what a tamper needs on the node', () => {
  const s = spec();
  assert.deepEqual(extraCoins(s), [coinOf(4), coinOf(5)]);
  assert.equal(foreignTokenIn(s), null);
  const rigToken = { category: RIG_CATEGORY, amount: 3n };
  const foreign = { category: new Uint8Array(32).fill(9), amount: 3n };
  assert.equal(foreignTokenIn({ ...s, fundingOutputs: [coinOf(1, rigToken), coinOf(2)] }), null);
  assert.equal(foreignTokenIn({ ...s, fundingOutputs: [coinOf(1, foreign), coinOf(2)] }), '09'.repeat(32));
  const out = spec();
  out.txs[1]!.outputs = [{ lockingBytecode: OP_1, valueSatoshis: 500n, token: foreign }];
  assert.equal(foreignTokenIn(out), '09'.repeat(32));
  const extra = spec();
  extra.txs[1]!.inputs[2] = { source: { kind: 'extra', outpointIndex: 2, output: coinOf(5, foreign) }, unlocking: new Uint8Array(0) };
  assert.equal(foreignTokenIn(extra), '09'.repeat(32));
  const gap = spec();
  gap.txs[1]!.inputs[3] = { source: { kind: 'extra', outpointIndex: 7, output: coinOf(4) }, unlocking: new Uint8Array(0) };
  assert.throws(() => extraCoins(gap), /numbered 1 to n/);
});

test('tokenTwin: the same statement with the rig\'s category, nothing else changed', () => {
  const seed = publicSeed();
  for (let k = 0; k < 8; k++) {
    const s = deriveStatement(seed, k), t = tokenTwin(s);
    if (s.profile !== 3) { assert.equal(t, null, `statement ${k}`); continue; }
    assert.ok(t);
    assert.deepEqual({ ...t, outputs: null }, { ...s, outputs: null });
    assert.equal(t.outputs.length, s.outputs.length);
    t.outputs.forEach((o, j) => {
      const h = s.outputs[j]!;
      assert.equal(o.lockingBytecode, h.lockingBytecode);
      assert.equal(o.valueSatoshis, h.valueSatoshis);
      if (!h.token) { assert.equal(o.token, undefined); return; }
      assert.deepEqual(o.token, { ...h.token, category: RIG_CATEGORY_HEX });
      assert.notEqual(h.token.category, RIG_CATEGORY_HEX);
      assert.equal(hexToBytes(o.token!.category).length, 32);
    });
  }
});

test('sampleByFamily: evenly spread, in the generator\'s order, every family present', () => {
  const mk = (family: string, n: number): TamperCase[] => Array.from({ length: n }, (_, i) => ({ kind: 'honest' as const, id: `${family}#${i}`, family, run: 0 }));
  const cases = [...mk('a', 10), ...mk('b', 1), ...mk('c', 3)];
  assert.deepEqual(sampleByFamily(cases, 2).map((c) => c.id), ['a#0', 'a#9', 'b#0', 'c#0', 'c#2']);
  assert.deepEqual(sampleByFamily(cases, 3, (f) => f === 'c').map((c) => c.id), ['a#0', 'a#5', 'a#9', 'b#0', 'c#0', 'c#1', 'c#2']);
  assert.deepEqual(sampleByFamily(cases, 0), []);
  // a family is one group wherever its cases stand in the list
  assert.deepEqual(sampleByFamily([...mk('a', 2), ...mk('b', 1), { kind: 'honest', id: 'a#last', family: 'a', run: 1 }], 2).map((c) => c.id), ['a#0', 'a#last', 'b#0']);
});

test('isScriptReason: a failed script against an earlier rule', () => {
  assert.equal(isScriptReason('16: mandatory-script-verify-flag-failed (Script failed an OP_EQUALVERIFY operation)'), true);
  assert.equal(isScriptReason('64: non-mandatory-script-verify-flag (VM cost limit exceeded)'), true);
  assert.equal(isScriptReason('blk-bad-inputs'), true);
  for (const r of ['16: bad-txns-in-belowout', '64: tx-size', 'missing-inputs', '66: min relay fee not met', '64: scriptpubkey', '']) assert.equal(isScriptReason(r), false, r);
});

test('compareWithScore: sizes and figures, each on its own', () => {
  const built = assembleRun(spec());
  const node = evaluateRun(rebaseRun(built, new Uint8Array(32).fill(1), new Uint8Array(32).fill(2)));
  const score: ScoreRun = {
    vector: 'public/00', totalBytes: node.totalBytes, txBytes: node.txBytes.slice(), fundingBytes: node.fundingBytes, deadWeightBytes: 0,
    inputs: node.txs.flatMap((t) => t.inputs.map((i) => ({ tx: i.tx, index: i.index, unlocking: i.unlockingBytes, opCost: i.opCost, budget: i.budget, hashIterations: i.hashIterations }))),
  };
  assert.deepEqual(compareWithScore(score, node), { bytes: true, figures: true });
  const edit = (f: (s: ScoreRun) => void): ScoreRun => { const s = structuredClone(score); f(s); return s; };
  assert.deepEqual(compareWithScore(edit((s) => { s.txBytes[1]! += 1; }), node), { bytes: false, figures: true });
  assert.deepEqual(compareWithScore(edit((s) => { s.totalBytes += 1; }), node), { bytes: false, figures: true });
  assert.deepEqual(compareWithScore(edit((s) => { s.fundingBytes -= 1; }), node), { bytes: false, figures: true });
  assert.deepEqual(compareWithScore(edit((s) => { s.inputs[2]!.unlocking += 1; }), node), { bytes: false, figures: true });
  assert.deepEqual(compareWithScore(edit((s) => { s.inputs[0]!.opCost += 1; }), node), { bytes: true, figures: false });
  assert.deepEqual(compareWithScore(edit((s) => { s.inputs[4]!.hashIterations += 1; }), node), { bytes: true, figures: false });
  assert.deepEqual(compareWithScore(edit((s) => { s.inputs.pop(); }), node), { bytes: false, figures: false });
});

test('parseArgs', () => {
  assert.deepEqual(parseArgs(['e']), { entryDir: 'e' });
  assert.deepEqual(parseArgs(['--public', 'e', '--per-family', '3', '--reps', '7', '--threads', '4', '--keep-datadir']), { entryDir: 'e', publicOnly: true, keepDatadir: true, perFamily: 3, reps: 7, threads: 4 });
  assert.deepEqual(parseArgs(['e', '--runs', 'public/00,public/03']).runs, ['public/00', 'public/03']);
  for (const bad of [[], ['a', 'b'], ['e', '--nope'], ['e', '--reps'], ['e', '--reps', '0'], ['e', '--per-family', 'x'], ['e', '--runs', 'public/00', '--out', 'd'], ['e', '--runs', 'public/00', '--public'], ['e', '--reps', '1', '--reps', '2']]) {
    assert.throws(() => parseArgs(bad), Error, bad.join(' '));
  }
});

test('nodeCheck stops with exit code 2, before any node, when it cannot run', async () => {
  // no BCHN binary: said, and nothing is downloaded or built
  assert.throws(() => findBchn('/nonexistent/bchn/bin'), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && /does not download or build/.test(e.message));
  const none = await nodeCheck({ entryDir: BASELINE, bchnBin: '/nonexistent/bchn/bin' });
  assert.equal(none.exitCode, 2);
  assert.equal(none.result, null);
  assert.equal(none.written, null);
  assert.match(none.failure ?? '', /no BCHN binary at \/nonexistent\/bchn\/bin\/bitcoind/);

  // a plan of two transactions (and a baked token category): not built
  const two = await nodeCheck({ entryDir: TWO_TX, fixture: true, bchnBin: '/nonexistent/bchn/bin' });
  assert.equal(two.exitCode, 2);
  assert.match(two.failure ?? '', /plans of one transaction; this plan has 2/);

  // a run that score.json does not have
  const run = await nodeCheck({ entryDir: BASELINE, runs: ['public/99'], bchnBin: '/nonexistent/bchn/bin' });
  assert.equal(run.exitCode, 2);
  assert.match(run.failure ?? '', /score\.json has no run "public\/99"/);
});

test('node-check.json is a result file: it does not change what was scored', () => {
  assert.ok(RESULT_FILES.has('node-check.json'));
  const tmp = mkdtempSync(join(tmpdir(), 'stark-node-check-'));
  try {
    const dir = join(tmp, 'layout-a-1tx-cap5');
    cpSync(BASELINE, dir, { recursive: true });
    rmSync(join(dir, 'node-check.json'), { force: true });
    const before = entryFilesSha256(loadEntry(dir, b, { requireBoardDir: false }));
    writeFileSync(join(dir, 'node-check.json'), '{"schema":"stark-node-check-v1"}\n');
    assert.equal(entryFilesSha256(loadEntry(dir, b, { requireBoardDir: false })), before);
    // any other new file does
    writeFileSync(join(dir, 'notes.json'), '{}\n');
    assert.notEqual(entryFilesSha256(loadEntry(dir, b, { requireBoardDir: false })), before);
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
});
