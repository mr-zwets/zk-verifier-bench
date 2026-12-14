// Tamper generator and G-reject (HARNESS-CHANGES task 8). Acceptance:
//   - every generated proof-level tamper is rejected by the JS reference verifier (checked inside
//     gateReject for every case of every sweep here, and once more by hand below);
//   - fixtures fail for an encoder that refuses a shape-valid proof, an encoder that ignores a field,
//     and an undeclared unchecked push;
//   - the time of the full sweep on the baseline is measured: `pnpm stark:sweep`, figures in
//     stark/DEVIATIONS.md §8. The tests here run the light sweep (`fullRuns: 0`).
// Every case is a blind edit of an honest run. The tests ask one question: is it rejected.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { loadEntry, type LoadedEntry } from './entry.js';
import type { ChainReport } from './gates.js';
import { evaluateEntry, type PipelineResult } from './pipeline.js';
import { loadReference } from './reference.js';
import { assembleRun, buildRun, FREE_VM_LIMITS, freeVm, isResourceLimitError, regimeVms } from './run.js';
import { encodeChecked, expectEncodings } from './sandbox.js';
import {
  ANY_UNLOCKING, decodePushes, defectFamily, defectProofs, editSpec, flipPositions, FORMATS, honestRun, judge, outputCases, proofCases, pushCases, pushesOfSwap, pushOfCase, runCases, shapeCases, statementCases, swapCases, TAMPER_CATEGORY,
  type ForeignProof, type HonestRun, type ProcessorContext, type RejectReport, type TamperCase,
} from './tamper.js';
import { bytesToHex, hexToBytes, loadBenchmark, StarkFailure, type OutputJson, type StarkVector, type VectorSection } from './types.js';
import { loadPublicSet } from './statements.js';
import { loadVector } from './vectors.js';

const b = loadBenchmark();
const sandbox = { limits: b.limits.encoder };
const F = (p: string) => fileURLToPath(new URL(`./fixtures/${p}`, import.meta.url));
const vector = (name: string): StarkVector => loadVector(F(`layout-a/vectors/${name}.json`));
const requestOf = (v: StarkVector) => ({ proofHex: v.proofHex, publicValues: v.publicValues, outputs: v.outputs });
const P = FORMATS['p3b-v1']!.modulus;
const VK = F('layout-a/vk/Z128+cap=5.json');
/** light proof-level cases of one p3b-v1 run of this set: 19 sections with two units and 3 PoW witnesses, and 25 non-canonical lanes */
const LIGHT = 2 * 19 + 3 + 25;
const reference = { format: 'p3b-v1', vkPath: VK };
const le = (hex: string) => BigInt('0x' + (hexToBytes(hex).reverse().reduce((s, x) => s + x.toString(16).padStart(2, '0'), '') || '0'));

interface Expected { entries: { id: string; gate: string | null; match: string | null; why: string; vectors: string[]; package?: string }[] }
const expected = JSON.parse(readFileSync(F('gates/EXPECTED.json'), 'utf8')) as Expected;
// one statement with two proofs: what the baked fixtures are built for
const statements = expected.entries.find((e) => e.id === 'baked-ok')!.vectors.map(vector);
const foreign = [{ vector: vector('m1-s7-1-Z128_cap5'), kind: 'other-tree' as const }, { vector: vector('m1-x0-cap0-Z128_cap0'), kind: 'other-set' as const }];

// ---------------------------------------------------------------------------------------------
// the generator
// ---------------------------------------------------------------------------------------------

const SECTIONS: VectorSection[] = [
  { name: 'root.a', at: 0, len: 64, unit: 'digest' },
  { name: 'ood[0]', at: 64, len: 48, unit: 'ext' },
  { name: 'pow.none', at: 112, len: 0, unit: 'pow' },
  { name: 'pow.q', at: 112, len: 8, unit: 'pow' },
  { name: 'rows', at: 120, len: 40, unit: 'lane' },
  { name: 'sib.count', at: 160, len: 2, unit: 'count' },
  { name: 'blob', at: 162, len: 3, unit: 'bytes' },
];
// lanes: small values, and p - 1 in the first lane of `rows` (adding 1 must wrap to 0, not to p)
const SMALL = (() => {
  const proof = new Uint8Array(165);
  for (let i = 0; i < 64; i++) proof[i] = i + 1;
  for (let k = 0; k < 6; k++) proof[64 + 8 * k] = k + 2;
  proof[112] = 0xff;
  proof.set(hexToBytes('00000000ffffffff'), 120);
  for (let k = 1; k < 5; k++) proof[120 + 8 * k] = 10 + k;
  proof.set([3, 0, 9, 9, 9], 160);
  return bytesToHex(proof);
})();

test('proof cases: one value-changing mutation per unit, placed by sections and unit', () => {
  const { cases, skipped } = proofCases(0, 'p3b-v1', SMALL, SECTIONS, 'full');
  assert.deepEqual(skipped.map((s) => s.section), ['pow.none', 'sib.count']);
  // 2 digests, 6 lanes of the ext section, 1 PoW witness, 5 lanes, 3 bytes; and 5 non-canonical lanes
  assert.equal(cases.length, 2 + 6 + 1 + 5 + 3 + 5);
  assert.equal(new Set(cases.map((c) => c.id)).size, cases.length);
  const orig = hexToBytes(SMALL);
  for (const c of cases) {
    assert.equal(c.kind, 'proof');
    if (c.kind !== 'proof') continue;
    const s = SECTIONS.find((x) => c.at >= x.at && c.at < x.at + x.len)!;
    const was = bytesToHex(orig.subarray(c.at, c.at + c.hex.length / 2));
    assert.notEqual(c.hex, was, c.id);
    if (c.family === 'proof:non-canonical-lane') {
      assert.ok(['ext', 'pow', 'lane'].includes(s.unit) && le(c.hex) >= P && (c.at - s.at) % 8 === 0, c.id);
      continue;
    }
    assert.ok(c.at + c.hex.length / 2 <= s.at + s.len, `${c.id} stays inside its section`);
    if (s.unit === 'digest') {
      assert.equal(c.hex.length, 64);
      const diff = hexToBytes(c.hex).reduce((n, x, i) => n + (x ^ hexToBytes(was)[i]!).toString(2).replaceAll('0', '').length, 0);
      assert.equal(diff, 1, `${c.id}: one bit`);
    } else if (s.unit === 'bytes') {
      assert.equal(c.hex.length, 2);
    } else {
      // a lane: canonical, and another residue mod p
      assert.equal(c.hex.length, 16);
      assert.ok(le(c.hex) < P, `${c.id}: canonical`);
      assert.notEqual(le(c.hex), le(was));
    }
  }
  const at = (id: string) => { const c = cases.find((x) => x.id === id)!; assert.ok(c && c.kind === 'proof', id); return c.kind === 'proof' ? le(c.hex) : -1n; };
  assert.equal(at('r0/proof/pow.q#0'), 0x100n, 'a PoW witness is incremented');
  assert.equal(at('r0/proof/rows#0'), 0n, 'p - 1 plus 1 is 0, not p');
  assert.equal(at('r0/proof/rows#1'), (11n + P - 1n) % P, 'the second lane gets another delta');
  assert.equal(at('r0/proof/ood[0]#2'), 4n + (1n << 32n));
  assert.deepEqual([...new Set(cases.map((c) => c.family))], ['proof:root.a', 'proof:ood[]', 'proof:pow.q', 'proof:rows', 'proof:blob', 'proof:non-canonical-lane']);

  // light: the first and the last unit of every section
  const light = proofCases(0, 'p3b-v1', SMALL, SECTIONS, 'light').cases.map((c) => c.id.replace('r0/proof/', ''));
  assert.deepEqual(light, ['root.a#0', 'root.a#1', 'ood[0]#0', 'ood[0]#5', 'pow.q#0', 'rows#0', 'rows#4', 'blob#0', 'blob#2',
    'ood[0]#0/non-canonical', 'ood[0]#5/non-canonical', 'pow.q#0/non-canonical', 'rows#0/non-canonical', 'rows#4/non-canonical']);
});

test('proof cases: a vector the generator cannot trust is the harness\'s fault', () => {
  const infra = (f: () => unknown, pattern: RegExp) => assert.throws(f, (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && pattern.test(e.message));
  infra(() => proofCases(0, 'p3b-v1', SMALL, [{ name: 'x', at: 0, len: 12, unit: 'lane' }], 'full'), /not a whole number of 8-byte lane units/);
  infra(() => proofCases(0, 'p3b-v1', 'ffffffffffffffff', [{ name: 'x', at: 0, len: 8, unit: 'lane' }], 'full'), /non-canonical lane/);
  infra(() => proofCases(0, 'other-format', SMALL, SECTIONS, 'full'), /no tamper rules for proof format/);
});

test('proof cases on a real vector: 5,313 field instances, every byte of every non-count section in one of them', () => {
  const NON_CANONICAL = 11 * 2 + 3;   // 11 lane and ext sections, 3 PoW witnesses
  const v = statements[0]!;
  const { cases, skipped } = proofCases(0, v.format, v.proofHex, v.sections, 'full');
  // 1,452 digests, 1,554 extension lanes, 2,304 base lanes, 3 PoW witnesses, 4 counts
  assert.equal(cases.length, 1452 + 1554 + 2304 + 3 + NON_CANONICAL);
  assert.deepEqual(skipped.map((s) => s.reason), ['empty', ...Array(4).fill('a changed count is a container malformed by length')]);
  const covered = new Uint8Array(v.proofHex.length / 2);
  for (const c of cases) if (c.kind === 'proof') covered.fill(1, c.at, c.at + c.hex.length / 2);
  assert.equal(covered.reduce((a, x) => a + x, 0), v.proofHex.length / 2 - 4 * 2);
  assert.equal(proofCases(0, v.format, v.proofHex, v.sections, 'light').cases.length, LIGHT);
});

test('bit-flip positions', () => {
  assert.deepEqual(flipPositions(0, 'full', 7), []);
  assert.deepEqual(flipPositions(1, 'light', 7), [{ byte: 0, bit: 0 }, { byte: 0, bit: 3 }, { byte: 0, bit: 7 }]);
  assert.deepEqual(flipPositions(100, 'light', 7), [{ byte: 0, bit: 0 }, { byte: 50, bit: 3 }, { byte: 99, bit: 7 }]);
  assert.equal(flipPositions(8, 'full', 7).length, 16);
  assert.equal(flipPositions(32, 'full', 7).length, 32);
  // a long push of 8-byte lanes: with stride 7 every byte position of a lane and every bit is reached
  const long = flipPositions(8 * 200, 'full', 7);
  assert.equal(long.length, Math.ceil(1600 / 7) + 1);
  const pairs = new Set(long.map((p) => `${p.byte % 8}.${p.bit}`));
  assert.equal(pairs.size, 64);
  assert.ok(long.some((p) => p.byte === 1599 && p.bit === 7), 'the highest bit of the last byte');
});

test('pushes: decoded with their byte ranges, flipped items are pushed again minimally', () => {
  // OP_0, OP_5, OP_1NEGATE, 1 byte 0x11, 2 bytes, PUSHDATA1 of 76 bytes
  const u = hexToBytes('00' + '55' + '4f' + '0111' + '02abcd' + '4c4c' + 'ee'.repeat(76));
  const items = decodePushes(u);
  assert.deepEqual(items.map((p) => [p.index, p.start, p.end, bytesToHex(p.data).slice(0, 8)]), [[0, 0, 1, ''], [1, 1, 2, '05'], [2, 2, 3, '81'], [3, 3, 5, '11'], [4, 5, 8, 'abcd'], [5, 8, 86, 'eeeeeeee']]);
  // an instruction that is not a push is no item
  assert.deepEqual(decodePushes(hexToBytes('517675')).map((p) => p.index), [0]);

  const cases = pushCases(0, { txs: [{ unlockings: [bytesToHex(u)] }] }, 'full', 7);
  assert.equal(cases.length, 1 + 2 + 2 + 2 + 4 + (Math.ceil(76 / 7) + 1));
  assert.deepEqual(pushOfCase(cases[0]!.id), { tx: 0, input: 0, push: 0 });
  assert.equal(pushOfCase('r0/outputs/extra-output'), null);
  assert.equal(new Set(cases.map((c) => c.id)).size, cases.length);
});

// a one-input entry for editSpec: code OP_DROP OP_DROP OP_1, unlocking <0x11> <0xabcd>
function tiny(): { entry: LoadedEntry; runs: HonestRun[] } {
  const hex = '757551';
  const item = { name: 'D', file: 'code/D.hex', sha256: createHash('sha256').update(hexToBytes(hex)).digest('hex') };
  const entry = loadEntry(F('gates/chain-removable-input'), b, { requireBoardDir: false });
  const plan = { ...entry.plan, code: [item], funding: [{ code: 'D', wrap: 'p2s' as const, valueSats: 5000n }, { code: 'D', wrap: 'p2s' as const, valueSats: 5000n }] };
  const outputs: OutputJson[] = [{ lockingBytecode: '76a914' + '11'.repeat(20) + '88ac', valueSatoshis: '1000' }];
  const run = (second: string): HonestRun => ({ name: second, request: { proofHex: '00', publicValues: [], outputs }, encoded: { txs: [{ unlockings: ['011102abcd', second] }] } });
  return { entry: { ...entry, plan, code: new Map([['D', hexToBytes(hex)]]) }, runs: [run('011202abcd'), run('011302abcd')] };
}

test('edits: flip, drop, add, swap and mixing build what they say', () => {
  const { entry, runs } = tiny();
  const honest = runs.map((r) => buildRun(entry, b, r.request.outputs, r.encoded));
  const tx = (edits: Parameters<typeof editSpec>[2], run = 0) => assembleRun(editSpec(honest, run, edits)).txs[0]!;
  const unlockings = (t: ReturnType<typeof tx>) => t.transaction.inputs.map((i) => bytesToHex(i.unlockingBytecode));

  // 0x11 with bit 0 flipped is 0x10: pushed as OP_16, one byte shorter
  assert.deepEqual(unlockings(tx([{ op: 'flip', tx: 0, input: 0, push: 0, byte: 0, bit: 0 }])), ['6002abcd', '011202abcd']);
  assert.deepEqual(unlockings(tx([{ op: 'flip', tx: 0, input: 0, push: 1, byte: 1, bit: 7 }])), ['011102ab4d', '011202abcd']);
  assert.deepEqual(unlockings(tx([{ op: 'item', tx: 0, input: 1, push: 0, hex: '' }])), ['011102abcd', '0002abcd']);
  assert.deepEqual(unlockings(tx([{ op: 'drop', tx: 0, input: 0 }])), ['011202abcd']);
  assert.deepEqual(unlockings(tx([{ op: 'swap', tx: 0, a: 0, b: 1, what: 'unlockings' }])), ['011202abcd', '011102abcd']);
  assert.deepEqual(unlockings(tx([{ op: 'unlockingFrom', tx: 0, input: 1, run: 1 }])), ['011102abcd', '011302abcd']);

  const swapped = tx([{ op: 'swap', tx: 0, a: 0, b: 1, what: 'inputs' }]);
  assert.deepEqual(swapped.transaction.inputs.map((i) => i.outpointIndex), [1, 0]);
  assert.deepEqual(unlockings(swapped), ['011202abcd', '011102abcd']);

  const added = tx([{ op: 'add', tx: 0, at: 'last' }]);
  assert.equal(added.transaction.inputs.length, 3);
  assert.deepEqual([added.sources[2]!.from, added.sources[2]!.code, bytesToHex(added.sourceOutputs[2]!.lockingBytecode)], ['extra:1', '(harness)', '51']);
  assert.notDeepEqual(added.transaction.inputs[2]!.outpointTransactionHash, added.transaction.inputs[0]!.outpointTransactionHash);
  const copied = tx([{ op: 'add', tx: 0, at: 'first', copyOf: 1 }]);
  assert.deepEqual(unlockings(copied), ['011202abcd', '011102abcd', '011202abcd']);
  assert.deepEqual(copied.sourceOutputs[0], honest[0]!.txs[0]!.sourceOutputs[1]);

  // an edit that names nothing is refused, the honest spec is never changed
  assert.throws(() => editSpec(honest, 0, [{ op: 'flip', tx: 0, input: 0, push: 7, byte: 0, bit: 0 }]), RangeError);
  assert.throws(() => editSpec(honest, 0, [{ op: 'drop', tx: 0, input: 2 }]), RangeError);
  assert.deepEqual(unlockings(assembleRun(honest[0]!.spec).txs[0]!), ['011102abcd', '011202abcd']);
});

test('judge: a tamper is rejected by one false input, accepted only when every input is true', () => {
  const { entry, runs } = tiny();
  const vm = freeVm();
  const honest = runs.map((r) => buildRun(entry, b, r.request.outputs, r.encoded));
  assert.deepEqual(judge(vm, null, honest[0]!), { outcome: 'accepted', partial: [0] });
  assert.deepEqual(judge(vm, honest[0]!, honest[0]!), { outcome: 'accepted', partial: [] }, 'an unchanged transaction is the accepted one');
  // the script drops both items unread: a flipped item is accepted, an input with one item less is not
  assert.equal(judge(vm, honest[0]!, assembleRun(editSpec(honest, 0, [{ op: 'flip', tx: 0, input: 1, push: 0, byte: 0, bit: 1 }]))).outcome, 'accepted');
  const short = { ...honest[0]!.spec, txs: [{ ...honest[0]!.spec.txs[0]!, inputs: [honest[0]!.spec.txs[0]!.inputs[0]!, { ...honest[0]!.spec.txs[0]!.inputs[1]!, unlocking: hexToBytes('0112') }] }] };
  const j = judge(vm, honest[0]!, assembleRun(short));
  assert.equal(j.outcome, 'rejected');
  assert.deepEqual(j.outcome === 'rejected' && [j.tx, j.input], [0, 1]);
});

test('output cases: value, recipient, extra output and token, for outputs with and without a token', () => {
  const plain: OutputJson = { lockingBytecode: '76a914' + '11'.repeat(20) + '88ac', valueSatoshis: '1000' };
  const token: OutputJson = { ...plain, valueSatoshis: '0', token: { category: '22'.repeat(32), capability: 'none', commitment: '0a', amount: '5' } };
  const what = (outputs: OutputJson[]) => outputCases(0, 0, outputs).map((c) => c.id.replace('r0/outputs/', ''));
  assert.deepEqual(what([plain]), ['o0.value+1', 'o0.value-1', 'o0.recipient', 'o0.token-added-fungible', 'o0.token-added-nft', 'extra-output']);
  assert.deepEqual(what([plain, token]).slice(5), ['o1.value+1', 'o1.recipient', 'o1.token-removed', 'o1.token-category', 'o1.token-amount+1', 'o1.token-capability', 'o1.token-commitment', 'extra-output', 'last-output-removed', 'outputs-0-1-swapped']);
  // every case changes the outputs
  for (const outputs of [[plain], [plain, token]]) {
    for (const c of outputCases(0, 0, outputs)) {
      assert.ok(c.kind === 'edit' && c.edits[0]!.op === 'outputs');
      if (c.kind === 'edit' && c.edits[0]!.op === 'outputs') assert.notDeepEqual(c.edits[0]!.outputs, outputs, c.id);
    }
  }
  assert.equal(TAMPER_CATEGORY.length, 64);
});

test('statement cases: NF changed, proof A with statement B only where the statements differ, foreign proofs', () => {
  const [a, a2, p1] = [statements[0]!, statements[1]!, vector('m1-x0-p1-Z128_cap5')];
  const run = (v: StarkVector): HonestRun => honestRun(v, { txs: [] });
  const foreignProofs: ForeignProof[] = foreign.map(({ vector: v, kind }) => ({ name: `v${v.index}`, kind, request: requestOf(v) }));
  const cases = statementCases(a.statement, a.format, [run(a), run(a2), run(p1)], foreignProofs);
  assert.equal(cases.filter((c) => c.family === 'statement:nf-changed').length, 12);
  for (const c of cases) {
    if (c.kind !== 'request' || c.family !== 'statement:nf-changed') continue;
    const r = 'run' in c.proof ? c.proof.run : -1;
    const base = [a, a2, p1][r]!.publicValues;
    const changed = c.publicValues!.map((x, i) => (x === base[i] ? -1 : i)).filter((i) => i >= 0);
    assert.equal(changed.length, 1);
    assert.ok(changed[0]! >= 4 && changed[0]! < 8, 'only an NF lane changes');
    assert.ok(BigInt(c.publicValues![changed[0]!]!) < P);
  }
  // runs 0 and 1 are two proofs of one statement: proof 0 with statement 1 would be a valid run, so each
  // is paired with run 2, and run 2 with run 0
  assert.deepEqual(cases.filter((c) => c.family === 'statement:proof-A-statement-B').map((c) => c.id), ['r0/statement/with-statement-of-r2', 'r1/statement/with-statement-of-r2', 'r2/statement/with-statement-of-r0']);
  // an NF lane that is not below p: every bit set, one case per lane and run; an encoder may refuse it
  const high = cases.filter((c) => c.family === 'statement:nf-out-of-range');
  assert.equal(high.length, 12);
  for (const c of high) {
    assert.ok(c.kind === 'request' && c.mayRefuse && c.reference);
    if (c.kind !== 'request') continue;
    const base = [a, a2, p1]['run' in c.proof ? c.proof.run : -1]!.publicValues;
    const changed = c.publicValues!.map((x, i) => (x === base[i] ? -1 : i)).filter((i) => i >= 0);
    assert.deepEqual([changed.length, changed[0]! >= 4 && changed[0]! < 8, c.publicValues![changed[0]!]], [1, true, (2n ** 64n - 1n).toString()]);
  }
  const f = cases.filter((c) => c.id.startsWith('foreign/'));
  assert.deepEqual(f.map((c) => [c.family, c.kind === 'request' && c.mayRefuse]), [['statement:other-tree', false], ['statement:other-set', true]]);
  // no statement layout: no witness-public-value case, the rest stays
  assert.equal(statementCases('unknown/X1', a.format, [run(a)], []).length, 0);
});

test('defective proofs: one case each, a family per kind, never refusable, checked by the reference, and compared with the honest run of their statement', () => {
  const pub = loadPublicSet(b, 'Z128+cap=5');
  const run = (v: StarkVector): HonestRun => honestRun(v, { txs: [] });
  const defects = defectProofs('public/00', pub.defects);
  assert.equal(defects.length, 8);
  // runs 1 and 0 of the package: the defects' statement is that of public vector 0, which is run 1 here
  const cases = statementCases(pub.vectors[0]!.statement, pub.vectors[0]!.format, [run(pub.vectors[1]!), run(pub.vectors[0]!)], defects).filter((c) => c.id.startsWith('defect/'));
  assert.deepEqual(cases.map((c) => [c.id, c.family]), [
    ['defect/public/00/witness#0', 'proof:defect-witness'], ['defect/public/00/witness#1', 'proof:defect-witness'], ['defect/public/00/witness#2', 'proof:defect-witness'],
    ['defect/public/00/pow-batch', 'proof:defect-pow-batch'], ['defect/public/00/pow-commit', 'proof:defect-pow-commit'], ['defect/public/00/pow-query', 'proof:defect-pow-query'],
    ['defect/public/00/fold', 'proof:defect-fold'], ['defect/public/00/deep', 'proof:defect-deep'],
  ]);
  for (const c of cases) {
    assert.ok(c.kind === 'request' && !c.mayRefuse && c.reference, c.id);
    if (c.kind !== 'request') continue;
    assert.deepEqual(c.differFrom, [1], 'the honest run of the same statement');
    assert.equal(c.publicValues, undefined, 'the statement is not changed: it is true');
  }
  assert.equal(defectFamily('witness#12'), 'proof:defect-witness');
  assert.equal(defectFamily('pow-query'), 'proof:defect-pow-query');
});

test('length, depth and swap cases: placed by the pushes of the unlockings', () => {
  // input 0: items of 2, 2, 1 and 0 bytes. input 1: 2, 3 and 1 bytes. input 2: 2 bytes.
  const encoded = { txs: [{ unlockings: ['02aaaa' + '02bbbb' + '0177' + '00', '02cccc' + '03dddddd' + '0177', '02aaaa'] }] };
  const shape = shapeCases(0, encoded);
  assert.deepEqual(shape.filter((c) => c.id.includes('.i0.')).map((c) => [c.id.replace('r0/shape/t0.i0.', ''), c.kind === 'edit' && c.edits[0]!.op === 'item' && c.edits[0]!.hex]),
    [['p0/shorter', 'aa'], ['p0/longer', 'aaaa00'], ['p1/shorter', 'bb'], ['p1/longer', 'bbbb00'], ['p2/shorter', ''], ['p2/longer', '7700'], ['p3/longer', '00']]);
  assert.deepEqual(shape.filter((c) => c.family === 'tx:stack-depth').map((c) => c.id), ['r0/depth/t0.i0/item-under', 'r0/depth/t0.i1/item-under', 'r0/depth/t0.i2/item-under']);
  assert.equal(shape.filter((c) => c.family === 'tx:push-length').length, 7 + 6 + 2);
  for (const c of shape) assert.deepEqual(c.family === 'tx:push-length' ? pushOfCase(c.id) !== null : pushOfCase(c.id) === null, true, c.id);
  // swaps: equal length and different bytes only. Inside input 0: items 0 and 1. Between inputs, at the
  // same index: i0.p0~i1.p0 (aaaa, cccc); i0.p1 and i1.p1 differ in length; i0.p2 and i1.p2 are equal bytes;
  // i0.p0~i2.p0 are equal bytes; i1.p0~i2.p0 (cccc, aaaa).
  const ids = (mode: 'full' | 'light') => swapCases(0, encoded, mode).map((c) => c.id.replace('r0/swap/t0.', ''));
  assert.deepEqual(ids('full'), ['i0.p0~i0.p1', 'i0.p0~i1.p0', 'i1.p0~i2.p0']);
  assert.deepEqual(ids('light'), ['i0.p0~i0.p1', 'i0.p0~i1.p0', 'i1.p0~i2.p0']);
  const far = { txs: [{ unlockings: ['02aaaa', '02aaaa', '02bbbb'] }] };
  assert.deepEqual([swapCases(0, far, 'full').map((c) => c.id), swapCases(0, far, 'light').map((c) => c.id)], [['r0/swap/t0.i0.p0~i2.p0', 'r0/swap/t0.i1.p0~i2.p0'], ['r0/swap/t0.i1.p0~i2.p0']]);
  assert.deepEqual(pushesOfSwap('r0/swap/t0.i1.p0~i2.p3'), [{ tx: 0, input: 1, push: 0 }, { tx: 0, input: 2, push: 3 }]);
  assert.equal(pushesOfSwap('r0/flip/t0.i1.p0/b0.0'), null);
});

test('the harness coin of the foreign-coin tamper accepts every push-only unlocking', () => {
  const vm = freeVm();
  const { entry, runs } = tiny();
  const base = buildRun(entry, b, runs[0]!.request.outputs, runs[0]!.encoded).spec;
  // nothing, an empty item, small numbers, several items, a 10,000-byte item, 300 items
  for (const unlocking of ['', '00', '51', '4f', '0000', '02aaaa' + '00' + '51', '4d1027' + 'ab'.repeat(10_000) + '0177', Array.from({ length: 300 }, () => '0177').join('')]) {
    const spec = { ...base, txs: [{ verdict: true, outputs: base.txs[0]!.outputs, inputs: [{ source: { kind: 'extra' as const, outpointIndex: 1, output: { lockingBytecode: ANY_UNLOCKING, valueSatoshis: 5000n } }, unlocking: hexToBytes(unlocking) }] }] };
    assert.deepEqual(judge(vm, null, assembleRun(spec)), { outcome: 'accepted', partial: [0] }, `unlocking ${unlocking.slice(0, 20)}`);
  }
});

test('edits: an item under the stack, and a coin of the harness in the place of an input\'s own', () => {
  const { entry, runs } = tiny();
  const honest = runs.map((r) => buildRun(entry, b, r.request.outputs, r.encoded));
  const under = assembleRun(editSpec(honest, 0, [{ op: 'under', tx: 0, input: 1, hex: '' }])).txs[0]!;
  assert.deepEqual(under.transaction.inputs.map((i) => bytesToHex(i.unlockingBytecode)), ['011102abcd', '00' + '011202abcd']);
  const foreignCoin = assembleRun(editSpec(honest, 0, [{ op: 'foreignCoin', tx: 0, input: 1 }])).txs[0]!;
  // the unlocking and the value stay; the locking and the outpoint are the harness's
  assert.deepEqual(foreignCoin.transaction.inputs.map((i) => bytesToHex(i.unlockingBytecode)), ['011102abcd', '011202abcd']);
  assert.deepEqual(foreignCoin.sourceOutputs[1], { ...honest[0]!.txs[0]!.sourceOutputs[1]!, lockingBytecode: ANY_UNLOCKING });
  assert.deepEqual(foreignCoin.sourceOutputs[0], honest[0]!.txs[0]!.sourceOutputs[0]);
  assert.notDeepEqual(foreignCoin.transaction.inputs[1]!.outpointTransactionHash, honest[0]!.txs[0]!.transaction.inputs[1]!.outpointTransactionHash);
  assert.equal(foreignCoin.sources[1]!.code, '(harness)');
  assert.throws(() => editSpec(honest, 0, [{ op: 'foreignCoin', tx: 0, input: 2 }]), RangeError);
});

test('the limit-free VM stops an evaluation at 100 times the regime\'s limits, and that is not a rejection', async () => {
  const vm = freeVm();
  const { entry, runs } = tiny();
  const base = buildRun(entry, b, runs[0]!.request.outputs, runs[0]!.encoded).spec;
  const coin = (locking: string, unlocking = '') => assembleRun({ ...base, txs: [{ verdict: true, outputs: base.txs[0]!.outputs, inputs: [{ source: { kind: 'extra' as const, outpointIndex: 1, output: { lockingBytecode: hexToBytes(locking), valueSatoshis: 5000n } }, unlocking: hexToBytes(unlocking) }] }] });
  const outcome = (locking: string, unlocking = '') => { const j = judge(vm, null, coin(locking, unlocking)); return [j.outcome, j.outcome === 'accepted' ? '' : j.error] as const; };
  // OP_1 <n> OP_BEGIN OP_SWAP OP_DUP OP_CAT OP_SWAP OP_1SUB OP_DUP OP_NOT OP_UNTIL OP_DROP OP_SIZE OP_NIP: an item of 2^n bytes
  const doubling = (n: number) => '51' + '01' + n.toString(16).padStart(2, '0') + '657c767e7c8c7691667582' + '77';
  assert.equal(outcome(doubling(17))[0], 'accepted');   // 131,072 bytes: over the regime's 10,000, within the limit-free VM's
  // 2^24 bytes is over the 1,000,000 of one item; the same script is far over its op-cost on the regime's VM
  const big = outcome(doubling(24));
  assert.equal(big[0], 'stopped');
  assert.match(big[1], /^Program attempted to push a stack item that exceeded the maximum stack item length\./);
  assert.equal(FREE_VM_LIMITS.maximumStackItemLength, 1_000_000);
  // OP_BEGIN OP_0 OP_UNTIL: a loop without end stops at the op-cost budget, (41 + 0) x 80,000
  const loop = outcome('650066' + '51');
  assert.equal(loop[0], 'stopped');
  assert.match(loop[1], /operation cost density limit\. Maximum operation cost: 3280000 /);
  // hashing: 2,000 SHA-256 calls pass (100 times the relay limit of 20), 2,100 do not
  assert.equal(outcome('51' + 'a8'.repeat(2000))[0], 'accepted');
  const hashing = outcome('51' + 'a8'.repeat(2100));
  assert.equal(hashing[0], 'stopped');
  assert.match(hashing[1], /hashing density limit/);
  // a failed check is a rejection, as before: OP_0; a failed OP_VERIFY; a number that is not minimal
  for (const failing of ['00', '0069' + '51', '020100' + '8c']) {
    const [o, error] = outcome(failing);
    assert.equal(o, 'rejected', failing);
    assert.equal(isResourceLimitError(error), false, error);
  }
  // an accepted run is far below every limit: the baked fixture, on the limit-free and on the regime's VM
  const baked = loadEntry(F('gates/baked-ok'), b, { requireBoardDir: false });
  const answers = expectEncodings((await encodeChecked(baked.dir, statements.map(requestOf), sandbox)).outcomes);
  const honest = buildRun(baked, b, statements[0]!.outputs, answers[0]!);
  assert.equal(judge(vm, null, honest).outcome, 'accepted');
  const t = honest.txs[0]!;
  assert.equal(regimeVms('bch-2026').consensus.stateSuccess(regimeVms('bch-2026').consensus.evaluate({ inputIndex: 0, sourceOutputs: t.sourceOutputs, transaction: t.transaction })), true);
});

test('a tamper that only a limit stops is a finding of its own, not a rejection and not a malleable push', async () => {
  const rep = rejectReport(await fixtureRun('reject-only-a-limit-stops-it'));
  // the pushed number 1 (push 1), two runs. Changed to 9 or to -1 (two of the three bit flips) and to
  // nothing (one byte shorter) the script loops until the limit-free VM stops it. Changed to 00 or to
  // 0100 it is not a minimal number: a check rejects it.
  assert.deepEqual(rep.byFamily['tx:push-bit-flip'], { cases: 12, rejected: 8, accepted: 0, refused: 0, sameBytes: 0, skipped: 0, stopped: 4 });
  assert.deepEqual(rep.byFamily['tx:push-length'], { cases: 8, rejected: 6, accepted: 0, refused: 0, sameBytes: 0, skipped: 0, stopped: 2 });
  assert.deepEqual(rep.malleablePushes, []);
  assert.equal(rep.findings.length, 6);
  for (const f of rep.findings) assert.match(f.detail, /^tamper r\d\/(flip|shape)\/t0\.i0\.p1\/\S+ is not rejected by a check: transaction 0 input 0 reached a limit of the limit-free VM \(100 times the regime's\) and was stopped \(Program attempted an operation that would exceed the operation cost density limit/);
  // every other family is rejected by a check and has no `stopped` count
  for (const [f, c] of Object.entries(rep.byFamily)) if (f !== 'honest' && !/push-(bit-flip|length)/.test(f)) assert.deepEqual([c.rejected + c.skipped, c.stopped], [c.cases, undefined], f);
});

test('a script that does not check the size of an item, and one that does not bind two items to their places', async () => {
  const length = rejectReport(await fixtureRun('reject-push-length-unchecked'));
  // the 32-byte hash, two runs: one byte longer is accepted, one byte shorter and every bit flip are rejected
  assert.deepEqual(length.malleablePushes, [{ tx: 0, input: 0, push: 0, declared: false, acceptedFlips: 0, triedFlips: 6, acceptedLengths: 2, triedLengths: 4, bytes: 33 }]);
  assert.deepEqual(length.byFamily['tx:push-length'], { cases: 4, rejected: 2, accepted: 2, refused: 0, sameBytes: 0, skipped: 0 });
  assert.equal(length.findings.length, 1);
  const swap = rejectReport(await fixtureRun('reject-pushes-can-be-swapped'));
  assert.deepEqual(swap.byFamily['tx:push-swap'], { cases: 2, rejected: 0, accepted: 2, refused: 0, sameBytes: 0, skipped: 0 });
  assert.deepEqual(swap.findings.map((f) => f.detail), ['tamper r0/swap/t0.i0.p0~i0.p1 is accepted by every transaction', 'tamper r1/swap/t0.i0.p0~i0.p1 is accepted by every transaction']);
  for (const f of ['tx:push-bit-flip', 'tx:push-length', 'tx:stack-depth']) assert.equal(swap.byFamily[f]!.rejected, swap.byFamily[f]!.cases, f);
  assert.deepEqual(swap.malleablePushes, []);
});

// ---------------------------------------------------------------------------------------------
// the reference verifier
// ---------------------------------------------------------------------------------------------

test('the reference verifier is the pinned file', () => {
  const src = JSON.parse(readFileSync(F('../reference/p3b-v1/SOURCE.json'), 'utf8')) as { sha256: string };
  assert.equal(createHash('sha256').update(readFileSync(F('../reference/p3b-v1/verify-batch.mjs'))).digest('hex'), src.sha256);
  // the same file the baseline entry carries for its encoder
  const lib = JSON.parse(readFileSync(`${BASELINE}/SOURCE.json`, 'utf8')) as { lib: { file: string; sha256: string }[] };
  assert.equal(lib.lib.find((x) => x.file.endsWith('verify-batch.mjs'))!.sha256, src.sha256);
});

test('the reference verifier accepts every fixture proof of the set and rejects every light proof-level tamper', async () => {
  const ref = await loadReference(reference);
  for (const name of ['m1-s7-0-Z128_cap5', 'm1-s7-1-Z128_cap5', 'm1-s7-2-Z128_cap5', 'm1-x0-seed2-Z128_cap5', 'm1-x0-p1-Z128_cap5', 'm1-x0-p2-Z128_cap5', 'm1-x0-p3-Z128_cap5']) {
    const v = vector(name);
    assert.deepEqual(ref.verify(v.publicValues, hexToBytes(v.proofHex)), { accept: true }, name);
  }
  // a proof under another set is not a proof under this verifying key
  const cap0 = vector('m1-x0-cap0-Z128_cap0');
  assert.equal(ref.verify(cap0.publicValues, hexToBytes(cap0.proofHex)).accept, false);

  const v = statements[0]!;
  const proof = hexToBytes(v.proofHex);
  const { cases } = proofCases(0, v.format, v.proofHex, v.sections, 'light');
  for (const c of cases) {
    if (c.kind !== 'proof') continue;
    const t = proof.slice();
    t.set(hexToBytes(c.hex), c.at);
    assert.equal(ref.verify(v.publicValues, t).accept, false, c.id);
  }
  // a changed NF, and a wrong number of public values
  const nf = v.publicValues.slice();
  nf[4] = (BigInt(nf[4]!) + 1n).toString();
  assert.equal(ref.verify(nf, proof).accept, false);
  assert.equal(ref.verify(v.publicValues.slice(1), proof).accept, false);
});

test('the sections and units of the vectors agree with the wire format as the reference parser reads it', async () => {
  // The tamper generator trusts `sections` and `unit`. The exporter of the fixture assigned the units from
  // section names. This derives the same map from the wire format alone (verifying key + parser).
  const ref = await loadReference(reference);
  for (const v of [statements[0]!, statements[1]!, vector('m1-s7-2-Z128_cap5'), vector('m1-x0-p3-Z128_cap5')]) {
    const proof = hexToBytes(v.proofHex);
    const fromFormat: string[] = [];
    for (const e of ref.elements(proof)) {
      if (e.kind === 'ext') for (let o = 0; o < e.len; o += 8) fromFormat.push(`lane@${e.at + o}`);
      else fromFormat.push(`${e.kind === 'base' ? 'lane' : e.kind}@${e.at}+${e.kind === 'base' ? '' : e.len}`.replace(/\+$/, ''));
    }
    const fromSections: string[] = [];
    for (const s of v.sections) {
      const size = s.unit === 'digest' ? 32 : s.unit === 'count' ? 2 : 8;
      for (let o = 0; o < s.len; o += size) fromSections.push(s.unit === 'lane' || s.unit === 'ext' ? `lane@${s.at + o}` : `${s.unit}@${s.at + o}+${size}`);
    }
    assert.deepEqual(fromSections, fromFormat, `vector ${v.index}`);
    // and the generator makes exactly one value-changing case per element that is not a count
    const cases = proofCases(0, v.format, v.proofHex, v.sections, 'full').cases.filter((c) => c.family !== 'proof:non-canonical-lane');
    assert.equal(cases.length, fromFormat.filter((x) => !x.startsWith('count@')).length);
  }
  const cap0 = vector('m1-x0-cap0-Z128_cap0');
  assert.throws(() => ref.elements(hexToBytes(cap0.proofHex)), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure');
});

test('a missing verifying key or an unknown format is the harness\'s fault', async () => {
  for (const cfg of [{ format: 'p3b-v1', vkPath: F('layout-a/vk/none.json') }, { format: 'p9', vkPath: VK }]) {
    await assert.rejects(loadReference(cfg), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && e.gate === 'reject');
  }
});

// ---------------------------------------------------------------------------------------------
// G-reject: the fixtures
// ---------------------------------------------------------------------------------------------

const pipeline = new Map<string, Promise<PipelineResult>>();
/** A gate fixture through every gate, light sweep, with the reference verifier and the foreign proofs. */
function fixtureRun(id: string): Promise<PipelineResult> {
  let p = pipeline.get(id);
  if (!p) {
    const entry = loadEntry(F(`gates/${id}`), b, { requireBoardDir: false });
    assert.deepEqual(expected.entries.find((e) => e.id === id)!.vectors, expected.entries.find((e) => e.id === 'baked-ok')!.vectors);
    p = evaluateEntry(entry, b, statements, { sandbox, threads: 3, foreign, reference, fullRuns: 0 });
    pipeline.set(id, p);
  }
  return p;
}
const rejectReport = (r: PipelineResult) => r.reports.find((x) => x.gate === 'reject') as RejectReport;

for (const e of expected.entries.filter((x) => x.gate === 'reject' && !x.package)) {
  test(`fixture ${e.id} fails at G-reject and at no earlier gate (${e.why})`, async () => {
    const r = await fixtureRun(e.id);
    assert.deepEqual(r.reports.map((x) => [x.gate, x.passed]), [['accept', true], ['standard', true], ['opcost', true], ['chain', true], ['reject', false]]);
    assert.equal(r.failure?.gate, 'reject');
    assert.ok(r.failure!.findings.some((f) => new RegExp(e.match!).test(f.detail)), `no finding matches /${e.match}/: ${r.failure!.findings.slice(0, 3).map((f) => f.detail).join(' | ')}`);
  });
}

test('an encoder that refuses: every tamper that goes through the encoder is a finding, the others are still judged', async () => {
  const rep = rejectReport(await fixtureRun('reject-encoder-refuses'));
  const proof = Object.entries(rep.byFamily).filter(([f]) => f.startsWith('proof:'));
  assert.ok(proof.length >= 19);
  for (const [f, c] of proof) assert.equal(c.refused, c.cases, f);
  assert.equal(rep.byFamily['statement:nf-changed']!.refused, 8);
  assert.equal(rep.byFamily['statement:other-tree']!.refused, 1);
  // a proof under another set may be refused: that one is not a finding
  assert.deepEqual([rep.byFamily['statement:other-set']!.refused, rep.byFamily['statement:other-set']!.skipped], [0, 1]);
  assert.equal(rep.byFamily['tx:verdict-outputs']!.rejected, rep.byFamily['tx:verdict-outputs']!.cases);
  assert.equal(rep.findings.length + rep.findingsOmitted, 2 * LIGHT + 8 + 1);
});

test('an encoder that ignores a field: exactly the tampers of that field are findings', async () => {
  const rep = rejectReport(await fixtureRun('reject-encoder-ignores-field'));
  assert.deepEqual(rep.findings.map((f) => f.detail.match(/tamper (\S+) encodes to the bytes of an honest run/)?.[1]),
    ['r0/proof/pow.query#0', 'r0/proof/pow.query#0/non-canonical', 'r1/proof/pow.query#0', 'r1/proof/pow.query#0/non-canonical']);
  assert.deepEqual(rep.byFamily['proof:pow.query'], { cases: 2, rejected: 0, accepted: 0, refused: 0, sameBytes: 2, skipped: 0 });
  assert.equal(rep.byFamily['proof:non-canonical-lane']!.sameBytes, 2);
  // the reference verifier rejected these four as well: they are invalid proofs that never reached Script
  // (checked by it: the proof-level cases, 4 changed NF lanes and 4 NF lanes out of range per run)
  assert.equal(rep.referenceChecked, 2 * LIGHT + 8 + 8);
});

test('an unchecked push: a finding unless claims.json lists it, and then its bytes are reported', async () => {
  const undeclared = rejectReport(await fixtureRun('reject-undeclared-push'));
  assert.equal(undeclared.findings.length, 1);
  // the 4-byte item, two runs: three bit flips each, and the item one byte shorter and one byte longer
  assert.deepEqual(undeclared.malleablePushes, [{ tx: 0, input: 0, push: 0, declared: false, acceptedFlips: 6, triedFlips: 6, acceptedLengths: 4, triedLengths: 4, bytes: 5 }]);
  assert.equal(undeclared.malleableBytes, 0);
  // the hash push next to it is checked: all of its flips are rejected
  assert.equal(undeclared.byFamily['tx:push-bit-flip']!.rejected, 2 * 3);

  const declared = await fixtureRun('reject-declared-push');
  assert.equal(declared.failure, null);
  const rep = rejectReport(declared);
  assert.deepEqual(rep.malleablePushes, [{ tx: 0, input: 0, push: 0, declared: true, reason: 'Fixture: a padding item the script drops unread.', acceptedFlips: 6, triedFlips: 6, acceptedLengths: 4, triedLengths: 4, bytes: 5 }]);
  assert.equal(rep.malleableBytes, 5);
});

test('a listed malleable push that no run has is a finding', async () => {
  const entry = loadEntry(F('gates/baked-ok'), b, { requireBoardDir: false });
  const claims = { ...entry.claims, malleablePushes: [{ tx: 0, input: 0, push: 4, reason: 'not there' }] };
  const r = await evaluateEntry({ ...entry, claims }, b, statements, { sandbox, threads: 1, fullRuns: 0 });
  assert.equal(r.failure?.gate, 'reject');
  assert.match(r.failure!.findings[0]!.detail, /lists push 4 of transaction 0 input 0 as malleable, but no run has that push/);
});

test('the baked entry passes every gate built so far (the fresh statements are what fails it)', async () => {
  const r = await fixtureRun('baked-ok');
  assert.equal(r.failure, null, JSON.stringify(r.failure?.findings.slice(0, 2)));
  const rep = rejectReport(r);
  assert.equal(rep.passed, true);
  assert.equal(rep.byFamily['honest']!.accepted, 2);
  for (const [f, c] of Object.entries(rep.byFamily)) if (f !== 'honest') assert.equal(c.rejected, c.cases, f);
  assert.deepEqual(rep.fullRuns, []);
  assert.deepEqual(rep.malleablePushes, []);
  assert.equal(rep.skippedSections.length, 2 * 5);
});

// ---------------------------------------------------------------------------------------------
// the pool
// ---------------------------------------------------------------------------------------------

test('the pool: worker threads and the inline path give the same results; a no-op "tamper" is caught', async () => {
  const entry = loadEntry(F('gates/baked-ok'), b, { requireBoardDir: false });
  const enc = await encodeChecked(entry.dir, statements.map(requestOf), sandbox);
  const runs = expectEncodings(enc.outcomes).map((e, i) => honestRun(statements[i]!, e));
  const v = statements[0]!;
  const cases: TamperCase[] = [
    { kind: 'honest', id: 'r0/honest', family: 'honest', run: 0 },
    ...proofCases(0, v.format, v.proofHex, v.sections, 'light').cases,
    ...outputCases(0, 0, v.outputs),
    ...pushCases(0, runs[0]!.encoded, 'full', 7),
    // not a tamper: the original bytes of the first lane of the proof
    { kind: 'proof', id: 'r0/proof/no-op', family: 'proof:no-op', run: 0, at: 0, hex: v.proofHex.slice(0, 16) },
  ];
  const ctx: ProcessorContext = { entry, benchmark: b, runs, foreign: [], sandbox };
  const inline = await runCases(ctx, cases, { threads: 1 });
  const pooled = await runCases(ctx, cases, { threads: 3, encodeBatch: 10, editBatch: 7 });
  assert.equal(inline.timing.threads, 1);
  assert.equal(pooled.timing.threads, 3);
  assert.ok(pooled.timing.sandboxes >= 5);
  assert.deepEqual(cases.map((c) => pooled.results.get(c.id)), cases.map((c) => inline.results.get(c.id)));
  assert.equal(inline.results.get('r0/honest')!.outcome, 'accepted');
  // without the reference: the encoder's answer is the honest one, the encoder rule sees it
  assert.equal(inline.results.get('r0/proof/no-op')!.outcome, 'same-bytes');
  // with the reference: it accepts the unchanged proof, so the "tamper" is the generator's mistake
  const checked = await runCases({ ...ctx, reference }, cases, { threads: 2 });
  assert.equal(checked.results.get('r0/proof/no-op')!.outcome, 'reference-accepts');
  for (const c of cases) if (c.id !== 'r0/proof/no-op') assert.deepEqual(checked.results.get(c.id), inline.results.get(c.id), c.id);

  await assert.rejects(runCases(ctx, [cases[0]!, cases[0]!], { threads: 1 }), /two cases share an id/);
});

test('an encoder that breaks a sandbox rule on a tampered proof fails the run as candidate, from a worker too', async () => {
  // the sandbox fixture `exit` ends the process inside encode(): load it as the entry's directory
  const entry = { ...loadEntry(F('gates/baked-ok'), b, { requireBoardDir: false }), dir: F('sandbox/exit') };
  const v = statements[0]!;
  const runs = [honestRun(v, { txs: [{ unlockings: ['51'] }] })];
  const cases = proofCases(0, v.format, v.proofHex, v.sections, 'light').cases;
  for (const threads of [1, 2]) {
    await assert.rejects(runCases({ entry, benchmark: b, runs, foreign: [], sandbox }, cases, { threads, encodeBatch: 8 }),
      (e: unknown) => e instanceof StarkFailure && e.failClass === 'candidate' && e.gate === 'encoder');
  }
});

// ---------------------------------------------------------------------------------------------
// the baseline: layout a'
// ---------------------------------------------------------------------------------------------

const BASELINE = fileURLToPath(new URL('../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const pub = loadPublicSet(b, 'Z128+cap=5');
const t0Reference = { format: 'p3b-v1', vkPath: pub.vkPath };
const t0Foreign = [{ vector: pub.otherTree, kind: 'other-tree' as const }, { vector: pub.otherSet!, kind: 'other-set' as const }];
const t0Defects = [{ name: 'public/00', file: pub.defects }];
const DEFECT_FAMILIES = ['proof:defect-deep', 'proof:defect-fold', 'proof:defect-pow-batch', 'proof:defect-pow-commit', 'proof:defect-pow-query', 'proof:defect-witness'];

test('fixture reject-defective-proof-accepted: every blind tamper is rejected, one defective proof of a true statement is accepted, and that fails G-reject', async () => {
  const e = expected.entries.find((x) => x.id === 'reject-defective-proof-accepted')!;
  assert.equal(e.package, 'Z128+cap=5');
  const entry = loadEntry(F(`gates/${e.id}`), b, { requireBoardDir: false });
  const run = (defects: typeof t0Defects) => evaluateEntry(entry, b, [pub.vectors[0]!], { sandbox, threads: 3, foreign: t0Foreign, defects, reference: t0Reference, fullRuns: 0 });
  // without the defective proofs the entry passes every gate: no blind edit can tell it from a verifier
  const blind = await run([]);
  assert.equal(blind.failure, null, JSON.stringify(blind.failure?.findings.slice(0, 2)));
  assert.equal(rejectReport(blind).defectiveProofs, 0);
  // with them, exactly the one it lists is accepted
  const r = await run(t0Defects);
  assert.deepEqual(r.reports.map((x) => [x.gate, x.passed]), [['accept', true], ['standard', true], ['opcost', true], ['chain', true], ['reject', false]]);
  const rep = rejectReport(r);
  assert.equal(rep.findings.length, 1);
  assert.match(rep.findings[0]!.detail, new RegExp(e.match!));
  assert.match(rep.findings[0]!.detail, /only the PoW check of the query indices rejects it, so the script does not make that check/);
  assert.equal(rep.defectiveProofs, 8);
  assert.deepEqual(DEFECT_FAMILIES.map((f) => [rep.byFamily[f]!.cases, rep.byFamily[f]!.rejected, rep.byFamily[f]!.accepted]), [[1, 1, 0], [1, 1, 0], [1, 1, 0], [1, 1, 0], [1, 0, 1], [3, 3, 0]]);
  for (const [f, c] of Object.entries(rep.byFamily)) if (f !== 'honest' && !f.startsWith('proof:defect-')) assert.equal(c.rejected + c.skipped, c.cases, f);
});

test('the baseline passes the light sweep on three public statements', async () => {
  const entry = loadEntry(BASELINE, b);
  // two statements with one payment (other notes) and one with two payments
  const three = [pub.vectors[0]!, pub.vectors[4]!, pub.vectors[1]!];
  const r = await evaluateEntry(entry, b, three, { sandbox, threads: 6, foreign: t0Foreign, defects: t0Defects, reference: t0Reference, fullRuns: 0 });
  assert.equal(r.failure, null, JSON.stringify(r.failure?.findings.slice(0, 3)));
  const rep = rejectReport(r);
  assert.equal(rep.byFamily['honest']!.accepted, 3);
  // the eight defective proofs of public statement 0 (a true statement): the encoder encodes each, and
  // a check of the script rejects each (three changed trace cells, three PoW sites, the fold, the batching)
  assert.equal(rep.defectiveProofs, 8);
  assert.deepEqual(DEFECT_FAMILIES.map((f) => rep.byFamily[f]), [1, 1, 1, 1, 1, 3].map((n) => ({ cases: n, rejected: n, accepted: 0, refused: 0, sameBytes: 0, skipped: 0 })));
  for (const [f, c] of Object.entries(rep.byFamily)) if (f !== 'honest') assert.equal(c.rejected + c.skipped, c.cases, `${f}: every tamper must be rejected`);
  // proof-level cases per run, and 4 NF lanes per run
  assert.equal(Object.entries(rep.byFamily).filter(([f]) => f.startsWith('proof:')).reduce((a, [, c]) => a + c.cases, 0), 3 * LIGHT + 8);
  assert.equal(rep.byFamily['proof:non-canonical-lane']!.cases, 3 * 25);
  assert.equal(rep.referenceChecked, 3 * LIGHT + 8 + 3 * 4 + 3 * 4);
  assert.deepEqual(['statement:nf-changed', 'statement:proof-A-statement-B', 'statement:other-tree', 'statement:other-set'].map((f) => rep.byFamily[f]!.cases), [12, 3, 1, 1]);
  // an NF lane of 2^64 - 1: the baseline's encoder encodes it, HEAD checks each NF lane < p
  assert.deepEqual(rep.byFamily['statement:nf-out-of-range'], { cases: 12, rejected: 12, accepted: 0, refused: 0, sameBytes: 0, skipped: 0 });
  // 62 pushes per run, three flips each; 6 output cases for one output, 13 for two
  assert.equal(rep.byFamily['tx:push-bit-flip']!.cases, 3 * 62 * 3);
  // every item one byte shorter and one longer; one item under the stack of each of the 12 inputs
  assert.equal(rep.byFamily['tx:push-length']!.cases, 3 * 62 * 2);
  assert.equal(rep.byFamily['tx:stack-depth']!.cases, 3 * 12);
  // items of one length exchanged. Inside an input: HEAD's three 8-byte items (2 pairs) and two 32-byte
  // items (1), and in each of the 8 QRY inputs the blobs and the paths of queries 0-1 and 1-2 (4).
  // Between neighbouring inputs: the 24-byte partial sums of the two CODE inputs, and the 6 items of each
  // of the 7 QRY pairs.
  assert.equal(rep.byFamily['tx:push-swap']!.cases, 3 * (3 + 8 * 4 + 1 + 7 * 6));
  assert.equal(rep.byFamily['tx:verdict-outputs']!.cases, 6 + 6 + 13);
  assert.deepEqual(rep.malleablePushes, []);
  assert.equal(rep.malleableBytes, 0);
  assert.deepEqual(rep.partialCheckTransactions, []);
});

test('a changed token output moves the statement\'s token on the marked funding coin; the baseline still rejects every such case', async () => {
  const entry = loadEntry(BASELINE, b);
  const carrier = entry.plan.funding.findIndex((f) => f.statementTokens);
  assert.ok(carrier >= 0, 'the baseline marks a funding output for the statement\'s token');
  // public statement 3 pays a token (output profile 3), statement 0 does not
  const two = [pub.vectors[3]!, pub.vectors[0]!];
  assert.ok(two[0]!.outputs.some((o) => o.token) && !two[1]!.outputs.some((o) => o.token));
  const answers = expectEncodings((await encodeChecked(entry.dir, two.map(requestOf), sandbox)).outcomes);
  const honest = two.map((v, i) => buildRun(entry, b, v.outputs, answers[i]!));
  const vm = freeVm();
  const carried = (run: number, what: string) => {
    const c = outputCases(run, 0, two[run]!.outputs).find((x) => x.id.endsWith(what));
    assert.ok(c && c.kind === 'edit', what);
    const built = assembleRun(editSpec(honest, run, c.edits));
    // the funding transaction creates every category its outputs carry
    const created = built.funding.transaction.inputs.slice(1).map((i) => bytesToHex(i.outpointTransactionHash));
    assert.deepEqual(created, built.funding.outputs.flatMap((o) => (o.token ? [bytesToHex(o.token.category)] : [])), what);
    assert.equal(judge(vm, honest[run]!, built).outcome, 'rejected', `${what}: CTX binds the token, so Script must reject`);
    return built.funding.outputs[carrier]!.token;
  };
  const j = two[0]!.outputs.findIndex((o) => o.token);
  const t = two[0]!.outputs[j]!.token!;
  assert.equal(bytesToHex(honest[0]!.funding.outputs[carrier]!.token!.category), t.category);
  assert.equal(carried(0, `o${j}.token-removed`), undefined);
  assert.notEqual(bytesToHex(carried(0, `o${j}.token-category`)!.category), t.category);
  assert.equal(carried(0, `o${j}.token-amount+1`)!.amount, BigInt(t.amount ?? '0') + 1n);
  assert.equal(bytesToHex(carried(1, 'o0.token-added-nft')!.category), TAMPER_CATEGORY);
  // a change that is not about tokens leaves the coin as it was
  assert.deepEqual(carried(0, 'o0.value+1'), honest[0]!.funding.outputs[carrier]!.token);
});

test('layout a\' in two transactions: every tamper is rejected at or before the verdict; transaction 0 is a partial check', async () => {
  const entry = loadEntry(F('layout-a-2tx/layout-a-2tx-cap5'), b, { requireBoardDir: false });
  const two = [pub.vectors[0]!, pub.vectors[2]!];
  const r = await evaluateEntry(entry, b, two, { sandbox, threads: 6, foreign: t0Foreign, defects: t0Defects, reference: t0Reference, fullRuns: 0 });
  assert.equal(r.failure, null, JSON.stringify(r.failure?.findings.slice(0, 3)));
  const chain = r.reports.find((x) => x.gate === 'chain') as ChainReport;
  // transaction 0 of the other run is a valid transaction 0. The verdict transaction rejects the mix.
  assert.deepEqual(chain.partialCheckTransactions.map((p) => [p.tx, p.byFamily]), [[0, { 'chain:mix-transaction': 2 }]]);
  const rep = rejectReport(r);
  for (const [f, c] of Object.entries(rep.byFamily)) if (f !== 'honest') assert.equal(c.rejected + c.skipped, c.cases, `${f}: every tamper must be rejected`);
  assert.equal(rep.malleableBytes, 0);
});
