// The statement package and the derivation of statements (HARNESS-CHANGES task 3). Acceptance:
//   - regeneration reproduces the manifest: `pnpm stark:vectors --check` (the whole package, about
//     3 minutes with the prover); prover.test.ts regenerates two files when a prover is found;
//   - every vector validates against the schema, strict form (`validateProvedVector`);
//   - each of the four output profiles appears 6 times;
//   - sets Z128 cap 0, 3, 5 and 7 are present.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { encodeTransactionOutput } from '@bitauth/libauth';
import { loadReference } from './reference.js';
import { outputFromJson } from './run.js';
import {
  checkManifest, deriveStatement, deriveStatements, loadPublicSet, MIN_VALUE, otherTreeStatement, packageDir, PKG, PROFILE_OUTPUT_BYTES, publicSeed, statementsJson,
  validateProvedDefects, validateProvedVector, VALUE_RANGE, type PublicSet,
} from './statements.js';
import { checkDefectsWithReference } from './vectors-gen.js';
import { DEFECT_KINDS, defectBase } from './vectors.js';
import { hexToBytes, loadBenchmark, SchemaError, StarkFailure } from './types.js';

const b = loadBenchmark();
const DIR = packageDir(b, 'private-spend');
const SETS = ['Z128+cap=0', 'Z128+cap=3', 'Z128+cap=5', 'Z128+cap=7'];
const T0_ROOT = ['3641507207672338212', '14608417632614513423', '15668533551871998608', '13199674436785279574'];
const T1_ROOT = ['3864705153946630960', '5014541645508684053', '16523995606452703434', '824584088006278072'];
const loaded = new Map<string, PublicSet>();
const publicSet = (set: string): PublicSet => { if (!loaded.has(set)) loaded.set(set, loadPublicSet(b, set)); return loaded.get(set)!; };

// ---------------------------------------------------------------------------------------------
// derivation
// ---------------------------------------------------------------------------------------------

test('the public seed and statement 0 are the published ones', () => {
  assert.equal(publicSeed().toString('hex'), createHash('sha256').update('verifier.cash/stark/private-spend/public/v1').digest('hex'));
  // known answer, computed here from the definition in SPEC.md §4 without the code under test
  const H = (tag: string, k: number, j: number) => { const n = Buffer.alloc(8); n.writeUInt32LE(k, 0); n.writeUInt32LE(j, 4); return createHash('sha256').update(publicSeed()).update(tag).update(n).digest(); };
  const s = deriveStatement(publicSeed(), 7);
  assert.equal(s.profile, 3);
  assert.equal(s.note, H('note', 7, 0).readUInt32LE(0) % 1024);
  assert.equal(s.zkSeed, H('zk', 7, 0).readUIntLE(0, 6));
  assert.deepEqual(s.outputs, [
    { lockingBytecode: `76a914${H('pkh', 7, 0).subarray(0, 20).toString('hex')}88ac`, valueSatoshis: String(1000 + (H('val', 7, 0).readUInt32LE(0) % 99000)) },
    {
      lockingBytecode: `76a914${H('pkh', 7, 1).subarray(0, 20).toString('hex')}88ac`, valueSatoshis: String(1000 + (H('val', 7, 1).readUInt32LE(0) % 99000)),
      token: { category: H('cat', 7, 1).toString('hex'), capability: ['none', 'mutable', 'minting'][H('cap', 7, 1)[0]! % 3], commitment: H('com', 7, 1).subarray(0, 8).toString('hex'), amount: String(253 + (H('amt', 7, 1).readUInt32LE(0) % 65283)) },
    },
  ]);
  assert.equal(deriveStatement(publicSeed(), 2).outputs[1]!.lockingBytecode, `aa20${H('sh', 2, 1).toString('hex')}87`);
  // statements.json is this derivation, written out
  assert.equal(readFileSync(join(DIR, PKG.statements), 'utf8'), statementsJson(b));
});

test('profiles cycle, sizes are fixed per profile, values stay in range', () => {
  for (const seed of [publicSeed(), Buffer.alloc(32, 7), createHash('sha256').update('x').digest()]) {
    const specs = deriveStatements(seed, 100);
    for (const s of specs) {
      assert.equal(s.profile, s.index % 4);
      assert.ok(s.note >= 0 && s.note < 1024 && s.zkSeed < 2 ** 48);
      const bytes = s.outputs.reduce((n, o) => n + encodeTransactionOutput(outputFromJson(o)).length, 0);
      assert.equal(bytes, PROFILE_OUTPUT_BYTES[s.profile], `statement ${s.index}`);
      let sum = 0;
      for (const o of s.outputs) { const v = Number(o.valueSatoshis); assert.ok(v >= MIN_VALUE && v < MIN_VALUE + VALUE_RANGE); sum += v; }
      assert.ok(sum < 200_000);
    }
    // all three capabilities occur among the 25 token outputs
    assert.equal(new Set(specs.filter((s) => s.profile === 3).map((s) => s.outputs[1]!.token!.capability)).size, 3);
  }
  assert.throws(() => deriveStatement(Buffer.alloc(31), 0), RangeError);
  assert.throws(() => deriveStatement(publicSeed(), -1), RangeError);
});

// ---------------------------------------------------------------------------------------------
// the package
// ---------------------------------------------------------------------------------------------

test('the package equals MANIFEST.sha256, and the manifest lists the expected files', () => {
  const r = checkManifest(DIR);
  assert.deepEqual({ changed: r.changed, missing: r.missing, unlisted: r.unlisted }, { changed: [], missing: [], unlisted: [] });
  const listed = readFileSync(join(DIR, PKG.manifest), 'utf8').trim().split('\n').map((l) => l.slice(66));
  const want = ['SPEC.md', PKG.tree, PKG.otherTree, PKG.statements, 'spec/AIR-SPEC.md', 'spec/BENCH.md', 'spec/FORMAT.md', 'spec/TREE.md', 'spec/SOURCE.json', 'spec/poseidon2-gl8-constants.json',
    ...SETS.flatMap((s) => [PKG.vk(s), PKG.otherTreeVector(s), PKG.defects(s), ...Array.from({ length: 24 }, (_, k) => PKG.vector(s, k))])];
  assert.deepEqual([...listed].sort(), [...want].sort());
});

test('defective proofs of public statement 0: a true statement, eight proofs, each rejected by the reference for the reason the prover names', async () => {
  for (const set of SETS) {
    const pub = publicSet(set);
    const d = pub.defects, honest = pub.vectors[0]!;
    // the statement is the true one of vector 0: same public values, outputs and honest proof
    assert.deepEqual([d.publicValues, d.outputs, d.honestProofSha256, d.set, d.index], [honest.publicValues, honest.outputs, honest.proofSha256, set, 0]);
    assert.deepEqual(d.defects.map((p) => p.kind), ['witness#0', 'witness#1', 'witness#2', 'pow-batch', 'pow-commit', 'pow-query', 'fold', 'deep'], set);
    assert.deepEqual(d.skipped, []);
    assert.deepEqual(d.defects.map((p) => p.firstDifference), ['root.trace', 'root.trace', 'root.trace', 'pow.batch', 'pow.commit', 'pow.query', 'final_poly', 'fri.roots']);
    assert.equal(new Set(d.defects.map((p) => p.proofSha256)).size, 8);
    const reference = await loadReference({ format: 'p3b-v1', vkPath: pub.vkPath });
    assert.deepEqual(reference.verify(honest.publicValues, hexToBytes(honest.proofHex)), { accept: true });
    for (const p of d.defects) {
      const verdict = reference.verify(d.publicValues, hexToBytes(p.proofHex));
      assert.ok(!verdict.accept && DEFECT_KINDS[defectBase(p.kind)]!.test(verdict.why), `${set} ${p.kind}: ${JSON.stringify(verdict)}`);
    }
    checkDefectsWithReference(d, reference, set);
    // the honest proof in the place of a defective one is refused twice: by the file check and by the reference check
    const raw = JSON.parse(readFileSync(join(DIR, PKG.defects(set)), 'utf8')) as { defects: { proofHex: string; proofSha256: string }[]; publicValues: string[] };
    raw.defects[3]!.proofHex = honest.proofHex; raw.defects[3]!.proofSha256 = honest.proofSha256;
    assert.throws(() => validateProvedDefects(raw, { benchmark: b, honest }), /is the honest proof/);
    assert.throws(() => checkDefectsWithReference({ ...d, defects: [{ ...d.defects[3]!, proofHex: honest.proofHex }] }, reference, set), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && /ACCEPTS the defective proof/.test(e.message));
    // a file of another statement, or of another prover, is refused
    assert.throws(() => validateProvedDefects(JSON.parse(readFileSync(join(DIR, PKG.defects(set)), 'utf8')), { benchmark: b, honest: pub.vectors[1]! }), SchemaError);
    assert.throws(() => validateProvedDefects(JSON.parse(readFileSync(join(DIR, PKG.defects(set)), 'utf8')), { benchmark: { ...b, prover: { ...b.prover, srcSha256: '00'.repeat(32) } }, honest }), /pinned prover/);
  }
});

test('the copies under spec/ are the files SOURCE.json names', () => {
  const src = JSON.parse(readFileSync(join(DIR, 'spec/SOURCE.json'), 'utf8')) as { files: { file: string; repo: string; path: string; sha256: string }[] };
  assert.deepEqual(src.files.map((f) => f.file).sort(), ['AIR-SPEC.md', 'BENCH.md', 'FORMAT.md', 'TREE.md', 'poseidon2-gl8-constants.json']);
  for (const f of src.files) {
    const copy = readFileSync(join(DIR, 'spec', f.file));
    assert.equal(createHash('sha256').update(copy).digest('hex'), f.sha256, f.file);
    // the two that come from this repository are compared with their source as well
    if (f.repo === 'zk-verifier-bench') assert.ok(copy.equals(readFileSync(fileURLToPath(new URL(`../../${f.path}`, import.meta.url)))), f.file);
  }
});

test('four sets, 24 statements each, every profile 6 times, one tree', () => {
  assert.deepEqual(Object.keys(b.sets).sort(), SETS);
  const specs = deriveStatements(publicSeed(), 24);
  for (const set of SETS) {
    const p = publicSet(set);
    assert.equal(p.vectors.length, 24);
    assert.deepEqual(p.tree.root, T0_ROOT);
    assert.equal(p.tree.noteCount, 1024);
    const perProfile = [0, 0, 0, 0];
    p.vectors.forEach((v, k) => {
      const gen = v.gen as { profile: number; note: number };
      perProfile[gen.profile]!++;
      assert.equal(v.set, set);
      assert.equal(v.index, k);
      assert.equal(gen.note, specs[k]!.note);
      assert.deepEqual(v.publicValues.slice(0, 4), T0_ROOT);
      assert.ok(v.sections.every((s) => s.unit !== 'bytes'));
    });
    assert.deepEqual(perProfile, [6, 6, 6, 6]);
    assert.deepEqual(p.otherTree.publicValues.slice(0, 4), T1_ROOT);
    assert.equal(p.otherSet!.set, SETS[(SETS.indexOf(set) + 1) % 4]);
    assert.match(p.manifestSha256, /^[0-9a-f]{64}$/);
  }
  // the same statements under every set, with another proof
  const [a, c] = [publicSet('Z128+cap=0'), publicSet('Z128+cap=5')];
  a.vectors.forEach((v, k) => {
    assert.deepEqual(v.publicValues, c.vectors[k]!.publicValues);
    assert.deepEqual(v.outputs, c.vectors[k]!.outputs);
    assert.notEqual(v.proofSha256, c.vectors[k]!.proofSha256);
  });
  // 24 statements, 24 different CTX; the nullifier repeats only when the note does
  assert.equal(new Set(a.vectors.map((v) => v.ctx)).size, 24);
  assert.equal(new Set(a.vectors.map((v) => v.publicValues.slice(4, 8).join())).size, new Set(specs.map((s) => s.note)).size);
});

test('the reference verifier accepts every public proof under the package vk, and rejects a proof against another statement', async () => {
  for (const set of SETS) {
    const p = publicSet(set);
    const ref = await loadReference({ format: 'p3b-v1', vkPath: p.vkPath });
    for (const v of [...p.vectors, p.otherTree]) assert.deepEqual(ref.verify(v.publicValues, hexToBytes(v.proofHex)), { accept: true }, `${set} #${v.index}`);
    const [v0, v1] = [p.vectors[0]!, p.vectors[1]!];
    // plain rejections: a proof for T1 against the statement of T0, a proof with the next statement,
    // a proof made under another set
    assert.equal(ref.verify(v0.publicValues, hexToBytes(p.otherTree.proofHex)).accept, false);
    assert.equal(ref.verify(v1.publicValues, hexToBytes(v0.proofHex)).accept, false);
    assert.equal(ref.verify(v0.publicValues, hexToBytes(p.otherSet!.proofHex)).accept, false);
  }
});

test('a vector that is not the requested statement is refused', () => {
  const seedHex = publicSeed().toString('hex');
  const set = 'Z128+cap=5';
  const raw = (): any => JSON.parse(readFileSync(join(DIR, PKG.vector(set, 3)), 'utf8'));
  const spec = deriveStatement(publicSeed(), 3);
  const check = (x: unknown, over: Partial<Parameters<typeof validateProvedVector>[1]> = {}) => validateProvedVector(x, { benchmark: b, set, spec, seedHex, root: T0_ROOT, ...over });
  check(raw());
  const withRev = raw(); withRev.prover.rev = 'abc1234'; check(withRev);
  const cases: [string, (x: any) => void, RegExp, Partial<Parameters<typeof validateProvedVector>[1]>?][] = [
    ['another prover', (x) => { x.prover.srcSha256 = '00'.repeat(32); }, /prover\.srcSha256/],
    ['another Plonky3 pin', (x) => { x.prover.plonky3 = '11'.repeat(20); }, /prover\.plonky3/],
    ['unknown prover key', (x) => { x.prover.host = 'x'; }, /unknown key/],
    ['another note', (x) => { x.gen.note = (x.gen.note + 1) % 1024; }, /gen\.note/],
    ['another zk seed', (x) => { x.gen.zkSeed += 1; }, /gen\.zkSeed/],
    ['another seed', (x) => { x.gen.seedHex = '22'.repeat(32); }, /gen\.seedHex/],
    ['another index', (x) => { x.index = 4; }, /index/],
    ['gen without profile', (x) => { delete x.gen.profile; }, /missing "profile"/],
    ['a unit the prover does not use', (x) => { x.sections[0].unit = 'bytes'; }, /unit "bytes"/],
    ['the statement of another index', () => {}, /gen\.note|gen\.zkSeed/, { spec: { ...deriveStatement(publicSeed(), 7), index: 3 } }],
    ['other outputs', () => {}, /outputs/, { spec: { ...spec, outputs: deriveStatement(publicSeed(), 7).outputs } }],
    ['another set', () => {}, /\.set: expected/, { set: 'Z128+cap=3' }],
    ['another tree', () => {}, /ROOT/, { root: T1_ROOT }],
  ];
  for (const [name, mutate, re, over] of cases) {
    const x = raw();
    mutate(x);
    assert.throws(() => check(x, over), (e: unknown) => e instanceof SchemaError && re.test(e.message), name);
  }
  // the other-tree vector is statement 0 with tree 1
  assert.equal(otherTreeStatement().tree, 1);
  assert.deepEqual({ ...otherTreeStatement(), tree: 0 }, deriveStatement(publicSeed(), 0));
});

test('a package that does not match its manifest is an infrastructure failure', () => {
  const broken = { ...b, categories: { ...b.categories, 'private-spend': { ...b.categories['private-spend']!, package: 'statements/none' } } };
  assert.throws(() => loadPublicSet(broken, 'Z128+cap=5'), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure');
  assert.throws(() => loadPublicSet(b, 'Z128+cap=9'), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure');
});
