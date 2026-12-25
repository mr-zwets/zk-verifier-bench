// Everything that needs the pinned prover binary (HARNESS-CHANGES tasks 3 and 9). The tests are
// skipped when no prover is found (`STARK_PROVER`, or `.cache/stark/prover/pq-stark-batch-prover`).
// `STARK_REQUIRE_PROVER=1` turns a missing prover into a failure: use it on the scoring machine.
// They are in one file so that `pnpm test:stark`, which runs files in parallel, starts one prover at
// a time. Each proof takes about 1 s and 1 GB.
import assert from 'node:assert/strict';
import { cpSync, existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { loadEntry } from './entry.js';
import { freshDefects, freshStatements } from './fresh.js';
import { evaluateEntry } from './pipeline.js';
import { defaultProverPath, openProver, proveDefects, proveStatement } from './prover.js';
import { loadReference } from './reference.js';
import { deriveStatement, loadPublicSet, otherTreeStatement, packageDir, PKG, publicSeed } from './statements.js';
import { loadBenchmark, StarkFailure } from './types.js';

const b = loadBenchmark();
const DIR = packageDir(b, 'private-spend');
const BAKED = fileURLToPath(new URL('./fixtures/gates/baked-ok', import.meta.url));
const tmp = mkdtempSync(join(tmpdir(), 'stark-prover-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));
const proverBin = process.env.STARK_PROVER ?? defaultProverPath();
const skip = existsSync(proverBin) || process.env.STARK_REQUIRE_PROVER === '1' ? false : `no prover at ${proverBin}`;
const prover = (threads: number) => openProver(b, { bin: proverBin, threads });

test('the pinned prover reproduces a public vector and the other-tree vector byte for byte', { skip }, () => {
  const seedHex = publicSeed().toString('hex');
  const set = 'Z128+cap=3';
  for (const threads of [1, 4]) {
    const a = proveStatement(prover(threads), set, deriveStatement(publicSeed(), 5), seedHex, join(tmp, `v-${threads}.json`));
    assert.equal(a, readFileSync(join(DIR, PKG.vector(set, 5)), 'utf8'));
    const o = proveStatement(prover(threads), set, otherTreeStatement(), seedHex, join(tmp, `o-${threads}.json`));
    assert.equal(o, readFileSync(join(DIR, PKG.otherTreeVector(set)), 'utf8'));
  }
});

test('the pinned prover reproduces the defective proofs of a public statement byte for byte, at two thread counts', { skip }, () => {
  const seedHex = publicSeed().toString('hex');
  const set = 'Z128+cap=3';
  for (const threads of [2, 5]) {
    const d = proveDefects(prover(threads), set, deriveStatement(publicSeed(), 0), seedHex, join(tmp, `d-${threads}.json`));
    assert.equal(d, readFileSync(join(DIR, PKG.defects(set)), 'utf8'));
  }
});

test('defective proofs of a fresh statement: made once, cached, and a cache file that is not theirs is replaced', { skip }, async () => {
  const entry = loadEntry(BAKED, b, { requireBoardDir: false });
  const cache = join(tmp, 'cache-d');
  const reference = await loadReference({ format: 'p3b-v1', vkPath: loadPublicSet(b, 'Z128+cap=5').vkPath });
  const fresh = freshStatements(entry, b, prover(4), { count: 2, cache, reference });
  const a = freshDefects(fresh, b, prover(4), reference, { cache });
  assert.equal(a.cached, false);
  assert.deepEqual([a.defects.honestProofSha256, a.defects.publicValues, a.defects.defects.length], [fresh.vectors[0]!.proofSha256, fresh.vectors[0]!.publicValues, 8]);
  const text = readFileSync(a.file, 'utf8');
  const again = freshDefects(fresh, b, prover(4), reference, { cache });
  assert.equal(again.cached, true);
  assert.deepEqual(again.defects, a.defects);
  // the file of another statement in its place: dropped and made again
  writeFileSync(a.file, readFileSync(join(DIR, PKG.defects('Z128+cap=5')), 'utf8'));
  const healed = freshDefects(fresh, b, prover(4), reference, { cache });
  assert.equal(healed.cached, false);
  assert.equal(readFileSync(a.file, 'utf8'), text);
});

test('fresh proofs: two caches and two thread counts give the same files; the cache is used and checked', { skip }, async () => {
  const entry = loadEntry(BAKED, b, { requireBoardDir: false });
  const count = 4; // one statement per output profile; the full 16 were run by hand (DEVIATIONS §11)
  const reference = await loadReference({ format: 'p3b-v1', vkPath: loadPublicSet(b, 'Z128+cap=5').vkPath });
  const a = freshStatements(entry, b, prover(2), { count, cache: join(tmp, 'cache-a'), reference });
  assert.deepEqual([a.proved, a.cached], [count, 0]);
  const c = freshStatements(entry, b, prover(5), { count, cache: join(tmp, 'cache-b'), reference });
  a.files.forEach((f, k) => assert.ok(readFileSync(f).equals(readFileSync(c.files[k]!)), `statement ${k}`));
  assert.deepEqual(a.vectors, c.vectors);
  a.vectors.forEach((v, k) => {
    assert.equal(v.index, k);
    assert.equal((v.gen as { seedHex: string }).seedHex, a.seedHex);
    assert.deepEqual(v.outputs, a.specs[k]!.outputs);
  });
  // a second call proves nothing
  const again = freshStatements(entry, b, prover(2), { count, cache: join(tmp, 'cache-a') });
  assert.deepEqual([again.proved, again.cached], [0, count]);
  assert.deepEqual(again.vectors, a.vectors);
  // a cache file that is not the statement's vector is replaced: one cut short, one a valid vector of another statement
  const before = readFileSync(a.files[1]!);
  writeFileSync(a.files[1]!, before.subarray(0, 1000));
  cpSync(a.files[2]!, a.files[3]!);
  const healed = freshStatements(entry, b, prover(2), { count, cache: join(tmp, 'cache-a') });
  assert.deepEqual([healed.proved, healed.cached], [2, 2]);
  assert.ok(readFileSync(a.files[1]!).equals(before));
  assert.deepEqual(healed.vectors, a.vectors);
});

test('an entry with baked proofs passes on the statements it was built for and fails G-accept on its fresh statements', { skip }, async () => {
  // fixtures/gates/baked-ok compares a hash of the proof with constants. It passes every other gate
  // (tamper.test.ts). Its fresh statements are honest runs it has no constant for.
  const entry = loadEntry(BAKED, b, { requireBoardDir: false });
  const fresh = freshStatements(entry, b, prover(4), { count: 2, cache: join(tmp, 'cache-a') });
  const r = await evaluateEntry(entry, b, fresh.vectors, { sandbox: { limits: b.limits.encoder }, threads: 2, stopBefore: 'chain' });
  assert.equal(r.failure?.gate, 'accept');
  assert.ok(r.failure!.findings.length >= 2);
});

test('a prover that is not the pinned one is an infrastructure failure', { skip }, () => {
  assert.throws(() => openProver({ ...b, prover: { ...b.prover, srcSha256: '00'.repeat(32) } }, { bin: proverBin }), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && /srcSha256/.test(e.message));
});

test('a missing prover is an infrastructure failure', () => {
  assert.throws(() => openProver(b, { bin: join(tmp, 'no-such-prover') }), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && /no prover/.test(e.message));
});
