// Fresh statements (HARNESS-CHANGES task 9). Acceptance:
//   - the same entry gives the same 16 statements on two machines: the derivation is a pure function
//     of the entry's files and the rules version (known-answer test below), and the proofs are those
//     of a deterministic prover (two caches and two thread counts give identical files: prover.test.ts);
//   - changing one code byte changes all of them; a salt changes all of them.
// Two machines were not available. stark/DEVIATIONS.md §11 says what was run instead.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { cpSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { loadEntry } from './entry.js';
import { freshPlan } from './fresh.js';
import { deriveStatement, freshSeed, publicSeed, type StatementSpec } from './statements.js';
import { loadBenchmark, StarkFailure } from './types.js';

const b = loadBenchmark();
const FIXTURE = fileURLToPath(new URL('./fixtures/gates/baked-ok', import.meta.url));
const tmp = mkdtempSync(join(tmpdir(), 'stark-fresh-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));
const sha = (x: Uint8Array | string) => createHash('sha256').update(x).digest();
let n = 0;
/** A copy of the fixture entry, changed by `mutate`, loaded. */
function entryWith(mutate: (dir: string) => void = () => {}) {
  const dir = join(tmp, `e${n++}`, 'baked-ok');
  cpSync(FIXTURE, dir, { recursive: true });
  mutate(dir);
  return loadEntry(dir, b, { requireBoardDir: false });
}
/** Change one byte of the entry's code and declare the new hash, as an entrant would. */
function oneCodeByteChanged(dir: string) {
  const hex = readFileSync(join(dir, 'code/B.hex'), 'utf8').trim();
  const last = (parseInt(hex.slice(-2), 16) ^ 1).toString(16).padStart(2, '0');
  const changed = hex.slice(0, -2) + last;
  writeFileSync(join(dir, 'code/B.hex'), changed + '\n');
  const plan = JSON.parse(readFileSync(join(dir, 'plan.json'), 'utf8'));
  plan.code[0].sha256 = sha(Buffer.from(changed, 'hex')).toString('hex');
  writeFileSync(join(dir, 'plan.json'), JSON.stringify(plan, null, 1) + '\n');
}
const key = (s: StatementSpec) => JSON.stringify([s.note, s.zkSeed, s.outputs]);
/** No statement of `a` equals the statement of `b` with the same index: note, hiding seed and outputs all moved. */
function allDiffer(a: StatementSpec[], c: StatementSpec[]) {
  assert.equal(a.length, c.length);
  a.forEach((s, k) => {
    assert.notEqual(s.zkSeed, c[k]!.zkSeed, `statement ${k}: zk seed`);
    assert.notDeepEqual(s.outputs, c[k]!.outputs, `statement ${k}: outputs`);
  });
  assert.equal(new Set([...a, ...c].map(key)).size, a.length + c.length);
}

test('the seed is SHA-256 of the bytes that SPEC.md §4 lists', () => {
  const plan = sha('plan'), h1 = sha('code 1'), h2 = sha('code 2');
  const [lo, hi] = Buffer.compare(h1, h2) < 0 ? [h1, h2] : [h2, h1];
  const u32 = (v: number) => { const x = Buffer.alloc(4); x.writeUInt32LE(v); return x; };
  const want = (salt: Buffer) => sha(Buffer.concat([Buffer.from('stark-fresh-v1'), Buffer.from([0]), Buffer.from('rules-x'), Buffer.from([0]), plan, u32(2), lo!, hi!, u32(salt.length), salt])).toString('hex');
  const hex = (x: Buffer) => x.toString('hex');
  assert.equal(freshSeed('rules-x', hex(plan), [hex(h1), hex(h2)]).toString('hex'), want(Buffer.alloc(0)));
  // the order in which the hashes are given does not matter; everything else does
  assert.equal(freshSeed('rules-x', hex(plan), [hex(h2), hex(h1)]).toString('hex'), want(Buffer.alloc(0)));
  assert.equal(freshSeed('rules-x', hex(plan), [hex(h1), hex(h2)], 'c0ffee').toString('hex'), want(Buffer.from('c0ffee', 'hex')));
  const base = freshSeed('rules-x', hex(plan), [hex(h1), hex(h2)]).toString('hex');
  const others = [freshSeed('rules-y', hex(plan), [hex(h1), hex(h2)]), freshSeed('rules-x', hex(h1), [hex(h1), hex(h2)]), freshSeed('rules-x', hex(plan), [hex(h1)]),
    freshSeed('rules-x', hex(plan), [hex(h1), hex(plan)]), freshSeed('rules-x', hex(plan), [hex(h1), hex(h2)], '00'), freshSeed('rules-x', hex(plan), [hex(h1), hex(h2), hex(h2)])].map((x) => x.toString('hex'));
  assert.equal(new Set([base, ...others]).size, 7);
  // no field can slide into its neighbour: a hash moved into the salt is another seed
  assert.notEqual(freshSeed('rules-x', hex(plan), [hex(lo!)], hex(hi!)).toString('hex'), base);
  assert.throws(() => freshSeed('rules-x', 'abcd', []), /planSha256/);
  assert.throws(() => freshSeed('rules-x', hex(plan), [], 'xyz'), /salt/);
  // the fresh seed domain cannot give the public seed
  assert.notEqual(base, publicSeed().toString('hex'));
});

test('an entry has 16 fresh statements that follow from its files and the rules version alone', () => {
  const entry = entryWith();
  const plan = freshPlan(entry, b);
  assert.equal(plan.set, 'Z128+cap=5');
  assert.equal(plan.specs.length, 16);
  // known answer: the seed from the entry's files as stored, each statement from the seed
  const seed = freshSeed(b.rulesVersion, sha(readFileSync(join(FIXTURE, 'plan.json'))).toString('hex'), [sha(Buffer.from(readFileSync(join(FIXTURE, 'code/B.hex'), 'utf8').trim(), 'hex')).toString('hex')]);
  assert.equal(plan.seedHex, seed.toString('hex'));
  plan.specs.forEach((s, k) => assert.deepEqual(s, deriveStatement(seed, k)));
  assert.deepEqual(plan.specs.map((s) => s.profile), [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3]);
  // a second copy of the same files, at another path: the same statements
  assert.deepEqual(freshPlan(entryWith(), b), plan);
  // a promotion run: 100 statements, another seed
  const promo = freshPlan(entry, b, { count: b.counts.promotion, saltHex: '00'.repeat(32) });
  assert.equal(promo.specs.length, 100);
  assert.notEqual(promo.seedHex, plan.seedHex);
});

test('one changed code byte changes all 16 statements; so does a salt; so does the rules version', () => {
  const base = freshPlan(entryWith(), b);
  const code = freshPlan(entryWith(oneCodeByteChanged), b);
  assert.notEqual(code.seedHex, base.seedHex);
  allDiffer(base.specs, code.specs);
  const salted = freshPlan(entryWith(), b, { saltHex: 'ab' });
  allDiffer(base.specs, salted.specs);
  allDiffer(code.specs, salted.specs);
  allDiffer(base.specs, freshPlan(entryWith(), { ...b, rulesVersion: `${b.rulesVersion}-next` }).specs);
  // plan.json is hashed as stored: the same plan with other whitespace is another seed (DEVIATIONS §11)
  const reflowed = freshPlan(entryWith((dir) => writeFileSync(join(dir, 'plan.json'), JSON.stringify(JSON.parse(readFileSync(join(dir, 'plan.json'), 'utf8'))))), b);
  allDiffer(base.specs, reflowed.specs);
  // files outside the seed do not move it: the encoder and the claims
  const sameSeed = freshPlan(entryWith((dir) => writeFileSync(join(dir, 'encode.mjs'), readFileSync(join(dir, 'encode.mjs'), 'utf8') + '\n// edited\n')), b);
  assert.equal(sameSeed.seedHex, base.seedHex);
});

test('open-system entries derive fresh statements and mix proverHashes into the seed', () => {
  const entry = entryWith();
  const openEntry = { ...entry, plan: { ...entry.plan, set: null }, proverHashes: ['aa'.repeat(32)] };
  const p1 = freshPlan(openEntry, b);
  assert.equal(p1.set, 'open-system');
  assert.equal(p1.specs.length, 16);
  const p2 = freshPlan({ ...openEntry, proverHashes: ['bb'.repeat(32)] }, b);
  assert.notEqual(p1.seedHex, p2.seedHex);
  allDiffer(p1.specs, p2.specs);
});
