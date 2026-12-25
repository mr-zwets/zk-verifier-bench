// Entry loader (HARNESS-CHANGES task 5): the baseline entry loads; every broken copy of it fails
// as `candidate` at gate `entry`, before any entry code runs.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { cpSync, linkSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, truncateSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { loadEntry, validateClaims, validatePlan } from './entry.js';
import { loadBenchmark, SchemaError, StarkFailure } from './types.js';

const b = loadBenchmark();
const ID = 'layout-a-1tx-cap5';
const BOARD = 'private-spend.fixed-proof.bch-2026.128';
const FIXTURE = fileURLToPath(new URL(`../../stark/submission/${BOARD}/${ID}`, import.meta.url));
const tmp = mkdtempSync(join(tmpdir(), 'stark-entry-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));

let n = 0;
/** A fresh copy of the fixture at <tmp>/<n>/<board>/<id>, changed by `mutate`. */
function copy(mutate: (dir: string) => void = () => {}): string {
  const dir = join(tmp, String(n++), BOARD, ID);
  mkdirSync(join(dir, '..'), { recursive: true });
  cpSync(FIXTURE, dir, { recursive: true });
  mutate(dir);
  return dir;
}
const editJson = (dir: string, file: string, f: (x: any) => void) => {
  const x = JSON.parse(readFileSync(join(dir, file), 'utf8'));
  f(x);
  writeFileSync(join(dir, file), JSON.stringify(x));
};
function refused(dir: string, pattern: RegExp, opts = {}) {
  assert.throws(() => loadEntry(dir, b, opts), (e: unknown) => {
    assert.ok(e instanceof StarkFailure, String(e));
    assert.equal(e.failClass, 'candidate', e.message);
    assert.equal(e.gate, 'entry');
    assert.match(e.message, pattern);
    return true;
  });
}

test('the baseline entry loads', () => {
  const e = loadEntry(copy(), b);
  assert.equal(e.plan.id, ID);
  assert.equal(e.plan.board.id, BOARD);
  assert.equal(e.plan.set, 'Z128+cap=5');
  assert.deepEqual([...e.code.keys()], ['R', 'blob1', 'blob2']);
  assert.equal(e.code.get('R')!.length, 118);
  assert.equal(e.plan.funding.length, 12);
  assert.equal(e.plan.txs.length, 1);
  assert.equal(e.plan.txs[0]!.verdict, true);
  assert.equal(e.codeHashes.length, 3);
  assert.deepEqual(e.codeHashes, [...e.codeHashes].sort());
  assert.equal(e.planSha256, createHash('sha256').update(readFileSync(join(e.dir, 'plan.json'))).digest('hex'));
  assert.ok(e.files.length <= 64 && e.totalBytes < 8_000_000);
  // in place, under stark/submission/<board>/
  assert.equal(loadEntry(FIXTURE, b).plan.id, ID);
  // a copy outside a board directory is refused unless the caller says it is a fixture
  const stray = join(tmp, 'stray', ID);
  cpSync(FIXTURE, stray, { recursive: true });
  refused(stray, /is not the parent directory/);
  assert.equal(loadEntry(stray, b, { requireBoardDir: false }).plan.id, ID);
  // funding output 0 carries the token a statement pays out (stark/DEVIATIONS.md §14)
  assert.deepEqual(e.plan.funding.map((f) => f.statementTokens === true), [true, ...Array(11).fill(false)]);
});

test('a directory that cannot be read is an infrastructure failure', () => {
  assert.throws(() => loadEntry(join(tmp, 'nope'), b), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure');
});

test('symlinks, hard links and special names are refused', () => {
  refused(copy((d) => symlinkSync('/etc/hostname', join(d, 'notes.txt'))), /symlink/);
  // hidden files and directories: triage refuses them, so the loader does too
  refused(copy((d) => writeFileSync(join(d, '.gitattributes'), '* text\n')), /hidden file or directory/);
  refused(copy((d) => { mkdirSync(join(d, '.cache')); writeFileSync(join(d, '.cache', 'x.json'), '{}'); }), /hidden file or directory/);
  refused(copy((d) => symlinkSync(join(d, 'lib'), join(d, 'lib2'))), /symlink/);
  refused(copy((d) => linkSync(join(d, 'encode.mjs'), join(d, 'again.mjs'))), /hard link/);
  refused(copy((d) => writeFileSync(join(d, 'a b.txt'), 'x')), /file name/);
  const real = copy();
  const link = join(tmp, 'link-to-entry');
  symlinkSync(real, link);
  refused(link, /symlink/);
});

test('the file and size limits hold', () => {
  refused(copy((d) => { for (let i = 0; i < 64; i++) writeFileSync(join(d, `pad${i}.txt`), 'x'); }), /more than 64 files/);
  refused(copy((d) => { writeFileSync(join(d, 'big.bin'), ''); truncateSync(join(d, 'big.bin'), 8_000_001); }), /more than 8000000 bytes/);
});

test('the limits count the entry\'s own files: a scored entry of exactly 64 files still loads', () => {
  const RESULTS = ['score.json', 'fail.json', 'node-check.json'];
  const fill = (d: string) => {
    for (const r of RESULTS) rmSync(join(d, r), { force: true });
    const own = loadEntry(d, b).files.length;
    for (let i = own; i < 64; i++) writeFileSync(join(d, `pad${i}.txt`), 'x');
  };
  const full = copy(fill);
  assert.equal(loadEntry(full, b).files.length, 64);
  for (const r of RESULTS) writeFileSync(join(full, r), '{}');
  const e = loadEntry(full, b);
  assert.equal(e.files.length, 67);
  // one more own file is still refused, and a result file deeper in the entry is an own file
  refused(copy((d) => { fill(d); writeFileSync(join(d, 'score.json'), '{}'); writeFileSync(join(d, 'one-more.txt'), 'x'); }), /more than 64 files/);
  refused(copy((d) => { fill(d); writeFileSync(join(d, 'lib', 'score.json'), '{}'); }), /more than 64 files/);
  refused(copy((d) => { writeFileSync(join(d, 'score.json'), ''); truncateSync(join(d, 'score.json'), 8_000_001); }), /score\.json: more than 8000000 bytes/);
});

test('required files and the code list are checked', () => {
  refused(copy((d) => rmSync(join(d, 'encode.mjs'))), /missing encode\.mjs/);
  refused(copy((d) => rmSync(join(d, 'claims.json'))), /missing claims\.json/);
  refused(copy((d) => writeFileSync(join(d, 'plan.json'), '{')), /plan\.json: not JSON/);
  refused(copy((d) => rmSync(join(d, 'code/blob2.hex'))), /code\/blob2\.hex is declared in plan\.json but missing/);
  refused(copy((d) => writeFileSync(join(d, 'code/extra.hex'), '51\n')), /code\/extra\.hex is not declared/);
  // one changed byte of a script
  refused(copy((d) => { const h = readFileSync(join(d, 'code/blob1.hex'), 'utf8'); writeFileSync(join(d, 'code/blob1.hex'), (h[0] === '0' ? '1' : '0') + h.slice(1)); }), /code\/blob1\.hex: SHA-256 of the script is/);
  refused(copy((d) => writeFileSync(join(d, 'code/R.hex'), readFileSync(join(d, 'code/R.hex'), 'utf8').toUpperCase())), /expected lowercase hex/);
  refused(copy((d) => writeFileSync(join(d, 'code/R.hex'), readFileSync(join(d, 'code/R.hex'), 'utf8') + '\n')), /expected lowercase hex/);
  refused(copy((d) => { mkdirSync(join(d, 'prover')); writeFileSync(join(d, 'prover/p.wasm'), 'x'); }), /open-system entries only/);
});

test('plan.json: board, set, id and licence', () => {
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.board = 'private-spend.fixed-proof.bch-2027.128'; })), /unknown regime/);
  // general-program is open, so a fixed-proof entry with a private-spend set is refused for set category mismatch
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.board = 'general-program.fixed-proof.bch-2026.128'; })), /for category "private-spend", not "general-program"/);
  // Z128+cap=4 is a valid declared set (RULES §2.3); an unknown family and a non-canonical name are refused
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.set = 'Q999+cap=4'; })), /unknown parameter set/);
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.set = 'Z128+q=24+cap=4'; })), /canonical name/);
  refused(copy((d) => editJson(d, 'plan.json', (x) => { delete x.set; })), /plan\.json\.set/);
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.id = 'another-name'; })), /is not the directory name/);
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.board = 'private-spend.fixed-proof.txv5.128'; })), /is not the parent directory/);
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.licence = 'proprietary'; })), /MIT/);
  refused(copy((d) => editJson(d, 'plan.json', (x) => { x.note = 'hello'; })), /unknown key "note"/);
  refused(copy((d) => editJson(d, 'claims.json', (x) => { x.zeroKnowledge = 'no'; })), /requires zero knowledge/);
});

const basePlan = (): any => JSON.parse(readFileSync(join(FIXTURE, 'plan.json'), 'utf8'));
const planRefused = (mutate: (x: any) => void, pattern: RegExp) => {
  const x = basePlan();
  mutate(x);
  assert.throws(() => validatePlan(x, b), (e: unknown) => e instanceof SchemaError && pattern.test(e.message), `expected ${pattern}`);
};

test('plan.json: the transaction graph', () => {
  assert.doesNotThrow(() => validatePlan(basePlan(), b));
  planRefused((x) => { delete x.txs[0].verdict; }, /exactly one transaction is the verdict/);
  planRefused((x) => { x.txs.push({ inputs: [{ from: 'tx:0:0' }], verdict: true }); }, /exactly one transaction is the verdict/);
  planRefused((x) => { x.txs.push({ inputs: [{ from: 'tx:0:0' }] }); }, /verdict transaction must be the last/);
  planRefused((x) => { x.txs[0].verdict = false; }, /expected true, or no key/);
  planRefused((x) => { x.txs[0].inputs.pop(); }, /funding\[11\]: declared but not spent/);
  planRefused((x) => { x.txs[0].inputs[1].from = 'funding:0'; }, /"funding:0" is spent twice/);
  planRefused((x) => { x.txs[0].inputs[1].from = 'funding:12'; }, /funding output 12 is not declared/);
  planRefused((x) => { x.txs[0].inputs[1].from = 'tx:0:0'; }, /transaction 0 is not earlier than transaction 0/);
  planRefused((x) => { x.txs[0].inputs[1].from = 'tx:1:0'; }, /not earlier/);
  planRefused((x) => { x.txs[0].inputs[1].from = 'utxo:1'; }, /is not "funding:<i>" or "tx:<k>:<vout>"/);
  planRefused((x) => { x.txs[0].inputs = []; }, /needs an input/);
  planRefused((x) => { x.txs = []; }, /no transaction/);
  planRefused((x) => { x.funding[3].code = 'S'; }, /"S" is not a declared code item/);
  planRefused((x) => { x.funding[3].wrap = 'p2sh20'; }, /expected one of p2s, p2sh32/);
  planRefused((x) => { x.funding[3].valueSats = -5; }, /non-negative integer/);
  planRefused((x) => { x.funding[3].token = { category: 'ab' }; }, /32 bytes of hex/);
  planRefused((x) => { x.code[1].name = 'R'; }, /name "R" is declared twice/);
  planRefused((x) => { x.code[1].file = '../outside.hex'; }, /expected "code\/<name>\.hex"/);
  planRefused((x) => { x.code[1].sha256 = 'abc'; }, /lowercase hex|32 bytes/);
});

test('plan.json: a two-transaction plan with a token', () => {
  const two = JSON.parse(readFileSync(fileURLToPath(new URL('./fixtures/layout-a-2tx/layout-a-2tx-cap5/plan.json', import.meta.url)), 'utf8'));
  const plan = validatePlan(two, b);
  assert.equal(plan.txs.length, 2);
  assert.deepEqual(plan.txs[1]!.inputs[0], { kind: 'tx', tx: 0, vout: 1 });
  assert.equal(plan.funding[0]!.token!.capability, 'minting');
  assert.equal(plan.funding.length, 15);
});

test('plan.json: the funding output that carries the statement\'s token', () => {
  assert.equal(validatePlan(basePlan(), b).funding[0]!.statementTokens, true);
  planRefused((x) => { x.funding[0].statementTokens = false; }, /statementTokens: expected true, or no key/);
  planRefused((x) => { x.funding[1].statementTokens = true; }, /at most one funding output carries the statement's token/);
  planRefused((x) => { x.funding[0].token = { category: 'ab'.repeat(32), amount: '5' }; }, /declares no token of its own/);
  // it must enter the verdict transaction: here funding 0 is spent by an earlier transaction
  planRefused((x) => { x.txs = [{ inputs: [x.txs[0].inputs[0]] }, { inputs: x.txs[0].inputs.slice(1), verdict: true }]; }, /statementTokens: must be spent by the verdict transaction/);
  const without = basePlan();
  delete without.funding[0].statementTokens;
  assert.equal(validatePlan(without, b).funding[0]!.statementTokens, undefined);
});

test('claims.json', () => {
  const base = () => ({ schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: [] as unknown[], deploymentPremises: [] as unknown[] });
  assert.doesNotThrow(() => validateClaims(base()));
  assert.doesNotThrow(() => validateClaims({ ...base(), malleablePushes: [{ tx: 0, input: 3, push: 1, reason: 'padding the node ignores' }], baseline: { id: 'x', changedFiles: ['code/R.hex'] } }));
  assert.throws(() => validateClaims({ ...base(), zeroKnowledge: 'maybe' }), SchemaError);
  assert.throws(() => validateClaims({ ...base(), malleablePushes: [{ tx: 0, input: 3, push: 1, reason: ' ' }] }), /needs a reason/);
  assert.throws(() => validateClaims({ ...base(), extra: true }), /unknown key/);
  // optional in the loader: entries scored before these fields are pinned without them (triage asks new entries)
  assert.equal(validateClaims(base()).models, undefined);
  assert.deepEqual(validateClaims({ ...base(), models: [], nextStep: ' try a larger cap ' }), { ...base(), models: [], nextStep: 'try a larger cap' });
  for (const models of ['A', [1], [''], ['A', 'A'], ['x'.repeat(61)]]) assert.throws(() => validateClaims({ ...base(), models }), SchemaError);
  assert.throws(() => validateClaims({ ...base(), nextStep: '' }), SchemaError);
});
