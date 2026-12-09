// The security calculator (HARNESS-CHANGES task 10, RULES §7). Acceptance:
//   - 128.06 / 128 / 127.21 for M1 under Z128 at cap 0 and cap 5; cap 3 and cap 7 are computed;
//   - a 160-bit digest and a 29-bit PoW site are refused;
//   - the output carries the calculator version and the "rests on" text.
// Every figure is calculated, not proved. Nothing here says a verifier is sound.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { calcScript, runCalculator, type CalcResult } from './calc.js';
import { packageDir, PKG } from './statements.js';
import { loadBenchmark, StarkFailure, STARK_DIR } from './types.js';

const b = loadBenchmark();
const DIR = packageDir(b, 'private-spend');
const SETS = ['Z128+cap=0', 'Z128+cap=3', 'Z128+cap=5', 'Z128+cap=7'];
const vkPath = (set: string) => join(DIR, PKG.vk(set));
const tmp = mkdtempSync(join(tmpdir(), 'stark-calc-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));
let n = 0;
/** A copy of a vk file (as Python reads it: the big integers of the DAG are not touched by the edit) with `params` and `shape` changed. */
function vkWith(set: string, edit: (params: any, shape: any) => void): string {
  const text = readFileSync(vkPath(set), 'utf8');
  const at = text.indexOf('\n  "params": ');
  assert.ok(at > 0);
  const tail = JSON.parse(`{${text.slice(at + 1)}`) as { params: any; shape: any };
  edit(tail.params, tail.shape);
  const file = join(tmp, `vk-${n++}.json`);
  writeFileSync(file, `${text.slice(0, at)}\n${JSON.stringify(tail).slice(1)}`);
  return file;
}
const computed = (r: CalcResult) => { assert.equal(r.kind, 'computed'); return r as Extract<CalcResult, { kind: 'computed' }>; };
const refused = (r: CalcResult) => { assert.equal(r.kind, 'refused'); return (r as Extract<CalcResult, { kind: 'refused' }>).reason; };

test('M1 under Z128: 128.06 / 128 / 127.21 at cap 0, 3, 5 and 7', () => {
  for (const set of SETS) {
    const r = computed(runCalculator(b, { vkPath: vkPath(set), floor: 128 }));
    assert.equal(r.columns.lambdaIop, 128.06, set);
    assert.equal(r.columns.lambda, 128, set);
    assert.equal(r.columns.strictDigest, 127.21, set);
    assert.equal(r.columns.bindingRound, 'fold1');
    assert.equal(r.columns.version, 'stark_bits 1.0.0');
    assert.equal(r.columns.restsOn, 'powers batching, internally reviewed only');
    assert.equal(r.columns.quantum, 85.33);
    assert.equal(r.columns.zk, 'yes; by construction; FRI-layer hiding open');
    assert.ok(r.columns.preprint > r.columns.lambdaIop);
    assert.equal(r.meetsFloor, true);
    assert.deepEqual(r.failures, []);
    assert.equal(r.report.status, 'calculated, not proved');
    assert.equal(r.report.input, 'vk');
    assert.deepEqual(r.report.rounds, { ali: 174.94, deep: 155.17, batch: 136.33, fold1: 128.06, query: 128.7 });
    assert.match(String((r.report.preprint as any).label), /never ranked/);
    assert.deepEqual((r.report.pow as any).bitsPerSite, { lookup: 0, ood: 0, batch: 20, commit: 2, query: 24 });
    assert.equal((r.report.inputs as any).capHeight, b.sets[set]!.capHeight);
    assert.deepEqual((r.report.inputs as any).batchedOpeningsPerHeight, { 20: 94 });
    // the report stored in the vk file is this run
    const stored = JSON.parse(readFileSync(vkPath(set), 'utf8')).calc;
    assert.deepEqual(stored, r.report);
  }
});

test('a 160-bit digest and a 29-bit PoW site are refused; so are other inputs outside the calculator', () => {
  const set = 'Z128+cap=5';
  const run = (edit: (p: any, s: any) => void, floor = 128) => runCalculator(b, { vkPath: vkWith(set, edit), floor });
  assert.match(refused(run((p, s) => { p.digest = 20; s.digest = 20; })), /digest of 20 bytes \(160 bits\)/);
  assert.match(refused(run((p, s) => { p.digest = 20; s.digest = 20; }, 100)), /digest of 20 bytes/);
  assert.match(refused(run((p, s) => { p.digest = 25; s.digest = 25; })), /needs at least 32 bytes/);
  assert.match(refused(run((p) => { p.query_pow_bits = 29; })), /29 proof-of-work bits at the query site: at most 28/);
  assert.match(refused(run((p) => { p.batch_pow_bits = 29; })), /29 proof-of-work bits at the batch site/);
  assert.match(refused(run((p) => { p.commit_pow_bits = 40; })), /commit site/);
  assert.match(refused(run((p, s) => { p.ood_pow_bits = 29; s.ood_pow = true; })), /ood site/);
  // 28 bits is the cap, not above it
  computed(run((p) => { p.query_pow_bits = 28; }));
  // the vk's two views disagree, or its shape is not the one the model gives
  assert.match(refused(run((p) => { p.num_queries = 30; })), /disagree on num_queries/);
  assert.match(refused(run((_p, s) => { s.instances[0].num_chunks = 4; })), /not the one this calculator models/);
  assert.match(refused(run((p) => { p.zk = false; })), /not the one this calculator models/);
  assert.match(refused(run(() => {}, 96)), /no 96-bit board/);
  // the calculator's digest floors are the registry's
  const floors = spawnSync('python3', ['-c', 'import sys, json; sys.path.insert(0, sys.argv[1]); import stark_bits; print(json.dumps(stark_bits.DIGEST_FLOOR_BYTES))', join(STARK_DIR, 'calc')], { encoding: 'utf8' });
  assert.deepEqual(JSON.parse(floors.stdout), Object.fromEntries(Object.entries(b.floors).map(([k, v]) => [k, v.minDigestBytes])));
});

test('a set below the floor is computed and fails; the 100-bit floor takes a 25-byte digest', () => {
  const set = 'Z128+cap=0';
  const low = computed(runCalculator(b, { vkPath: vkWith(set, (p, s) => { p.num_queries = 20; s.num_queries = 20; }), floor: 128 }));
  assert.equal(low.meetsFloor, false);
  assert.ok(low.columns.lambdaIop < 128);
  assert.match(low.failures[0]!, /below the 128-bit floor/);
  const h25 = computed(runCalculator(b, { vkPath: vkWith(set, (p, s) => { p.digest = 25; s.digest = 25; }), floor: 100 }));
  assert.equal(h25.columns.lambda, 100);
  assert.equal(h25.columns.lambdaIop, 128.06);
  assert.equal(h25.meetsFloor, true);
  // less query PoW: the query round binds and the row drops below 128
  const q = computed(runCalculator(b, { vkPath: vkWith(set, (p) => { p.query_pow_bits = 20; }), floor: 128 }));
  assert.equal(q.columns.bindingRound, 'query');
  assert.equal(q.meetsFloor, false);
});

test('zero knowledge: the declaration is shown, a short salt fails a "yes"', () => {
  const set = 'Z128+cap=5';
  assert.equal(computed(runCalculator(b, { vkPath: vkPath(set), floor: 128, zk: 'not at this pin' })).columns.zk, 'not at this pin; by construction; FRI-layer hiding open');
  const r = computed(runCalculator(b, { vkPath: vkWith(set, (p) => { p.salt = 1; }), floor: 128, zk: 'yes' }));
  assert.equal((r.report.zk as any).saltBits, 64);
  assert.equal((r.report.zk as any).ok, false);
  assert.match(r.failures.join(), /zero knowledge is declared/);
  assert.deepEqual(computed(runCalculator(b, { vkPath: vkWith(set, (p) => { p.salt = 1; }), floor: 128, zk: 'no' })).failures, []);
});

test('open-system input: the declared M1 gives the figures of the registered set; other systems are refused', () => {
  const example = join(STARK_DIR, 'calc/examples/m1-z128-cap5.system.json');
  const r = computed(runCalculator(b, { systemPath: example, floor: 128 }));
  const vk = computed(runCalculator(b, { vkPath: vkPath('Z128+cap=5'), floor: 128 }));
  assert.equal(r.report.input, 'declared');
  assert.deepEqual(r.report.rounds, vk.report.rounds);
  assert.deepEqual({ ...r.columns }, { ...vk.columns });
  const sys = (edit: (x: any) => void) => { const x = JSON.parse(readFileSync(example, 'utf8')); edit(x); const f = join(tmp, `sys-${n++}.json`); writeFileSync(f, JSON.stringify(x)); return runCalculator(b, { systemPath: f, floor: 128 }); };
  assert.match(refused(sys((x) => { x.module = 'whir'; })), /no calculator module "whir"/);
  assert.match(refused(sys((x) => { x.field = 'babybear'; })), /no calculator for field/);
  assert.match(refused(sys((x) => { x.hash = 'blake3'; })), /no calculator for hash/);
  assert.match(refused(sys((x) => { x.theorems.batch = '[DKT26] Thm 5.12'; })), /round "batch": theorem/);
  assert.match(refused(sys((x) => { x.transcriptOrder = ['deep', 'ali', 'batch', 'fold1', 'query']; })), /transcript order/);
  assert.match(refused(sys((x) => { x.digestBytes = 20; })), /digest of 20 bytes/);
  assert.match(refused(sys((x) => { x.fri.powBits.query = 29; })), /29 proof-of-work bits/);
  // a missing input is the harness's problem to report, not a row
  assert.throws(() => sys((x) => { delete x.fri.queries; }), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && /missing "queries"/.test(e.message));
  assert.throws(() => runCalculator(b, { floor: 128 }), StarkFailure);
});

test('the packaged calculator equals the research calculator it was copied from, on every registered set', () => {
  const r = spawnSync('python3', [join(STARK_DIR, 'calc/crosscheck.py'), fileURLToPath(new URL('../../research/pq-stark/design-t8', import.meta.url)), ...SETS.map(vkPath)], { encoding: 'utf8' });
  assert.equal(r.status, 0, r.stdout + r.stderr);
  const rows = r.stdout.trim().split('\n').map((l) => JSON.parse(l));
  assert.equal(rows.length, 4);
  for (const row of rows) assert.deepEqual({ d: row.differences, a: row.lambdaIop, b: row.lam, c: row.strict }, { d: [], a: 128.06, b: 128, c: 127.21 });
});

test('a calculator of another version than the registry pins is an infrastructure failure', () => {
  assert.throws(() => runCalculator({ ...b, calc: { ...b.calc, version: '0.9.0' } }, { vkPath: vkPath('Z128+cap=5'), floor: 128 }), (e: unknown) => e instanceof StarkFailure && e.failClass === 'infrastructure' && /version/.test(e.message));
  assert.match(calcScript(b), /stark\/calc\/stark_bits\.py$/);
  const v = spawnSync('python3', [calcScript(b), '--version'], { encoding: 'utf8' });
  assert.equal(v.stdout.trim(), `stark_bits ${b.calc.version}`);
});
