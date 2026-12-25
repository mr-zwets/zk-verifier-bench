// Scorer (HARNESS-CHANGES task 11). Acceptance: score.json only on a full pass; `--fast` writes
// nothing; the exit codes are 0 (pass), 1 (candidate) and 2 (infrastructure); the fixtures of tasks 5,
// 7 and 8 fail at their intended gate when they go through the scorer.
//
// The gate fixtures are built for two statements of their own (fixtures/layout-a/vectors). The scorer
// takes them through `testStatements`, which replaces the public set and can never produce a score.
// The full run on the baseline entry, with the prover, is in prover.test.ts.
import assert from 'node:assert/strict';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { defaultProverPath } from './prover.js';
import { parseArgs, scoreEntry, summaryLines, type FailJson, type ScoreOptions } from './score.js';
import { loadPublicSet } from './statements.js';
import { loadBenchmark, type StarkVector } from './types.js';
import { loadVector } from './vectors.js';

const b = loadBenchmark();
const F = (p: string) => fileURLToPath(new URL(`./fixtures/${p}`, import.meta.url));
const BASELINE = fileURLToPath(new URL('../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const VK = fileURLToPath(new URL('../../stark/statements/private-spend/vk/Z128+cap=5.json', import.meta.url));
interface Expected { entries: { id: string; gate: string | null; match: string | null; why: string; vectors: string[]; package?: string }[] }
const expected = JSON.parse(readFileSync(F('gates/EXPECTED.json'), 'utf8')) as Expected;
const vector = (name: string): StarkVector => loadVector(F(`layout-a/vectors/${name}.json`));
/** the statements a fixture runs on: two fixture vectors, or public statement 00 of the package with its defective proofs */
const statementsOf = (id: string): NonNullable<ScoreOptions['testStatements']> => {
  const e = expected.entries.find((x) => x.id === id)!;
  if (!e.package) return { vectors: e.vectors.map(vector), vkPath: VK, fullRuns: 0 };
  const pub = loadPublicSet(b, e.package);
  return { vectors: [pub.vectors[0]!], vkPath: pub.vkPath, defects: pub.defects, fullRuns: 0 };
};

const tmp = mkdtempSync(join(tmpdir(), 'stark-score-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));
let n = 0;
const outDir = () => join(tmp, `out-${n++}`);
const filesOf = (dir: string) => (existsSync(dir) ? readdirSync(dir).sort() : []);
const fixtureRun = (id: string, extra: Partial<ScoreOptions> = {}): ScoreOptions => ({
  entryDir: F(`gates/${id}`), fixture: true, threads: 2,
  // the light sweep, as in tamper.test.ts: it finds what every G-reject fixture does wrong
  testStatements: statementsOf(id),
  ...extra,
});

// ---- command line ----

test('command line: the flags of HARNESS-CHANGES §C', () => {
  assert.deepEqual(parseArgs(['dir']), { entryDir: 'dir' });
  assert.deepEqual(parseArgs(['--fast', 'dir', '--threads', '4']), { entryDir: 'dir', fast: true, threads: 4 });
  assert.deepEqual(parseArgs(['dir', '--fresh', '100', '--salt', '00ff', '--out', 'o']), { entryDir: 'dir', promotion: { saltHex: '00ff', count: 100 }, outDir: 'o' });
  assert.deepEqual(parseArgs(['dir', '--salt', 'ab']), { entryDir: 'dir', promotion: { saltHex: 'ab' } });
  for (const [args, pattern] of [
    [[], /one entry directory/], [['a', 'b'], /one entry directory/], [['dir', '--nope'], /unknown flag/], [['dir', '--threads'], /needs a value/],
    [['dir', '--threads', 'x'], /needs a number/], [['dir', '--threads', '0'], /at least 1/], [['dir', '--fresh', '5'], /give --salt/],
    [['dir', '--salt', 'XYZ'], /lowercase hex/], [['dir', '--salt', 'abc'], /lowercase hex/], [['dir', '--fast', '--salt', 'ab'], /--fast writes nothing/],
    [['dir', '--fast', '--out', 'o'], /--fast writes nothing/], [['dir', '--out', 'a', '--out', 'b'], /given twice/],
  ] as [string[], RegExp][]) assert.throws(() => parseArgs(args), pattern, args.join(' '));
});

// ---- the fixtures of tasks 7 and 8, through the scorer ----

for (const e of expected.entries) {
  test(`scorer: fixture ${e.id} ${e.gate ? `fails at G-${e.gate} as candidate, exit 1, fail.json` : 'passes every gate, exit 0'}`, async () => {
    const out = outDir();
    const o = await scoreEntry(fixtureRun(e.id, { outDir: out }));
    if (e.gate === null) {
      assert.equal(o.exitCode, 0, o.fail?.detail);
      assert.equal(o.fail, null);
      assert.deepEqual(o.reports.map((r) => [r.gate, r.passed]), [['accept', true], ['standard', true], ['opcost', true], ['chain', true], ['reject', true], ['security', true]]);
      // test statements are not the public set: no score file, whatever the gates say
      assert.equal(o.written, null);
      assert.deepEqual(filesOf(out), []);
      return;
    }
    assert.equal(o.exitCode, 1);
    assert.equal(o.score, null);
    assert.equal(o.written, join(out, 'fail.json'));
    assert.deepEqual(filesOf(out), ['fail.json']);
    const fail = JSON.parse(readFileSync(join(out, 'fail.json'), 'utf8')) as FailJson;
    assert.deepEqual(fail, o.fail);
    assert.equal(fail.schema, 'stark-fail-v1');
    assert.equal(fail.id, e.id);
    assert.equal(fail.class, 'candidate');
    assert.equal(fail.gate, e.gate);
    assert.ok(fail.findings!.some((f) => new RegExp(e.match!).test(f.detail)), `no finding matches /${e.match}/: ${fail.detail}`);
    assert.equal(fail.versions.rules, b.rulesVersion);
    assert.equal(fail.versions.node, process.version);
    // accept, standard and opcost are measured together; chain and reject run only after the gates before them passed
    assert.deepEqual(o.reports.map((r) => r.gate), e.gate === 'reject' ? ['accept', 'standard', 'opcost', 'chain', 'reject'] : e.gate === 'chain' ? ['accept', 'standard', 'opcost', 'chain'] : ['accept', 'standard', 'opcost']);
    assert.deepEqual(o.reports.filter((r) => !r.passed).map((r) => r.gate), [e.gate]);
    assert.ok(summaryLines(o, false).some((l) => l.startsWith(`candidate failure at G-${e.gate}`)));
  });
}

// ---- the fixtures of task 5 (encoder sandbox), through the scorer ----

/** A copy of the fixture entry `baked-ok` whose encoder is a sandbox fixture. */
function withEncoder(name: string): string {
  const dir = join(tmp, `enc-${name}`, 'baked-ok');
  mkdirSync(join(dir, '..'), { recursive: true });
  cpSync(F('gates/baked-ok'), dir, { recursive: true });
  cpSync(F(`sandbox/${name}/encode.mjs`), join(dir, 'encode.mjs'));
  return dir;
}
for (const name of ['spawn', 'read-outside', 'read-outside-at-load', 'random', 'counter', 'clock', 'exit', 'bad-output', 'no-export', 'throws']) {
  test(`scorer: an entry with the sandbox fixture "${name}" as its encoder fails as candidate at the encoder, exit 1`, async () => {
    const out = outDir();
    const o = await scoreEntry({ ...fixtureRun('baked-ok', { outDir: out }), entryDir: withEncoder(name) });
    assert.equal(o.exitCode, 1, o.fail?.detail);
    assert.equal(o.fail!.class, 'candidate');
    assert.equal(o.fail!.gate, 'encoder');
    assert.deepEqual(filesOf(out), ['fail.json']);
    assert.deepEqual(o.reports, [], 'no gate runs after the encoder failed');
  });
}

// ---- score.json and fail.json never sit side by side; candidate and infrastructure ----

test('scorer: a failure removes an older score.json, and the entry directory is the default place', async () => {
  const dir = join(tmp, 'own-dir', 'accept-false-script');
  mkdirSync(join(dir, '..'), { recursive: true });
  cpSync(F('gates/accept-false-script'), dir, { recursive: true });
  writeFileSync(join(dir, 'score.json'), '{"stale":true}\n');
  const o = await scoreEntry({ ...fixtureRun('accept-false-script'), entryDir: dir });
  assert.equal(o.exitCode, 1);
  assert.equal(o.written, join(dir, 'fail.json'));
  assert.equal(existsSync(join(dir, 'score.json')), false);
});

test('scorer: a broken entry is a candidate failure at the entry, a missing directory an infrastructure failure', async () => {
  const dir = join(tmp, 'broken', 'baked-ok');
  mkdirSync(join(dir, '..'), { recursive: true });
  cpSync(F('gates/baked-ok'), dir, { recursive: true });
  writeFileSync(join(dir, 'plan.json'), '{ not json');
  const out = outDir();
  const a = await scoreEntry({ ...fixtureRun('baked-ok', { outDir: out }), entryDir: dir });
  assert.deepEqual([a.exitCode, a.fail!.class, a.fail!.gate, a.fail!.id], [1, 'candidate', 'entry', null]);
  assert.deepEqual(filesOf(out), ['fail.json']);

  const out2 = outDir();
  const c = await scoreEntry({ entryDir: join(tmp, 'no-such-entry'), fixture: true, outDir: out2 });
  assert.deepEqual([c.exitCode, c.fail!.class, c.fail!.gate], [2, 'infrastructure', 'entry']);
  assert.deepEqual(filesOf(out2), ['fail.json']);
  assert.ok(summaryLines(c, false).some((l) => l.startsWith('infrastructure failure at entry')));
});

test('scorer: a full run without the prover is an infrastructure failure, exit 2, and no score', async () => {
  const out = outDir();
  const o = await scoreEntry({ entryDir: BASELINE, threads: 2, outDir: out, proverBin: join(tmp, 'no-prover-here') });
  assert.deepEqual([o.exitCode, o.fail!.class], [2, 'infrastructure']);
  assert.match(o.fail!.detail, /no prover at/);
  assert.deepEqual(filesOf(out), ['fail.json']);
});

test('scorer: an infrastructure failure keeps an existing score.json and writes no fail.json next to it', async () => {
  const out = outDir();
  mkdirSync(out, { recursive: true });
  writeFileSync(join(out, 'score.json'), '{"kept":true}\n');
  const o = await scoreEntry({ entryDir: BASELINE, threads: 2, outDir: out, proverBin: join(tmp, 'no-prover-here') });
  assert.deepEqual([o.exitCode, o.fail!.class, o.written], [2, 'infrastructure', null]);
  assert.deepEqual(filesOf(out), ['score.json']);
  assert.equal(readFileSync(join(out, 'score.json'), 'utf8'), '{"kept":true}\n');
  // without --out, a directory that does not exist is not created
  const missing = join(tmp, 'typo', 'no-such-entry');
  const m = await scoreEntry({ entryDir: missing, fixture: true });
  assert.deepEqual([m.exitCode, m.fail!.class, m.written], [2, 'infrastructure', null]);
  assert.equal(existsSync(join(tmp, 'typo')), false);
});

test('scorer: the limits of RULES §5: more threads than allowed, and the time limit', async () => {
  const many = await scoreEntry({ ...fixtureRun('baked-ok', { outDir: outDir() }), threads: b.limits.scorerThreads + 1 });
  assert.deepEqual([many.exitCode, many.fail!.class], [2, 'infrastructure']);
  assert.match(many.fail!.detail, /--threads/);
  // a run that passes its time limit stops as infrastructure: the machine may be slow, the entry is not blamed
  const slow = await scoreEntry({ ...fixtureRun('baked-ok', { outDir: outDir() }), timeLimitMs: 1 });
  assert.deepEqual([slow.exitCode, slow.fail!.class], [2, 'infrastructure']);
  assert.match(slow.fail!.detail, /time limit/);
});

// ---- the baseline entry, --fast ----

test('scorer --fast on the baseline entry: every gate passes on the public set, nothing is written', async () => {
  const before = filesOf(BASELINE);
  const out = outDir();
  const o = await scoreEntry({ entryDir: BASELINE, fast: true, threads: 6, outDir: out });
  assert.equal(o.exitCode, 0, o.fail?.detail);
  assert.equal(o.written, null);
  assert.deepEqual(filesOf(out), []);
  assert.deepEqual(filesOf(BASELINE), before);
  const s = o.score!;
  assert.deepEqual(o.reports.map((r) => [r.gate, r.passed]), [['accept', true], ['standard', true], ['opcost', true], ['chain', true], ['reject', true], ['security', true]]);
  assert.deepEqual(s.statements, { public: 24, fresh: 0, promotion: 0 });
  assert.equal(s.versions.prover, null);
  assert.equal(s.versions.vectorManifest, loadPublicSet(b, 'Z128+cap=5').manifestSha256);
  // RULES §4: every transaction plus the funding outputs. One figure per output profile: the size does
  // not depend on the proof. Profile 3 pays a token: its funding output 0 carries it (DEVIATIONS §14).
  assert.equal(s.sizeConstant, true);
  assert.deepEqual(s.runs.map((r) => r.totalBytes), Array.from({ length: 24 }, (_, k) => [100_214, 100_248, 100_258, 100_340][k % 4]));
  assert.equal(s.score, 100_340);
  assert.deepEqual([s.transactions, s.inputs, s.malleableBytes], [1, 12, 0]);
  assert.ok(s.worstInputOpCostPct > 90 && s.worstInputOpCostPct < 92, String(s.worstInputOpCostPct));
  assert.deepEqual([s.calc.lambda, s.calc.lambdaIop, s.calc.strictDigest, s.calc.restsOn], [128, 128.06, 127.21, 'powers batching, internally reviewed only']);
  // light tampers on all 24 runs: every one rejected, none refused by the encoder
  assert.deepEqual(s.gates.reject.fullRuns, []);
  for (const [family, c] of Object.entries({ ...s.gates.chain.byFamily, ...s.gates.reject.byFamily })) {
    if (family === 'honest') continue;
    assert.equal(c.rejected + c.skipped, c.cases, `${family}: ${JSON.stringify(c)}`);
    assert.equal(c.accepted + c.refused + c.sameBytes, 0, family);
  }
  assert.ok(summaryLines(o, true).some((l) => /This is not a score/.test(l)));
});

// ---- declared parameter sets (RULES §2.3) ----

const proverBin = process.env.STARK_PROVER ?? defaultProverPath();
const noProver = existsSync(proverBin) || process.env.STARK_REQUIRE_PROVER === '1' ? false : `no prover at ${proverBin}`;
test('scorer: a declared set below the floor fails G-security as candidate, before any proof is made', { skip: noProver }, async () => {
  const dir = join(tmp, 'below-floor');
  cpSync(BASELINE, dir, { recursive: true });
  rmSync(join(dir, 'score.json'), { force: true });
  const plan = JSON.parse(readFileSync(join(dir, 'plan.json'), 'utf8'));
  // 20 queries at rate 2^-9: the query round is far below 128 bits
  writeFileSync(join(dir, 'plan.json'), JSON.stringify({ ...plan, id: 'below-floor', set: 'Z128+cap=5+q=20' }, null, 1) + '\n');
  const cache = join(tmp, 'cache-below-floor'), out = outDir();
  const o = await scoreEntry({ entryDir: dir, fixture: true, threads: 2, outDir: out, cache, proverBin });
  assert.deepEqual([o.exitCode, o.fail?.class, o.fail?.gate], [1, 'candidate', 'security'], o.fail?.detail);
  assert.match(o.fail!.detail, /set Z128\+cap=5\+q=20: the calculator does not pass it: .*RULES §2\.3/);
  assert.deepEqual(filesOf(out), ['fail.json']);
  // the vk was made, the calculator said no, nothing was proved and nothing was kept
  assert.deepEqual(filesOf(join(cache, 'sets', b.prover.srcSha256.slice(0, 16))), []);
});

test('scorer: a set name outside the family or not canonical is a candidate failure at the entry', async () => {
  for (const [set, pattern] of [['Z128+cap=5+qpow=29', /qpow=29 is outside 0 … 28/], ['Z128+q=18+cap=5', /canonical/]] as [string, RegExp][]) {
    const dir = join(tmp, `bad-set-${n}`);
    cpSync(BASELINE, dir, { recursive: true });
    rmSync(join(dir, 'score.json'), { force: true });
    const plan = JSON.parse(readFileSync(join(dir, 'plan.json'), 'utf8'));
    writeFileSync(join(dir, 'plan.json'), JSON.stringify({ ...plan, id: `bad-set-${n}`, set }, null, 1) + '\n');
    const out = outDir();
    const o = await scoreEntry({ entryDir: dir, fixture: true, threads: 1, outDir: out, fast: true });
    assert.deepEqual([o.exitCode, o.fail?.class, o.fail?.gate], [1, 'candidate', 'entry'], o.fail?.detail);
    assert.match(o.fail!.detail, pattern);
  }
});
