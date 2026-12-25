// The stark section of results.json (HARNESS-CHANGES task 13). Acceptance: a Groth16-only export is
// byte-identical apart from the new key; an unreviewed row that is smaller than the reviewed one does
// not become the record. Also: statuses come from the maintainer's table only, open-system and withdrawn
// rows are not ranked, and a score.json that no longer describes its entry stops the export.
import assert from 'node:assert/strict';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { execFileSync } from 'node:child_process';
import { starkReviewStatusOf, type StarkReviewStatus } from '../harness/review-status.js';
import { AGENTS_FILE, buildBoard, buildSection, collect, compareRows, effectiveStatus, mergeStark, modelsOf, nodeCheckOf, readAuthorship, readReferences, readScore, scopeOf, todayTable, withoutStark, withToday, type StarkRow } from './export.js';
import { cacheDir } from './prover.js';
import { declaredSetDir, declaredSetsText, readDeclaredSetRecords } from './statements.js';
import { loadBenchmark, parseBoard, STARK_DIR } from './types.js';

const b = loadBenchmark();
const BOARD = 'private-spend.fixed-proof.bch-2026.128';
const ID = 'layout-a-1tx-cap5';
const ENTRY = join(STARK_DIR, 'submission', BOARD, ID);
const ROOT = fileURLToPath(new URL('../../', import.meta.url));
const tmp = mkdtempSync(join(tmpdir(), 'stark-export-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));

// the candidate entry: a declared set (RULES §2.3). Its row needs the set's vectors in this machine's
// cache (`pnpm stark:vectors --declared`, or one scoring run) or the maintainer's record of their
// manifest (stark/declared-sets.json); without both the export refuses the row.
const CANDIDATE = 'b28-p1-1tx-cap5';
const CANDIDATE_SET = 'Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28';
const candidateScored = existsSync(join(STARK_DIR, 'submission', BOARD, CANDIDATE, 'score.json'));
const candidateCached = existsSync(join(declaredSetDir(cacheDir(), b.prover.srcSha256, CANDIDATE_SET), 'MANIFEST.sha256'));
const candidateRecorded = readDeclaredSetRecords()[CANDIDATE_SET]?.proverSrcSha256 === b.prover.srcSha256;
const needsCache = !candidateScored ? 'the candidate entry has no score.json' : candidateCached || candidateRecorded ? false : `the declared set ${CANDIDATE_SET} is not in the cache (pnpm stark:vectors --declared)`;

const rowById = (id: string, c = collect(b)): StarkRow => {
  const board = c.boards.find((x) => x.id === BOARD);
  assert.ok(board, `no board ${BOARD}`);
  const row = board.entries.find((e) => e.id === id);
  assert.ok(row, `no row ${id}`);
  return row;
};
const baselineRow = (): Omit<StarkRow, 'rank' | 'unranked' | 'candidate'> => { const { rank: _r, unranked: _u, candidate: _c, ...row } = rowById(ID); return row; };
const readJson = (file: string): any => JSON.parse(readFileSync(file, 'utf8'));
const variant = (id: string, score: number, status: StarkReviewStatus, tier = 'fixed-proof') => ({ ...baselineRow(), id, score, status, tier });

test('the baseline entry: active boards, unreviewed rows, no record', () => {
  const { boards, stale } = collect(b);
  // without the declared set in the cache the candidate's row is refused, and said so; nothing else is stale
  if (needsCache && candidateScored) assert.match(stale.join('\n'), /^.*b28-p1-1tx-cap5: declared set .* not in the cache.*$/);
  else assert.deepEqual(stale, []);
  assert.ok(boards.length >= 1);
  const board = boards.find((x) => x.id === BOARD)!;
  assert.ok(board);
  assert.equal(board.ranked, true);
  assert.equal(board.record, null);
  const row = rowById(ID, { boards, stale, unscored: [], notes: [] });
  assert.equal(row.status.status, 'unreviewed');
  assert.equal(row.rank, board.entries.length);
  assert.equal(row.score, 100_340);
  assert.equal(row.inputs, 12);
  assert.equal(row.transactions, 1);
  assert.equal(row.security.label, 'calculated, not proved');
  assert.deepEqual(row.runs, { public: 24, fresh: 16, promotion: 0, accepted: 40 });
  assert.equal(row.tampers.cases, row.tampers.rejected);
  assert.ok(row.tampers.cases > 50_000);
});

test('the candidate entries: smaller declared sets, unreviewed; ordered before baseline and not the record', { skip: needsCache }, () => {
  const { boards, stale } = collect(b);
  assert.deepEqual(stale, []);
  const board = boards.find((x) => x.id === BOARD)!;
  assert.deepEqual(board.entries.map((e) => [e.id, e.rank, e.status.status, e.candidate]), [
    ['d28-p2-1tx-cap5', 1, 'unreviewed', true],
    [CANDIDATE, 2, 'unreviewed', true],
    [ID, 3, 'unreviewed', true],
  ]);
  assert.equal(board.record, null);
  const row = board.entries.find((e) => e.id === CANDIDATE)!;
  assert.equal(row.score, 83_932);
  assert.deepEqual([row.transactions, row.inputs, row.sizeConstant, row.malleableBytes], [1, 10, true, 0]);
  assert.deepEqual([row.set, row.setKind], [CANDIDATE_SET, 'declared']);
  assert.deepEqual(row.runs, { public: 24, fresh: 16, promotion: 0, accepted: 40 });
  assert.equal(row.tampers.cases, row.tampers.rejected);
  // what a reader must see next to the smaller number
  assert.ok(row.warnings.some((w) => /Not reviewed: the gates do not show soundness/.test(w)));
  assert.ok(row.warnings.some((w) => /Declared parameter set/.test(w)));
  // every round term of the calculator, each at or above the floor, for the declared parameters
  assert.deepEqual(Object.keys(row.security.rounds).sort(), ['ali', 'batch', 'deep', 'fold1', 'query']);
  for (const r of Object.values(row.security.rounds)) assert.ok(r.bits >= 128 && r.theorem.length > 0);
  assert.deepEqual([row.security.params.logBlowup, row.security.params.queries, row.security.params.capHeight], [12, 18, 5]);
  assert.deepEqual(row.security.params.powBitsPerSite, { batch: 28, commit: 13, lookup: 0, ood: 0, query: 23 });
  // the maintainer reviews the baseline, not the candidates: the record is the baseline, at the larger score
  const reviewed: StarkReviewStatus = { status: 'reviewed', reason: 'test', entrySha256: rowById(ID).files.entrySha256 };
  const after = collect(b, { statuses: { [`${BOARD}/${ID}`]: reviewed } }).boards.find((x) => x.id === BOARD)!;
  assert.deepEqual(after.record, { id: ID, score: 100_340 });
  assert.deepEqual(after.entries.map((e) => [e.id, e.rank, e.candidate]), [
    ['d28-p2-1tx-cap5', 1, true],
    [CANDIDATE, 2, true],
    [ID, 3, false],
  ]);
});

test('scopeOf reflects fixed-proof and open-system boards dynamically', () => {
  const { boards, stale } = collect(b);
  assert.deepEqual(stale, []);
  const fixedOnly = boards.filter((x) => x.tier === 'fixed-proof');
  const openOnly = boards.filter((x) => x.tier === 'open-system');
  assert.match(scopeOf(fixedOnly)[0]!, /BATCHING-PROOF\.md, powers batching, internally reviewed only/);
  assert.doesNotMatch(scopeOf(fixedOnly)[0]!, /whir_bits/);
  if (openOnly.length > 0) {
    assert.match(scopeOf(openOnly)[0]!, /whir_bits 0\.4\.0-draft \(experimental, unreviewed\)/);
    assert.doesNotMatch(scopeOf(openOnly)[0]!, /BATCHING-PROOF\.md/);
    assert.match(scopeOf(boards)[0]!, /fixed-proof rows rest on published theorems plus one in-repo lemma \(BATCHING-PROOF\.md.*open-system rows rest on published theorems via whir_bits 0\.4\.0-draft \(experimental, unreviewed\)/);
  }
});

test('a declared set that is not in the cache: the row is checked against stark/declared-sets.json, and refused without a matching record', { skip: !candidateScored ? 'the candidate entry has no score.json' : false }, () => {
  const stark = join(tmp, 'stark-declared');
  mkdirSync(join(stark, 'submission', BOARD), { recursive: true });
  symlinkSync(join(STARK_DIR, 'statements'), join(stark, 'statements'));
  cpSync(join(STARK_DIR, 'submission', BOARD, CANDIDATE), join(stark, 'submission', BOARD, CANDIDATE), { recursive: true });
  const emptyCache = join(tmp, 'no-cache');
  const score = readJson(join(stark, 'submission', BOARD, CANDIDATE, 'score.json')) as { versions: { vectorManifest: string } };
  const run = () => collect(b, { starkDir: stark, cacheRoot: emptyCache });
  // no cache and no record: refused, with the command that makes both
  assert.match(run().stale.join('\n'), /not in the cache .* and stark\/declared-sets\.json has no record of it for the pinned prover; make them with pnpm stark:vectors --declared '.*' --record/);
  // the record of the scoring machine: the row is listed without a prover or a cache
  writeFileSync(join(stark, 'declared-sets.json'), declaredSetsText({ [CANDIDATE_SET]: { proverSrcSha256: b.prover.srcSha256, manifestSha256: score.versions.vectorManifest } }));
  const ok = run();
  assert.deepEqual(ok.stale, []);
  assert.deepEqual(ok.boards[0]!.entries.map((e) => [e.id, e.setKind, e.candidate]), [[CANDIDATE, 'declared', true]]);
  // a record of another manifest, or for another prover, does not pass the row
  writeFileSync(join(stark, 'declared-sets.json'), declaredSetsText({ [CANDIDATE_SET]: { proverSrcSha256: b.prover.srcSha256, manifestSha256: 'ab'.repeat(32) } }));
  assert.match(run().stale.join('\n'), /vector manifest .*, stark\/declared-sets\.json records abab/);
  writeFileSync(join(stark, 'declared-sets.json'), declaredSetsText({ [CANDIDATE_SET]: { proverSrcSha256: 'cd'.repeat(32), manifestSha256: score.versions.vectorManifest } }));
  assert.match(run().stale.join('\n'), /has no record of it for the pinned prover/);
  // the committed record is the one the candidate's score names
  assert.equal(readDeclaredSetRecords()[CANDIDATE_SET]?.manifestSha256, score.versions.vectorManifest);
});

test('node-check.json becomes the row\'s nodeCheck only for the files and the score it was made for', () => {
  const s = readScore(readJson(join(ENTRY, 'score.json')), 'score.json');
  const row = rowById(ID);
  const file = join(ENTRY, 'node-check.json');
  assert.deepEqual(nodeCheckOf(undefined, s, row.files.entrySha256, b.rulesVersion), { nodeCheck: null });
  if (!existsSync(file)) return;
  const n = readJson(file);
  const good = nodeCheckOf(n, s, row.files.entrySha256, b.rulesVersion);
  assert.equal(good.why, undefined);
  assert.deepEqual(good.nodeCheck, row.nodeCheck);
  assert.deepEqual([good.nodeCheck!.agreement, good.nodeCheck!.runs, good.nodeCheck!.column === n.column], ['agrees', 40, true]);
  assert.match(good.nodeCheck!.column, /token twins/);
  // made for other files, another score, other rules, or not a result file: not shown, with the reason
  assert.match(nodeCheckOf(n, s, 'ab'.repeat(32), b.rulesVersion).why!, /other files of the entry/);
  assert.match(nodeCheckOf({ ...n, score: { ...n.score, score: n.score.score + 1 } }, s, row.files.entrySha256, b.rulesVersion).why!, /another score\.json/);
  assert.match(nodeCheckOf(n, s, row.files.entrySha256, 'draft-v0').why!, /made under rules/);
  assert.match(nodeCheckOf({ schema: 'x' }, s, row.files.entrySha256, b.rulesVersion).why!, /not a stark-node-check-v1 file/);
  assert.match(nodeCheckOf(null, s, row.files.entrySha256, b.rulesVersion).why!, /not a stark-node-check-v1 file/);
  for (const bad of [nodeCheckOf(n, s, 'ab'.repeat(32), b.rulesVersion), nodeCheckOf(null, s, row.files.entrySha256, b.rulesVersion)]) assert.equal(bad.nodeCheck, null);
});

test('an unreviewed row smaller than the reviewed one does not become the record', () => {
  const board = parseBoard(b, BOARD);
  const out = buildBoard(b, board, [
    variant('big-reviewed', 100_000, { status: 'reviewed' }),
    variant('small-unreviewed', 90_000, { status: 'unreviewed' }),
  ]);
  assert.deepEqual(out.record, { id: 'big-reviewed', score: 100_000 });
  // maintainer decision on RULES §8: the unreviewed row is listed and ordered, marked as a candidate
  assert.deepEqual(out.entries.map((e) => [e.id, e.rank, e.candidate]), [['small-unreviewed', 1, true], ['big-reviewed', 2, false]]);
  // no reviewed row: no record at all
  assert.equal(buildBoard(b, board, [variant('only', 90_000, { status: 'unreviewed' })]).record, null);
  // every row of every status: a candidate is exactly a listed row that is not reviewed, and the record is never one
  const all = buildBoard(b, board, (['reviewed', 'unreviewed', 'withdrawn', 'declined'] as const).map((status, i) => variant(`row-${status}`, 90_000 - i, { status })));
  assert.deepEqual(all.entries.map((e) => [e.id, e.rank, e.candidate]), [['row-unreviewed', 1, true], ['row-reviewed', 2, false], ['row-declined', null, false], ['row-withdrawn', null, false]]);
  assert.deepEqual(all.record, { id: 'row-reviewed', score: 90_000 });
  for (const e of all.entries) if (e.candidate) assert.ok(e.warnings !== undefined && all.record!.id !== e.id);
});

test('withdrawn rows and unreviewed open-system rows are listed but not ranked', () => {
  const out = buildBoard(b, parseBoard(b, 'private-spend.open-system.bch-2026.128'), [
    variant('withdrawn', 80_000, { status: 'withdrawn' }),
    variant('open-claimed', 70_000, { status: 'unreviewed' }, 'open-system'),
    variant('open-reviewed', 95_000, { status: 'reviewed' }, 'open-system'),
  ]);
  assert.deepEqual(out.entries.map((e) => [e.id, e.rank, e.unranked ?? null]), [
    ['open-reviewed', 1, null],
    ['open-claimed', null, 'open-system rows are unranked until reviewed'],
    ['withdrawn', null, 'withdrawn'],
  ]);
  assert.deepEqual(out.record, { id: 'open-reviewed', score: 95_000 });
});

test('RULES §4 tie-breaks: inputs, transactions, worst input, acceptance date, id', () => {
  const r = (id: string, x: Partial<StarkRow>) => ({ ...variant(id, 100, { status: 'unreviewed' }), ...x });
  const rows = [
    r('e', { status: { status: 'unreviewed' } }),
    r('d', { status: { status: 'unreviewed', accepted: '2027-01-02' } }),
    r('c', { status: { status: 'unreviewed', accepted: '2027-01-01' } }),
    r('b', { worstInputOpCostPct: 50 }),
    r('a', { transactions: 0 }),
    r('z', { inputs: 1 }),
  ].sort(compareRows);
  assert.deepEqual(rows.map((x) => x.id), ['z', 'a', 'b', 'c', 'd', 'e']);
});

test('statuses come from the table, and only STARK statuses apply', () => {
  assert.equal(starkReviewStatusOf(BOARD, 'not-listed').status, 'unreviewed');
  assert.equal(starkReviewStatusOf(BOARD, ID).status, 'unreviewed');
  assert.throws(() => starkReviewStatusOf(BOARD, 'x', { [`${BOARD}/x`]: { status: 'baseline' } }), /does not apply/);
  assert.throws(() => starkReviewStatusOf(BOARD, 'x', { [`${BOARD}/x`]: { status: 'reviewed', accepted: '9 Dec' } }), /YYYY-MM-DD/);
});

// the committed results.json before the stark section existed; null outside a git checkout that has it
const beforeStark = ((): string | null => {
  try { return execFileSync('git', ['show', 'cd511b2:results.json'], { cwd: ROOT, encoding: 'utf8', maxBuffer: 1 << 26, stdio: ['ignore', 'pipe', 'ignore'] }); } catch { return null; }
})();
test('a Groth16-only artifact keeps every byte apart from the new key', { skip: beforeStark === null ? 'needs a git checkout with commit cd511b2 (results.json before the stark section)' : false }, () => {
  const before = beforeStark!;
  assert.equal(JSON.parse(before).stark, undefined);
  const section = buildSection(b, collect(b).boards, readReferences(JSON.parse(readFileSync(join(STARK_DIR, 'references.json'), 'utf8'))), '2026-12-09T00:00:00.000Z');
  const merged = mergeStark(before, section);
  assert.equal(withoutStark(merged), before);
  assert.ok(merged.startsWith(before.slice(0, before.lastIndexOf('\n}'))), 'the old text is a prefix: the key is appended last');
  assert.deepEqual(Object.keys(JSON.parse(merged)).at(-1), 'stark');
  // merging again replaces the section and nothing else
  assert.equal(mergeStark(merged, section), merged);
  // pnpm benchmark:json writes `stark: previousArtifact?.stark`: undefined leaves the text unchanged
  const parsed = JSON.parse(before) as Record<string, unknown>;
  assert.equal(JSON.stringify({ ...parsed, stark: undefined }, null, 2) + '\n', before);
  // a file that does not round-trip is refused, because its bytes could not be kept
  assert.throws(() => mergeStark(JSON.stringify(parsed), section), /round-trip/);
});

test('a score.json that no longer describes the entry stops the export', () => {
  const stark = join(tmp, 'stark');
  mkdirSync(join(stark, 'submission', BOARD), { recursive: true });
  symlinkSync(join(STARK_DIR, 'statements'), join(stark, 'statements'));
  const dir = join(stark, 'submission', BOARD, ID);
  cpSync(ENTRY, dir, { recursive: true });
  assert.deepEqual(collect(b, { starkDir: stark }).stale, []);

  // plan.json changed after scoring: the fresh seed no longer matches
  const plan = readFileSync(join(dir, 'plan.json'), 'utf8');
  writeFileSync(join(dir, 'plan.json'), plan.replace('"valueSats": 2000', '"valueSats": 2001'));
  const c1 = collect(b, { starkDir: stark });
  assert.equal(c1.boards.length, 0);
  assert.match(c1.stale.join('\n'), /fresh seed .*plan\.json or code changed/);
  writeFileSync(join(dir, 'plan.json'), plan);

  // scored under other rules
  const score = readFileSync(join(dir, 'score.json'), 'utf8');
  writeFileSync(join(dir, 'score.json'), score.replace(`"rules": "${b.rulesVersion}"`, '"rules": "draft-v0"'));
  assert.match(collect(b, { starkDir: stark }).stale.join('\n'), /rules draft-v0/);

  writeFileSync(join(dir, 'score.json'), score);

  // a file outside the fresh seed changed after scoring (encode.mjs): the entry's files no longer match
  const enc = readFileSync(join(dir, 'encode.mjs'), 'utf8');
  writeFileSync(join(dir, 'encode.mjs'), enc + '\n// changed after scoring\n');
  assert.match(collect(b, { starkDir: stark }).stale.join('\n'), /entry files .*changed after scoring/);
  writeFileSync(join(dir, 'encode.mjs'), enc);
  assert.deepEqual(collect(b, { starkDir: stark }).stale, []);

  // a score from the weak sandbox, from a dirty harness, or from a scorer that did not pin the files
  for (const [from, to, why] of [
    ['"sandbox": "bwrap+node-permission"', '"sandbox": "node-permission"', /strict sandbox/],
    [/"harnessCommit": "([0-9a-f]{40})"/, '"harnessCommit": "$1+dirty"', /clean, committed harness/],
    [/\n "entrySha256": "[0-9a-f]{64}",/, '', /does not pin the entry's files/],
  ] as const) {
    const changed = score.replace(from as string, to);
    assert.notEqual(changed, score, String(from));
    writeFileSync(join(dir, 'score.json'), changed);
    assert.match(collect(b, { starkDir: stark }).stale.join('\n'), why);
  }
  writeFileSync(join(dir, 'score.json'), score);

  // no score.json: not listed, and said so
  rmSync(join(dir, 'score.json'));
  const c3 = collect(b, { starkDir: stark });
  assert.deepEqual([c3.boards.length, c3.stale.length], [0, 0]);
  assert.match(c3.unscored.join('\n'), /no score\.json/);
});

test('a reviewed status pins the entry\'s files: a change returns the row to unreviewed (RULES §8)', () => {
  const now = baselineRow().files.entrySha256;
  assert.match(now, /^[0-9a-f]{64}$/);
  const reviewed: StarkReviewStatus = { status: 'reviewed', reason: 'independent review', entrySha256: now };
  assert.deepEqual(effectiveStatus(reviewed, now), reviewed);
  const other = 'ab'.repeat(32);
  const after = effectiveStatus(reviewed, other);
  assert.equal(after.status, 'unreviewed');
  assert.match(after.reason!, /Changed since review/);
  assert.throws(() => effectiveStatus({ status: 'reviewed' }, now), /must pin entrySha256/);
  // statuses other than reviewed need no pin
  assert.deepEqual(effectiveStatus({ status: 'withdrawn', reason: 'x' }, now), { status: 'withdrawn', reason: 'x' });
  // through collect: a reviewed pin that no longer matches gives no record
  const table = { [`${BOARD}/${ID}`]: { ...reviewed, entrySha256: other } };
  const pinned = collect(b, { statuses: table });
  assert.equal(pinned.boards.find((x) => x.id === BOARD)!.record, null);
  assert.equal(rowById(ID, pinned).status.status, 'unreviewed');
  assert.deepEqual(collect(b, { statuses: { [`${BOARD}/${ID}`]: reviewed } }).boards.find((x) => x.id === BOARD)!.record, { id: ID, score: 100_340 });
  assert.throws(() => starkReviewStatusOf(BOARD, ID, { [`${BOARD}/${ID}`]: { status: 'reviewed', entrySha256: 'xyz' } }), /64 lowercase hex/);
});

test('every entry says which AI models worked on it, once', { skip: needsCache }, () => {
  const authorship = readAuthorship();
  const { boards } = collect(b);
  const keys = boards.flatMap((x) => x.entries.map((e) => `${x.id}/${e.id}`));
  for (const x of boards) for (const e of x.entries) assert.ok(e.models !== null, `${x.id}/${e.id}: no models in claims.json or stark/authorship.json`);
  for (const k of Object.keys(authorship)) assert.ok(keys.includes(k), `stark/authorship.json names ${k}, which is not an entry`);
  // the entry's own statement, the maintainer's record, unknown, and both at once
  assert.deepEqual(modelsOf('b/e', ['A'], {}), ['A']);
  assert.deepEqual(modelsOf('b/e', [], {}), []);
  assert.deepEqual(modelsOf('b/e', undefined, { 'b/e': ['B'] }), ['B']);
  assert.equal(modelsOf('b/e', undefined, {}), null);
  assert.throws(() => modelsOf('b/e', ['A'], { 'b/e': ['B'] }), /drops B/);
  assert.throws(() => modelsOf('b/e', ['A', 'B'], { 'b/e': ['B'] }), /json; remove the second/);
});

test('stark/AGENTS.md shows the results of today', { skip: needsCache }, () => {
  const { boards } = collect(b);
  const guide = readFileSync(AGENTS_FILE, 'utf8');
  assert.equal(withToday(guide, boards), guide, 'run pnpm stark:export');
  // a withdrawn row is never shown as the smallest, and the table names no record without a review
  const board = buildBoard(b, parseBoard(b, BOARD), [variant('gone', 1, { status: 'withdrawn', reason: 'x' }), variant('stands', 12_345, { status: 'unreviewed' })]);
  assert.match(todayTable([board]), /`stands` \(unreviewed\) \| 12,345 \| 1 tx, 12 inputs \| none yet \|/);
  assert.doesNotMatch(todayTable([board]), /gone/);
  assert.throws(() => withToday('no markers', boards), /no today:begin/);
});

test('a score.json with a failed gate is an error, not a row', () => {
  const s = JSON.parse(readFileSync(join(ENTRY, 'score.json'), 'utf8'));
  readScore(s, 'score.json');
  s.gates.reject.passed = false;
  assert.throws(() => readScore(s, 'score.json'), /passed is not true/);
});

test('declined rows are listed with the reason and never ranked; warnings name what a reader must know', () => {
  const board = parseBoard(b, BOARD);
  const out = buildBoard(b, board, [
    variant('small-declined', 80_000, { status: 'declined', reason: 'no owner table (RULES §8)' }),
    variant('unreviewed', 100_000, { status: 'unreviewed' }),
  ]);
  assert.deepEqual(out.entries.map((e) => [e.id, e.rank, e.unranked]), [['unreviewed', 1, undefined], ['small-declined', null, 'review declined']]);
  assert.equal(starkReviewStatusOf(BOARD, 'x', { [`${BOARD}/x`]: { status: 'declined' } }).status, 'declined');
  const row = baselineRow();
  assert.equal(row.setKind, 'registered');
  assert.ok(row.warnings.some((w) => /Not reviewed: the gates do not show soundness/.test(w)));
  assert.ok(!row.warnings.some((w) => /unlocking sizes differ/.test(w)), 'the baseline has the same unlocking sizes in every run');
  // every round term of the calculator is in the row (RULES §2.3)
  assert.deepEqual(Object.keys(row.security.rounds).sort(), ['ali', 'batch', 'deep', 'fold1', 'query']);
  for (const r of Object.values(row.security.rounds)) assert.ok(r.bits >= 128 && r.theorem.length > 0);
  assert.deepEqual([row.security.params.logBlowup, row.security.params.queries, row.security.params.capHeight], [9, 24, 5]);
});
