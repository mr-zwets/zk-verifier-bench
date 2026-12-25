// `pnpm stark:triage` (HARNESS-CHANGES task 16). Acceptance: a change that edits a harness file or
// another entry is refused before any entry code runs. The tests build small git repositories in a
// temporary directory and triage branches that are never checked out.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readdirSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { after, test } from 'node:test';
import { main, modelsAtBase, parseLsTree, parseRawDiff, triage, TriageError, triageChanges, type TriageRule } from './triage.js';
import { loadBenchmark } from './types.js';

const benchmark = loadBenchmark();
const BOARD = 'private-spend.fixed-proof.bch-2026.128';
const SUB = `stark/submission/${BOARD}`;
const tmp = mkdtempSync(join(tmpdir(), 'stark-triage-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));

const repo = join(tmp, 'repo');
const g = (...args: string[]) => execFileSync('git', ['-C', repo, '-c', 'user.name=t', '-c', 'user.email=t@example.invalid', '-c', 'commit.gpgsign=false', '-c', 'core.hooksPath=/dev/null', ...args], { stdio: ['ignore', 'pipe', 'pipe'] }).toString();
const put = (path: string, content: string | Buffer = 'x\n') => { mkdirSync(dirname(join(repo, path)), { recursive: true }); writeFileSync(join(repo, path), content); };
/** a marker an encoder would leave if anything imported it */
const MARKER = join(tmp, 'entry-code-ran');
const ENCODER = `import { writeFileSync } from 'node:fs';\nwriteFileSync(${JSON.stringify(MARKER)}, 'ran');\nexport const encode = () => { throw new Error('ran'); };\n`;
/** what triage asks of an entry's claims.json (RULES §3); the loader checks the rest */
const CLAIMS = '{"models":["Model A"],"nextStep":"try a larger cap"}\n';
const entryFiles = (id: string) => { put(`${SUB}/${id}/claims.json`, CLAIMS); put(`${SUB}/${id}/plan.json`, `{"id":"${id}"}\n`); put(`${SUB}/${id}/encode.mjs`, ENCODER); put(`${SUB}/${id}/code/a.hex`, '51\n'); };

mkdirSync(repo);
g('init', '-q', '-b', 'main');
put('package.json', '{}\n');
put('src/stark/score.ts', '// the harness\n');
put('stark/RULES.md', 'rules\n');
entryFiles('base-entry');
put(`${SUB}/base-entry/score.json`, '{"score":1}\n');
g('add', '-A');
g('commit', '-q', '-m', 'base');

/** A branch from main with one commit made by `edit`; main is checked out again afterwards. */
function branch(name: string, edit: () => void): string {
  g('checkout', '-q', '-b', name, 'main');
  edit();
  g('add', '-A');
  g('commit', '-q', '-m', name);
  g('checkout', '-q', 'main');
  return name;
}
const rulesOf = (head: string, ownEntry = false): TriageRule[] => triage('main', { repo, head, ownEntry, benchmark }).findings.map((f) => f.rule);

test('a new entry directory and nothing else passes, and no entry code has run', () => {
  const head = branch('good', () => entryFiles('new-entry'));
  const r = triage('main', { repo, head, benchmark });
  assert.deepEqual(r.findings, []);
  assert.equal(r.pass, true);
  assert.equal(r.entryDir, `${SUB}/new-entry`);
  assert.equal(r.board, BOARD);
  assert.equal(r.id, 'new-entry');
  assert.equal(r.existingEntry, false);
  assert.equal(r.files, 4);
  assert.equal(r.changed, 4);
  // triage read git objects: the branch was not checked out and its encoder was not imported
  assert.equal(existsSync(join(repo, SUB, 'new-entry')), false);
  assert.equal(existsSync(MARKER), false);
  assert.equal(main(['main', '--head', head], () => {}, () => {}, repo), 0);
});

test('a change to a harness file is refused, with or without an entry beside it', () => {
  assert.deepEqual(rulesOf(branch('harness-only', () => put('src/stark/score.ts', '// changed\n'))), ['outside']);
  const head = branch('harness-and-entry', () => { entryFiles('sneaky'); put('src/stark/score.ts', '// changed\n'); put('package.json', '{"scripts":{}}\n'); });
  const r = triage('main', { repo, head, benchmark });
  assert.equal(r.pass, false);
  assert.deepEqual(r.findings.map((f) => [f.rule, f.path]), [['outside', 'package.json'], ['outside', 'src/stark/score.ts']]);
  assert.equal(main(['main', '--head', head], () => {}, () => {}, repo), 1);
  assert.equal(existsSync(MARKER), false);
});

test('removing or adding a file outside the entry is refused: rules, a new top-level file, a file beside the entries', () => {
  assert.deepEqual(rulesOf(branch('rm-rules', () => { entryFiles('e1'); rmSync(join(repo, 'stark/RULES.md')); })), ['outside']);
  assert.deepEqual(rulesOf(branch('add-top', () => { entryFiles('e2'); put('.github/workflows/x.yml', 'on: push\n'); })), ['outside']);
  assert.deepEqual(rulesOf(branch('beside', () => { entryFiles('e3'); put(`${SUB}/README.md`); })), ['outside']);
  assert.deepEqual(rulesOf(branch('beside-board', () => { entryFiles('e4'); put('stark/submission/notes.txt'); })), ['outside']);
});

test('a moved file is a removal and an addition: moving a harness file into the entry is refused', () => {
  const head = branch('move', () => { entryFiles('mover'); g('mv', 'src/stark/score.ts', `${SUB}/mover/score.ts`); });
  assert.deepEqual(rulesOf(head), ['outside']);
});

test('another entry: a second directory, or an entry that exists at the base', () => {
  assert.deepEqual(rulesOf(branch('two', () => { entryFiles('one-a'); entryFiles('one-b'); })), ['several-entries']);
  assert.deepEqual(rulesOf(branch('both', () => { entryFiles('mine'); put(`${SUB}/base-entry/encode.mjs`, 'export const encode = 1;\n'); })), ['several-entries']);
  const head = branch('edit-existing', () => put(`${SUB}/base-entry/encode.mjs`, 'export const encode = 1;\n'));
  assert.deepEqual(rulesOf(head), ['existing-entry']);
  // the maintainer has checked that the entry is the author's own
  const own = triage('main', { repo, head, ownEntry: true, benchmark });
  assert.equal(own.pass, true);
  assert.equal(own.existingEntry, true);
  assert.equal(main(['main', '--head', head, '--own-entry'], () => {}, () => {}, repo), 0);
});

test('an id that was taken on the base after the branch point is an existing entry', () => {
  const head = branch('late', () => entryFiles('raced'));
  g('checkout', '-q', '-b', 'main2', 'main');
  entryFiles('raced');
  put(`${SUB}/raced/plan.json`, '{"id":"raced","by":"someone else"}\n');
  g('add', '-A');
  g('commit', '-q', '-m', 'raced, merged first');
  g('checkout', '-q', 'main');
  assert.deepEqual(triage('main2', { repo, head, benchmark }).findings.map((f) => f.rule), ['existing-entry']);
  assert.equal(triage('main', { repo, head, benchmark }).pass, true);
});

test('result files: added, changed or removed, in any letter case', () => {
  for (const name of ['score.json', 'fail.json', 'node-check.json', 'Score.JSON']) {
    assert.deepEqual(rulesOf(branch(`add-${name}`, () => { entryFiles(`r-${name.toLowerCase().replace(/[^a-z]/g, '')}`); put(`${SUB}/r-${name.toLowerCase().replace(/[^a-z]/g, '')}/${name}`, '{}\n'); })), ['result-file'], name);
  }
  assert.deepEqual(rulesOf(branch('change-score', () => put(`${SUB}/base-entry/score.json`, '{"score":0}\n')), true), ['result-file']);
  assert.deepEqual(rulesOf(branch('remove-score', () => rmSync(join(repo, SUB, 'base-entry/score.json'))), true), ['result-file']);
  // a file of that name deeper in the entry is not a result file
  assert.deepEqual(rulesOf(branch('nested-score', () => { entryFiles('nested'); put(`${SUB}/nested/lib/score.json`, '{}\n'); })), []);
});

test('the board directory and the id', () => {
  assert.deepEqual(rulesOf(branch('bad-board', () => { put('stark/submission/my-board/e/plan.json'); put('stark/submission/my-board/e/claims.json', CLAIMS); })), ['board']);
  const closedBench = { ...benchmark, categories: { ...benchmark.categories, 'closed-cat': { statement: 'closed-cat/X1', open: false, zeroKnowledgeRequired: false, publicValues: null } } };
  const closedHead = branch('closed-board', () => { put('stark/submission/closed-cat.fixed-proof.bch-2026.128/e/plan.json'); put('stark/submission/closed-cat.fixed-proof.bch-2026.128/e/claims.json', CLAIMS); });
  assert.deepEqual(triage('main', { repo, head: closedHead, benchmark: closedBench }).findings.map((f) => f.rule), ['board']);
  assert.deepEqual(rulesOf(branch('open-g1-board', () => { put('stark/submission/general-program.open-system.bch-2026.128/e/plan.json'); put('stark/submission/general-program.open-system.bch-2026.128/e/claims.json', CLAIMS); })), []);
  assert.deepEqual(rulesOf(branch('bad-id', () => { put(`${SUB}/My_Entry/plan.json`); put(`${SUB}/My_Entry/claims.json`, CLAIMS); })), ['id']);
});

test('a new entry names its AI models and a next step; so does a change to an entry', () => {
  const claims = (id: string, text: string | null) => branch(`claims-${id}`, () => { entryFiles(id); if (text === null) rmSync(join(repo, SUB, id, 'claims.json')); else put(`${SUB}/${id}/claims.json`, text); });
  const refused = (id: string, text: string | null, why: RegExp) => {
    const f = triage('main', { repo, head: claims(id, text), benchmark }).findings;
    assert.deepEqual(f.map((x) => x.rule), ['claims'], id);
    assert.match(f[0]!.detail, why);
  };
  refused('c-none', null, /missing/);
  refused('c-text', 'not json', /not JSON/);
  refused('c-models', '{"nextStep":"x"}', /"models" is missing/);
  refused('c-empty-name', '{"models":[" "],"nextStep":"x"}', /model name/);
  refused('c-twice', '{"models":["A","A"],"nextStep":"x"}', /twice/);
  refused('c-next', '{"models":[],"nextStep":" "}', /"nextStep" is missing/);
  assert.deepEqual(rulesOf(claims('c-by-hand', '{"models":[],"nextStep":"x"}')), []);
  assert.deepEqual(rulesOf(branch('c-own', () => rmSync(join(repo, SUB, 'base-entry/claims.json'))), true), ['claims']);
  // the usual case: an entry from before the two fields, changed in another file
  g('checkout', '-q', '-b', 'old-main', 'main');
  put(`${SUB}/base-entry/claims.json`, '{"zeroKnowledge":true}\n');
  put('stark/authorship.json', JSON.stringify({ entries: { [`${BOARD}/base-entry`]: { models: ['Model B', 'Model C'] } } }));
  g('add', '-A');
  g('commit', '-q', '-m', 'an entry from before the fields');
  const update = (name: string, text: string | null) => {
    g('checkout', '-q', '-b', name, 'old-main');
    put(`${SUB}/base-entry/encode.mjs`, 'export const encode = 3;\n');
    if (text !== null) put(`${SUB}/base-entry/claims.json`, text);
    g('add', '-A');
    g('commit', '-q', '-m', name);
    g('checkout', '-q', 'main');
    return triage('old-main', { repo, head: name, ownEntry: true, benchmark }).findings;
  };
  assert.deepEqual(update('u-none', null).map((f) => f.rule), ['claims']);
  // a model recorded for the entry stays on its list
  const drops = update('u-drops', '{"models":["Model B","Model D"],"nextStep":"x"}');
  assert.deepEqual(drops.map((f) => f.rule), ['claims']);
  assert.match(drops[0]!.detail, /drops "Model C"/);
  assert.deepEqual(update('u-keeps', '{"models":["Model B","Model C","Model D"],"nextStep":"x"}'), []);
  assert.deepEqual(rulesOf(branch('c-drop-own', () => put(`${SUB}/base-entry/claims.json`, '{"models":[],"nextStep":"x"}')), true), ['claims']);
  assert.deepEqual(modelsAtBase('{"models":["A"]}', '{"entries":{"k":{"models":["B"]}}}', 'k'), ['A']);
  assert.deepEqual(modelsAtBase(null, null, 'k'), []);
  // a base file that cannot be read: triage could not run (2), the change is not refused (1)
  for (const bad of ['not json', 'null', '{"models":"x"}']) assert.throws(() => modelsAtBase(bad, null, 'k'), TriageError);
  assert.throws(() => modelsAtBase(null, 'not json', 'k'), TriageError);
  g('checkout', '-q', '-b', 'bad-main', 'main');
  put(`${SUB}/base-entry/claims.json`, 'not json');
  g('add', '-A');
  g('commit', '-q', '-m', 'a base file that does not parse');
  g('checkout', '-q', '-b', 'u-bad-base');
  put(`${SUB}/base-entry/claims.json`, CLAIMS);
  g('add', '-A');
  g('commit', '-q', '-m', 'update');
  g('checkout', '-q', 'main');
  assert.equal(main(['bad-main', '--head', 'u-bad-base', '--own-entry'], () => {}, () => {}, repo), 2);
  // a file over the size limit is refused by its listed size and not read
  const path = `${SUB}/x/claims.json`;
  const big = triageChanges({ benchmark, existsAtBase: () => false, headText: () => { throw new Error('read'); }, changes: [{ status: 'A', oldMode: '000000', newMode: '100644', path }], headFiles: () => [{ mode: '100644', type: 'blob', bytes: benchmark.limits.entryBytes + 1, path }] });
  assert.deepEqual(big.findings.map((f) => f.rule), ['bytes', 'claims']);
});

test('file types and names: a symlink, a hidden file, a name the loader refuses', () => {
  assert.deepEqual(rulesOf(branch('symlink', () => { entryFiles('linker'); symlinkSync('../../../../src/stark/score.ts', join(repo, SUB, 'linker/lib.mjs')); })), ['file-type']);
  assert.deepEqual(rulesOf(branch('hidden', () => { entryFiles('hider'); put(`${SUB}/hider/.gitattributes`, '* -diff\n'); })), ['file-name']);
  assert.deepEqual(rulesOf(branch('hidden-dir', () => { entryFiles('hider2'); put(`${SUB}/hider2/.x/a.mjs`); })), ['file-name']);
  assert.deepEqual(rulesOf(branch('space', () => { entryFiles('spacer'); put(`${SUB}/spacer/a b.mjs`); })), ['file-name']);
  assert.deepEqual(rulesOf(branch('newline', () => { entryFiles('nl'); put(`${SUB}/nl/a\nb.mjs`); })), ['file-name']);
});

test('the file caps of RULES §3, on the entry directory at the head', () => {
  const { entryFiles: maxFiles, entryBytes } = benchmark.limits;
  const fill = (id: string, n: number) => { for (let i = 0; i < n; i++) put(`${SUB}/${id}/lib/f${i}.mjs`, `// ${i}\n`); };
  assert.deepEqual(rulesOf(branch('at-cap', () => { entryFiles('full'); fill('full', maxFiles - 4); })), []);
  assert.deepEqual(rulesOf(branch('over-cap', () => { entryFiles('fuller'); fill('fuller', maxFiles - 3); })), ['file-count']);
  assert.deepEqual(rulesOf(branch('big', () => { entryFiles('big'); put(`${SUB}/big/lib/blob.bin`, Buffer.alloc(entryBytes)); })), ['bytes']);
  // the caps are on the whole directory, not on the files this change adds
  const head = branch('grow-existing', () => { for (let i = 0; i < maxFiles; i++) put(`${SUB}/base-entry/lib/g${i}.mjs`); });
  assert.deepEqual(rulesOf(head, true), ['file-count']);
});

test('an emptied entry directory and an empty change are refused', () => {
  assert.deepEqual(rulesOf(branch('delete', () => { for (const f of ['plan.json', 'claims.json', 'encode.mjs', 'code']) rmSync(join(repo, SUB, 'base-entry', f), { recursive: true }); }), true), ['removed']);
  assert.deepEqual(rulesOf(branch('delete-all', () => rmSync(join(repo, SUB, 'base-entry'), { recursive: true })), true), ['result-file', 'removed']);
  assert.deepEqual(triage('main', { repo, head: 'main', benchmark }).findings.map((f) => f.rule), ['empty']);
  assert.equal(main(['main', '--head', 'main'], () => {}, () => {}, repo), 1);
});

test('the change is the merge base against the head: commits that only the base has are not counted', () => {
  const head = branch('behind', () => entryFiles('behind'));
  g('checkout', '-q', '-b', 'main3', 'main');
  put('src/stark/score.ts', '// the harness moved on\n');
  g('add', '-A');
  g('commit', '-q', '-m', 'harness change on the base');
  g('checkout', '-q', 'main');
  assert.equal(triage('main3', { repo, head, benchmark }).pass, true);
  // and a change that is reverted inside the branch leaves no trace to refuse, while one that is kept does
  const kept = branch('kept', () => { entryFiles('kept'); put('stark/RULES.md', 'my rules\n'); });
  assert.deepEqual(rulesOf(kept), ['outside']);
});

test('triage that cannot run is exit code 2, not a refusal and not a pass', () => {
  assert.throws(() => triage('no-such-ref', { repo, benchmark }), TriageError);
  assert.throws(() => triage('main', { repo, head: '--output=/tmp/x', benchmark }), TriageError);
  assert.throws(() => triage('main', { repo: tmp, benchmark }), TriageError);
  const errs: string[] = [];
  assert.equal(main(['no-such-ref'], () => {}, (s) => errs.push(s), repo), 2);
  assert.match(errs.join('\n'), /could not run/);
  assert.equal(main([], () => {}, () => {}, repo), 2);
  assert.equal(main(['main', '--unknown'], () => {}, () => {}, repo), 2);
  assert.equal(main(['main', 'extra'], () => {}, () => {}, repo), 2);
  // histories without a common ancestor
  g('checkout', '-q', '--orphan', 'orphan');
  g('commit', '-q', '--allow-empty', '-m', 'orphan');
  g('checkout', '-q', 'main');
  assert.throws(() => triage('main', { repo, head: 'orphan', benchmark }), /no common ancestor/);
});

test('the rules without git: a submodule link, a path with "..", a listing that is cut short', () => {
  const dir = `${SUB}/x`;
  const base = { benchmark, existsAtBase: () => false, headText: () => CLAIMS };
  const sub = triageChanges({ ...base, changes: [{ status: 'A', oldMode: '000000', newMode: '160000', path: `${dir}/dep` }], headFiles: () => [{ mode: '160000', type: 'commit', bytes: 0, path: `${dir}/dep` }] });
  assert.deepEqual(sub.findings.map((f) => f.rule), ['file-type']);
  const dots = triageChanges({ ...base, changes: [{ status: 'A', oldMode: '000000', newMode: '100644', path: `${SUB}/x/../../../src/a.ts` }], headFiles: () => [] });
  assert.deepEqual(dots.findings.map((f) => f.rule), ['outside']);
  const many = triageChanges({ ...base, changes: Array.from({ length: 50 }, (_, i) => ({ status: 'M', oldMode: '100644', newMode: '100644', path: `src/f${i}.ts` })), headFiles: () => [] });
  assert.equal(many.pass, false);
  assert.equal(many.findings.length, 21);
  assert.match(many.findings[20]!.detail, /30 more/);
});

test('the parsers refuse output they do not understand', () => {
  assert.deepEqual(parseRawDiff(Buffer.from(':000000 100644 0000 abcd A\0a/b c\0')), [{ oldMode: '000000', newMode: '100644', status: 'A', path: 'a/b c' }]);
  assert.throws(() => parseRawDiff(Buffer.from('garbage\0path\0')), TriageError);
  assert.deepEqual(parseLsTree(Buffer.from('100644 blob abcd      12\ta/b\tc\0')), [{ mode: '100644', type: 'blob', bytes: 12, path: 'a/b\tc' }]);
  assert.throws(() => parseLsTree(Buffer.from('garbage\0')), TriageError);
});

test('this repository: the entries of the board are inside what triage calls an entry directory', () => {
  // the committed tree itself must have the shape triage enforces
  const root = new URL('../../stark/submission/', import.meta.url);
  for (const board of readdirSync(root)) for (const id of readdirSync(new URL(`${board}/`, root))) {
    const r = triageChanges({ benchmark, existsAtBase: () => false, headText: () => CLAIMS, changes: [{ status: 'A', oldMode: '000000', newMode: '100644', path: `stark/submission/${board}/${id}/plan.json` }], headFiles: () => [{ mode: '100644', type: 'blob', bytes: 1, path: `stark/submission/${board}/${id}/plan.json` }] });
    assert.deepEqual(r.findings, [], `${board}/${id}`);
  }
});

test('a local run: the note about uncommitted changes does not count result files of a scoring run', () => {
  const run = () => { const errs: string[] = []; main(['main'], () => {}, (e) => errs.push(e), repo); return errs.join('\n'); };
  assert.equal(run(), '');
  put(`${SUB}/base-entry/fail.json`, '{}\n');
  put(`${SUB}/base-entry/node-check.json`, '{}\n');
  assert.equal(run(), '');
  put(`${SUB}/base-entry/notes.txt`);
  assert.match(run(), /uncommitted changes/);
  for (const f of ['fail.json', 'node-check.json', 'notes.txt']) rmSync(join(repo, SUB, 'base-entry', f));
});
