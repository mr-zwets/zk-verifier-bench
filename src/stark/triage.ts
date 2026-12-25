// Triage of a change set (HARNESS-CHANGES task 16, RULES §3 and §9): `pnpm stark:triage <base-ref>`.
// It answers one question before any code of an entry runs: does the change from <base-ref> to the
// head touch exactly one entry directory, and nothing a contributor may not touch?
//
// It reads git objects only (`git diff-tree`, `git ls-tree`). It checks out nothing and imports nothing
// from the head. It reads one file of the head, `claims.json`, as data (`git cat-file`), so it is safe on a fetched pull-request ref. Run it from a
// checkout whose harness you trust (the base), never from a checkout of the change itself: a change
// can edit this file.
//
// Exit codes, as for the scorer: 0 the change may go on to the scorer, 1 the change is refused
// (`candidate`), 2 triage could not run (`infrastructure`: no such ref, not a git checkout).
import { execFileSync } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { RESULT_FILES, validateModels } from './entry.js';
import { isObj, loadBenchmark, parseBoard, type Benchmark } from './types.js';

const ROOT = fileURLToPath(new URL('../../', import.meta.url));
/** the one place entries live, relative to the repository root */
export const SUBMISSION_PREFIX = 'stark/submission/';
// the loader's rules (entry.ts), repeated here because triage must hold before the loader runs
const NAME = /^[A-Za-z0-9._+=@-]+$/;
const ID = /^[a-z0-9][a-z0-9-]{0,63}$/;
const LOWER_RESULT_FILES = new Set([...RESULT_FILES].map((f) => f.toLowerCase()));

export type TriageRule =
  | 'empty' // the change set changes nothing
  | 'outside' // a path that is not inside an entry directory
  | 'several-entries' // more than one entry directory
  | 'board' // the board directory is not an open board of benchmark.json
  | 'id' // the entry directory's name is not a valid id
  | 'existing-entry' // the entry exists at the base (allowed only with ownEntry)
  | 'removed' // the head has no file of the entry left in its directory (result files aside)
  | 'result-file' // score.json, fail.json or node-check.json added, changed or removed
  | 'file-type' // a symlink or a submodule
  | 'file-name' // a name the loader refuses, or a hidden file
  | 'claims' // claims.json does not name its AI models and a next step
  | 'file-count'
  | 'bytes';

export interface TriageFinding { rule: TriageRule; path?: string; detail: string }
/** one changed path between the merge base and the head */
export interface Change { status: string; oldMode: string; newMode: string; path: string }
/** one blob (or submodule link) of the entry directory in the head tree */
export interface TreeFile { mode: string; type: string; bytes: number; path: string }

export interface TriageInput {
  changes: Change[];
  /** the files of an entry directory at the head, by `<board>/<id>` */
  headFiles: (entryKey: string) => TreeFile[];
  /** whether the entry directory has files at the merge base, or at the tip of the base ref */
  existsAtBase: (entryKey: string) => boolean;
  /** the text of a file at the head, or null when there is none. Read as data, never run. */
  headText: (path: string) => string | null;
  /** the AI models recorded for an entry at the base (its claims.json, else stark/authorship.json) */
  recordedModels?: (entryKey: string) => string[];
  benchmark: Benchmark;
  /** the maintainer says the entry at the base belongs to the author of this change */
  ownEntry?: boolean;
}
export interface TriageResult {
  pass: boolean;
  /** `stark/submission/<board>/<id>`, when the change set names exactly one */
  entryDir: string | null;
  board: string | null;
  id: string | null;
  existingEntry: boolean;
  changed: number;
  /** files and bytes of the entry directory at the head, result files not counted */
  files: number;
  bytes: number;
  findings: TriageFinding[];
}

const MAX_LISTED = 20;

/** The rules, without git. Every finding refuses the change set. */
export function triageChanges(input: TriageInput): TriageResult {
  const { changes, benchmark } = input;
  const findings: TriageFinding[] = [];
  const result: TriageResult = { pass: false, entryDir: null, board: null, id: null, existingEntry: false, changed: changes.length, files: 0, bytes: 0, findings };
  if (changes.length === 0) {
    findings.push({ rule: 'empty', detail: 'the head changes nothing against the base' });
    return result;
  }

  // 1. every changed path is inside stark/submission/<board>/<id>/
  const entries = new Set<string>();
  let outside = 0;
  for (const c of changes) {
    const parts = c.path.split('/');
    if (!c.path.startsWith(SUBMISSION_PREFIX) || parts.length < 5 || parts.some((p) => p === '' || p === '.' || p === '..')) {
      outside += 1;
      if (outside <= MAX_LISTED) findings.push({ rule: 'outside', path: c.path, detail: 'not inside an entry directory stark/submission/<board>/<id>/ (RULES §3)' });
      continue;
    }
    entries.add(`${parts[2]}/${parts[3]}`);
  }
  if (outside > MAX_LISTED) findings.push({ rule: 'outside', detail: `and ${outside - MAX_LISTED} more paths outside an entry directory` });
  if (entries.size > 1) findings.push({ rule: 'several-entries', detail: `the change touches ${entries.size} entry directories (${[...entries].sort().slice(0, 5).join(', ')}); one pull request, one entry (RULES §3)` });
  if (entries.size !== 1) return result;

  const key = [...entries][0]!;
  const [board, id] = key.split('/') as [string, string];
  const dir = `${SUBMISSION_PREFIX}${key}`;
  Object.assign(result, { entryDir: dir, board, id });
  try {
    parseBoard(benchmark, board, 'board directory');
  } catch (e) {
    findings.push({ rule: 'board', path: dir, detail: (e as Error).message });
  }
  if (!ID.test(id)) findings.push({ rule: 'id', path: dir, detail: `"${id}" is not an entry id: 1 to 64 of a-z, 0-9 and -, not starting with -` });

  // 2. another entry is not this change's to edit
  result.existingEntry = input.existsAtBase(key);
  if (result.existingEntry && !input.ownEntry) {
    findings.push({ rule: 'existing-entry', path: dir, detail: 'the entry exists at the base. A change to an entry is accepted from its entrant only: the maintainer checks that and runs triage with --own-entry' });
  }

  // 3. result files are written by a maintainer run only
  for (const c of changes) {
    const rel = c.path.slice(dir.length + 1);
    if (c.path.startsWith(`${dir}/`) && LOWER_RESULT_FILES.has(rel.toLowerCase())) {
      findings.push({ rule: 'result-file', path: c.path, detail: `${rel} is a result file: only a maintainer run writes, changes or removes it (RULES §3)` });
    }
  }

  // 4. the entry directory at the head: file types, names and the caps
  // The caps are on the entry's own files, as in the loader: a result file of an earlier maintainer
  // run is not counted (and this change may not touch it, rule 3).
  const files = input.headFiles(key);
  const own = files.filter((f) => !RESULT_FILES.has(f.path.slice(dir.length + 1)));
  result.files = own.length;
  result.bytes = own.reduce((n, f) => n + f.bytes, 0);
  if (own.length === 0) {
    findings.push({ rule: 'removed', path: dir, detail: 'the head has no file of the entry left in its directory. An entry is withdrawn by a status, not by deleting it (RULES §8)' });
    return result;
  }
  let listed = 0;
  const add = (f: TriageFinding) => { listed += 1; if (listed <= MAX_LISTED) findings.push(f); };
  for (const f of files) {
    if (f.mode === '120000') add({ rule: 'file-type', path: f.path, detail: 'a symlink (RULES §3: no symlinks)' });
    else if (f.type !== 'blob') add({ rule: 'file-type', path: f.path, detail: `a ${f.type === 'commit' ? 'submodule' : f.type}, not a file` });
    const rel = f.path.slice(dir.length + 1).split('/');
    if (rel.some((p) => !NAME.test(p))) add({ rule: 'file-name', path: f.path, detail: 'file names: only letters, digits and . _ + = @ - are allowed' });
    else if (rel.some((p) => p.startsWith('.'))) add({ rule: 'file-name', path: f.path, detail: 'a hidden file or directory (a name that starts with a dot) is not part of an entry' });
  }
  if (listed > MAX_LISTED) findings.push({ rule: 'file-name', detail: `and ${listed - MAX_LISTED} more file findings` });
  const { entryFiles, entryBytes } = benchmark.limits;
  if (result.files > entryFiles) findings.push({ rule: 'file-count', path: dir, detail: `${result.files} files, the limit is ${entryFiles} (RULES §3)` });
  if (result.bytes > entryBytes) findings.push({ rule: 'bytes', path: dir, detail: `${result.bytes} bytes, the limit is ${entryBytes} (RULES §3)` });

  // 5. the entry says which AI models worked on it and what to try next (RULES §3). The loader does not
  // require it, because entries scored earlier are pinned without it (stark/authorship.json). A change to
  // such an entry is scored again, so it states them too: another model may have worked on it.
  const claimsPath = `${dir}/claims.json`;
  const tooLarge = files.some((f) => f.path === claimsPath && f.bytes > entryBytes);
  const text = tooLarge ? null : input.headText(claimsPath);
  const why = tooLarge ? 'too large to read' : claimsGap(text);
  if (why !== null) findings.push({ rule: 'claims', path: claimsPath, detail: `${why} (RULES §3)` });
  // a model recorded for the entry stays on the list: it may not become the entry's reviewer (RULES §8)
  else if (result.existingEntry) {
    const now = new Set((JSON.parse(text!) as { models: string[] }).models);
    for (const m of input.recordedModels?.(key) ?? []) {
      if (!now.has(m)) findings.push({ rule: 'claims', path: claimsPath, detail: `"models" drops "${m}", which is recorded for this entry at the base (RULES §3)` });
    }
  }

  result.pass = findings.length === 0;
  return result;
}

/** What claims.json lacks for triage, or null. The loader checks the rest of the file. */
export function claimsGap(text: string | null): string | null {
  if (text === null) return 'missing';
  let x: unknown;
  try { x = JSON.parse(text); } catch { return 'not JSON'; }
  if (!isObj(x)) return 'not an object';
  if (x.models === undefined) return '"models" is missing: list every AI model that worked on the entry or on the entry it is based on, or [] when none did';
  try { validateModels(x.models, 'models'); } catch (e) { return (e as Error).message; }
  if (typeof x.nextStep !== 'string' || x.nextStep.trim().length === 0) return '"nextStep" is missing: name one concrete thing for someone else to try';
  return null;
}

/** The models of an entry at the base: its own claims.json when that names them, else the maintainer's record. */
export function modelsAtBase(claims: string | null, authorship: string | null, key: string): string[] {
  try {
    const own = claims === null ? undefined : (JSON.parse(claims) as { models?: unknown }).models;
    if (own !== undefined) return validateModels(own, 'models at the base');
    const entries = authorship === null ? undefined : (JSON.parse(authorship) as { entries?: Record<string, { models?: unknown }> }).entries;
    return entries !== undefined && Object.hasOwn(entries, key) ? validateModels(entries[key]!.models, 'stark/authorship.json at the base') : [];
  } catch (e) {
    throw new TriageError(`the models recorded for ${key} at the base (its claims.json, stark/authorship.json) cannot be read: ${(e as Error).message}`);
  }
}

export class TriageError extends Error {}

/** One git command in `repo`. No shell, no pager, and the repository's own config cannot add an
 * external diff or a text conversion: the commands used here are plumbing that ignores both. */
function git(repo: string, args: string[]): Buffer {
  try {
    return execFileSync('git', ['-C', repo, '--no-pager', ...args], { maxBuffer: 256 * 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'], env: { ...process.env, GIT_OPTIONAL_LOCKS: '0' } });
  } catch (e) {
    const err = e as { stderr?: Buffer; message: string };
    throw new TriageError(`git ${args.slice(0, 2).join(' ')}: ${(err.stderr?.toString() || err.message).trim()}`);
  }
}

function commitOf(repo: string, ref: string, what: string): string {
  if (ref.startsWith('-') || /[\0\n]/.test(ref)) throw new TriageError(`${what} ref "${ref}" is not a ref`);
  try {
    return git(repo, ['rev-parse', '--verify', '--quiet', '--end-of-options', `${ref}^{commit}`]).toString().trim();
  } catch {
    throw new TriageError(`${what} ref "${ref}" is not a commit of this repository`);
  }
}

const utf8 = new TextDecoder('utf-8', { fatal: false });

/** `git diff-tree -r -z --raw`: `:<old mode> <new mode> <old sha> <new sha> <status>\0<path>\0` */
export function parseRawDiff(out: Buffer): Change[] {
  const fields = utf8.decode(out).split('\0');
  const changes: Change[] = [];
  for (let i = 0; i + 1 < fields.length; i += 2) {
    const m = /^:([0-7]{6}) ([0-7]{6}) [0-9a-f]+ [0-9a-f]+ ([A-Z])[0-9]*$/.exec(fields[i]!);
    if (!m) throw new TriageError(`unexpected diff-tree line "${fields[i]}"`);
    changes.push({ oldMode: m[1]!, newMode: m[2]!, status: m[3]!, path: fields[i + 1]! });
  }
  return changes;
}

/** `git ls-tree -r -z -l`: `<mode> <type> <sha> <size or ->\t<path>\0` */
export function parseLsTree(out: Buffer): TreeFile[] {
  return utf8.decode(out).split('\0').filter((l) => l.length > 0).map((line) => {
    const m = /^([0-7]{6}) ([a-z]+) [0-9a-f]+ +(-|[0-9]+)\t([\s\S]*)$/.exec(line);
    if (!m) throw new TriageError(`unexpected ls-tree line "${line}"`);
    return { mode: m[1]!, type: m[2]!, bytes: m[3] === '-' ? 0 : Number(m[3]), path: m[4]! };
  });
}

export interface TriageOptions {
  /** the repository to read; default: this checkout */
  repo?: string;
  /** default `HEAD` */
  head?: string;
  ownEntry?: boolean;
  benchmark?: Benchmark;
}
export interface TriageReport extends TriageResult {
  schema: 'stark-triage-v1';
  base: string;
  head: string;
  mergeBase: string;
}

/** Triage the commits of `head` that are not in `baseRef`. Throws TriageError when it cannot run. */
export function triage(baseRef: string, opts: TriageOptions = {}): TriageReport {
  const repo = opts.repo ?? ROOT;
  const benchmark = opts.benchmark ?? loadBenchmark();
  const base = commitOf(repo, baseRef, 'base');
  const head = commitOf(repo, opts.head ?? 'HEAD', 'head');
  let mergeBase: string;
  try {
    mergeBase = git(repo, ['merge-base', base, head]).toString().trim();
  } catch {
    throw new TriageError(`the base and the head have no common ancestor`);
  }
  if (!/^[0-9a-f]{40,64}$/.test(mergeBase)) throw new TriageError(`the base and the head have no common ancestor`);
  // the change of the pull request: the merge base against the head. No rename detection, so a
  // moved file is a removal and an addition, each checked by its own path.
  const changes = parseRawDiff(git(repo, ['diff-tree', '-r', '-z', '--raw', '--no-renames', '--no-commit-id', '--full-index', mergeBase, head]));
  const tree = (commit: string, key: string) => parseLsTree(git(repo, ['ls-tree', '-r', '-z', '-l', '--full-tree', commit, '--', `${SUBMISSION_PREFIX}${key}/`]));
  /** a file of a commit as text, or null when there is none or it is not a plain file */
  const textAt = (commit: string, path: string) =>
    parseLsTree(git(repo, ['ls-tree', '-r', '-z', '-l', '--full-tree', commit, '--', path])).some((f) => f.path === path && f.type === 'blob' && f.mode !== '120000')
      ? utf8.decode(git(repo, ['cat-file', 'blob', `${commit}:${path}`]))
      : null;
  const result = triageChanges({
    changes,
    headFiles: (key) => tree(head, key),
    headText: (path) => textAt(head, path),
    recordedModels: (key) => modelsAtBase(textAt(base, `${SUBMISSION_PREFIX}${key}/claims.json`), textAt(base, 'stark/authorship.json'), key),
    // at the merge base, or at the tip of the base (an id that was taken after the branch point)
    existsAtBase: (key) => tree(mergeBase, key).length > 0 || tree(base, key).length > 0,
    benchmark,
    ownEntry: opts.ownEntry,
  });
  return { schema: 'stark-triage-v1', base, head, mergeBase, ...result };
}

const USAGE = `usage: pnpm stark:triage <base-ref> [--head <ref>] [--own-entry] [--json]
  Checks the commits of the head (default HEAD) that are not in <base-ref>. Reads git objects only.
  exit 0: one entry directory and nothing else, the scorer may run
  exit 1: refused (each reason is printed)
  exit 2: triage could not run`;

export function main(argv: string[], out: (s: string) => void = console.log, err: (s: string) => void = console.error, repo?: string): 0 | 1 | 2 {
  let baseRef: string | undefined;
  let head: string | undefined;
  let ownEntry = false;
  let json = false;
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i]!;
    if (a === '--head') { head = argv[++i]; if (head === undefined) { err(USAGE); return 2; } }
    else if (a === '--own-entry') ownEntry = true;
    else if (a === '--json') json = true;
    else if (a.startsWith('-') || baseRef !== undefined) { err(USAGE); return 2; }
    else baseRef = a;
  }
  if (baseRef === undefined) { err(USAGE); return 2; }
  let report: TriageReport;
  try {
    report = triage(baseRef, { repo, head, ownEntry });
  } catch (e) {
    // whatever stops triage, the change was not judged: never exit 1
    err(`stark:triage could not run: ${e instanceof Error ? e.message : String(e)}`);
    return 2;
  }
  // a local run checks commits: say so when the working tree holds more than the head commit
  let dirty = false;
  if (head === undefined) {
    // result files of a local scoring run stay uncommitted on purpose: they are not counted
    const result = /^.. stark\/submission\/[^/]+\/[^/]+\/(score|fail|node-check)\.json$/;
    try {
      dirty = utf8.decode(git(repo ?? ROOT, ['status', '--porcelain', '-z', '--untracked-files=all'])).split('\0').some((l) => l.length > 0 && !result.test(l));
    } catch { /* a bare repository has no working tree */ }
  }
  if (dirty) err('stark:triage note: the working tree has uncommitted changes. Triage checks commits only: they are not part of this check.');
  if (json) out(JSON.stringify(report, null, 2));
  else {
    out(`stark:triage ${report.mergeBase.slice(0, 12)}..${report.head.slice(0, 12)}: ${report.changed} changed path${report.changed === 1 ? '' : 's'}`);
    if (report.entryDir) out(`  entry: ${report.entryDir} (${report.files} files, ${report.bytes} bytes at the head${report.existingEntry ? '; exists at the base' : '; new'})`);
    for (const f of report.findings) out(`  REFUSED [${f.rule}] ${f.path ? `${f.path}: ` : ''}${f.detail}`);
    out(report.pass
      ? '  pass: the change touches this entry directory only. No entry code was run. Next: pnpm stark:score, in the strict sandbox.'
      : `  refused: ${report.findings.length} finding${report.findings.length === 1 ? '' : 's'}. No entry code was run; do not run the scorer on this change.`);
  }
  return report.pass ? 0 : 1;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.exit(main(process.argv.slice(2)));
}
