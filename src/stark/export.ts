// pnpm stark:export: the `stark` section of results.json (HARNESS-CHANGES task 13, RULES §8 and §9).
//
//   pnpm stark:export [outfile] [--check]      (default outfile: results.json in the cwd)
//
// Reads every `score.json` under stark/submission/<board>/<id>/, the maintainer's status table
// (STARK_REVIEW_STATUS in harness/review-status.ts) and the reference rows (stark/references.json).
// It runs nothing: no entry code, no prover, no Groth16 row. It writes one top-level key, `stark`, into
// the outfile and leaves every other byte of the file as it was. `--check` builds the section, prints
// it and writes nothing.
//
// Why a separate command and not part of `pnpm benchmark:json`: see stark/DEVIATIONS.md §17.
// `pnpm benchmark:json` carries an existing `stark` key forward unchanged.
//
// A score.json is used only when it still describes the entry and the statements on disk: the same
// rules version, the same vector manifest, and the same fresh seed (which binds plan.json and every
// code hash, RULES §2.1). Otherwise the export fails (exit 1) and names the stale entry: it never
// drops or keeps a row silently. An entry directory with no score.json is not listed.
import { createHash } from 'node:crypto';
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, relative } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { starkReviewStatusOf, type StarkReviewStatus } from '../harness/review-status.js';
import { entryFilesSha256, loadEntry } from './entry.js';
import { freshPlan } from './fresh.js';
import type { ScoreJson } from './score.js';
import { checkManifest, packageDir } from './statements.js';
import { arr, bool, hexStr, int, isObj, loadBenchmark, obj, parseBoard, SchemaError, STARK_DIR, str, type Benchmark, type Board } from './types.js';

export const STARK_SECTION_SCHEMA = 'stark-results-v1';
const REPO_ROOT = fileURLToPath(new URL('../../', import.meta.url));

// ---------------------------------------------------------------------------------------------
// the section
// ---------------------------------------------------------------------------------------------

/** One scored entry: the columns of RULES §9, plus what a reader needs to check them. */
export interface StarkRow {
  id: string;
  board: string;
  set: string | null;
  tier: string;
  regime: string;
  /** RULES §8 status, from the maintainer's table */
  status: StarkReviewStatus;
  /** place in the board's ranking, 1 = smallest; null when the row is not ranked */
  rank: number | null;
  /** why the row is not ranked; absent when it is */
  unranked?: string;
  /** RULES §4: the largest run total, bytes */
  score: number;
  transactions: number;
  inputs: number;
  worstInputOpCostPct: number;
  maxHashIterations: number;
  deadWeightBytes: number;
  malleableBytes: number;
  sizeConstant: boolean;
  /** security calculator output (RULES §7). Every figure is calculated, not proved. */
  security: {
    label: 'calculated, not proved';
    bits: number;
    lambdaIop: number;
    strictDigest: number;
    preprint: number;
    quantum: number;
    restsOn: string;
    bindingRound: string;
    calculator: string;
  };
  zk: string;
  runs: { public: number; fresh: number; promotion: number; accepted: number };
  tampers: { cases: number; rejected: number };
  partialCheckTransactions: number;
  versions: { rules: string; vectorManifest: string; harnessCommit: string; prover: string | null; node: string; libauth: string };
  /** repository paths, relative to the zk-verifier-bench root */
  /** `entrySha256`: the entry's files now (entry.ts `entryFilesSha256`); a `reviewed` status pins it */
  files: { entry: string; score: string; scoreSha256: string; argument: string | null; entrySha256: string };
}

export interface StarkBoard {
  id: string;
  category: string;
  tier: string;
  regime: string;
  floor: number;
  /** false for the separate boards (txv5 regime, 100-bit floor), from benchmark.json */
  ranked: boolean;
  /** RULES §8: the best ranked row with status `reviewed`; null while there is none */
  record: { id: string; score: number } | null;
  /** ranked rows first, smallest first by the RULES §4 order, then the unranked rows */
  entries: StarkRow[];
}

export interface StarkReference {
  id: string;
  statement: string;
  rows: number;
  bits: number;
  zk: boolean;
  proofBytes: number;
  transactions: number;
  inputs: number;
  totalBytes: number;
  worstInputOpCostPct: number;
  regime: string;
}

export interface StarkSection {
  schema: typeof STARK_SECTION_SCHEMA;
  generatedAt: string;
  rulesVersion: string;
  /** RULES §10, in short */
  scope: string[];
  /** only boards with at least one scored entry (RULES §1) */
  boards: StarkBoard[];
  /** earlier measurements, never ranked (RULES §9) */
  references: { note: string; source: string; rows: StarkReference[] };
}

/** RULES §10 in short. The review line follows the rows: it never claims a review that is not in the table. */
export function scopeOf(boards: readonly StarkBoard[]): string[] {
  const reviewed = boards.some((b) => b.entries.some((e) => e.status.status === 'reviewed'));
  return [
    'Security figures are calculated from published theorems and one in-repo lemma (powers batching, internally reviewed only). They are not machine-proved.',
    reviewed
      ? 'Rows marked reviewed had one reviewer independent of the building pipeline (RULES §8). Other rows were reviewed inside the project only, or not at all.'
      : 'No row has an independent review. The arguments were reviewed inside the project only.',
    'No elliptic curve and no trusted setup: security rests on hash functions (SHA-256 in the verifier).',
    'Zero knowledge is by construction and was not tested for hiding. Binding the proof to the outputs assumes simulation extractability.',
    'M1 is a statement, not a pool: replay is not prevented. Applications are out of scope.',
    'The gates catch mistakes and baked proofs. They do not establish soundness. Only a reviewed row can hold a record.',
  ];
}

// ---------------------------------------------------------------------------------------------
// rows from score.json
// ---------------------------------------------------------------------------------------------

const sha256Hex = (b: Uint8Array | string) => createHash('sha256').update(b).digest('hex');
const num = (x: unknown, path: string): number => {
  if (typeof x !== 'number' || !Number.isFinite(x)) throw new SchemaError(path, 'expected a finite number');
  return x;
};

/** The fields of score.json the export reads, checked. A wrong file is an error, not a skipped row. */
export function readScore(x: unknown, path: string): ScoreJson {
  const s = obj(x, path, ['schema', 'id', 'board', 'set', 'score', 'transactions', 'inputs', 'worstInputOpCostPct', 'maxHashIterations', 'deadWeightBytes', 'malleableBytes', 'sizeConstant', 'gates', 'partialCheckTransactions', 'calc', 'fresh', 'statements', 'versions'],
    ['scoreRun', 'runs', 'promotion', 'entrySha256']);
  if (s.schema !== 'stark-score-v1') throw new Error(`${path}.schema: expected "stark-score-v1", got ${JSON.stringify(s.schema)}`);
  str(s.id, `${path}.id`);
  str(s.board, `${path}.board`);
  if (s.set !== null) str(s.set, `${path}.set`);
  for (const k of ['score', 'transactions', 'inputs', 'maxHashIterations', 'deadWeightBytes', 'malleableBytes']) int(s[k], `${path}.${k}`);
  num(s.worstInputOpCostPct, `${path}.worstInputOpCostPct`);
  bool(s.sizeConstant, `${path}.sizeConstant`);
  arr(s.partialCheckTransactions, `${path}.partialCheckTransactions`);
  const g = obj(s.gates, `${path}.gates`, ['accept', 'standard', 'opcost', 'chain', 'reject', 'security']);
  for (const [k, v] of Object.entries(g)) if (!isObj(v) || v.passed !== true) throw new Error(`${path}.gates.${k}.passed is not true: a score.json is written only when every gate passed`);
  const c = obj(s.calc, `${path}.calc`, ['version', 'lambdaIop', 'lambda', 'strictDigest', 'bindingRound', 'restsOn', 'preprint', 'quantum', 'zk']);
  for (const k of ['lambdaIop', 'lambda', 'strictDigest', 'preprint', 'quantum']) num(c[k], `${path}.calc.${k}`);
  obj(s.fresh, `${path}.fresh`, ['seed', 'count']);
  obj(s.statements, `${path}.statements`, ['public', 'fresh', 'promotion']);
  obj(s.versions, `${path}.versions`, ['rules', 'harnessCommit', 'vectorManifest', 'libauth', 'node', 'prover', 'calc', 'sandbox']);
  if (s.entrySha256 !== undefined) hexStr(s.entrySha256, `${path}.entrySha256`, 32);
  return x as ScoreJson;
}

/** honest runs accepted, and the tamper cases of G-chain and G-reject with how many were rejected */
function counts(s: ScoreJson): { accepted: number; cases: number; rejected: number } {
  let accepted = 0, cases = 0, rejected = 0;
  for (const gate of [s.gates.chain, s.gates.reject]) {
    for (const [family, c] of Object.entries(gate.byFamily)) {
      if (family === 'honest') { accepted = Math.max(accepted, c.accepted); continue; }
      cases += c.cases - c.skipped;
      rejected += c.rejected;
    }
  }
  return { accepted, cases, rejected };
}

export function rowOf(s: ScoreJson, status: StarkReviewStatus, board: Board, files: StarkRow['files']): Omit<StarkRow, 'rank' | 'unranked'> {
  const n = counts(s);
  return {
    id: s.id,
    board: s.board,
    set: s.set,
    tier: board.tier,
    regime: board.regime,
    status,
    score: s.score,
    transactions: s.transactions,
    inputs: s.inputs,
    worstInputOpCostPct: s.worstInputOpCostPct,
    maxHashIterations: s.maxHashIterations,
    deadWeightBytes: s.deadWeightBytes,
    malleableBytes: s.malleableBytes,
    sizeConstant: s.sizeConstant,
    security: {
      label: 'calculated, not proved',
      bits: s.calc.lambda,
      lambdaIop: s.calc.lambdaIop,
      strictDigest: s.calc.strictDigest,
      preprint: s.calc.preprint,
      quantum: s.calc.quantum,
      restsOn: s.calc.restsOn,
      bindingRound: s.calc.bindingRound,
      calculator: s.calc.version,
    },
    zk: s.calc.zk,
    runs: { ...s.statements, accepted: n.accepted },
    tampers: { cases: n.cases, rejected: n.rejected },
    partialCheckTransactions: s.partialCheckTransactions.length,
    versions: {
      rules: s.versions.rules,
      vectorManifest: s.versions.vectorManifest ?? '',
      harnessCommit: s.versions.harnessCommit,
      prover: s.versions.prover,
      node: s.versions.node,
      libauth: s.versions.libauth,
    },
    files,
  };
}

// ---------------------------------------------------------------------------------------------
// ranking and the record (pure)
// ---------------------------------------------------------------------------------------------

/**
 * RULES §8: "Any change to code, parameters or premises returns the row to unreviewed." A `reviewed`
 * status pins the entry's files (`entrySha256`). When they differ now, the row is exported as
 * `unreviewed` with the reason. A `reviewed` status without a pin is an error in the table.
 */
export function effectiveStatus(status: StarkReviewStatus, entrySha256: string): StarkReviewStatus {
  if (status.status !== 'reviewed') return status;
  if (status.entrySha256 === undefined) throw new Error('STARK_REVIEW_STATUS: a reviewed row must pin entrySha256 (the files that were reviewed)');
  if (status.entrySha256 === entrySha256) return status;
  const { entrySha256: pinned, ...rest } = status;
  return { ...rest, status: 'unreviewed', reason: `Changed since review: the entry's files are ${entrySha256.slice(0, 16)}…, the review pinned ${pinned.slice(0, 16)}… (RULES §8). Earlier: ${status.reason ?? 'reviewed'}` };
}

/** Why a row is not ranked, or undefined when it is (RULES §8). */
export function unrankedReason(row: Pick<StarkRow, 'tier' | 'status'>, b: Benchmark): string | undefined {
  if (row.status.status === 'withdrawn') return 'withdrawn';
  if (b.tiers[row.tier as keyof Benchmark['tiers']]?.ownProver && row.status.status !== 'reviewed') return 'open-system rows are unranked until reviewed';
  return undefined;
}

/** RULES §4 order: score, then fewer inputs, fewer transactions, lower worst-input op-cost %, earlier acceptance (then id). */
export function compareRows(a: Pick<StarkRow, 'score' | 'inputs' | 'transactions' | 'worstInputOpCostPct' | 'status' | 'id'>, b: typeof a): number {
  const acc = (r: typeof a) => r.status.accepted ?? '9999-99-99';
  return a.score - b.score || a.inputs - b.inputs || a.transactions - b.transactions || a.worstInputOpCostPct - b.worstInputOpCostPct
    || acc(a).localeCompare(acc(b)) || a.id.localeCompare(b.id);
}

export function buildBoard(benchmark: Benchmark, board: Board, rows: Omit<StarkRow, 'rank' | 'unranked'>[]): StarkBoard {
  const withReason = rows.map((r) => ({ r, why: unrankedReason(r, benchmark) }));
  const ranked = withReason.filter((x) => x.why === undefined).map((x) => x.r).sort(compareRows);
  const unranked = withReason.filter((x) => x.why !== undefined).sort((x, y) => compareRows(x.r, y.r));
  const entries: StarkRow[] = [
    ...ranked.map((r, i): StarkRow => ({ ...r, rank: i + 1 })),
    ...unranked.map(({ r, why }): StarkRow => ({ ...r, rank: null, unranked: why })),
  ];
  // only a reviewed, ranked row holds the record: a smaller unreviewed row does not take it
  const best = entries.find((e) => e.rank !== null && e.status.status === 'reviewed');
  return {
    id: board.id,
    category: board.category,
    tier: board.tier,
    regime: board.regime,
    floor: board.floor,
    ranked: board.ranked,
    record: best === undefined ? null : { id: best.id, score: best.score },
    entries,
  };
}

export function readReferences(x: unknown, path = 'stark/references.json'): StarkSection['references'] {
  const r = obj(x, path, ['schema', 'note', 'source', 'rows']);
  if (r.schema !== 'stark-references-v1') throw new Error(`${path}.schema: expected "stark-references-v1"`);
  const rows = arr(r.rows, `${path}.rows`).map((row, i): StarkReference => {
    const p = `${path}.rows[${i}]`;
    const o = obj(row, p, ['id', 'statement', 'rows', 'bits', 'zk', 'proofBytes', 'transactions', 'inputs', 'totalBytes', 'worstInputOpCostPct', 'regime']);
    return {
      id: str(o.id, `${p}.id`), statement: str(o.statement, `${p}.statement`), rows: int(o.rows, `${p}.rows`),
      bits: num(o.bits, `${p}.bits`), zk: bool(o.zk, `${p}.zk`), proofBytes: int(o.proofBytes, `${p}.proofBytes`),
      transactions: int(o.transactions, `${p}.transactions`), inputs: int(o.inputs, `${p}.inputs`), totalBytes: int(o.totalBytes, `${p}.totalBytes`),
      worstInputOpCostPct: num(o.worstInputOpCostPct, `${p}.worstInputOpCostPct`), regime: str(o.regime, `${p}.regime`),
    };
  });
  return { note: str(r.note, `${path}.note`), source: str(r.source, `${path}.source`), rows };
}

// ---------------------------------------------------------------------------------------------
// reading the submission tree
// ---------------------------------------------------------------------------------------------

export interface Collected { boards: StarkBoard[]; stale: string[]; unscored: string[] }

export function collect(benchmark: Benchmark, opts: { starkDir?: string; statuses?: Parameters<typeof starkReviewStatusOf>[2] } = {}): Collected {
  const starkDir = opts.starkDir ?? STARK_DIR;
  const root = join(starkDir, 'submission');
  const stale: string[] = [];
  const unscored: string[] = [];
  const boards: StarkBoard[] = [];
  const dirs = (d: string) => (existsSync(d) ? readdirSync(d, { withFileTypes: true }).filter((e) => e.isDirectory()).map((e) => e.name).sort() : []);
  for (const boardId of dirs(root)) {
    const board = parseBoard(benchmark, boardId, `stark/submission/${boardId}`);
    const rows: Omit<StarkRow, 'rank' | 'unranked'>[] = [];
    for (const id of dirs(join(root, boardId))) {
      const dir = join(root, boardId, id);
      const where = `${boardId}/${id}`;
      const scoreFile = join(dir, 'score.json');
      if (!existsSync(scoreFile)) { unscored.push(`${where}: ${existsSync(join(dir, 'fail.json')) ? 'fail.json' : 'no score.json'}`); continue; }
      const text = readFileSync(scoreFile, 'utf8');
      const s = readScore(JSON.parse(text), `${where}/score.json`);
      if (s.id !== id || s.board !== boardId) throw new Error(`${where}/score.json names ${s.board}/${s.id}`);
      // the score.json must describe what is on disk now (otherwise the entry must be scored again)
      const why: string[] = [];
      if (s.versions.rules !== benchmark.rulesVersion) why.push(`rules ${s.versions.rules}, now ${benchmark.rulesVersion}`);
      const pkg = checkManifest(packageDir(benchmark, board.category, starkDir));
      const manifest = pkg.manifestSha256;
      if (s.versions.vectorManifest !== manifest) why.push(`vector manifest ${s.versions.vectorManifest}, now ${manifest}`);
      const off = pkg.changed.length + pkg.missing.length + pkg.unlisted.length;
      if (off > 0) why.push(`${off} file(s) of the statement package differ from its MANIFEST.sha256`);
      const loaded = loadEntry(dir, benchmark);
      const seed = freshPlan(loaded, benchmark, { count: s.fresh.count }).seedHex;
      if (s.fresh.seed !== seed) why.push(`fresh seed ${s.fresh.seed.slice(0, 16)}…, now ${seed.slice(0, 16)}… (plan.json or code changed)`);
      const entrySha256 = entryFilesSha256(loaded);
      if (s.entrySha256 === undefined) why.push('score.json does not pin the entry\'s files (entrySha256): it was written by an older scorer');
      else if (s.entrySha256 !== entrySha256) why.push(`entry files ${s.entrySha256.slice(0, 16)}…, now ${entrySha256.slice(0, 16)}… (a file changed after scoring, e.g. encode.mjs or claims.json)`);
      // a row comes from a maintainer run: the strict sandbox, on a committed harness
      if (s.versions.sandbox !== 'bwrap+node-permission') why.push(`encoder sandbox "${s.versions.sandbox}": a listed score needs the strict sandbox (bubblewrap)`);
      if (!/^[0-9a-f]{40}$/.test(s.versions.harnessCommit)) why.push(`harness commit "${s.versions.harnessCommit}": a listed score needs a clean, committed harness`);
      if (why.length > 0) { stale.push(`${where}: ${why.join('; ')}`); continue; }
      const rel = (p: string) => relative(REPO_ROOT, p).split('\\').join('/');
      rows.push(rowOf(s, effectiveStatus(starkReviewStatusOf(boardId, id, opts.statuses), entrySha256), board, {
        entry: rel(dir),
        score: rel(scoreFile),
        scoreSha256: sha256Hex(text),
        argument: existsSync(join(dir, 'ARGUMENT.md')) ? rel(join(dir, 'ARGUMENT.md')) : null,
        entrySha256,
      }));
    }
    if (rows.length > 0) boards.push(buildBoard(benchmark, board, rows));
  }
  return { boards, stale, unscored };
}

// ---------------------------------------------------------------------------------------------
// writing into results.json
// ---------------------------------------------------------------------------------------------

const serialize = (x: unknown) => JSON.stringify(x, null, 2) + '\n';

/**
 * Put `section` under the top-level key `stark` of an artifact written by `pnpm benchmark:json`
 * (JSON.stringify with two-space indent). Every other key keeps its bytes: the function refuses a file
 * whose text does not round-trip, because then that could not be promised.
 */
export function mergeStark(text: string, section: StarkSection): string {
  const parsed = JSON.parse(text) as Record<string, unknown>;
  if (serialize(parsed) !== text) throw new Error('the artifact does not round-trip through JSON.stringify(x, null, 2): its other keys could not be kept byte for byte');
  const { stark: _old, ...rest } = parsed;
  return serialize({ ...rest, stark: section });
}

/** The artifact with its `stark` key removed, as `pnpm benchmark:json` would write it without the section. */
export function withoutStark(text: string): string {
  const { stark: _old, ...rest } = JSON.parse(text) as Record<string, unknown>;
  return serialize(rest);
}

export function buildSection(benchmark: Benchmark, boards: StarkBoard[], references: StarkSection['references'], generatedAt: string): StarkSection {
  return { schema: STARK_SECTION_SCHEMA, generatedAt, rulesVersion: benchmark.rulesVersion, scope: scopeOf(boards), boards, references };
}

async function main(argv: string[]): Promise<number> {
  const check = argv.includes('--check');
  const rest = argv.filter((a) => a !== '--check');
  if (rest.some((a) => a.startsWith('--')) || rest.length > 1) {
    console.error('usage: pnpm stark:export [outfile] [--check]');
    return 2;
  }
  const outfile = rest[0] ?? 'results.json';
  const benchmark = loadBenchmark();
  const { boards, stale, unscored } = collect(benchmark);
  for (const u of unscored) console.error(`  not listed  ${u}`);
  if (stale.length > 0) {
    console.error(`stark:export FAILED, ${outfile} left unchanged: score.json no longer describes the entry (run pnpm stark:score again):\n  ${stale.join('\n  ')}`);
    return 1;
  }
  const references = readReferences(JSON.parse(readFileSync(join(STARK_DIR, 'references.json'), 'utf8')));

  for (const b of boards) {
    console.error(`${b.id}: ${b.entries.length} row(s), record ${b.record === null ? 'none (no reviewed row)' : `${b.record.id} ${b.record.score} B`}`);
    for (const e of b.entries) console.error(`  ${String(e.rank ?? '-').padStart(2)}  ${e.id}  ${e.score} B  ${e.status.status}${e.unranked ? ` (${e.unranked})` : ''}`);
  }
  if (check) {
    console.log(serialize(buildSection(benchmark, boards, references, 'check')));
    return 0;
  }
  if (!existsSync(outfile)) {
    console.error(`stark:export FAILED: ${outfile} does not exist (write it with pnpm benchmark:json first)`);
    return 1;
  }
  const text = readFileSync(outfile, 'utf8');
  // a no-op run keeps the previous generatedAt, so it leaves the file untouched
  const previous = (JSON.parse(text) as { stark?: StarkSection }).stark;
  let out: string;
  try {
    out = previous !== undefined ? mergeStark(text, buildSection(benchmark, boards, references, previous.generatedAt)) : '';
    if (out !== text) out = mergeStark(text, buildSection(benchmark, boards, references, new Date().toISOString()));
  } catch (e) {
    console.error(`stark:export FAILED, ${outfile} left unchanged: ${(e as Error).message}`);
    return 1;
  }
  // the promise of this command, checked on the bytes it is about to write
  if (withoutStark(out) !== withoutStark(text)) {
    console.error(`stark:export FAILED, ${outfile} left unchanged: a key other than "stark" would change`);
    return 2;
  }
  if (out === text) console.log(`${outfile} unchanged`);
  else {
    writeFileSync(outfile, out);
    console.log(`wrote the stark section of ${outfile}: ${boards.length} board(s), ${boards.reduce((n, b) => n + b.entries.length, 0)} row(s), ${references.rows.length} reference row(s)`);
  }
  return 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main(process.argv.slice(2)).then((code) => process.exit(code), (e) => { console.error(e); process.exit(2); });
}
