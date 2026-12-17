// pnpm stark:score: one entry through every gate, on the public and the fresh statements
// (HARNESS-CHANGES task 11 and §C, RULES §5).
//
//   pnpm stark:score <entry-dir> [--fast] [--fresh <n>] [--salt <hex>] [--threads <n>] [--out <dir>]
//                    [--prover <binary>] [--cache <dir>] [--fixture]
//
//   (no flag)      the public statements of the entry's set and its fresh statements, every gate with
//                  the full tamper sweep on two runs. Writes score.json, or fail.json, into the entry
//                  directory (or --out).
//   --fast         public statements only, light tampers on every run, no prover. Prints the result
//                  and writes nothing. A pass here is not a score. (A declared set that is not in the
//                  cache yet needs the prover once, for its vk and public vectors.)
//
// The entry's set is registered (vectors in the statement package) or declared (RULES §2.3: any set
// of a family in benchmark.json `declaredSets`). For a declared set the vk and the 24 public vectors
// are made by the pinned prover into `<cache>/sets/` before anything else (declared.ts); a set the
// calculator puts below the floor fails G-security there, before any proof is made.
//   --salt <hex>   promotion run: after the fresh statements, --fresh more statements (default
//                  counts.promotion) whose seed also contains the salt (RULES §2.1).
//   --threads <n>  worker threads and prover threads, at most limits.scorerThreads
//   --fixture      the entry is not under stark/submission/<board>/ (tests)
//
// Exit code: 0 every gate passed; 1 the entry failed (class candidate); 2 the harness, the machine or
// the command line failed (class infrastructure).
//
// score.json is written only when every gate passed, and then a fail.json of an earlier run is
// removed. A candidate failure writes fail.json and removes an earlier score.json: a directory never
// holds a score next to a failure. An infrastructure failure (no prover, time limit, the machine)
// never removes a score.json: next to one it is printed and not written.
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { availableParallelism, getPriority, setPriority } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { missingRoundTerms, runCalculator, type CalcColumns, type CalcResult } from './calc.js';
import { ensureDeclaredSet } from './declared.js';
import { entryFilesSha256, loadEntry, type LoadedEntry } from './entry.js';
import { freshDefects, freshPlan, freshStatements } from './fresh.js';
import { deriveG1Statements, g1PublicSeed } from './g1.js';
import { deriveM2Statements, m2OtherTreeStatement, m2PublicSeed } from './m2.js';
import type { ChainReport, GateReport } from './gates.js';
import { checkOpenProverDeterminism, openProverOptions, proveOpenDefects, proveOpenStatements, proveRequestOf, type OpenProverOptions } from './open-prover.js';
import { evaluateEntry, type PipelineResult } from './pipeline.js';
import { cacheDir, openProver, type Prover } from './prover.js';
import { loadReference, type ReferenceConfig } from './reference.js';
import type { Isolation } from './sandbox.js';
import { checkManifest, deriveStatements, loadPublicSet, otherTreeStatement, packageDir, parseTree, PKG, publicSeed } from './statements.js';
import { gateFailure, type DefectiveProofInputs, type FamilyCount, type MalleablePush, type PartialCheck, type RejectReport } from './tamper.js';
import { infrastructure, loadBenchmark, setInfo, StarkFailure, type Benchmark, type FailClass, type FailGate, type Finding, type StarkVector } from './types.js';
import type { StarkDefects } from './vectors.js';

// ---------------------------------------------------------------------------------------------
// the two result files
// ---------------------------------------------------------------------------------------------

export interface Versions {
  rules: string;
  /** commit of the harness checkout; `+dirty` when tracked files differ from it; `unknown` outside git */
  harnessCommit: string;
  /** SHA-256 of the statement package's MANIFEST.sha256; null when the run stopped before it was read */
  vectorManifest: string | null;
  libauth: string;
  node: string;
  /** `<crate> <version> src <source hash>`; null when no prover was used */
  prover: string | null;
  calc: string;
  /** how the encoder was isolated; null when it never ran */
  sandbox: Isolation | null;
}
export interface ScoreRun {
  /** `public/<nn>`, `fresh/<nnn>` or `promotion/<nnn>` */
  vector: string;
  totalBytes: number;
  txBytes: number[];
  fundingBytes: number;
  deadWeightBytes: number;
  inputs: { tx: number; index: number; unlocking: number; opCost: number; budget: number; hashIterations: number }[];
}
interface GateSummary { passed: true }
export interface ScoreJson {
  schema: 'stark-score-v1';
  id: string;
  board: string;
  set: string | null;
  /** RULES §2.3 & §8: `registered` (vectors in the package), `declared` (vk and vectors generated by
   * the pinned prover into the cache), or `open-system` (entry brings its own prover). Absent in files
   * of older scorers: registered. */
  setKind: 'registered' | 'declared' | 'open-system';
  /** RULES §4: the largest run total, in bytes */
  score: number;
  /** the run that gives the score (the first one, when several do) */
  scoreRun: string;
  transactions: number;
  inputs: number;
  worstInputOpCostPct: number;
  maxHashIterations: number;
  /** all-zero pushes, the largest figure over the runs */
  deadWeightBytes: number;
  malleableBytes: number;
  /** true when every run has the same unlocking length on every input: the size does not depend on the proof */
  sizeConstant: boolean;
  runs: ScoreRun[];
  gates: {
    accept: GateSummary & { runs: number };
    standard: GateSummary;
    opcost: GateSummary;
    chain: GateSummary & { cases: number; byFamily: Record<string, FamilyCount> };
    reject: GateSummary & { cases: number; byFamily: Record<string, FamilyCount>; fullRuns: string[]; referenceChecked: number; defectiveProofs: number; defectiveProofInputs: DefectiveProofInputs[]; malleablePushes: MalleablePush[] };
    security: GateSummary & { floor: number; label: 'calculated, not proved' };
  };
  partialCheckTransactions: PartialCheck[];
  calc: CalcColumns;
  fresh: { seed: string; count: number };
  /** SHA-256 of the entry's files as scored, score.json and fail.json left out (entry.ts `entryFilesSha256`) */
  entrySha256: string;
  /** only in a promotion run */
  promotion?: { seed: string; salt: string; count: number };
  statements: { public: number; fresh: number; promotion: number };
  versions: Versions;
}
/** How a run went on this machine. Printed, not written: score.json holds nothing that changes from run to run. */
export interface Resources { threads: number; wallSeconds: number; peakRssMb: number }
export interface FailJson {
  schema: 'stark-fail-v1';
  id: string | null;
  class: FailClass;
  gate: FailGate;
  detail: string;
  /** the first findings of the failed gate, when a gate failed */
  findings?: Finding[];
  versions: Versions;
}

// ---------------------------------------------------------------------------------------------
// options
// ---------------------------------------------------------------------------------------------

export interface ScoreOptions {
  entryDir: string;
  fast?: boolean;
  /** promotion run: `count` more statements with `saltHex` in their seed */
  promotion?: { saltHex: string; count?: number };
  /** default: limits.scorerThreads, or the machine's cores if fewer */
  threads?: number;
  /** where score.json or fail.json go. Default: the entry directory. */
  outDir?: string;
  proverBin?: string;
  cache?: string;
  /** the entry is not under stark/submission/<board>/ */
  fixture?: boolean;
  /** progress and the summary, one line per call. Default: none. */
  log?: (line: string) => void;
  /** tests: the benchmark registry, and the time limit in milliseconds */
  benchmark?: Benchmark;
  timeLimitMs?: number;
  /**
   * Tests only: statements in place of the public set of the package, and no fresh statements. The
   * gate fixtures are built for statements of their own. A run with it can fail like any other. It
   * can never produce a score: on a pass nothing is written.
   */
  testStatements?: { vectors: StarkVector[]; vkPath: string; otherTree?: StarkVector; otherSet?: StarkVector; defects?: StarkDefects; fullRuns?: number };
  /** Tests only: override sandbox options or statement counts for open-system prover fixtures. */
  openProverOpts?: OpenProverOptions;
  testOpenCounts?: { public?: number; fresh?: number; fullRuns?: number };
}
export interface ScoreOutcome {
  exitCode: 0 | 1 | 2;
  score: ScoreJson | null;
  fail: FailJson | null;
  /** the file that was written, or null (`--fast`, or the output directory could not be written) */
  written: string | null;
  /** gates that ran, with their findings: for the printed summary */
  reports: PipelineResult['reports'];
  resources: Resources;
}

const HARNESS_ROOT = fileURLToPath(new URL('../../', import.meta.url));

function harnessCommit(): string {
  const git = (args: string[]) => spawnSync('git', ['-C', HARNESS_ROOT, ...args], { encoding: 'utf8', timeout: 20_000 });
  const head = git(['rev-parse', 'HEAD']);
  if (head.status !== 0) return 'unknown';
  // tracked files only: score.json, caches and node_modules do not make a checkout dirty
  const dirty = git(['status', '--porcelain', '--untracked-files=no']);
  return head.stdout.trim() + (dirty.status === 0 && dirty.stdout.trim() !== '' ? '+dirty' : '');
}
function libauthVersion(): string {
  try {
    const pkg = JSON.parse(readFileSync(join(HARNESS_ROOT, 'node_modules/@bitauth/libauth/package.json'), 'utf8')) as { version?: string };
    const lock = readFileSync(join(HARNESS_ROOT, 'pnpm-lock.yaml'), 'utf8');
    const patch = /'@bitauth\/libauth@[^']*':\s*\n\s*hash: ([0-9a-z]+)/.exec(lock)?.[1];
    return `${pkg.version ?? 'unknown'}${patch ? ` + patch ${patch.slice(0, 16)}` : ''}`;
  } catch {
    return 'unknown';
  }
}

const gateName = (g: FailGate) => (['accept', 'chain', 'reject', 'standard', 'opcost', 'security'].includes(g) ? `G-${g}` : g);

// ---------------------------------------------------------------------------------------------
// the run
// ---------------------------------------------------------------------------------------------

/**
 * Score one entry. Never throws for a failure of the entry or of the harness: both come back as a
 * `fail` with an exit code. The caller decides nothing about gates.
 */
export async function scoreEntry(opts: ScoreOptions): Promise<ScoreOutcome> {
  const started = Date.now();
  const log = opts.log ?? (() => {});
  const fast = opts.fast === true;
  const versions: Versions = { rules: 'unknown', harnessCommit: harnessCommit(), vectorManifest: null, libauth: libauthVersion(), node: process.version, prover: null, calc: 'unknown', sandbox: null };
  let entry: LoadedEntry | null = null;
  let reports: PipelineResult['reports'] = [];
  let usedThreads = 0;
  const resources = (): Resources => ({ threads: usedThreads, wallSeconds: Math.round((Date.now() - started) / 100) / 10, peakRssMb: Math.round(process.resourceUsage().maxRSS / 1024) });
  const outDir = () => resolve(opts.outDir ?? entry?.dir ?? opts.entryDir);
  // set when the run has returned: work that a passed time limit left behind writes nothing afterwards
  let closed = false;
  const write = (name: 'score.json' | 'fail.json', doc: ScoreJson | FailJson): string | null => {
    if (fast || closed) return null;
    const dir = outDir();
    try {
      // only --out creates a directory: a mistyped entry path must not leave a new directory behind
      if (opts.outDir !== undefined) mkdirSync(dir, { recursive: true });
      else if (!existsSync(dir)) { log(`not written: ${dir} does not exist`); return null; }
      // an infrastructure failure says nothing about the entry: it never removes a score.json. It
      // writes no fail.json next to one either (a directory never holds both); the failure is printed.
      if (name === 'fail.json' && (doc as FailJson).class === 'infrastructure' && existsSync(join(dir, 'score.json'))) {
        log(`fail.json not written: ${join(dir, 'score.json')} is kept, because an infrastructure failure says nothing about the entry`);
        return null;
      }
      rmSync(join(dir, name === 'score.json' ? 'fail.json' : 'score.json'), { force: true });
      writeFileSync(join(dir, name), JSON.stringify(doc, null, 1) + '\n');
      return join(dir, name);
    } catch (e) {
      log(`could not write ${join(dir, name)}: ${(e as Error).message}`);
      return null;
    }
  };
  const failed = (f: StarkFailure, findings?: Finding[]): ScoreOutcome => {
    const fail: FailJson = { schema: 'stark-fail-v1', id: entry?.plan.id ?? null, class: f.failClass, gate: f.gate, detail: f.message, ...(findings?.length ? { findings } : {}), versions };
    const written = write('fail.json', fail);
    // a failure that could not be recorded is the machine's, whatever the entry did
    return { exitCode: f.failClass === 'candidate' && (fast || written) ? 1 : 2, score: null, fail, written, reports, resources: resources() };
  };

  let timer: NodeJS.Timeout | undefined;
  try {
    const benchmark = opts.benchmark ?? loadBenchmark();
    versions.rules = benchmark.rulesVersion;
    versions.calc = `${benchmark.calc.script} ${benchmark.calc.version}`;
    const limitMs = opts.timeLimitMs ?? benchmark.limits.scorerMinutes * 60_000;
    const deadline = new Promise<never>((_, reject) => {
      timer = setTimeout(() => reject(infrastructure('benchmark', `the run passed the time limit of ${Math.round(limitMs / 60_000)} minutes (RULES §5) and was stopped`)), limitMs);
    });
    const threads = Math.max(1, Math.min(opts.threads ?? benchmark.limits.scorerThreads, benchmark.limits.scorerThreads, availableParallelism()));
    usedThreads = threads;
    if (opts.threads !== undefined && (!Number.isInteger(opts.threads) || opts.threads < 1 || opts.threads > benchmark.limits.scorerThreads)) throw infrastructure('benchmark', `--threads: an integer from 1 to ${benchmark.limits.scorerThreads} (RULES §5)`);
    if (fast && opts.promotion) throw infrastructure('benchmark', '--fast runs no fresh statements: it cannot be a promotion run');

    entry = loadEntry(resolve(opts.entryDir), benchmark, { requireBoardDir: opts.fixture !== true });
    // taken when the entry is read: what the run below measures
    const entrySha256 = entryFilesSha256(entry);
    const { plan, claims } = entry;
    const set = plan.set;
    let setKind: 'registered' | 'declared' | 'open-system' = set === null ? 'open-system' : 'registered';
    log(`entry ${plan.id}: board ${plan.board.id}, set ${set ?? 'open-system'}, ${plan.txs.length} transaction(s), ${plan.funding.length} funding output(s)`);

    const work = async (): Promise<ScoreOutcome> => {
      const test = opts.testStatements;
      let calc: CalcResult;
      let referenceConfig: ReferenceConfig;
      let foreign: { vector: StarkVector; kind: 'other-tree' | 'other-set' }[] = [];
      const defects: { name: string; file: StarkDefects }[] = [];
      const vectors: StarkVector[] = [], names: string[] = [];
      const add = (kind: string, v: StarkVector, width: number, n: number = v.index) => { vectors.push(v); names.push(`${kind}/${String(n).padStart(width, '0')}`); };
      let freshInfo = { seed: '', count: 0 }, promotion: ScoreJson['promotion'];
      const counts = { public: 0, fresh: 0, promotion: 0 };
      let openField: string | undefined;
      let openDigestBytes: number | undefined;
      let fullRuns = fast ? 0 : (test?.fullRuns ?? 2);

      if (set === null) {
        // ---- open-system tier (RULES §3, §7, §8; stark/OPEN-SYSTEM-WHIR.md) ----
        const open = claims.openSystem;
        const proverKind = entry!.proverKind;
        if (!open || !proverKind) throw infrastructure('entry', 'open-system entry missing validated openSystem claims or prover');
        const category = benchmark.categories[plan.board.category]!;
        const pkgDir = packageDir(benchmark, plan.board.category);
        const pkgCheck = checkManifest(pkgDir);
        const off = pkgCheck.changed.length + pkgCheck.missing.length + pkgCheck.unlisted.length;
        if (off > 0) throw infrastructure('benchmark', `statement package ${pkgDir}: ${off} file(s) differ from MANIFEST.sha256`);
        versions.vectorManifest = pkgCheck.manifestSha256;
        const isG1 = plan.board.category === 'general-program';
        const isM2 = plan.board.category === 'private-spend-blake3';
        const tree = isG1 ? null : parseTree(readFileSync(join(pkgDir, PKG.tree), 'utf8'));
        const otherTreeFile = isG1 ? null : parseTree(readFileSync(join(pkgDir, PKG.otherTree), 'utf8'));
        openField = open.field;
        openDigestBytes = open.digestBytes;

        // 1. Security calculator dispatch
        calc = runCalculator(benchmark, { openSystem: open, floor: plan.board.floor, zk: claims.zeroKnowledge });
        versions.calc = calc.kind === 'computed' ? calc.columns.version : calc.version;

        // 2. Prover identity, determinism check & statement proving
        const proverOpts = openProverOptions(benchmark, opts.openProverOpts);
        const proverHash = createHash('sha256').update((entry!.proverHashes ?? []).join('\n')).digest('hex');
        versions.prover = `open-system/${proverKind} sha256 ${proverHash}`;
        const proverMeta = { tier: 'open-system', kind: proverKind, sha256: proverHash };
        const openCacheDir = opts.testOpenCounts ? undefined : join(opts.cache ? resolve(opts.cache) : cacheDir(), 'open-system', proverHash.slice(0, 16));

        const pubSeed = isG1 ? g1PublicSeed() : isM2 ? m2PublicSeed() : publicSeed();
        const pubSeedHex = pubSeed.toString('hex');
        const pubCount = opts.testOpenCounts?.public ?? benchmark.counts.public;
        const pubSpecs = isG1 ? deriveG1Statements(pubSeed, pubCount) : isM2 ? deriveM2Statements(pubSeed, pubCount) : deriveStatements(pubSeed, pubCount);

        // Double-run determinism check on public/00 (RULES §3)
        const pub0Req = proveRequestOf(category.statement, pubSpecs[0]!, pubSeedHex);
        const det = await checkOpenProverDeterminism(entry!.dir, proverKind, pub0Req, proverOpts);

        const pubItems = pubSpecs.map((spec, i) => ({
          name: `public/${String(spec.index).padStart(2, '0')}`,
          spec,
          seedHex: pubSeedHex,
          ...(tree ? { root: tree.root } : {}),
          ...(i === 0 ? { precomputed: det.raw } : {}),
        }));
        const extraItems = isG1
          ? []
          : [{ name: 'other-tree/00', spec: isM2 ? m2OtherTreeStatement() : otherTreeStatement(), seedHex: pubSeedHex, root: otherTreeFile!.root }];
        const pubAndOther = await proveOpenStatements(
          entry!.dir,
          proverKind,
          category.statement,
          [...pubItems, ...extraItems],
          proverMeta,
          { proverOpts, threads, ...(open.proofFormat !== undefined ? { defaultFormat: open.proofFormat } : {}), ...(openCacheDir ? { cacheDir: openCacheDir } : {}) },
        );
        const pubVectors = pubAndOther.slice(0, pubSpecs.length);
        counts.public = pubVectors.length;
        foreign = isG1 ? [] : [{ vector: pubAndOther[pubSpecs.length]!, kind: 'other-tree' }];
        referenceConfig = { kind: 'open-prover', format: pubVectors[0]!.format, entryDir: entry!.dir, proverKind, statement: category.statement, proverOpts };

        const pubDefect = await proveOpenDefects(entry!.dir, proverKind, 'public/00', pub0Req, pubVectors[0]!, proverOpts);
        if (pubDefect) defects.push({ name: 'public/00', file: pubDefect });

        if (fast) {
          pubVectors.forEach((v) => add('public', v, 2));
        } else {
          const freshCount = opts.testOpenCounts?.fresh ?? benchmark.counts.fresh;
          const fp = freshPlan(entry!, benchmark, { count: freshCount });
          const fpSpecs = isG1 ? (fp.g1Specs ?? []) : fp.specs;
          const freshVectors = await proveOpenStatements(
            entry!.dir,
            proverKind,
            category.statement,
            fpSpecs.map((spec) => ({ name: `fresh/${String(spec.index).padStart(3, '0')}`, spec, seedHex: fp.seedHex, ...(tree ? { root: tree.root } : {}) })),
            proverMeta,
            { proverOpts, threads, defaultFormat: pubVectors[0]!.format, ...(openCacheDir ? { cacheDir: openCacheDir } : {}) },
          );
          freshInfo = { seed: fp.seedHex, count: freshVectors.length };
          counts.fresh = freshVectors.length;
          if (freshVectors[0] && fpSpecs[0]) {
            const fd = await proveOpenDefects(entry!.dir, proverKind, 'fresh/000', proveRequestOf(category.statement, fpSpecs[0], fp.seedHex), freshVectors[0], proverOpts);
            if (fd) defects.push({ name: 'fresh/000', file: fd });
          }
          add('public', pubVectors[0]!, 2);
          if (freshVectors[0]) add('fresh', freshVectors[0], 3);
          for (const v of pubVectors.slice(1)) add('public', v, 2);
          for (const v of freshVectors.slice(1)) add('fresh', v, 3);
          if (opts.promotion) {
            const count = opts.promotion.count ?? benchmark.counts.promotion;
            const pp = freshPlan(entry!, benchmark, { count, saltHex: opts.promotion.saltHex });
            const ppSpecs = isG1 ? (pp.g1Specs ?? []) : pp.specs;
            const promoVectors = await proveOpenStatements(
              entry!.dir,
              proverKind,
              category.statement,
              ppSpecs.map((spec) => ({ name: `promotion/${String(spec.index).padStart(3, '0')}`, spec, seedHex: pp.seedHex, ...(tree ? { root: tree.root } : {}) })),
              proverMeta,
              { proverOpts, threads, defaultFormat: pubVectors[0]!.format, ...(openCacheDir ? { cacheDir: openCacheDir } : {}) },
            );
            for (const v of promoVectors) add('promotion', v, 3);
            promotion = { seed: pp.seedHex, salt: opts.promotion.saltHex, count: promoVectors.length };
            counts.promotion = promoVectors.length;
          }
        }
        fullRuns = fast ? 0 : Math.min(opts.testOpenCounts?.fullRuns ?? 2, vectors.length);
      } else {
        // ---- fixed-proof tier (existing flow, 100% unchanged) ----
        const reg = setInfo(benchmark, set);
        const cacheRoot = opts.cache ? { cacheRoot: resolve(opts.cache) } : {};
        // RULES §2.3: a declared set's vk and public vectors are made by the pinned prover, once, into the
        // cache. A set below the floor fails G-security here, before any proof is made.
        let prover: Prover | null = null;
        const getProver = (): Prover => {
          prover ??= openProver(benchmark, { ...(opts.proverBin ? { bin: opts.proverBin } : {}), threads });
          versions.prover = `${benchmark.prover.crate} ${benchmark.prover.version} src ${prover.srcSha256}`;
          return prover;
        };
        if (reg.declared && !test) {
          const d = await ensureDeclaredSet(benchmark, set, { prover: getProver, log, ...cacheRoot });
          if (d.generated) log(`declared set ${set}: generated (vk, calculator, ${benchmark.counts.public + 1} proofs)`);
        }
        const pub = test ? { vectors: test.vectors, vkPath: test.vkPath, otherTree: test.otherTree ?? null, otherSet: test.otherSet ?? null, defects: test.defects ?? null, manifestSha256: 'test statements, not the package', kind: 'registered' as const } : loadPublicSet(benchmark, set, undefined, cacheRoot);
        versions.vectorManifest = pub.manifestSha256;
        setKind = pub.kind;
        const vkPath = pub.vkPath;
        referenceConfig = { format: reg.format, vkPath };
        foreign = [...(pub.otherTree ? [{ vector: pub.otherTree, kind: 'other-tree' as const }] : []), ...(pub.otherSet ? [{ vector: pub.otherSet, kind: 'other-set' as const }] : [])];

        // the calculator first: it is quick, and a broken calculator should stop the run before the sweep
        calc = runCalculator(benchmark, { vkPath, floor: plan.board.floor, zk: claims.zeroKnowledge });

        // RULES §6: defective proofs of true statements. Those of public statement 0 come with the set;
        // a full run adds those of the first fresh statement, which no entry can know in advance.
        if (pub.defects) defects.push({ name: 'public/00', file: pub.defects });
        counts.public = pub.vectors.length;
        if (fast || test) {
          pub.vectors.forEach((v, i) => add('public', v, 2, test ? i : v.index));
        } else {
          const prover = getProver();
          const reference = await loadReference(referenceConfig);
          const cacheOpt = opts.cache ? { cache: resolve(opts.cache) } : {};
          let t0 = Date.now();
          const fresh = freshStatements(entry!, benchmark, prover, { reference, ...cacheOpt });
          log(`fresh statements: seed ${fresh.seedHex}, ${fresh.vectors.length} statements, ${fresh.proved} proved and ${fresh.cached} from the cache, ${((Date.now() - t0) / 1000).toFixed(1)} s`);
          freshInfo = { seed: fresh.seedHex, count: fresh.vectors.length };
          t0 = Date.now();
          const fd = freshDefects(fresh, benchmark, prover, reference, cacheOpt);
          log(`defective proofs of fresh statement 0: ${fd.defects.defects.length} (${fd.defects.defects.map((d) => d.kind).join(', ')}), ${fd.cached ? 'from the cache' : `made in ${((Date.now() - t0) / 1000).toFixed(1)} s`}`);
          defects.push({ name: 'fresh/000', file: fd.defects });
          counts.fresh = fresh.vectors.length;
          // one public and one fresh statement first: they get the full tamper sweep (RULES §6)
          add('public', pub.vectors[0]!, 2);
          if (fresh.vectors[0]) add('fresh', fresh.vectors[0], 3);
          for (const v of pub.vectors.slice(1)) add('public', v, 2);
          for (const v of fresh.vectors.slice(1)) add('fresh', v, 3);
          if (opts.promotion) {
            t0 = Date.now();
            const count = opts.promotion.count ?? benchmark.counts.promotion;
            const promo = freshStatements(entry!, benchmark, prover, { reference, saltHex: opts.promotion.saltHex, count, ...cacheOpt });
            log(`promotion statements: seed ${promo.seedHex}, ${promo.vectors.length} statements, ${promo.proved} proved and ${promo.cached} from the cache, ${((Date.now() - t0) / 1000).toFixed(1)} s`);
            for (const v of promo.vectors) add('promotion', v, 3);
            promotion = { seed: promo.seedHex, salt: opts.promotion.saltHex, count: promo.vectors.length };
            counts.promotion = promo.vectors.length;
          }
        }
      }

      // ---- the gates of the pipeline ----
      let last = 0;
      const r = await evaluateEntry(entry!, benchmark, vectors, {
        sandbox: { limits: benchmark.limits.encoder }, threads, names,
        reference: referenceConfig,
        ...(openField !== undefined ? { field: openField } : {}),
        ...(openDigestBytes !== undefined ? { digestBytes: openDigestBytes } : {}),
        foreign,
        defects,
        fullRuns,
        onProgress: (gate, done, total) => { if (Date.now() - last > 15_000) { last = Date.now(); log(`  G-${gate}: ${done} / ${total} cases`); } },
      });
      reports = r.reports;
      versions.sandbox = r.isolation;
      if (r.failure) return failed(gateFailure(r.failure), r.failure.findings);
      const byGate = (g: FailGate) => r.reports.find((x) => x.gate === g);
      const chain = byGate('chain') as ChainReport | undefined, reject = byGate('reject') as RejectReport | undefined;
      if (!byGate('accept') || !byGate('standard') || !byGate('opcost') || !chain || !reject) throw infrastructure('benchmark', 'a gate did not run although none failed');

      // ---- G-security (RULES §7) ----
      const security: GateReport = { gate: 'security', passed: true, findings: [] };
      const sec = (detail: string) => { security.findings.push({ gate: 'security', detail }); security.passed = false; };
      if (calc.kind === 'refused') sec(`the calculator refuses ${set !== null ? `set ${set}` : `open-system ${claims.openSystem!.calculator}`} on the ${plan.board.floor}-bit board: ${calc.reason}`);
      else {
        for (const f of calc.failures) sec(`calculator: ${f}`);
        if (!calc.meetsFloor && calc.failures.length === 0) sec(`calculated ${calc.columns.lambda} bits, the board needs ${plan.board.floor}`);
        // RULES §2.3 and §7: every round term shown, with its theorem
        for (const m of missingRoundTerms(calc.report)) sec(`calculator: ${m}`);
      }
      reports = [...r.reports, security];
      if (!security.passed || calc.kind === 'refused') return failed(gateFailure(security), security.findings);

      // ---- score.json ----
      const runs: ScoreRun[] = r.runs.map((x) => ({
        vector: x.name, totalBytes: x.result.totalBytes, txBytes: x.result.txBytes, fundingBytes: x.result.fundingBytes, deadWeightBytes: x.result.deadWeightBytes,
        inputs: x.result.txs.flatMap((t) => t.inputs.map((i) => ({ tx: i.tx, index: i.index, unlocking: i.unlockingBytes, opCost: i.opCost, budget: i.budget, hashIterations: i.hashIterations }))),
      }));
      const best = runs.reduce((a, b) => (b.totalBytes > a.totalBytes ? b : a));
      const shape = (x: ScoreRun) => x.inputs.map((i) => i.unlocking).join(',');
      const score: ScoreJson = {
        schema: 'stark-score-v1', id: plan.id, board: plan.board.id, set, setKind,
        score: best.totalBytes, scoreRun: best.vector,
        transactions: plan.txs.length, inputs: plan.txs.reduce((a, t) => a + t.inputs.length, 0),
        worstInputOpCostPct: Math.max(...r.runs.map((x) => x.result.worstInputOpCostPct)),
        maxHashIterations: Math.max(...r.runs.map((x) => x.result.maxHashIterations)),
        deadWeightBytes: Math.max(...runs.map((x) => x.deadWeightBytes)),
        malleableBytes: reject.malleableBytes,
        sizeConstant: runs.every((x) => shape(x) === shape(runs[0]!)),
        runs,
        gates: {
          accept: { passed: true, runs: runs.length },
          standard: { passed: true },
          opcost: { passed: true },
          chain: { passed: true, cases: chain.cases, byFamily: chain.byFamily },
          reject: { passed: true, cases: reject.cases, byFamily: reject.byFamily, fullRuns: reject.fullRuns, referenceChecked: reject.referenceChecked, defectiveProofs: reject.defectiveProofs, defectiveProofInputs: reject.defectiveProofInputs, malleablePushes: reject.malleablePushes },
          security: { passed: true, floor: plan.board.floor, label: 'calculated, not proved' },
        },
        partialCheckTransactions: [...chain.partialCheckTransactions, ...reject.partialCheckTransactions],
        calc: calc.columns,
        fresh: freshInfo,
        entrySha256,
        ...(promotion ? { promotion } : {}),
        statements: counts,
        versions,
      };
      if (score.score !== r.score) throw infrastructure('benchmark', 'the score of score.json is not the pipeline\'s');
      if (fast || test) return { exitCode: 0, score, fail: null, written: null, reports, resources: resources() };
      const written = write('score.json', score);
      if (!written) throw infrastructure('benchmark', `score.json could not be written to ${outDir()}`);
      return { exitCode: 0, score, fail: null, written, reports, resources: resources() };
    };
    return await Promise.race([work(), deadline]);
  } catch (e) {
    if (e instanceof StarkFailure) return failed(e);
    return failed(infrastructure('benchmark', `harness error: ${e instanceof Error ? (e.stack ?? e.message) : String(e)}`));
  } finally {
    clearTimeout(timer);
    closed = true;
  }
}

// ---------------------------------------------------------------------------------------------
// the printed summary
// ---------------------------------------------------------------------------------------------

export function summaryLines(o: ScoreOutcome, fast: boolean): string[] {
  const lines: string[] = [];
  for (const rep of o.reports) {
    const n = 'cases' in rep ? `, ${rep.cases} cases` : '';
    const t = 'timing' in rep ? `, ${(rep.timing.wallMs / 1000).toFixed(1)} s on ${rep.timing.threads} thread(s)` : '';
    lines.push(`${gateName(rep.gate)}: ${rep.passed ? 'passed' : 'FAILED'}${n}${t}`);
    for (const f of rep.findings.slice(0, 8)) lines.push(`    finding: ${f.run ? `[${f.run}] ` : ''}${f.detail}`);
    const more = rep.findings.length - 8 + ('findingsOmitted' in rep ? rep.findingsOmitted : 0);
    if (more > 0) lines.push(`    ... and ${more} more finding(s)`);
  }
  const s = o.score;
  if (s) {
    const sizes = [...new Set(s.runs.map((r) => r.totalBytes))].sort((a, b) => a - b);
    lines.push(`runs: ${s.runs.length} accepted (${s.statements.public} public, ${s.statements.fresh} fresh${s.statements.promotion ? `, ${s.statements.promotion} promotion` : ''}); run totals ${sizes.join(', ')} B; unlocking sizes ${s.sizeConstant ? 'the same in every run' : 'differ between runs'}`);
    lines.push(`worst input: ${s.worstInputOpCostPct}% of its op-cost budget, ${s.maxHashIterations} hash iterations at most; all-zero pushes ${s.deadWeightBytes} B at most; malleable ${s.malleableBytes} B`);
    lines.push(`security (calculated, not proved): lambda ${s.calc.lambda}, lambda_IOP ${s.calc.lambdaIop} (${s.calc.bindingRound} binding), strict digest ${s.calc.strictDigest}, rests on: ${s.calc.restsOn}`);
    lines.push(fast
      ? `--fast: every gate passed on the public set with light tampers. Largest run total ${s.score} B (${s.scoreRun}). This is not a score: run without --fast.`
      : `score ${s.score} B (${s.scoreRun}), ${s.transactions} transaction(s), ${s.inputs} inputs. Written: ${o.written}`);
  }
  lines.push(`this run: ${o.resources.wallSeconds} s, ${o.resources.threads} thread(s), peak memory of the main process ${o.resources.peakRssMb} MB`);
  if (o.fail) {
    lines.push(`${o.fail.class} failure at ${gateName(o.fail.gate)}: ${o.fail.detail}`);
    if (o.written) lines.push(`Written: ${o.written}`);
  }
  return lines;
}

// ---------------------------------------------------------------------------------------------
// command line
// ---------------------------------------------------------------------------------------------

const USAGE = 'usage: pnpm stark:score <entry-dir> [--fast] [--fresh <n>] [--salt <hex>] [--threads <n>] [--out <dir>] [--prover <binary>] [--cache <dir>] [--fixture]';

/** Parse the command line. Throws an Error with a message for the user. */
export function parseArgs(args: string[]): ScoreOptions {
  const VALUE = ['--fresh', '--salt', '--threads', '--out', '--prover', '--cache'], BARE = ['--fast', '--fixture'];
  const value: Record<string, string> = {}, bare = new Set<string>(), rest: string[] = [];
  for (let i = 0; i < args.length; i++) {
    const a = args[i]!;
    if (VALUE.includes(a)) {
      const v = args[++i];
      if (v === undefined || v.startsWith('--')) throw new Error(`${a} needs a value`);
      if (a in value) throw new Error(`${a} is given twice`);
      value[a] = v;
    } else if (BARE.includes(a)) bare.add(a);
    else if (a.startsWith('--')) throw new Error(`unknown flag ${a}`);
    else rest.push(a);
  }
  if (rest.length !== 1) throw new Error('give one entry directory');
  const count = (flag: string, min: number): number | undefined => {
    if (value[flag] === undefined) return undefined;
    if (!/^[0-9]{1,6}$/.test(value[flag])) throw new Error(`${flag} needs a number`);
    const n = Number(value[flag]);
    if (n < min) throw new Error(`${flag} must be at least ${min}`);
    return n;
  };
  const salt = value['--salt'];
  if (salt !== undefined && (salt.length === 0 || !/^([0-9a-f]{2})+$/.test(salt))) throw new Error('--salt needs lowercase hex, a whole number of bytes');
  const fresh = count('--fresh', 1);
  if (fresh !== undefined && salt === undefined) throw new Error('--fresh belongs to a promotion run: give --salt as well');
  if (bare.has('--fast') && (salt !== undefined || value['--out'] !== undefined)) throw new Error('--fast writes nothing and proves nothing: it takes no --salt, --fresh or --out');
  const threads = count('--threads', 1);
  return {
    entryDir: rest[0]!,
    ...(bare.has('--fast') ? { fast: true } : {}),
    ...(bare.has('--fixture') ? { fixture: true } : {}),
    ...(salt !== undefined ? { promotion: { saltHex: salt, ...(fresh !== undefined ? { count: fresh } : {}) } } : {}),
    ...(threads !== undefined ? { threads } : {}),
    ...(value['--out'] !== undefined ? { outDir: value['--out'] } : {}),
    ...(value['--prover'] !== undefined ? { proverBin: value['--prover'] } : {}),
    ...(value['--cache'] !== undefined ? { cache: value['--cache'] } : {}),
  };
}

async function main(): Promise<number> {
  let opts: ScoreOptions;
  try {
    opts = parseArgs(process.argv.slice(2));
  } catch (e) {
    console.error(`${(e as Error).message}\n${USAGE}`);
    return 2;
  }
  // RULES §5: the scorer runs under nice. Worker threads and child processes started later inherit it.
  try { if (getPriority() < 10) setPriority(10); } catch { /* not permitted: run at the caller's priority */ }
  const o = await scoreEntry({ ...opts, log: (line) => console.error(line) });
  for (const line of summaryLines(o, opts.fast === true)) console.log(line);
  return o.exitCode;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main().then((code) => process.exit(code), (e) => { console.error(e); process.exit(2); });
}

