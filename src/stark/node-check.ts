// pnpm stark:node-check: replay a scored entry on a stock BCHN node and compare (HARNESS-CHANGES task
// 15, RULES §8 item 7).
//
//   pnpm stark:node-check <entry-dir> [--public] [--runs public/00,public/03] [--per-family <n>] [--reps <n>]
//                         [--threads <n>] [--prover <binary>] [--cache <dir>] [--out <dir>] [--raw <file>]
//                         [--keep-datadir] [--fixture]
//
// What it does, on one fresh local regtest node (bchn.ts) that is stopped at the end:
//
//   honest runs   for every run of score.json: public, fresh and, after a promotion run, promotion
//                 (with --public: the public runs only). A fresh or promotion run needs its proof: from
//                 the cache of the scoring run, or from the pinned prover. A run without a proof is left
//                 out and named, and the result then says "partly run".
//                 Per run:
//                   relay policy   the coins of the plan are created by a standard transaction
//                                  (`testmempoolaccept`, `sendrawtransaction`, mined by the node); then the
//                                  plan's transaction: `testmempoolaccept`, `sendrawtransaction`, and one
//                                  block that the node assembles from its own mempool;
//                   block connect  a second set of coins, the same transaction on them, in a block that
//                                  never saw the mempool: `validateblocktemplate` (timed, --reps) and
//                                  `submitblock`.
//                 The bytes on the node are the scorer's, except the 32-byte id of the funding
//                 transaction inside every outpoint: the scorer funds from an outpoint it makes up, the
//                 node needs a real one. The same bytes go through libauth, and sizes, op-cost and hash
//                 iterations are compared with score.json.
//   rejections    a fixed sample of the tamper generator's cases (tamper.ts, gates.ts `chainCases`), built
//                 by the generator's own code from two honest runs. Each must be refused by
//                 `testmempoolaccept`, by `sendrawtransaction` and as a block. Only cases the scorer's
//                 limit-free VM rejects are sent. Nothing is built to be accepted.
//
// Token statements. A statement of output profile 3 pays a token whose category is a hash (statements.ts
// `deriveStatement`). On a node a category is the id of a real transaction, so that statement cannot
// exist there. Such a run is replayed as its *token twin*: the same statement with the rig's category
// (bchn.ts `RIG_CATEGORY`) in the place of the hash, proved by the pinned prover and cached. The
// category has the same length, so every size must equal score.json's; op-cost belongs to another
// proof and is compared between libauth and the node's verdict only.
//
// What the node cannot say. BCHN reports a verdict, not an op-cost. "Op-cost agrees" means here: every
// input the scorer puts within its budget is accepted by the node under standard flags (mempool) and
// under consensus flags (block). The distance to the budget is the scorer's figure.
//
// Not built: plans with more than one transaction, and plans that bake a token category into their
// code (HARNESS-CHANGES task 15: those need the entrant's rebuild for the rig's category). Both are
// refused with exit code 2.
//
// Exit code: 0 the node agrees with the scorer on everything that was replayed; 1 it does not;
// 2 the harness, the machine or the command line failed (no BCHN binary, no score.json, ...).
//
// node-check.json is written next to score.json only for an unfiltered run (no --runs); a result file,
// not part of the entry (entry.ts `RESULT_FILES`).
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { appendFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { getPriority, setPriority } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { encodeTransaction, hashTransactionUiOrder, type Output } from '@bitauth/libauth';
import { findBchn, NODE_SETTINGS, NotReplayable, Rig, RIG_CATEGORY, RIG_CATEGORY_HEX, startNode, type BchnNode } from './bchn.js';
import { ensureDeclaredSet } from './declared.js';
import { entryFilesSha256, loadEntry, type LoadedEntry } from './entry.js';
import { freshPlan } from './fresh.js';
import { deriveG1Statement, g1PublicSeed } from './g1.js';
import { deriveM2Statement, m2OtherTreeStatement, m2PublicSeed } from './m2.js';
import { chainCases } from './gates.js';
import { openProverOptions, proveOpenDefects, proveOpenStatements, proveRequestOf, type OpenProveItem } from './open-prover.js';
import { cacheDir, openProver, proveStatement, type Prover } from './prover.js';
import { assembleRun, evaluateRun, freeVm, planSpec, regimeVms, type BuiltRun, type BuiltTx, type RunResult, type RunSpec } from './run.js';
import { encodeChecked, expectEncodings, runEncoder } from './sandbox.js';
import type { ScoreJson, ScoreRun } from './score.js';
import { checkManifest, deriveStatement, loadPublicSet, otherTreeStatement, packageDir, parseTree, PKG, publicSeed, validateProvedVector, type StatementSpec } from './statements.js';
import {
  defectProofs, editSpec, judge, outputCases, proofCases, pushCases, shapeCases, statementCases, swapCases, tamperRequest,
  type ForeignProof, type HonestRun, type TamperCase,
} from './tamper.js';
import { bytesToHex, infrastructure, loadBenchmark, setInfo, StarkFailure, type Benchmark, type EncodeRequest, type StarkVector } from './types.js';
import type { StarkDefects } from './vectors.js';

// ---------------------------------------------------------------------------------------------
// the result
// ---------------------------------------------------------------------------------------------

export interface NodeHonestRun {
  /** the run's name in score.json */
  vector: string;
  /** `exact`: the statement and proof of score.json. `token-twin`: the same statement with the rig's token category, another proof */
  kind: 'exact' | 'token-twin';
  txBytes: number;
  /** transaction, funding and unlocking sizes equal score.json's run */
  bytesEqualScore: boolean;
  /** exact runs: per-input op-cost, budget and hash iterations equal score.json's. null for a twin (another proof) */
  figuresEqualScore: boolean | null;
  /** libauth on the bytes the node got */
  libauth: { standard: boolean; consensus: boolean; worstInputOpCostPct: number };
  node: {
    /** the transaction that creates the plan's coins: `testmempoolaccept` and `sendrawtransaction` */
    fundingAllowed: boolean;
    testmempoolaccept: boolean;
    broadcast: boolean;
    /** size the node reports for the transaction in its mempool */
    mempoolBytes: number | null;
    /** in the block the node assembled from its mempool */
    minedByNode: boolean;
    /** the same transaction on other coins, in a block that never saw the mempool */
    blockConnect: boolean;
    reasons: string[];
  };
}
export interface NodeFamilyCount {
  cases: number;
  /** refused by `testmempoolaccept` and `sendrawtransaction` */
  policyRefused: number;
  /** refused as a block */
  blockRefused: number;
  /** of the refusals, those the node gives a failed script for. The others were stopped by a rule of
   * the transaction before any script ran: value or token balance, or (relay policy only) its size. */
  policyByScript: number;
  blockByScript: number;
}
export interface NodeCheckJson {
  schema: 'stark-node-check-v1';
  id: string;
  board: string;
  set: string | null;
  /** `agrees`: every run of score.json replayed and no difference. `agrees on what was replayed`: no
   * difference, but not every run was replayed (see `notReplayed`). `disagrees`: see `disagreements`. */
  agreement: 'agrees' | 'agrees on what was replayed' | 'disagrees';
  /** one line for the board's "BCHN agreement" column */
  column: string;
  node: {
    version: string;
    chain: 'regtest';
    settings: string[];
    /** the node's relay fee floor, satoshis per 1,000 bytes */
    minRelayFeeSatsPerKb: number;
    /** `testmempoolaccept` of a rig transaction that creates a bare locking of the regime's limit, and
     * of one a byte longer: shows that the node applies the standardness rules, and where its limit is */
    bareLockingProbe: { bytes: number; allowed: boolean; reason: string }[];
  };
  /** what was checked: the entry's files and the score they were given */
  score: { entrySha256: string; score: number; scoreRun: string; runs: number; harnessCommit: string };
  honest: {
    replayed: number;
    exact: number;
    tokenTwins: number;
    acceptedByPolicy: number;
    minedByNode: number;
    acceptedByBlock: number;
    bytesEqualScore: number;
    /** of the exact runs */
    figuresEqualScore: number;
    worstInputOpCostPct: number;
    runs: NodeHonestRun[];
  };
  /** runs of score.json that were not replayed, with the reason */
  notReplayed: { vector: string; why: string }[];
  rejections: {
    /** the honest runs the sample was cut from */
    from: string[];
    perFamily: number;
    cases: number;
    policyRefused: number;
    blockRefused: number;
    policyByScript: number;
    blockByScript: number;
    byFamily: Record<string, NodeFamilyCount>;
    /** generator cases that were not sent, by reason */
    notSent: Record<string, number>;
  };
  disagreements: string[];
  versions: { rules: string; harnessCommit: string; libauth: string; node: string; rigCategory: string };
}
export interface NodeCheckOutcome {
  exitCode: 0 | 1 | 2;
  result: NodeCheckJson | null;
  written: string | null;
  failure: string | null;
  /** script-check time of the node per honest transaction, milliseconds, median of the repetitions. Not in the result file: it changes from run to run. */
  verifyMs: { vector: string; inputs: number; medianMs: number; reps: number }[];
  wallSeconds: number;
}
export interface NodeCheckOptions {
  entryDir: string;
  /** the public runs only. Default: every run of score.json (a fresh or promotion run needs the cache of the scoring run, or the prover). */
  publicOnly?: boolean;
  /** only these runs (names of score.json). A filtered run writes no result file. */
  runs?: string[];
  /** tamper cases per family, spread evenly over the family. Default 2. 0: no rejection cases. */
  perFamily?: number;
  /** `validateblocktemplate` repetitions per honest block. Default 5. */
  reps?: number;
  threads?: number;
  proverBin?: string;
  cache?: string;
  outDir?: string;
  /** one JSON line per transaction sent to the node, with everything the node said */
  raw?: string;
  keepDatadir?: boolean;
  fixture?: boolean;
  bchnBin?: string;
  log?: (line: string) => void;
}

// ---------------------------------------------------------------------------------------------
// pure parts
// ---------------------------------------------------------------------------------------------

/**
 * The transactions of a run as the node gets them: the same inputs, unlockings and outputs, with the
 * outpoints pointing at the real funding transaction (`fundingTxid`), at the earlier transactions of
 * the run as they are now, and at `extrasTxid` for coins a tamper added. Every index stays.
 */
export function rebaseRun(built: BuiltRun, fundingTxid: Uint8Array, extrasTxid?: Uint8Array): BuiltRun {
  const txs: BuiltTx[] = [];
  built.txs.forEach((t, k) => {
    const inputs = t.transaction.inputs.map((input, i) => {
      const src = built.spec.txs[k]!.inputs[i]!.source;
      let id: Uint8Array;
      if (src.kind === 'funding') id = fundingTxid;
      else if (src.kind === 'tx') id = txs[src.tx]!.txid;
      else { if (!extrasTxid) throw infrastructure('benchmark', 'a run with an added coin was rebased without the transaction that creates it'); id = extrasTxid; }
      return { ...input, outpointTransactionHash: id };
    });
    const transaction = { ...t.transaction, inputs };
    const encoded = encodeTransaction(transaction);
    if (encoded.length !== t.encoded.length) throw infrastructure('benchmark', 'rebasing changed the size of a transaction');
    txs.push({ ...t, transaction, encoded, txid: hashTransactionUiOrder(encoded) });
  });
  return { ...built, txs };
}

/** The coins a tamper added (`extra` sources), by outpoint index 1 … n. */
export function extraCoins(spec: RunSpec): Output[] {
  const byIndex = new Map<number, Output>();
  for (const tx of spec.txs) for (const input of tx.inputs) if (input.source.kind === 'extra') byIndex.set(input.source.outpointIndex, input.source.output);
  const out: Output[] = [];
  for (let n = 1; n <= byIndex.size; n++) {
    const o = byIndex.get(n);
    if (!o) throw infrastructure('benchmark', 'the added coins of a tamper are not numbered 1 to n');
    out.push(o);
  }
  return out;
}

/** Can every token of this run exist on the node? Only the rig's category does. */
export function foreignTokenIn(spec: RunSpec): string | null {
  const outputs = [...spec.fundingOutputs, ...extraCoins(spec), ...spec.txs.flatMap((t) => t.outputs)];
  for (const o of outputs) if (o.token && Buffer.compare(o.token.category, RIG_CATEGORY) !== 0) return bytesToHex(o.token.category);
  return null;
}

/** The token twin of a statement: every token's category replaced by the rig's. Null when it pays no token. */
export function tokenTwin<T extends { outputs: import('./types.js').OutputJson[] }>(spec: T): T | null {
  if (!spec.outputs.some((o) => o.token)) return null;
  return { ...spec, outputs: spec.outputs.map((o) => (o.token ? { ...o, token: { ...o.token, category: RIG_CATEGORY_HEX } } : o)) };
}

/** `perFamily` cases of every family, spread evenly over the family in the generator's order. */
export function sampleByFamily(cases: TamperCase[], perFamily: number, all: (family: string) => boolean = () => false): TamperCase[] {
  const groups = new Map<string, TamperCase[]>();
  for (const c of cases) { const g = groups.get(c.family) ?? []; g.push(c); groups.set(c.family, g); }
  const out: TamperCase[] = [];
  for (const [family, g] of groups) {
    const k = all(family) ? g.length : Math.min(perFamily, g.length);
    const picks = new Set<number>();
    for (let j = 0; j < k; j++) picks.add(k === 1 ? 0 : Math.round((j * (g.length - 1)) / (k - 1)));
    for (const i of [...picks].sort((a, b) => a - b)) out.push(g[i]!);
  }
  return out;
}

/** Does the node name a failed script as the reason? Anything else is a rule that stopped the
 * transaction before its scripts ran (value or token balance, a missing coin). */
export const isScriptReason = (reason: string): boolean => /script-verify-flag|blk-bad-inputs/.test(reason);

const median = (xs: number[]): number => { const s = [...xs].sort((a, b) => a - b); const n = s.length; return n % 2 ? s[(n - 1) / 2]! : (s[n / 2 - 1]! + s[n / 2]!) / 2; };

/** The run of score.json against the scorer's figures for the bytes the node got. */
export function compareWithScore(score: ScoreRun, node: RunResult): { bytes: boolean; figures: boolean } {
  const inputs = node.txs.flatMap((t) => t.inputs);
  const sameShape = inputs.length === score.inputs.length && inputs.every((x, i) => x.tx === score.inputs[i]!.tx && x.index === score.inputs[i]!.index);
  const bytes = sameShape && node.totalBytes === score.totalBytes && node.fundingBytes === score.fundingBytes
    && node.txBytes.length === score.txBytes.length && node.txBytes.every((b, i) => b === score.txBytes[i])
    && inputs.every((x, i) => x.unlockingBytes === score.inputs[i]!.unlocking && x.budget === score.inputs[i]!.budget);
  const figures = sameShape && inputs.every((x, i) => x.opCost === score.inputs[i]!.opCost && x.hashIterations === score.inputs[i]!.hashIterations);
  return { bytes, figures };
}

// ---------------------------------------------------------------------------------------------
// the run
// ---------------------------------------------------------------------------------------------

const HARNESS_ROOT = fileURLToPath(new URL('../../', import.meta.url));
function harnessCommit(): string {
  const git = (args: string[]) => spawnSync('git', ['-C', HARNESS_ROOT, ...args], { encoding: 'utf8', timeout: 20_000 });
  const head = git(['rev-parse', 'HEAD']);
  if (head.status !== 0) return 'unknown';
  const dirty = git(['status', '--porcelain', '--untracked-files=no']);
  return head.stdout.trim() + (dirty.status === 0 && dirty.stdout.trim() !== '' ? '+dirty' : '');
}

interface Planned { name: string; kind: 'exact' | 'token-twin'; vector: StarkVector; score: ScoreRun }

/**
 * Check one scored entry against a node. Never throws for a failure of the harness or the machine:
 * that comes back with exit code 2 and `failure`. The node is stopped before this returns.
 */
export async function nodeCheck(opts: NodeCheckOptions): Promise<NodeCheckOutcome> {
  const started = Date.now();
  const log = opts.log ?? (() => {});
  const wall = () => Math.round((Date.now() - started) / 100) / 10;
  const verifyMs: NodeCheckOutcome['verifyMs'] = [];
  let node: BchnNode | null = null;
  // taken before this run writes anything: a raw file or a result file inside the checkout must not make it "dirty"
  const commit = harnessCommit();
  if (opts.raw) { mkdirSync(dirname(opts.raw), { recursive: true }); writeFileSync(opts.raw, ''); }
  const raw = (o: Record<string, unknown>) => { if (opts.raw) appendFileSync(opts.raw, JSON.stringify(o, (_, v) => (typeof v === 'bigint' ? v.toString() : v instanceof Uint8Array ? bytesToHex(v) : v)) + '\n'); };
  try {
    const benchmark = loadBenchmark();
    const entry = loadEntry(resolve(opts.entryDir), benchmark, { requireBoardDir: opts.fixture !== true });
    const { plan } = entry;
    const regime = benchmark.regimes[plan.board.regime]!;
    if (!regime.nodeCheckable) throw infrastructure('benchmark', `regime ${plan.board.regime} is not valid on BCH today: there is no node to check it on (RULES §1)`);
    if (plan.txs.length !== 1) throw infrastructure('benchmark', `the node check is built for plans of one transaction; this plan has ${plan.txs.length}`);
    if (plan.funding.some((f) => f.token)) throw infrastructure('benchmark', 'the plan bakes a token category into a funding output. On a node that category must be a real genesis: such a plan is run from a rebuild for the rig\'s category, supplied by the entrant with identical lengths (HARNESS-CHANGES task 15). Not built');
    const set = plan.set;
    const perFamily = opts.perFamily ?? 2, reps = Math.max(1, opts.reps ?? 5);
    const threads = Math.max(1, Math.min(opts.threads ?? 6, benchmark.limits.scorerThreads));

    // ---- the score this run checks ----
    const scoreFile = join(entry.dir, 'score.json');
    if (!existsSync(scoreFile)) throw infrastructure('benchmark', `${scoreFile} does not exist: score the entry first (pnpm stark:score)`);
    const score = JSON.parse(readFileSync(scoreFile, 'utf8')) as ScoreJson;
    const entrySha256 = entryFilesSha256(entry);
    if (score.schema !== 'stark-score-v1' || score.id !== plan.id || score.entrySha256 !== entrySha256) throw infrastructure('benchmark', `${scoreFile} is not the score of these files (entry hash ${entrySha256}): score the entry again`);

    const wanted = opts.runs ? new Set(opts.runs) : null;
    if (wanted) for (const w of wanted) if (!score.runs.some((r) => r.vector === w)) throw infrastructure('benchmark', `--runs: score.json has no run "${w}"`);

    // the binary before any work: without it the run stops here
    const bin = findBchn(opts.bchnBin);
    log(`entry ${plan.id}: score ${score.score} B (${score.scoreRun}); node ${bin.version}`);

    // ---- statements ----
    const cacheRoot = opts.cache ? resolve(opts.cache) : cacheDir();
    const fresh = freshPlan(entry, benchmark);
    if (score.fresh.seed !== fresh.seedHex) throw infrastructure('benchmark', 'score.json was made for another fresh seed: score the entry again');
    // a promotion run (RULES §2.1) added statements whose seed holds the salt score.json records
    const promo = score.promotion ? freshPlan(entry, benchmark, { saltHex: score.promotion.salt, count: score.promotion.count }) : null;
    if (promo && promo.seedHex !== score.promotion!.seed) throw infrastructure('benchmark', 'score.json was made for another promotion seed: score the entry again');

    const planned: Planned[] = [];
    const notReplayed: NodeCheckJson['notReplayed'] = [];
    const isG1 = plan.board.category === 'general-program';
    const isM2 = plan.board.category === 'private-spend-blake3';
    const pubSeed = isG1 ? g1PublicSeed() : isM2 ? m2PublicSeed() : publicSeed(), pubSeedHex = pubSeed.toString('hex');
    let twinsProved = 0;
    let foreignOtherTree: StarkVector | null = null;
    let foreignOtherSet: StarkVector | null = null;
    let publicDefects: StarkDefects | undefined;

    if (set === null) {
      const open = entry.claims.openSystem;
      const proverKind = entry.proverKind;
      if (!open || !proverKind) throw infrastructure('entry', 'open-system entry missing validated openSystem claims or prover');
      const category = benchmark.categories[plan.board.category]!;
      const pkgDir = packageDir(benchmark, plan.board.category);
      const pkgCheck = checkManifest(pkgDir);
      const off = pkgCheck.changed.length + pkgCheck.missing.length + pkgCheck.unlisted.length;
      if (off > 0) throw infrastructure('benchmark', `statement package ${pkgDir}: ${off} file(s) differ from MANIFEST.sha256`);
      if (score.versions.vectorManifest !== pkgCheck.manifestSha256) throw infrastructure('benchmark', 'score.json was made for another vector manifest: score the entry again');
      const tree = isG1 ? null : parseTree(readFileSync(join(pkgDir, PKG.tree), 'utf8'));
      const otherTreeFile = isG1 ? null : parseTree(readFileSync(join(pkgDir, PKG.otherTree), 'utf8'));
      const proverOpts = openProverOptions(benchmark);
      const proverHash = createHash('sha256').update((entry.proverHashes ?? []).join('\n')).digest('hex');
      const proverMeta = { tier: 'open-system', kind: proverKind, sha256: proverHash };
      const openCacheDir = join(cacheRoot, 'open-system', proverHash.slice(0, 16));

      const openItems: { item: OpenProveItem; kind: 'exact' | 'token-twin'; sr: ScoreRun }[] = [];
      for (const sr of score.runs) {
        if (wanted && !wanted.has(sr.vector)) continue;
        const m = /^(public|fresh|promotion)\/(\d+)$/.exec(sr.vector);
        if (!m) throw infrastructure('benchmark', `score.json names a run "${sr.vector}"`);
        const k = Number(m[2]);
        if (m[1] !== 'public' && opts.publicOnly && !wanted) { notReplayed.push({ vector: sr.vector, why: `${m[1]} runs were left out (--public)` }); continue; }
        const derived = m[1] === 'fresh' ? fresh : m[1] === 'promotion' ? promo : null;
        const seedHex = derived ? derived.seedHex : pubSeedHex;
        const spec = m[1] === 'public'
          ? (k < benchmark.counts.public ? (isG1 ? deriveG1Statement(pubSeed, k) : isM2 ? deriveM2Statement(pubSeed, k) : deriveStatement(pubSeed, k)) : undefined)
          : (isG1 ? derived?.g1Specs?.[k] : derived?.specs[k]);
        if (!spec) throw infrastructure('benchmark', `score.json names run ${sr.vector}, which the entry's statements do not have`);
        const twin = tokenTwin(spec);
        openItems.push({
          item: { name: sr.vector, spec: twin ?? spec, seedHex, ...(tree ? { root: tree.root } : {}) },
          kind: twin ? 'token-twin' : 'exact',
          sr,
        });
      }
      const extraItems: OpenProveItem[] = isG1 ? [] : [{ name: 'other-tree/00', spec: isM2 ? m2OtherTreeStatement() : otherTreeStatement(), seedHex: pubSeedHex, root: otherTreeFile!.root }];
      const allVecs = await proveOpenStatements(
        entry.dir,
        proverKind,
        category.statement,
        [...openItems.map((x) => x.item), ...extraItems],
        proverMeta,
        { proverOpts, threads, ...(open.proofFormat !== undefined ? { defaultFormat: open.proofFormat } : {}), cacheDir: openCacheDir },
      );
      openItems.forEach((x, i) => {
        planned.push({ name: x.sr.vector, kind: x.kind, vector: allVecs[i]!, score: x.sr });
        if (x.kind === 'token-twin') twinsProved += 1;
      });
      foreignOtherTree = isG1 ? null : allVecs[openItems.length]!;
      const pub0Idx = planned.findIndex((p) => p.name === 'public/00');
      if (pub0Idx >= 0) {
        const pub0Spec = isG1 ? deriveG1Statement(pubSeed, 0) : deriveStatement(pubSeed, 0);
        const def = await proveOpenDefects(entry.dir, proverKind, 'public/00', proveRequestOf(category.statement, pub0Spec, pubSeedHex), planned[pub0Idx]!.vector, proverOpts);
        if (def) publicDefects = def;
      }
    } else {
      let prover: Prover | null = null;
      const getProver = (): Prover => (prover ??= openProver(benchmark, { ...(opts.proverBin ? { bin: opts.proverBin } : {}), threads }));
      const reg = setInfo(benchmark, set);
      if (reg.declared) await ensureDeclaredSet(benchmark, set, { prover: getProver, log, cacheRoot });
      const pub = loadPublicSet(benchmark, set, undefined, { cacheRoot });
      if (score.versions.vectorManifest !== pub.manifestSha256) throw infrastructure('benchmark', 'score.json was made for another vector manifest: score the entry again');
      const freshDir = (seedHex: string) => join(cacheRoot, 'fresh', benchmark.prover.srcSha256.slice(0, 16), set, seedHex);
      const twinDir = (seedHex: string) => join(cacheRoot, 'node-check', benchmark.prover.srcSha256.slice(0, 16), set, RIG_CATEGORY_HEX.slice(0, 16), seedHex);
      const root = pub.tree.root;
      const fileOf = (dir: string, k: number) => join(dir, `${String(k).padStart(3, '0')}.json`);
      /** a proved vector for `spec`: from `file`, or by the prover into `file` */
      const proved = (spec: StatementSpec, seedHex: string, file: string): StarkVector => {
        const check = (text: string) => validateProvedVector(JSON.parse(text), { benchmark, set, spec, seedHex, root }, file);
        if (existsSync(file)) { try { return check(readFileSync(file, 'utf8')); } catch { /* not this statement's vector: prove it again */ } }
        return check(proveStatement(getProver(), set, spec, seedHex, file));
      };

      for (const sr of score.runs) {
        if (wanted && !wanted.has(sr.vector)) continue;
        const m = /^(public|fresh|promotion)\/(\d+)$/.exec(sr.vector);
        if (!m) throw infrastructure('benchmark', `score.json names a run "${sr.vector}"`);
        const k = Number(m[2]);
        if (m[1] !== 'public' && opts.publicOnly && !wanted) { notReplayed.push({ vector: sr.vector, why: `${m[1]} runs were left out (--public)` }); continue; }
        const derived = m[1] === 'fresh' ? fresh : m[1] === 'promotion' ? promo : null;
        const seedHex = derived ? derived.seedHex : pubSeedHex;
        const spec = m[1] === 'public' ? (k < pub.vectors.length ? deriveStatement(pubSeed, k) : undefined) : derived?.specs[k];
        if (!spec) throw infrastructure('benchmark', `score.json names run ${sr.vector}, which the entry's statements do not have`);
        try {
          const twin = tokenTwin(spec);
          if (twin) {
            const file = fileOf(twinDir(seedHex), k);
            const had = existsSync(file);
            planned.push({ name: sr.vector, kind: 'token-twin', vector: proved(twin, seedHex, file), score: sr });
            if (!had) { twinsProved += 1; log(`  token twin of ${sr.vector} proved (${wall()} s)`); }
          } else {
            planned.push({ name: sr.vector, kind: 'exact', vector: m[1] === 'public' ? pub.vectors[k]! : proved(spec, seedHex, fileOf(freshDir(seedHex), k)), score: sr });
          }
        } catch (e) {
          // no prover and no cached proof: the run is left out and named, the others go on
          if (!(e instanceof StarkFailure) || e.failClass !== 'infrastructure') throw e;
          notReplayed.push({ vector: sr.vector, why: `no proof: ${e.message}` });
        }
      }
      foreignOtherTree = pub.otherTree;
      foreignOtherSet = pub.otherSet;
      publicDefects = pub.defects;
    }
    if (planned.length === 0) throw infrastructure('benchmark', 'no run can be replayed');
    log(`${planned.length} run(s) to replay: ${planned.filter((p) => p.kind === 'exact').length} exact, ${planned.filter((p) => p.kind === 'token-twin').length} token twin(s) (${twinsProved} proved now); ${notReplayed.length} not replayed`);

    // ---- the scorer's side: encode, build, measure (run.ts) ----
    const sandbox = { limits: benchmark.limits.encoder };
    const requestOf = (v: StarkVector): EncodeRequest => ({ proofHex: v.proofHex, publicValues: v.publicValues, outputs: v.outputs });
    const encoded = await encodeChecked(entry.dir, planned.map((p) => requestOf(p.vector)), sandbox);
    const answers = expectEncodings(encoded.outcomes);
    const honest: HonestRun[] = planned.map((p, i) => ({ name: p.name, request: requestOf(p.vector), encoded: answers[i]! }));
    const built: BuiltRun[] = honest.map((r) => assembleRun(planSpec(entry, benchmark, r.request.outputs, r.encoded)));

    // ---- the node ----
    node = await startNode(bin, join(cacheRoot, 'node-check', 'nodes'), { ...(opts.keepDatadir ? { keepDatadir: true } : {}) });
    const rig = new Rig(node);
    await rig.init();
    log(`node started (pid ${node.pid}, ${node.datadir}); rig ready at height ${rig.height} (${wall()} s)`);
    const rpc = node.rpc;
    const vms = regimeVms(regime.vm);
    const disagreements: string[] = [];
    const tma = async (bytes: Uint8Array): Promise<{ allowed: boolean; reason: string }> => {
      const r = await rpc.attempt<{ allowed: boolean; 'reject-reason'?: string }[]>('testmempoolaccept', [bytesToHex(bytes)]);
      return r.ok ? { allowed: r.result[0]!.allowed === true, reason: r.result[0]!['reject-reason'] ?? '' } : { allowed: false, reason: r.error };
    };
    const send = async (bytes: Uint8Array): Promise<{ sent: boolean; reason: string }> => {
      const r = await rpc.attempt<string>('sendrawtransaction', bytesToHex(bytes));
      if (r.ok && r.result !== bytesToHex(hashTransactionUiOrder(bytes))) throw infrastructure('benchmark', 'the node names another id for a transaction than libauth');
      return r.ok ? { sent: true, reason: '' } : { sent: false, reason: r.error };
    };
    /** create the plan's coins through relay policy and get them mined by the node; falls back to a block of the rig */
    const fundByPolicy = async (outputs: Output[]): Promise<{ txid: Uint8Array; allowed: boolean; reason: string }> => {
      const f = rig.fundingTx(outputs);
      const a = await tma(f.raw), s = a.allowed ? await send(f.raw) : { sent: false, reason: a.reason };
      if (s.sent) {
        const g = await rig.generate();
        if (!g.txids.includes(f.txidHex)) throw infrastructure('benchmark', 'the node did not mine a funding transaction it had accepted');
      } else await rig.mine([f.raw]);
      return { txid: f.txid, allowed: s.sent, reason: s.reason };
    };

    // ---- is the node in default-policy mode, and is its bare-script limit the regime's? ----
    const bareLockingProbe: NodeCheckJson['node']['bareLockingProbe'] = [];
    for (const bytes of [regime.maxP2sLockingBytes, regime.maxP2sLockingBytes + 1]) {
      const a = await tma(rig.probeTx({ lockingBytecode: new Uint8Array(bytes).fill(0x61), valueSatoshis: 10_000n }));
      bareLockingProbe.push({ bytes, ...a });
    }
    if (!bareLockingProbe[0]!.allowed) disagreements.push(`the node's relay policy refuses a bare locking of ${regime.maxP2sLockingBytes} B, which G-standard allows (${bareLockingProbe[0]!.reason})`);
    if (bareLockingProbe[1]!.allowed) disagreements.push(`the node's relay policy allows a bare locking of ${regime.maxP2sLockingBytes + 1} B, which G-standard refuses: the node is not applying the standardness rules, or its limit is another`);
    const minRelayFeeSatsPerKb = Math.round((await rpc.call<{ minrelaytxfee: number }>('getmempoolinfo')).minrelaytxfee * 1e8);
    if (minRelayFeeSatsPerKb !== regime.minFeeSatsPerByte * 1000) disagreements.push(`the node's relay fee floor is ${minRelayFeeSatsPerKb} sat per 1,000 B, G-standard uses ${regime.minFeeSatsPerByte} sat/B`);

    // ---- honest runs ----
    const runs: NodeHonestRun[] = [];
    for (const [i, p] of planned.entries()) {
      const spec = built[i]!.spec;
      // relay policy
      const funding = await fundByPolicy(spec.fundingOutputs);
      const onNode = rebaseRun(built[i]!, funding.txid);
      const measured = evaluateRun(onNode);
      const tx = onNode.txs[0]!, res = measured.txs[0]!;
      const libStandard = res.wholeStandard === true && res.inputs.every((x) => x.standard.accepted);
      const libConsensus = res.wholeConsensus === true && res.inputs.every((x) => x.consensus.accepted);
      const a = await tma(tx.encoded);
      const s = await send(tx.encoded);
      let mempoolBytes: number | null = null, minedByNode = false;
      if (s.sent) {
        const e = await rpc.attempt<{ size: number }>('getmempoolentry', bytesToHex(tx.txid));
        mempoolBytes = e.ok ? e.result.size : null;
        const g = await rig.generate();
        minedByNode = g.txids.includes(bytesToHex(tx.txid));
        const left = await rpc.call<string[]>('getrawmempool');
        if (left.length !== 0) throw infrastructure('benchmark', `the node's mempool is not empty after its block (${left.length} left)`);
      }
      // block connect: other coins, a block that never saw the mempool
      const funding2 = rig.fundingTx(spec.fundingOutputs);
      await rig.mine([funding2.raw]);
      const onNode2 = rebaseRun(built[i]!, funding2.txid);
      const measured2 = evaluateRun(onNode2);
      const tx2 = onNode2.txs[0]!;
      const block = rig.buildBlock([tx2.encoded]);
      const times: number[] = [];
      let template = '';
      for (let r = 0; r < reps; r++) {
        rig.markLog();
        const v = await rpc.attempt<boolean>('validateblocktemplate', block.hex);
        if (!v.ok) { template = v.error; break; }
        await new Promise((done) => setTimeout(done, 5));
        const ms = rig.verifyMs(tx2.transaction.inputs.length);
        if (ms !== null) times.push(ms);
      }
      const sub = await rig.submit(block);
      if (times.length) verifyMs.push({ vector: p.name, inputs: tx2.transaction.inputs.length, medianMs: median(times), reps: times.length });

      const cmp = compareWithScore(p.score, measured), cmp2 = compareWithScore(p.score, measured2);
      const sameOnBothCoins = JSON.stringify(measured.txs[0]!.inputs.map((x) => [x.opCost, x.hashIterations])) === JSON.stringify(measured2.txs[0]!.inputs.map((x) => [x.opCost, x.hashIterations]));
      const run: NodeHonestRun = {
        vector: p.name, kind: p.kind, txBytes: tx.encoded.length,
        bytesEqualScore: cmp.bytes && cmp2.bytes && (mempoolBytes === null || mempoolBytes === tx.encoded.length),
        figuresEqualScore: p.kind === 'exact' ? cmp.figures && cmp2.figures : null,
        libauth: { standard: libStandard, consensus: libConsensus, worstInputOpCostPct: measured.worstInputOpCostPct },
        node: {
          fundingAllowed: funding.allowed, testmempoolaccept: a.allowed, broadcast: s.sent, mempoolBytes, minedByNode, blockConnect: sub.accepted,
          reasons: [funding.reason, a.reason, s.reason, template, sub.accepted ? '' : (sub.reason ?? 'not the tip')].filter((x) => x !== ''),
        },
      };
      runs.push(run);
      raw({ record: 'honest', ...run, txid: tx.txid, txidBlock: tx2.txid, feeSats: res.feeSats, verifyMs: times, perInput: res.inputs.map((x) => ({ unlocking: x.unlockingBytes, opCost: x.opCost, budget: x.budget, hashIterations: x.hashIterations })) });
      // the scorer against the node
      if (libStandard !== (a.allowed && s.sent)) disagreements.push(`${p.name}: libauth standard ${libStandard ? 'accepts' : 'rejects'}, the node's mempool ${a.allowed && s.sent ? 'accepts' : `refuses (${a.reason || s.reason})`}`);
      if (libConsensus !== sub.accepted) disagreements.push(`${p.name}: libauth consensus ${libConsensus ? 'accepts' : 'rejects'}, the node ${sub.accepted ? 'connects' : `refuses (${sub.reason})`} the block`);
      if (s.sent && !minedByNode) disagreements.push(`${p.name}: the node accepted the transaction but did not put it in its block`);
      if (!funding.allowed) disagreements.push(`${p.name}: the node's mempool refuses the transaction that creates the plan's coins (${funding.reason})`);
      if (!run.bytesEqualScore) disagreements.push(`${p.name}: sizes differ from score.json (transaction ${tx.encoded.length} B, score.json ${p.score.txBytes.join(' + ')} B${mempoolBytes !== null && mempoolBytes !== tx.encoded.length ? `, the node's mempool ${mempoolBytes} B` : ''})`);
      if (run.figuresEqualScore === false) disagreements.push(`${p.name}: op-cost or hash iterations of the bytes on the node differ from score.json`);
      if (!sameOnBothCoins) disagreements.push(`${p.name}: op-cost depends on the coins' outpoints`);
      if ((i + 1) % 8 === 0 || i + 1 === planned.length) log(`  honest runs: ${i + 1} / ${planned.length} (${wall()} s)`);
    }

    // ---- rejection cases ----
    const byFamily: Record<string, NodeFamilyCount> = {};
    const notSent: Record<string, number> = {};
    const skip = (why: string) => { notSent[why] = (notSent[why] ?? 0) + 1; };
    let from: string[] = [];
    if (perFamily > 0) {
      // two honest runs: the first without a token, and the first token twin
      const pick = [planned.findIndex((p) => p.kind === 'exact'), planned.findIndex((p) => p.kind === 'token-twin')].filter((x) => x >= 0);
      const base = pick.map((x) => honest[x]!), baseBuilt = pick.map((x) => built[x]!);
      from = pick.map((x) => `${planned[x]!.name}${planned[x]!.kind === 'token-twin' ? ' (token twin)' : ''}`);
      const first = planned[pick[0]!]!.vector;
      const verdictTx = plan.txs.findIndex((t) => t.verdict);
      const foreign: ForeignProof[] = [
        ...(foreignOtherTree ? [{ name: `${foreignOtherTree.set}#other-tree`, kind: 'other-tree' as const, request: requestOf(foreignOtherTree) }] : []),
        ...(foreignOtherSet ? [{ name: `${foreignOtherSet.set}#${foreignOtherSet.index}`, kind: 'other-set' as const, request: requestOf(foreignOtherSet) }] : []),
        // the defective proofs of public statement 0 (RULES §6): the node must refuse them as the scorer does
        ...(publicDefects ? defectProofs('public/00', publicDefects) : []),
      ];
      const formatOpts = {
        ...(set === null && entry.claims.openSystem?.field !== undefined ? { field: entry.claims.openSystem.field } : {}),
        ...(set === null && entry.claims.openSystem?.digestBytes !== undefined ? { digestBytes: entry.claims.openSystem.digestBytes } : {}),
        openSystem: set === null,
      };
      const all: TamperCase[] = [];
      pick.forEach((x, r) => {
        all.push(...proofCases(r, first.format, base[r]!.request.proofHex, planned[x]!.vector.sections, 'light', formatOpts).cases);
        all.push(...outputCases(r, verdictTx, base[r]!.request.outputs));
        all.push(...pushCases(r, base[r]!.encoded, 'light', 7));
        all.push(...shapeCases(r, base[r]!.encoded));
        all.push(...swapCases(r, base[r]!.encoded, 'light'));
      });
      all.push(...statementCases(first.statement, first.format, base, foreign, formatOpts));
      all.push(...chainCases(baseBuilt, 0));
      // every changed-output case is taken: there are few, and each changes another field
      const sample = sampleByFamily(all, perFamily, (f) => f === 'tx:verdict-outputs');

      // the tampered spec of every case, by the generator's own code
      const specs = new Map<string, RunSpec>();
      const encoding = sample.filter((c): c is Extract<TamperCase, { kind: 'proof' | 'request' }> => c.kind === 'proof' || c.kind === 'request');
      const requests = encoding.map((c) => tamperRequest(c, base, foreign));
      const outcomes = requests.length ? (await runEncoder(entry.dir, requests, sandbox)).outcomes : [];
      encoding.forEach((c, n) => {
        const o = outcomes[n]!;
        if (!o.ok) return skip('the encoder refuses the request (the scorer judges that, not the node)');
        try { specs.set(c.id, planSpec(entry, benchmark, requests[n]!.outputs, o.response)); } catch (e) {
          if (!(e instanceof StarkFailure)) throw e;
          skip('the encoder\'s answer does not fit the plan');
        }
      });
      for (const c of sample) {
        if (c.kind !== 'edit') continue;
        try { specs.set(c.id, editSpec(baseBuilt, c.run, c.edits)); } catch (e) {
          if (!(e instanceof StarkFailure) && !(e instanceof RangeError)) throw e;
          skip('the edit gives no transaction');
        }
      }
      // only what the scorer rejects, and what can exist on a node
      const vm = freeVm();
      const toSend: { c: TamperCase; spec: RunSpec; tampered: BuiltRun }[] = [];
      for (const c of sample) {
        const spec = specs.get(c.id);
        if (!spec) continue;
        const tampered = assembleRun(spec);
        const baseRun = c.kind === 'edit' || c.kind === 'proof' ? c.run : c.kind === 'request' && 'run' in c.statement ? c.statement.run : null;
        if (baseBuilt.some((h) => h.txs.every((x, k) => Buffer.compare(x.encoded, tampered.txs[k]!.encoded) === 0))) { skip('the case equals an honest run'); continue; }
        const j = judge(vm, baseRun === null ? null : baseBuilt[baseRun]!, tampered);
        if (j.outcome !== 'rejected') {
          if (set === null && c.family === 'proof:raw-byte-flip' && j.outcome === 'accepted') { skip('raw byte flip left the proof valid'); continue; }
          skip(`the scorer's limit-free VM says "${j.outcome}", not "rejected"`);
          disagreements.push(`${c.id}: the scorer's limit-free VM does not reject this case (${j.outcome}); it was not sent to the node`);
          continue;
        }
        if (foreignTokenIn(spec)) { skip('a token of a category that cannot exist on the node'); continue; }
        toSend.push({ c, spec, tampered });
      }
      log(`rejection cases: ${toSend.length} to send, from ${sample.length} sampled of ${all.length} generated (${wall()} s)`);

      // their coins, mined in blocks of the rig
      const coins: { funding: Uint8Array; extras?: Uint8Array }[] = [];
      let batch: Uint8Array[] = [];
      for (const t of toSend) {
        const f = rig.fundingTx(t.spec.fundingOutputs);
        batch.push(f.raw);
        const extra = extraCoins(t.spec);
        if (extra.length) { const x = rig.fundingTx(extra, 1); batch.push(x.raw); coins.push({ funding: f.txid, extras: x.txid }); } else coins.push({ funding: f.txid });
        if (batch.length >= 100) { await rig.mine(batch); batch = []; }
      }
      if (batch.length) await rig.mine(batch);

      for (const [n, t] of toSend.entries()) {
        const onNode = rebaseRun(t.tampered, coins[n]!.funding, coins[n]!.extras);
        const tx = onNode.txs[0]!;
        const whole = { sourceOutputs: tx.sourceOutputs, transaction: tx.transaction };
        const libStandard = vms.standard.verify(whole), libConsensus = vms.consensus.verify(whole);
        const a = await tma(tx.encoded);
        const s = await send(tx.encoded);
        const height = rig.height;
        const sub = await rig.submit(rig.buildBlock([tx.encoded]));
        const policyRefused = !a.allowed && !s.sent, blockRefused = !sub.accepted && rig.height === height;
        const reason = a.reason || s.reason;
        const f = (byFamily[t.c.family] ??= { cases: 0, policyRefused: 0, blockRefused: 0, policyByScript: 0, blockByScript: 0 });
        f.cases += 1;
        if (policyRefused) f.policyRefused += 1;
        if (blockRefused) f.blockRefused += 1;
        if (policyRefused && isScriptReason(reason)) f.policyByScript += 1;
        if (blockRefused && isScriptReason(sub.reason ?? '')) f.blockByScript += 1;
        raw({ record: 'rejection', id: t.c.id, family: t.c.family, txBytes: tx.encoded.length, libauthStandard: libStandard, libauthConsensus: libConsensus, testmempoolaccept: a, sendrawtransaction: s, block: sub });
        if ((libStandard === true) !== (a.allowed || s.sent)) disagreements.push(`${t.c.id}: libauth standard ${libStandard === true ? 'accepts' : 'rejects'}, the node's mempool ${a.allowed || s.sent ? 'accepts' : `refuses (${reason})`}`);
        if ((libConsensus === true) !== sub.accepted) disagreements.push(`${t.c.id}: libauth consensus ${libConsensus === true ? 'accepts' : 'rejects'}, the node ${sub.accepted ? 'connects' : `refuses (${sub.reason})`} the block`);
        if (!policyRefused) disagreements.push(`${t.c.id}: the node's mempool does not refuse a tampered transaction`);
        if (!blockRefused) disagreements.push(`${t.c.id}: the node connects a block with a tampered transaction`);
        // a tampered transaction that got into the mempool must not stay there for the next case
        if (s.sent && !sub.accepted) await rig.generate();
      }
      log(`  rejection cases: done (${wall()} s)`);
    }
    await node.stop();
    log(`node stopped (${wall()} s)`);

    // ---- the result ----
    const count = (f: (r: NodeHonestRun) => boolean) => runs.filter(f).length;
    const fam = Object.values(byFamily);
    const sum = (k: keyof NodeFamilyCount) => fam.reduce((a, x) => a + x[k], 0);
    const cases = sum('cases');
    const agreement: NodeCheckJson['agreement'] = disagreements.length ? 'disagrees' : notReplayed.length || wanted ? 'agrees on what was replayed' : 'agrees';
    const short = /v[0-9][0-9.]*/.exec(node.version)?.[0] ?? node.version;
    const twins = count((r) => r.kind === 'token-twin');
    const column = agreement === 'disagrees'
      ? `disagrees with BCHN ${short}: ${disagreements.length} difference(s)`
      : `${agreement === 'agrees' ? 'agrees' : 'agrees (partly run)'}: BCHN ${short}, ${runs.length} of ${score.runs.length} runs accepted by relay policy and by block connect${twins ? ` (${twins} as token twins)` : ''}, ${cases} tampered transactions refused; op-cost by acceptance only`;
    const result: NodeCheckJson = {
      schema: 'stark-node-check-v1', id: plan.id, board: plan.board.id, set,
      agreement, column,
      node: { version: node.version, chain: 'regtest', settings: NODE_SETTINGS, minRelayFeeSatsPerKb, bareLockingProbe },
      score: { entrySha256, score: score.score, scoreRun: score.scoreRun, runs: score.runs.length, harnessCommit: score.versions.harnessCommit },
      honest: {
        replayed: runs.length, exact: count((r) => r.kind === 'exact'), tokenTwins: twins,
        acceptedByPolicy: count((r) => r.node.fundingAllowed && r.node.testmempoolaccept && r.node.broadcast), minedByNode: count((r) => r.node.minedByNode),
        acceptedByBlock: count((r) => r.node.blockConnect), bytesEqualScore: count((r) => r.bytesEqualScore), figuresEqualScore: count((r) => r.figuresEqualScore === true),
        worstInputOpCostPct: Math.max(...runs.map((r) => r.libauth.worstInputOpCostPct)),
        runs,
      },
      notReplayed,
      rejections: { from, perFamily, cases, policyRefused: sum('policyRefused'), blockRefused: sum('blockRefused'), policyByScript: sum('policyByScript'), blockByScript: sum('blockByScript'), byFamily: Object.fromEntries(Object.entries(byFamily).sort(([a], [b]) => (a < b ? -1 : 1))), notSent },
      disagreements,
      versions: { rules: benchmark.rulesVersion, harnessCommit: commit, libauth: score.versions.libauth, node: process.version, rigCategory: RIG_CATEGORY_HEX },
    };
    let written: string | null = null;
    if (!wanted) {
      const dir = resolve(opts.outDir ?? entry.dir);
      if (opts.outDir !== undefined) mkdirSync(dir, { recursive: true });
      written = join(dir, 'node-check.json');
      writeFileSync(written, JSON.stringify(result, null, 1) + '\n');
    }
    return { exitCode: disagreements.length ? 1 : 0, result, written, failure: null, verifyMs, wallSeconds: wall() };
  } catch (e) {
    const failure = e instanceof StarkFailure ? `${e.failClass} failure at ${e.gate}: ${e.message}` : `harness error: ${e instanceof Error ? (e.stack ?? e.message) : String(e)}`;
    return { exitCode: 2, result: null, written: null, failure, verifyMs, wallSeconds: wall() };
  } finally {
    if (node) await node.stop().catch(() => {});
  }
}

// ---------------------------------------------------------------------------------------------
// the printed summary and the command line
// ---------------------------------------------------------------------------------------------

export function summaryLines(o: NodeCheckOutcome): string[] {
  const lines: string[] = [];
  const r = o.result;
  if (r) {
    const h = r.honest;
    lines.push(`node: ${r.node.version}, regtest, relay policy as on mainnet (acceptnonstdtxn=0); relay fee floor ${r.node.minRelayFeeSatsPerKb} sat per 1,000 B; bare locking of ${r.node.bareLockingProbe.map((p) => `${p.bytes} B ${p.allowed ? 'allowed' : `refused (${p.reason})`}`).join(', ')}`);
    lines.push(`honest runs: ${h.replayed} replayed of ${r.score.runs} in score.json (${h.exact} exact, ${h.tokenTwins} token twins); relay policy accepts ${h.acceptedByPolicy}, the node mined ${h.minedByNode}, block connect accepts ${h.acceptedByBlock}`);
    lines.push(`against score.json: sizes equal in ${h.bytesEqualScore} of ${h.replayed}; op-cost and hash iterations equal in ${h.figuresEqualScore} of ${h.exact} exact runs; worst input ${h.worstInputOpCostPct}% of its budget (libauth; the node reports no op-cost)`);
    for (const n of r.notReplayed.slice(0, 4)) lines.push(`    not replayed: ${n.vector}: ${n.why}`);
    if (r.notReplayed.length > 4) lines.push(`    ... and ${r.notReplayed.length - 4} more not replayed`);
    const j = r.rejections;
    lines.push(`rejection cases: ${j.cases} sent (${Object.keys(j.byFamily).length} families, from ${j.from.join(' and ') || 'no run'}); relay policy refuses ${j.policyRefused} (${j.policyByScript} by a failed script), block connect refuses ${j.blockRefused} (${j.blockByScript} by a failed script); the others by a rule of the transaction that comes before its scripts`);
    for (const [why, n] of Object.entries(j.notSent)) lines.push(`    not sent: ${n}: ${why}`);
    if (o.verifyMs.length) {
      const ms = o.verifyMs.map((v) => v.medianMs);
      lines.push(`node script-check time per transaction (${o.verifyMs[0]!.inputs} inputs, one thread, median of ${o.verifyMs[0]!.reps}, machine not quiet): ${Math.min(...ms).toFixed(2)} to ${Math.max(...ms).toFixed(2)} ms over ${ms.length} runs, median ${median(ms).toFixed(2)} ms`);
    }
    for (const d of r.disagreements.slice(0, 12)) lines.push(`    DIFFERENCE: ${d}`);
    if (r.disagreements.length > 12) lines.push(`    ... and ${r.disagreements.length - 12} more difference(s)`);
    lines.push(`BCHN agreement: ${r.column}`);
    lines.push(o.written ? `Written: ${o.written}` : 'not written: a filtered run (--runs) is not a result');
  }
  if (o.failure) lines.push(o.failure);
  lines.push(`this run: ${o.wallSeconds} s`);
  return lines;
}

const USAGE = 'usage: pnpm stark:node-check <entry-dir> [--public] [--runs <name,name>] [--per-family <n>] [--reps <n>] [--threads <n>] [--prover <binary>] [--cache <dir>] [--out <dir>] [--raw <file>] [--keep-datadir] [--fixture]';

/** Parse the command line. Throws an Error with a message for the user. */
export function parseArgs(args: string[]): NodeCheckOptions {
  const VALUE = ['--runs', '--per-family', '--reps', '--threads', '--prover', '--cache', '--out', '--raw'], BARE = ['--public', '--keep-datadir', '--fixture'];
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
  const count = (flag: string, min: number, max: number): number | undefined => {
    if (value[flag] === undefined) return undefined;
    if (!/^[0-9]{1,4}$/.test(value[flag])) throw new Error(`${flag} needs a number`);
    const n = Number(value[flag]);
    if (n < min || n > max) throw new Error(`${flag}: from ${min} to ${max}`);
    return n;
  };
  const perFamily = count('--per-family', 0, 1000), reps = count('--reps', 1, 101), threads = count('--threads', 1, 64);
  if (value['--runs'] !== undefined && value['--out'] !== undefined) throw new Error('--runs writes no result file: it takes no --out');
  if (value['--runs'] !== undefined && bare.has('--public')) throw new Error('--runs names the runs: it takes no --public');
  return {
    entryDir: rest[0]!,
    ...(bare.has('--public') ? { publicOnly: true } : {}),
    ...(bare.has('--keep-datadir') ? { keepDatadir: true } : {}),
    ...(bare.has('--fixture') ? { fixture: true } : {}),
    ...(value['--runs'] !== undefined ? { runs: value['--runs'].split(',').filter((x) => x !== '') } : {}),
    ...(perFamily !== undefined ? { perFamily } : {}),
    ...(reps !== undefined ? { reps } : {}),
    ...(threads !== undefined ? { threads } : {}),
    ...(value['--prover'] !== undefined ? { proverBin: value['--prover'] } : {}),
    ...(value['--cache'] !== undefined ? { cache: value['--cache'] } : {}),
    ...(value['--out'] !== undefined ? { outDir: value['--out'] } : {}),
    ...(value['--raw'] !== undefined ? { raw: resolve(value['--raw']) } : {}),
  };
}

async function main(): Promise<number> {
  let opts: NodeCheckOptions;
  try {
    opts = parseArgs(process.argv.slice(2));
  } catch (e) {
    console.error(`${(e as Error).message}\n${USAGE}`);
    return 2;
  }
  // like the scorer: under nice. The node and the prover are started later and inherit it.
  try { if (getPriority() < 10) setPriority(10); } catch { /* not permitted */ }
  const o = await nodeCheck({ ...opts, log: (line) => console.error(line) });
  for (const line of summaryLines(o)) console.log(line);
  return o.exitCode;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  // a signal ends the process through `exit`, so that the node is not left running (bchn.ts)
  for (const sig of ['SIGINT', 'SIGTERM', 'SIGHUP'] as const) process.once(sig, () => process.exit(2));
  main().then((code) => process.exit(code), (e) => { console.error(e); process.exit(2); });
}
