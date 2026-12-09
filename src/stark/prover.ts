// The pinned prover of the fixed-proof tier, as the harness calls it (HARNESS-CHANGES tasks 3 and 9).
// The binary is `pq-stark-batch-prover` of bch-zk-verifiers (stark/plonky3-batch/prover, BENCH.md).
// It is not in this repository. The harness finds it through `STARK_PROVER` or at
// `<checkout>/.cache/stark/prover/pq-stark-batch-prover`, and accepts it only when its `version`
// command reports the source hash that stark/benchmark.json pins.
//
// The prover is the harness's own tool, not entry code: it runs outside the encoder sandbox.
import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, renameSync, rmSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import type { StatementSpec } from './statements.js';
import { infrastructure, type Benchmark } from './types.js';

export const DEFAULT_CACHE_DIR = fileURLToPath(new URL('../../.cache/stark/', import.meta.url));
/** Where proofs and the prover binary are cached: `STARK_CACHE`, or `.cache/stark` of this checkout. */
export const cacheDir = (): string => process.env.STARK_CACHE || DEFAULT_CACHE_DIR;
export const defaultProverPath = (): string => join(cacheDir(), 'prover', 'pq-stark-batch-prover');

export interface Prover {
  bin: string;
  srcSha256: string;
  /** threads the prover may use (RAYON_NUM_THREADS) */
  threads: number;
  timeoutMs: number;
}

function run(bin: string, args: string[], opts: { threads: number; timeoutMs: number; input?: string }): { status: number | null; stdout: string; stderr: string } {
  // `nice` keeps a scoring run from starving the machine; without it the prover runs at normal priority
  const viaNice = process.platform !== 'win32';
  const r = spawnSync(viaNice ? 'nice' : bin, viaNice ? ['-n', '10', bin, ...args] : args, {
    env: { ...process.env, RAYON_NUM_THREADS: String(opts.threads) }, timeout: opts.timeoutMs, maxBuffer: 64 << 20, encoding: 'utf8',
    ...(opts.input !== undefined ? { input: opts.input } : {}),
  });
  if (r.error) throw infrastructure('benchmark', `prover ${bin} ${args[0]}: ${r.error.message}`);
  return { status: r.status, stdout: r.stdout, stderr: r.stderr };
}

/**
 * Find the prover and check that it is the pinned one. `bin` overrides `STARK_PROVER` and the default
 * path. A missing or different prover is an `infrastructure` failure: the entry is not at fault.
 */
export function openProver(benchmark: Benchmark, opts: { bin?: string; threads?: number } = {}): Prover {
  const bin = opts.bin ?? process.env.STARK_PROVER ?? defaultProverPath();
  if (!existsSync(bin)) {
    throw infrastructure('benchmark', `no prover at ${bin}. Build ${benchmark.prover.crate} from ${benchmark.prover.repo} ${benchmark.prover.path} (commit ${benchmark.prover.commit}, BENCH.md "Build") and set STARK_PROVER, or copy the binary to ${defaultProverPath()}`);
  }
  const threads = Math.max(1, Math.min(opts.threads ?? 6, benchmark.limits.scorerThreads));
  const r = run(bin, ['version'], { threads: 1, timeoutMs: 30_000 });
  let v: { crate?: unknown; version?: unknown; plonky3?: unknown; srcSha256?: unknown };
  try { v = JSON.parse(r.stdout); } catch { throw infrastructure('benchmark', `prover ${bin}: "version" did not print JSON (exit ${r.status})`); }
  for (const k of ['crate', 'version', 'plonky3', 'srcSha256'] as const) {
    if (v[k] !== benchmark.prover[k]) throw infrastructure('benchmark', `prover ${bin}: ${k} is "${String(v[k])}", stark/benchmark.json pins "${benchmark.prover[k]}"`);
  }
  return { bin, srcSha256: benchmark.prover.srcSha256, threads, timeoutMs: benchmark.limits.proverMinutes * 60_000 };
}

/** Run one prover command that writes `out`. The file appears only when the command succeeded. */
function writeVia(p: Prover, args: string[], out: string, input?: string): void {
  mkdirSync(dirname(out), { recursive: true });
  const tmp = `${out}.tmp-${process.pid}`;
  rmSync(tmp, { force: true });
  const r = run(p.bin, [...args, '--out', tmp], { threads: p.threads, timeoutMs: p.timeoutMs, ...(input !== undefined ? { input } : {}) });
  if (r.status !== 0 || !existsSync(tmp)) {
    rmSync(tmp, { force: true });
    throw infrastructure('benchmark', `prover ${args.slice(0, 7).join(' ')}: exit ${r.status}: ${(r.stderr || r.stdout).trim().split('\n').slice(-3).join(' | ')}`);
  }
  renameSync(tmp, out);
}

/** Prove one statement under a set and write the `stark-vector-v1` file. Returns the file's text. */
export function proveStatement(p: Prover, set: string, spec: StatementSpec, seedHex: string, out: string): string {
  writeVia(p, ['stmt', '--tree', String(spec.tree), '--note', String(spec.note), '--outputs', '-', '--zk-seed', String(spec.zkSeed), '--set', set,
    '--index', String(spec.index), '--profile', String(spec.profile), '--seed-hex', seedHex], out, JSON.stringify(spec.outputs));
  return readFileSync(out, 'utf8');
}
/** Proving runs of one `defects` call at most: the honest proof and eight deviations. */
const DEFECT_RUNS = 9;
/**
 * Defective proofs of one TRUE statement (the prover's `defects` command, BENCH.md): the honest proof
 * and one proof per deviation, about nine proving runs. Writes the `stark-defects-v1` file; the prover
 * writes nothing unless Plonky3's verifier rejects every one of them. Returns the file's text.
 */
export function proveDefects(p: Prover, set: string, spec: StatementSpec, seedHex: string, out: string): string {
  writeVia({ ...p, timeoutMs: p.timeoutMs * DEFECT_RUNS }, ['defects', '--tree', String(spec.tree), '--note', String(spec.note), '--outputs', '-', '--zk-seed', String(spec.zkSeed), '--set', set,
    '--index', String(spec.index), '--profile', String(spec.profile), '--seed-hex', seedHex], out, JSON.stringify(spec.outputs));
  return readFileSync(out, 'utf8');
}
export function writeTree(p: Prover, tree: number, out: string): void {
  writeVia(p, ['tree', '--tree', String(tree)], out);
}
/** The verifying-key data of a set as the prover writes it (`stark-vk-v1` without `calc`). */
export function writeRawVk(p: Prover, set: string, out: string): void {
  writeVia(p, ['vk', '--set', set], out);
}
