// Fresh statements (HARNESS-CHANGES task 9, RULES §2.1): statements that depend on the entry's own
// code, proved locally by the pinned prover. An entry cannot contain proofs for them: changing the
// code changes the seed, and with it every statement.
//
//   seed       = freshSeed(rules version, SHA-256(plan.json), code hashes, salt)      statements.ts
//   statement k = deriveStatement(seed, k), k = 0 … count − 1                          statements.ts
//   proof      = the pinned prover's `stmt` command under the entry's parameter set    prover.ts
//
// Proofs are cached under `<cache>/fresh/<prover source hash>/<set>/<seed>/<kkk>.json`. A cached file
// is used only if it is the vector of the derived statement, checked field by field. M1 proofs do not
// depend on the thread count or the machine, so the cache changes the running time and nothing else.
//
// Open-system entries bring their own prover. That path is not built: `freshStatements` refuses them.
import { existsSync, readFileSync, rmSync } from 'node:fs';
import { join } from 'node:path';
import type { LoadedEntry } from './entry.js';
import { deriveG1Statements, type G1StatementSpec } from './g1.js';
import { deriveM2Statements } from './m2.js';
import { cacheDir, proveStatement, type Prover } from './prover.js';
import type { Reference } from './reference.js';
import { deriveStatements, freshSeed, packageDir, parseTree, PKG, validateProvedDefects, validateProvedVector, type StatementSpec } from './statements.js';
import { hexToBytes, infrastructure, setInfo, type Benchmark, type ParameterSet, type StarkVector } from './types.js';
import { checkDefectsWithReference, makeDefects } from './vectors-gen.js';
import type { StarkDefects } from './vectors.js';

export interface FreshPlan {
  /** 64 hex digits */
  seedHex: string;
  set: string;
  specs: StatementSpec[];
  /** Populated for `general-program` entries (`general-program/G1`). */
  g1Specs?: G1StatementSpec[];
}
/** The fresh statements of an entry, without proofs. Needs no prover. `count` defaults to
 * `counts.fresh` (16); a promotion run passes `counts.promotion` and a salt. For open-system entries,
 * `proverHashes` (when present) are mixed into the seed alongside `codeHashes` so changing `prover/`
 * re-draws fresh statements (fixed-proof entries have no `proverHashes`, keeping their seeds identical). */
export function freshPlan(entry: Pick<LoadedEntry, 'plan' | 'planSha256' | 'codeHashes'> & { proverHashes?: string[] }, benchmark: Benchmark, opts: { count?: number; saltHex?: string } = {}): FreshPlan {
  const hashes = entry.proverHashes?.length ? [...entry.codeHashes, ...entry.proverHashes] : entry.codeHashes;
  const seed = freshSeed(benchmark.rulesVersion, entry.planSha256, hashes, opts.saltHex ?? '');
  const count = opts.count ?? benchmark.counts.fresh;
  if (entry.plan.board.category === 'general-program') {
    return { seedHex: seed.toString('hex'), set: entry.plan.set ?? 'open-system', specs: [], g1Specs: deriveG1Statements(seed, count) };
  }
  if (entry.plan.board.category === 'private-spend-blake3') {
    return { seedHex: seed.toString('hex'), set: entry.plan.set ?? 'open-system', specs: deriveM2Statements(seed, count) };
  }
  return { seedHex: seed.toString('hex'), set: entry.plan.set ?? 'open-system', specs: deriveStatements(seed, count) };
}

export interface FreshOptions {
  count?: number;
  saltHex?: string;
  /** cache directory. Default: `STARK_CACHE` or `.cache/stark` of the checkout. */
  cache?: string;
  /** when given, every fresh proof must be accepted by the reference verifier before it is used */
  reference?: Reference;
  onProgress?: (done: number, total: number) => void;
}
export interface FreshSet extends FreshPlan {
  vectors: StarkVector[];
  /** how many proofs were made in this call, and how many came from the cache */
  proved: number;
  cached: number;
  files: string[];
}

/**
 * The fresh statements of a fixed-proof entry, with proofs. Proves what the cache does not hold, one
 * statement at a time (the prover uses `prover.threads` threads and about 1 GB). A prover failure or a
 * proof that is not the requested statement is an `infrastructure` failure.
 */
export function freshStatements(entry: Pick<LoadedEntry, 'plan' | 'planSha256' | 'codeHashes'>, benchmark: Benchmark, prover: Prover, opts: FreshOptions = {}): FreshSet {
  const plan = freshPlan(entry, benchmark, opts);
  let reg: ParameterSet;
  try { reg = setInfo(benchmark, plan.set); } catch (e) { throw infrastructure('benchmark', (e as Error).message); }
  const root = parseTree(readFileSync(join(packageDir(benchmark, reg.category), PKG.tree), 'utf8')).root;
  const dir = join(opts.cache ?? cacheDir(), 'fresh', prover.srcSha256.slice(0, 16), plan.set, plan.seedHex);
  const vectors: StarkVector[] = [], files: string[] = [];
  let proved = 0, cached = 0;
  for (const spec of plan.specs) {
    const file = join(dir, `${String(spec.index).padStart(3, '0')}.json`);
    const check = (text: string) => validateProvedVector(JSON.parse(text), { benchmark, set: plan.set, spec, seedHex: plan.seedHex, root }, file);
    let v: StarkVector | null = null;
    if (existsSync(file)) {
      // a cache file that is not this statement's vector (cut short, another prover, edited) is dropped
      try { v = check(readFileSync(file, 'utf8')); cached++; } catch { rmSync(file, { force: true }); }
    }
    if (!v) {
      try { v = check(proveStatement(prover, plan.set, spec, plan.seedHex, file)); } catch (e) {
        throw infrastructure('benchmark', `fresh statement ${spec.index}: ${(e as Error).message}`);
      }
      proved++;
    }
    if (opts.reference) {
      const verdict = opts.reference.verify(v.publicValues, hexToBytes(v.proofHex));
      if (!verdict.accept) throw infrastructure('benchmark', `fresh statement ${spec.index}: the reference verifier rejects the prover's proof: ${verdict.why}`);
    }
    vectors.push(v);
    files.push(file);
    opts.onProgress?.(vectors.length, plan.specs.length);
  }
  return { ...plan, vectors, proved, cached, files };
}

/**
 * Defective proofs of the first fresh statement (RULES §6): the statement depends on the entry's code,
 * so an entry cannot hold a list of the proofs it must refuse. Cached next to the fresh proofs as
 * `defects-000.json`; a cached file is used only if it belongs to the statement's vector and the
 * reference verifier still rejects every proof in it.
 */
export function freshDefects(fresh: FreshSet, benchmark: Benchmark, prover: Prover, reference: Reference, opts: { cache?: string } = {}): { defects: StarkDefects; cached: boolean; file: string } {
  const spec = fresh.specs[0], honest = fresh.vectors[0];
  if (!spec || !honest) throw infrastructure('benchmark', 'defective proofs need a fresh statement');
  const file = join(opts.cache ?? cacheDir(), 'fresh', prover.srcSha256.slice(0, 16), fresh.set, fresh.seedHex, `defects-${String(spec.index).padStart(3, '0')}.json`);
  if (existsSync(file)) {
    try {
      const d = validateProvedDefects(JSON.parse(readFileSync(file, 'utf8')), { benchmark, honest }, file);
      checkDefectsWithReference(d, reference, file);
      return { defects: d, cached: true, file };
    } catch { rmSync(file, { force: true }); }
  }
  try {
    return { defects: makeDefects(benchmark, prover, reference, fresh.set, spec, fresh.seedHex, honest, file, file), cached: false, file };
  } catch (e) {
    throw infrastructure('benchmark', `defective proofs of fresh statement ${spec.index}: ${(e as Error).message}`);
  }
}
