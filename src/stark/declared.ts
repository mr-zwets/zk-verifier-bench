// Declared parameter sets (RULES §2.3). A fixed-proof entry may name any set of a family in
// benchmark.json `declaredSets`, by its canonical name (types.ts `parseDeclaredSet`). The scorer then
// needs the set's vk and its public vectors, which are not committed. This file makes them with the
// pinned prover, in the layout of the statement package, under
//
//   <cache>/sets/<prover source hash, 16 hex>/<set>/
//     tree.json, other-tree.json      copies of the package's (the trees do not depend on the set)
//     vk/<set>.json                   the prover's `vk` output plus the calculator's report
//     vectors/<set>/<nn>.json         the 24 public statements, proved
//     vectors/<set>/other-tree.json   public statement 0 proved for T1
//     MANIFEST.sha256
//
// Order: the vk first, then the calculator. A set the calculator refuses, or that is below the floor,
// or whose report does not show every round term, fails G-security as `candidate` before any proof is
// made. Then the 25 proofs, each accepted by the reference verifier. The directory appears only when
// it is complete (written to a temporary sibling, then renamed). A complete directory is used as it
// is: `loadPublicSet` checks it against its manifest and every vector against its statement.
//
// The prover is deterministic (DEVIATIONS §11.7), so the files are a function of the set name and the
// prover's sources. `pnpm stark:vectors --declared <set> --check` regenerates them into a scratch
// directory and compares.
import { cpSync, existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import type { Prover } from './prover.js';
import { cacheDir } from './prover.js';
import { declaredSetDir, deriveStatements, manifestText, packageDir, parseTree, PKG, publicSeed } from './statements.js';
import { candidate, infrastructure, setInfo, STARK_DIR, type Benchmark } from './types.js';
import { generateSet } from './vectors-gen.js';

export interface DeclaredSetResult {
  dir: string;
  /** false: the cache held the complete directory */
  generated: boolean;
  files: string[];
}

/**
 * Check the prover's raw vk against the declared values: every key of the family must come back as the
 * prover's parameter. This guards the mapping between set names and prover fields.
 */
export function checkDeclaredParams(benchmark: Benchmark, set: string, raw: string): void {
  const reg = setInfo(benchmark, set);
  if (!reg.declared) return;
  const fam = benchmark.declaredSets[reg.declared.family]!;
  // the DAG holds integers above 2^53; only `params` is read here, which has none
  const params = (JSON.parse(raw) as { params?: Record<string, unknown> }).params ?? {};
  for (const k of fam.keys) {
    if (params[k.prover] !== reg.declared.values[k.key]) throw infrastructure('benchmark', `declared set ${set}: the prover's vk has ${k.prover} = ${String(params[k.prover])}, the name asks for ${k.key} = ${reg.declared.values[k.key]}`);
  }
  if (params.zk !== true) throw infrastructure('benchmark', `declared set ${set}: the prover's vk is not a zero-knowledge set`);
}

/**
 * Make sure the vk and the public vectors of a declared set exist in the cache. `prover` is called
 * only when they do not: `--fast` on a set that is in the cache needs no prover. A set below the floor
 * is a `candidate` failure at G-security; anything else that goes wrong is `infrastructure`.
 */
export async function ensureDeclaredSet(benchmark: Benchmark, set: string, opts: { prover: () => Prover; cacheRoot?: string; starkDir?: string; log?: (s: string) => void; force?: boolean; outDir?: string }): Promise<DeclaredSetResult> {
  const reg = setInfo(benchmark, set);
  if (!reg.declared) throw infrastructure('benchmark', `${set} is a registered set: its files are in the package`);
  const dir = opts.outDir ?? declaredSetDir(opts.cacheRoot ?? cacheDir(), benchmark.prover.srcSha256, set);
  if (!opts.force && existsSync(join(dir, PKG.manifest))) return { dir, generated: false, files: [] };
  const prover = opts.prover();
  const pkg = packageDir(benchmark, reg.category, opts.starkDir ?? STARK_DIR);
  const tmp = `${dir}.tmp-${process.pid}`;
  rmSync(tmp, { recursive: true, force: true });
  mkdirSync(tmp, { recursive: true });
  try {
    for (const rel of [PKG.tree, PKG.otherTree]) cpSync(join(pkg, rel), join(tmp, rel));
    const tree = parseTree(readFileSync(join(tmp, PKG.tree), 'utf8')), other = parseTree(readFileSync(join(tmp, PKG.otherTree), 'utf8'));
    const seed = publicSeed();
    const started = Date.now();
    opts.log?.(`declared set ${set}: not in the cache, generating the vk and ${benchmark.counts.public + 1} proofs with the pinned prover`);
    const files = [PKG.tree, PKG.otherTree, ...await generateSet(benchmark, prover, tmp, set, {
      tree, other, specs: deriveStatements(seed, benchmark.counts.public), seedHex: seed.toString('hex'),
      calcFailure: (d) => candidate('security', `${d} (RULES §2.3: a declared set is rankable only when the pinned calculator gives at least ${reg.floor} bits with every round term shown)`),
      checkRawVk: (raw) => checkDeclaredParams(benchmark, set, raw),
    })];
    writeFileSync(join(tmp, PKG.manifest), manifestText(tmp));
    rmSync(dir, { recursive: true, force: true });
    mkdirSync(dirname(dir), { recursive: true });
    renameSync(tmp, dir);
    opts.log?.(`declared set ${set}: ${files.length} files in ${((Date.now() - started) / 1000).toFixed(0)} s, ${dir}`);
    return { dir, generated: true, files };
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}
