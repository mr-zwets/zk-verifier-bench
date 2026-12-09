// pnpm stark:vectors: write, regenerate or check the statement package of `private-spend`
// (HARNESS-CHANGES task 3). Layout and derivation: src/stark/statements.ts and the package's SPEC.md.
//
//   pnpm stark:vectors --verify              compare the package with MANIFEST.sha256 (no prover needed)
//   pnpm stark:vectors --check [--sets a,b]  regenerate into a scratch directory and compare every
//                                            generated file with the package. Changes nothing.
//   pnpm stark:vectors [--sets a,b]          regenerate into the package and rewrite MANIFEST.sha256
//   pnpm stark:vectors --manifest            rewrite MANIFEST.sha256 from the files as they are (after
//                                            an edit of SPEC.md; needs no prover)
//   pnpm stark:vectors --declared <set> [--check] [--record] [--cache <dir>]
//                                            a declared set (RULES §2.3): make its vk and public vectors
//                                            in the cache, or, with --check, make them again in a scratch
//                                            directory and compare. --record writes the set's manifest
//                                            hash into stark/declared-sets.json (for a set that a
//                                            committed row uses: the export then needs no cache)
//   options: --prover <binary> (or STARK_PROVER), --threads <n> (default 6)
//
// Generated: tree.json, other-tree.json, statements.json, vk/<set>.json, vectors/<set>/*.json.
// Not generated (hand-written or copied, but in the manifest): SPEC.md and spec/.
// Exit code: 0 done or identical, 1 the package differs, 2 the harness or the prover is at fault.
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { missingRoundTerms, runCalculator } from './calc.js';
import { openProver, proveDefects, proveStatement, writeRawVk, writeTree, type Prover } from './prover.js';
import { loadReference, type Reference } from './reference.js';
import {
  checkManifest, DECLARED_SETS_FILE, declaredSetsText, deriveStatements, manifestText, otherTreeStatement, packageDir, parseTree, PKG, publicSeed, readDeclaredSetRecords, statementsJson, validateProvedDefects, validateProvedVector,
  type StatementSpec, type TreeFile,
} from './statements.js';
import { infrastructure, loadBenchmark, setInfo, STARK_DIR, StarkFailure, type Benchmark, type StarkVector } from './types.js';
import { DEFECT_KINDS, defectBase, type StarkDefects } from './vectors.js';

const CATEGORY = 'private-spend';

/** The vk file of the package: the prover's `vk` output with the calculator's report as `calc`. The
 * text is edited, not re-serialized: the DAG holds integers above 2^53. */
export function vkWithCalc(rawVk: string, calc: unknown): string {
  if (!rawVk.startsWith('{\n  "dag": ')) throw infrastructure('benchmark', 'prover vk output: expected sorted keys starting with "dag"');
  const body = JSON.stringify(calc, null, 2).replace(/\n/g, '\n  ');
  return `{\n  "calc": ${body},\n${rawVk.slice(2)}\n`;
}

/** What `generateSet` needs besides the set: the trees and the public statements. */
export interface SetContext {
  tree: TreeFile;
  other: TreeFile;
  specs: StatementSpec[];
  seedHex: string;
  /** how a calculator refusal or failure is reported. Registered sets: the registry's fault. */
  calcFailure?: (detail: string) => StarkFailure;
  /** checked on the prover's raw vk before anything is proved (declared sets: the parameters asked for) */
  checkRawVk?: (raw: string) => void;
}

/**
 * A defects file is usable only when the reference verifier, which is not the prover's, rejects every
 * proof in it and names the check the prover meant. One that it accepts, or rejects for another
 * reason, is the harness's fault: the file is not used.
 */
export function checkDefectsWithReference(d: StarkDefects, reference: Reference, where: string): void {
  for (const p of d.defects) {
    const verdict = reference.verify(d.publicValues, Buffer.from(p.proofHex, 'hex'));
    if (verdict.accept) throw infrastructure('benchmark', `${where}: the reference verifier ACCEPTS the defective proof "${p.kind}". The file is not used; report this to the maintainer`);
    if (!DEFECT_KINDS[defectBase(p.kind)]!.test(verdict.why)) throw infrastructure('benchmark', `${where}: the reference verifier rejects "${p.kind}" with "${verdict.why}", not by the check the prover names (${p.rejectedBy})`);
  }
}
/** Make the defects file of a proved statement and check it against the statement and the reference. */
export function makeDefects(benchmark: Benchmark, prover: Prover, reference: Reference, set: string, spec: StatementSpec, seedHex: string, honest: StarkVector, file: string, where: string): StarkDefects {
  const d = validateProvedDefects(JSON.parse(proveDefects(prover, set, spec, seedHex, file)), { benchmark, honest }, where);
  checkDefectsWithReference(d, reference, where);
  return d;
}

/**
 * The vk (with the calculator's report) and the proved public vectors of one set, written into `dir`
 * in package layout. The calculator runs before any proof is made, so a set below the floor costs one
 * `vk` call. Every proof is accepted by the reference verifier before it is kept. Returns the relative
 * paths written.
 */
export async function generateSet(benchmark: Benchmark, prover: Prover, dir: string, set: string, ctx: SetContext, log: (s: string) => void = () => {}): Promise<string[]> {
  const reg = setInfo(benchmark, set);
  if (reg.category !== CATEGORY) throw infrastructure('benchmark', `"${set}" is not a ${CATEGORY} set`);
  const written: string[] = [];
  const put = (rel: string, text: string) => { mkdirSync(dirname(join(dir, rel)), { recursive: true }); writeFileSync(join(dir, rel), text); written.push(rel); };
  const calcFailure = ctx.calcFailure ?? ((d: string) => infrastructure('security', d));
  // verifying key: prover output, then the calculator on it, then both in one file
  const rawPath = join(dir, `${PKG.vk(set)}.raw`);
  writeRawVk(prover, set, rawPath);
  const raw = readFileSync(rawPath, 'utf8');
  rmSync(rawPath);
  ctx.checkRawVk?.(raw);
  mkdirSync(dirname(join(dir, PKG.vk(set))), { recursive: true });
  writeFileSync(join(dir, PKG.vk(set)), vkWithCalc(raw, null));
  const calc = runCalculator(benchmark, { vkPath: join(dir, PKG.vk(set)), floor: reg.floor });
  if (calc.kind === 'refused') throw calcFailure(`set ${set}: the calculator refuses it: ${calc.reason}`);
  if (calc.failures.length) throw calcFailure(`set ${set}: the calculator does not pass it: ${calc.failures.join('; ')}`);
  const missing = missingRoundTerms(calc.report);
  if (missing.length) throw calcFailure(`set ${set}: the calculator report does not show every round term: ${missing.join('; ')}`);
  put(PKG.vk(set), vkWithCalc(raw, calc.report));
  // statements with proofs. Each is accepted by the reference verifier before it is kept.
  const reference = await loadReference({ format: reg.format, vkPath: join(dir, PKG.vk(set)) });
  const prove = (spec: StatementSpec, rel: string, root: string[]) => {
    const text = proveStatement(prover, set, spec, ctx.seedHex, join(dir, rel));
    const v = validateProvedVector(JSON.parse(text), { benchmark, set, spec, seedHex: ctx.seedHex, root }, rel);
    const verdict = reference.verify(v.publicValues, Buffer.from(v.proofHex, 'hex'));
    if (!verdict.accept) throw infrastructure('benchmark', `${rel}: the reference verifier rejects the prover's proof: ${verdict.why}`);
    written.push(rel);
    return v;
  };
  const proved = ctx.specs.map((spec) => prove(spec, PKG.vector(set, spec.index), ctx.tree.root));
  prove(otherTreeStatement(), PKG.otherTreeVector(set), ctx.other.root);
  // defective proofs of statement 0 (true): the prover refuses to write one that Plonky3 accepts, and
  // the reference verifier must reject each for the reason the prover names
  const d = makeDefects(benchmark, prover, reference, set, ctx.specs[0]!, ctx.seedHex, proved[0]!, join(dir, PKG.defects(set)), PKG.defects(set));
  written.push(PKG.defects(set));
  log(`  ${set}: vk, ${ctx.specs.length} statements, 1 proof for the other tree, ${d.defects.length} defective proofs of statement 0`);
  return written;
}

/** Write every generated file of the named sets into `dir`. Returns the relative paths written. */
export async function generate(benchmark: Benchmark, prover: Prover, dir: string, sets: string[], log: (s: string) => void = () => {}): Promise<string[]> {
  const written: string[] = [];
  const put = (rel: string, text: string) => { mkdirSync(dirname(join(dir, rel)), { recursive: true }); writeFileSync(join(dir, rel), text); written.push(rel); };
  writeTree(prover, 0, join(dir, PKG.tree)); written.push(PKG.tree);
  writeTree(prover, 1, join(dir, PKG.otherTree)); written.push(PKG.otherTree);
  const tree = parseTree(readFileSync(join(dir, PKG.tree), 'utf8')), other = parseTree(readFileSync(join(dir, PKG.otherTree), 'utf8'));
  put(PKG.statements, statementsJson(benchmark));
  const seed = publicSeed(), seedHex = seed.toString('hex');
  const specs = deriveStatements(seed, benchmark.counts.public);
  for (const set of sets) {
    const reg = benchmark.sets[set];
    if (!reg || reg.category !== CATEGORY) throw infrastructure('benchmark', `"${set}" is not a registered ${CATEGORY} set`);
    written.push(...await generateSet(benchmark, prover, dir, set, { tree, other, specs, seedHex }, log));
  }
  return written;
}

async function main(): Promise<number> {
  const args = process.argv.slice(2);
  const opt = (name: string): string | undefined => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : undefined; };
  const benchmark = loadBenchmark();
  const dir = packageDir(benchmark, CATEGORY);
  const all = Object.keys(benchmark.sets).filter((s) => benchmark.sets[s]!.category === CATEGORY);
  const sets = opt('--sets')?.split(',').filter(Boolean) ?? all;

  const report = (r: ReturnType<typeof checkManifest>): number => {
    for (const p of r.changed) console.log(`  changed:  ${p}`);
    for (const p of r.missing) console.log(`  missing:  ${p}`);
    for (const p of r.unlisted) console.log(`  unlisted: ${p}`);
    const bad = r.changed.length + r.missing.length + r.unlisted.length;
    console.log(bad ? `${bad} file(s) differ from MANIFEST.sha256` : `the package equals MANIFEST.sha256 (manifest ${r.manifestSha256})`);
    return bad ? 1 : 0;
  };
  if (args.includes('--verify')) return report(checkManifest(dir));
  if (args.includes('--manifest')) { writeFileSync(join(dir, PKG.manifest), manifestText(dir)); return report(checkManifest(dir)); }

  const prover = openProver(benchmark, { ...(opt('--prover') ? { bin: opt('--prover')! } : {}), threads: Number(opt('--threads') ?? 6) });
  const started = Date.now();
  const declared = opt('--declared');
  if (declared !== undefined) {
    // RULES §2.3: a declared set's files in the cache (the scorer makes them on demand as well)
    const { ensureDeclaredSet } = await import('./declared.js');
    const cacheRoot = opt('--cache');
    const where = await ensureDeclaredSet(benchmark, declared, { prover: () => prover, log: console.log, ...(cacheRoot ? { cacheRoot } : {}) });
    if (!where.generated) console.log(`declared set ${declared}: in the cache at ${where.dir}`);
    const own = report(checkManifest(where.dir));
    if (args.includes('--record') && own === 0) {
      const sets = readDeclaredSetRecords();
      sets[declared] = { proverSrcSha256: benchmark.prover.srcSha256, manifestSha256: checkManifest(where.dir).manifestSha256 };
      writeFileSync(join(STARK_DIR, DECLARED_SETS_FILE), declaredSetsText(sets));
      console.log(`recorded in stark/${DECLARED_SETS_FILE}: ${declared} ${sets[declared].manifestSha256}`);
    }
    if (!args.includes('--check')) return own;
    const scratch = mkdtempSync(join(tmpdir(), 'stark-declared-'));
    try {
      const again = await ensureDeclaredSet(benchmark, declared, { prover: () => prover, outDir: join(scratch, 'set'), force: true, log: console.log });
      const differing = again.files.filter((rel) => { try { return !readFileSync(join(where.dir, rel)).equals(readFileSync(join(again.dir, rel))); } catch { return true; } });
      for (const rel of differing) console.log(`  differs: ${rel}`);
      console.log(`${again.files.length} files regenerated in ${((Date.now() - started) / 1000).toFixed(0)} s on ${prover.threads} thread(s); ${differing.length} differ from the cache`);
      return differing.length || own ? 1 : 0;
    } finally {
      rmSync(scratch, { recursive: true, force: true });
    }
  }
  if (args.includes('--check')) {
    const scratch = mkdtempSync(join(tmpdir(), 'stark-vectors-'));
    try {
      const written = await generate(benchmark, prover, scratch, sets, console.log);
      const differing = written.filter((rel) => { try { return !readFileSync(join(dir, rel)).equals(readFileSync(join(scratch, rel))); } catch { return true; } });
      for (const rel of differing) console.log(`  differs: ${rel}`);
      console.log(`${written.length} files regenerated in ${((Date.now() - started) / 1000).toFixed(0)} s on ${prover.threads} thread(s); ${differing.length} differ from the package`);
      const m = report(checkManifest(dir));
      return differing.length || m ? 1 : 0;
    } finally {
      rmSync(scratch, { recursive: true, force: true });
    }
  }
  const written = await generate(benchmark, prover, dir, sets, console.log);
  writeFileSync(join(dir, PKG.manifest), manifestText(dir));
  console.log(`${written.length} files written in ${((Date.now() - started) / 1000).toFixed(0)} s on ${prover.threads} thread(s)`);
  return report(checkManifest(dir));
}

// only when this file is the command: fresh.ts and declared.ts import it
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main().then((code) => process.exit(code), (e) => {
    if (e instanceof StarkFailure) console.error(`${e.failClass} failure at ${e.gate}: ${e.message}`); else console.error(e);
    process.exit(2);
  });
}
