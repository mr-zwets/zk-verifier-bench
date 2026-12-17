// The statement package of a category (HARNESS-CHANGES task 3) and the derivation of statements from a
// seed (tasks 3 and 9). Normative text: stark/statements/private-spend/SPEC.md. This file is its code.
//
//   stark/statements/private-spend/
//     SPEC.md, spec/…          the statement, the proof format, the tree, the derivation below
//     tree.json                T0. other-tree.json: T1, for the "proof for another tree" rejection
//     statements.json          the 24 public statements as derived here (no proof)
//     vk/<set>.json            verifying-key data of the set, plus the calculator's output
//     vectors/<set>/<nn>.json  statement nn with a proof; vectors/<set>/other-tree.json
//     vectors/<set>/defects.json  defective proofs of statement 00 (a true statement; RULES §6)
//     MANIFEST.sha256          SHA-256 of every file above
//
// Public and fresh statements come from one function, `deriveStatement(seed, k)`. Only the seed differs.
import { createHash } from 'node:crypto';
import { existsSync, readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import {
  arr, hexStr, infrastructure, int, obj, outputJson, record, SchemaError, setInfo, STARK_DIR, str,
  type Benchmark, type OutputJson, type ParameterSet, type StarkVector,
} from './types.js';
import { cacheDir } from './prover.js';
import { ctxHash, validateDefects, validateVector, type StarkDefects } from './vectors.js';

const sha256 = (...parts: (Uint8Array | string)[]): Buffer => {
  const h = createHash('sha256');
  for (const p of parts) h.update(typeof p === 'string' ? Buffer.from(p, 'ascii') : p);
  return h.digest();
};
const u32le = (v: number): Buffer => { const b = Buffer.alloc(4); b.writeUInt32LE(v); return b; };

// ---------------------------------------------------------------------------------------------
// derivation (SPEC.md "Statements from a seed")
// ---------------------------------------------------------------------------------------------

export const PRIVATE_SPEND = 'private-spend/M1';
export const NOTE_COUNT = 1024;
export const PROFILE_COUNT = 4;
export const PUBLIC_SEED_DOMAIN = 'verifier.cash/stark/private-spend/public/v1';
export const FRESH_SEED_DOMAIN = 'stark-fresh-v1';
/** Every output value is in [MIN_VALUE, MIN_VALUE + VALUE_RANGE): a statement pays less than 200,000 sats in all. */
export const MIN_VALUE = 1000;
export const VALUE_RANGE = 99_000;
/** Serialized bytes of the verdict transaction's outputs, per profile. The same for every seed. */
export const PROFILE_OUTPUT_BYTES = [34, 68, 78, 114] as const;
export const PROFILE_NAMES = ['one payment', 'two payments', 'payment plus P2SH32', 'payment plus a token output'] as const;

/** One statement before it is proved: which note of which tree, the prover's hiding seed, the outputs. */
export interface StatementSpec {
  index: number;
  tree: number;
  note: number;
  /** below 2^48 */
  zkSeed: number;
  profile: number;
  outputs: OutputJson[];
}

/** The seed of the public set. */
export const publicSeed = (): Buffer => sha256(PUBLIC_SEED_DOMAIN);

/**
 * Statement k of a seed. With H(tag, j) = SHA-256(seed ‖ tag ‖ u32le(k) ‖ u32le(j)):
 *   profile = k mod 4
 *   note    = u32le(H("note", 0)[0..4)) mod 1024
 *   zkSeed  = u48le(H("zk", 0)[0..6))
 *   value_j = 1000 + u32le(H("val", j)[0..4)) mod 99000
 *   P2PKH_j = 76 a9 14 ‖ H("pkh", j)[0..20) ‖ 88 ac
 *   P2SH32  = aa 20 ‖ H("sh", 1) ‖ 87
 *   token   = category H("cat", 1), amount 253 + u32le(H("amt", 1)[0..4)) mod 65283,
 *             capability (none, mutable, minting)[H("cap", 1)[0] mod 3], commitment H("com", 1)[0..8)
 *   outputs = profile 0: [P2PKH_0]            1: [P2PKH_0, P2PKH_1]
 *             profile 2: [P2PKH_0, P2SH32]    3: [P2PKH_0, P2PKH_1 with the token]
 * Lengths are fixed per profile, so the transaction size of a run does not depend on the seed.
 */
export function deriveStatement(seed: Uint8Array, k: number, tree = 0): StatementSpec {
  if (seed.length !== 32) throw new RangeError('a statement seed has 32 bytes');
  if (!Number.isSafeInteger(k) || k < 0 || k > 0xffffffff) throw new RangeError('statement index out of range');
  const H = (tag: string, j: number): Buffer => sha256(seed, tag, u32le(k), u32le(j));
  const value = (j: number) => String(MIN_VALUE + (H('val', j).readUInt32LE(0) % VALUE_RANGE));
  const p2pkh = (j: number): OutputJson => ({ lockingBytecode: `76a914${H('pkh', j).subarray(0, 20).toString('hex')}88ac`, valueSatoshis: value(j) });
  const profile = k % PROFILE_COUNT;
  const outputs: OutputJson[] = [p2pkh(0)];
  if (profile === 1) outputs.push(p2pkh(1));
  if (profile === 2) outputs.push({ lockingBytecode: `aa20${H('sh', 1).toString('hex')}87`, valueSatoshis: value(1) });
  if (profile === 3) {
    outputs.push({
      ...p2pkh(1),
      token: {
        category: H('cat', 1).toString('hex'),
        capability: (['none', 'mutable', 'minting'] as const)[H('cap', 1)[0]! % 3]!,
        commitment: H('com', 1).subarray(0, 8).toString('hex'),
        amount: String(253 + (H('amt', 1).readUInt32LE(0) % 65283)),
      },
    });
  }
  return { index: k, tree, note: H('note', 0).readUInt32LE(0) % NOTE_COUNT, zkSeed: H('zk', 0).readUIntLE(0, 6), profile, outputs };
}

/** Statements 0 … count − 1 of a seed. */
export const deriveStatements = (seed: Uint8Array, count: number, tree = 0): StatementSpec[] => Array.from({ length: count }, (_, k) => deriveStatement(seed, k, tree));

/** The "proof for another tree" case of a set: statement 0 of the public seed, proved for tree T1. */
export const otherTreeStatement = (): StatementSpec => deriveStatement(publicSeed(), 0, 1);

/**
 * The seed of an entry's fresh statements (RULES §2.1), as bytes:
 *   SHA-256( "stark-fresh-v1" ‖ 00 ‖ rules version ‖ 00 ‖ SHA-256(plan.json as stored)
 *            ‖ u32le(n) ‖ the n code hashes in ascending order ‖ u32le(|salt|) ‖ salt )
 * `salt` is empty for a scoring run. A promotion run passes bytes that contain a later BCH block hash.
 */
export function freshSeed(rulesVersion: string, planSha256: string, codeHashes: readonly string[], saltHex = ''): Buffer {
  hexStr(planSha256, 'planSha256', 32);
  const hashes = codeHashes.map((h, i) => hexStr(h, `codeHashes[${i}]`, 32)).sort();
  const salt = Buffer.from(hexStr(saltHex, 'salt'), 'hex');
  if (/[\0]/.test(rulesVersion)) throw new RangeError('rules version contains a NUL byte');
  return sha256(FRESH_SEED_DOMAIN, Buffer.from([0]), Buffer.from(rulesVersion, 'utf8'), Buffer.from([0]), Buffer.from(planSha256, 'hex'),
    u32le(hashes.length), ...hashes.map((h) => Buffer.from(h, 'hex')), u32le(salt.length), salt);
}

// ---------------------------------------------------------------------------------------------
// vectors of the package and of the fresh cache: the strict form of `stark-vector-v1`
// ---------------------------------------------------------------------------------------------

export interface VectorGen { tree: number; note: number; zkSeed: number; profile: number; seedHex: string }
const sameOutputs = (a: OutputJson[], b: OutputJson[]) => JSON.stringify(a.map((o, i) => outputJson(o, `a[${i}]`))) === JSON.stringify(b.map((o, i) => outputJson(o, `b[${i}]`)));

/**
 * A vector as the pinned prover writes it for the bench (bch-zk-verifiers prover/BENCH.md), checked
 * against the statement it was asked for. On top of `validateVector`: the prover identity, the `gen`
 * record, the set and format, the units, ROOT of the tree and the outputs.
 */
export function validateProvedVector(x: unknown, expect: { benchmark: Benchmark; set: string; spec: StatementSpec; seedHex: string; root?: readonly string[] }, path = 'vector'): StarkVector {
  const v = validateVector(x, path);
  const { benchmark, set, spec } = expect;
  let reg: ParameterSet;
  try { reg = setInfo(benchmark, set); } catch (e) { throw new SchemaError(`${path}.set`, (e as Error).message); }
  if (v.statement !== benchmark.categories[reg.category]!.statement) throw new SchemaError(`${path}.statement`, `expected "${benchmark.categories[reg.category]!.statement}"`);
  if (v.set !== set) throw new SchemaError(`${path}.set`, `expected "${set}"`);
  if (v.format !== reg.format) throw new SchemaError(`${path}.format`, `expected "${reg.format}"`);
  if (v.index !== spec.index) throw new SchemaError(`${path}.index`, `expected ${spec.index}`);
  const p = obj(v.prover, `${path}.prover`, ['crate', 'version', 'plonky3', 'srcSha256'], ['rev']);
  for (const k of ['crate', 'version', 'plonky3', 'srcSha256'] as const) {
    if (p[k] !== benchmark.prover[k]) throw new SchemaError(`${path}.prover.${k}`, `is "${String(p[k])}", the pinned prover has "${benchmark.prover[k]}"`);
  }
  const g = obj(v.gen, `${path}.gen`, ['tree', 'note', 'zkSeed', 'profile', 'seedHex']);
  const gen: VectorGen = { tree: int(g.tree, `${path}.gen.tree`), note: int(g.note, `${path}.gen.note`, 0, NOTE_COUNT - 1), zkSeed: int(g.zkSeed, `${path}.gen.zkSeed`), profile: int(g.profile, `${path}.gen.profile`, 0, PROFILE_COUNT - 1), seedHex: hexStr(g.seedHex, `${path}.gen.seedHex`, 32) };
  const want: VectorGen = { tree: spec.tree, note: spec.note, zkSeed: spec.zkSeed, profile: spec.profile, seedHex: expect.seedHex };
  for (const k of Object.keys(want) as (keyof VectorGen)[]) if (gen[k] !== want[k]) throw new SchemaError(`${path}.gen.${k}`, `is ${gen[k]}, the statement has ${want[k]}`);
  if (!sameOutputs(v.outputs, spec.outputs)) throw new SchemaError(`${path}.outputs`, 'are not the outputs of the statement');
  for (const s of v.sections) if (s.unit === 'bytes') throw new SchemaError(`${path}.sections`, `section ${s.name} has unit "bytes": the prover names a unit for every section`);
  if (expect.root) for (let i = 0; i < 4; i++) if (v.publicValues[i] !== expect.root[i]) throw new SchemaError(`${path}.publicValues[${i}]`, 'is not ROOT of the tree');
  return v;
}

/**
 * A defects file as the pinned prover writes it, checked against the honest vector it belongs to: the
 * same prover, set, statement, public values and outputs, and `honestProofSha256` is the vector's
 * proof. So every proof in it is a proof for the vector's (true) statement, and none is the honest one.
 */
export function validateProvedDefects(x: unknown, expect: { benchmark: Benchmark; honest: StarkVector }, path = 'defects'): StarkDefects {
  const d = validateDefects(x, path);
  const { benchmark, honest } = expect;
  const p = obj(d.prover, `${path}.prover`, ['crate', 'version', 'plonky3', 'srcSha256'], ['rev']);
  for (const k of ['crate', 'version', 'plonky3', 'srcSha256'] as const) {
    if (p[k] !== benchmark.prover[k]) throw new SchemaError(`${path}.prover.${k}`, `is "${String(p[k])}", the pinned prover has "${benchmark.prover[k]}"`);
  }
  for (const k of ['statement', 'set', 'index', 'format', 'ctx'] as const) if (d[k] !== honest[k]) throw new SchemaError(`${path}.${k}`, `is ${JSON.stringify(d[k])}, the vector has ${JSON.stringify(honest[k])}`);
  if (JSON.stringify(d.gen) !== JSON.stringify(honest.gen)) throw new SchemaError(`${path}.gen`, 'is not the vector\'s');
  if (JSON.stringify(d.publicValues) !== JSON.stringify(honest.publicValues)) throw new SchemaError(`${path}.publicValues`, 'are not the vector\'s: a defective proof is a proof of the same, true statement');
  if (!sameOutputs(d.outputs, honest.outputs)) throw new SchemaError(`${path}.outputs`, 'are not the vector\'s');
  if (d.honestProofSha256 !== honest.proofSha256) throw new SchemaError(`${path}.honestProofSha256`, 'is not the proof of the vector');
  return d;
}

// ---------------------------------------------------------------------------------------------
// the package on disk
// ---------------------------------------------------------------------------------------------

export interface TreeFile { tree: number; seedHex: string; noteCount: number; depth: number; root: string[] }
/** A `stark-tree-v1` file as the prover's `tree` command writes it. */
export function parseTree(text: string): TreeFile {
  const t = obj(JSON.parse(text), 'tree', ['schema', 'statement', 'tree', 'domain', 'seedHex', 'depth', 'noteCount', 'emptyLeaf', 'root', 'selfCheck'], ['notes', 'rootHex', 'rootWords']);
  if (t.schema !== 'stark-tree-v1') throw new SchemaError('tree.schema', 'expected "stark-tree-v1"');
  const root = arr(t.root, 'tree.root').map((r, i) => str(r, `tree.root[${i}]`));
  if (root.length !== 4) throw new SchemaError('tree.root', 'expected 4 lanes');
  const check = obj(t.selfCheck, 'tree.selfCheck', ['everyNoteGivesRoot', 'leafIndicesDistinct', 'notes', 'nullifiersDistinct']);
  if (check.everyNoteGivesRoot !== true || check.leafIndicesDistinct !== true || check.nullifiersDistinct !== true) throw new SchemaError('tree.selfCheck', 'the prover\'s self-check did not pass');
  return { tree: int(t.tree, 'tree.tree'), seedHex: hexStr(t.seedHex, 'tree.seedHex', 32), noteCount: int(t.noteCount, 'tree.noteCount'), depth: int(t.depth, 'tree.depth'), root };
}

/** The package directory of a category, or an infrastructure failure when the category has none. */
export function packageDir(benchmark: Benchmark, category: string, starkDir: string = STARK_DIR): string {
  const pkg = benchmark.categories[category]?.package;
  if (!pkg) throw infrastructure('benchmark', `category "${category}" has no statement package`);
  return join(starkDir, pkg);
}
export const nn = (k: number): string => String(k).padStart(2, '0');
/** File names inside a package. */
export const PKG = {
  manifest: 'MANIFEST.sha256',
  tree: 'tree.json',
  otherTree: 'other-tree.json',
  statements: 'statements.json',
  vk: (set: string) => `vk/${set}.json`,
  vector: (set: string, k: number) => `vectors/${set}/${nn(k)}.json`,
  otherTreeVector: (set: string) => `vectors/${set}/other-tree.json`,
  /** defective proofs of public statement 0 (`stark-defects-v1`) */
  defects: (set: string) => `vectors/${set}/defects.json`,
};

/** Every file of a directory, relative paths with `/`, sorted bytewise. */
export function listFiles(dir: string): string[] {
  const out: string[] = [];
  const visit = (rel: string) => {
    for (const name of readdirSync(join(dir, rel))) {
      const p = rel ? `${rel}/${name}` : name;
      if (statSync(join(dir, p)).isDirectory()) visit(p); else out.push(p);
    }
  };
  visit('');
  return out.sort((a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b)));
}
export const fileSha256 = (file: string): string => createHash('sha256').update(readFileSync(file)).digest('hex');
/** The manifest text of a directory: `<sha256>  <path>` per file except the manifest itself (`sha256sum -c` reads it). */
export const manifestText = (dir: string): string => listFiles(dir).filter((p) => p !== PKG.manifest).map((p) => `${fileSha256(join(dir, p))}  ${p}\n`).join('');
export function parseManifest(text: string): Map<string, string> {
  const m = new Map<string, string>();
  for (const line of text.split('\n')) {
    if (line === '') continue;
    const hit = /^([0-9a-f]{64}) {2}(.+)$/.exec(line);
    if (!hit) throw new SchemaError('MANIFEST.sha256', `bad line "${line}"`);
    m.set(hit[2]!, hit[1]!);
  }
  return m;
}
/**
 * Compare a package directory with its manifest. Returns what differs: files whose hash is not the
 * listed one, listed files that are missing, files that are not listed.
 */
export function checkManifest(dir: string): { manifestSha256: string; changed: string[]; missing: string[]; unlisted: string[] } {
  const text = readFileSync(join(dir, PKG.manifest), 'utf8');
  const listed = parseManifest(text);
  const present = new Set(listFiles(dir).filter((p) => p !== PKG.manifest));
  const changed: string[] = [], missing: string[] = [];
  for (const [p, h] of listed) {
    if (!present.has(p)) missing.push(p);
    else if (fileSha256(join(dir, p)) !== h) changed.push(p);
  }
  return { manifestSha256: createHash('sha256').update(text).digest('hex'), changed, missing, unlisted: [...present].filter((p) => !listed.has(p)) };
}

export interface PublicSet {
  set: string;
  dir: string;
  /** SHA-256 of MANIFEST.sha256 (of the package, or of the declared set's directory): the "vector manifest" version of score.json */
  manifestSha256: string;
  /** `registered`: the committed package. `declared`: generated by the pinned prover into the cache (RULES §2.3). */
  kind: 'registered' | 'declared';
  tree: TreeFile;
  vkPath: string;
  /** the public statements with proofs, in index order */
  vectors: StarkVector[];
  /** a valid proof for tree T1 under this set */
  otherTree: StarkVector;
  /** a valid proof of public statement 0 under another set of the same category */
  otherSet: StarkVector | null;
  /** defective proofs of public statement 0, which is true: each is rejected by one check only (RULES §6) */
  defects: StarkDefects;
}

/** Where a declared set's generated files live: `<cache>/sets/<prover source hash, 16 hex>/<set>/`.
 * The layout inside is the package's (tree.json, other-tree.json, vk/, vectors/, MANIFEST.sha256). */
export const declaredSetDir = (cacheRoot: string, proverSrcSha256: string, set: string): string => join(cacheRoot, 'sets', proverSrcSha256.slice(0, 16), set);

/**
 * `stark/declared-sets.json`: the vector manifest of the declared sets that a committed row uses, as
 * the maintainer's scoring machine made them (`pnpm stark:vectors --declared <set> --record`). The
 * files of a declared set are a function of the set's name and the prover's sources, so this one hash
 * lets a machine without the set in its cache (a CI job, a site build) check that a score.json was
 * made for those vectors. A machine that has the set checks the files themselves as well.
 */
export const DECLARED_SETS_FILE = 'declared-sets.json';
export interface DeclaredSetRecord { proverSrcSha256: string; manifestSha256: string }
export function readDeclaredSetRecords(starkDir: string = STARK_DIR): Record<string, DeclaredSetRecord> {
  const file = join(starkDir, DECLARED_SETS_FILE);
  if (!existsSync(file)) return {};
  const top = obj(JSON.parse(readFileSync(file, 'utf8')), DECLARED_SETS_FILE, ['schema', 'note', 'sets']);
  if (top.schema !== 'stark-declared-sets-v1') throw new SchemaError(`${DECLARED_SETS_FILE}.schema`, 'expected "stark-declared-sets-v1"');
  const out: Record<string, DeclaredSetRecord> = {};
  for (const [set, v] of record(top.sets, `${DECLARED_SETS_FILE}.sets`)) {
    const o = obj(v, `${DECLARED_SETS_FILE}.sets.${set}`, ['proverSrcSha256', 'manifestSha256']);
    out[set] = { proverSrcSha256: hexStr(o.proverSrcSha256, `${set}.proverSrcSha256`, 32), manifestSha256: hexStr(o.manifestSha256, `${set}.manifestSha256`, 32) };
  }
  return out;
}
export const declaredSetsText = (sets: Record<string, DeclaredSetRecord>): string => JSON.stringify({
  schema: 'stark-declared-sets-v1',
  note: 'Vector manifests of the declared parameter sets (RULES §2.3) that committed rows use: SHA-256 of the set\'s MANIFEST.sha256 as the pinned prover made it on the maintainer\'s machine. Written by pnpm stark:vectors --declared <set> --record. The export reads it when the set is not in the cache.',
  sets: Object.fromEntries(Object.entries(sets).sort(([a], [b]) => (a < b ? -1 : 1))),
}, null, 1) + '\n';

/** Read and check a file against a manifest. */
function manifestReader(dir: string): { raw: string; read: (rel: string) => string } {
  const raw = readFileSync(join(dir, PKG.manifest), 'utf8');
  const listed = parseManifest(raw);
  return {
    raw,
    read: (rel: string): string => {
      const want = listed.get(rel);
      if (!want) throw new SchemaError(rel, 'is not in MANIFEST.sha256');
      const bytes = readFileSync(join(dir, rel));
      if (createHash('sha256').update(bytes).digest('hex') !== want) throw new SchemaError(rel, 'does not match MANIFEST.sha256');
      return bytes.toString('utf8');
    },
  };
}

/** The public statements, the other-tree proof and the vk of `set`, from a directory in package layout. */
function readSetFiles(benchmark: Benchmark, set: string, dir: string) {
  const m = manifestReader(dir);
  const tree = parseTree(m.read(PKG.tree));
  const otherTreeFile = parseTree(m.read(PKG.otherTree));
  const seed = publicSeed();
  const seedHex = seed.toString('hex');
  const vectors = deriveStatements(seed, benchmark.counts.public).map((spec) =>
    validateProvedVector(JSON.parse(m.read(PKG.vector(set, spec.index))), { benchmark, set, spec, seedHex, root: tree.root }, PKG.vector(set, spec.index)));
  const otherTree = validateProvedVector(JSON.parse(m.read(PKG.otherTreeVector(set))), { benchmark, set, spec: otherTreeStatement(), seedHex, root: otherTreeFile.root }, PKG.otherTreeVector(set));
  m.read(PKG.vk(set));
  const defects = validateProvedDefects(JSON.parse(m.read(PKG.defects(set))), { benchmark, honest: vectors[0]! }, PKG.defects(set));
  return { m, tree, seed, seedHex, vectors, otherTree, defects };
}

/**
 * The public set of a parameter set, read and checked: the files this set uses must be the ones the
 * manifest lists, every vector must be the statement that `deriveStatement(publicSeed(), k)` gives,
 * and ROOT must be the tree's. A registered set is read from the package. A declared set (RULES §2.3)
 * is read from its directory in the cache (`declaredSetDir`), which `declared.ts` writes; its tree
 * must be the package's. A package or cache that fails is the harness's fault (`infrastructure`).
 */
export function loadPublicSet(benchmark: Benchmark, set: string, starkDir: string = STARK_DIR, opts: { cacheRoot?: string } = {}): PublicSet {
  let reg: ParameterSet;
  try { reg = setInfo(benchmark, set); } catch (e) { throw infrastructure('benchmark', (e as Error).message); }
  const pkgDir = packageDir(benchmark, reg.category, starkDir);
  const dir = reg.declared ? declaredSetDir(opts.cacheRoot ?? cacheDir(), benchmark.prover.srcSha256, set) : pkgDir;
  try {
    const { m, tree, seed, seedHex, vectors, otherTree, defects } = readSetFiles(benchmark, set, dir);
    const pkg = reg.declared ? manifestReader(pkgDir) : m;
    const names = Object.keys(benchmark.sets).filter((s) => benchmark.sets[s]!.category === reg.category);
    let other: string;
    if (reg.declared) {
      // the package's tree must be the one the declared set was proved for
      if (pkg.read(PKG.tree) !== m.read(PKG.tree) || pkg.read(PKG.otherTree) !== m.read(PKG.otherTree)) throw new SchemaError(PKG.tree, 'of the declared set is not the package\'s');
      other = names[0] ?? set;
    } else {
      if (reg.vk !== `${benchmark.categories[reg.category]!.package}/${PKG.vk(set)}`) throw new SchemaError(`sets.${set}.vk`, 'is not the vk file of the package');
      other = names[(names.indexOf(set) + 1) % names.length]!;
    }
    const otherSet = other === set || !existsSync(join(pkgDir, PKG.vector(other, 0))) ? null
      : validateProvedVector(JSON.parse(pkg.read(PKG.vector(other, 0))), { benchmark, set: other, spec: deriveStatement(seed, 0), seedHex, root: tree.root }, PKG.vector(other, 0));
    return { set, dir, kind: reg.declared ? 'declared' : 'registered', manifestSha256: createHash('sha256').update(m.raw).digest('hex'), tree, vkPath: join(dir, PKG.vk(set)), vectors, otherTree, otherSet, defects };
  } catch (e) {
    throw infrastructure('benchmark', `${reg.declared ? 'declared set directory' : 'statement package'} ${dir}, set ${set}: ${(e as Error).message}`);
  }
}
/** `statements.json`: the public statements without proofs, for readers that have no prover. */
export function statementsJson(benchmark: Benchmark): string {
  const seed = publicSeed();
  return JSON.stringify({
    schema: 'stark-statements-v1', statement: PRIVATE_SPEND, seedDomain: PUBLIC_SEED_DOMAIN, seedHex: seed.toString('hex'), tree: 0,
    profiles: PROFILE_NAMES.map((name, i) => ({ profile: i, name, outputBytes: PROFILE_OUTPUT_BYTES[i] })),
    statements: deriveStatements(seed, benchmark.counts.public).map((s) => ({ index: s.index, note: s.note, zkSeed: s.zkSeed, profile: s.profile, ctx: ctxHash(s.outputs), outputs: s.outputs })),
  }, null, 1) + '\n';
}
