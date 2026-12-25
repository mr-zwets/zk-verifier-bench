// STARK leaderboard: shared types, the benchmark registry (stark/benchmark.json) and its schema checks.
// Rules: stark/RULES.md. Task list: stark/HARNESS-CHANGES.md (this file is part of task 4).
// Nothing here touches the Groth16 harness (src/harness).
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';

// ---------------------------------------------------------------------------------------------
// failures
// ---------------------------------------------------------------------------------------------

/** `candidate`: the entry is at fault. `infrastructure`: the harness or the machine is. */
export type FailClass = 'candidate' | 'infrastructure';
/** Where a run stopped. `entry`, `encoder` and `plan` come before the gates of RULES §6. */
export type FailGate = 'benchmark' | 'entry' | 'encoder' | 'plan' | 'accept' | 'chain' | 'reject' | 'standard' | 'opcost' | 'security';

export class StarkFailure extends Error {
  readonly failClass: FailClass;
  readonly gate: FailGate;
  constructor(failClass: FailClass, gate: FailGate, detail: string) {
    super(detail);
    this.name = 'StarkFailure';
    this.failClass = failClass;
    this.gate = gate;
  }
}
/** One thing a gate found wrong. A gate passes when it has no finding. */
export interface Finding {
  gate: FailGate;
  /** the run (vector name) the finding belongs to, if it belongs to one */
  run?: string;
  tx?: number;
  input?: number;
  detail: string;
  /**
   * G-standard and G-opcost only: who else enforces the rule that was broken. `vm`: the regime's VM
   * rejects the input for it. `verify`: libauth's whole-transaction relay check fails for it. G-accept
   * uses this to leave such a rejection to the gate that owns the cause. Absent: only this gate checks it.
   */
  enforcedBy?: 'vm' | 'verify';
}
export const candidate = (gate: FailGate, detail: string) => new StarkFailure('candidate', gate, detail);
export const infrastructure = (gate: FailGate, detail: string) => new StarkFailure('infrastructure', gate, detail);

/** A JSON document does not match its schema. The caller decides whose fault that is. */
export class SchemaError extends Error {
  constructor(path: string, message: string) {
    super(`${path}: ${message}`);
    this.name = 'SchemaError';
  }
}

// ---------------------------------------------------------------------------------------------
// small JSON checks (no schema library: the harness has two runtime dependencies and keeps it so)
// ---------------------------------------------------------------------------------------------

export type Json = null | boolean | number | string | Json[] | { [k: string]: Json };
type Obj = Record<string, unknown>;

export const isObj = (x: unknown): x is Obj => typeof x === 'object' && x !== null && !Array.isArray(x);

/** An object with exactly the allowed keys (unknown keys are refused: a typo must not pass silently). */
export function obj(x: unknown, path: string, required: readonly string[], optional: readonly string[] = []): Obj {
  if (!isObj(x)) throw new SchemaError(path, 'expected an object');
  for (const k of required) if (!(k in x)) throw new SchemaError(path, `missing "${k}"`);
  for (const k of Object.keys(x)) if (!required.includes(k) && !optional.includes(k)) throw new SchemaError(path, `unknown key "${k}"`);
  return x;
}
/** The entries of an object with free keys. */
export function record(x: unknown, path: string): [string, unknown][] {
  if (!isObj(x)) throw new SchemaError(path, 'expected an object');
  return Object.entries(x);
}
export function str(x: unknown, path: string): string {
  if (typeof x !== 'string') throw new SchemaError(path, 'expected a string');
  return x;
}
export function oneOf<T extends string>(x: unknown, path: string, values: readonly T[]): T {
  if (typeof x !== 'string' || !values.includes(x as T)) throw new SchemaError(path, `expected one of ${values.join(', ')}`);
  return x as T;
}
export function int(x: unknown, path: string, min = 0, max = Number.MAX_SAFE_INTEGER): number {
  if (typeof x !== 'number' || !Number.isSafeInteger(x) || x < min || x > max) throw new SchemaError(path, `expected an integer in [${min}, ${max}]`);
  return x;
}
export function bool(x: unknown, path: string): boolean {
  if (typeof x !== 'boolean') throw new SchemaError(path, 'expected true or false');
  return x;
}
export function arr(x: unknown, path: string): unknown[] {
  if (!Array.isArray(x)) throw new SchemaError(path, 'expected an array');
  return x;
}
/** Lowercase hex, an even number of digits. `bytes`: exact length. */
export function hexStr(x: unknown, path: string, bytes?: number): string {
  if (typeof x !== 'string' || !/^([0-9a-f]{2})*$/.test(x)) throw new SchemaError(path, 'expected lowercase hex');
  if (bytes !== undefined && x.length !== 2 * bytes) throw new SchemaError(path, `expected ${bytes} bytes of hex`);
  return x;
}
/** A non-negative integer as a decimal string without leading zeros, or as a JSON integer. */
export function uintBig(x: unknown, path: string, max?: bigint): bigint {
  let v: bigint;
  if (typeof x === 'number' && Number.isSafeInteger(x) && x >= 0) v = BigInt(x);
  else if (typeof x === 'string' && /^(0|[1-9][0-9]*)$/.test(x)) v = BigInt(x);
  else throw new SchemaError(path, 'expected a non-negative integer (JSON integer or decimal string)');
  if (max !== undefined && v > max) throw new SchemaError(path, `larger than ${max}`);
  return v;
}

/** A path below stark/: no absolute path, no `..`. */
export function relPath(x: unknown, path: string): string {
  const s = str(x, path);
  if (s === '' || s.startsWith('/') || s.split('/').some((part) => part === '' || part === '.' || part === '..')) throw new SchemaError(path, 'expected a relative path without "." or ".."');
  return s;
}

export const hexToBytes = (h: string): Uint8Array => Uint8Array.from(Buffer.from(h, 'hex'));
export const bytesToHex = (b: Uint8Array): string => Buffer.from(b).toString('hex');

// ---------------------------------------------------------------------------------------------
// benchmark.json
// ---------------------------------------------------------------------------------------------

export const TIERS = ['fixed-proof', 'open-system'] as const;
export type Tier = (typeof TIERS)[number];
export const VM_PROFILES = ['bch-2026', 'txv5'] as const;
/** Which VM pair of src/harness/vm.ts a regime is evaluated on. */
export type VmProfile = (typeof VM_PROFILES)[number];

export interface Category {
  statement: string;
  open: boolean;
  zeroKnowledgeRequired: boolean;
  publicValues: number | null;
  /** directory of the statement package (SPEC, tree, vk, public vectors), relative to stark/. Absent for a closed category. */
  package?: string;
}
export interface Regime {
  ranked: boolean;
  nodeCheckable: boolean;
  vm: VmProfile;
  /** standard unlocking bytecode limit per input */
  maxUnlockingBytes: number;
  maxUnlockingBytesIsAssumed: boolean;
  maxTransactionBytes: number;
  /** longest pay-to-script locking that relay policy accepts */
  maxP2sLockingBytes: number;
  /** op-cost budget of an input = (baseBytes + unlocking length) * perByte */
  opCost: { baseBytes: number; perByte: number };
  /** hash iteration limit of an input = floor((baseBytes + unlocking length) * per2Bytes / 2) */
  hashIterations: { baseBytes: number; per2Bytes: number };
  minFeeSatsPerByte: number;
}
export interface Floor {
  ranked: boolean;
  minDigestBytes: number;
}
export interface ParameterSet {
  category: string;
  floor: number;
  format: string;
  capHeight: number;
  /** path of the verifying-key file, relative to stark/. Empty for a declared set: its vk is generated
   * into the cache (declared.ts). */
  vk: string;
  /** a declared set (RULES §2.3): not in `sets`, parsed from its name against `declaredSets` */
  declared?: { family: string; values: Record<string, number> };
}
/** One parameter of a declared-set family: the name in the set name, the prover's field, its range. */
export interface DeclaredKey {
  key: string;
  /** field of the prover's `params` in the vk file */
  prover: string;
  default: number;
  min: number;
  max: number;
  /** the key is always written in the name (the Merkle cap: registered names carry it) */
  always: boolean;
}
export interface SetFamily {
  category: string;
  floor: number;
  format: string;
  /** in the order a canonical name writes them */
  keys: DeclaredKey[];
}
export interface CalculatorModule {
  /** path relative to stark/ */
  script: string;
  version: string;
  /** RULES §7: whether this calculator module has completed independent external review */
  reviewed: boolean;
}
export interface Benchmark {
  schema: 'stark-benchmark-v1';
  rulesVersion: string;
  categories: Record<string, Category>;
  tiers: Record<Tier, { needsSet: boolean; ownProver: boolean }>;
  regimes: Record<string, Regime>;
  floors: Record<string, Floor>;
  sets: Record<string, ParameterSet>;
  /** RULES §2.3: families whose sets an entry may declare by name, without a rules change */
  declaredSets: Record<string, SetFamily>;
  counts: { public: number; fresh: number; promotion: number };
  limits: {
    entryFiles: number;
    entryBytes: number;
    scorerThreads: number;
    scorerMemoryGb: number;
    scorerMinutes: number;
    proverMinutes: number;
    openPrsPerAccountPerBoard: number;
    encoder: { startupMs: number; perCallMs: number; memoryMb: number; outputBytes: number };
  };
  powCapBitsPerSite: number;
  /** the pinned prover of the fixed-proof tier; a binary is identified by `srcSha256` */
  prover: { crate: string; version: string; plonky3: string; srcSha256: string; repo: string; path: string; commit: string; referenceBinarySha256: string };
  /** the security calculator, path relative to stark/ */
  calc: { script: string; version: string };
  /** open-system calculator modules by name (e.g. "fri-deep", "whir-crs") */
  calculators: Record<string, CalculatorModule>;
  transaction: { version: number; locktime: number; sequenceNumber: number };
}

export function validateBenchmark(x: unknown): Benchmark {
  const p = 'benchmark.json';
  const top = obj(x, p, ['schema', 'rulesVersion', 'categories', 'tiers', 'regimes', 'floors', 'sets', 'counts', 'limits', 'powCapBitsPerSite', 'prover', 'calc', 'transaction'], ['note', 'setFamilies', 'declaredSets', 'calculators']);
  if (top.schema !== 'stark-benchmark-v1') throw new SchemaError(`${p}.schema`, 'expected "stark-benchmark-v1"');
  const rulesVersion = str(top.rulesVersion, `${p}.rulesVersion`);

  const categories: Record<string, Category> = {};
  for (const [k, v] of record(top.categories, `${p}.categories`)) {
    const q = `${p}.categories.${k}`;
    const c = obj(v, q, ['statement', 'open', 'zeroKnowledgeRequired', 'publicValues'], ['package']);
    categories[k] = { statement: str(c.statement, `${q}.statement`), open: bool(c.open, `${q}.open`), zeroKnowledgeRequired: bool(c.zeroKnowledgeRequired, `${q}.zeroKnowledgeRequired`),
      publicValues: c.publicValues === null ? null : int(c.publicValues, `${q}.publicValues`, 0, 1 << 16),
      ...(c.package !== undefined ? { package: relPath(c.package, `${q}.package`) } : {}) };
  }

  const tiersIn = obj(top.tiers, `${p}.tiers`, TIERS);
  const tiers = {} as Benchmark['tiers'];
  for (const t of TIERS) {
    const q = `${p}.tiers.${t}`;
    const o = obj(tiersIn[t], q, ['needsSet', 'ownProver']);
    tiers[t] = { needsSet: bool(o.needsSet, `${q}.needsSet`), ownProver: bool(o.ownProver, `${q}.ownProver`) };
  }

  const regimes: Record<string, Regime> = {};
  for (const [k, v] of record(top.regimes, `${p}.regimes`)) {
    const q = `${p}.regimes.${k}`;
    const r = obj(v, q, ['ranked', 'nodeCheckable', 'vm', 'maxUnlockingBytes', 'maxTransactionBytes', 'maxP2sLockingBytes', 'opCost', 'hashIterations', 'minFeeSatsPerByte'], ['maxUnlockingBytesIsAssumed']);
    const oc = obj(r.opCost, `${q}.opCost`, ['baseBytes', 'perByte']);
    const hi = obj(r.hashIterations, `${q}.hashIterations`, ['baseBytes', 'per2Bytes']);
    regimes[k] = {
      ranked: bool(r.ranked, `${q}.ranked`), nodeCheckable: bool(r.nodeCheckable, `${q}.nodeCheckable`), vm: oneOf(r.vm, `${q}.vm`, VM_PROFILES),
      maxUnlockingBytes: int(r.maxUnlockingBytes, `${q}.maxUnlockingBytes`, 1), maxUnlockingBytesIsAssumed: r.maxUnlockingBytesIsAssumed === undefined ? false : bool(r.maxUnlockingBytesIsAssumed, `${q}.maxUnlockingBytesIsAssumed`),
      maxTransactionBytes: int(r.maxTransactionBytes, `${q}.maxTransactionBytes`, 1), maxP2sLockingBytes: int(r.maxP2sLockingBytes, `${q}.maxP2sLockingBytes`, 1),
      opCost: { baseBytes: int(oc.baseBytes, `${q}.opCost.baseBytes`), perByte: int(oc.perByte, `${q}.opCost.perByte`, 1) },
      hashIterations: { baseBytes: int(hi.baseBytes, `${q}.hashIterations.baseBytes`), per2Bytes: int(hi.per2Bytes, `${q}.hashIterations.per2Bytes`, 1) },
      minFeeSatsPerByte: int(r.minFeeSatsPerByte, `${q}.minFeeSatsPerByte`),
    };
  }

  const floors: Record<string, Floor> = {};
  for (const [k, v] of record(top.floors, `${p}.floors`)) {
    const q = `${p}.floors.${k}`;
    if (!/^[1-9][0-9]*$/.test(k)) throw new SchemaError(q, 'a floor is a number of bits');
    const f = obj(v, q, ['ranked', 'minDigestBytes']);
    floors[k] = { ranked: bool(f.ranked, `${q}.ranked`), minDigestBytes: int(f.minDigestBytes, `${q}.minDigestBytes`, 1, 64) };
  }

  const sets: Record<string, ParameterSet> = {};
  for (const [k, v] of record(top.sets, `${p}.sets`)) {
    const q = `${p}.sets.${k}`;
    const s = obj(v, q, ['category', 'floor', 'format', 'capHeight', 'vk']);
    const set: ParameterSet = { category: str(s.category, `${q}.category`), floor: int(s.floor, `${q}.floor`, 1), format: str(s.format, `${q}.format`), capHeight: int(s.capHeight, `${q}.capHeight`, 0, 32), vk: str(s.vk, `${q}.vk`) };
    if (!(set.category in categories)) throw new SchemaError(`${q}.category`, `unknown category "${set.category}"`);
    if (!(String(set.floor) in floors)) throw new SchemaError(`${q}.floor`, `unknown floor ${set.floor}`);
    sets[k] = set;
  }

  const declaredSets: Record<string, SetFamily> = {};
  if (top.declaredSets !== undefined) {
    const ds = obj(top.declaredSets, `${p}.declaredSets`, ['families'], ['note']);
    for (const [k, v] of record(ds.families, `${p}.declaredSets.families`)) {
      const q = `${p}.declaredSets.families.${k}`;
      if (!/^[A-Za-z0-9]+$/.test(k)) throw new SchemaError(q, 'a family name is letters and digits');
      const f = obj(v, q, ['category', 'floor', 'format', 'keys'], ['note']);
      const keys = record(f.keys, `${q}.keys`).map(([key, kv]): DeclaredKey => {
        const kq = `${q}.keys.${key}`;
        if (!/^[a-z]+$/.test(key)) throw new SchemaError(kq, 'a key is lowercase letters');
        const o = obj(kv, kq, ['prover', 'default', 'min', 'max'], ['always', 'note']);
        const d: DeclaredKey = { key, prover: str(o.prover, `${kq}.prover`), default: int(o.default, `${kq}.default`), min: int(o.min, `${kq}.min`), max: int(o.max, `${kq}.max`), always: o.always === undefined ? false : bool(o.always, `${kq}.always`) };
        if (d.min > d.max || d.default < 0) throw new SchemaError(kq, 'min is above max');
        return d;
      });
      const fam: SetFamily = { category: str(f.category, `${q}.category`), floor: int(f.floor, `${q}.floor`, 1), format: str(f.format, `${q}.format`), keys };
      if (!(fam.category in categories)) throw new SchemaError(`${q}.category`, `unknown category "${fam.category}"`);
      if (!(String(fam.floor) in floors)) throw new SchemaError(`${q}.floor`, `unknown floor ${fam.floor}`);
      declaredSets[k] = fam;
    }
  }

  const c = obj(top.counts, `${p}.counts`, ['public', 'fresh', 'promotion']);
  const l = obj(top.limits, `${p}.limits`, ['entryFiles', 'entryBytes', 'scorerThreads', 'scorerMemoryGb', 'scorerMinutes', 'proverMinutes', 'openPrsPerAccountPerBoard', 'encoder']);
  const e = obj(l.encoder, `${p}.limits.encoder`, ['startupMs', 'perCallMs', 'memoryMb', 'outputBytes'], ['note']);
  const t = obj(top.transaction, `${p}.transaction`, ['version', 'locktime', 'sequenceNumber'], ['note']);
  const pr = obj(top.prover, `${p}.prover`, ['crate', 'version', 'plonky3', 'srcSha256', 'repo', 'path', 'commit', 'referenceBinarySha256'], ['note']);
  const ca = obj(top.calc, `${p}.calc`, ['script', 'version'], ['note']);
  const calc = { script: relPath(ca.script, `${p}.calc.script`), version: str(ca.version, `${p}.calc.version`) };
  const calculators: Record<string, CalculatorModule> = {
    'fri-deep': { script: calc.script, version: calc.version, reviewed: true },
  };
  if (top.calculators !== undefined) {
    for (const [k, v] of record(top.calculators, `${p}.calculators`)) {
      const q = `${p}.calculators.${k}`;
      const o = obj(v, q, ['script', 'version', 'reviewed'], ['note']);
      calculators[k] = { script: relPath(o.script, `${q}.script`), version: str(o.version, `${q}.version`), reviewed: bool(o.reviewed, `${q}.reviewed`) };
    }
  }
  return {
    schema: 'stark-benchmark-v1', rulesVersion, categories, tiers, regimes, floors, sets, declaredSets,
    counts: { public: int(c.public, `${p}.counts.public`, 1), fresh: int(c.fresh, `${p}.counts.fresh`), promotion: int(c.promotion, `${p}.counts.promotion`) },
    limits: {
      entryFiles: int(l.entryFiles, `${p}.limits.entryFiles`, 1), entryBytes: int(l.entryBytes, `${p}.limits.entryBytes`, 1),
      scorerThreads: int(l.scorerThreads, `${p}.limits.scorerThreads`, 1), scorerMemoryGb: int(l.scorerMemoryGb, `${p}.limits.scorerMemoryGb`, 1),
      scorerMinutes: int(l.scorerMinutes, `${p}.limits.scorerMinutes`, 1), proverMinutes: int(l.proverMinutes, `${p}.limits.proverMinutes`, 1),
      openPrsPerAccountPerBoard: int(l.openPrsPerAccountPerBoard, `${p}.limits.openPrsPerAccountPerBoard`, 1),
      encoder: { startupMs: int(e.startupMs, `${p}.limits.encoder.startupMs`, 1), perCallMs: int(e.perCallMs, `${p}.limits.encoder.perCallMs`, 1), memoryMb: int(e.memoryMb, `${p}.limits.encoder.memoryMb`, 16), outputBytes: int(e.outputBytes, `${p}.limits.encoder.outputBytes`, 1) },
    },
    powCapBitsPerSite: int(top.powCapBitsPerSite, `${p}.powCapBitsPerSite`, 0, 64),
    prover: {
      crate: str(pr.crate, `${p}.prover.crate`), version: str(pr.version, `${p}.prover.version`), plonky3: hexStr(pr.plonky3, `${p}.prover.plonky3`, 20),
      srcSha256: hexStr(pr.srcSha256, `${p}.prover.srcSha256`, 32), repo: str(pr.repo, `${p}.prover.repo`), path: str(pr.path, `${p}.prover.path`),
      commit: str(pr.commit, `${p}.prover.commit`), referenceBinarySha256: hexStr(pr.referenceBinarySha256, `${p}.prover.referenceBinarySha256`, 32),
    },
    calc,
    calculators,
    transaction: { version: int(t.version, `${p}.transaction.version`, 1, 2), locktime: int(t.locktime, `${p}.transaction.locktime`, 0, 0xffffffff), sequenceNumber: int(t.sequenceNumber, `${p}.transaction.sequenceNumber`, 0, 0xffffffff) },
  };
}

export const BENCHMARK_PATH = fileURLToPath(new URL('../../stark/benchmark.json', import.meta.url));
/** The stark/ directory of this checkout: paths in benchmark.json are relative to it. */
export const STARK_DIR = fileURLToPath(new URL('../../stark/', import.meta.url));

/** Read and check stark/benchmark.json. A broken registry is the harness's fault. */
export function loadBenchmark(path: string = BENCHMARK_PATH): Benchmark {
  try {
    return validateBenchmark(JSON.parse(readFileSync(path, 'utf8')));
  } catch (e) {
    throw infrastructure('benchmark', `${path}: ${(e as Error).message}`);
  }
}

// ---------------------------------------------------------------------------------------------
// boards and sets
// ---------------------------------------------------------------------------------------------

export interface Board {
  /** `<category>.<tier>.<regime>.<floor>`, also the directory name under stark/submission/ */
  id: string;
  category: string;
  tier: Tier;
  regime: string;
  floor: number;
  /** only a ranked regime with a ranked floor is ranked (RULES §1) */
  ranked: boolean;
}

/** Parse a board id against the registry. Unknown parts and closed categories are refused. */
export function parseBoard(b: Benchmark, id: unknown, path = 'board'): Board {
  const s = str(id, path);
  const parts = s.split('.');
  if (parts.length !== 4) throw new SchemaError(path, `"${s}" is not <category>.<tier>.<regime>.<floor>`);
  const [category, tier, regime, floor] = parts as [string, string, string, string];
  if (!Object.hasOwn(b.categories, category)) throw new SchemaError(path, `unknown category "${category}"`);
  if (!(TIERS as readonly string[]).includes(tier)) throw new SchemaError(path, `unknown tier "${tier}"`);
  if (!Object.hasOwn(b.regimes, regime)) throw new SchemaError(path, `unknown regime "${regime}"`);
  if (!Object.hasOwn(b.floors, floor)) throw new SchemaError(path, `unknown floor "${floor}"`);
  if (!b.categories[category]!.open) throw new SchemaError(path, `category "${category}" is closed (RULES §2.2)`);
  return { id: s, category, tier: tier as Tier, regime, floor: Number(floor), ranked: b.regimes[regime]!.ranked && b.floors[floor]!.ranked };
}

/** The parameter set an entry names. Fixed-proof boards need one that is registered for the board's
 * category and floor; open-system entries name none (`null`). */
export function resolveSet(b: Benchmark, board: Board, set: unknown, path = 'set'): { name: string; set: ParameterSet } | null {
  if (!b.tiers[board.tier].needsSet) {
    if (set !== null && set !== undefined) throw new SchemaError(path, `a ${board.tier} entry names no parameter set`);
    return null;
  }
  const name = str(set, path);
  const ps = Object.hasOwn(b.sets, name) ? b.sets[name]! : parseDeclaredSet(b, name, path);
  if (ps.category !== board.category) throw new SchemaError(path, `set "${name}" is for category "${ps.category}", not "${board.category}"`);
  if (ps.floor !== board.floor) throw new SchemaError(path, `set "${name}" is for the ${ps.floor}-bit floor, not ${board.floor}`);
  return { name, set: ps };
}

/**
 * A declared set (RULES §2.3): `<family>+cap=<c>[+<key>=<n>]...`, keys in the family's order, each
 * written only when it differs from the family's default (the cap always). One set has one name: any
 * other spelling is refused with the canonical one in the message. Values outside the family's range
 * are refused here; whether the set reaches the floor is the calculator's question (G-security).
 */
export function parseDeclaredSet(b: Benchmark, name: string, path = 'set'): ParameterSet {
  const [family, ...parts] = name.split('+');
  const fam = family !== undefined && Object.hasOwn(b.declaredSets, family) ? b.declaredSets[family]! : undefined;
  if (!fam) throw new SchemaError(path, `unknown parameter set "${name}": neither registered (${Object.keys(b.sets).join(', ')}) nor of a declared-set family (${Object.keys(b.declaredSets).join(', ') || 'none'})`);
  const values: Record<string, number> = {};
  for (const part of parts) {
    const m = /^([a-z]+)=(0|[1-9][0-9]{0,3})$/.exec(part);
    if (!m) throw new SchemaError(path, `"${part}" in "${name}" is not <key>=<number>`);
    const key = fam.keys.find((k) => k.key === m[1]);
    if (!key) throw new SchemaError(path, `"${m[1]}" is not a parameter of family ${family} (${fam.keys.map((k) => k.key).join(', ')})`);
    if (m[1]! in values) throw new SchemaError(path, `"${m[1]}" is given twice in "${name}"`);
    const v = Number(m[2]);
    if (v < key.min || v > key.max) throw new SchemaError(path, `${m[1]}=${v} is outside ${key.min} … ${key.max}, the range of family ${family} (RULES §2.3)`);
    values[m[1]!] = v;
  }
  const full: Record<string, number> = {};
  for (const k of fam.keys) full[k.key] = values[k.key] ?? k.default;
  const canonical = [family, ...fam.keys.filter((k) => k.always || full[k.key] !== k.default).map((k) => `${k.key}=${full[k.key]}`)].join('+');
  if (canonical !== name) throw new SchemaError(path, `"${name}" is not the canonical name of this set; write "${canonical}" (keys in the order ${fam.keys.map((k) => k.key).join(', ')}, a key only when it differs from the default, the cap always)`);
  return { category: fam.category, floor: fam.floor, format: fam.format, capHeight: full.cap ?? 0, vk: '', declared: { family: family!, values: full } };
}

/** The parameter set of a name: registered, or declared and valid. Throws SchemaError otherwise. */
export function setInfo(b: Benchmark, name: string): ParameterSet {
  return Object.hasOwn(b.sets, name) ? b.sets[name]! : parseDeclaredSet(b, name);
}

/** Op-cost budget of one input. */
export const opCostBudget = (r: Regime, unlockingBytes: number): number => (r.opCost.baseBytes + unlockingBytes) * r.opCost.perByte;
/** Hash iteration limit of one input (standard relay figure). */
export const hashIterationLimit = (r: Regime, unlockingBytes: number): number => Math.floor(((r.hashIterations.baseBytes + unlockingBytes) * r.hashIterations.per2Bytes) / 2);

// ---------------------------------------------------------------------------------------------
// outputs and tokens (JSON form, shared by plans, vectors and the encoder interface)
// ---------------------------------------------------------------------------------------------

export const CAPABILITIES = ['none', 'mutable', 'minting'] as const;
export type Capability = (typeof CAPABILITIES)[number];

/** A CashToken prefix in JSON. `category` is 32 bytes of hex in the order a transaction id is written
 * (libauth's order; Script sees the reverse). A token with `capability` carries an NFT. */
export interface TokenJson {
  category: string;
  capability?: Capability;
  commitment?: string;
  amount?: string;
}
export interface OutputJson {
  lockingBytecode: string;
  valueSatoshis: string;
  token?: TokenJson;
}

const MAX_MONEY = 2_100_000_000_000_000n;
const MAX_TOKEN_AMOUNT = 9223372036854775807n;

export function tokenJson(x: unknown, path: string): TokenJson {
  const t = obj(x, path, ['category'], ['capability', 'commitment', 'amount']);
  const out: TokenJson = { category: hexStr(t.category, `${path}.category`, 32) };
  if (t.capability !== undefined) out.capability = oneOf(t.capability, `${path}.capability`, CAPABILITIES);
  if (t.commitment !== undefined) {
    out.commitment = hexStr(t.commitment, `${path}.commitment`);
    if (out.capability === undefined && out.commitment !== '') throw new SchemaError(`${path}.commitment`, 'a commitment needs a capability (an NFT)');
  }
  const amount = t.amount === undefined ? 0n : uintBig(t.amount, `${path}.amount`, MAX_TOKEN_AMOUNT);
  if (amount > 0n) out.amount = amount.toString();
  if (out.capability === undefined && amount === 0n) throw new SchemaError(path, 'a token needs an NFT capability or a positive amount');
  return out;
}
export function outputJson(x: unknown, path: string): OutputJson {
  const o = obj(x, path, ['lockingBytecode', 'valueSatoshis'], ['token']);
  const out: OutputJson = { lockingBytecode: hexStr(o.lockingBytecode, `${path}.lockingBytecode`), valueSatoshis: uintBig(o.valueSatoshis, `${path}.valueSatoshis`, MAX_MONEY).toString() };
  if (o.token !== undefined) out.token = tokenJson(o.token, `${path}.token`);
  return out;
}

// ---------------------------------------------------------------------------------------------
// plan.json and claims.json (RULES §3)
// ---------------------------------------------------------------------------------------------

export const WRAPS = ['p2s', 'p2sh32'] as const;
export type Wrap = (typeof WRAPS)[number];

export interface PlanCode {
  name: string;
  /** path inside the entry directory, `code/<name>.hex` */
  file: string;
  /** SHA-256 of the script bytes (the decoded hex), 64 hex digits */
  sha256: string;
}
export interface PlanFunding {
  code: string;
  wrap: Wrap;
  valueSats: bigint;
  token?: TokenJson;
  /**
   * This funding output carries the token that the statement's outputs pay out, when they pay one
   * (stark/DEVIATIONS.md §14). The harness adds it per run. At most one funding output is marked. It
   * declares no token of its own and is spent by the verdict transaction.
   */
  statementTokens?: true;
}
/** An input's source: funding output `index`, or output `vout` of plan transaction `tx`. */
export type PlanSource = { kind: 'funding'; index: number } | { kind: 'tx'; tx: number; vout: number };
export interface PlanTx {
  inputs: PlanSource[];
  verdict: boolean;
}
export interface StarkPlan {
  schema: 'stark-plan-v1';
  id: string;
  board: Board;
  /** `null` for open-system entries */
  set: string | null;
  licence: 'MIT';
  code: PlanCode[];
  funding: PlanFunding[];
  txs: PlanTx[];
}

export const ZK_CLAIMS = ['yes', 'no', 'not at this pin'] as const;
/** Validated open-system declaration in claims.json (`openSystem` or `system`, RULES §3 & §7). */
export interface OpenSystemDecl {
  /** calculator module name (e.g. "whir-crs", "fri-deep", or another module name) */
  calculator: string;
  /** optional proof format identifier (defaults to entry id / prover response format) */
  proofFormat?: string;
  /** base field name (e.g. "goldilocks", "koalabear", "babybear", "m31") */
  field?: string;
  /** digest bytes (default 32) */
  digestBytes?: number;
  /** calculator-specific parameter object */
  params: Record<string, Json>;
  /** theorem citation per round */
  theorems: Record<string, string>;
  /** Fiat-Shamir transcript order */
  transcriptOrder: string[];
}
export interface StarkClaims {
  schema: 'stark-claims-v1';
  zeroKnowledge: (typeof ZK_CLAIMS)[number];
  /** pushes the entry declares unchecked (RULES §6 G-reject), each with a reason */
  malleablePushes: { tx: number; input: number; push: number; reason: string }[];
  deploymentPremises: string[];
  /** every AI model that wrote or changed the entry, or the entry it is based on; [] when none did (RULES §3, §8) */
  models?: string[];
  /** one concrete thing for someone else to try next (RULES §3) */
  nextStep?: string;
  /** a reviewed entry this one is a change of, and the files that differ (RULES §8) */
  baseline?: { id: string; changedFiles: string[] };
  /** open-system declarations (`claims.json` `openSystem` or legacy `system`) */
  openSystem?: OpenSystemDecl;
  /** raw `system` key kept for backwards compatibility when present */
  system?: Json;
}

// ---------------------------------------------------------------------------------------------
// vectors (HARNESS-CHANGES §B) and the encoder interface
// ---------------------------------------------------------------------------------------------

export const SECTION_UNITS = ['lane', 'ext', 'digest', 'pow', 'count', 'bytes'] as const;
export interface VectorSection {
  name: string;
  at: number;
  len: number;
  unit: (typeof SECTION_UNITS)[number];
}
export interface StarkVector {
  schema: 'stark-vector-v1';
  statement: string;
  set: string;
  index: number;
  format: string;
  prover: Json;
  gen: Json;
  /** decimal strings, each below 2^64 */
  publicValues: string[];
  outputs: OutputJson[];
  /** SHA-256 of the outputs' CTX serialization, 64 hex digits */
  ctx: string;
  proofHex: string;
  proofSha256: string;
  sections: VectorSection[];
}

/** What the harness hands to `encode` (JSON form; the sandbox turns hex and decimals into
 * Uint8Array and bigint before the call). */
export interface EncodeRequest {
  proofHex: string;
  publicValues: string[];
  outputs: OutputJson[];
}
/** What `encode` returns, per plan transaction in plan order: the complete unlocking bytecode of every
 * input, and the outputs of a transaction that is not the verdict. */
export interface EncodeResponse {
  txs: { unlockings: string[]; outputs?: OutputJson[] }[];
}

export function validateEncodeResponse(x: unknown, path = 'encode()'): EncodeResponse {
  const top = obj(x, path, ['txs']);
  return {
    txs: arr(top.txs, `${path}.txs`).map((t, i) => {
      const q = `${path}.txs[${i}]`;
      const o = obj(t, q, ['unlockings'], ['outputs']);
      const tx: EncodeResponse['txs'][number] = { unlockings: arr(o.unlockings, `${q}.unlockings`).map((u, j) => hexStr(u, `${q}.unlockings[${j}]`)) };
      if (o.outputs !== undefined) tx.outputs = arr(o.outputs, `${q}.outputs`).map((u, j) => outputJson(u, `${q}.outputs[${j}]`));
      return tx;
    }),
  };
}
