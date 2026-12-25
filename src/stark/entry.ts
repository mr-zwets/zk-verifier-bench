// Entry loader (HARNESS-CHANGES task 5, first half): read and check an entry directory (RULES §3)
// without running any of its code. Everything wrong with the directory is a `candidate` failure at
// gate `entry`. The loader checks structure only. Limits that the rules place in a gate (unlocking and
// transaction size, P2SH20, fee) are left to the gates, so that each fails where the rules say.
import { createHash } from 'node:crypto';
import { lstatSync, readdirSync, readFileSync, realpathSync } from 'node:fs';
import { basename, dirname, join } from 'node:path';
import {
  arr, candidate, hexStr, infrastructure, int, isObj, obj, oneOf, parseBoard, record, resolveSet, SchemaError, str, tokenJson, uintBig, WRAPS, ZK_CLAIMS,
  type Benchmark, type Json, type OpenSystemDecl, type PlanCode, type PlanFunding, type PlanSource, type PlanTx, type StarkClaims, type StarkPlan,
} from './types.js';

export interface EntryFile {
  /** path relative to the entry directory, with `/` */
  path: string;
  bytes: number;
}
export interface LoadedEntry {
  /** real path of the entry directory */
  dir: string;
  plan: StarkPlan;
  claims: StarkClaims;
  /** script bytes of every declared code item, by name */
  code: Map<string, Uint8Array>;
  /** the declared code hashes, sorted (input of the fresh-statement seed, RULES §2.1) */
  codeHashes: string[];
  /** open-system only: deterministic prover kind (`prover/prover.wasm` or `prover/prover.mjs`) */
  proverKind?: 'wasm' | 'js';
  /** open-system only: sorted SHA-256 hashes of every file under `prover/` (absent for fixed-proof) */
  proverHashes?: string[];
  /** SHA-256 of plan.json as stored */
  planSha256: string;
  files: EntryFile[];
  totalBytes: number;
}
export interface LoadOptions {
  /** require `<...>/<board id>/<entry id>/` (RULES §3). Default true. Fixtures turn it off. */
  requireBoardDir?: boolean;
}

const sha256Hex = (b: Uint8Array) => createHash('sha256').update(b).digest('hex');
const NAME = /^[A-Za-z0-9._+=@-]+$/;
const ID = /^[a-z0-9][a-z0-9-]{0,63}$/;
const CODE_NAME = /^[A-Za-z0-9_-]{1,32}$/;
const MAX_MONEY = 2_100_000_000_000_000n;

/** Every file of the directory. Refuses symlinks, special files and odd names; stops at the limits. */
function walk(root: string, maxFiles: number, maxBytes: number): { files: EntryFile[]; totalBytes: number } {
  const files: EntryFile[] = [];
  let totalBytes = 0;
  let ownFiles = 0;
  let ownBytes = 0;
  const visit = (rel: string) => {
    for (const name of readdirSync(join(root, rel)).sort()) {
      const path = rel ? `${rel}/${name}` : name;
      if (!NAME.test(name)) throw candidate('entry', `file name "${path}": only letters, digits and . _ + = @ - are allowed`);
      // triage refuses these from git objects (triage.ts); the loader says so before a contributor opens a PR
      if (name.startsWith('.')) throw candidate('entry', `"${path}": a hidden file or directory (a name that starts with a dot) is not part of an entry (RULES §3)`);
      const st = lstatSync(join(root, path));
      if (st.isSymbolicLink()) throw candidate('entry', `"${path}" is a symlink (RULES §3: no symlinks)`);
      if (st.isDirectory()) { visit(path); continue; }
      if (!st.isFile()) throw candidate('entry', `"${path}" is not a regular file`);
      if (st.nlink > 1) throw candidate('entry', `"${path}" is a hard link to another file`);
      files.push({ path, bytes: st.size });
      totalBytes += st.size;
      // the limits are on the entry's own files: a result file that a maintainer run wrote must not
      // make a scored entry of exactly 64 files unloadable. A result file is itself at most 8 MB.
      if (RESULT_FILES.has(path)) {
        if (st.size > maxBytes) throw candidate('entry', `${path}: more than ${maxBytes} bytes`);
        continue;
      }
      ownFiles += 1;
      ownBytes += st.size;
      if (ownFiles > maxFiles) throw candidate('entry', `more than ${maxFiles} files (RULES §3)`);
      if (ownBytes > maxBytes) throw candidate('entry', `more than ${maxBytes} bytes (RULES §3)`);
    }
  };
  visit('');
  return { files, totalBytes };
}

function parseSource(x: unknown, path: string): PlanSource {
  const o = obj(x, path, ['from']);
  const s = str(o.from, `${path}.from`);
  let m = /^funding:(0|[1-9][0-9]{0,5})$/.exec(s);
  if (m) return { kind: 'funding', index: Number(m[1]) };
  m = /^tx:(0|[1-9][0-9]{0,5}):(0|[1-9][0-9]{0,5})$/.exec(s);
  if (m) return { kind: 'tx', tx: Number(m[1]), vout: Number(m[2]) };
  throw new SchemaError(`${path}.from`, `"${s}" is not "funding:<i>" or "tx:<k>:<vout>"`);
}

/** plan.json against the schema and the registry. Throws SchemaError. */
export function validatePlan(x: unknown, benchmark: Benchmark): StarkPlan {
  const p = 'plan.json';
  const top = obj(x, p, ['schema', 'id', 'board', 'licence', 'code', 'funding', 'txs'], ['set']);
  if (top.schema !== 'stark-plan-v1') throw new SchemaError(`${p}.schema`, 'expected "stark-plan-v1"');
  const id = str(top.id, `${p}.id`);
  if (!ID.test(id)) throw new SchemaError(`${p}.id`, 'expected 1 to 64 of a-z, 0-9 and -, not starting with -');
  const board = parseBoard(benchmark, top.board, `${p}.board`);
  const set = resolveSet(benchmark, board, top.set, `${p}.set`);
  if (top.licence !== 'MIT') throw new SchemaError(`${p}.licence`, 'expected "MIT" (RULES §9)');

  const code: PlanCode[] = arr(top.code, `${p}.code`).map((c, i) => {
    const q = `${p}.code[${i}]`;
    const o = obj(c, q, ['name', 'file', 'sha256']);
    const name = str(o.name, `${q}.name`);
    if (!CODE_NAME.test(name)) throw new SchemaError(`${q}.name`, 'expected 1 to 32 of A-Z, a-z, 0-9, _ and -');
    const file = str(o.file, `${q}.file`);
    if (!/^code\/[A-Za-z0-9._+=@-]+\.hex$/.test(file)) throw new SchemaError(`${q}.file`, 'expected "code/<name>.hex"');
    return { name, file, sha256: hexStr(o.sha256, `${q}.sha256`, 32) };
  });
  if (code.length === 0) throw new SchemaError(`${p}.code`, 'no code item');
  for (const key of ['name', 'file'] as const) {
    const seen = new Set<string>();
    for (const c of code) {
      if (seen.has(c[key])) throw new SchemaError(`${p}.code`, `${key} "${c[key]}" is declared twice`);
      seen.add(c[key]);
    }
  }
  const names = new Set(code.map((c) => c.name));

  const funding: PlanFunding[] = arr(top.funding, `${p}.funding`).map((f, i) => {
    const q = `${p}.funding[${i}]`;
    const o = obj(f, q, ['code', 'wrap', 'valueSats'], ['token', 'statementTokens']);
    const c = str(o.code, `${q}.code`);
    if (!names.has(c)) throw new SchemaError(`${q}.code`, `"${c}" is not a declared code item`);
    const out: PlanFunding = { code: c, wrap: oneOf(o.wrap, `${q}.wrap`, WRAPS), valueSats: uintBig(o.valueSats, `${q}.valueSats`, MAX_MONEY) };
    if (o.token !== undefined) out.token = tokenJson(o.token, `${q}.token`);
    if (o.statementTokens !== undefined) {
      if (o.statementTokens !== true) throw new SchemaError(`${q}.statementTokens`, 'expected true, or no key');
      if (out.token) throw new SchemaError(`${q}.statementTokens`, 'the output that carries the statement\'s token declares no token of its own');
      out.statementTokens = true;
    }
    return out;
  });
  if (funding.length === 0) throw new SchemaError(`${p}.funding`, 'no funding output');
  if (funding.filter((f) => f.statementTokens).length > 1) throw new SchemaError(`${p}.funding`, 'at most one funding output carries the statement\'s token');

  const txs: PlanTx[] = arr(top.txs, `${p}.txs`).map((t, k) => {
    const q = `${p}.txs[${k}]`;
    const o = obj(t, q, ['inputs'], ['verdict']);
    if (o.verdict !== undefined && o.verdict !== true) throw new SchemaError(`${q}.verdict`, 'expected true, or no key');
    const inputs = arr(o.inputs, `${q}.inputs`).map((s, i) => parseSource(s, `${q}.inputs[${i}]`));
    if (inputs.length === 0) throw new SchemaError(`${q}.inputs`, 'a transaction needs an input');
    return { inputs, verdict: o.verdict === true };
  });
  if (txs.length === 0) throw new SchemaError(`${p}.txs`, 'no transaction');
  if (txs.filter((t) => t.verdict).length !== 1) throw new SchemaError(`${p}.txs`, 'exactly one transaction is the verdict (RULES §3)');
  if (!txs[txs.length - 1]!.verdict) throw new SchemaError(`${p}.txs`, 'the verdict transaction must be the last one (stark/DEVIATIONS.md)');

  // the graph: every input spends a funding output or an output of an earlier transaction, once
  const spent = new Set<string>();
  txs.forEach((t, k) => t.inputs.forEach((s, i) => {
    const q = `${p}.txs[${k}].inputs[${i}]`;
    if (s.kind === 'funding' && s.index >= funding.length) throw new SchemaError(q, `funding output ${s.index} is not declared`);
    if (s.kind === 'tx' && s.tx >= k) throw new SchemaError(q, `transaction ${s.tx} is not earlier than transaction ${k}`);
    const key = s.kind === 'funding' ? `funding:${s.index}` : `tx:${s.tx}:${s.vout}`;
    if (spent.has(key)) throw new SchemaError(q, `"${key}" is spent twice`);
    spent.add(key);
  }));
  funding.forEach((f, i) => {
    if (!spent.has(`funding:${i}`)) throw new SchemaError(`${p}.funding[${i}]`, 'declared but not spent by any transaction');
    // the token leaves in the verdict transaction's outputs, so it must enter that transaction
    if (f.statementTokens && !txs[txs.length - 1]!.inputs.some((s) => s.kind === 'funding' && s.index === i)) throw new SchemaError(`${p}.funding[${i}].statementTokens`, 'must be spent by the verdict transaction');
  });

  return { schema: 'stark-plan-v1', id, board, set: set?.name ?? null, licence: 'MIT', code, funding, txs };
}

/** Open-system block in claims.json (`openSystem` or `system`, RULES §3 & §7). Throws SchemaError. */
export function validateOpenSystem(x: unknown, path: string): OpenSystemDecl {
  const top = obj(
    x,
    path,
    ['calculator', 'theorems', 'transcriptOrder'],
    ['schema', 'params', 'name', 'proofFormat', 'field', 'extensionDegree', 'hash', 'digestBytes', 'whir', 'outerAir', 'zk', 'fri', 'tables'],
  );
  const calculator = str(top.calculator, `${path}.calculator`).trim();
  if (calculator.length === 0) throw new SchemaError(`${path}.calculator`, 'must be a non-empty calculator name');

  const theorems: Record<string, string> = {};
  for (const [k, v] of record(top.theorems, `${path}.theorems`)) {
    const val = str(v, `${path}.theorems.${k}`).trim();
    if (val.length === 0) throw new SchemaError(`${path}.theorems.${k}`, 'theorem citation must be non-empty');
    theorems[k] = val;
  }
  if (Object.keys(theorems).length === 0) throw new SchemaError(`${path}.theorems`, 'must name at least one round theorem');

  const transcriptOrder = arr(top.transcriptOrder, `${path}.transcriptOrder`).map((s, i) => {
    const v = str(s, `${path}.transcriptOrder[${i}]`).trim();
    if (v.length === 0) throw new SchemaError(`${path}.transcriptOrder[${i}]`, 'transcript step must be non-empty');
    return v;
  });
  if (transcriptOrder.length === 0) throw new SchemaError(`${path}.transcriptOrder`, 'must list at least one transcript step');

  let params: Record<string, Json>;
  if (top.params !== undefined) {
    if (!isObj(top.params)) throw new SchemaError(`${path}.params`, 'expected an object');
    params = top.params as Record<string, Json>;
  } else {
    // Allow flat OPEN-SYSTEM-WHIR.md layout (`whir`, `outerAir`, `field`, `extensionDegree`, ...)
    const flat: Record<string, Json> = {};
    for (const k of ['name', 'proofFormat', 'field', 'extensionDegree', 'hash', 'digestBytes', 'whir', 'outerAir', 'zk', 'fri', 'tables'] as const) {
      if (top[k] !== undefined) flat[k] = top[k] as Json;
    }
    if (Object.keys(flat).length === 0) throw new SchemaError(`${path}.params`, 'missing "params" object');
    params = flat;
  }

  const proofFormat = top.proofFormat !== undefined ? str(top.proofFormat, `${path}.proofFormat`) : typeof params.proofFormat === 'string' ? params.proofFormat : undefined;
  const field = top.field !== undefined ? str(top.field, `${path}.field`) : typeof params.field === 'string' ? params.field : undefined;
  const digestBytes = top.digestBytes !== undefined ? int(top.digestBytes, `${path}.digestBytes`, 1, 64) : typeof params.digestBytes === 'number' ? int(params.digestBytes, `${path}.params.digestBytes`, 1, 64) : undefined;

  return {
    calculator,
    ...(proofFormat !== undefined ? { proofFormat } : {}),
    ...(field !== undefined ? { field } : {}),
    ...(digestBytes !== undefined ? { digestBytes } : {}),
    params,
    theorems,
    transcriptOrder,
  };
}

/** A list of AI model names, for example ["Claude Opus 5.6"]. Empty means that no AI model worked on the entry. */
export function validateModels(x: unknown, path: string): string[] {
  const models = arr(x, path).map((m, i) => {
    const name = str(m, `${path}[${i}]`).trim();
    if (name.length === 0 || name.length > 60) throw new SchemaError(`${path}[${i}]`, 'expected a model name of 1 to 60 characters');
    return name;
  });
  if (new Set(models).size !== models.length) throw new SchemaError(path, 'names a model twice');
  return models;
}

/** claims.json. RULES §3 names its content; the field names are fixed here (stark/DEVIATIONS.md). */
export function validateClaims(x: unknown): StarkClaims {
  const p = 'claims.json';
  const top = obj(x, p, ['schema', 'zeroKnowledge', 'malleablePushes', 'deploymentPremises'], ['models', 'nextStep', 'baseline', 'system', 'openSystem']);
  if (top.schema !== 'stark-claims-v1') throw new SchemaError(`${p}.schema`, 'expected "stark-claims-v1"');
  const claims: StarkClaims = {
    schema: 'stark-claims-v1',
    zeroKnowledge: oneOf(top.zeroKnowledge, `${p}.zeroKnowledge`, ZK_CLAIMS),
    malleablePushes: arr(top.malleablePushes, `${p}.malleablePushes`).map((m, i) => {
      const q = `${p}.malleablePushes[${i}]`;
      const o = obj(m, q, ['tx', 'input', 'push', 'reason']);
      const reason = str(o.reason, `${q}.reason`);
      if (reason.trim().length === 0) throw new SchemaError(`${q}.reason`, 'a malleable push needs a reason (RULES §6)');
      return { tx: int(o.tx, `${q}.tx`), input: int(o.input, `${q}.input`), push: int(o.push, `${q}.push`), reason };
    }),
    deploymentPremises: arr(top.deploymentPremises, `${p}.deploymentPremises`).map((s, i) => str(s, `${p}.deploymentPremises[${i}]`)),
  };
  if (top.models !== undefined) claims.models = validateModels(top.models, `${p}.models`);
  if (top.nextStep !== undefined) {
    claims.nextStep = str(top.nextStep, `${p}.nextStep`).trim();
    if (claims.nextStep.length === 0) throw new SchemaError(`${p}.nextStep`, 'name one concrete thing to try next');
  }
  if (top.baseline !== undefined) {
    const o = obj(top.baseline, `${p}.baseline`, ['id', 'changedFiles']);
    claims.baseline = { id: str(o.id, `${p}.baseline.id`), changedFiles: arr(o.changedFiles, `${p}.baseline.changedFiles`).map((s, i) => str(s, `${p}.baseline.changedFiles[${i}]`)) };
  }
  if (top.openSystem !== undefined && top.system !== undefined) {
    throw new SchemaError(p, 'supply either "openSystem" or "system", not both');
  }
  if (top.openSystem !== undefined) {
    claims.openSystem = validateOpenSystem(top.openSystem, `${p}.openSystem`);
  }
  if (top.system !== undefined) {
    claims.system = top.system as Json;
    claims.openSystem = validateOpenSystem(top.system, `${p}.system`);
  }
  return claims;
}

/** Files the scorer (score.json, fail.json) and the node check (node-check.json) write into an entry
 * directory. They are results, not part of the entry. */
export const RESULT_FILES: ReadonlySet<string> = new Set(['score.json', 'fail.json', 'node-check.json']);

/**
 * SHA-256 over every file of the entry except the result files: one line `<sha256 of the file>  <path>`
 * per file, sorted by path. It pins what was scored (score.json `entrySha256`) and what was reviewed
 * (`STARK_REVIEW_STATUS`), including the files the fresh seed leaves out (encode.mjs, claims.json,
 * ARGUMENT.md).
 */
export function entryFilesSha256(entry: Pick<LoadedEntry, 'dir' | 'files'>): string {
  const lines = entry.files
    .filter((f) => !RESULT_FILES.has(f.path))
    .map((f) => f.path)
    .sort()
    .map((path) => `${sha256Hex(readFileSync(join(entry.dir, path)))}  ${path}\n`);
  return createHash('sha256').update(lines.join('')).digest('hex');
}

/** Lowercase hex with at most one trailing newline: one canonical file per script. */
function readCodeHex(dir: string, file: string): Uint8Array {
  const text = readFileSync(join(dir, file), 'utf8');
  const hex = text.endsWith('\n') ? text.slice(0, -1) : text;
  if (hex.length === 0 || !/^([0-9a-f]{2})+$/.test(hex)) throw candidate('entry', `${file}: expected lowercase hex (an even number of digits, at most one trailing newline)`);
  return Uint8Array.from(Buffer.from(hex, 'hex'));
}

/** Load an entry directory. Runs no entry code. */
export function loadEntry(entryDir: string, benchmark: Benchmark, opts: LoadOptions = {}): LoadedEntry {
  let dir: string;
  try {
    if (lstatSync(entryDir).isSymbolicLink()) throw candidate('entry', 'the entry directory is a symlink (RULES §3: no symlinks)');
    dir = realpathSync(entryDir);
    if (!lstatSync(dir).isDirectory()) throw new Error('not a directory');
  } catch (e) {
    if (e instanceof Error && e.name === 'StarkFailure') throw e;
    throw infrastructure('entry', `cannot read entry directory "${entryDir}": ${(e as Error).message}`);
  }
  const { files, totalBytes } = walk(dir, benchmark.limits.entryFiles, benchmark.limits.entryBytes);
  const has = (path: string) => files.some((f) => f.path === path);
  for (const required of ['plan.json', 'claims.json', 'encode.mjs']) if (!has(required)) throw candidate('entry', `missing ${required} (RULES §3)`);

  const readJson = (file: string): unknown => {
    try {
      return JSON.parse(readFileSync(join(dir, file), 'utf8'));
    } catch (e) {
      throw candidate('entry', `${file}: not JSON (${(e as Error).message})`);
    }
  };
  const schema = <T>(f: () => T): T => {
    try {
      return f();
    } catch (e) {
      if (e instanceof SchemaError) throw candidate('entry', e.message);
      throw e;
    }
  };
  const planBytes = readFileSync(join(dir, 'plan.json'));
  const plan = schema(() => validatePlan(readJson('plan.json'), benchmark));
  const claims = schema(() => validateClaims(readJson('claims.json')));

  if (basename(dir) !== plan.id) throw candidate('entry', `plan.json id "${plan.id}" is not the directory name "${basename(dir)}"`);
  if ((opts.requireBoardDir ?? true) && basename(dirname(dir)) !== plan.board.id) throw candidate('entry', `plan.json board "${plan.board.id}" is not the parent directory "${basename(dirname(dir))}" (RULES §3)`);
  const ownProver = benchmark.tiers[plan.board.tier].ownProver;
  if (!ownProver && files.some((f) => f.path.startsWith('prover/'))) throw candidate('entry', `prover/ is for open-system entries only (RULES §3)`);
  if (benchmark.categories[plan.board.category]!.zeroKnowledgeRequired && claims.zeroKnowledge !== 'yes') throw candidate('entry', `category "${plan.board.category}" requires zero knowledge; claims.json says "${claims.zeroKnowledge}" (RULES §2.1)`);

  let proverKind: 'wasm' | 'js' | undefined;
  let proverHashes: string[] = [];
  if (ownProver) {
    if (!claims.openSystem) throw candidate('entry', 'open-system entry requires an openSystem (or system) block in claims.json (RULES §3 & §7)');
    const hasWasm = has('prover/prover.wasm');
    const hasJs = has('prover/prover.mjs');
    if (!hasWasm && !hasJs) throw candidate('entry', 'open-system entry requires prover/prover.wasm or prover/prover.mjs (RULES §3)');
    if (hasWasm && hasJs) throw candidate('entry', 'open-system entry must supply either prover/prover.wasm or prover/prover.mjs, not both');
    proverKind = hasWasm ? 'wasm' : 'js';
    proverHashes = files
      .filter((f) => f.path.startsWith('prover/'))
      .map((f) => sha256Hex(readFileSync(join(dir, f.path))))
      .sort();
  }

  // code: every declared file exists and hashes to its declaration; nothing else lives under code/
  const declared = new Set(plan.code.map((c) => c.file));
  for (const f of files) if (f.path.startsWith('code/') && !declared.has(f.path)) throw candidate('entry', `${f.path} is not declared in plan.json`);
  const code = new Map<string, Uint8Array>();
  for (const c of plan.code) {
    if (!has(c.file)) throw candidate('entry', `${c.file} is declared in plan.json but missing`);
    const bytes = readCodeHex(dir, c.file);
    const got = sha256Hex(bytes);
    if (got !== c.sha256) throw candidate('entry', `${c.file}: SHA-256 of the script is ${got}, plan.json says ${c.sha256}`);
    code.set(c.name, bytes);
  }
  return {
    dir, plan, claims, code, codeHashes: plan.code.map((c) => c.sha256).sort(),
    ...(proverKind !== undefined ? { proverKind, proverHashes } : {}),
    planSha256: sha256Hex(planBytes), files, totalBytes,
  };
}
