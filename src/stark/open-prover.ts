// Sandboxed open-system prover runner (RULES §3 & §7, stark/OPEN-SYSTEM-WHIR.md §3).
// Runs an entry's deterministic `prover/prover.wasm` (via node:wasi preview1) or `prover/prover.mjs`
// inside bubblewrap + Node's permission model, enforcing determinism, timeouts, memory limits, and
// independent statement/public-value verification.
import { spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { existsSync, mkdirSync, readdirSync, readFileSync, realpathSync, writeFileSync } from 'node:fs';
import { setPriority } from 'node:os';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { executeG1, GENERAL_PROGRAM, g1PublicValues, type G1StatementSpec } from './g1.js';
import { m2PublicValues, PRIVATE_SPEND_BLAKE3 } from './m2.js';
import type { ReferenceVerdict } from './reference.js';
import { bwrapArgs, canDisableUserns, defaultSandboxMode, limitPrefix, type Isolation, type SandboxMode } from './sandbox.js';
import type { StatementSpec } from './statements.js';
import {
  arr, bool, candidate, hexStr, hexToBytes, infrastructure, int, isObj, obj, oneOf, SchemaError, SECTION_UNITS, str, uintBig,
  type Benchmark, type Json, type StarkVector, type VectorSection,
} from './types.js';
import { ctxHash, ctxLanes, type DefectProof, type StarkDefects } from './vectors.js';

const CHILD_SOURCE = readFileSync(new URL('./open-prover-child.mjs', import.meta.url), 'utf8');
const U64_MAX = (1n << 64n) - 1n;
const PAGE = 4096;

export interface OpenProverOptions {
  mode?: SandboxMode;
  startupMs?: number;
  perCallMs?: number;
  memoryMb?: number;
  outputBytes?: number;
  nodePath?: string;
  bwrapPath?: string;
}

export interface OpenProveRequestM1 {
  schema: 'stark-open-prove-req-v1';
  statement: string;
  treeId: number;
  noteIndex: number;
  ctxHex: string;
  zkSeedHex: string;
}

export interface OpenProveRequestG1 {
  schema: 'stark-open-prove-req-v1';
  statement: string;
  programName: string;
  progBytesHex: string;
  stateIn: string[];
  witnesses: string[];
  ctxHex: string;
  zkSeedHex: string;
}

export type OpenProveRequest = OpenProveRequestM1 | OpenProveRequestG1;
export type AnyOpenSpec = StatementSpec | G1StatementSpec;

export function isG1Spec(spec: AnyOpenSpec): spec is G1StatementSpec {
  return 'progBytesHex' in spec;
}

export interface OpenVerifyRequest {
  schema: 'stark-open-verify-req-v1';
  statement: string;
  publicValues: string[];
  proofHex: string;
}

type ProverCall =
  | { cmd: 'prove'; payload: OpenProveRequest }
  | { cmd: 'verify'; payload: OpenVerifyRequest }
  | { cmd: 'defects'; payload: OpenProveRequest };

type CallOutcome = { ok: true; value: unknown } | { ok: false; error: string; code?: string };

export interface OpenProverRun {
  outcomes: CallOutcome[];
  isolation: Isolation;
  wallMs: number;
  peakRssMb: number;
}

/** Deterministic 128-bit ZK seed (16 bytes = 32 lowercase hex chars) per OPEN-SYSTEM-WHIR.md §3.2. */
export function deriveZkSeedHex(seedHex: string, index: number): string {
  const idx = Buffer.alloc(4);
  idx.writeUInt32LE(index);
  return createHash('sha256')
    .update(Buffer.from('stark-zk-seed-v1', 'ascii'))
    .update(Buffer.from(seedHex, 'hex'))
    .update(idx)
    .digest()
    .subarray(0, 16)
    .toString('hex');
}

export function proveRequestOf(statement: string, spec: AnyOpenSpec, seedHex: string): OpenProveRequest {
  if (isG1Spec(spec)) {
    return {
      schema: 'stark-open-prove-req-v1',
      statement,
      programName: spec.programName,
      progBytesHex: spec.progBytesHex,
      stateIn: [...spec.stateIn],
      witnesses: [...spec.witnesses],
      ctxHex: ctxHash(spec.outputs),
      zkSeedHex: deriveZkSeedHex(seedHex, spec.index),
    };
  }
  return {
    schema: 'stark-open-prove-req-v1',
    statement,
    treeId: spec.tree,
    noteIndex: spec.note,
    ctxHex: ctxHash(spec.outputs),
    zkSeedHex: deriveZkSeedHex(seedHex, spec.index),
  };
}

export function openProverOptions(benchmark: Benchmark, overrides: OpenProverOptions = {}): Required<Pick<OpenProverOptions, 'startupMs' | 'perCallMs' | 'memoryMb' | 'outputBytes'>> & OpenProverOptions {
  return {
    startupMs: overrides.startupMs ?? 30_000,
    perCallMs: overrides.perCallMs ?? benchmark.limits.proverMinutes * 60_000,
    memoryMb: overrides.memoryMb ?? benchmark.limits.scorerMemoryGb * 1024,
    outputBytes: overrides.outputBytes ?? (64 << 20),
    ...(overrides.mode !== undefined ? { mode: overrides.mode } : {}),
    ...(overrides.nodePath !== undefined ? { nodePath: overrides.nodePath } : {}),
    ...(overrides.bwrapPath !== undefined ? { bwrapPath: overrides.bwrapPath } : {}),
  };
}

function treeRssBytes(pid: number, depth = 0): number {
  if (depth > 8) return 0;
  let total = 0;
  try {
    total += Number(readFileSync(`/proc/${pid}/statm`, 'utf8').split(' ')[1]) * PAGE;
    for (const tid of readdirSync(`/proc/${pid}/task`)) {
      const kids = readFileSync(`/proc/${pid}/task/${tid}/children`, 'utf8').trim();
      if (kids) for (const k of kids.split(' ')) total += treeRssBytes(Number(k), depth + 1);
    }
  } catch {
    // process ended between reads
  }
  return total;
}

const tail = (s: string, n = 600) => (s.length > n ? '…' + s.slice(-n) : s).trim();

/**
 * Execute one or more calls (`prove`, `verify`, `defects`) against an entry's sandboxed prover.
 * Violations, timeouts, OOMs, or crashes fail as `candidate` at gate `entry`.
 */
export function runOpenProverCalls(
  entryDir: string,
  proverKind: 'wasm' | 'js',
  calls: ProverCall[],
  opts: OpenProverOptions = {},
): Promise<OpenProverRun> {
  const mode = opts.mode ?? defaultSandboxMode();
  const startupMs = opts.startupMs ?? 30_000;
  const perCallMs = opts.perCallMs ?? 600_000;
  const memoryMb = opts.memoryMb ?? 4096;
  const outputBytes = opts.outputBytes ?? (64 << 20);
  const limits = { startupMs, perCallMs, memoryMb, outputBytes };

  return new Promise<OpenProverRun>((resolve, reject) => {
    let dir: string, node: string;
    try {
      dir = realpathSync(entryDir);
      node = realpathSync(opts.nodePath ?? process.execPath);
    } catch (e) {
      reject(infrastructure('entry', `open-prover sandbox: ${(e as Error).message}`));
      return;
    }
    const strict = mode === 'strict';
    const inside = strict ? '/entry' : dir;
    const nodeArgs = [
      '--permission',
      `--allow-fs-read=${inside}`,
      '--allow-worker',
      ...(proverKind === 'wasm' ? ['--allow-wasi'] : []),
      '--zero-fill-buffers',
      '--disable-warning=SecurityWarning',
      '--disable-warning=ExperimentalWarning',
      '--input-type=module',
      '-e',
      CHILD_SOURCE,
    ];
    const kernelLimits = limitPrefix(limits);
    const bwrap = opts.bwrapPath ?? 'bwrap';
    const [cmd, ...args] = strict
      ? [bwrap, ...bwrapArgs(node, dir, canDisableUserns(bwrap, node, dir)), ...kernelLimits, '/node', ...nodeArgs]
      : [...kernelLimits, node, ...nodeArgs];
    const nonce = randomBytes(16).toString('hex');
    const mark = '@@' + nonce + ' ';
    const started = Date.now();

    const child = spawn(cmd, args, { cwd: dir, env: {}, stdio: ['pipe', 'pipe', 'pipe'] });
    try {
      if (child.pid !== undefined) setPriority(child.pid, 10);
    } catch {
      // process already ended
    }

    const st = {
      ready: false, loaded: false, done: false, oom: false,
      fatal: undefined as undefined | { phase: string; message: string; code?: string },
      violations: [] as { what: string; detail: string }[],
      raw: new Map<number, unknown>(),
      errors: new Map<number, { message: string; code?: string }>(),
      killed: undefined as undefined | string,
      spawnError: undefined as undefined | Error,
      stderr: '', noise: 0, peakRss: 0, output: 0,
    };
    const outputLimit = outputBytes + calls.length * (4 << 20);
    const kill = (why: string) => {
      st.killed ??= why;
      child.kill('SIGKILL');
    };

    let timer = setTimeout(() => kill(`prover did not start within ${startupMs} ms`), startupMs);
    const restart = () => {
      clearTimeout(timer);
      timer = setTimeout(() => kill(`prover call exceeded ${perCallMs} ms`), perCallMs);
    };
    const rssLimit = (memoryMb + 512) * 1024 * 1024;
    const rssPoll = process.platform === 'linux' && child.pid !== undefined ? setInterval(() => {
      const rss = treeRssBytes(child.pid!);
      if (rss > st.peakRss) st.peakRss = rss;
      if (rss > rssLimit) kill(`prover resident memory exceeded ${memoryMb + 512} MB`);
    }, 100) : undefined;

    const onLine = (line: string) => {
      if (!line.startsWith(mark)) {
        st.noise += line.length + 1;
        if (st.noise > outputBytes) kill(`prover wrote more than ${outputBytes} bytes outside the protocol`);
        return;
      }
      const rest = line.slice(mark.length);
      const sp = rest.indexOf(' ');
      const type = sp < 0 ? rest : rest.slice(0, sp);
      let payload: any;
      try {
        payload = sp < 0 ? undefined : JSON.parse(rest.slice(sp + 1));
      } catch {
        kill('prover protocol line is not JSON');
        return;
      }
      const next = st.raw.size + st.errors.size;
      if (type === 'ready') st.ready = true;
      else if (type === 'loaded') { if (!st.loaded) { st.loaded = true; restart(); } }
      else if (type === 'result') { if (st.loaded && payload?.i === next && next < calls.length) { st.raw.set(next, payload.value); restart(); } }
      else if (type === 'error') { if (st.loaded && payload?.i === next && next < calls.length) { st.errors.set(next, { message: String(payload.message), ...(typeof payload.code === 'string' ? { code: payload.code } : {}) }); restart(); } }
      else if (type === 'violation') st.violations.push({ what: String(payload?.what), detail: String(payload?.detail ?? '') });
      else if (type === 'fatal') st.fatal = { phase: String(payload?.phase), message: String(payload?.message), ...(typeof payload?.code === 'string' ? { code: payload.code } : {}) };
      else if (type === 'oom') st.oom = true;
      else if (type === 'done') st.done = true;
    };

    let buf = '';
    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (d: string) => {
      st.output += d.length;
      if (st.output > outputLimit) { kill(`prover output exceeded ${outputLimit} bytes`); return; }
      buf += d;
      let nl: number;
      while ((nl = buf.indexOf('\n')) >= 0) {
        onLine(buf.slice(0, nl));
        buf = buf.slice(nl + 1);
      }
      if (buf.length > outputBytes) kill(`prover output line longer than ${outputBytes} bytes`);
    });
    child.stderr.setEncoding('utf8');
    child.stderr.on('data', (d: string) => { st.stderr = (st.stderr + d).slice(-4000); });
    child.on('error', (e) => { st.spawnError = e; });
    child.stdin.on('error', () => { /* child ended before reading stdin */ });

    const proverPath = strict ? '/entry/prover/prover.wasm' : join(dir, 'prover', 'prover.wasm');
    const proverUrl = strict ? 'file:///entry/prover/prover.mjs' : pathToFileURL(join(dir, 'prover', 'prover.mjs')).href;
    child.stdin.end(JSON.stringify({ nonce, kind: proverKind, proverPath, proverUrl, memoryMb, maxOutputBytes: outputBytes, calls }));

    child.on('close', (code, signal) => {
      clearTimeout(timer);
      if (rssPoll) clearInterval(rssPoll);
      if (buf) onLine(buf);
      const how = `exit ${code ?? 'none'}${signal ? `, signal ${signal}` : ''}`;
      const where = strict ? 'bubblewrap + node --permission' : 'node --permission';
      if (st.spawnError) {
        const missing = (st.spawnError as NodeJS.ErrnoException).code === 'ENOENT';
        return reject(infrastructure('entry', strict && missing
          ? `open-prover sandbox: bubblewrap ("${cmd}") not found. Install it, or set STARK_SANDBOX=weak.`
          : `open-prover sandbox: cannot start ${cmd}: ${st.spawnError.message}`));
      }
      if (!st.ready) return reject(infrastructure('entry', `open-prover sandbox (${where}) did not start${st.killed ? ` (${st.killed})` : ''}: ${how}; stderr: ${tail(st.stderr) || '(empty)'}`));
      if (st.violations.length) {
        const v = st.violations[0]!;
        return reject(candidate('entry', `prover tried to use ${v.what}${v.detail ? ` (${v.detail})` : ''}; ${st.violations.length} attempt(s) recorded`));
      }
      if (st.fatal) return reject(candidate('entry', `prover could not be loaded: ${st.fatal.message}${st.fatal.code ? ` [${st.fatal.code}]` : ''}`));
      if (st.killed) return reject(candidate('entry', `prover stopped by the harness: ${st.killed}`));
      if (st.oom) return reject(candidate('entry', `prover stopped: out of memory (limit ${memoryMb} MB)`));
      if (!st.loaded) return reject(candidate('entry', `prover ended while loading (${how}); stderr: ${tail(st.stderr) || '(empty)'}`));
      const outcomes: CallOutcome[] = [];
      for (let i = 0; i < calls.length; i++) {
        const err = st.errors.get(i);
        if (err) { outcomes.push({ ok: false, error: err.message, ...(err.code ? { code: err.code } : {}) }); continue; }
        if (!st.raw.has(i)) {
          return reject(candidate('entry', `prover ended during call ${i} (${how}); stderr: ${tail(st.stderr) || '(empty)'}`));
        }
        outcomes.push({ ok: true, value: st.raw.get(i) });
      }
      resolve({ outcomes, isolation: strict ? 'bwrap+node-permission' : 'node-permission', wallMs: Date.now() - started, peakRssMb: Math.round(st.peakRss / (1024 * 1024)) });
    });
  });
}

// ---------------------------------------------------------------------------------------------
// response validation & statement checks
// ---------------------------------------------------------------------------------------------

function validateSections(raw: unknown, proofBytes: number, path: string): VectorSection[] {
  let end = 0;
  const sections = arr(raw, path).map((s, i) => {
    const q = `${path}[${i}]`;
    const o = obj(s, q, ['name', 'at', 'len', 'unit']);
    const sec: VectorSection = {
      name: str(o.name, `${q}.name`),
      at: int(o.at, `${q}.at`),
      len: int(o.len, `${q}.len`),
      unit: oneOf(o.unit, `${q}.unit`, SECTION_UNITS),
    };
    if (sec.at !== end) throw new SchemaError(q, `starts at ${sec.at}, previous section ends at ${end}`);
    end = sec.at + sec.len;
    return sec;
  });
  if (sections.length > 0 && end !== proofBytes) throw new SchemaError(path, `sections cover ${end} of ${proofBytes} proof bytes`);
  return sections;
}

export function validateOpenProveResponse(
  raw: unknown,
  expect: { statement: string; spec: AnyOpenSpec; seedHex: string; root?: readonly string[]; proverMeta: Json; defaultFormat?: string },
  path = 'prover.prove()',
): StarkVector {
  try {
    const top = obj(raw, path, ['schema', 'format', 'publicValues', 'proofHex'], ['sections']);
    if (top.schema !== 'stark-open-prove-res-v1') throw new SchemaError(`${path}.schema`, 'expected "stark-open-prove-res-v1"');
    const format = str(top.format, `${path}.format`).trim();
    if (format.length === 0) throw new SchemaError(`${path}.format`, 'must be non-empty');
    if (expect.defaultFormat !== undefined && format !== expect.defaultFormat) {
      throw new SchemaError(`${path}.format`, `returned "${format}", claims.json declares "${expect.defaultFormat}"`);
    }
    const proofHex = hexStr(top.proofHex, `${path}.proofHex`);
    if (proofHex.length === 0) throw new SchemaError(`${path}.proofHex`, 'proof must not be empty');
    const proofBytes = hexToBytes(proofHex);
    const proofSha256 = createHash('sha256').update(proofBytes).digest('hex');
    const sections = top.sections !== undefined ? validateSections(top.sections, proofBytes.length, `${path}.sections`) : [];
    const publicValues = arr(top.publicValues, `${path}.publicValues`).map((p, i) => {
      if (typeof p !== 'string') throw new SchemaError(`${path}.publicValues[${i}]`, 'expected a decimal string');
      return uintBig(p, `${path}.publicValues[${i}]`, U64_MAX).toString();
    });
    const ctx = ctxHash(expect.spec.outputs);
    let gen: Json;
    if (expect.statement === 'private-spend/M1') {
      if (isG1Spec(expect.spec) || !expect.root) throw new SchemaError(path, 'M1 validation requires tree root and M1 spec');
      if (publicValues.length !== 12) throw new SchemaError(`${path}.publicValues`, `M1 requires 12 public values, got ${publicValues.length}`);
      for (let i = 0; i < 4; i++) {
        if (publicValues[i] !== expect.root[i]) {
          throw new SchemaError(`${path}.publicValues[${i}]`, `ROOT[${i}] is ${publicValues[i]}, expected tree ${expect.spec.tree} root ${expect.root[i]}`);
        }
      }
      const lanes = ctxLanes(ctx);
      for (let k = 0; k < 4; k++) {
        if (BigInt(publicValues[8 + k]!) !== lanes[k]) {
          throw new SchemaError(`${path}.publicValues[${8 + k}]`, `CTX[${k}] does not match statement outputs`);
        }
      }
      gen = { tree: expect.spec.tree, note: expect.spec.note, zkSeed: expect.spec.zkSeed, profile: expect.spec.profile, seedHex: expect.seedHex };
    } else if (expect.statement === PRIVATE_SPEND_BLAKE3) {
      if (isG1Spec(expect.spec)) throw new SchemaError(path, 'M2 validation requires an M2 StatementSpec');
      if (publicValues.length !== 12) throw new SchemaError(`${path}.publicValues`, `M2 requires 12 public values, got ${publicValues.length}`);
      const want = m2PublicValues(expect.spec);
      if (expect.root) {
        for (let i = 0; i < 4; i++) {
          if (want[i] !== expect.root[i]) {
            throw new SchemaError(path, `M2 tree ${expect.spec.tree} root[${i}] disagrees with statement package tree.json`);
          }
        }
      }
      for (let i = 0; i < 12; i++) {
        if (publicValues[i] !== want[i]) {
          const field = i < 4 ? `ROOT[${i}]` : i < 8 ? `NF[${i - 4}]` : `CTX[${i - 8}]`;
          throw new SchemaError(`${path}.publicValues[${i}]`, `${field} is ${publicValues[i]}, expected ${want[i]}`);
        }
      }
      gen = { tree: expect.spec.tree, note: expect.spec.note, zkSeed: expect.spec.zkSeed, profile: expect.spec.profile, seedHex: expect.seedHex };
    } else if (expect.statement === GENERAL_PROGRAM) {
      if (!isG1Spec(expect.spec)) throw new SchemaError(path, 'G1 validation requires a G1StatementSpec');
      if (publicValues.length !== 16) throw new SchemaError(`${path}.publicValues`, `G1 requires 16 public values, got ${publicValues.length}`);
      const exec = executeG1(hexToBytes(expect.spec.progBytesHex), expect.spec.stateIn, expect.spec.witnesses);
      for (let k = 0; k < 4; k++) {
        if (exec.stateOut[k]!.toString() !== expect.spec.stateOut[k]) {
          throw new SchemaError(path, `G1 spec stateOut[${k}] disagrees with reference interpreter`);
        }
      }
      const want = g1PublicValues(expect.spec);
      for (let i = 0; i < 16; i++) {
        if (publicValues[i] !== want[i]) {
          const field = i < 4 ? `PROG_HASH[${i}]` : i < 8 ? `STATE_IN[${i - 4}]` : i < 12 ? `STATE_OUT[${i - 8}]` : `CTX[${i - 12}]`;
          throw new SchemaError(`${path}.publicValues[${i}]`, `${field} is ${publicValues[i]}, expected ${want[i]}`);
        }
      }
      gen = {
        programIndex: expect.spec.programIndex,
        programName: expect.spec.programName,
        progHashHex: expect.spec.progHashHex,
        zkSeed: expect.spec.zkSeed,
        profile: expect.spec.profile,
        seedHex: expect.seedHex,
      };
    } else {
      gen = { index: expect.spec.index, profile: expect.spec.profile, seedHex: expect.seedHex };
    }
    return {
      schema: 'stark-vector-v1',
      statement: expect.statement,
      set: 'open-system',
      index: expect.spec.index,
      format,
      prover: expect.proverMeta,
      gen,
      publicValues,
      outputs: expect.spec.outputs,
      ctx,
      proofHex,
      proofSha256,
      sections,
    };
  } catch (e) {
    if (e instanceof SchemaError) throw candidate('entry', e.message);
    throw e;
  }
}

export function validateOpenVerifyResponse(raw: unknown, path = 'prover.verify()'): ReferenceVerdict {
  try {
    const top = obj(raw, path, ['schema', 'accept'], ['why']);
    if (top.schema !== 'stark-open-verify-res-v1') throw new SchemaError(`${path}.schema`, 'expected "stark-open-verify-res-v1"');
    const accept = bool(top.accept, `${path}.accept`);
    const why = top.why === undefined ? '' : str(top.why, `${path}.why`);
    return accept ? { accept: true } : { accept: false, why: why || 'rejected by prover verify' };
  } catch (e) {
    if (e instanceof SchemaError) throw candidate('entry', e.message);
    throw e;
  }
}

// ---------------------------------------------------------------------------------------------
// high-level open-system prover operations
// ---------------------------------------------------------------------------------------------

/**
 * Determinism check (RULES §3, OPEN-SYSTEM-WHIR.md §3.3): runs `prove` twice in two separate fresh
 * sandbox processes on the same statement and asserts byte-identical `proofHex` and `publicValues`.
 */
export async function checkOpenProverDeterminism(
  entryDir: string,
  proverKind: 'wasm' | 'js',
  req: OpenProveRequest,
  opts: OpenProverOptions = {},
): Promise<{ raw: unknown; isolation: Isolation }> {
  const [a, b] = await Promise.all([
    runOpenProverCalls(entryDir, proverKind, [{ cmd: 'prove', payload: req }], opts),
    runOpenProverCalls(entryDir, proverKind, [{ cmd: 'prove', payload: req }], opts),
  ]);
  const oa = a.outcomes[0]!, ob = b.outcomes[0]!;
  if (!oa.ok) throw candidate('entry', `open-system prover prove failed on determinism check: ${oa.error}`);
  if (!ob.ok) throw candidate('entry', `open-system prover prove failed on second determinism run: ${ob.error}`);
  if (!isObj(oa.value) || !isObj(ob.value)) throw candidate('entry', 'open-system prover prove did not return an object');
  if (oa.value.proofHex !== ob.value.proofHex || JSON.stringify(oa.value.publicValues) !== JSON.stringify(ob.value.publicValues)) {
    throw candidate('entry', 'open-system prover is not deterministic: two fresh runs on the same statement produced different proofs (RULES §3)');
  }
  return { raw: oa.value, isolation: a.isolation };
}

/** Verify a batch of proofs in a single sandboxed prover process. */
export async function verifyOpenProofs(
  entryDir: string,
  proverKind: 'wasm' | 'js',
  requests: OpenVerifyRequest[],
  opts: OpenProverOptions = {},
): Promise<ReferenceVerdict[]> {
  if (requests.length === 0) return [];
  const run = await runOpenProverCalls(entryDir, proverKind, requests.map((payload) => ({ cmd: 'verify', payload })), opts);
  return run.outcomes.map((o, i) => {
    if (!o.ok) return { accept: false, why: `prover verify error: ${o.error}` };
    return validateOpenVerifyResponse(o.value, `prover.verify()[${i}]`);
  });
}

export interface OpenProveItem {
  name: string;
  spec: AnyOpenSpec;
  seedHex: string;
  root?: readonly string[];
  /** optional precomputed raw prove result (e.g. from the determinism check on public/00) */
  precomputed?: unknown;
}

/**
 * Prove a list of statements (in parallel up to `threads`), independently check every vector's ROOT
 * and CTX, and verify every generated proof via `prover verify`.
 */
export async function proveOpenStatements(
  entryDir: string,
  proverKind: 'wasm' | 'js',
  statement: string,
  items: OpenProveItem[],
  proverMeta: Json,
  opts: { proverOpts?: OpenProverOptions; threads?: number; defaultFormat?: string; cacheDir?: string } = {},
): Promise<StarkVector[]> {
  if (items.length === 0) return [];
  const rawResults: unknown[] = new Array(items.length);
  const reqs: OpenProveRequest[] = items.map((item) => proveRequestOf(statement, item.spec, item.seedHex));
  const cacheFiles: (string | null)[] = items.map((_, i) => {
    if (!opts.cacheDir) return null;
    const key = createHash('sha256').update(JSON.stringify(reqs[i])).digest('hex').slice(0, 32);
    return join(opts.cacheDir, `${key}.json`);
  });
  const todo: number[] = [];
  items.forEach((item, i) => {
    if (item.precomputed !== undefined) {
      rawResults[i] = item.precomputed;
      const cf = cacheFiles[i];
      if (cf) { mkdirSync(opts.cacheDir!, { recursive: true }); writeFileSync(cf, JSON.stringify(item.precomputed)); }
      return;
    }
    const cf = cacheFiles[i];
    if (cf && existsSync(cf)) {
      try { rawResults[i] = JSON.parse(readFileSync(cf, 'utf8')); return; } catch { /* corrupt cache entry: re-prove */ }
    }
    todo.push(i);
  });

  if (todo.length > 0) {
    const workers = Math.max(1, Math.min(opts.threads ?? 1, todo.length));
    const chunks: number[][] = Array.from({ length: workers }, () => []);
    todo.forEach((idx, n) => chunks[n % workers]!.push(idx));
    await Promise.all(chunks.map(async (chunk) => {
      if (chunk.length === 0) return;
      const calls: ProverCall[] = chunk.map((idx) => ({
        cmd: 'prove',
        payload: reqs[idx]!,
      }));
      const run = await runOpenProverCalls(entryDir, proverKind, calls, opts.proverOpts);
      run.outcomes.forEach((o, j) => {
        const idx = chunk[j]!;
        if (!o.ok) throw candidate('entry', `open-system prover failed on ${items[idx]!.name}: ${o.error}`);
        rawResults[idx] = o.value;
        const cf = cacheFiles[idx];
        if (cf) { mkdirSync(opts.cacheDir!, { recursive: true }); writeFileSync(cf, JSON.stringify(o.value)); }
      });
    }));
  }

  const vectors = items.map((item, i) =>
    validateOpenProveResponse(rawResults[i], {
      statement,
      spec: item.spec,
      seedHex: item.seedHex,
      ...(item.root !== undefined ? { root: item.root } : {}),
      proverMeta,
      ...(opts.defaultFormat !== undefined ? { defaultFormat: opts.defaultFormat } : {}),
    }, `prover.prove(${item.name})`),
  );

  // Every generated honest proof MUST pass the entry's own `prover verify`
  const verdicts = await verifyOpenProofs(
    entryDir,
    proverKind,
    vectors.map((v) => ({ schema: 'stark-open-verify-req-v1', statement, publicValues: v.publicValues, proofHex: v.proofHex })),
    opts.proverOpts,
  );
  verdicts.forEach((verdict, i) => {
    if (!verdict.accept) {
      throw candidate('accept', `open-system prover verify rejected its own honest proof for ${items[i]!.name}: ${verdict.why}`);
    }
  });
  return vectors;
}

/**
 * Ask the open-system prover for optional defective proofs of a true statement.
 * Returns null if `defects` is unimplemented or empty; refuses if `prover verify` accepts any defect.
 */
export async function proveOpenDefects(
  entryDir: string,
  proverKind: 'wasm' | 'js',
  name: string,
  req: OpenProveRequest,
  honest: StarkVector,
  opts: OpenProverOptions = {},
): Promise<StarkDefects | null> {
  const run = await runOpenProverCalls(entryDir, proverKind, [{ cmd: 'defects', payload: req }], opts);
  const o = run.outcomes[0]!;
  if (!o.ok) return null; // optional command
  if (isObj(o.value) && o.value.unsupported === true) return null;

  let defects: DefectProof[];
  try {
    const top = obj(o.value, `prover.defects(${name})`, ['schema', 'defects']);
    if (top.schema !== 'stark-open-defects-res-v1') throw new SchemaError(`prover.defects(${name}).schema`, 'expected "stark-open-defects-res-v1"');
    const seen = new Set<string>();
    defects = arr(top.defects, `prover.defects(${name}).defects`).map((d, i): DefectProof => {
      const q = `prover.defects(${name}).defects[${i}]`;
      const item = obj(d, q, ['kind', 'rejectedBy', 'proofHex'], ['firstDifference']);
      const kind = str(item.kind, `${q}.kind`).trim();
      if (kind.length === 0) throw new SchemaError(`${q}.kind`, 'must be non-empty');
      if (seen.has(kind)) throw new SchemaError(`${q}.kind`, `duplicate kind "${kind}"`);
      seen.add(kind);
      const rejectedBy = str(item.rejectedBy, `${q}.rejectedBy`).trim();
      if (rejectedBy.length === 0) throw new SchemaError(`${q}.rejectedBy`, 'must be non-empty');
      const proofHex = hexStr(item.proofHex, `${q}.proofHex`);
      if (proofHex.length === 0) throw new SchemaError(`${q}.proofHex`, 'must not be empty');
      const proofSha256 = createHash('sha256').update(hexToBytes(proofHex)).digest('hex');
      if (proofSha256 === honest.proofSha256) throw new SchemaError(q, `defect "${kind}" is identical to the honest proof`);
      return {
        kind,
        rejectedBy,
        plonky3: 'open-system',
        firstDifference: item.firstDifference !== undefined ? str(item.firstDifference, `${q}.firstDifference`) : 'open-system',
        proofHex,
        proofSha256,
      };
    });
  } catch (e) {
    if (e instanceof SchemaError) throw candidate('reject', e.message);
    throw e;
  }
  if (defects.length === 0) return null;

  // Every returned defective proof MUST be rejected by `prover verify`
  const verdicts = await verifyOpenProofs(
    entryDir,
    proverKind,
    defects.map((d) => ({ schema: 'stark-open-verify-req-v1', statement: honest.statement, publicValues: honest.publicValues, proofHex: d.proofHex })),
    opts,
  );
  verdicts.forEach((v, i) => {
    if (v.accept) {
      throw candidate('reject', `open-system prover verify accepted its own defective proof "${defects[i]!.kind}" for ${name}`);
    }
  });

  return {
    schema: 'stark-defects-v1',
    statement: honest.statement,
    set: honest.set,
    index: honest.index,
    format: honest.format,
    prover: honest.prover,
    gen: honest.gen,
    publicValues: honest.publicValues,
    outputs: honest.outputs,
    ctx: honest.ctx,
    honestProofSha256: honest.proofSha256,
    defects,
    skipped: [],
  };
}
