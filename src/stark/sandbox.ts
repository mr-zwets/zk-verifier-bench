// Encoder sandbox (HARNESS-CHANGES task 5). The harness executes an entry's encode.mjs. That is the one
// place where it runs code it did not write, so it runs it in a separate process:
//
//   bubblewrap   new user, pid, ipc, uts, cgroup and network namespaces (no network device but a down
//                loopback), a read-only root that holds the Node binary, the system libraries and the
//                entry directory at /entry (the root and /dev are remounted read-only: no file can be
//                written anywhere), an empty environment; no further user namespace can be
//                made inside (`--disable-userns`, where this bubblewrap has it)
//   node --permission --allow-fs-read=/entry --allow-worker --zero-fill-buffers
//                no file read outside the entry directory, no file write, no child process, no native
//                addon, no WASI, no inspector, no process.binding
//   limits       V8 heap of the thread that runs entry code, resident memory of the process tree
//                (polled, Linux), writable memory of the process (a kernel limit, Linux with
//                `prlimit`), time to start, time per call, bytes of output
//
// Heap limit. Entry code runs on a worker thread that sandbox-child.mjs starts with `resourceLimits`
// (old generation: limits.memoryMb). At the limit Node stops that thread, the child reports `oom` and
// exits normally. The limit used to be the process's own (--max-old-space-size): V8 then calls abort(),
// and every run of the `heap` fixture left a SIGABRT core dump on the machine.
//  - The process gets NO heap flag. V8 applies --max-old-space-size to every thread, over the worker's
//    `resourceLimits` (measured, Node 24: a worker with a 64 MB limit grew to the flag's 4,096 MB).
//    The main thread, which runs no entry code, has V8's default limit. Its memory is inside the
//    resident-memory limit like everything else.
//  - Not covered by the worker: V8 gives a thread at its limit a small allowance to unwind. One
//    allocation larger than the allowance (seen at a 64 MB limit: `new Array(1 << 24).fill(1.5)`) still
//    ends in abort(). The run fails as `candidate` with the same message, as before.
//  - For that case the process is started with a core-file limit of 1 byte where `prlimit` exists
//    (Linux). The kernel then does not hand the dump to a pipe handler such as systemd-coredump, so
//    no crash is recorded. A limit of 0 does not have that effect.
//
// Memory outside the heap (Buffers, ArrayBuffers, WebAssembly memory) is not under the heap limit. Two
// things bound it:
//  - the poll: resident memory of the process tree, read every 100 ms; above heap limit + 512 MB the
//    process is killed and the run fails as `candidate`. Between two polls a fast allocation overshoots
//    (measured: one thread filling 256 MB buffers reached 2,641 MB against the limit of 2,560 MB);
//  - the cap: where `prlimit` exists the process starts with RLIMIT_DATA = the poll's limit + 2,048 MB
//    (`dataLimitBytes`). The kernel counts every private writable mapping against it (Linux 4.7 and
//    later), so an allocation beyond it fails whatever its speed: a Buffer allocation throws, and V8's
//    own heap ends in its out-of-memory abort, which is reported as before. The sandbox process has
//    about 1.2 GB of such mappings before entry code allocates anything (measured on Node 24: with a
//    cap 1,024 MB above the poll's limit, Buffers failed at 2,379 MB resident, below the poll's
//    2,560 MB). With 2,048 MB the poll stays the first limit an encoder meets.
// Without `prlimit` (macOS, Windows) only the poll bounds this memory.
//
// Worker threads. The permission model must allow them for the harness's own worker. Entry code is
// kept from starting more by a guard only (reported as a violation), and guards can be undone. A
// worker of entry code would have the same permissions and namespaces; its memory is inside the
// resident-memory limit and the time limits end the whole process. What it would gain is more threads.
//
// Two modes. `strict` (default) needs bubblewrap and fails as `infrastructure` without it. `weak` (option,
// or STARK_SANDBOX=weak) uses Node's permission model alone: the operating system then does NOT block
// the network, only the in-process guards of sandbox-child.mjs do, and entry code can undo those. Use
// weak mode for your own entry only.
//
// What the sandbox does not do: it does not make the encoder honest. A deterministic encoder can still
// be written to deceive (RULES §6, "What the gates do not show").
import { spawn, spawnSync } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { existsSync, lstatSync, readdirSync, readFileSync, readlinkSync, realpathSync } from 'node:fs';
import { setPriority } from 'node:os';
import { pathToFileURL } from 'node:url';
import { candidate, infrastructure, SchemaError, validateEncodeResponse, type Benchmark, type EncodeRequest, type EncodeResponse } from './types.js';

const CHILD_SOURCE = readFileSync(new URL('./sandbox-child.mjs', import.meta.url), 'utf8');

export type SandboxMode = 'strict' | 'weak';
export type Isolation = 'bwrap+node-permission' | 'node-permission';

export interface SandboxOptions {
  limits: Benchmark['limits']['encoder'];
  /** default: `weak` if the environment has STARK_SANDBOX=weak, else `strict` */
  mode?: SandboxMode;
  /** the Node binary to run the encoder with (default: this process's) */
  nodePath?: string;
  /** the bubblewrap binary (default: `bwrap` on PATH) */
  bwrapPath?: string;
}

/** The result of one `encode` call. A refusal is data: G-reject decides what it means. */
export type EncodeOutcome = { ok: true; response: EncodeResponse } | { ok: false; error: string; code?: string };

export interface SandboxRun {
  outcomes: EncodeOutcome[];
  isolation: Isolation;
  wallMs: number;
  /** largest resident set seen for the process tree, in MB (0 where /proc is not available) */
  peakRssMb: number;
}

export const defaultSandboxMode = (): SandboxMode => (process.env.STARK_SANDBOX === 'weak' ? 'weak' : 'strict');

// system paths the Node binary needs for its shared libraries; each is bound read-only if it exists
const SYSTEM_PATHS = ['/usr', '/lib', '/lib64', '/lib32', '/nix', '/etc/ld.so.cache'];

/**
 * bubblewrap arguments up to (not including) the command: the namespaces and the read-only root.
 * `noNestedUserns`: also forbid user namespaces inside the sandbox (`--disable-userns`, bubblewrap 0.8
 * and later). There is no seccomp filter here, so code that got past Node's permission model could
 * otherwise make a user namespace of its own and reach the kernel interfaces that need one.
 */
export function bwrapArgs(node: string, entryDir: string, noNestedUserns = false): string[] {
  // --hostname: the new UTS namespace would otherwise keep the machine's name, which an encoder could
  // put into an error message, and error messages reach fail.json
  const a = ['--unshare-all', ...(noNestedUserns ? ['--unshare-user', '--disable-userns'] : []), '--hostname', 'sandbox', '--die-with-parent', '--new-session', '--clearenv', '--ro-bind', node, '/node'];
  for (const p of SYSTEM_PATHS) {
    if (!existsSync(p)) continue;
    if (lstatSync(p).isSymbolicLink()) a.push('--symlink', readlinkSync(p), p);
    else a.push('--ro-bind', p, p);
  }
  a.push('--dev', '/dev', '--ro-bind', entryDir, '/entry', '--chdir', '/entry');
  // bubblewrap's root and its /dev are memory file systems, writable by default: Node's permission
  // model was all that kept entry code from filling them (memory that neither the poll nor the kernel
  // limit of this file counts). Read-only, the sandbox has no place to write at all.
  a.push('--remount-ro', '/dev', '--remount-ro', '/');
  return a;
}

const usernsProbe = new Map<string, boolean>();
/** Does this bubblewrap start Node with `--disable-userns`? Tried once per binary and process. An older
 * bubblewrap, or one that may not write the limit, runs without the flag as before. */
export function canDisableUserns(bwrap: string, node: string, entryDir: string): boolean {
  const key = `${bwrap}\0${node}`;
  let ok = usernsProbe.get(key);
  if (ok === undefined) {
    ok = spawnSync(bwrap, [...bwrapArgs(node, entryDir, true), '/node', '-e', '0'], { env: {}, timeout: 20_000, stdio: 'ignore' }).status === 0;
    usernsProbe.set(key, ok);
  }
  return ok;
}

// util-linux `prlimit`, to start Node with a core-file limit of 1 byte (see the header). Only under
// /usr: bwrapArgs binds that directory, so the same path exists inside the sandbox.
const PRLIMIT = process.platform === 'linux' && !lstatSync('/usr').isSymbolicLink() ? ['/usr/bin/prlimit', '/usr/sbin/prlimit'].find((p) => existsSync(p)) : undefined;

/** RLIMIT_DATA of the sandbox process: the resident-memory limit of the poll plus 2,048 MB (see the header). */
export const dataLimitBytes = (limits: Benchmark['limits']['encoder']): number => (limits.memoryMb + 512 + 2048) * 1024 * 1024;
/** The command prefix that sets the kernel limits of the sandbox process, or nothing without `prlimit`. */
export const limitPrefix = (limits: Benchmark['limits']['encoder'], prlimit: string | null = PRLIMIT ?? null): string[] =>
  (prlimit ? [prlimit, '--core=1:1', `--data=${dataLimitBytes(limits)}:${dataLimitBytes(limits)}`] : []);

const PAGE = 4096;
/** Resident bytes of a process and its descendants (Linux /proc). 0 if it cannot be read. */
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
    // the process ended between two reads
  }
  return total;
}

const tail = (s: string, n = 600) => (s.length > n ? '…' + s.slice(-n) : s).trim();

/**
 * Run `encode` of `<entryDir>/encode.mjs` once per request, in one sandbox process, in order.
 * Throws a `candidate` failure (gate `encoder`) when the entry breaks the sandbox rules, runs out of
 * time or memory, ends the process or returns something that is not an encoding; an
 * `infrastructure` failure when the sandbox itself does not start.
 */
export function runEncoder(entryDir: string, requests: EncodeRequest[], opts: SandboxOptions): Promise<SandboxRun> {
  const mode = opts.mode ?? defaultSandboxMode();
  const { limits } = opts;
  return new Promise<SandboxRun>((resolve, reject) => {
    let dir: string, node: string;
    try {
      dir = realpathSync(entryDir);
      node = realpathSync(opts.nodePath ?? process.execPath);
    } catch (e) {
      reject(infrastructure('encoder', `sandbox: ${(e as Error).message}`));
      return;
    }
    const strict = mode === 'strict';
    const inside = strict ? '/entry' : dir;
    // no --max-old-space-size: it would replace the worker's limit (see the header). The warning that
    // is switched off is the one Node prints for --allow-worker, once per thread, on stderr.
    // --zero-fill-buffers: Buffer.allocUnsafe gives zeroes, not memory another thread of this process
    // freed. The thread that holds the protocol nonce shares the process with the entry's worker.
    const nodeArgs = ['--permission', `--allow-fs-read=${inside}`, '--allow-worker', '--zero-fill-buffers', '--disable-warning=SecurityWarning', '--input-type=module', '-e', CHILD_SOURCE];
    const kernelLimits = limitPrefix(limits);
    const bwrap = opts.bwrapPath ?? 'bwrap';
    const [cmd, ...args] = strict ? [bwrap, ...bwrapArgs(node, dir, canDisableUserns(bwrap, node, dir)), ...kernelLimits, '/node', ...nodeArgs] : [...kernelLimits, node, ...nodeArgs];
    const nonce = randomBytes(16).toString('hex');
    const mark = '@@' + nonce + ' ';
    const started = Date.now();

    const child = spawn(cmd, args, { cwd: dir, env: {}, stdio: ['pipe', 'pipe', 'pipe'] });
    try {
      if (child.pid !== undefined) setPriority(child.pid, 10); // as `nice`: the scorer shares the machine (RULES §5)
    } catch {
      // the process is already gone; reported at close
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
    // all output of one process: an answer is the unlockings of one run (at most a few hundred kB of
    // hex for a plan that fits the regime), so `outputBytes` plus 2 MB per request is far above any
    // honest run. Without it the limit was per line, and N answers of that size would be held by the scorer.
    const outputLimit = limits.outputBytes + requests.length * (2 << 20);
    const kill = (why: string) => {
      st.killed ??= why;
      child.kill('SIGKILL');
    };

    // time: one clock for start-up (until `loaded`), then one per call, restarted at every answer
    let timer = setTimeout(() => kill(`no start within ${limits.startupMs} ms`), limits.startupMs);
    const restart = () => {
      clearTimeout(timer);
      timer = setTimeout(() => kill(`a call took more than ${limits.perCallMs} ms`), limits.perCallMs);
    };
    // memory: resident set of the whole tree (bubblewrap, its init, node)
    const rssLimit = (limits.memoryMb + 512) * 1024 * 1024;
    const rssPoll = process.platform === 'linux' && child.pid !== undefined ? setInterval(() => {
      const rss = treeRssBytes(child.pid!);
      if (rss > st.peakRss) st.peakRss = rss;
      if (rss > rssLimit) kill(`resident memory above ${limits.memoryMb + 512} MB`);
    }, 100) : undefined;

    const onLine = (line: string) => {
      if (!line.startsWith(mark)) {
        st.noise += line.length + 1;
        if (st.noise > limits.outputBytes) kill(`more than ${limits.outputBytes} bytes of output outside the protocol`);
        return;
      }
      const rest = line.slice(mark.length);
      const sp = rest.indexOf(' ');
      const type = sp < 0 ? rest : rest.slice(0, sp);
      let payload: any;
      try {
        payload = sp < 0 ? undefined : JSON.parse(rest.slice(sp + 1));
      } catch {
        kill('a protocol line that is not JSON');
        return;
      }
      // `loaded` once, then one answer per request, in order: the child's main thread sends nothing
      // else, and a line that is out of turn is dropped here as well. So the clock of a call can be
      // restarted once per request and no more, whoever wrote the line.
      const next = st.raw.size + st.errors.size;
      if (type === 'ready') st.ready = true;
      else if (type === 'loaded') { if (!st.loaded) { st.loaded = true; restart(); } }
      else if (type === 'result') { if (st.loaded && payload?.i === next && next < requests.length) { st.raw.set(next, payload.value); restart(); } }
      else if (type === 'error') { if (st.loaded && payload?.i === next && next < requests.length) { st.errors.set(next, { message: String(payload.message), ...(typeof payload.code === 'string' ? { code: payload.code } : {}) }); restart(); } }
      else if (type === 'violation') st.violations.push({ what: String(payload?.what), detail: String(payload?.detail ?? '') });
      else if (type === 'fatal') st.fatal = { phase: String(payload?.phase), message: String(payload?.message), ...(typeof payload?.code === 'string' ? { code: payload.code } : {}) };
      else if (type === 'oom') st.oom = true;
      else if (type === 'done') st.done = true;
    };
    let buf = '';
    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (d: string) => {
      st.output += d.length;
      if (st.output > outputLimit) { kill(`more than ${outputLimit} bytes of output for ${requests.length} request(s)`); return; }
      buf += d;
      let nl: number;
      while ((nl = buf.indexOf('\n')) >= 0) {
        onLine(buf.slice(0, nl));
        buf = buf.slice(nl + 1);
      }
      if (buf.length > limits.outputBytes) kill(`an output line longer than ${limits.outputBytes} bytes`);
    });
    child.stderr.setEncoding('utf8');
    child.stderr.on('data', (d: string) => { st.stderr = (st.stderr + d).slice(-4000); });
    child.on('error', (e) => { st.spawnError = e; });
    child.stdin.on('error', () => { /* the child ended before it read its input; reported at close */ });
    child.stdin.end(JSON.stringify({ nonce, memoryMb: limits.memoryMb, url: strict ? 'file:///entry/encode.mjs' : pathToFileURL(dir + '/encode.mjs').href, requests }));

    child.on('close', (code, signal) => {
      clearTimeout(timer);
      if (rssPoll) clearInterval(rssPoll);
      if (buf) onLine(buf);
      const how = `exit ${code ?? 'none'}${signal ? `, signal ${signal}` : ''}`;
      const where = strict ? 'bubblewrap + node --permission' : 'node --permission';
      const fail = (f: Error) => reject(f);
      if (st.spawnError) {
        const missing = (st.spawnError as NodeJS.ErrnoException).code === 'ENOENT';
        return fail(infrastructure('encoder', strict && missing
          ? `sandbox: bubblewrap ("${cmd}") not found. Install it, or set STARK_SANDBOX=weak to run without network isolation (your own entries only).`
          : `sandbox: cannot start ${cmd}: ${st.spawnError.message}`));
      }
      if (!st.ready) return fail(infrastructure('encoder', `sandbox (${where}) did not start${st.killed ? ` (${st.killed})` : ''}: ${how}; stderr: ${tail(st.stderr) || '(empty)'}`));
      if (st.violations.length) {
        const v = st.violations[0]!;
        return fail(candidate('encoder', `encode.mjs tried to use ${v.what}${v.detail ? ` (${v.detail})` : ''}; ${st.violations.length} attempt(s) recorded`));
      }
      if (st.fatal) return fail(candidate('encoder', `encode.mjs could not be loaded: ${st.fatal.message}${st.fatal.code ? ` [${st.fatal.code}]` : ''}`));
      if (st.killed) return fail(candidate('encoder', `encoder stopped by the harness: ${st.killed}`));
      if (st.oom) return fail(candidate('encoder', `encoder stopped ${st.loaded ? `during call ${st.raw.size + st.errors.size}` : 'while encode.mjs was loading'}: out of memory (heap limit ${limits.memoryMb} MB)`));
      if (!st.loaded) return fail(candidate('encoder', `encode.mjs ended the process while loading (${how}); stderr: ${tail(st.stderr) || '(empty)'}`));
      const outcomes: EncodeOutcome[] = [];
      for (let i = 0; i < requests.length; i++) {
        const err = st.errors.get(i);
        if (err) { outcomes.push({ ok: false, error: err.message, ...(err.code ? { code: err.code } : {}) }); continue; }
        if (!st.raw.has(i)) {
          const oom = /heap out of memory|Allocation failed/.test(st.stderr);
          return fail(candidate('encoder', `encoder process ended during call ${i} (${how})${oom ? `: out of memory (heap limit ${limits.memoryMb} MB)` : ''}; stderr: ${tail(st.stderr) || '(empty)'}`));
        }
        try {
          outcomes.push({ ok: true, response: validateEncodeResponse(st.raw.get(i)) });
        } catch (e) {
          if (!(e instanceof SchemaError)) throw e;
          outcomes.push({ ok: false, error: `not an encoding: ${e.message}`, code: 'ERR_STARK_RESPONSE' });
        }
      }
      resolve({ outcomes, isolation: strict ? 'bwrap+node-permission' : 'node-permission', wallMs: Date.now() - started, peakRssMb: Math.round(st.peakRss / (1024 * 1024)) });
    });
  });
}

/**
 * `runEncoder` with the purity check of RULES §3 ("pure function"): every request is encoded twice in
 * one process and once more in a second process. All three answers must be byte-identical.
 * The check finds an encoder that depends on time, randomness, call order or leftover state. It cannot
 * find one that is written to behave during the check.
 */
export async function encodeChecked(entryDir: string, requests: EncodeRequest[], opts: SandboxOptions): Promise<SandboxRun> {
  const n = requests.length;
  const a = await runEncoder(entryDir, [...requests, ...requests], opts);
  const b = await runEncoder(entryDir, requests, opts);
  const key = (o: EncodeOutcome) => JSON.stringify(o);
  for (let i = 0; i < n; i++) {
    if (key(a.outcomes[i]!) !== key(a.outcomes[n + i]!)) throw candidate('encoder', `encode.mjs is not a pure function: request ${i} gave a different answer on the second call in the same process`);
    if (key(a.outcomes[i]!) !== key(b.outcomes[i]!)) throw candidate('encoder', `encode.mjs is not a pure function: request ${i} gave a different answer in a second process`);
  }
  return { outcomes: b.outcomes, isolation: b.isolation, wallMs: a.wallMs + b.wallMs, peakRssMb: Math.max(a.peakRssMb, b.peakRssMb) };
}

/** All outcomes must be encodings; the first refusal is a `candidate` failure. For honest runs. */
export function expectEncodings(outcomes: EncodeOutcome[]): EncodeResponse[] {
  return outcomes.map((o, i) => {
    if (!o.ok) throw candidate('encoder', `encode() failed for request ${i}: ${o.error}${o.code ? ` [${o.code}]` : ''}`);
    return o.response;
  });
}
