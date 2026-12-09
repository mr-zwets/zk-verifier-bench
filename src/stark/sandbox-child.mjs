// sandbox-child.mjs: the program that runs inside the encoder sandbox (src/stark/sandbox.ts).
// The harness passes this source to `node --permission --allow-worker --input-type=module -e`, so the
// child needs no read access outside the entry directory. It must not import anything but Node built-ins.
//
// stdin:  one JSON document {nonce, url, memoryMb, requests: [{proofHex, publicValues, outputs}]}
// stdout: protocol lines "@@<nonce> <type> <json>\n" (anything else on stdout is ignored by the parent)
//   ready                guards installed, before any entry code is loaded
//   loaded               encode.mjs imported and `encode` found
//   result  {i, value}   request i returned
//   error   {i, message, code}   request i threw or returned something that cannot be serialized
//   violation {what, detail}     entry code tried something the sandbox forbids
//   fatal   {phase, message, code}
//   oom                  entry code reached the heap limit; the thread it ran on was stopped
//   done
//
// Two threads. The main thread (the end of this file) runs no entry code: it reads stdin, starts one
// worker thread and is the only writer of protocol lines. The worker thread (`entryThread`) installs
// the guards, loads encode.mjs and calls it, and reports to the main thread with postMessage. Reasons:
//  - Memory. The worker has the heap limit (`resourceLimits`). When entry code reaches it, Node stops
//    the worker and the main thread gets ERR_WORKER_OUT_OF_MEMORY: it writes `oom` and exits normally.
//    A heap limit on the process (--max-old-space-size) ends in V8's fatal handler instead: abort(),
//    SIGABRT, a core dump. The process has no heap flag at all: it would replace the worker's limit
//    (sandbox.ts has the details, and the case the worker's limit does not catch).
//  - The nonce. The worker never receives it, so entry code cannot write a protocol line. It CAN post
//    messages to the main thread (worker_threads.parentPort). The main thread therefore treats every
//    message as written by entry code: only the known types, `loaded` once, one answer per request and
//    in order. Entry code that forges an answer has given that answer; it gains nothing else.
//  - Violations. Before the worker existed, entry code ran in the thread that wrote the protocol lines,
//    and the child bound `fs.writeSync` and `JSON.stringify` before entry code loaded so that a
//    replaced function could not drop a violation line (DEVIATIONS 18.2). Now the functions that write
//    a line belong to the main thread, where entry code cannot replace anything. What entry code can
//    reach is the port: `postMessage` is bound before entry code loads, for the same reason. A port
//    that entry code closes carries no answer either, so the run fails. Fixtures `socket-hidden`
//    (the old way) and `socket-hidden-port` (the port).
//
// The guards record an attempt and throw. They are how an attempt is reported, also when the entry
// catches the exception. They are not the barrier: entry code runs in the same thread and can undo
// them. The barrier is the process sandbox (bubblewrap) and Node's permission model. That holds for
// worker threads too: the permission model must allow them (--allow-worker) for the harness's own
// worker, so a guard is all that stops entry code from starting more. A worker of entry code has the
// same permissions and namespaces, and its memory counts in the resident-memory limit of sandbox.ts.
import fs from 'node:fs';
import { Worker } from 'node:worker_threads';

// ---- the worker thread: everything in this function runs there ----
// It is passed to the worker as source text (evaluated as a module: the process has --input-type=module),
// so it must not use anything defined outside itself, and gets built-ins from process.getBuiltinModule.
function entryThread() {
  const { parentPort, workerData: input } = process.getBuiltinModule('node:worker_threads');
  const { syncBuiltinESMExports } = process.getBuiltinModule('node:module');
  // Bound now, before any entry code runs: entry code can replace `postMessage` on the port or on its
  // prototype, and a lookup at call time would let it drop a violation. A payload that cannot be cloned
  // is sent without it: the type still reaches the main thread.
  const postMessage = parentPort.postMessage.bind(parentPort);
  const post = (type, payload) => {
    try { postMessage({ type, payload }); } catch { postMessage({ type }); }
  };

  // ---- guards ----
  const violation = (what, detail) => {
    post('violation', { __proto__: null, what, detail: '' + (detail ?? '') });
    const e = new Error(`sandbox: ${what} is not allowed`);
    e.code = 'ERR_STARK_SANDBOX';
    return e;
  };
  const block = (object, name, what) => {
    if (object && typeof object[name] === 'function') object[name] = function blocked(...args) { throw violation(what, name + (typeof args[0] === 'string' || typeof args[0] === 'number' ? ' ' + args[0] : '')); };
  };
  const builtin = (name) => { try { return process.getBuiltinModule(name); } catch { return undefined; } };
  {
    const net = builtin('node:net');
    block(net?.Socket?.prototype, 'connect', 'network');
    block(net?.Server?.prototype, 'listen', 'network');
    for (const f of ['connect', 'createConnection', 'createServer']) block(net, f, 'network');
    const dgram = builtin('node:dgram');
    block(dgram, 'createSocket', 'network');
    for (const f of ['bind', 'send', 'connect']) block(dgram?.Socket?.prototype, f, 'network');
    const dns = builtin('node:dns');
    for (const f of Object.keys(dns ?? {})) if (/^(lookup|resolve|reverse)/.test(f)) { block(dns, f, 'network'); block(dns.promises, f, 'network'); }
    for (const m of ['node:http', 'node:https', 'node:http2', 'node:tls']) {
      const mod = builtin(m);
      for (const f of ['request', 'get', 'connect', 'createServer', 'createSecureServer']) block(mod, f, 'network');
    }
    for (const g of ['fetch', 'WebSocket', 'EventSource']) if (g in globalThis) globalThis[g] = function blocked() { throw violation('network', g); };
    const cp = builtin('node:child_process');
    for (const f of ['spawn', 'spawnSync', 'exec', 'execSync', 'execFile', 'execFileSync', 'fork']) block(cp, f, 'child process');
    const wt = builtin('node:worker_threads');
    if (wt?.Worker) wt.Worker = function Worker() { throw violation('worker thread', ''); };
    syncBuiltinESMExports();
  }
  post('ready');   // a failure above ends the thread without this message: the parent reports the sandbox, not the entry

  // ---- JSON form <-> the values encode() works with ----
  const hexToBytes = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
  const tokenIn = (t) => ({ category: t.category, ...(t.capability !== undefined ? { capability: t.capability, commitment: hexToBytes(t.commitment ?? '') } : {}), ...(t.amount !== undefined ? { amount: BigInt(t.amount) } : {}) });
  const outputIn = (o) => ({ lockingBytecode: hexToBytes(o.lockingBytecode), valueSatoshis: BigInt(o.valueSatoshis), ...(o.token ? { token: tokenIn(o.token) } : {}) });
  const requestIn = (r) => ({ proof: hexToBytes(r.proofHex), publicValues: r.publicValues.map(BigInt), outputs: r.outputs.map(outputIn) });

  const bytesOut = (x, what) => {
    if (x instanceof Uint8Array) return Buffer.from(x.buffer, x.byteOffset, x.byteLength).toString('hex');
    if (typeof x === 'string' && /^([0-9a-fA-F]{2})*$/.test(x)) return x.toLowerCase();
    throw new TypeError(`${what}: expected a Uint8Array or a hex string`);
  };
  const uintOut = (x, what) => {
    if (typeof x === 'bigint' && x >= 0n) return x.toString();
    if (typeof x === 'number' && Number.isSafeInteger(x) && x >= 0) return String(x);
    if (typeof x === 'string' && /^(0|[1-9][0-9]*)$/.test(x)) return x;
    throw new TypeError(`${what}: expected a non-negative bigint, integer or decimal string`);
  };
  const isObj = (x) => typeof x === 'object' && x !== null && !Array.isArray(x);
  const tokenOut = (t, what) => {
    if (!isObj(t)) throw new TypeError(`${what}: expected an object`);
    const out = { category: bytesOut(t.category, `${what}.category`) };
    if (t.capability !== undefined) { out.capability = String(t.capability); out.commitment = bytesOut(t.commitment ?? '', `${what}.commitment`); }
    if (t.amount !== undefined) out.amount = uintOut(t.amount, `${what}.amount`);
    return out;
  };
  const outputOut = (o, what) => {
    if (!isObj(o)) throw new TypeError(`${what}: expected an object`);
    return { lockingBytecode: bytesOut(o.lockingBytecode, `${what}.lockingBytecode`), valueSatoshis: uintOut(o.valueSatoshis, `${what}.valueSatoshis`), ...(o.token !== undefined ? { token: tokenOut(o.token, `${what}.token`) } : {}) };
  };
  const responseOut = (r) => {
    if (!isObj(r) || !Array.isArray(r.txs)) throw new TypeError('encode(): expected {txs: [...]}');
    return { txs: r.txs.map((t, i) => {
      if (!isObj(t) || !Array.isArray(t.unlockings)) throw new TypeError(`encode().txs[${i}]: expected {unlockings: [...]}`);
      return { unlockings: t.unlockings.map((u, j) => bytesOut(u, `encode().txs[${i}].unlockings[${j}]`)),
        ...(t.outputs !== undefined ? { outputs: Array.from(t.outputs, (o, j) => outputOut(o, `encode().txs[${i}].outputs[${j}]`)) } : {}) };
    }) };
  };
  // an access that Node's permission model denied (a file outside the entry directory, a native addon,
  // WASI, the inspector) and that the entry did not catch
  const denied = (e) => { if (e?.code === 'ERR_ACCESS_DENIED') post('violation', { __proto__: null, what: `a denied permission (${e.permission ?? 'unknown'})`, detail: '' + (e.resource ?? '') }); };
  const errOut = (e) => ({ message: String(e?.message ?? e).slice(0, 2000), code: typeof e?.code === 'string' ? e.code : undefined });

  // ---- run ----
  (async () => {
    let encode;
    try {
      const mod = await import(input.url);
      encode = mod.encode;
      if (typeof encode !== 'function') throw new TypeError('encode.mjs does not export a function named "encode"');
    } catch (e) {
      denied(e);
      post('fatal', { phase: 'import', ...errOut(e) });
      return;
    }
    post('loaded');
    for (let i = 0; i < input.requests.length; i++) {
      try {
        post('result', { i, value: responseOut(await encode(requestIn(input.requests[i]))) });
      } catch (e) {
        denied(e);
        post('error', { i, ...errOut(e) });
      }
    }
  })();
}

// ---- the main thread: no entry code runs here ----
const chunks = [];
for await (const c of process.stdin) chunks.push(c);
const input = JSON.parse(Buffer.concat(chunks).toString('utf8'));
const mark = '@@' + input.nonce + ' ';
// All of `data`, to a file descriptor that may be non-blocking: a line cut short would not be a protocol line.
const pause = new Int32Array(new SharedArrayBuffer(4));
const writeAll = (fd, data) => {
  const bytes = Buffer.from(data);
  for (let at = 0; at < bytes.length;) {
    try { at += fs.writeSync(fd, bytes, at); } catch (e) { if (e?.code !== 'EAGAIN') throw e; Atomics.wait(pause, 0, 0, 1); }
  }
};
const emit = (type, payload) => {
  // a payload that cannot be serialized (a forged message can hold anything) is sent as {}: the line
  // and its type still reach the parent
  let json = '';
  if (payload !== undefined) { try { json = ' ' + JSON.stringify(payload); } catch { json = ' {}'; } }
  writeAll(1, '\n' + mark + type + json + '\n');
};
const text = (x, max = 2000) => (typeof x === 'string' ? x : '').slice(0, max);
// A violation line is short enough for the kernel to write it in one piece (4,096 bytes: PIPE_BUF of
// a pipe, and far inside one buffer of the Unix socket that Node gives a child as stdout). Reason:
// entry code can write to descriptor 1 from its own thread while this thread writes (the permission
// model does not check a write to an open descriptor). It has no nonce, so it cannot write a protocol
// line, but bytes of it inside a longer line of this thread could cut that line in two, and the
// first of the two would not be read as a violation. A result line can be that long; a cut there
// changes the entry's own answer or ends the run. 100 + 500 characters are at most 3,600 bytes in
// JSON (6 per character); the test below is for a change of those numbers.
const ONE_WRITE = 4096;
const emitViolation = (what, detail) => {
  let line = '\n' + mark + 'violation ' + JSON.stringify({ what: text(what, 100), detail: text(detail, 500) }) + '\n';
  if (Buffer.byteLength(line) > ONE_WRITE) line = '\n' + mark + 'violation ' + JSON.stringify({ what: text(what, 100), detail: '' }) + '\n';
  if (Buffer.byteLength(line) > ONE_WRITE) line = '\n' + mark + 'violation {"what":"something the sandbox forbids","detail":""}\n';
  writeAll(1, line);
};
const errIn = (p) => ({ message: text(p?.message), ...(typeof p?.code === 'string' ? { code: text(p.code, 100) } : {}) });

const worker = new Worker(`(${entryThread})()`, {
  eval: true,
  workerData: { url: input.url, requests: input.requests },   // not the nonce
  // old generation: the limit of the entry. Young generation and stack: V8's usual sizes, fixed here.
  // The code range is left at V8's default: it is address space, and running out of it is a fatal error.
  resourceLimits: { maxOldGenerationSizeMb: input.memoryMb, maxYoungGenerationSizeMb: 48, stackSizeMb: 4 },
  stdout: true, stderr: true,   // copied below, not through process.stdout: that would mix into a protocol line
});
worker.stdout.on('data', (d) => writeAll(1, d));
worker.stderr.on('data', (d) => writeAll(2, d));
const end = (code) => process.exit(code);   // also stops the worker, whatever it is doing
let ready = false, loaded = false, next = 0;
worker.on('message', (m) => {
  // `m` may come from entry code (see the header): nothing in it is trusted
  const type = m?.type, p = m?.payload;
  if (type === 'ready' && !ready) { ready = true; emit('ready'); }
  else if (!ready) return;
  else if (type === 'violation') emitViolation(p?.what, p?.detail);
  else if (type === 'fatal' && !loaded) { emit('fatal', { phase: 'import', ...errIn(p) }); end(0); }
  else if (type === 'loaded' && !loaded) { loaded = true; emit('loaded'); if (input.requests.length === 0) { emit('done'); end(0); } }
  else if ((type === 'result' || type === 'error') && loaded && p?.i === next) {
    emit(type, type === 'result' ? { i: next, value: p.value } : { i: next, ...errIn(p) });
    next += 1;
    if (next === input.requests.length) { emit('done'); end(0); }
  }
});
worker.on('error', (e) => {
  // the heap limit, or an exception that nothing in the worker caught (the parent reads stderr)
  if (ready && e?.code === 'ERR_WORKER_OUT_OF_MEMORY') { emit('oom'); end(0); }
  try { writeAll(2, text(String(e?.stack ?? e)) + '\n'); } catch { /* stderr is gone */ }
  end(1);
});
// the worker ended before its last answer: entry code called process.exit(), or left nothing to wait for.
// (process.exit() in a worker ends the thread only. The process ends here, with the same code.)
worker.on('exit', (code) => end(code));
