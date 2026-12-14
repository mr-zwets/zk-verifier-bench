// open-prover-child.mjs: sandboxed child runner for open-system provers (src/stark/open-prover.ts).
// Supports both `prover/prover.wasm` (WASI Preview 1 with deterministic clock/random stubs and
// in-memory stdio so it works on a read-only root) and `prover/prover.mjs` (pure ESM JavaScript).
//
// stdin:  one JSON document { nonce, kind: 'wasm' | 'js', proverPath, proverUrl, memoryMb, maxOutputBytes, calls }
// stdout: protocol lines "@@<nonce> <type> <json>\n"
//   ready, loaded, result {i, value}, error {i, message, code}, violation {what, detail}, fatal, oom, done
import fs from 'node:fs';
import { Worker } from 'node:worker_threads';

function proverThread() {
  const { parentPort, workerData: input } = process.getBuiltinModule('node:worker_threads');
  const { syncBuiltinESMExports } = process.getBuiltinModule('node:module');
  const postMessage = parentPort.postMessage.bind(parentPort);
  const post = (type, payload) => {
    try { postMessage({ type, payload }); } catch { postMessage({ type }); }
  };

  // ---- guards (same set as sandbox-child.mjs) ----
  const violation = (what, detail) => {
    post('violation', { __proto__: null, what, detail: '' + (detail ?? '') });
    const e = new Error(`sandbox: ${what} is not allowed`);
    e.code = 'ERR_STARK_SANDBOX';
    return e;
  };
  const block = (object, name, what) => {
    if (object && typeof object[name] === 'function') {
      object[name] = function blocked(...args) {
        throw violation(what, name + (typeof args[0] === 'string' || typeof args[0] === 'number' ? ' ' + args[0] : ''));
      };
    }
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
  post('ready');

  const runWasmCall = async (compiled, cmd, payload, maxOutputBytes) => {
    const { WASI } = process.getBuiltinModule('node:wasi');
    const wasi = new WASI({ version: 'preview1', args: ['prover.wasm', cmd], preopens: {}, returnOnExit: true });
    const stdinBuf = Buffer.from(JSON.stringify(payload), 'utf8');
    let stdinOff = 0;
    const stdoutChunks = [];
    const stderrChunks = [];
    let stdoutLen = 0;
    let stderrLen = 0;
    let memory = null;

    const getView = () => {
      if (!memory) throw new Error('WASM module does not export linear memory');
      return new DataView(memory.buffer);
    };
    const getBytes = () => {
      if (!memory) throw new Error('WASM module does not export linear memory');
      return new Uint8Array(memory.buffer);
    };

    const baseImport = wasi.wasiImport;
    const wrapped = {
      ...baseImport,
      clock_time_get(_clockId, _precision, timePtr) {
        getView().setBigUint64(timePtr, 0n, true);
        return 0;
      },
      clock_res_get(_clockId, resPtr) {
        getView().setBigUint64(resPtr, 1_000_000n, true);
        return 0;
      },
      random_get() {
        return 52; // ENOSYS: OS randomness refused for determinism (OPEN-SYSTEM-WHIR.md §3.3)
      },
      fd_read(fd, iovsPtr, iovsLen, nreadPtr) {
        if (fd !== 0) return 8; // EBADF
        const view = getView();
        const mem = getBytes();
        let total = 0;
        for (let i = 0; i < iovsLen; i++) {
          const ptr = view.getUint32(iovsPtr + i * 8, true);
          const len = view.getUint32(iovsPtr + i * 8 + 4, true);
          const avail = stdinBuf.length - stdinOff;
          if (avail <= 0) break;
          const take = Math.min(len, avail);
          mem.set(stdinBuf.subarray(stdinOff, stdinOff + take), ptr);
          stdinOff += take;
          total += take;
          if (take < len) break;
        }
        view.setUint32(nreadPtr, total, true);
        return 0;
      },
      fd_write(fd, iovsPtr, iovsLen, nwrittenPtr) {
        if (fd !== 1 && fd !== 2) return 8; // EBADF
        const view = getView();
        const mem = getBytes();
        let total = 0;
        for (let i = 0; i < iovsLen; i++) {
          const ptr = view.getUint32(iovsPtr + i * 8, true);
          const len = view.getUint32(iovsPtr + i * 8 + 4, true);
          const copy = Buffer.from(mem.subarray(ptr, ptr + len));
          if (fd === 1) {
            stdoutLen += len;
            if (stdoutLen > maxOutputBytes) return 27; // EFBIG
            stdoutChunks.push(copy);
          } else {
            stderrLen += len;
            if (stderrLen <= 16384) stderrChunks.push(copy);
          }
          total += len;
        }
        view.setUint32(nwrittenPtr, total, true);
        return 0;
      },
    };

    const instance = await WebAssembly.instantiate(compiled, { wasi_snapshot_preview1: wrapped });
    memory = instance.exports.memory;
    const exitCode = wasi.start(instance);
    const stderrText = Buffer.concat(stderrChunks).toString('utf8').trim();
    if (exitCode !== 0) {
      if (cmd === 'defects') return { unsupported: true, why: stderrText || `exit ${exitCode}` };
      throw new Error(`prover.wasm ${cmd} exited with code ${exitCode}${stderrText ? `: ${stderrText}` : ''}`);
    }
    const stdoutText = Buffer.concat(stdoutChunks).toString('utf8').trim();
    try {
      return JSON.parse(stdoutText);
    } catch {
      throw new Error(`prover.wasm ${cmd} stdout is not valid JSON`);
    }
  };

  (async () => {
    if (input.kind === 'wasm') {
      const nodeFs = process.getBuiltinModule('node:fs');
      let compiled;
      try {
        const bytes = nodeFs.readFileSync(input.proverPath);
        compiled = await WebAssembly.compile(bytes);
      } catch (e) {
        post('fatal', { phase: 'load', message: e?.message ?? String(e), code: e?.code });
        return;
      }
      post('loaded', { hasDefects: true });
      for (let i = 0; i < input.calls.length; i++) {
        const c = input.calls[i];
        try {
          const value = await runWasmCall(compiled, c.cmd, c.payload, input.maxOutputBytes);
          post('result', { i, value });
        } catch (e) {
          post('error', { i, message: e?.message ?? String(e), code: e?.code });
        }
      }
      post('done');
      return;
    }

    let mod;
    try {
      mod = await import(input.proverUrl);
    } catch (e) {
      post('fatal', { phase: 'load', message: e?.message ?? String(e), code: e?.code });
      return;
    }
    if (typeof mod.prove !== 'function' || typeof mod.verify !== 'function') {
      post('fatal', { phase: 'load', message: 'prover/prover.mjs must export functions "prove" and "verify"' });
      return;
    }
    const hasDefects = typeof mod.defects === 'function';
    post('loaded', { hasDefects });
    for (let i = 0; i < input.calls.length; i++) {
      const c = input.calls[i];
      try {
        if (c.cmd === 'defects' && !hasDefects) {
          post('result', { i, value: { unsupported: true } });
          continue;
        }
        const fn = mod[c.cmd];
        if (typeof fn !== 'function') throw new Error(`prover/prover.mjs does not export "${c.cmd}"`);
        const value = await fn(c.payload);
        post('result', { i, value });
      } catch (e) {
        post('error', { i, message: e?.message ?? String(e), code: e?.code });
      }
    }
    post('done');
  })().catch((e) => {
    post('fatal', { phase: 'runtime', message: e?.message ?? String(e), code: e?.code });
  });
}

// ---- main thread ----
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const mark = '@@' + input.nonce + ' ';
const writeAll = (fd, buf) => {
  for (let off = 0; off < buf.length;) {
    try {
      off += fs.writeSync(fd, buf, off, buf.length - off);
    } catch (e) {
      if (e?.code !== 'EAGAIN') throw e;
    }
  }
};
const send = (type, payload) => {
  const line = mark + type + (payload === undefined ? '' : ' ' + JSON.stringify(payload)) + '\n';
  writeAll(1, Buffer.from(line, 'utf8'));
};

const worker = new Worker(`(${proverThread.toString()})();`, {
  eval: true,
  workerData: {
    kind: input.kind,
    proverPath: input.proverPath,
    proverUrl: input.proverUrl,
    maxOutputBytes: input.maxOutputBytes,
    calls: input.calls,
  },
  resourceLimits: { maxOldGenerationSizeMb: input.memoryMb },
});
let ready = false, loaded = false, done = false, next = 0;
worker.on('message', (m) => {
  if (!m || typeof m !== 'object') return;
  const { type, payload } = m;
  if (type === 'ready') { if (!ready) { ready = true; send('ready'); } }
  else if (type === 'loaded') { if (ready && !loaded) { loaded = true; send('loaded', payload); } }
  else if (type === 'result' && loaded && payload?.i === next && next < input.calls.length) { next += 1; send('result', payload); }
  else if (type === 'error' && loaded && payload?.i === next && next < input.calls.length) { next += 1; send('error', payload); }
  else if (type === 'violation') send('violation', { what: String(payload?.what ?? ''), detail: String(payload?.detail ?? '') });
  else if (type === 'fatal') send('fatal', { phase: String(payload?.phase ?? ''), message: String(payload?.message ?? ''), ...(typeof payload?.code === 'string' ? { code: payload.code } : {}) });
  else if (type === 'done') { done = true; send('done'); }
});
worker.on('error', (e) => {
  if (e?.code === 'ERR_WORKER_OUT_OF_MEMORY') { send('oom'); process.exit(0); }
  send('fatal', { phase: loaded ? 'call' : 'load', message: e?.message ?? String(e), ...(typeof e?.code === 'string' ? { code: e.code } : {}) });
  process.exit(0);
});
worker.on('exit', (code) => {
  if (!done) process.exit(code || 0);
});
