// sandbox-child.mjs: the program that runs inside the encoder sandbox (src/stark/sandbox.ts).
// The harness passes this source to `node --permission --input-type=module -e`, so the child needs no
// read access outside the entry directory. It must not import anything but Node built-ins.
//
// stdin:  one JSON document {nonce, url, requests: [{proofHex, publicValues, outputs}]}
// stdout: protocol lines "@@<nonce> <type> <json>\n" (anything else on stdout is ignored by the parent)
//   ready                guards installed, before any entry code is loaded
//   loaded               encode.mjs imported and `encode` found
//   result  {i, value}   request i returned
//   error   {i, message, code}   request i threw or returned something that cannot be serialized
//   violation {what, detail}     entry code tried something the sandbox forbids
//   fatal   {phase, message, code}
//   done
//
// The guards below record an attempt and throw. They are how an attempt is reported, also when the
// entry catches the exception. They are not the barrier: entry code runs in this same process and can
// undo them. The barrier is the process sandbox (bubblewrap) and Node's permission model.
import fs from 'node:fs';
import { syncBuiltinESMExports } from 'node:module';

const chunks = [];
for await (const c of process.stdin) chunks.push(c);
const input = JSON.parse(Buffer.concat(chunks).toString('utf8'));
const mark = '@@' + input.nonce + ' ';
// Bound now, before any entry code runs: entry code can replace `fs.writeSync` on the module object, and
// a lookup at call time would hand it every protocol line (the nonce, and the chance to drop a violation).
// The same for JSON.stringify. A payload that cannot be serialized (entry code can add a throwing
// `toJSON` to Object.prototype) is sent as {}: the line and its type still reach the parent.
const writeSync = fs.writeSync.bind(fs);
const stringify = JSON.stringify;
const emit = (type, payload) => {
  let text = '';
  if (payload !== undefined) { try { text = ' ' + stringify(payload); } catch { text = ' {}'; } }
  writeSync(1, '\n' + mark + type + text + '\n');
};

// ---- guards ----
const violation = (what, detail) => {
  emit('violation', { __proto__: null, what, detail: '' + (detail ?? '') });   // no prototype: no toJSON to inherit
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
emit('ready');   // a failure above ends the process without this line: the parent reports the sandbox, not the entry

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
const denied = (e) => { if (e?.code === 'ERR_ACCESS_DENIED') emit('violation', { __proto__: null, what: `a denied permission (${e.permission ?? 'unknown'})`, detail: '' + (e.resource ?? '') }); };
const errOut = (e) => ({ message: String(e?.message ?? e).slice(0, 2000), code: typeof e?.code === 'string' ? e.code : undefined });

// ---- run ----
let encode;
try {
  const mod = await import(input.url);
  encode = mod.encode;
  if (typeof encode !== 'function') throw new TypeError('encode.mjs does not export a function named "encode"');
} catch (e) {
  denied(e);
  emit('fatal', { phase: 'import', ...errOut(e) });
  process.exit(0);
}
emit('loaded');
for (let i = 0; i < input.requests.length; i++) {
  try {
    emit('result', { i, value: responseOut(await encode(requestIn(input.requests[i]))) });
  } catch (e) {
    denied(e);
    emit('error', { i, ...errOut(e) });
  }
}
emit('done');
process.exit(0);
