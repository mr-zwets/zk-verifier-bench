#!/usr/bin/env node
/**
 * stark-opcost-bounds.mjs — Rigorous Worst-Case Op-Cost & Transaction-Complexity Bound Analyzer
 * for BCH 2026 STARK verifier submissions (`stark-plan-v1`).
 *
 * Works on ANY STARK submission directory (e.g. d28-p2-1tx-cap5, b28-p1-1tx-cap5,
 * layout-a-1tx-cap5) without modifying any repository files.
 *
 * Usage:
 *   node tools/stark-opcost-bounds.mjs <submission-dir> [--vectors <vec-dir>] [--libauth <path>] [--limit N] [--json <out.json>] [--md <out.md>]
 *   pnpm stark:bounds stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5
 *
 * Capabilities:
 *  1. Empirical measurement across all public vectors (24 vectors) using patched BCH 2026
 *     libauth (including OP_DEFINE body-byte charge): min, mean, max, std, spread per input,
 *     exact 5-component decomposition, per-opcode variance attribution, and trace invariance check.
 *  2. Sound Interval + Max-Byte-Width CashVM Abstract Interpreter:
 *     - Treats all non-code unlocking bytes (proof/witness items) as arbitrary symbolic bytes
 *       of their script-enforced fixed lengths.
 *     - Tracks exact constants, sound BigInt intervals [lo, hi], byte-length intervals [minLen, maxLen],
 *       unsigned-zero-tail tags, and complementary split-slice pairs across every CashVM BCH 2026 opcode,
 *       OP_DEFINE/OP_INVOKE, OP_BEGIN/OP_UNTIL, symbolic OP_IF/OP_NOTIF (exploring both branches and
 *       joining), and symbolic OP_ROLL/OP_PICK/OP_SPLIT (exact worst-case join over all feasible indices).
 *     - Self-verifies against libauth: confirms exact 0-diff concrete-mode parity on every input
 *       and 0 soundness violations across all public vectors.
 *  3. Exact HEAD CTX transaction-complexity trade-off curve for P2PKH, P2SH32, CashToken
 *     (FT-only, 8 B NFT+FT, 40 B NFT+FT, 128 B max NFT+FT), and OP_RETURN (34 B / 80 B / 223 B max),
 *     with worst-case 8-byte satoshi/token amounts, computing exact maximum supported outputs under
 *     BOTH measured max and analytical worst-case HEAD bounds against all three CashVM ceilings
 *     (HEAD op-cost budget, 10,000 B stack-item limit, 100,000 B standard tx limit).
 */
import { existsSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const benchRoot = resolve(fileURLToPath(new URL('..', import.meta.url)));

// ============================================================================
// CLI & paths
// ============================================================================
const argv = process.argv.slice(2);
function getOpt(flag, def = null) {
  const i = argv.indexOf(flag);
  if (i < 0) return def;
  const v = argv[i + 1];
  argv.splice(i, 2);
  return v;
}
const vecDirArg = getOpt('--vectors');
const libauthArg = resolve(getOpt('--libauth', join(benchRoot, 'node_modules/@bitauth/libauth/build/index.js')));
const jsonOut = getOpt('--json');
const mdOut = getOpt('--md');
const limitArg = getOpt('--limit');
const subDir = resolve(argv[0] ?? join(benchRoot, 'stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5'));

const libauth = await import(pathToFileURL(libauthArg).href);
const opcodesPath = resolve(libauthArg, '../lib/vm/instruction-sets/bch/2026/bch-2026-opcodes.js');
const { OpcodesBch2026 } = await import(pathToFileURL(opcodesPath).href);

const BCH2026_NAMES = {
  0x65: 'OP_BEGIN', 0x66: 'OP_UNTIL', 0x89: 'OP_DEFINE', 0x8a: 'OP_INVOKE',
  0x8d: 'OP_LSHIFTNUM', 0x8e: 'OP_RSHIFTNUM', 0x98: 'OP_LSHIFTBIN', 0x99: 'OP_RSHIFTBIN',
  0x82: 'OP_SIZE', 0x83: 'OP_INVERT',
};
const OP_NAMES = {};
for (const [k, v] of Object.entries(OpcodesBch2026)) {
  if (typeof v === 'number' && !(v in OP_NAMES)) OP_NAMES[v] = k;
}
Object.assign(OP_NAMES, BCH2026_NAMES);
const opName = (op) => (op <= 0x4e ? (op === 0 ? 'OP_0' : 'PUSH') : (OP_NAMES[op] ?? `0x${op.toString(16)}`));

const hexToBytes = (h) => Uint8Array.from(Buffer.from(h, 'hex'));
const bytesToHex = (b) => Buffer.from(b).toString('hex');
const bytesEq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);

// ============================================================================
// Load submission & locate public vectors
// ============================================================================
const plan = JSON.parse(readFileSync(join(subDir, 'plan.json'), 'utf8'));
const layout = existsSync(join(subDir, 'layout.json')) ? JSON.parse(readFileSync(join(subDir, 'layout.json'), 'utf8')) : null;
const { encode } = await import(pathToFileURL(join(subDir, 'encode.mjs')).href);
const codeMap = new Map(plan.code.map((c) => [c.name, hexToBytes(readFileSync(join(subDir, c.file), 'utf8').trim())]));
const blobSet = new Set(plan.code.filter((c) => c.name !== 'R').map((c) => bytesToHex(codeMap.get(c.name))));

function findVectorsDir(setName) {
  if (vecDirArg) return resolve(vecDirArg);
  const direct = join(benchRoot, 'stark/statements/private-spend/vectors', setName);
  if (existsSync(direct) && existsSync(join(direct, '00.json'))) return direct;

  let pinnedProverPrefix = null;
  const benchJsonPath = join(benchRoot, 'stark/benchmark.json');
  if (existsSync(benchJsonPath)) {
    try {
      const benchJson = JSON.parse(readFileSync(benchJsonPath, 'utf8'));
      if (benchJson?.prover?.srcSha256) pinnedProverPrefix = String(benchJson.prover.srcSha256).slice(0, 16);
    } catch { /* ignore */ }
  }

  for (const cacheSets of [join(benchRoot, '.cache/stark/sets'), join(benchRoot, '.cache/sets')]) {
    if (!existsSync(cacheSets)) continue;
    const hashes = readdirSync(cacheSets).sort().reverse();
    if (pinnedProverPrefix && hashes.includes(pinnedProverPrefix)) {
      hashes.splice(hashes.indexOf(pinnedProverPrefix), 1);
      hashes.unshift(pinnedProverPrefix);
    }
    for (const h of hashes) {
      const cand = join(cacheSets, h, setName, 'vectors', setName);
      if (existsSync(cand) && existsSync(join(cand, '00.json'))) return cand;
    }
  }
  throw new Error(`Could not locate public vectors for set "${setName}". Pass --vectors <dir> or run pnpm stark:vectors --declared "${setName}".`);
}

const vecDir = findVectorsDir(plan.set);
let vecFiles = readdirSync(vecDir).filter((f) => /^\d{2}\.json$/.test(f)).sort();
if (limitArg) vecFiles = vecFiles.slice(0, Number(limitArg));
if (vecFiles.length === 0) throw new Error(`No numbered vector files (00.json..23.json) in ${vecDir}`);

function outputFromJson(o) {
  return {
    lockingBytecode: hexToBytes(o.lockingBytecode),
    valueSatoshis: BigInt(o.valueSatoshis),
    ...(o.token ? {
      token: {
        amount: BigInt(o.token.amount ?? '0'),
        category: hexToBytes(o.token.category),
        ...(o.token.capability !== undefined ? { nft: { capability: o.token.capability, commitment: hexToBytes(o.token.commitment ?? '') } } : {}),
      },
    } : {}),
  };
}

function wrapCode(code, wrap) {
  return wrap === 'p2s' ? code : Uint8Array.from([0xaa, 0x20, ...libauth.hash256(code), 0x87]);
}

function buildTxForVector(vec, customOutputs = null) {
  const outputs = (customOutputs ?? vec.outputs.map(outputFromJson));
  const encoded = encode({ proof: hexToBytes(vec.proofHex), publicValues: vec.publicValues, outputs: vec.outputs });
  const carrier = plan.funding.findIndex((f) => f.statementTokens);
  const stmtToken = outputs.find((o) => o.token)?.token;
  const sourceOutputs = plan.funding.map((f, i) => ({
    lockingBytecode: wrapCode(codeMap.get(f.code), f.wrap),
    valueSatoshis: BigInt(f.valueSats),
    ...(i === carrier && stmtToken ? { token: stmtToken } : {}),
  }));
  const tx = {
    version: 2,
    locktime: 0,
    inputs: encoded.txs[0].unlockings.map((u, i) => ({
      outpointTransactionHash: new Uint8Array(32),
      outpointIndex: i,
      sequenceNumber: 0xffffffff,
      unlockingBytecode: Uint8Array.from(u),
    })),
    outputs,
  };
  return { tx, sourceOutputs, encodedBytes: libauth.encodeTransaction(tx) };
}

function roleNameForInput(i, numInputs) {
  const mfin = Boolean(layout?.mergeFin ?? layout?.mfin ?? layout?.opt?.mfin);
  const nc = layout?.nc ?? null;
  if (i === 0) return mfin ? 'HEAD+FIN' : 'HEAD';
  if (nc !== null) {
    if (i <= nc) return `CODE ${i}`;
    if (!mfin && i === nc + 1) return 'FIN';
    const qBase = mfin ? nc + 1 : nc + 2;
    const qIdx = i - qBase;
    const qRange = layout?.txs?.[0]?.qry?.[qIdx];
    return qRange ? `QRY ${qIdx} [${qRange[0]}..${qRange[1]})` : `QRY ${qIdx}`;
  }
  return `IN ${i}/${numInputs}`;
}

// ============================================================================
// Part 1: Empirical profiling across all public vectors
// ============================================================================
console.error(`[1/3] Profiling ${plan.id} across ${vecFiles.length} public vectors from ${vecDir}...`);

const baseIsStd = libauth.createInstructionSetBch2026(true);
const baseIsCons = libauth.createInstructionSetBch2026(false);
const vmCons = libauth.createVirtualMachine(baseIsCons);

let curTraceOps = null;
let curOpCostByOp = null;
let curDefineBytes = 0;
let curDataPushBytes = 0;
let curRuntimePushBytes = 0;

const wrappedOpsStd = {};
for (const [opStr, fn] of Object.entries(baseIsStd.operations)) {
  const op = Number(opStr);
  wrappedOpsStd[op] = (state) => {
    const active = state.controlStack.every((x) => x !== false);
    const bArith = state.metrics.arithmeticCost;
    const bPush = state.metrics.stackPushedBytes;
    const bHash = state.metrics.hashDigestIterations;
    const next = fn(state);
    if (curOpCostByOp) {
      const dEval = 1; // libauth increments evaluatedInstructionCount in vm.step() outside fn(state)
      const dArith = next.metrics.arithmeticCost - bArith;
      const dPush = next.metrics.stackPushedBytes - bPush;
      const dHash = next.metrics.hashDigestIterations - bHash;
      const nm = opName(op);
      const dTotal = dEval * 100 + dArith + dPush + dHash * 192;
      let e = curOpCostByOp.get(nm);
      if (!e) { e = { count: 0, base: 0, arith: 0, push: 0, hash: 0, total: 0 }; curOpCostByOp.set(nm, e); }
      e.count += dEval;
      e.base += dEval * 100;
      e.arith += dArith;
      e.push += dPush;
      e.hash += dHash * 192;
      e.total += dTotal;
      if (op === 0x89) curDefineBytes += dPush;
      else if (op <= 0x60) curDataPushBytes += dPush;
      else curRuntimePushBytes += dPush;
      if (curTraceOps && active) curTraceOps.push(op);
    }
    return next;
  };
}
const vmStdProf = libauth.createVirtualMachine({ ...baseIsStd, operations: wrappedOpsStd });

const vectors = vecFiles.map((f) => JSON.parse(readFileSync(join(vecDir, f), 'utf8')));
const numInputs = plan.txs[0].inputs.length;
const perInputRuns = Array.from({ length: numInputs }, () => []);
const perInputOpMaps = Array.from({ length: numInputs }, () => []);
const traceSignatures = Array.from({ length: numInputs }, () => new Map());

const builtVectors = [];
for (let vi = 0; vi < vectors.length; vi++) {
  const vec = vectors[vi];
  const built = buildTxForVector(vec);
  builtVectors.push(built);
  const outKey = `n=${vec.outputs.length},tok=${vec.outputs.some((o) => !!o.token) ? 1 : 0}`;
  for (let i = 0; i < numInputs; i++) {
    curTraceOps = [];
    curOpCostByOp = new Map();
    curDefineBytes = 0;
    curDataPushBytes = 0;
    curRuntimePushBytes = 0;
    const prog = { inputIndex: i, sourceOutputs: built.sourceOutputs, transaction: built.tx };
    const stStd = vmStdProf.evaluate(prog);
    const stCons = vmCons.evaluate(prog);
    const okStd = vmStdProf.stateSuccess(stStd) === true;
    const okCons = vmCons.stateSuccess(stCons) === true;
    if (!okStd || !okCons) {
      throw new Error(`Vector ${vecFiles[vi]} input ${i} FAILED: std=${okStd ? 'ok' : stStd.error} cons=${okCons ? 'ok' : stCons.error}`);
    }
    const m = stStd.metrics;
    const unlLen = built.tx.inputs[i].unlockingBytecode.length;
    const budget = (41 + unlLen) * 800;
    if (budget !== m.maximumOperationCost) throw new Error(`Budget mismatch: ${budget} vs ${m.maximumOperationCost}`);
    perInputRuns[i].push({
      vector: vecFiles[vi],
      outputProfile: outKey,
      numOutputs: vec.outputs.length,
      unlockingBytes: unlLen,
      budget,
      opCostStd: m.operationCost,
      opCostCons: stCons.metrics.operationCost,
      pctStd: (100 * m.operationCost) / budget,
      evalCount: m.evaluatedInstructionCount,
      baseCost: m.evaluatedInstructionCount * 100,
      hashIters: m.hashDigestIterations,
      hashCostStd: m.hashDigestIterations * 192,
      arithCost: m.arithmeticCost,
      stackPushedBytes: m.stackPushedBytes,
      defineBytes: curDefineBytes,
      dataPushBytes: curDataPushBytes,
      runtimePushBytes: curRuntimePushBytes,
      activeOps: curTraceOps.length,
    });
    perInputOpMaps[i].push(curOpCostByOp);
    let h = 2166136261n;
    for (const op of curTraceOps) h = ((h ^ BigInt(op)) * 16777619n) & 0xffffffffffffffffn;
    const tk = i === 0 ? outKey : 'all';
    if (!traceSignatures[i].has(tk)) traceSignatures[i].set(tk, new Set());
    traceSignatures[i].get(tk).add(`${curTraceOps.length}:${h.toString(16)}`);
  }
}

function stats(arr) {
  const n = arr.length;
  const min = Math.min(...arr);
  const max = Math.max(...arr);
  const mean = arr.reduce((a, b) => a + b, 0) / n;
  const variance = arr.reduce((a, b) => a + (b - mean) ** 2, 0) / n;
  return { n, min, max, mean, std: Math.sqrt(variance), spread: max - min };
}

const empiricalSummary = perInputRuns.map((runs, i) => {
  const p0Runs = runs.filter((r) => r.numOutputs === 1);
  const opNamesSet = new Set();
  for (const mp of perInputOpMaps[i]) for (const k of mp.keys()) opNamesSet.add(k);
  const opcodeBreakdown = [];
  for (const nm of opNamesSet) {
    const vals = perInputOpMaps[i].map((mp) => mp.get(nm)?.total ?? 0);
    const cnts = perInputOpMaps[i].map((mp) => mp.get(nm)?.count ?? 0);
    const ariths = perInputOpMaps[i].map((mp) => mp.get(nm)?.arith ?? 0);
    const pushs = perInputOpMaps[i].map((mp) => mp.get(nm)?.push ?? 0);
    const st = stats(vals);
    opcodeBreakdown.push({
      op: nm,
      countMin: Math.min(...cnts),
      countMax: Math.max(...cnts),
      totalMin: st.min,
      totalMean: st.mean,
      totalMax: st.max,
      spread: st.spread,
      arithSpread: Math.max(...ariths) - Math.min(...ariths),
      pushSpread: Math.max(...pushs) - Math.min(...pushs),
    });
  }
  opcodeBreakdown.sort((a, b) => b.spread - a.spread || b.totalMax - a.totalMax);
  const invCheck = Object.fromEntries([...traceSignatures[i].entries()].map(([k, s]) => [k, { distinctTraces: s.size, traces: [...s] }]));
  return {
    input: i,
    role: roleNameForInput(i, numInputs),
    unlockingBytes: runs[0].unlockingBytes,
    budget: runs[0].budget,
    opCost: stats(runs.map((r) => r.opCostStd)),
    opCostProfile0: p0Runs.length ? stats(p0Runs.map((r) => r.opCostStd)) : null,
    pctMin: Math.min(...runs.map((r) => r.pctStd)),
    pctMean: runs.reduce((a, b) => a + b.pctStd, 0) / runs.length,
    pctMax: Math.max(...runs.map((r) => r.pctStd)),
    evalCount: stats(runs.map((r) => r.evalCount)),
    hashIters: stats(runs.map((r) => r.hashIters)),
    arithCost: stats(runs.map((r) => r.arithCost)),
    stackPushedBytes: stats(runs.map((r) => r.stackPushedBytes)),
    defineBytes: runs[0].defineBytes,
    dataPushBytes: runs[0].dataPushBytes,
    runtimePushBytes: stats(runs.map((r) => r.runtimePushBytes)),
    traceInvariance: invCheck,
    opcodeVariance: opcodeBreakdown.filter((x) => x.spread > 0 || x.totalMax > 20000),
  };
});

// ============================================================================
// Part 2: Sound Interval + Max-Byte-Width CashVM Abstract Interpreter
// ============================================================================
console.error(`[2/3] Running sound interval + max-byte-width CashVM abstract interpreter on all ${numInputs} inputs...`);

function vmNumberByteLen(v) {
  if (v === 0n) return 0;
  let abs = v < 0n ? -v : v;
  let bytes = 0;
  let lastByte = 0;
  while (abs > 0n) {
    lastByte = Number(abs & 0xffn);
    abs >>= 8n;
    bytes++;
  }
  return (lastByte & 0x80) !== 0 ? bytes + 1 : bytes;
}

function intervalMaxLen(lo, hi) {
  return Math.max(vmNumberByteLen(lo), vmNumberByteLen(hi));
}

function intervalMinLen(lo, hi) {
  if (lo <= 0n && hi >= 0n) return 0;
  return Math.min(vmNumberByteLen(lo), vmNumberByteLen(hi));
}

const absExact = (bytes) => {
  const b = Uint8Array.from(bytes);
  let num = null;
  if (b.length <= 10000) {
    const v = libauth.vmNumberToBigInt(b, { maximumVmNumberByteLength: 10000, requireMinimalEncoding: true });
    if (typeof v === 'bigint') num = v;
  }
  return {
    exact: b,
    minLen: b.length,
    maxLen: b.length,
    lo: num,
    hi: num,
    tailByte: b.length > 0 ? b[b.length - 1] : null,
  };
};

const absNumExact = (v) => absExact(libauth.bigIntToVmNumber(v));

const absNumInterval = (lo, hi) => {
  if (lo === hi) return absNumExact(lo);
  return {
    exact: null,
    minLen: intervalMinLen(lo, hi),
    maxLen: intervalMaxLen(lo, hi),
    lo,
    hi,
    tailByte: null,
  };
};

const absSymBytes = (minLen, maxLen, tailByte = null) => ({
  exact: null,
  minLen,
  maxLen,
  lo: null,
  hi: null,
  tailByte: minLen >= 1 ? tailByte : null,
});

function absToNumInterval(a) {
  if (a.lo !== null && a.hi !== null) return [a.lo, a.hi];
  if (a.exact !== null) {
    const v = libauth.vmNumberToBigInt(a.exact, { maximumVmNumberByteLength: 10000, requireMinimalEncoding: false });
    if (typeof v !== 'bigint') throw new Error(`Invalid VM number in exact bytes len=${a.exact.length}`);
    return [v, v];
  }
  if (a.maxLen === 0) return [0n, 0n];
  if (a.tailByte === 0x00 && a.minLen === a.maxLen) {
    const hi = (1n << BigInt(8 * (a.maxLen - 1))) - 1n;
    return [0n, hi];
  }
  const m = (1n << BigInt(8 * a.maxLen - 1)) - 1n;
  return [-m, m];
}

function absJoin(a, b) {
  if (a.exact && b.exact && bytesEq(a.exact, b.exact)) return a;
  let lo = null, hi = null;
  if (a.lo !== null && b.lo !== null) {
    lo = a.lo < b.lo ? a.lo : b.lo;
    hi = a.hi > b.hi ? a.hi : b.hi;
  }
  const minLen = Math.min(a.minLen, b.minLen);
  const maxLen = Math.max(a.maxLen, b.maxLen);
  const tailByte = (minLen >= 1 && a.tailByte !== null && a.tailByte === b.tailByte) ? a.tailByte : null;
  return { exact: null, minLen, maxLen, lo, hi, tailByte };
}

function absTruthy(a) {
  if (a.exact !== null) return libauth.stackItemIsTruthy(a.exact) ? 'true' : 'false';
  if (a.lo !== null && a.hi !== null) {
    if (a.lo > 0n || a.hi < 0n) return 'true';
    if (a.lo === 0n && a.hi === 0n) return 'false';
  }
  if (a.maxLen === 0) return 'false';
  return 'unknown';
}

function hashItersForLen(len) {
  return 1 + Math.floor((len + 8) / 64);
}

function runAbstractInput(inputIndex, tx, sourceOutputs, { standard = true, concreteMode = false, worstCaseOutputNums = false } = {}) {
  const hashWeight = standard ? 192 : 64;
  const unlBytes = tx.inputs[inputIndex].unlockingBytecode;
  const lockBytes = sourceOutputs[inputIndex].lockingBytecode;
  const unlIns = libauth.decodeAuthenticationInstructions(unlBytes);
  const lockIns = libauth.decodeAuthenticationInstructions(lockBytes);

  function makeSymbolicUnlocking(rawUnl) {
    if (concreteMode) return { bytes: Uint8Array.from(rawUnl), known: new Uint8Array(rawUnl.length).fill(1) };
    const ins = libauth.decodeAuthenticationInstructions(rawUnl);
    const known = new Uint8Array(rawUnl.length);
    let pos = 0;
    for (const inst of ins) {
      const enc = libauth.encodeAuthenticationInstruction(inst);
      const dataLen = inst.data ? inst.data.length : 0;
      const hdrLen = enc.length - dataLen;
      for (let k = 0; k < hdrLen; k++) known[pos + k] = 1;
      if (inst.data && blobSet.has(bytesToHex(inst.data))) {
        for (let k = 0; k < dataLen; k++) known[pos + hdrLen + k] = 1;
      }
      pos += enc.length;
    }
    return { bytes: Uint8Array.from(rawUnl), known };
  }

  const symUnls = tx.inputs.map((inp) => makeSymbolicUnlocking(inp.unlockingBytecode));

  function absMasked(bytes, known) {
    if (known.every((k) => k === 1)) return absExact(bytes);
    const n = bytes.length;
    return {
      exact: null,
      minLen: n,
      maxLen: n,
      lo: null,
      hi: null,
      tailByte: n > 0 && known[n - 1] === 1 ? bytes[n - 1] : null,
      masked: { bytes, known },
    };
  }

  let nextSplitId = 1;
  const state = {
    stack: [],
    altStack: [],
    controlStack: [],
    fnTable: new Map(),
    evalCount: 0,
    arithCost: 0,
    stackPushedBytes: 0,
    hashIters: 0,
    defineBytes: 0,
    opBreakdown: new Map(),
    symbolicEvents: [],
  };

  function charge(nm, dBase, dArith, dPush, dHash) {
    state.evalCount += dBase / 100;
    state.arithCost += dArith;
    state.stackPushedBytes += dPush;
    state.hashIters += dHash;
    let e = state.opBreakdown.get(nm);
    if (!e) { e = { count: 0, base: 0, arith: 0, push: 0, hash: 0, total: 0 }; state.opBreakdown.set(nm, e); }
    e.count += dBase / 100;
    e.base += dBase;
    e.arith += dArith;
    e.push += dPush;
    e.hash += dHash * hashWeight;
    e.total += dBase + dArith + dPush + dHash * hashWeight;
  }

  for (const inst of unlIns) {
    const data = inst.data ?? new Uint8Array(0);
    const isCode = concreteMode || blobSet.has(bytesToHex(data));
    const item = isCode ? absExact(data) : absSymBytes(data.length, data.length, null);
    state.stack.push(item);
    charge(opName(inst.opcode), 100, 0, data.length, 0);
  }

  function isActive(st) {
    return st.controlStack.every((c) => c.kind !== 'if' || c.active);
  }

  function cloneState(st) {
    return {
      stack: st.stack.slice(),
      altStack: st.altStack.slice(),
      controlStack: st.controlStack.map((c) => ({ ...c })),
      fnTable: new Map(st.fnTable),
      evalCount: st.evalCount,
      arithCost: st.arithCost,
      stackPushedBytes: st.stackPushedBytes,
      hashIters: st.hashIters,
      defineBytes: st.defineBytes,
      opBreakdown: new Map([...st.opBreakdown.entries()].map(([k, v]) => [k, { ...v }])),
      symbolicEvents: st.symbolicEvents.slice(),
    };
  }

  function totalCost(st) {
    return st.evalCount * 100 + st.arithCost + st.stackPushedBytes + st.hashIters * hashWeight;
  }

  function joinBranchStates(s1, s2) {
    if (s1.stack.length !== s2.stack.length || s1.altStack.length !== s2.altStack.length) {
      throw new Error(`Branch join stack depth mismatch: main ${s1.stack.length} vs ${s2.stack.length}`);
    }
    const pick = totalCost(s1) >= totalCost(s2) ? s1 : s2;
    const merged = cloneState(pick);
    merged.stack = s1.stack.map((v, idx) => absJoin(v, s2.stack[idx]));
    merged.altStack = s1.altStack.map((v, idx) => absJoin(v, s2.altStack[idx]));
    merged.evalCount = Math.max(s1.evalCount, s2.evalCount);
    merged.arithCost = Math.max(s1.arithCost, s2.arithCost);
    merged.stackPushedBytes = Math.max(s1.stackPushedBytes, s2.stackPushedBytes);
    merged.hashIters = Math.max(s1.hashIters, s2.hashIters);
    return merged;
  }

  function execRange(st, instructions, startIp = 0, stopAtEndIfDepth = null) {
    let ins = instructions;
    let ip = startIp;

    const chargeSt = (nm, dBase, dArith, dPush, dHash) => {
      st.evalCount += dBase / 100;
      st.arithCost += dArith;
      st.stackPushedBytes += dPush;
      st.hashIters += dHash;
      let e = st.opBreakdown.get(nm);
      if (!e) { e = { count: 0, base: 0, arith: 0, push: 0, hash: 0, total: 0 }; st.opBreakdown.set(nm, e); }
      e.count += dBase / 100;
      e.base += dBase;
      e.arith += dArith;
      e.push += dPush;
      e.hash += dHash * hashWeight;
      e.total += dBase + dArith + dPush + dHash * hashWeight;
    };

    while (true) {
      while (ip >= ins.length && st.controlStack.length > 0 && st.controlStack[st.controlStack.length - 1].kind === 'call') {
        const frame = st.controlStack.pop();
        ins = frame.instructions;
        ip = frame.ip;
      }
      if (ip >= ins.length) break;

      const inst = ins[ip];
      const op = inst.opcode;
      const nm = opName(op);
      const active = isActive(st);

      if (!active) {
        chargeSt(nm, 100, 0, 0, 0);
        if (op === 0x63 || op === 0x64) st.controlStack.push({ kind: 'if', active: false });
        else if (op === 0x67) {
          const top = st.controlStack[st.controlStack.length - 1];
          const outerActive = st.controlStack.slice(0, -1).every((c) => c.kind !== 'if' || c.active);
          if (outerActive) top.active = !top.active;
        } else if (op === 0x68) {
          st.controlStack.pop();
          if (stopAtEndIfDepth !== null && st.controlStack.length === stopAtEndIfDepth) return ip + 1;
        } else if (op === 0x65) st.controlStack.push({ kind: 'loop', ip: -1 });
        else if (op === 0x66) st.controlStack.pop();
        ip++;
        continue;
      }

      if (op === 0x00) {
        st.stack.push(absExact(new Uint8Array(0)));
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op >= 0x01 && op <= 0x4e) {
        const d = inst.data;
        st.stack.push(absExact(d));
        chargeSt(nm, 100, 0, d.length, 0);
      } else if (op === 0x4f) {
        st.stack.push(absNumExact(-1n));
        chargeSt(nm, 100, 0, 1, 0);
      } else if (op >= 0x51 && op <= 0x60) {
        st.stack.push(absNumExact(BigInt(op - 0x50)));
        chargeSt(nm, 100, 0, 1, 0);
      } else if (op === 0x61) {
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x63 || op === 0x64) {
        const cond = st.stack.pop();
        const tr = absTruthy(cond);
        chargeSt(nm, 100, 0, 0, 0);
        if (tr === 'true' || tr === 'false') {
          const take = op === 0x63 ? tr === 'true' : tr === 'false';
          st.controlStack.push({ kind: 'if', active: take });
        } else {
          st.symbolicEvents.push({ op: nm, ip });
          const depthBefore = st.controlStack.length;
          const sTrue = cloneState(st);
          sTrue.controlStack.push({ kind: 'if', active: true });
          const nextIp1 = execRange(sTrue, ins, ip + 1, depthBefore);
          const sFalse = cloneState(st);
          sFalse.controlStack.push({ kind: 'if', active: false });
          const nextIp2 = execRange(sFalse, ins, ip + 1, depthBefore);
          if (nextIp1 !== nextIp2) throw new Error(`IF branch end IP mismatch ${nextIp1} vs ${nextIp2}`);
          const merged = joinBranchStates(sTrue, sFalse);
          Object.assign(st, merged);
          ip = nextIp1;
          continue;
        }
      } else if (op === 0x67) {
        chargeSt(nm, 100, 0, 0, 0);
        const top = st.controlStack[st.controlStack.length - 1];
        top.active = !top.active;
      } else if (op === 0x68) {
        chargeSt(nm, 100, 0, 0, 0);
        st.controlStack.pop();
        if (stopAtEndIfDepth !== null && st.controlStack.length === stopAtEndIfDepth) return ip + 1;
      } else if (op === 0x65) {
        chargeSt(nm, 100, 0, 0, 0);
        st.controlStack.push({ kind: 'loop', ip });
      } else if (op === 0x66) {
        const cond = st.stack.pop();
        const tr = absTruthy(cond);
        chargeSt(nm, 100, 0, 0, 0);
        const top = st.controlStack[st.controlStack.length - 1];
        if (tr === 'true') {
          st.controlStack.pop();
        } else if (tr === 'false') {
          ip = top.ip + 1;
          continue;
        } else {
          throw new Error(`Symbolic OP_UNTIL in input ${inputIndex} at ip=${ip}! Cannot prove loop termination statically.`);
        }
      } else if (op === 0x69) {
        st.stack.pop();
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x6b) {
        st.altStack.push(st.stack.pop());
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x6c) {
        const it = st.altStack.pop();
        st.stack.push(it);
        chargeSt(nm, 100, 0, it.maxLen, 0);
      } else if (op === 0x6d) {
        st.stack.pop(); st.stack.pop();
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x6e) {
        const b = st.stack[st.stack.length - 1], a = st.stack[st.stack.length - 2];
        st.stack.push(a, b);
        chargeSt(nm, 100, 0, a.maxLen + b.maxLen, 0);
      } else if (op === 0x6f) {
        const c = st.stack[st.stack.length - 1], b = st.stack[st.stack.length - 2], a = st.stack[st.stack.length - 3];
        st.stack.push(a, b, c);
        chargeSt(nm, 100, 0, a.maxLen + b.maxLen + c.maxLen, 0);
      } else if (op === 0x70) {
        const b = st.stack[st.stack.length - 3], a = st.stack[st.stack.length - 4];
        st.stack.push(a, b);
        chargeSt(nm, 100, 0, a.maxLen + b.maxLen, 0);
      } else if (op === 0x71) {
        const n = st.stack.length;
        const a = st.stack[n - 6], b = st.stack[n - 5];
        st.stack.splice(n - 6, 2);
        st.stack.push(a, b);
        chargeSt(nm, 100, 0, a.maxLen + b.maxLen, 0);
      } else if (op === 0x72) {
        const n = st.stack.length;
        const [a, b, c, d] = st.stack.splice(n - 4, 4);
        st.stack.push(c, d, a, b);
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x74) {
        const it = absNumExact(BigInt(st.stack.length));
        st.stack.push(it);
        chargeSt(nm, 100, 0, it.maxLen, 0);
      } else if (op === 0x75) {
        st.stack.pop();
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x76) {
        const a = st.stack[st.stack.length - 1];
        st.stack.push(a);
        chargeSt(nm, 100, 0, a.maxLen, 0);
      } else if (op === 0x77) {
        const b = st.stack.pop(); st.stack.pop(); st.stack.push(b);
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x78) {
        const a = st.stack[st.stack.length - 2];
        st.stack.push(a);
        chargeSt(nm, 100, 0, a.maxLen, 0);
      } else if (op === 0x79) {
        const dItem = st.stack.pop();
        const [dlo, dhi] = absToNumInterval(dItem);
        const lo = Math.max(0, Number(dlo)), hi = Math.min(st.stack.length - 1, Number(dhi));
        if (lo > hi) throw new Error(`Impossible PICK range [${lo},${hi}] depth=${st.stack.length}`);
        if (lo === hi) {
          const it = st.stack[st.stack.length - 1 - lo];
          st.stack.push(it);
          chargeSt(nm, 100, 0, it.maxLen, 0);
        } else {
          st.symbolicEvents.push({ op: nm, lo, hi });
          let joined = st.stack[st.stack.length - 1 - lo];
          for (let d = lo + 1; d <= hi; d++) joined = absJoin(joined, st.stack[st.stack.length - 1 - d]);
          st.stack.push(joined);
          chargeSt(nm, 100, 0, joined.maxLen, 0);
        }
      } else if (op === 0x7a) {
        const dItem = st.stack.pop();
        const [dlo, dhi] = absToNumInterval(dItem);
        const lo = Math.max(0, Number(dlo)), hi = Math.min(st.stack.length - 1, Number(dhi));
        if (lo > hi) throw new Error(`Impossible ROLL range [${lo},${hi}] depth=${st.stack.length}`);
        if (lo === hi) {
          const idx = st.stack.length - 1 - lo;
          const [it] = st.stack.splice(idx, 1);
          st.stack.push(it);
          chargeSt(nm, 100, 0, it.maxLen + lo, 0);
        } else {
          st.symbolicEvents.push({ op: nm, lo, hi });
          const n = st.stack.length;
          let maxPush = 0;
          const newTopSlice = new Array(hi + 1).fill(null);
          for (let d = lo; d <= hi; d++) {
            const rolled = st.stack[n - 1 - d];
            if (rolled.maxLen + d > maxPush) maxPush = rolled.maxLen + d;
            newTopSlice[0] = newTopSlice[0] ? absJoin(newTopSlice[0], rolled) : rolled;
            for (let j = 1; j <= hi; j++) {
              const src = j <= d ? st.stack[n - 1 - (j - 1)] : st.stack[n - 1 - j];
              newTopSlice[j] = newTopSlice[j] ? absJoin(newTopSlice[j], src) : src;
            }
          }
          for (let j = 0; j <= hi; j++) st.stack[n - 1 - j] = newTopSlice[j];
          chargeSt(nm, 100, 0, maxPush, 0);
        }
      } else if (op === 0x7b) {
        const c = st.stack.pop(), b = st.stack.pop(), a = st.stack.pop();
        st.stack.push(b, c, a);
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x7c) {
        const b = st.stack.pop(), a = st.stack.pop();
        st.stack.push(b, a);
        chargeSt(nm, 100, 0, 0, 0);
      } else if (op === 0x7d) {
        const b = st.stack.pop(), a = st.stack.pop();
        st.stack.push(b, a, b);
        chargeSt(nm, 100, 0, b.maxLen, 0);
      } else if (op === 0x7e) {
        const b = st.stack.pop(), a = st.stack.pop();
        let res;
        if (a.exact && b.exact) {
          const buf = new Uint8Array(a.exact.length + b.exact.length);
          buf.set(a.exact, 0); buf.set(b.exact, a.exact.length);
          res = absExact(buf);
        } else if ((a.exact || a.masked) && (b.exact || b.masked)) {
          const ab = a.exact ?? a.masked.bytes;
          const ak = a.exact ? new Uint8Array(ab.length).fill(1) : a.masked.known;
          const bb = b.exact ?? b.masked.bytes;
          const bk = b.exact ? new Uint8Array(bb.length).fill(1) : b.masked.known;
          const bytes = new Uint8Array(ab.length + bb.length);
          const known = new Uint8Array(ab.length + bb.length);
          bytes.set(ab, 0); bytes.set(bb, ab.length);
          known.set(ak, 0); known.set(bk, ak.length);
          res = absMasked(bytes, known);
        } else if (a.splitL && b.splitR && a.splitL.id === b.splitR.id) {
          const minL = a.splitL.totalMin + a.splitL.extraMin + b.splitR.extraMin;
          const maxL = a.splitL.totalMax + a.splitL.extraMax + b.splitR.extraMax;
          const tb = b.minLen >= 1 ? b.tailByte : (b.maxLen === 0 ? a.tailByte : null);
          res = absSymBytes(minL, maxL, tb);
        } else {
          const tb = b.minLen >= 1 ? b.tailByte : (b.maxLen === 0 ? a.tailByte : null);
          res = absSymBytes(a.minLen + b.minLen, a.maxLen + b.maxLen, tb);
          if (a.splitL) res.splitL = { ...a.splitL, extraMin: a.splitL.extraMin + b.minLen, extraMax: a.splitL.extraMax + b.maxLen };
          if (b.splitR) res.splitR = { ...b.splitR, extraMin: b.splitR.extraMin + a.minLen, extraMax: b.splitR.extraMax + a.maxLen };
        }
        st.stack.push(res);
        const pushCharge = (a.splitL && b.splitR && a.splitL.id === b.splitR.id) ? res.maxLen : (a.maxLen + b.maxLen);
        chargeSt(nm, 100, 0, pushCharge, 0);
      } else if (op === 0x7f) {
        const idxItem = st.stack.pop();
        const item = st.stack.pop();
        const [ilo, ihi] = absToNumInterval(idxItem);
        const lo = Math.max(0, Number(ilo));
        const hi = Math.min(item.maxLen, Number(ihi));
        if (lo > hi) throw new Error(`Impossible OP_SPLIT range [${lo}, ${hi}] on item maxLen=${item.maxLen}`);
        let left, right;
        if (lo === hi) {
          if (item.exact) {
            left = absExact(item.exact.slice(0, lo));
            right = absExact(item.exact.slice(lo));
          } else if (item.masked) {
            left = absMasked(item.masked.bytes.slice(0, lo), item.masked.known.slice(0, lo));
            right = absMasked(item.masked.bytes.slice(lo), item.masked.known.slice(lo));
          } else {
            left = absSymBytes(lo, lo, null);
            right = absSymBytes(Math.max(0, item.minLen - lo), Math.max(0, item.maxLen - lo), item.tailByte);
          }
        } else {
          st.symbolicEvents.push({ op: nm, lo, hi, itemMaxLen: item.maxLen });
          const sid = nextSplitId++;
          left = absSymBytes(lo, hi, null);
          right = absSymBytes(Math.max(0, item.minLen - hi), Math.max(0, item.maxLen - lo), item.tailByte);
          left.splitL = { id: sid, totalMin: item.minLen, totalMax: item.maxLen, extraMin: 0, extraMax: 0 };
          right.splitR = { id: sid, totalMin: item.minLen, totalMax: item.maxLen, extraMin: 0, extraMax: 0 };
        }
        st.stack.push(left, right);
        chargeSt(nm, 100, 0, item.maxLen, 0);
      } else if (op === 0x80) {
        const lenItem = st.stack.pop();
        const valItem = st.stack.pop();
        const [llo, lhi] = absToNumInterval(lenItem);
        const lo = Number(llo), hi = Number(lhi);
        let res;
        if (lo === hi) {
          if (valItem.exact !== null) {
            const v = libauth.vmNumberToBigInt(valItem.exact, { maximumVmNumberByteLength: 10000, requireMinimalEncoding: false });
            const minEnc = libauth.bigIntToVmNumber(v);
            const out = new Uint8Array(lo);
            if (minEnc.length > 0) {
              out.set(minEnc, 0);
              if (minEnc.length < lo) {
                const sign = minEnc[minEnc.length - 1] & 0x80;
                out[minEnc.length - 1] &= 0x7f;
                out[lo - 1] = sign;
              }
            }
            res = absExact(out);
          } else {
            const [vlo, vhi] = absToNumInterval(valItem);
            const tb = (lo >= 1 && vlo >= 0n && vhi < (1n << BigInt(8 * (lo - 1)))) ? 0x00 : null;
            res = absSymBytes(lo, lo, tb);
          }
        } else {
          res = absSymBytes(lo, hi, null);
        }
        st.stack.push(res);
        chargeSt(nm, 100, 0, hi, 0);
      } else if (op === 0x81) {
        const a = st.stack.pop();
        let res;
        if (a.exact !== null) {
          const v = libauth.vmNumberToBigInt(a.exact, { maximumVmNumberByteLength: 10000, requireMinimalEncoding: false });
          res = absNumExact(v);
        } else {
          const [lo, hi] = absToNumInterval(a);
          res = absNumInterval(lo, hi);
        }
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x82) {
        const top = st.stack[st.stack.length - 1];
        const sz = absNumInterval(BigInt(top.minLen), BigInt(top.maxLen));
        st.stack.push(sz);
        chargeSt(nm, 100, 0, sz.maxLen, 0);
      } else if (op === 0x87) {
        const b = st.stack.pop(), a = st.stack.pop();
        let res;
        if (a.exact && b.exact) res = absNumExact(bytesEq(a.exact, b.exact) ? 1n : 0n);
        else res = absNumInterval(0n, 1n);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x88) {
        st.stack.pop(); st.stack.pop();
        chargeSt(nm, 100, 0, 1, 0);
      } else if (op === 0x89) {
        const idItem = st.stack.pop();
        const bodyItem = st.stack.pop();
        if (!idItem.exact || !bodyItem.exact) throw new Error('OP_DEFINE with non-constant id or body!');
        st.fnTable.set(bytesToHex(idItem.exact), bodyItem.exact);
        st.defineBytes += bodyItem.exact.length;
        chargeSt(nm, 100, 0, bodyItem.exact.length, 0);
      } else if (op === 0x8a) {
        const idItem = st.stack.pop();
        if (!idItem.exact) throw new Error('OP_INVOKE with non-constant function id!');
        const body = st.fnTable.get(bytesToHex(idItem.exact));
        if (!body) throw new Error(`Undefined function id 0x${bytesToHex(idItem.exact)}`);
        chargeSt(nm, 100, 0, 0, 0);
        st.controlStack.push({ kind: 'call', instructions: ins, ip: ip + 1 });
        ins = libauth.decodeAuthenticationInstructions(body);
        ip = 0;
        continue;
      } else if (op === 0x8b || op === 0x8c || op === 0x8f || op === 0x90) {
        const a = st.stack.pop();
        const [lo, hi] = absToNumInterval(a);
        let rlo, rhi;
        if (op === 0x8b) { rlo = lo + 1n; rhi = hi + 1n; }
        else if (op === 0x8c) { rlo = lo - 1n; rhi = hi - 1n; }
        else if (op === 0x8f) { rlo = -hi; rhi = -lo; }
        else { rlo = lo >= 0n ? lo : (hi <= 0n ? -hi : 0n); rhi = lo < 0n && -lo > hi ? -lo : hi; }
        const res = absNumInterval(rlo, rhi);
        st.stack.push(res);
        chargeSt(nm, 100, res.maxLen, res.maxLen, 0);
      } else if (op === 0x8d || op === 0x8e) {
        const sItem = st.stack.pop();
        const vItem = st.stack.pop();
        const [slo, shi] = absToNumInterval(sItem);
        const [vlo, vhi] = absToNumInterval(vItem);
        const cands = op === 0x8d
          ? [vlo << slo, vlo << shi, vhi << slo, vhi << shi]
          : [vlo >> slo, vlo >> shi, vhi >> slo, vhi >> shi];
        const res = absNumInterval(cands.reduce((a, b) => (a < b ? a : b)), cands.reduce((a, b) => (a > b ? a : b)));
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x91 || op === 0x92) {
        const a = st.stack.pop();
        const [lo, hi] = absToNumInterval(a);
        let res;
        if (lo === 0n && hi === 0n) res = absNumExact(op === 0x91 ? 1n : 0n);
        else if (lo > 0n || hi < 0n) res = absNumExact(op === 0x91 ? 0n : 1n);
        else res = absNumInterval(0n, 1n);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x93 || op === 0x94) {
        const b = st.stack.pop(), a = st.stack.pop();
        const [alo, ahi] = absToNumInterval(a);
        const [blo, bhi] = absToNumInterval(b);
        const res = op === 0x93 ? absNumInterval(alo + blo, ahi + bhi) : absNumInterval(alo - bhi, ahi - blo);
        st.stack.push(res);
        chargeSt(nm, 100, res.maxLen, res.maxLen, 0);
      } else if (op === 0x95 || op === 0x96 || op === 0x97) {
        const b = st.stack.pop(), a = st.stack.pop();
        const [alo, ahi] = absToNumInterval(a);
        const [blo, bhi] = absToNumInterval(b);
        let res;
        if (op === 0x95) {
          const cands = [alo * blo, alo * bhi, ahi * blo, ahi * bhi];
          res = absNumInterval(cands.reduce((x, y) => (x < y ? x : y)), cands.reduce((x, y) => (x > y ? x : y)));
        } else if (op === 0x96) {
          if (blo <= 0n && bhi >= 0n) throw new Error('Symbolic DIV by interval containing 0');
          const cands = [alo / blo, alo / bhi, ahi / blo, ahi / bhi];
          res = absNumInterval(cands.reduce((x, y) => (x < y ? x : y)), cands.reduce((x, y) => (x > y ? x : y)));
        } else {
          if (blo === bhi && blo > 0n) {
            const m = blo;
            const rlo = alo >= 0n ? 0n : (alo > -(m - 1n) ? alo : -(m - 1n));
            const rhi = ahi <= 0n ? 0n : (ahi < m - 1n ? ahi : m - 1n);
            res = (alo === ahi) ? absNumExact(alo % m) : absNumInterval(rlo, rhi);
          } else {
            const maxM = (bhi > -blo ? bhi : -blo) - 1n;
            const rlo = alo >= 0n ? 0n : -maxM;
            const rhi = ahi <= 0n ? 0n : maxM;
            res = absNumInterval(rlo, rhi);
          }
        }
        st.stack.push(res);
        chargeSt(nm, 100, a.maxLen * b.maxLen + res.maxLen, res.maxLen, 0);
      } else if (op === 0x9a || op === 0x9b || op === 0x9c || op === 0x9e || op === 0x9f || op === 0xa0 || op === 0xa1 || op === 0xa2) {
        const b = st.stack.pop(), a = st.stack.pop();
        const [alo, ahi] = absToNumInterval(a);
        const [blo, bhi] = absToNumInterval(b);
        let res;
        if (alo === ahi && blo === bhi) {
          let ok = false;
          if (op === 0x9a) ok = alo !== 0n && blo !== 0n;
          else if (op === 0x9b) ok = alo !== 0n || blo !== 0n;
          else if (op === 0x9c) ok = alo === blo;
          else if (op === 0x9e) ok = alo !== blo;
          else if (op === 0x9f) ok = alo < blo;
          else if (op === 0xa0) ok = alo > blo;
          else if (op === 0xa1) ok = alo <= blo;
          else if (op === 0xa2) ok = alo >= blo;
          res = absNumExact(ok ? 1n : 0n);
        } else {
          let definite = null;
          if (op === 0x9c && (ahi < blo || bhi < alo)) definite = 0n;
          else if (op === 0x9f && ahi < blo) definite = 1n;
          else if (op === 0x9f && alo >= bhi) definite = 0n;
          else if (op === 0xa0 && alo > bhi) definite = 1n;
          else if (op === 0xa0 && ahi <= blo) definite = 0n;
          else if (op === 0x9b && (alo > 0n || ahi < 0n || blo > 0n || bhi < 0n)) definite = 1n;
          res = definite !== null ? absNumExact(definite) : absNumInterval(0n, 1n);
        }
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x9d) {
        st.stack.pop(); st.stack.pop();
        chargeSt(nm, 100, 0, 1, 0);
      } else if (op === 0xa8 || op === 0xaa) {
        const a = st.stack.pop();
        const iters = hashItersForLen(a.maxLen) + (op === 0xaa ? 1 : 0);
        const res = a.exact
          ? absExact(op === 0xa8 ? libauth.sha256.hash(a.exact) : libauth.hash256(a.exact))
          : absSymBytes(32, 32, null);
        st.stack.push(res);
        chargeSt(nm, 100, 0, 32, iters);
      } else if (op === 0xbc) {
        const a = st.stack.pop();
        const res = a.exact ? absExact(Uint8Array.from(a.exact).reverse()) : absSymBytes(a.minLen, a.maxLen, null);
        st.stack.push(res);
        chargeSt(nm, 100, 0, a.maxLen, 0);
      } else if (op === 0xc0) {
        const res = absNumExact(BigInt(inputIndex));
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xc3) {
        const res = absNumExact(BigInt(tx.inputs.length));
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xc4) {
        const res = absNumExact(BigInt(tx.outputs.length));
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xc7) {
        const idx = Number(absToNumInterval(st.stack.pop())[0]);
        const res = absExact(sourceOutputs[idx].lockingBytecode);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xca) {
        const idxItem = st.stack.pop();
        const [ilo, ihi] = absToNumInterval(idxItem);
        if (ilo !== ihi) throw new Error('Symbolic OP_INPUTBYTECODE index!');
        const s = symUnls[Number(ilo)];
        const res = absMasked(s.bytes, s.known);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xcc) {
        const idx = Number(absToNumInterval(st.stack.pop())[0]);
        const res = worstCaseOutputNums ? absNumInterval(0n, (1n << 63n) - 1n) : absNumExact(tx.outputs[idx].valueSatoshis);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xcd) {
        const idx = Number(absToNumInterval(st.stack.pop())[0]);
        const res = absExact(tx.outputs[idx].lockingBytecode);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xd1) {
        const idx = Number(absToNumInterval(st.stack.pop())[0]);
        const tok = tx.outputs[idx].token;
        let bytes = new Uint8Array(0);
        if (tok) {
          const catRev = Uint8Array.from(tok.category).reverse();
          const cap = tok.nft?.capability === 'mutable' ? [1] : tok.nft?.capability === 'minting' ? [2] : [];
          bytes = Uint8Array.from([...catRev, ...cap]);
        }
        const res = absExact(bytes);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xd2) {
        const idx = Number(absToNumInterval(st.stack.pop())[0]);
        const bytes = tx.outputs[idx].token?.nft?.commitment ?? new Uint8Array(0);
        const res = absExact(bytes);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0xd3) {
        const idx = Number(absToNumInterval(st.stack.pop())[0]);
        const amt = tx.outputs[idx].token?.amount ?? 0n;
        const res = (worstCaseOutputNums && tx.outputs[idx].token) ? absNumInterval(0n, (1n << 63n) - 1n) : absNumExact(amt);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x84 || op === 0x85 || op === 0x86) {
        const b = st.stack.pop(), a = st.stack.pop();
        const res = absSymBytes(Math.max(a.minLen, b.minLen), Math.max(a.maxLen, b.maxLen), null);
        st.stack.push(res);
        chargeSt(nm, 100, 0, res.maxLen, 0);
      } else if (op === 0x83) {
        const a = st.stack.pop();
        const res = a.exact ? absExact(a.exact.map((x) => x ^ 0xff)) : absSymBytes(a.minLen, a.maxLen, null);
        st.stack.push(res);
        chargeSt(nm, 100, 0, a.maxLen, 0);
      } else {
        throw new Error(`Unhandled opcode ${nm} (0x${op.toString(16)}) at ip=${ip}`);
      }
      ip++;
    }
    return ip;
  }

  execRange(state, lockIns, 0, null);
  const worstOpCost = totalCost(state);
  const budget = (41 + unlBytes.length) * 800;
  return {
    input: inputIndex,
    role: roleNameForInput(inputIndex, tx.inputs.length),
    unlockingBytes: unlBytes.length,
    budget,
    worstOpCost,
    worstPct: (100 * worstOpCost) / budget,
    evalCount: state.evalCount,
    baseCost: state.evalCount * 100,
    arithCost: state.arithCost,
    stackPushedBytes: state.stackPushedBytes,
    hashIters: state.hashIters,
    hashCost: state.hashIters * hashWeight,
    defineBytes: state.defineBytes,
    symbolicEvents: state.symbolicEvents,
    opBreakdown: Object.fromEntries(state.opBreakdown),
  };
}

const p0VecIdx = vectors.findIndex((v) => v.outputs.length === 1 && !v.outputs[0].token);
const refIdx = p0VecIdx >= 0 ? p0VecIdx : 0;
const refBuilt = builtVectors[refIdx];
let maxConcreteDiff = 0;
for (let i = 0; i < numInputs; i++) {
  const cRes = runAbstractInput(i, refBuilt.tx, refBuilt.sourceOutputs, { standard: true, concreteMode: true });
  const mRef = perInputRuns[i][refIdx];
  const diff = Math.abs(cRes.worstOpCost - mRef.opCostStd);
  if (diff > maxConcreteDiff) maxConcreteDiff = diff;
  if (diff !== 0) {
    console.error(`CONCRETE PARITY MISMATCH in[${i}]: sim=${cRes.worstOpCost} vs libauth=${mRef.opCostStd}`);
  }
}
console.error(`  Concrete-mode libauth parity max diff across ${numInputs} inputs: ${maxConcreteDiff} op-cost units`);

const abstractResults = [];
for (let i = 0; i < numInputs; i++) {
  abstractResults.push(runAbstractInput(i, refBuilt.tx, refBuilt.sourceOutputs, { standard: true, worstCaseOutputNums: i === 0 }));
}

let soundnessViolations = 0;
const headAbstractByProfile = new Map();
for (let vi = 0; vi < vectors.length; vi++) {
  const vec = vectors[vi];
  const built = builtVectors[vi];
  const profKey = `n=${vec.outputs.length},tok=${vec.outputs.some((o) => !!o.token) ? 1 : 0},lb=${vec.outputs.map((o) => o.lockingBytecode.length / 2).join('+')}`;
  if (!headAbstractByProfile.has(profKey)) {
    headAbstractByProfile.set(profKey, runAbstractInput(0, built.tx, built.sourceOutputs, { standard: true, worstCaseOutputNums: true }));
  }
  for (let i = 0; i < numInputs; i++) {
    const meas = perInputRuns[i][vi].opCostStd;
    const bound = i === 0 ? headAbstractByProfile.get(profKey).worstOpCost : abstractResults[i].worstOpCost;
    if (meas > bound) {
      soundnessViolations++;
      console.error(`SOUNDNESS VIOLATION: vec=${vecFiles[vi]} in=${i} meas=${meas} > bound=${bound}`);
    }
  }
}

// ============================================================================
// Part 3: Exact HEAD CTX Transaction-Complexity Trade-Off Curve
// ============================================================================
console.error(`[3/3] Computing exact HEAD CTX transaction-complexity trade-off curves...`);

const p2pkhLock = hexToBytes('76a914' + '11'.repeat(20) + '88ac');
const p2sh32Lock = hexToBytes('aa20' + '22'.repeat(32) + '87');
const opRet34Lock = Uint8Array.from([0x6a, 0x20, ...new Uint8Array(32).fill(0x33)]);
const opRet80Lock = Uint8Array.from([0x6a, 0x4c, 77, ...new Uint8Array(77).fill(0x33)]);
const opRet223Lock = Uint8Array.from([0x6a, 0x4c, 220, ...new Uint8Array(220).fill(0x33)]);
const cat32 = new Uint8Array(32).fill(0x44);

const MAX_SATS = (1n << 63n) - 1n;
const OUTPUT_PROFILES = [
  { key: 'p2pkh', label: 'P2PKH (25 B lock)', make: () => ({ lockingBytecode: p2pkhLock, valueSatoshis: MAX_SATS }), ctxRecBytes: 48 },
  { key: 'p2sh32', label: 'P2SH32 (35 B lock)', make: () => ({ lockingBytecode: p2sh32Lock, valueSatoshis: MAX_SATS }), ctxRecBytes: 58 },
  { key: 'cashtoken_ft', label: 'CashToken FT-only (P2PKH + 32B cat + max amt)', make: () => ({ lockingBytecode: p2pkhLock, valueSatoshis: MAX_SATS, token: { category: cat32, amount: MAX_SATS } }), ctxRecBytes: 80 },
  { key: 'cashtoken_nft8', label: 'CashToken NFT(8B)+FT (bench profile 3)', make: () => ({ lockingBytecode: p2pkhLock, valueSatoshis: MAX_SATS, token: { category: cat32, amount: MAX_SATS, nft: { capability: 'none', commitment: new Uint8Array(8).fill(0x55) } } }), ctxRecBytes: 88 },
  { key: 'cashtoken_nft40', label: 'CashToken NFT(40B, mut)+FT', make: () => ({ lockingBytecode: p2pkhLock, valueSatoshis: MAX_SATS, token: { category: cat32, amount: MAX_SATS, nft: { capability: 'mutable', commitment: new Uint8Array(40).fill(0x55) } } }), ctxRecBytes: 121 },
  { key: 'cashtoken_nft128', label: 'CashToken NFT(128B max, mut)+FT', make: () => ({ lockingBytecode: p2pkhLock, valueSatoshis: MAX_SATS, token: { category: cat32, amount: MAX_SATS, nft: { capability: 'mutable', commitment: new Uint8Array(128).fill(0x55) } } }), ctxRecBytes: 209 },
  { key: 'op_return_34', label: 'OP_RETURN (34 B / 32 B payload)', make: () => ({ lockingBytecode: opRet34Lock, valueSatoshis: 0n }), ctxRecBytes: 57 },
  { key: 'op_return_80', label: 'OP_RETURN (80 B / 77 B payload)', make: () => ({ lockingBytecode: opRet80Lock, valueSatoshis: 0n }), ctxRecBytes: 103 },
  { key: 'op_return_223', label: 'OP_RETURN (223 B max standard)', make: () => ({ lockingBytecode: opRet223Lock, valueSatoshis: 0n }), ctxRecBytes: 246 },
];

// Standalone M1 CTX serialization script (identical to onchain/ctx.mjs, self-contained with zero external repo deps;
// exact additivity against HEAD's embedded CTX code is verified below via headVerify deltaDiff === 0).
const CTX_CODE = hexToBytes(
  'c47654807c006576cc588078d18251807c7e7e78d28252807c7e7e78d358807e78cd8254807c7e7e' +
  '537a7c7e7b7b8b6e9c667575a8577f577f577f577f7501007e7c01007e7c7e7c01007e7c7e7c01007e7c7e'
);
const ctxScript = Uint8Array.from([0x75, ...CTX_CODE, 0x75, 0x51]);
const ctxPad = libauth.encodeDataPush(new Uint8Array(9500));
const vmStdRaw = libauth.createVirtualMachine(libauth.createInstructionSetBch2026(true));
const vmConsRaw = libauth.createVirtualMachine(libauth.createInstructionSetBch2026(false));

function evalCtxStandalone(outputs) {
  const prog = {
    inputIndex: 0,
    sourceOutputs: [{ lockingBytecode: ctxScript, valueSatoshis: 10n ** 8n }],
    transaction: {
      version: 2, locktime: 0,
      inputs: [{ outpointIndex: 0, outpointTransactionHash: new Uint8Array(32), sequenceNumber: 0xffffffff, unlockingBytecode: ctxPad }],
      outputs,
    },
  };
  const stS = vmStdRaw.evaluate(prog);
  const stC = vmConsRaw.evaluate(prog);
  const overhead = 100 + 9500 + 100 + 100 + 101;
  return {
    ok: vmStdRaw.stateSuccess(stS) === true,
    error: stS.error ?? null,
    opCostStd: stS.metrics.operationCost - overhead,
    opCostCons: stC.metrics.operationCost - overhead,
    hashIters: stS.metrics.hashDigestIterations,
  };
}

const ctx1P2pkh = evalCtxStandalone([OUTPUT_PROFILES[0].make()]);
const headBudget = abstractResults[0].budget;
const headUnlocking = abstractResults[0].unlockingBytes;
const headMeasMaxP0 = empiricalSummary[0].opCostProfile0.max;
const headWorstP0 = abstractResults[0].worstOpCost;
const headBaseMeasMax = headMeasMaxP0 - ctx1P2pkh.opCostStd;
const headBaseWorst = headWorstP0 - ctx1P2pkh.opCostStd;
const baseTxNoOutputsBytes = refBuilt.encodedBytes.length - libauth.encodeTransactionOutput(refBuilt.tx.outputs[0]).length;

const headVerify = [];
for (const n of [1, 2, 5, 10]) {
  const outs = Array.from({ length: n }, () => OUTPUT_PROFILES[0].make());
  const txN = { ...refBuilt.tx, outputs: outs };
  const absN = runAbstractInput(0, txN, refBuilt.sourceOutputs, { standard: true, worstCaseOutputNums: true });
  const ctxN = evalCtxStandalone(outs);
  const diff = (absN.worstOpCost - headWorstP0) - (ctxN.opCostStd - ctx1P2pkh.opCostStd);
  headVerify.push({ n, absWorst: absN.worstOpCost, ctxStd: ctxN.opCostStd, deltaDiff: diff });
}

const tradeOffCurves = [];
for (const prof of OUTPUT_PROFILES) {
  const sampleOut = prof.make();
  const txOutBytes = libauth.encodeTransactionOutput(sampleOut).length;
  const c1 = evalCtxStandalone([sampleOut]);
  const c2 = evalCtxStandalone([sampleOut, sampleOut]);
  const c3 = evalCtxStandalone([sampleOut, sampleOut, sampleOut]);
  const maxByStack = Math.floor((10000 - 4) / prof.ctxRecBytes);
  const varintExtra = (n) => (n >= 253 ? 2 : 0);
  let maxByTxSize = 0;
  while (baseTxNoOutputsBytes + varintExtra(maxByTxSize + 1) + (maxByTxSize + 1) * txOutBytes <= 100000) maxByTxSize++;

  let maxByWorstOp = 0;
  let maxByMeasOp = 0;
  let costAtMaxWorst = null;
  let costAtNextWorst = null;
  for (let n = 1; n <= maxByStack + 1; n++) {
    const ev = evalCtxStandalone(Array.from({ length: n }, () => sampleOut));
    if (!ev.ok) break;
    const totWorst = headBaseWorst + ev.opCostStd;
    const totMeas = headBaseMeasMax + ev.opCostStd;
    if (totWorst <= headBudget) {
      maxByWorstOp = n;
      costAtMaxWorst = { n, ctxOpCost: ev.opCostStd, headWorst: totWorst, pct: (100 * totWorst) / headBudget, hashIters: ev.hashIters };
    } else if (!costAtNextWorst) {
      costAtNextWorst = { n, ctxOpCost: ev.opCostStd, headWorst: totWorst, pct: (100 * totWorst) / headBudget };
    }
    if (totMeas <= headBudget) maxByMeasOp = n;
    if (totMeas > headBudget && totWorst > headBudget) break;
  }

  const curvePts = [];
  for (const n of [1, 2, 5, 10, 25, 50, 75, 100, maxByWorstOp, maxByWorstOp + 1].filter((x, i, a) => x >= 1 && x <= maxByStack && a.indexOf(x) === i).sort((a, b) => a - b)) {
    const ev = evalCtxStandalone(Array.from({ length: n }, () => sampleOut));
    curvePts.push({
      n, ctxOpCostStd: ev.opCostStd, ctxOpCostCons: ev.opCostCons, ctxHashIters: ev.hashIters,
      serBytes: 4 + n * prof.ctxRecBytes, headWorstOpCost: headBaseWorst + ev.opCostStd,
      headWorstPct: (100 * (headBaseWorst + ev.opCostStd)) / headBudget,
      txBytes: baseTxNoOutputsBytes + varintExtra(n) + n * txOutBytes,
    });
  }

  const hitStackCeiling = costAtNextWorst === null && maxByWorstOp === maxByStack;
  const bindingLimit = maxByTxSize < Math.min(maxByWorstOp, maxByStack)
    ? '100,000 B standard tx'
    : (hitStackCeiling || maxByStack < maxByWorstOp ? '10,000 B stack item' : 'HEAD op-cost (worst-case)');

  tradeOffCurves.push({
    key: prof.key, label: prof.label, txOutBytes, ctxRecBytes: prof.ctxRecBytes,
    ctx1OpCostStd: c1.opCostStd, marginal1to2: c2.opCostStd - c1.opCostStd, marginal2to3: c3.opCostStd - c2.opCostStd,
    quadraticAccel: 2 * prof.ctxRecBytes, maxByWorstOp, maxByMeasOp, maxByStack, maxByTxSize,
    bindingMaxOutputs: Math.min(maxByWorstOp, maxByStack, maxByTxSize),
    bindingLimit,
    costAtMaxWorst, costAtNextWorst, curvePts,
  });
}

const report = {
  submission: plan.id,
  set: plan.set,
  vectorsDir: vecDir,
  vectorCount: vectors.length,
  numInputs,
  maxConcreteDiff,
  soundnessViolations,
  headVerify,
  inputs: empiricalSummary.map((emp, i) => {
    const abs = abstractResults[i];
    const opDeltas = [];
    for (const [nm, av] of Object.entries(abs.opBreakdown)) {
      const measVals = perInputOpMaps[i]
        .filter((_, vi) => i !== 0 || vectors[vi].outputs.length === 1)
        .map((mp) => mp.get(nm)?.total ?? 0);
      const mMax = Math.max(...measVals);
      const mMin = Math.min(...measVals);
      if (av.total - mMax !== 0 || mMax - mMin > 0) {
        opDeltas.push({ op: nm, count: av.count, measMin: mMin, measMax: mMax, measSpread: mMax - mMin, absWorst: av.total, slackAboveMeasMax: av.total - mMax });
      }
    }
    opDeltas.sort((a, b) => b.slackAboveMeasMax - a.slackAboveMeasMax);
    return {
      input: i, role: emp.role, unlockingBytes: emp.unlockingBytes, budget: emp.budget,
      measured: {
        min: emp.opCost.min, mean: Number(emp.opCost.mean.toFixed(1)), max: emp.opCost.max,
        std: Number(emp.opCost.std.toFixed(1)), spread: emp.opCost.spread, pctMax: Number(emp.pctMax.toFixed(2)),
        ...(i === 0 ? { profile0Max: emp.opCostProfile0.max, profile0Spread: emp.opCostProfile0.spread } : {}),
        defineBytes: emp.defineBytes, hashItersMax: emp.hashIters.max, evalCountMax: emp.evalCount.max,
      },
      analyticalWorstCase: {
        opCost: abs.worstOpCost, pct: Number(abs.worstPct.toFixed(2)), headroom: abs.budget - abs.worstOpCost,
        deltaAboveMeasMax: abs.worstOpCost - (i === 0 ? emp.opCostProfile0.max : emp.opCost.max),
        evalCount: abs.evalCount, baseCost: abs.baseCost, arithCost: abs.arithCost,
        stackPushedBytes: abs.stackPushedBytes, hashIters: abs.hashIters, hashCost: abs.hashCost,
        defineBytes: abs.defineBytes, symbolicEventCount: abs.symbolicEvents.length,
        symbolicEventSummary: abs.symbolicEvents.reduce((acc, e) => { const k = `${e.op}[${e.lo ?? ''}..${e.hi ?? ''}]`; acc[k] = (acc[k] ?? 0) + 1; return acc; }, {}),
      },
      traceInvariance: emp.traceInvariance,
      topOpDeltas: opDeltas.slice(0, 15),
    };
  }),
  ctxTradeOff: { baseTxNoOutputsBytes, headBudget, headUnlocking, headBaseMeasMax, headBaseWorst, headHeadroomWorstNoCtx: headBudget - headBaseWorst, curves: tradeOffCurves },
};

if (jsonOut) writeFileSync(jsonOut, JSON.stringify(report, null, 2));

if (mdOut) {
  const lines = [
    `# R4 Pre-Audit: Analytical Op-Cost & Transaction-Complexity Bounds — \`${report.submission}\``,
    '',
    '> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.',
    `> Generated deterministically by \`tools/stark-opcost-bounds.mjs\` (\`pnpm stark:bounds\`).`,
    '',
    `- **Submission:** \`${report.submission}\``,
    `- **Set:** \`${report.set}\``,
    `- **Vectors profiled:** ${report.vectorCount} public vectors (${report.vectorCount * report.numInputs} input evaluations)`,
    `- **Concrete-mode libauth parity max diff:** \`${report.maxConcreteDiff}\` op-cost units`,
    `- **Soundness self-check violations:** \`${report.soundnessViolations}\``,
    `- **HEAD CTX additivity check:** ${report.headVerify.map((x) => `\`n=${x.n}: diff=${x.deltaDiff}\``).join(', ')}`,
    `- **Base tx size (without outputs):** \`${report.ctxTradeOff.baseTxNoOutputsBytes.toLocaleString()}\` B`,
    '',
    '## Per-Input Measured vs Analytical Worst-Case Upper Bound (BCH 2026 Standard, incl. `OP_DEFINE`)',
    '',
    '| In | Role | Unlock B | Budget | Meas Min | Meas Max | Spread | Meas % | Worst-Case Bound | Worst % | Headroom | +Above Max | Hash Iters |',
    '|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|',
    ...report.inputs.map((r) => {
      const mMax = r.input === 0 ? r.measured.profile0Max : r.measured.max;
      const mSpr = r.input === 0 ? r.measured.profile0Spread : r.measured.spread;
      return `| ${r.input} | ${r.role} | ${r.unlockingBytes.toLocaleString()} | ${r.budget.toLocaleString()} | ${r.measured.min.toLocaleString()} | ${mMax.toLocaleString()} | ${mSpr.toLocaleString()} | ${r.measured.pctMax.toFixed(2)}% | **${r.analyticalWorstCase.opCost.toLocaleString()}** | **${r.analyticalWorstCase.pct.toFixed(2)}%** | ${r.analyticalWorstCase.headroom.toLocaleString()} | +${r.analyticalWorstCase.deltaAboveMeasMax.toLocaleString()} | ${r.analyticalWorstCase.hashIters} |`;
    }),
    '',
    '*Note: For input 0, Meas Max and Spread report 1-output profile 0 vectors (matching the 1-P2PKH worst-case bound row); Meas % reflects the maximum across all 24 public vectors (including 2-output profiles). All inputs have `distinctTraces = 1` per output count.*',
    '',
    '## Five-Component Analytical Worst-Case Decomposition',
    '',
    '| In | Role | `base (100*N)` | `hash (192*H)` | `arithCost` | `stackPushedBytes` | `OP_DEFINE` B | **Worst-Case Total** |',
    '|--:|---|--:|--:|--:|--:|--:|--:|',
    ...report.inputs.map((r) => `| ${r.input} | ${r.role} | ${r.analyticalWorstCase.baseCost.toLocaleString()} | ${r.analyticalWorstCase.hashCost.toLocaleString()} (${r.analyticalWorstCase.hashIters}) | ${r.analyticalWorstCase.arithCost.toLocaleString()} | ${r.analyticalWorstCase.stackPushedBytes.toLocaleString()} | ${r.analyticalWorstCase.defineBytes.toLocaleString()} | **${r.analyticalWorstCase.opCost.toLocaleString()}** |`),
    '',
    '## HEAD CTX Transaction-Complexity Trade-Off (Worst-Case Proof Witnesses & Max 8 B Amounts)',
    '',
    '| Output Type | Tx Out B | CTX Rec B | n=1 Op-Cost | d(1->2) | Accel (2*rec) | Max (Worst Op) | Max (Meas Op) | Max (10 KB Stack) | Max (100 KB Tx) | Binding Limit |',
    '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|',
    ...report.ctxTradeOff.curves.map((c) => `| ${c.label} | ${c.txOutBytes} | ${c.ctxRecBytes} | ${c.ctx1OpCostStd.toLocaleString()} | +${c.marginal1to2.toLocaleString()} | +${c.quadraticAccel} | **${c.bindingMaxOutputs}** | ${c.maxByMeasOp} | ${c.maxByStack} | ${c.maxByTxSize} | ${c.bindingLimit} |`),
    '',
  ];
  writeFileSync(mdOut, lines.join('\n'));
}

console.log(`\n=== OP-COST BOUNDS SUMMARY: ${report.submission} (${report.vectorCount} vectors, ${report.numInputs} inputs) ===`);
console.log(`Concrete-mode libauth parity max diff: ${report.maxConcreteDiff}; Soundness violations: ${report.soundnessViolations}`);
console.log(`HEAD CTX additivity verification:`, report.headVerify.map((x) => `n=${x.n}:diff=${x.deltaDiff}`).join(', '));
console.log('\nPer-Input Measured vs Analytical Worst-Case Upper Bound (BCH 2026 Standard, incl. OP_DEFINE):');
console.log('In  Role             Unl B    Budget   Meas Min   Meas Max  Spread  Meas %  Worst-Case   Worst %   Headroom  +AboveMax');
for (const r of report.inputs) {
  const mMax = r.input === 0 ? r.measured.profile0Max : r.measured.max;
  const mSpr = r.input === 0 ? r.measured.profile0Spread : r.measured.spread;
  console.log(
    `${String(r.input).padStart(2)}  ${r.role.padEnd(15)}  ${String(r.unlockingBytes).padStart(5)}  ${String(r.budget).padStart(8)}  ` +
    `${String(r.measured.min).padStart(9)}  ${String(mMax).padStart(9)}  ${String(mSpr).padStart(6)}  ${r.measured.pctMax.toFixed(2).padStart(6)}%  ` +
    `${String(r.analyticalWorstCase.opCost).padStart(10)}  ${r.analyticalWorstCase.pct.toFixed(2).padStart(7)}%  ` +
    `${String(r.analyticalWorstCase.headroom).padStart(9)}  +${String(r.analyticalWorstCase.deltaAboveMeasMax).padStart(7)}`
  );
}

console.log('\nHEAD CTX Transaction-Complexity Trade-Off (Worst-Case Proof Witnesses):');
console.log('Profile                                  TxOutB  CtxRecB   n=1 OpCost  d(1->2)  Max(WorstOp)  Max(MeasOp)  Max(10KB)  Max(100KB)  Binding');
for (const c of report.ctxTradeOff.curves) {
  console.log(
    `${c.label.padEnd(40)} ${String(c.txOutBytes).padStart(6)}  ${String(c.ctxRecBytes).padStart(7)}  ` +
    `${String(c.ctx1OpCostStd).padStart(11)}  ${String(c.marginal1to2).padStart(7)}  ` +
    `${String(c.bindingMaxOutputs).padStart(12)}  ${String(c.maxByMeasOp).padStart(11)}  ` +
    `${String(c.maxByStack).padStart(9)}  ${String(c.maxByTxSize).padStart(10)}  ${c.bindingLimit}`
  );
}
