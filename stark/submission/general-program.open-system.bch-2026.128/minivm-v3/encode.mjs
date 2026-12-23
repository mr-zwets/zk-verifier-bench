// encode.mjs: pure witness encoder for minivm-v3 (universal 4-input single-blob BCH-2026 P2S zkVM verifier).
// Zero verdict logic (RULES §6): never checks proof validity, PoW thresholds, or PROG_HASH equality;
// never refuses a shape-valid proof; passes raw proof & public bytes verbatim into the 4 input unlockings
// so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const M64 = (1n << 64n) - 1n;

const LOG_STEPS = 6;
const LOG_ROWS = 7;
const N_MAIN = 32;
const N_DIG = 22;
const N_COLS = 54;
const POW7_22 = 3909821048582988049n;
const SHR_WB = 701864968770658031n;
const N_NEXT = 11;
const PROG_LEN = 32;
const PROG_BYTES_LEN = 320;
const DEG_ZC = 8;
const M0 = 13;
const LB0 = 12;
const K0 = 6;
const TREE0_H = 19;
const LEAF0_ELEMS = 1 << K0;
const M_FINAL = 7;
const FINAL_LEN = 1 << M_FINAL;
const Q0 = 17;
const Q0_SHARD0 = 9;
const SALT_BYTES = 16;
const ZK_FLAGS = 3;
const FOLD_POW = 27;
const QUERY_POW = 28;
const PAD_TARGETS = [4800,4352];

const modP = (x) => ((x % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;

const EF_ZERO = [0n, 0n, 0n];
const EF_ONE = [1n, 0n, 0n];
const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
const efSq = (a) => efMul(a, a);
const efAddBase = (a, s) => [fAdd(a[0], s), a[1], a[2]];
const efSubBase = (a, s) => [fSub(a[0], s), a[1], a[2]];

const sha256 = (...chunks) => {
  const h = createHash('sha256');
  for (const c of chunks) h.update(c);
  return Uint8Array.from(h.digest());
};

function u32le(v) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, v >>> 0, true);
  return b;
}
function u64leRaw(v) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(v) & M64, true);
  return b;
}
function readU64le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 8).getBigUint64(0, true);
}
function readU32le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 4).getUint32(0, true);
}
function readU16le(buf, off) {
  return new DataView(buf.buffer, buf.byteOffset + off, 2).getUint16(0, true);
}
function readEFMod(buf, off) {
  return [modP(readU64le(buf, off)), modP(readU64le(buf, off + 8)), modP(readU64le(buf, off + 16))];
}
function encodeEF(e) {
  return Buffer.concat([u64leRaw(modP(e[0])), u64leRaw(modP(e[1])), u64leRaw(modP(e[2]))]);
}

function pushItem(item) {
  const b = Buffer.from(item), n = b.length;
  if (n === 0) return Buffer.from([0x00]);
  if (n === 1 && b[0] >= 1 && b[0] <= 16) return Buffer.from([0x50 + b[0]]);
  if (n === 1 && b[0] === 0x81) return Buffer.from([0x4f]);
  if (n <= 75) return Buffer.concat([Buffer.from([n]), b]);
  if (n <= 255) return Buffer.concat([Buffer.from([0x4c, n]), b]);
  if (n <= 65535) return Buffer.concat([Buffer.from([0x4d, n & 255, n >> 8]), b]);
  const h = Buffer.alloc(5); h[0] = 0x4e; h.writeUInt32LE(n, 1);
  return Buffer.concat([h, b]);
}
const pushes = (items) => Buffer.concat(items.map(pushItem));

function uLe(n, len) {
  const b = Buffer.alloc(len);
  let v = BigInt(n);
  for (let i = 0; i < len; i++) { b[i] = Number(v & 0xffn); v >>= 8n; }
  return b;
}

function ctxLanesFromOutputs(outputs) {
  const parts = [uLe(outputs.length, 4)];
  for (const o of outputs) {
    const t = o.token;
    let cat = Buffer.alloc(0);
    let com = Buffer.alloc(0);
    let amt = 0n;
    if (t) {
      const rawCat = typeof t.category === 'string' ? Buffer.from(t.category, 'hex') : Buffer.from(t.category);
      const revCat = Buffer.from(rawCat).reverse();
      const capStr = t.capability ?? t.nft?.capability;
      const cap = capStr === 'mutable' ? [1] : capStr === 'minting' ? [2] : [];
      cat = Buffer.concat([revCat, Buffer.from(cap)]);
      const rawCom = t.commitment ?? t.nft?.commitment;
      if (rawCom) com = typeof rawCom === 'string' ? Buffer.from(rawCom, 'hex') : Buffer.from(rawCom);
      amt = BigInt(t.amount ?? 0n);
    }
    const lb = typeof o.lockingBytecode === 'string' ? Buffer.from(o.lockingBytecode, 'hex') : Buffer.from(o.lockingBytecode);
    parts.push(uLe(o.valueSatoshis, 8), uLe(cat.length, 1), cat, uLe(com.length, 2), com, uLe(amt, 8), uLe(lb.length, 4), lb);
  }
  const h = sha256(Buffer.concat(parts));
  return [0, 1, 2, 3].map((k) => {
    let v = 0n;
    for (let i = 6; i >= 0; i--) v = (v << 8n) | BigInt(h[7 * k + i]);
    return v;
  });
}

function domainHeader() {
  const h = new Uint8Array(24);
  h.set(Buffer.from('minivm-d13-v03'), 0);
  h[14] = M0; h[15] = LB0; h[16] = K0; h[17] = Q0;
  h[18] = M_FINAL; h[19] = SALT_BYTES; h[20] = ZK_FLAGS;
  h[21] = FOLD_POW; h[22] = QUERY_POW; h[23] = DEG_ZC;
  return h;
}
const INIT_ST = sha256(domainHeader());

// Pure transcript replayer: NEVER checks PoW threshold or proof validity.
class Transcript {
  constructor() { this.st = Uint8Array.from(INIT_ST); }
  observe(bytes) { this.st = sha256(this.st, Uint8Array.of(0), bytes); }
  squeezeEF() {
    for (;;) {
      this.st = sha256(this.st, Uint8Array.of(1));
      const v0 = readU64le(this.st, 0);
      const v1 = readU64le(this.st, 8);
      const v2 = readU64le(this.st, 16);
      if (v0 < P && v1 < P && v2 < P) return [v0, v1, v2];
    }
  }
  advancePow(bits, nonceBytes) {
    if (bits === 0) return;
    this.st = sha256(this.st, Uint8Array.of(3), nonceBytes);
  }
  squeezeQueries(count, mask) {
    const out = [];
    const base = this.st;
    let last = base;
    let blk = 0;
    while (out.length < count) {
      const h = sha256(base, Uint8Array.of(2, blk++));
      last = h;
      for (let j = 0; j < 8 && out.length < count; j++) {
        out.push((readU32le(h, 4 * j) & mask) >>> 0);
      }
    }
    this.st = last;
    return out;
  }
}

function evalEqJS(a, b) {
  let acc = EF_ONE;
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub(EF_ONE, a[i]), efSub(EF_ONE, b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

function expandEqBitsJS(bits) {
  const m = bits.length;
  const out = new Array(1 << m).fill(EF_ZERO);
  out[0] = EF_ONE;
  for (let b = 0; b < m; b++) {
    const rb = bits[b];
    const om = efSub(EF_ONE, rb);
    const half = 1 << b;
    for (let i = half - 1; i >= 0; i--) {
      const v = out[i];
      out[i] = efMul(v, om);
      out[i + half] = efMul(v, rb);
    }
  }
  return out;
}

function evalMinivmAirJS(r, col, next, progBytes, stateIn, stateOut, alpha) {
  const om = (x) => efSub(EF_ONE, x);
  let isFirst = EF_ONE, isLast = EF_ONE;
  for (let i = 0; i < LOG_STEPS; i++) {
    isFirst = efMul(isFirst, om(r[i]));
    isLast = efMul(isLast, r[i]);
  }
  const notLast = om(isLast);

  const isPc = expandEqBitsJS(col.slice(11, 16));
  const isOp = expandEqBitsJS(col.slice(16, 20));
  const isDst = expandEqBitsJS(col.slice(20, 23));
  const isSrc = expandEqBitsJS(col.slice(23, 26));

  let progCtlV = EF_ZERO, progImmV = EF_ZERO;
  for (let k = 0; k < PROG_LEN; k++) {
    const ctl = BigInt(readU16le(progBytes, 2 * k));
    const imm = modP(readU64le(progBytes, 64 + 8 * k));
    progCtlV = efAdd(progCtlV, efScale(isPc[k], ctl));
    progImmV = efAdd(progImmV, efScale(isPc[k], imm));
  }

  let muxDst = EF_ZERO, muxSrc = EF_ZERO;
  for (let k = 0; k < 8; k++) {
    muxDst = efAdd(muxDst, efMul(isDst[k], col[k]));
    muxSrc = efAdd(muxSrc, efMul(isSrc[k], col[k]));
  }

  const pc = col[8], clk = col[9], halted = col[10];
  const imm = col[26], valDst = col[27], valSrc = col[28], res = col[29], aux = col[30], isZero = col[31];

  let acc = EF_ZERO;
  const push = (c) => { acc = efAdd(efMul(acc, alpha), c); };

  // Group A (17)
  push(efMul(halted, efSub(halted, EF_ONE)));
  for (let i = 11; i < 26; i++) push(efMul(col[i], efSub(col[i], EF_ONE)));
  push(efMul(isZero, efSub(isZero, EF_ONE)));

  // Group B (7)
  const op32 = efMul(col[19], col[18]);
  push(efMul(op32, col[16]));
  push(efMul(op32, col[17]));

  let pcBits = col[11];
  pcBits = efAdd(pcBits, efScale(col[12], 2n));
  pcBits = efAdd(pcBits, efScale(col[13], 4n));
  pcBits = efAdd(pcBits, efScale(col[14], 8n));
  pcBits = efAdd(pcBits, efScale(col[15], 16n));
  push(efSub(pc, pcBits));

  const opVal = efAdd(efAdd(col[16], efScale(col[17], 2n)), efAdd(efScale(col[18], 4n), efScale(col[19], 8n)));
  const dstVal = efAdd(efAdd(col[20], efScale(col[21], 2n)), efScale(col[22], 4n));
  const srcVal = efAdd(efAdd(col[23], efScale(col[24], 2n)), efScale(col[25], 4n));
  const ctlWord = efAdd(opVal, efAdd(efScale(dstVal, 16n), efScale(srcVal, 128n)));
  push(efSub(ctlWord, progCtlV));
  push(efSub(imm, progImmV));
  push(efSub(valDst, muxDst));
  push(efSub(valSrc, muxSrc));

  // Group C (11)
  push(efMul(halted, om(isOp[0])));

  const tMix = efAdd(efAdd(valDst, valSrc), imm);
  const isKeep = efAdd(efAdd(isOp[0], isOp[8]), isOp[10]);
  let aluRes = efMul(isKeep, efSub(res, valDst));
  aluRes = efAdd(aluRes, efMul(isOp[1], efSub(efSub(res, valDst), valSrc)));
  aluRes = efAdd(aluRes, efMul(isOp[2], efAdd(efSub(res, valDst), valSrc)));
  aluRes = efAdd(aluRes, efMul(isOp[3], efSub(res, efMul(valDst, valSrc))));
  aluRes = efAdd(aluRes, efMul(isOp[4], efSub(efSub(res, valDst), imm)));
  aluRes = efAdd(aluRes, efMul(isOp[5], efSub(res, valSrc)));
  aluRes = efAdd(aluRes, efMul(isOp[6], efSub(res, imm)));
  aluRes = efAdd(aluRes, efMul(isOp[7], efSub(res, isZero)));
  aluRes = efAdd(aluRes, efMul(isOp[12], efSub(efSub(res, efMul(efSq(aux), tMix)), valDst)));
  push(aluRes);

  const isZop = efAdd(isOp[7], isOp[8]);
  push(efMul(efMul(isZop, valSrc), isZero));
  push(efMul(isZop, efSub(efMul(valSrc, aux), om(isZero))));
  push(efMul(isOp[10], valSrc));

  const dShr = efSub(valSrc, efScale(res, 4n));
  const uShr = efSubBase(dShr, 2n);
  push(efMul(isOp[11], efAdd(efScale(aux, 6n), efMul(uShr, efSubBase(efSq(uShr), 1n)))));
  push(efMul(efMul(isOp[11], aux), dShr));

  const t3 = efMul(efSq(tMix), tMix);
  push(efMul(isOp[12], efSub(aux, t3)));

  const usesAux = efAdd(efAdd(isZop, isOp[11]), isOp[12]);
  push(efMul(om(usesAux), aux));
  push(efMul(om(efAdd(isZop, isOp[11])), isZero));
  let s7 = EF_ZERO;
  for (let i = N_DIG - 1; i >= 0; i--) s7 = efAdd(efScale(s7, 7n), col[N_MAIN + i]);
  s7 = efAdd([s7[0] + (POW7_22 - 1n) / 2n, s7[1], s7[2]], efMul(isZero, efAddBase(aux, SHR_WB)));
  push(efMul(isOp[11], efSub(res, s7)));

  // Group D (11)
  for (let k = 0; k < 8; k++) {
    const target = efAdd(col[k], efMul(isDst[k], efSub(res, col[k])));
    push(efMul(notLast, efSub(next[k], target)));
  }
  const pcPlus1 = efAddBase(pc, 1n);
  const pcTarget = efAdd(
    efSub(pcPlus1, isOp[0]),
    efMul(efMul(isOp[8], om(isZero)), efSub(imm, pcPlus1)),
  );
  push(efMul(notLast, efSub(next[8], pcTarget)));
  push(efMul(notLast, efSub(next[9], efAddBase(clk, 1n))));
  push(efMul(notLast, efSub(next[10], isOp[0])));

  // Group E (16)
  for (let k = 0; k < 4; k++) push(efMul(isFirst, efSubBase(col[k], stateIn[k])));
  for (let k = 4; k < 8; k++) push(efMul(isFirst, col[k]));
  push(efMul(isFirst, pc));
  push(efMul(isFirst, clk));
  push(efMul(isFirst, halted));
  for (let k = 0; k < 4; k++) push(efMul(isLast, efSubBase(col[k], stateOut[k])));
  push(efMul(isLast, om(isOp[0])));

  return acc;
}

function evalN11JS(v, g) {
  const om = (x) => efSub(EF_ONE, x);
  const g2 = efSq(g), g4 = efSq(g2), g8 = efSq(g4);
  const p01 = efMul(efAdd(om(v[0]), efMul(g, v[0])), efAdd(om(v[1]), efMul(g2, v[1])));
  const p2 = efAdd(om(v[2]), efMul(g4, v[2]));
  const hi = efMul(efMul(g8, om(v[2])), efSub(p01, efMul(efMul(efMul(g2, g), v[0]), v[1])));
  return efAdd(efMul(om(v[3]), efMul(p01, p2)), efMul(v[3], hi));
}

function evalW0MinivmJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (x) => efSub(EF_ONE, x);
  const eq1 = (a, b) => efAdd(efMul(a, b), efMul(om(a), om(b)));

  let colW = EF_ONE, gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    colW = efMul(colW, efAdd(om(z[7 + b]), efMul(gp, z[7 + b])));
    gp = efSq(gp);
  }
  const digW = efMul(efMul(gp, efAdd(om(z[8]), efMul(gammaCol, z[8]))), evalN11JS(z.slice(9, 13), efSq(gammaCol)));
  const nxtW = efMul(om(z[11]), evalN11JS(z.slice(7, 11), betaSh));

  const locPart = efMul(evalEqJS(rZc.slice(1, 6), z.slice(2, 7)), efAdd(
    efMul(efMul(efMul(om(z[0]), eq1(rZc[0], z[1])), eq1(rZc[6], z[12])), colW),
    efMul(efMul(efMul(z[0], eq1(rZc[6], z[1])), eq1(rZc[0], z[7])), digW),
  ));
  const eqSh = efMul(evalEqJS(rSh.slice(0, 6), z.slice(1, 7)), eq1(rSh[6], z[12]));
  const witPart = efAdd(locPart, efMul(efMul(eta, om(z[0])), efMul(eqSh, nxtW)));

  const laneW = efAdd(
    efAdd(efMul(om(z[2]), om(z[3])), efMul([0n, 1n, 0n], efMul(z[2], om(z[3])))),
    efMul([0n, 0n, 1n], efMul(om(z[2]), z[3])),
  );

  const eq6 = expandEqBitsJS(z.slice(6, 12));
  const eta2 = efSq(eta), eta3 = efMul(eta2, eta), eta4 = efMul(eta3, eta), eta5 = efMul(eta4, eta);
  let zcAcc = efMul(eq6[0], efAdd(efScale(eta2, 128n), eta3));
  let k = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    let rp = rZc[i];
    for (let d = 1; d <= DEG_ZC; d++) {
      zcAcc = efAdd(zcAcc, efMul(eq6[k++], efAdd(efScale(eta2, 64n), efMul(eta3, rp))));
      rp = efMul(rp, rZc[i]);
    }
  }
  let shAcc = efMul(eq6[0], efAdd(efScale(eta4, 128n), eta5));
  let ks = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    const r1 = rSh[i], r2 = efSq(r1);
    shAcc = efAdd(shAcc, efMul(eq6[ks++], efAdd(efScale(eta4, 64n), efMul(eta5, r1))));
    shAcc = efAdd(shAcc, efMul(eq6[ks++], efAdd(efScale(eta4, 64n), efMul(eta5, r2))));
  }
  const maskPart = efMul(efMul(efMul(efMul(z[0], z[1]), efMul(om(z[4]), om(z[5]))), laneW), efAdd(efMul(om(z[12]), zcAcc), efMul(z[12], shAcc)));
  return efAdd(witPart, maskPart);
}

// Non-throwing Post-Order DFS pruned multiproof sharder matching CashVM MERKLE_PRUNED!
const ZERO32 = new Uint8Array(32);
function shardPrunedMultiproofSafe(height, allLeaves, allSibs, subIndices) {
  if (subIndices.length === 0) return Buffer.alloc(0);
  const nodes = Array.from({length: height + 1}, () => new Map());
  let cur = allLeaves.map(([idx, h]) => [idx, h]);
  let sPos = 0;
  for (let lvl = 0; lvl < height; lvl++) {
    for (const [idx, h] of cur) nodes[lvl].set(idx, h);
    const next = [];
    let i = 0;
    while (i < cur.length) {
      const [idx, h] = cur[i];
      if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1][0] === idx + 1) {
        next.push([idx >> 1, sha256(h, cur[i + 1][1])]);
        i += 2;
      } else {
        const sib = sPos < allSibs.length ? allSibs[sPos++] : ZERO32;
        nodes[lvl].set(idx ^ 1, sib);
        next.push([idx >> 1, (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h)]);
        i += 1;
      }
    }
    cur = next;
  }
  const subSibs = [];
  const stack = [];
  for (let k = 0; k < subIndices.length; k++) {
    let idx = subIndices[k];
    const stopLvl = k + 1 < subIndices.length
      ? 31 - Math.clz32((idx ^ subIndices[k + 1]) >>> 0)
      : height;
    let lvl = 0;
    while (lvl < stopLvl) {
      const savedLvl = stack.length > 0 ? stack[stack.length - 1] : height + 1;
      const target = Math.min(stopLvl, savedLvl);
      while (lvl < target) {
        subSibs.push(nodes[lvl].get(idx ^ 1) ?? ZERO32);
        idx >>= 1;
        lvl++;
      }
      if (lvl === savedLvl) {
        stack.pop();
        idx >>= 1;
        lvl++;
      }
    }
    if (k + 1 < subIndices.length) stack.push(stopLvl);
  }
  return Buffer.concat(subSibs);
}

export function encode({proof, publicValues, outputs}) {
  const buf = Uint8Array.from(proof);
  let pos = 0;
  const take = (n) => {
    if (pos + n <= buf.length) {
      const s = buf.subarray(pos, pos + n);
      pos += n;
      return s;
    }
    const out = new Uint8Array(n);
    if (pos < buf.length) out.set(buf.subarray(pos));
    pos += n;
    return out;
  };

  const progHashRaw = publicValues.slice(0, 4).map(BigInt);
  const stateInRaw = publicValues.slice(4, 8).map(BigInt);
  const stateOutRaw = publicValues.slice(8, 12).map(BigInt);
  const pub96 = Buffer.concat([
    ...progHashRaw.map(u64leRaw),
    ...stateInRaw.map(u64leRaw),
    ...stateOutRaw.map(u64leRaw),
  ]);
  const stateInMod = stateInRaw.map(modP);
  const stateOutMod = stateOutRaw.map(modP);
  const ctxLanes = outputs ? ctxLanesFromOutputs(outputs) : publicValues.slice(12, 16).map((x) => modP(BigInt(x)));

  const prog320 = take(PROG_BYTES_LEN);

  const tr = new Transcript();
  tr.observe(Buffer.concat([pub96, ...ctxLanes.map(u64leRaw)]));

  const headStart = pos;
  const rt0 = take(32); tr.observe(rt0);
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < LOG_STEPS; i++) tr.squeezeEF(); // tau[0..6]
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(DEG_ZC * 24)); rZc.push(tr.squeezeEF()); }
  const outEvals = take((N_COLS + N_NEXT + 1) * 24);
  tr.observe(outEvals);
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEFMod(outEvals, 24 * i));
  const colEval = Array.from({length: N_COLS}, (_, i) => readEFMod(outEvals, 24 * (N_NEXT + 1 + i)));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rSh = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(48)); rSh.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sigma_shift || v_g_sh
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();

  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    if (FOLD_POW > 0) tr.advancePow(FOLD_POW, take(8));
    alphas0.push(tr.squeezeEF());
  }
  const fpoly = take(FINAL_LEN * 24); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (QUERY_POW > 0) tr.advancePow(QUERY_POW, take(8));
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const proofHead = buf.subarray(headStart, Math.min(pos, buf.length));

  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib0Count = readU16le(take(2), 0);
  const sib0 = [];
  for (let i = 0; i < sib0Count; i++) sib0.push(take(32));

  const pos0 = Uint8Array.from(q0Raw.map((x) => q0Unique.indexOf(x)));
  const shared = Buffer.concat([
    rt0,
    ...alphas0.map(encodeEF),
    ...alphaFin.map(encodeEF),
    ...rZc.map(encodeEF),
    ...rSh.map(encodeEF),
    encodeEF(alphaAir),
    encodeEF(gammaCol),
    encodeEF(betaSh),
    encodeEF(eta),
    Uint8Array.of(q0Unique.length),
    ...q0Unique.map(u32le),
    pos0,
  ]);

  const airV = evalMinivmAirJS(rZc, colEval, nextEval, prog320, stateInMod, stateOutMod, alphaAir);
  const w0V = evalW0MinivmJS([...alphas0, ...alphaFin], rZc, rSh, gammaCol, betaSh, eta);
  const aux48 = Buffer.concat([encodeEF(airV), encodeEF(w0V)]);

  const all0 = t0Leaves.map((l) => [l.idx, l.hash]);
  const ranges = [
    [0, Q0_SHARD0],
    [Q0_SHARD0, q0Unique.length],
  ];
  const shardItems = ranges.map(([lo, hi], si) => {
    const subIdx = q0Unique.slice(lo, hi);
    const sibs = shardPrunedMultiproofSafe(TREE0_H, all0, sib0, subIdx);
    const leaves = Buffer.concat(t0Leaves.slice(lo, hi).map((l) => l.raw));
    const pad = new Uint8Array(Math.max(0, PAD_TARGETS[si] - sibs.length));
    return [leaves, sibs, pad];
  });

  const items = [
    [pub96, prog320, proofHead, shared],
    [BLOB1, aux48],
    shardItems[0],
    shardItems[1],
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
