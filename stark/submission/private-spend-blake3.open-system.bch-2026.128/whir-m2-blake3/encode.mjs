// encode.mjs: pure witness encoder for whir-m2-blake3 (11-input 2-blob BCH-2026 P2S verifier).
// Zero verdict logic (RULES §6): never checks proof validity, never refuses a shape-valid proof,
// and passes raw proof bytes faithfully into the 11 input unlockings so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));
const BLOB2 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob2.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const INV_2 = (P + 1n) / 2n;
const M64 = (1n << 64n) - 1n;
const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;

const LOG_ROWS = 13;
const N_ROWS = 1 << LOG_ROWS;
const N_COLS = 32;
const N_NEXT = 4;
const DEG_ZC = 6;
const GKR_DEPTH = 15;

const M0 = 19;
const LB0 = 8;
const LOG_N0 = M0 + LB0;
const K0 = 5;
const K1 = 4;
const K2 = 3;
const M1 = M0 - K0;
const M2 = M1 - K1;
const M_FINAL = M2 - K2;
const FINAL_LEN = 1 << M_FINAL;

const LOG_N1 = LOG_N0 - 1;
const LOG_N2 = LOG_N1 - 1;
const TREE_H = 22;
const LEAF0_ELEMS = 1 << K0;
const LEAF1_ELEMS = 1 << K1;
const LEAF2_ELEMS = 1 << K2;

const Q0 = 26;
const Q1 = 17;
const Q2 = 14;
const SALT_BYTES = 16;
const ZK_FLAGS = 0x07;
const FOLD_POW = [21, 27, 21];
const QUERY_POW = [28, 28, 27];

const Q0_SHARDS = [9, 9, 8];
const Q1_SHARDS = [9, 8];
const Q2_SHARDS = [7, 7];
const T0_SIB_PAD_TARGETS = [5408, 5408, 4864];
const T1_SIB_PAD_TARGETS = [5408, 4864];
const T2_SIB_PAD_TARGET = 4288;
const GKR_PAD = 1750;
const AIR_PAD = 60;

const ROOT_T0_WORDS = [612632117, 2129909794, 1889084066, 2488352936, 1367479843, 2813683299, 2281325261, 2871656358];

const BLAKE3_IV = [
  0x6A09E667n, 0xBB67AE85n, 0x3C6EF372n, 0xA54FF53An,
  0x510E527Fn, 0x9B05688Cn, 0x1F83D9ABn, 0x5BE0CD19n,
];
const G_INDICES = [
  [0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15],
  [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14],
];
const MSG_SCHED = [
  [[0, 1], [2, 3], [4, 5], [6, 7], [8, 9], [10, 11], [12, 13], [14, 15]],
  [[2, 6], [3, 10], [7, 0], [4, 13], [1, 11], [12, 5], [9, 14], [15, 8]],
  [[3, 4], [10, 12], [13, 2], [7, 14], [6, 5], [9, 0], [11, 15], [8, 1]],
  [[10, 7], [12, 9], [14, 3], [13, 15], [4, 0], [11, 2], [5, 8], [1, 6]],
  [[12, 13], [9, 11], [15, 10], [14, 8], [7, 2], [5, 3], [0, 1], [6, 4]],
  [[9, 14], [11, 5], [8, 12], [15, 1], [13, 3], [0, 10], [2, 6], [4, 7]],
  [[11, 15], [5, 0], [1, 9], [8, 6], [14, 10], [2, 12], [3, 4], [7, 13]],
];

const modP = (x) => ((x % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;
function fPow(base, exp) {
  let r = 1n, b = modP(base), e = BigInt(exp);
  while (e > 0n) {
    if (e & 1n) r = (r * b) % P;
    b = (b * b) % P;
    e >>= 1n;
  }
  return r;
}
const fInv = (a) => fPow(a, P - 2n);
function twoAdicGen(logN) {
  let g = PRIMITIVE_ROOT_32;
  for (let i = logN; i < 32; i++) g = fMul(g, g);
  return g;
}
const W22 = twoAdicGen(TREE_H);
const W_INV_N0 = fInv(twoAdicGen(LOG_N0));
const W_INV_N1 = fInv(twoAdicGen(LOG_N1));
const W_INV_N2 = fInv(twoAdicGen(LOG_N2));
const W_INV_K = [0n, fInv(twoAdicGen(1)), fInv(twoAdicGen(2)), fInv(twoAdicGen(3)), fInv(twoAdicGen(4)), fInv(twoAdicGen(5))];

const efZero = () => [0n, 0n, 0n];
const efOne = () => [1n, 0n, 0n];
const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efNeg = (a) => [(P - a[0]) % P, (P - a[1]) % P, (P - a[2]) % P];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
const efAddBase = (a, s) => [fAdd(a[0], s), a[1], a[2]];
const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
const efSq = (a) => efMul(a, a);

const sha256 = (...chunks) => {
  const h = createHash('sha256');
  for (const c of chunks) h.update(c);
  return Uint8Array.from(h.digest());
};

function u16le(v) {
  const b = new Uint8Array(2);
  new DataView(b.buffer).setUint16(0, v & 0xffff, true);
  return b;
}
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
function bitrev(x, bits) {
  let r = 0;
  for (let i = 0; i < bits; i++) { r = (r << 1) | (x & 1); x >>= 1; }
  return r;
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
    parts.push(uLe(o.valueSatoshis ?? o.valueSats, 8), uLe(cat.length, 1), cat, uLe(com.length, 2), com, uLe(amt, 8), uLe(lb.length, 4), lb);
  }
  const h = sha256(Buffer.concat(parts));
  return [0, 1, 2, 3].map((k) => {
    let v = 0n;
    for (let i = 6; i >= 0; i--) v = (v << 8n) | BigInt(h[7 * k + i]);
    return v;
  });
}

function domainHeader() {
  const h = new Uint8Array(32);
  h.set(Buffer.from('whir-m2-b3'), 0);
  h[10] = M0; h[11] = LB0;
  h[12] = K0; h[13] = K1; h[14] = K2;
  h[15] = Q0; h[16] = Q1; h[17] = Q2;
  h[18] = M_FINAL; h[19] = GKR_DEPTH; h[20] = DEG_ZC;
  h[21] = SALT_BYTES; h[22] = ZK_FLAGS;
  h[23] = FOLD_POW[0]; h[24] = FOLD_POW[1]; h[25] = FOLD_POW[2];
  h[26] = QUERY_POW[0]; h[27] = QUERY_POW[1]; h[28] = QUERY_POW[2];
  h[29] = 0x02; h[30] = 0x00; h[31] = 0x01;
  return h;
}

class Transcript {
  constructor() { this.st = sha256(domainHeader()); }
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
    if (bits > 0) this.st = sha256(this.st, Uint8Array.of(3), nonceBytes);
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

function evalFinalMleJS(fpolyBytes, alphaFin) {
  let vals = Array.from({length: FINAL_LEN}, (_, i) => readEFMod(fpolyBytes, i * 24));
  for (const r of alphaFin) {
    const next = [];
    for (let i = 0; i < vals.length; i += 2) next.push(efAdd(vals[i], efMul(r, vals[i + 1])));
    vals = next;
  }
  return vals[0];
}

function evalEqJS(a, b) {
  let acc = efOne();
  for (let i = 0; i < a.length; i++) {
    acc = efMul(acc, efAdd(efMul(a[i], b[i]), efMul(efSub(efOne(), a[i]), efSub(efOne(), b[i]))));
  }
  return acc;
}
function powVecEF(u, m) {
  const out = [];
  let cur = u;
  for (let i = 0; i < m; i++) { out.push(cur); cur = efSq(cur); }
  return out;
}
function powVecBase(u, m) {
  const out = [];
  let cur = u;
  for (let i = 0; i < m; i++) { out.push([cur, 0n, 0n]); cur = fMul(cur, cur); }
  return out;
}
function evalPolyEF(c, x) {
  let acc = efZero();
  for (let i = c.length - 1; i >= 0; i--) acc = efAdd(efMul(acc, x), c[i]);
  return acc;
}

function foldLeafBaseK5(leafBytes, leafIdx, alphas0) {
  let yBaseInv = fPow(W_INV_N0, leafIdx);
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(LEAF0_ELEMS / 2);
  for (let m = 0; m < LEAF0_ELEMS / 2; m++) {
    const v0 = modP(readU64le(leafBytes, 16 * m));
    const v1 = modP(readU64le(leafBytes, 16 * m + 8));
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(W_INV_K[K0], bitrev(m, K0 - 1));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  yBaseInv = fMul(yBaseInv, yBaseInv);
  for (let s = 1; s < K0; s++) {
    const pairs = 1 << (K0 - 1 - s);
    const wInv = W_INV_K[K0 - s];
    const halfAs = efScale(alphas0[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, K0 - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

function foldLeafEF(leafBytes, leafIdx, alphas, wInvN) {
  const k = alphas.length;
  const n = 1 << k;
  let yBaseInv = fPow(wInvN, leafIdx);
  const cur = Array.from({length: n}, (_, i) => readEFMod(leafBytes, 24 * i));
  for (let s = 0; s < k; s++) {
    const pairs = 1 << (k - 1 - s);
    const wInv = W_INV_K[k - s];
    const halfAs = efScale(alphas[s], fMul(INV_2, yBaseInv));
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, bitrev(m, k - 1 - s));
      cur[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    yBaseInv = fMul(yBaseInv, yBaseInv);
  }
  return cur[0];
}

function eq3Table(x0, x1, x2) {
  const om = (v) => efSub(efOne(), v);
  const o0 = om(x0), o1 = om(x1), o2 = om(x2);
  const e00 = efMul(o0, o1), e10 = efMul(x0, o1), e01 = efMul(o0, x1), e11 = efMul(x0, x1);
  return [
    efMul(e00, o2), efMul(e10, o2), efMul(e01, o2), efMul(e11, o2),
    efMul(e00, x2), efMul(e10, x2), efMul(e01, x2), efMul(e11, x2),
  ];
}

function evalRowCoordsJS(x) {
  const one = efOne();
  const om = (v) => efSub(one, v);
  const o0 = om(x[0]), o1 = om(x[1]), o3 = om(x[3]), o4 = om(x[4]);
  const o8 = om(x[8]), o9 = om(x[9]), o10 = om(x[10]), o11 = om(x[11]), o12 = om(x[12]);

  const eqI = eq3Table(x[0], x[1], x[2]);
  const eqG = eq3Table(x[2], x[3], x[4]);
  const eqR = eq3Table(x[5], x[6], x[7]);

  const isActiveComp = efAdd(o12, efMul(efMul(x[12], o11), efSub(one, efMul(x[10], x[9]))));
  const o9_12 = efMul(efMul(efMul(o9, o10), o11), o12);
  const isC0 = efMul(o8, o9_12);
  const isC1 = efMul(x[8], o9_12);
  const x10_o11_x12 = efMul(efMul(x[10], o11), x[12]);
  const isC21 = efMul(efMul(x[8], o9), x10_o11_x12);
  const isC22 = efMul(efMul(o8, x[9]), x10_o11_x12);
  const isFinMuxComp = efSub(efSub(isActiveComp, isC1), isC21);

  const r7 = efMul(efMul(x[5], x[6]), x[7]);
  const isQg = efSub(one, r7);
  const isS0 = efMul(efMul(isQg, o0), o1);
  const isS1 = efMul(efMul(isQg, x[0]), o1);
  const isS2 = efMul(efMul(isQg, o0), x[1]);
  const isS3 = efMul(efMul(isQg, x[0]), x[1]);
  const isS02 = efMul(isQg, o0);
  const isS13 = efMul(isQg, x[0]);

  const isFin = efMul(efMul(r7, o3), o4);
  const isFinLt7 = efMul(isFin, efSub(one, eqI[7]));
  const isIv = efMul(r7, efSub(efAdd(x[3], x[4]), efScale(efMul(x[3], x[4]), 2n)));
  const is248 = efMul(efMul(r7, x[3]), x[4]);
  const isXorRow = efMul(isActiveComp, efAdd(isQg, isFin));

  const cVal = efAdd(efAdd(efAdd(efAdd(x[8], efScale(x[9], 2n)), efScale(x[10], 4n)), efScale(x[11], 8n)), efScale(x[12], 16n));
  const iVal = efAdd(efAdd(x[0], efScale(x[1], 2n)), efScale(x[2], 4n));
  const b4Val = efAdd(iVal, efScale(x[3], 8n));
  const a4Val = efAdd(efAdd(efAdd(x[4], efScale(x[5], 2n)), efScale(x[6], 4n)), efScale(x[7], 8n));

  let xor4Val = efZero();
  for (let k = 0; k < 4; k++) {
    const bx = efSub(efAdd(x[4 + k], x[k]), efScale(efMul(x[4 + k], x[k]), 2n));
    xor4Val = efAdd(xor4Val, efScale(bx, 1n << BigInt(k)));
  }

  const epochIn = efAdd(efAdd(efAdd(x[4], efScale(x[5], 2n)), efScale(x[6], 4n)), efScale(x[7], 8n));
  let ia = efZero(), ib = efZero(), ic = efZero(), id = efZero();
  for (let g = 0; g < 8; g++) {
    ia = efAdd(ia, efScale(eqG[g], BigInt(G_INDICES[g][0])));
    ib = efAdd(ib, efScale(eqG[g], BigInt(G_INDICES[g][1])));
    ic = efAdd(ic, efScale(eqG[g], BigInt(G_INDICES[g][2])));
    id = efAdd(id, efScale(eqG[g], BigInt(G_INDICES[g][3])));
  }
  let imx = efZero(), imy = efZero();
  for (let r = 0; r < 7; r++) {
    let sx = efZero(), sy = efZero();
    for (let g = 0; g < 8; g++) {
      sx = efAdd(sx, efScale(eqG[g], BigInt(MSG_SCHED[r][g][0])));
      sy = efAdd(sy, efScale(eqG[g], BigInt(MSG_SCHED[r][g][1])));
    }
    imx = efAdd(imx, efMul(eqR[r], sx));
    imy = efAdd(imy, efMul(eqR[r], sy));
  }

  let ivLo = efZero();
  for (let i = 0; i < 8; i++) ivLo = efAdd(ivLo, efScale(eqI[i], BLAKE3_IV[i]));
  let ivHi = efZero();
  for (let i = 0; i < 4; i++) ivHi = efAdd(ivHi, efScale(eqI[i], BLAKE3_IV[i]));
  ivHi = efAdd(efAdd(ivHi, efScale(eqI[6], 64n)), efScale(eqI[7], 0x0Bn));
  const initVBase = efAdd(efMul(o4, ivLo), efMul(x[4], ivHi));
  const eq4W15 = efMul(x[4], eqI[7]);

  return {
    x, eqI, eqG, eqR,
    isActiveComp, isC0, isC1, isC21, isC22, isFinMuxComp,
    r7, isQg, isS0, isS1, isS2, isS3, isS02, isS13,
    isFin, isFinLt7, isIv, is248, isXorRow,
    cVal, iVal, b4Val, a4Val, xor4Val, epochIn,
    ia, ib, ic, id, imx, imy, initVBase, eq4W15,
  };
}

function reconNib8(arr) {
  let acc = efZero();
  for (let j = 7; j >= 0; j--) acc = efAdd(efScale(acc, 16n), arr[j]);
  return acc;
}
function reconRot(z, rot) {
  let acc = efZero();
  for (let j = 7; j >= 0; j--) acc = efAdd(efScale(acc, 16n), z[(j + rot) & 7]);
  return acc;
}
function rotr7JS(z, b7) {
  const lo3 = efSub(z[1], efScale(b7, 8n));
  const zLo7 = efAdd(z[0], efScale(lo3, 16n));
  let hi24 = efZero();
  for (let j = 7; j >= 2; j--) hi24 = efAdd(efScale(hi24, 16n), z[j]);
  const zHi25 = efAdd(b7, efScale(hi24, 2n));
  return efAdd(zHi25, efScale(zLo7, 1n << 25n));
}

function evalM2AirJS(rc, col, next, pubRoot, pubNf, alphaAir) {
  const xRec = reconNib8(col.slice(8, 16));
  const yRec = reconNib8(col.slice(16, 24));
  const zRec = reconNib8(col.slice(24, 32));
  const r16 = reconRot(col.slice(24, 32), 4);
  const r12 = reconRot(col.slice(24, 32), 3);
  const r8 = reconRot(col.slice(24, 32), 2);
  const r7Val = rotr7JS(col.slice(24, 32), col[6]);

  const [stA, stB, stC, stD, msgW, carry, b7, c7] = col.slice(0, 8);
  const one = efOne(), two = [2n, 0n, 0n];
  const ac = rc.isActiveComp;
  const acS0 = efMul(ac, rc.isS0), acS1 = efMul(ac, rc.isS1), acS2 = efMul(ac, rc.isS2), acS3 = efMul(ac, rc.isS3);
  const acS02 = efMul(ac, rc.isS02), acS13 = efMul(ac, rc.isS13);
  const acFin = efMul(ac, rc.isFin), acFinLt7 = efMul(ac, rc.isFinLt7);

  let nfMle = efZero(), rootMle = efZero();
  for (let i = 0; i < 8; i++) {
    nfMle = efAdd(nfMle, efScale(rc.eqI[i], BigInt(pubNf[i])));
    rootMle = efAdd(rootMle, efScale(rc.eqI[i], BigInt(pubRoot[i])));
  }

  const uR7 = efSub(col[25], efScale(b7, 8n));
  const dir = stD, sib = col[5], omDir = efSub(one, dir);
  const leftMux = efAdd(efMul(omDir, stC), efMul(dir, sib));
  const rightMux = efAdd(efMul(dir, stC), efMul(omDir, sib));
  const finMuxSel = efMul(rc.isFinMuxComp, rc.isFin);
  const flagDelta = efMul(rc.eq4W15, efAdd(efScale(rc.isC0, 0x20n), efScale(rc.isC1, 0x40n)));

  const cList = [
    efMul(efMul(efMul(acS02, carry), efSub(carry, one)), efSub(carry, two)),
    efMul(efMul(acS13, carry), efSub(carry, one)),
    efMul(efMul(acS3, b7), efSub(b7, one)),
    efMul(efMul(acFin, dir), efSub(dir, one)),
    efMul(acFinLt7, efSub(next[3], dir)),
    efMul(acS02, efSub(efAdd(yRec, efScale(carry, 1n << 32n)), efAdd(efAdd(stA, stB), msgW))),
    efMul(acS13, efSub(efAdd(yRec, efScale(carry, 1n << 32n)), efAdd(stC, stD))),
    efMul(acS02, efSub(xRec, stD)),
    efMul(acS13, efSub(xRec, stB)),
    efMul(acFin, efSub(xRec, stA)),
    efMul(acFin, efSub(yRec, stB)),
    efMul(acFin, efSub(zRec, stC)),
    efMul(acS0, efSub(next[0], yRec)),
    efMul(acS0, efSub(next[1], stB)),
    efMul(acS0, efSub(next[2], stC)),
    efMul(acS0, efSub(next[3], r16)),
    efMul(acS1, efSub(next[0], stA)),
    efMul(acS1, efSub(next[1], r12)),
    efMul(acS1, efSub(next[2], yRec)),
    efMul(acS1, efSub(next[3], stD)),
    efMul(acS2, efSub(next[0], yRec)),
    efMul(acS2, efSub(next[1], stB)),
    efMul(acS2, efSub(next[2], stC)),
    efMul(acS2, efSub(next[3], r8)),
    efMul(efMul(ac, efAdd(rc.isS0, rc.isFin)), efSub(c7, stB)),
    efMul(acS3, efSub(c7, r7Val)),
    efMul(acS3, efSub(msgW, efAdd(uR7, [8n, 0n, 0n]))),
    efMul(rc.isIv, efSub(efMul(ac, efSub(yRec, rc.initVBase)), flagDelta)),
    efMul(finMuxSel, efSub(msgW, leftMux)),
    efMul(finMuxSel, efSub(b7, rightMux)),
    efMul(efMul(rc.isC0, rc.is248), efSub(msgW, stC)),
    efMul(efMul(rc.isC1, rc.is248), efSub(msgW, c7)),
    efMul(efMul(rc.isC1, rc.is248), efSub(b7, stA)),
    efMul(rc.isC22, efSub(col[25], rc.a4Val)),
    efMul(rc.isC22, b7),
    efMul(rc.isC22, efSub(msgW, rc.xor4Val)),
    efMul(efMul(rc.isC1, rc.isFin), efSub(stC, nfMle)),
    efMul(efMul(rc.isC21, rc.isFin), efSub(stC, rootMle)),
  ];

  let acc = efZero();
  for (let k = cList.length - 1; k >= 0; k--) acc = efAdd(efMul(acc, alphaAir), cList[k]);
  return acc;
}

function combine4JS(n, d) {
  const d01 = efMul(d[0], d[1]), d23 = efMul(d[2], d[3]);
  const p01 = efAdd(efMul(n[0], d[1]), efMul(n[1], d[0]));
  const p23 = efAdd(efMul(n[2], d[3]), efMul(n[3], d[2]));
  return [efAdd(efMul(p01, d23), efMul(p23, d01)), efMul(d01, d23)];
}

function evalM2LeafCombinedJS(rc, col, gamma, beta, rGroup, lambdaLu) {
  const b2 = efSq(beta), b3 = efMul(b2, beta), b4 = efMul(b3, beta);
  const enc4 = (t0, t1, t2, t3) => efAdd(efAdd(efAdd(efAdd(gamma, t0), efMul(beta, t1)), efMul(b2, t2)), efMul(b3, t3));
  const enc5 = (t0, t1, t2, t3, t4) => efAdd(enc4([t0, 0n, 0n], t1, t2, t3), efMul(b4, t4));
  const x = rc.x, one = efOne(), ac = rc.isActiveComp;

  const crossHi = efMul(efMul(efMul(x[10], x[9]), x[8]), rc.is248);
  const isBlindTag = efMul(x[11], efAdd(x[12], efMul(efSub(one, x[12]), crossHi)));
  const tag0 = efAdd([1n, 0n, 0n], efScale(isBlindTag, 3n));
  const tagXor4 = [1n, 0n, 0n];

  const sgn0 = efSub(one, efScale(x[0], 2n));
  const sgn12 = efSub(one, efScale(x[12], 2n));
  const gkrBlind = efMul(
    efAdd(efMul(efMul(efMul(sgn0, x[12]), x[11]), efSub(one, x[10])), efMul(efMul(sgn12, x[11]), crossHi)),
    col[7],
  );

  const nXor = rc.isXorRow;
  const g0 = combine4JS([efAdd(nXor, gkrBlind), nXor, nXor, nXor], [
    enc4(tag0, col[8], col[16], col[24]),
    enc4(tagXor4, col[9], col[17], col[25]),
    enc4(tagXor4, col[10], col[18], col[26]),
    enc4(tagXor4, col[11], col[19], col[27]),
  ]);
  const g1 = combine4JS([nXor, nXor, nXor, nXor], [
    enc4(tagXor4, col[12], col[20], col[28]),
    enc4(tagXor4, col[13], col[21], col[29]),
    enc4(tagXor4, col[14], col[22], col[30]),
    enc4(tagXor4, col[15], col[23], col[31]),
  ]);

  const r7 = rc.r7, isQg = rc.isQg, r7x4 = efMul(r7, x[4]);
  const epBaseR = efAdd(efAdd(efScale(x[5], 2n), efScale(x[6], 4n)), efScale(x[7], 8n));
  const ep8 = efAdd(efAdd(epBaseR, efMul(isQg, efAdd(x[0], x[4]))), r7x4);
  const w8 = efAdd(efMul(isQg, rc.ia), efMul(r7, rc.iVal));
  const c8 = efSub(rc.cVal, efMul(rc.isC1, r7x4));
  const d8 = enc5(2n, c8, ep8, w8, col[0]);

  const w9 = efAdd(efMul(isQg, rc.ib), efMul(r7, efAdd(rc.iVal, [8n, 0n, 0n])));
  const d9 = enc5(2n, rc.cVal, ep8, w9, col[7]);

  const d10 = enc5(2n, rc.cVal, efAdd(rc.epochIn, x[0]), rc.id, col[3]);

  const ep11 = efAdd(efAdd(epBaseR, efMul(isQg, x[4])), r7);
  const w11 = efAdd(efMul(isQg, rc.ic), efMul(r7, efAdd(rc.iVal, efScale(x[4], 8n))));
  const c11 = efAdd(rc.cVal, efMul(rc.isC0, r7x4));
  const d11 = enc5(2n, c11, ep11, w11, col[2]);

  const s0mS3 = efMul(isQg, efSub(efSub(one, x[0]), x[1]));
  const n8 = efAdd(efMul(ac, efAdd(s0mS3, rc.isFin)), efMul(rc.isC1, rc.is248));
  const n10 = efMul(ac, s0mS3);
  const n11 = efSub(efMul(ac, rc.isS0), efMul(rc.isC0, efAdd(rc.isFin, rc.is248)));
  const g2 = combine4JS([n8, n8, n10, n11], [d8, d9, d10, d11]);

  const yRec = reconNib8(col.slice(16, 24));
  const ep12 = efMul(isQg, efAdd(rc.epochIn, one));
  const wIv = efAdd(rc.iVal, efScale(x[4], 8n));
  const w12 = efAdd(efMul(isQg, rc.ic), efMul(r7, wIv));
  const d12 = enc5(2n, rc.cVal, ep12, w12, yRec);
  const n12 = efNeg(efMul(ac, efAdd(rc.isS3, rc.isIv)));

  const uR7 = efSub(col[25], efScale(col[6], 8n));
  const t2_13 = efAdd([8n, 0n, 0n], efMul(rc.isC22, efSub(rc.b4Val, [8n, 0n, 0n])));
  const d13 = enc4(tagXor4, uR7, t2_13, col[4]);
  const n13 = efSub(efMul(ac, rc.isS3), efMul(rc.isC22, col[7]));

  const c14 = efAdd(rc.cVal, efMul(efMul(r7, efSub(one, x[4])), efAdd(one, rc.isC0)));
  const m14 = efAdd(efAdd(efMul(efSub(one, x[1]), rc.imx), efMul(x[1], rc.imy)), efMul(r7, rc.iVal));
  const d14 = enc4([3n, 0n, 0n], c14, m14, col[4]);
  const msgWrSel = efAdd(efMul(rc.isFinMuxComp, rc.isFin), efMul(efAdd(rc.isC0, rc.isC1), rc.is248));
  const n14 = efSub(efMul(ac, rc.isS02), efScale(msgWrSel, 7n));

  const m15 = efAdd(rc.iVal, [8n, 0n, 0n]);
  const d15 = enc4([3n, 0n, 0n], c14, m15, col[6]);
  const n15 = efNeg(efScale(msgWrSel, 7n));
  const g3 = combine4JS([n12, n13, n14, n15], [d12, d13, d14, d15]);

  const o0 = efSub(one, rGroup[0]), o1 = efSub(one, rGroup[1]);
  const eqGr = [efMul(o0, o1), efMul(rGroup[0], o1), efMul(o0, rGroup[1]), efMul(rGroup[0], rGroup[1])];
  const groups = [g0, g1, g2, g3];
  let acc = efZero();
  for (let g = 0; g < 4; g++) acc = efAdd(acc, efMul(eqGr[g], efAdd(groups[g][0], efMul(lambdaLu, groups[g][1]))));
  return acc;
}

function evalW0M2JS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (v) => efSub(efOne(), v);
  const zRow = z.slice(1, 14);
  let colWGamma = efOne(), gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(z[14 + b]), efMul(gp, z[14 + b])));
    gp = efSq(gp);
  }
  const colWBeta = efMul(
    efMul(efMul(om(z[16]), om(z[17])), om(z[18])),
    efMul(efAdd(om(z[14]), efMul(betaSh, z[14])), efAdd(om(z[15]), efMul(efSq(betaSh), z[15]))),
  );
  const witPart = efMul(om(z[0]), efAdd(efMul(evalEqJS(rZc, zRow), colWGamma), efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta))));

  let midZero = efOne();
  for (let b = 3; b < 12; b++) midZero = efMul(midZero, om(z[b]));
  const laneW = efAdd(
    efAdd(efMul(om(z[1]), om(z[2])), efMul(efMul([0n, 1n, 0n], z[1]), om(z[2]))),
    efMul(efMul([0n, 0n, 1n], om(z[1])), z[2]),
  );
  let eq7 = [efOne()];
  for (let b = 0; b < 7; b++) {
    const zb = z[12 + b], omz = om(zb);
    const next = new Array(eq7.length * 2);
    for (let i = 0; i < eq7.length; i++) {
      next[i] = efMul(eq7[i], omz);
      next[i + eq7.length] = efMul(eq7[i], zb);
    }
    eq7 = next;
  }
  const eta2 = efSq(eta), eta3 = efMul(eta2, eta), eta4 = efMul(eta3, eta), eta5 = efMul(eta4, eta);
  const NR = BigInt(N_ROWS), HR = BigInt(N_ROWS / 2);

  let zcAcc = efMul(eq7[0], efAdd(efScale(eta2, NR), eta3));
  let k = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    let rp = rZc[i];
    for (let d = 1; d <= DEG_ZC; d++) {
      zcAcc = efAdd(zcAcc, efMul(eq7[k++], efAdd(efScale(eta2, HR), efMul(eta3, rp))));
      rp = efMul(rp, rZc[i]);
    }
  }
  let shAcc = efMul(eq7[96], efAdd(efScale(eta4, NR), eta5));
  let ks = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    const r1 = rSh[i], r2 = efSq(r1);
    shAcc = efAdd(shAcc, efMul(eq7[96 + ks++], efAdd(efScale(eta4, HR), efMul(eta5, r1))));
    shAcc = efAdd(shAcc, efMul(eq7[96 + ks++], efAdd(efScale(eta4, HR), efMul(eta5, r2))));
  }
  const maskPart = efMul(efMul(efMul(z[0], midZero), laneW), efAdd(zcAcc, shAcc));
  return efAdd(witPart, maskPart);
}

// Non-throwing Post-Order DFS pruned multiproof sharder matching CashVM MERKLE_PRUNED!
const ZERO32 = new Uint8Array(32);
function shardPrunedMultiproofSafe(height, allLeaves, allSibs, subIndices) {
  if (subIndices.length === 0) return Buffer.alloc(0);
  const nodes = Array.from({length: height + 1}, () => new Map());
  let cur = allLeaves.map(([idx, h]) => [idx, h]);
  let sp = 0;
  for (let lvl = 0; lvl < height; lvl++) {
    for (const [idx, h] of cur) nodes[lvl].set(idx, h);
    const next = [];
    for (let i = 0; i < cur.length; ) {
      const [idx, h] = cur[i];
      if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1][0] === idx + 1) {
        next.push([idx >> 1, sha256(h, cur[i + 1][1])]);
        i += 2;
      } else {
        const sib = sp < allSibs.length ? allSibs[sp++] : ZERO32;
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

function padSibs(sibs, target) {
  const out = Buffer.alloc(target);
  const copyLen = Math.min(sibs.length, target);
  sibs.copy(out, 0, 0, copyLen);
  return [u16le(copyLen >> 5), out];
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

  const nfLanes = publicValues.slice(4, 8).map(BigInt);
  const nfBytes = Buffer.concat(nfLanes.map(u64leRaw));
  const nfWords = [];
  for (let i = 0; i < 4; i++) {
    nfWords.push(Number(nfLanes[i] & 0xffffffffn));
    nfWords.push(Number((nfLanes[i] >> 32n) & 0xffffffffn));
  }
  const ctxLanes = outputs ? ctxLanesFromOutputs(outputs) : publicValues.slice(8, 12).map((x) => BigInt(x) & M64);

  const tr = new Transcript();
  tr.observe(Buffer.concat([...ROOT_T0_WORDS.map(u32le), nfBytes, ...ctxLanes.map(u64leRaw)]));

  const rt0 = take(32);
  tr.observe(rt0);
  const gammaLu = tr.squeezeEF();
  const betaLu = tr.squeezeEF();
  const stGkr0 = Uint8Array.from(tr.st);

  // 15 GKR layers (pure transcript & claim propagation — zero checks!)
  const gkrLayers = [];
  const bnd0 = take(96);
  gkrLayers.push(bnd0);
  const pl0 = readEFMod(bnd0, 0), ql0 = readEFMod(bnd0, 24), pr0 = readEFMod(bnd0, 48), qr0 = readEFMod(bnd0, 72);
  tr.observe(bnd0);
  const alpha0 = tr.squeezeEF();
  let mu = tr.squeezeEF();
  let rCur = [alpha0];
  let pCur = efAdd(efMul(efSub(efOne(), alpha0), pl0), efMul(alpha0, pr0));
  let qCur = efAdd(efMul(efSub(efOne(), alpha0), ql0), efMul(alpha0, qr0));
  let gkrClaim = efAdd(pCur, efMul(mu, qCur));

  let handoff0Bytes = null;
  for (let k = 1; k < GKR_DEPTH; k++) {
    const layerStart = pos;
    const rTail = [];
    for (let r = 0; r < k; r++) {
      const g72 = take(72);
      tr.observe(g72);
      const c0 = readEFMod(g72, 0), c2 = readEFMod(g72, 24), c3 = readEFMod(g72, 48);
      const c1 = efSub(efSub(efSub(gkrClaim, efAdd(c0, c0)), c2), c3);
      const ri = tr.squeezeEF();
      rTail.push(ri);
      gkrClaim = evalPolyEF([c0, c1, c2, c3], ri);
    }
    const bnd = take(96);
    const layerRaw = pos <= buf.length ? buf.subarray(layerStart, pos) : Buffer.concat([buf.subarray(Math.min(layerStart, buf.length)), new Uint8Array(Math.max(0, pos - buf.length))]);
    gkrLayers.push(layerRaw);
    const pl = readEFMod(bnd, 0), ql = readEFMod(bnd, 24), pr = readEFMod(bnd, 48), qr = readEFMod(bnd, 72);
    tr.observe(bnd);
    const ak = tr.squeezeEF();
    rCur = [ak, ...rTail];
    pCur = efAdd(efMul(efSub(efOne(), ak), pl), efMul(ak, pr));
    qCur = efAdd(efMul(efSub(efOne(), ak), ql), efMul(ak, qr));
    if (k + 1 < GKR_DEPTH) {
      mu = tr.squeezeEF();
      gkrClaim = efAdd(pCur, efMul(mu, qCur));
    }
    if (k === 11) {
      handoff0Bytes = Uint8Array.from(Buffer.concat([
        tr.st, encodeEF(gkrClaim), encodeEF(mu), ...rCur.map(encodeEF),
      ]));
    }
  }
  const stAfterGkr = Uint8Array.from(tr.st);
  const rLeaf = rCur;
  const rGroup = rLeaf.slice(0, 2);
  const handoff1Bytes = Uint8Array.from(Buffer.concat([
    stAfterGkr, ...rLeaf.map(encodeEF), encodeEF(pCur), encodeEF(qCur),
  ]));

  // Outer Zerocheck + Shift SC + 3-Round WHIR head
  const postGkrStart = pos;
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < LOG_ROWS; i++) tr.squeezeEF(); // tau
  const lambdaLu = tr.squeezeEF();
  const kappa = tr.squeezeEF();
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(DEG_ZC * 24)); rZc.push(tr.squeezeEF()); }
  const outEvals = take((N_COLS + N_NEXT + 1) * 24);
  tr.observe(outEvals);
  const colEval = Array.from({length: N_COLS}, (_, i) => readEFMod(outEvals, 24 * i));
  const nextEval = Array.from({length: N_NEXT}, (_, i) => readEFMod(outEvals, 24 * (N_COLS + i)));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rSh = [];
  for (let i = 0; i < LOG_ROWS; i++) { tr.observe(take(48)); rSh.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sigma_shift || v_g_sh
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();

  // WHIR R0
  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    tr.advancePow(FOLD_POW[0], take(8));
    alphas0.push(tr.squeezeEF());
  }
  const rt1 = take(32); tr.observe(rt1);
  const zOod0 = tr.squeezeEF();
  tr.observe(take(24)); // y_ood_0
  tr.advancePow(QUERY_POW[0], take(8));
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const gamma0 = tr.squeezeEF();

  // WHIR R1
  const alphas1 = [];
  for (let j = 0; j < K1; j++) {
    tr.observe(take(48));
    tr.advancePow(FOLD_POW[1], take(8));
    alphas1.push(tr.squeezeEF());
  }
  const rt2 = take(32); tr.observe(rt2);
  const zOod1 = tr.squeezeEF();
  tr.observe(take(24)); // y_ood_1
  tr.advancePow(QUERY_POW[1], take(8));
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE_H) - 1);
  const q1Unique = [...new Set(q1Raw)].sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();

  // WHIR R2 + Final Poly + Fin SC
  const alphas2 = [];
  for (let j = 0; j < K2; j++) {
    tr.observe(take(48));
    tr.advancePow(FOLD_POW[2], take(8));
    alphas2.push(tr.squeezeEF());
  }
  const fpoly = take(FINAL_LEN * 24); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  tr.advancePow(QUERY_POW[2], take(8));
  const q2Raw = tr.squeezeQueries(Q2, (1 << TREE_H) - 1);
  const q2Unique = [...new Set(q2Raw)].sort((a, b) => a - b);

  const postGkrRaw = pos <= buf.length
    ? buf.subarray(postGkrStart, pos)
    : Buffer.concat([buf.subarray(Math.min(postGkrStart, buf.length)), new Uint8Array(Math.max(0, pos - buf.length))]);
  const proofHead = Uint8Array.from(Buffer.concat([rt0, postGkrRaw]));

  // Tree 0, 1, 2 leaves & siblings
  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw), folded: foldLeafBaseK5(raw, idx, alphas0)};
  });
  const sib0Count = Math.min(readU16le(take(2), 0), 2048);
  const sib0 = Array.from({length: sib0Count}, () => take(32));

  const t1Leaves = q1Unique.map((idx) => {
    const raw = take(LEAF1_ELEMS * 24 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw), folded: foldLeafEF(raw, idx, alphas1, W_INV_N1)};
  });
  const sib1Count = Math.min(readU16le(take(2), 0), 2048);
  const sib1 = Array.from({length: sib1Count}, () => take(32));

  const t2Leaves = q2Unique.map((idx) => {
    const raw = take(LEAF2_ELEMS * 24 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib2Count = Math.min(readU16le(take(2), 0), 2048);
  const sib2 = Array.from({length: sib2Count}, () => take(32));

  const zFull = [...alphas0, ...alphas1, ...alphas2, ...alphaFin];
  const z1 = zFull.slice(5, 19);
  const z2 = zFull.slice(9, 19);

  const rc = evalRowCoordsJS(rZc);
  const airV = evalM2AirJS(rc, colEval, nextEval, ROOT_T0_WORDS, nfWords, alphaAir);
  const leafV = evalM2LeafCombinedJS(rc, colEval, gammaLu, betaLu, rGroup, lambdaLu);

  let wFinalV = evalW0M2JS(zFull, rZc, rSh, gammaCol, betaSh, eta);
  wFinalV = efAdd(wFinalV, efMul(gamma0, evalEqJS(powVecEF(zOod0, M1), z1)));
  let g0p = efSq(gamma0);
  for (const idx of q0Unique) {
    wFinalV = efAdd(wFinalV, efMul(g0p, evalEqJS(powVecBase(fPow(W22, idx), M1), z1)));
    g0p = efMul(g0p, gamma0);
  }
  wFinalV = efAdd(wFinalV, efMul(gamma1, evalEqJS(powVecEF(zOod1, M2), z2)));
  let g1p = efSq(gamma1);
  for (const idx of q1Unique) {
    wFinalV = efAdd(wFinalV, efMul(g1p, evalEqJS(powVecBase(fPow(W22, idx), M2), z2)));
    g1p = efMul(g1p, gamma1);
  }

  const pos0 = Uint8Array.from(q0Raw.map((x) => q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(q1Raw.map((x) => q1Unique.indexOf(x)));
  const pos2 = Uint8Array.from(q2Raw.map((x) => q2Unique.indexOf(x)));

  const shared = Buffer.concat([
    rt0, rt1, rt2,
    stGkr0,
    encodeEF(gammaLu), encodeEF(betaLu),
    ...zFull.map(encodeEF),
    ...rZc.map(encodeEF),
    ...rSh.map(encodeEF),
    encodeEF(alphaAir), encodeEF(lambdaLu), encodeEF(kappa),
    encodeEF(betaSh), encodeEF(gammaCol), encodeEF(eta),
    encodeEF(zOod0), encodeEF(gamma0),
    encodeEF(zOod1), encodeEF(gamma1),
    Uint8Array.of(q0Unique.length), ...q0Unique.map(u32le), pos0,
    Uint8Array.of(q1Unique.length), ...q1Unique.map(u32le), pos1,
    Uint8Array.of(q2Unique.length), ...q2Unique.map(u32le), pos2,
  ]);

  const finalVal = evalFinalMleJS(fpoly, alphaFin);
  const aux24W = encodeEF(efMul(finalVal, wFinalV));
  const aux48AL = Buffer.concat([encodeEF(airV), encodeEF(leafV)]);

  const gkr0Items = [
    handoff0Bytes,
    ...gkrLayers.slice(1, 12).reverse(),
    gkrLayers[0],
    new Uint8Array(GKR_PAD),
  ];

  const makeT01Shard = (leavesAll, sibAll, qUnique, gamma, zNext, mNext, lo, hi, sibTarget) => {
    const subIdx = qUnique.slice(lo, hi);
    const allPairs = leavesAll.map((l) => [l.idx, l.hash]);
    const sibs = shardPrunedMultiproofSafe(TREE_H, allPairs, sibAll, subIdx);
    const leaves = Buffer.concat(leavesAll.slice(lo, hi).map((l) => l.raw));
    let gp = efSq(gamma);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma);
    let sumS = efZero(), sumW = efZero();
    for (let j = lo; j < hi; j++) {
      sumS = efAdd(sumS, efMul(gp, leavesAll[j].folded));
      const eqV = evalEqJS(powVecBase(fPow(W22, qUnique[j]), mNext), zNext);
      sumW = efAdd(sumW, efMul(gp, eqV));
      gp = efMul(gp, gamma);
    }
    return [Buffer.concat([encodeEF(sumS), encodeEF(sumW)]), leaves, ...padSibs(sibs, sibTarget)];
  };

  const t0_0 = makeT01Shard(t0Leaves, sib0, q0Unique, gamma0, z1, M1, 0, Q0_SHARDS[0], T0_SIB_PAD_TARGETS[0]);
  const t0_1 = makeT01Shard(t0Leaves, sib0, q0Unique, gamma0, z1, M1, Q0_SHARDS[0], Q0_SHARDS[0] + Q0_SHARDS[1], T0_SIB_PAD_TARGETS[1]);
  const t0_2 = makeT01Shard(t0Leaves, sib0, q0Unique, gamma0, z1, M1, Q0_SHARDS[0] + Q0_SHARDS[1], q0Unique.length, T0_SIB_PAD_TARGETS[2]);

  const t1_0 = makeT01Shard(t1Leaves, sib1, q1Unique, gamma1, z2, M2, 0, Q1_SHARDS[0], T1_SIB_PAD_TARGETS[0]);
  const t1_1 = makeT01Shard(t1Leaves, sib1, q1Unique, gamma1, z2, M2, Q1_SHARDS[0], q1Unique.length, T1_SIB_PAD_TARGETS[1]);

  const makeT2Shard = (lo, hi) => {
    const subIdx = q2Unique.slice(lo, hi);
    const allPairs = t2Leaves.map((l) => [l.idx, l.hash]);
    const sibs = shardPrunedMultiproofSafe(TREE_H, allPairs, sib2, subIdx);
    const leaves = Buffer.concat(t2Leaves.slice(lo, hi).map((l) => l.raw));
    return [leaves, ...padSibs(sibs, T2_SIB_PAD_TARGET)];
  };
  const t2_0 = makeT2Shard(0, Q2_SHARDS[0]);
  const t2_1 = [
    handoff1Bytes,
    ...gkrLayers.slice(12, 15).reverse(),
    ...makeT2Shard(Q2_SHARDS[0], q2Unique.length),
  ];

  const items = [
    [nfBytes, proofHead, shared],
    [BLOB1, aux24W],
    [BLOB2, aux48AL, new Uint8Array(AIR_PAD)],
    gkr0Items,
    t0_0, t0_1, t0_2,
    t1_0, t1_1,
    t2_0,
    t2_1,
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
