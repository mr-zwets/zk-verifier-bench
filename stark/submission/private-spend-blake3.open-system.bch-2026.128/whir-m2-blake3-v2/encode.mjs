// encode.mjs: pure witness encoder for whir-m2-blake3-v2 (8-input 4-blob BCH-2026 P2S verifier).
// Zero verdict logic (RULES §6): never checks proof validity, never refuses a shape-valid proof,
// and passes raw proof bytes faithfully into the 8 input unlockings so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));
const BLOB2 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob2.hex', import.meta.url), 'utf8').trim(), 'hex'));
const BLOB3 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob3.hex', import.meta.url), 'utf8').trim(), 'hex'));
const BLOB4 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob4.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const INV_2 = (P + 1n) / 2n;
const INV_2_32 = 0xFFFFFFFE00000002n;
const M64 = (1n << 64n) - 1n;
const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;

const LOG_ROWS = 11;
const N_ROWS = 1 << LOG_ROWS; // 2,048
const LOG_COLS = 6;
const N_COLS = 1 << LOG_COLS; // 64
const DEG_ZC = 9;

const GKR4_LAYERS = 6;
const GKR4_LAYER_VARS = [2, 4, 6, 8, 10, 12];
const GKR4_PROOF_BYTES = 216 + 6 * 24 + 6 * 216 + 36 * 120 + 6 * 216; // 7,272 B
const G_BLOCK_HI = [1, 1, 1, 1, 2, 2];
const G_BLOCK_OFF = [0, 15, 40, 75, 0, 55];

const M0 = 18;
const LB0 = 11;
const LOG_N0 = M0 + LB0; // 29
const K0 = 6;
const K1 = 4;
const DS0 = 2;
const M1 = M0 - K0; // 12
const M_FINAL = M1 - K1; // 8
const FINAL_LEN = 1 << M_FINAL; // 256
const FINAL_POLY_BYTES = FINAL_LEN * 24; // 6,144 B
const FP_HALF = 3072;

const LOG_N1 = LOG_N0 - DS0; // 27
const TREE0_H = LOG_N0 - K0; // 23
const TREE1_H = LOG_N1 - K1; // 23

const LEAF0_ELEMS = 1 << K0; // 64 base F
const LEAF1_ELEMS = 1 << K1; // 16 EF
const SALT_BYTES = 16;
const LEAF0_BYTES = LEAF0_ELEMS * 8 + SALT_BYTES; // 528 B
const LEAF1_BYTES = LEAF1_ELEMS * 24 + SALT_BYTES; // 400 B

const Q0 = 19;
const Q1 = 14;
const ZK_FLAGS = 0x0F;
const FOLD_POW = [26, 26];
const QUERY_POW = [28, 27];

const COSET_G_INV = 0x249249246db6db6en;
const COSET_G64 = 0x9c232dfb69ab851en;

const T0_A = 11;
const T0_B = Q0 - T0_A; // 8
const T1_A = 7;
const T1_B = Q1 - T1_A; // 7
const T0_SIB_SPLIT = [145, 116, 23, 63, 8]; // 355 sibs = 11,360 B
const T1_SIB_SPLIT = [222, 46];             // 268 sibs =  8,576 B

const ROOT_T0_WORDS = [
  612632117, 2129909794, 1889084066, 2488352936,
  1367479843, 2813683299, 2281325261, 2871656358,
];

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
const W_T0 = twoAdicGen(TREE0_H);
const W_INV_N0 = fInv(twoAdicGen(LOG_N0));
const W_INV_K = [
  0n,
  fInv(twoAdicGen(1)),
  fInv(twoAdicGen(2)),
  fInv(twoAdicGen(3)),
  fInv(twoAdicGen(4)),
  fInv(twoAdicGen(5)),
  fInv(twoAdicGen(6)),
];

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

function domainHeaderV2() {
  const h = new Uint8Array(32);
  h.set(Buffer.from('whir-m2-b3v2'), 0);
  h[12] = M0; h[13] = LB0;
  h[14] = K0; h[15] = K1;
  h[16] = DS0;
  h[17] = Q0; h[18] = Q1;
  h[19] = M_FINAL;
  h[20] = DEG_ZC;
  h[21] = SALT_BYTES;
  h[22] = ZK_FLAGS;
  h[23] = FOLD_POW[0]; h[24] = FOLD_POW[1];
  h[25] = QUERY_POW[0]; h[26] = QUERY_POW[1];
  h[27] = 7;
  h[28] = 0x02; h[29] = 0x00; h[30] = 0x02; h[31] = 0x02;
  return h;
}

class Transcript {
  constructor() { this.st = sha256(domainHeaderV2()); }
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

function evalEqJS(a, b) {
  let acc = efOne();
  for (let i = 0; i < a.length; i++) {
    acc = efMul(acc, efAdd(efMul(a[i], b[i]), efMul(efSub(efOne(), a[i]), efSub(efOne(), b[i]))));
  }
  return acc;
}
function evalEq2JS(s0, s1) {
  const o0 = efSub(efOne(), s0), o1 = efSub(efOne(), s1);
  return [efMul(o0, o1), efMul(s0, o1), efMul(o0, s1), efMul(s0, s1)];
}
function eq3Tab(x0, x1, x2) {
  const e2 = evalEq2JS(x0, x1), o2 = efSub(efOne(), x2);
  return [...e2.map((v) => efMul(v, o2)), ...e2.map((v) => efMul(v, x2))];
}
function dot4JS(w, v) {
  return efAdd(efAdd(efMul(w[0], v[0]), efMul(w[1], v[1])), efAdd(efMul(w[2], v[2]), efMul(w[3], v[3])));
}
function addFracJS(p0, q0, p1, q1) {
  return [efAdd(efMul(p0, q1), efMul(p1, q0)), efMul(q0, q1)];
}
function combine4FracJS(p, q) {
  const [p01, q01] = addFracJS(p[0], q[0], p[1], q[1]);
  const [p23, q23] = addFracJS(p[2], q[2], p[3], q[3]);
  return addFracJS(p01, q01, p23, q23);
}
function evalFinalMleJS(valsIn, pt) {
  let buf = valsIn.slice();
  for (let b = 0; b < pt.length; b++) {
    const half = buf.length >> 1;
    const p = pt[b];
    const next = new Array(half);
    for (let i = 0; i < half; i++) next[i] = efAdd(buf[2 * i], efMul(p, buf[2 * i + 1]));
    buf = next;
  }
  return buf[0];
}
function powVecBaseJS(u, m) {
  const out = [];
  let cur = u;
  for (let i = 0; i < m; i++) { out.push([cur, 0n, 0n]); cur = fMul(cur, cur); }
  return out;
}

function foldLeafBaseK6JS(leafBytes, leafIdx, alphas) {
  let ybi = fMul(COSET_G_INV, fPow(W_INV_N0, BigInt(leafIdx)));
  const w6Inv = W_INV_K[K0];
  const halfA0 = efScale(efScale(alphas[0], INV_2), ybi);
  let cur = new Array(LEAF0_ELEMS / 2);
  for (let m = 0; m < LEAF0_ELEMS / 2; m++) {
    const v0 = modP(readU64le(leafBytes, 16 * m));
    const v1 = modP(readU64le(leafBytes, 16 * m + 8));
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(w6Inv, BigInt(bitrev(m, K0 - 1)));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  ybi = fMul(ybi, ybi);
  for (let s = 1; s < K0; s++) {
    const pairs = 1 << (K0 - 1 - s);
    const wInv = W_INV_K[K0 - s];
    const halfAs = efScale(efScale(alphas[s], INV_2), ybi);
    const next = new Array(pairs);
    for (let m = 0; m < pairs; m++) {
      const v0 = cur[2 * m], v1 = cur[2 * m + 1];
      const sumH = efScale(efAdd(v0, v1), INV_2);
      const diff = efSub(v0, v1);
      const rot = fPow(wInv, BigInt(bitrev(m, K0 - 1 - s)));
      next[m] = efAdd(sumH, efMul(halfAs, efScale(diff, rot)));
    }
    cur = next;
    ybi = fMul(ybi, ybi);
  }
  return cur[0];
}

function reconA(v) {
  return efAdd(efAdd(efAdd(efAdd(v[0], efScale(v[1], 1n << 6n)), efScale(v[2], 1n << 12n)), efScale(v[3], 1n << 19n)), efScale(v[4], 1n << 26n));
}
function reconB(v) {
  return efAdd(efAdd(efAdd(efAdd(v[0], efScale(v[1], 1n << 7n)), efScale(v[2], 1n << 14n)), efScale(v[3], 1n << 20n)), efScale(v[4], 1n << 26n));
}

function evalAirAndLeafV2JS(x, col, pubRoot, pubNf, alphaAir, gamma, beta, rGroup, lambdaLu) {
  const one = efOne(), two = [2n, 0n, 0n];
  const o2 = efSub(one, x[2]), o6 = efSub(one, x[6]), o7 = efSub(one, x[7]);
  const o8 = efSub(one, x[8]), o9 = efSub(one, x[9]), o10 = efSub(one, x[10]);

  const eq2 = evalEq2JS(x[0], x[1]);
  const eqG = [...eq2.map((v) => efMul(v, o2)), ...eq2.map((v) => efMul(v, x[2]))];
  const eqR = eq3Tab(x[3], x[4], x[5]);

  const isT7 = efMul(x[10], x[9]);
  const isT6 = efMul(efMul(efMul(x[10], o9), x[8]), x[7]);
  const tblSel = efAdd(isT7, isT6);
  const ac = efSub(one, tblSel);

  const o9_o10 = efMul(o9, o10);
  const o7_10 = efMul(efMul(o7, o8), o9_o10);
  const isC0 = efMul(o6, o7_10);
  const isC1 = efMul(x[6], o7_10);
  const isC21 = efMul(efMul(efMul(efMul(x[6], o7), x[8]), o9), x[10]);
  const isC4_7 = efMul(o9_o10, x[8]);
  const isFinMuxC = efSub(efSub(ac, isC1), isC21);

  const r7 = eqR[7], isG = efSub(one, r7);
  const isIv = efMul(eqR[0], o2), isStRd = efSub(isG, isIv);
  const isFin = efMul(r7, o2), isFin0 = efMul(isFin, eq2[0]), is60_63 = efMul(r7, x[2]);

  const dIn = reconA(col.slice(0, 5)), a1 = reconA(col.slice(5, 10)), outE = reconA(col.slice(10, 15));
  const bIn = reconA(col.slice(15, 20)), c1 = reconA(col.slice(20, 25)), outO = reconA(col.slice(25, 30));
  const d1 = reconB(col.slice(30, 35)), a2 = reconB(col.slice(35, 40)), c2 = reconB(col.slice(45, 50));
  const b1 = efAdd(efAdd(efAdd(efAdd(col[27], efScale(col[28], 1n << 7n)), efScale(col[29], 1n << 14n)), efScale(col[25], 1n << 20n)), efScale(col[26], 1n << 26n));

  const [aIn, cIn, mx, my, rb0, rb1, rb2, b8, z2hi6] = col.slice(55, 64);
  const hi3 = efAdd(efAdd(rb0, efScale(rb1, 2n)), efScale(rb2, 4n));
  const lo4 = efSub(col[12], efScale(hi3, 16n));
  const r16 = efAdd(efAdd(efAdd(efAdd(efAdd(hi3, efScale(col[13], 1n << 3n)), efScale(col[14], 1n << 10n)), efScale(col[10], 1n << 16n)), efScale(col[11], 1n << 22n)), efScale(lo4, 1n << 28n));
  const r8 = efAdd(efAdd(efAdd(efAdd(efAdd(z2hi6, efScale(col[42], 1n << 6n)), efScale(col[43], 1n << 12n)), efScale(col[44], 1n << 18n)), efScale(col[40], 1n << 24n)), efScale(b8, 1n << 31n));
  const r7z3 = efAdd(efAdd(efAdd(efAdd(col[51], efScale(col[52], 1n << 7n)), efScale(col[53], 1n << 13n)), efScale(col[54], 1n << 19n)), efScale(col[50], 1n << 25n));

  const k0 = efScale(efSub(efAdd(efAdd(aIn, bIn), mx), a1), INV_2_32);
  const k1 = efScale(efSub(efAdd(cIn, d1), c1), INV_2_32);
  const k2 = efScale(efSub(efAdd(efAdd(a1, b1), my), a2), INV_2_32);
  const k3 = efScale(efSub(efAdd(c1, r8), c2), INV_2_32);

  const acG = efMul(ac, isG), acIv = efMul(ac, isIv), acFin = efMul(ac, isFin), finMux = efMul(isFinMuxC, isFin);
  const omDir = efSub(one, b8);
  const leftEMux = efAdd(efMul(omDir, outE), efMul(b8, col[30]));
  const rightEMux = efAdd(efMul(b8, outE), efMul(omDir, col[30]));
  const leftOMux = efAdd(efMul(omDir, outO), efMul(b8, col[31]));
  const rightOMux = efAdd(efMul(b8, outO), efMul(omDir, col[31]));

  let ivA = efZero(), ivB = efZero(), nfE = efZero(), nfO = efZero(), rtE = efZero(), rtO = efZero();
  for (let i = 0; i < 4; i++) {
    ivA = efAdd(ivA, efScale(eq2[i], BLAKE3_IV[i]));
    ivB = efAdd(ivB, efScale(eq2[i], BLAKE3_IV[4 + i]));
    nfE = efAdd(nfE, efScale(eq2[i], BigInt(pubNf[2 * i])));
    nfO = efAdd(nfO, efScale(eq2[i], BigInt(pubNf[2 * i + 1])));
    rtE = efAdd(rtE, efScale(eq2[i], BigInt(pubRoot[2 * i])));
    rtO = efAdd(rtO, efScale(eq2[i], BigInt(pubRoot[2 * i + 1])));
  }
  const ivD = efAdd(efScale(eq2[2], 64n), efScale(eq2[3], 0x0Bn));
  const flagDelta = efMul(eq2[3], efAdd(efScale(isC0, 0x20n), efScale(isC1, 0x40n)));

  const cList = [
    efMul(efMul(efMul(acG, k0), efSub(k0, one)), efSub(k0, two)),
    efMul(efMul(acG, k1), efSub(k1, one)),
    efMul(efMul(efMul(acG, k2), efSub(k2, one)), efSub(k2, two)),
    efMul(efMul(acG, k3), efSub(k3, one)),
    efMul(efMul(acG, rb0), efSub(rb0, one)),
    efMul(efMul(acG, rb1), efSub(rb1, one)),
    efMul(efMul(acG, rb2), efSub(rb2, one)),
    efMul(acG, efSub(d1, r16)),
    efMul(efMul(efMul(ac, efAdd(isG, isFin)), b8), efSub(b8, one)),
    efMul(acG, efSub(efSub(col[41], b8), efScale(z2hi6, 2n))),
    efMul(acIv, efSub(aIn, ivA)),
    efMul(acIv, efSub(bIn, ivB)),
    efMul(acIv, efSub(cIn, ivA)),
    efMul(isIv, efSub(efMul(ac, efSub(dIn, ivD)), flagDelta)),
    efMul(acFin, efSub(aIn, a1)),
    efMul(acFin, efSub(cIn, c1)),
    efMul(acFin, efSub(a2, b8)),
    efMul(finMux, efSub(mx, leftEMux)),
    efMul(finMux, efSub(my, rightEMux)),
    efMul(finMux, efSub(col[42], leftOMux)),
    efMul(finMux, efSub(col[43], rightOMux)),
    efMul(efMul(isC0, isFin), efSub(col[44], outE)),
    efMul(efMul(isC0, isFin), efSub(col[52], outO)),
    efMul(efMul(isC0, is60_63), efSub(col[44], mx)),
    efMul(efMul(isC0, is60_63), efSub(col[52], col[42])),
    efMul(efMul(isC1, isFin), efSub(outE, nfE)),
    efMul(efMul(isC1, isFin), efSub(outO, nfO)),
    efMul(efMul(isC21, isFin), efSub(outE, rtE)),
    efMul(efMul(isC21, isFin), efSub(outO, rtO)),
  ];
  let airV = efZero();
  for (let k = cList.length - 1; k >= 0; k--) airV = efAdd(efMul(airV, alphaAir), cList[k]);

  const b2 = efSq(beta), b3 = efMul(b2, beta), b4 = efMul(b3, beta);
  const enc4 = (t0, t1, t2, t3) => efAdd(efAdd(efAdd(efAdd(gamma, t0), efMul(beta, t1)), efMul(b2, t2)), efMul(b3, t3));
  const enc5 = (t0, t1, t2, t3, t4) => efAdd(enc4([t0, 0n, 0n], t1, t2, t3), efMul(b4, t4));
  const xorB = (a, b) => efSub(efAdd(a, b), efScale(efMul(a, b), 2n));

  const a6lo5 = efAdd(efAdd(efAdd(efAdd(x[1], efScale(x[2], 2n)), efScale(x[3], 4n)), efScale(x[4], 8n)), efScale(x[5], 16n));
  const a6 = efAdd(a6lo5, efScale(x[6], 32n));
  const d6Base = enc4([1n, 0n, 0n], a6, efScale(x[0], 32n), efAdd(a6lo5, efScale(xorB(x[6], x[0]), 32n)));

  const a7lo5 = efAdd(efAdd(efAdd(efAdd(x[2], efScale(x[3], 2n)), efScale(x[4], 4n)), efScale(x[5], 8n)), efScale(x[6], 16n));
  const a7 = efAdd(efAdd(a7lo5, efScale(x[7], 32n)), efScale(x[8], 64n));
  const d7Base = enc4([2n, 0n, 0n], a7, efAdd(efScale(x[0], 32n), efScale(x[1], 64n)),
    efAdd(efAdd(a7lo5, efScale(xorB(x[7], x[0]), 32n)), efScale(xorB(x[8], x[1]), 64n)));

  const tBase = efAdd(efMul(isT6, d6Base), efMul(isT7, d7Base));
  const tTbl = new Array(32);
  tTbl[0] = tBase;
  for (let bit = 0; bit < 5; bit++) {
    const pk2 = 1n << BigInt(bit);
    const d6k = efScale(efAdd(b2, efMul(b3, efSub(one, efScale(x[bit + 1], 2n)))), pk2);
    const d7k = efScale(efAdd(b2, efMul(b3, efSub(one, efScale(x[bit + 2], 2n)))), pk2);
    const del = efAdd(efMul(isT6, d6k), efMul(isT7, d7k));
    const step = 1 << bit;
    for (let i = 0; i < step; i++) tTbl[i + step] = efAdd(tTbl[i], del);
  }

  const cVal = efAdd(efAdd(efAdd(efAdd(x[6], efScale(x[7], 2n)), efScale(x[8], 4n)), efScale(x[9], 8n)), efScale(x[10], 16n));
  const i2_2 = efAdd(efScale(x[0], 2n), efScale(x[1], 4n));
  const epIn = efAdd(efAdd(efAdd(x[2], efScale(x[3], 2n)), efScale(x[4], 4n)), efScale(x[5], 8n));
  const epOut = efAdd(epIn, one);
  const [ia, ib, ic, id] = [0, 1, 2, 3].map((k) => {
    let acc = efZero();
    for (let g = 0; g < 8; g++) acc = efAdd(acc, efScale(eqG[g], BigInt(G_INDICES[g][k])));
    return acc;
  });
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

  const isXor01 = efMul(ac, efAdd(isG, isFin));
  const isStRdA = efMul(ac, efAdd(isStRd, isFin));
  const isGkrBl = efMul(isC4_7, is60_63);
  const msgWrMux = efAdd(finMux, efMul(isC0, is60_63));
  const nMsgGWr = efSub(acG, efScale(msgWrMux, 7n));
  const nMsgC0 = efSub(acG, efScale(efMul(isC0, r7), 7n));
  const nSw = efNeg(acG);
  const nSw0 = efAdd(nSw, efMul(isFinMuxC, efSub(isFin, efScale(isFin0, 4n))));

  const tagXor6 = [1n, 0n, 0n];
  const tagT7B = efAdd([2n, 0n, 0n], efScale(is60_63, 3n));
  const tagT6M = efAdd([1n, 0n, 0n], efScale(r7, 3n));
  const tagMsg = [4n, 0n, 0n];
  const cMsgDel = efMul(o2, efAdd(one, isC0));
  const cMsg = efAdd(cVal, efMul(r7, cMsgDel));
  const r7CMsg = efMul(r7, efAdd(cVal, cMsgDel));
  const off8O2 = efScale(o2, 8n);
  const m7Bl = efNeg(efAdd(efAdd(efAdd(efAdd(efAdd(efAdd(col[55], col[56]), col[57]), col[58]), col[59]), col[60]), col[61]));

  const nAct = new Array(32);
  const dAct = new Array(32);
  dAct[0] = enc4(tagT7B, col[2], col[7], col[12]); nAct[0] = efAdd(isXor01, efMul(isGkrBl, col[55]));
  dAct[1] = enc4(tagXor6, col[0], col[5], col[10]); nAct[1] = isXor01;
  dAct[2] = enc4(tagXor6, col[1], col[6], col[11]); nAct[2] = isXor01;
  dAct[3] = enc4(tagXor6, col[4], col[9], col[14]); nAct[3] = isXor01;
  dAct[4] = enc4(tagT7B, col[3], col[8], col[13]); nAct[4] = efAdd(isXor01, efMul(isGkrBl, col[56]));
  dAct[5] = enc4(tagXor6, col[15], col[20], col[25]); nAct[5] = isXor01;
  dAct[6] = enc4(tagXor6, col[16], col[21], col[26]); nAct[6] = isXor01;
  dAct[7] = enc4(tagXor6, col[19], col[24], col[29]); nAct[7] = isXor01;
  dAct[8] = enc4(tagT7B, col[17], col[22], col[27]); nAct[8] = efAdd(isXor01, efMul(isGkrBl, col[57]));
  dAct[9] = enc4(tagXor6, col[25], col[48], col[53]); nAct[9] = acG;
  dAct[10] = enc4(tagXor6, col[26], col[49], col[54]); nAct[10] = acG;
  dAct[11] = enc4(tagXor6, lo4, [48n, 0n, 0n], efAddBase(lo4, 48n)); nAct[11] = acG;
  dAct[12] = enc4(tagT7B, col[18], col[23], col[28]); nAct[12] = efAdd(isXor01, efMul(isGkrBl, col[58]));
  dAct[13] = enc4(tagXor6, z2hi6, efZero(), z2hi6); nAct[13] = acG;
  dAct[14] = enc4(tagT6M, efAdd(efMul(isG, col[32]), r7CMsg), efAdd(efMul(isG, col[37]), efMul(r7, efAdd(one, i2_2))), col[42]); nAct[14] = nMsgGWr;
  dAct[15] = enc4(tagT6M, efAdd(efMul(isG, col[33]), r7CMsg), efAdd(efMul(isG, col[38]), efMul(r7, efAdd([9n, 0n, 0n], i2_2))), col[43]); nAct[15] = nMsgGWr;
  dAct[16] = enc4(tagT7B, col[30], col[35], col[40]); nAct[16] = efAdd(acG, efMul(isGkrBl, col[59]));
  dAct[17] = enc4(tagT6M, efAdd(efMul(isG, col[34]), r7), efAdd(efMul(isG, col[39]), efMul(r7, efAdd(off8O2, i2_2))), col[44]); nAct[17] = nMsgC0;
  dAct[18] = enc4(tagT6M, efAdd(efMul(isG, col[29]), r7), efAdd(efMul(isG, col[47]), efMul(r7, efAdd(efAdd(off8O2, one), i2_2))), col[52]); nAct[18] = nMsgC0;
  dAct[19] = enc4(tagMsg, cMsg, efAdd(imx, efMul(r7, i2_2)), mx); nAct[19] = nMsgGWr;
  dAct[20] = enc4(tagT7B, col[31], col[36], col[41]); nAct[20] = efAdd(acG, efMul(isGkrBl, col[60]));
  dAct[21] = enc4(tagMsg, cMsg, efAdd(imy, efMul(r7, efAdd([8n, 0n, 0n], i2_2))), my); nAct[21] = nMsgGWr;
  dAct[22] = enc5(3n, cVal, epIn, efAdd(efMul(isG, ia), efMul(r7, efAdd([8n, 0n, 0n], i2_2))), aIn); nAct[22] = isStRdA;
  dAct[23] = enc5(3n, cVal, epIn, efAdd(efMul(isG, ib), efMul(r7, efAdd(one, i2_2))), bIn); nAct[23] = isStRdA;
  dAct[24] = enc4(tagT7B, col[27], col[45], col[50]); nAct[24] = efAdd(acG, efMul(isGkrBl, col[61]));
  dAct[25] = enc5(3n, cVal, epIn, efAdd(efMul(isG, ic), efMul(r7, efAdd([9n, 0n, 0n], i2_2))), cIn); nAct[25] = isStRdA;
  dAct[26] = enc5(3n, cVal, epIn, efAdd(efMul(isG, id), efMul(r7, i2_2)), dIn); nAct[26] = isStRdA;
  dAct[27] = enc5(3n, cVal, epOut, efAdd(efMul(isG, ia), efScale(r7, 16n)), a2); nAct[27] = nSw0;
  dAct[28] = enc4(tagT7B, col[28], col[46], col[51]); nAct[28] = efAdd(acG, efMul(isGkrBl, m7Bl));
  dAct[29] = enc5(3n, cVal, epOut, ib, r7z3); nAct[29] = nSw;
  dAct[30] = enc5(3n, cVal, epOut, ic, c2); nAct[30] = nSw;
  dAct[31] = enc5(3n, cVal, epOut, id, r8); nAct[31] = nSw;

  const eqGr = eq3Tab(rGroup[0], rGroup[1], rGroup[2]);
  let leafV = efZero();
  for (let g = 0; g < 8; g++) {
    const ns = [], ds = [];
    for (let j = 0; j < 4; j++) {
      const s = 4 * g + j;
      ns.push(efSub(nAct[s], efMul(tblSel, col[s])));
      ds.push(efAdd(efMul(ac, dAct[s]), tTbl[s]));
    }
    const [pg, qg] = combine4FracJS(ns, ds);
    leafV = efAdd(leafV, efMul(eqGr[g], efAdd(pg, efMul(lambdaLu, qg))));
  }
  return {airV, leafV};
}

// Non-throwing BFS -> Post-Order DFS pruned Merkle converter (exact match for CashVM MERKLE_PRUNED_N!)
const ZERO32 = new Uint8Array(32);
function bfsToDfsPrunedSafe(height, sortedIndices, leafHashes, bfsSibs) {
  const n = sortedIndices.length;
  if (n === 0) return [];
  const known = new Map();
  let cur = sortedIndices.map((idx, i) => ({idx, h: leafHashes[i] ?? ZERO32}));
  let sp = 0;
  for (let lvl = 0; lvl < height; lvl++) {
    const next = [];
    let i = 0;
    while (i < cur.length) {
      const {idx, h} = cur[i];
      known.set(`${lvl}:${idx}`, h);
      if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1].idx === idx + 1) {
        known.set(`${lvl}:${idx + 1}`, cur[i + 1].h);
        next.push({idx: idx >> 1, h: sha256(h, cur[i + 1].h)});
        i += 2;
      } else {
        const sib = sp < bfsSibs.length ? bfsSibs[sp++] : ZERO32;
        known.set(`${lvl}:${idx ^ 1}`, sib);
        const parent = (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h);
        next.push({idx: idx >> 1, h: parent});
        i += 1;
      }
    }
    cur = next;
  }

  const dfsSibs = [];
  const stack = [];
  for (let pos = 0; pos < n; pos++) {
    let idx = sortedIndices[pos];
    let lvl = 0;
    const stopLvl = pos + 1 < n
      ? 31 - Math.clz32((idx ^ sortedIndices[pos + 1]) >>> 0)
      : height;
    while (lvl < stopLvl) {
      const topLvl = stack.length > 0 ? stack[stack.length - 1] : height + 1;
      const target = Math.min(stopLvl, topLvl);
      while (lvl < target) {
        dfsSibs.push(known.get(`${lvl}:${idx ^ 1}`) ?? ZERO32);
        idx >>= 1;
        lvl++;
      }
      if (lvl === topLvl) {
        stack.pop();
        idx >>= 1;
        lvl++;
      }
    }
    if (pos + 1 < n) stack.push(stopLvl);
  }
  return dfsSibs;
}

function splitAndPadSibsSafe(dfsSibs, splitCounts) {
  const totalCap = splitCounts.reduce((a, b) => a + b, 0);
  const usedCount = Math.min(dfsSibs.length, totalCap);
  const raw = usedCount > 0 ? Buffer.concat(dfsSibs.slice(0, usedCount)) : Buffer.alloc(0);
  const bufs = [];
  let off = 0;
  for (const cnt of splitCounts) {
    const cap = cnt * 32;
    const out = new Uint8Array(cap);
    const take = Math.min(cap, Math.max(0, raw.length - off));
    if (take > 0) out.set(raw.subarray(off, off + take), 0);
    bufs.push(out);
    off += take;
  }
  return {cnt2B: u16le(usedCount), bufs};
}

function padFixedSafe(buf, targetLen) {
  const out = new Uint8Array(targetLen);
  const n = Math.min(buf.length, targetLen);
  if (n > 0) out.set(buf.subarray(0, n), 0);
  return out;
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
  const takeRange = (start, len) => {
    if (start + len <= buf.length) return buf.subarray(start, start + len);
    const out = new Uint8Array(len);
    if (start < buf.length) out.set(buf.subarray(start));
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
  const betaLuHash = tr.squeezeEF();
  const stBeforeGkr = Uint8Array.from(tr.st);

  // 1. ZK-GKR4 (7,272 B) — pure transcript & claim propagation, zero checks!
  const gkrProof = take(GKR4_PROOF_BYTES);
  let gp = 0;
  const gTake = (n) => { const s = gkrProof.subarray(gp, gp + n); gp += n; return s; };

  const ch0Bytes = gTake(192);
  gTake(24); // invDen0
  const ch0 = Array.from({length: 8}, (_, i) => readEFMod(ch0Bytes, i * 24));
  const ch0P = [ch0[0], ch0[2], ch0[4], ch0[6]];
  const ch0Q = [ch0[1], ch0[3], ch0[5], ch0[7]];
  tr.observe(ch0Bytes);
  const s0_0 = tr.squeezeEF(), s0_1 = tr.squeezeEF();
  let mu = tr.squeezeEF();
  const w0_0 = evalEq2JS(s0_0, s0_1);
  let rCur = [s0_0, s0_1];
  let pHat = dot4JS(w0_0, ch0P), qHat = dot4JS(w0_0, ch0Q);
  let sHat = efAdd(pHat, efMul(mu, qHat));

  const uScalars = [], vGs = [], rPrimes = [], sPairs = [], muNext = [];
  for (let k = 0; k < GKR4_LAYERS; k++) {
    const nVars = GKR4_LAYER_VARS[k];
    const uKBytes = gTake(24);
    uScalars.push(readEFMod(uKBytes, 0));
    tr.observe(uKBytes);
    const rSc = [];
    for (let round = 0; round < nVars; round++) {
      const deg = round === 0 ? 9 : 5;
      tr.observe(gTake(deg * 24));
      rSc.push(tr.squeezeEF());
    }
    const bnd = gTake(216);
    const bEfs = Array.from({length: 9}, (_, i) => readEFMod(bnd, i * 24));
    const bp = [bEfs[0], bEfs[2], bEfs[4], bEfs[6]];
    const bq = [bEfs[1], bEfs[3], bEfs[5], bEfs[7]];
    const vgK = bEfs[8];
    tr.observe(bnd);
    vGs.push(vgK);
    rPrimes.push(rSc);
    const sk0 = tr.squeezeEF(), sk1 = tr.squeezeEF();
    sPairs.push([sk0, sk1]);
    const wk = evalEq2JS(sk0, sk1);
    rCur = [sk0, sk1, ...rSc];
    pHat = dot4JS(wk, bp);
    qHat = dot4JS(wk, bq);
    mu = tr.squeezeEF();
    muNext.push(mu);
    sHat = efAdd(pHat, efMul(mu, qHat));
  }
  const stAfterGkr = Uint8Array.from(tr.st);
  const rLeaf = rCur;
  const rRowLu = rLeaf.slice(0, LOG_ROWS);
  const rGroup = rLeaf.slice(LOG_ROWS, LOG_ROWS + 3);
  const lambdaLu = mu;
  const sLeafHat = sHat;

  // 2. Outer Deg-9 Zerocheck (3,960 B)
  const outerStart = pos;
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < LOG_ROWS; i++) tr.squeezeEF(); // tau
  const betaLu = tr.squeezeEF();

  tr.observe(take(24)); // uZc
  const rZc = [];
  for (let round = 0; round < LOG_ROWS; round++) {
    tr.observe(take(DEG_ZC * 24));
    rZc.push(tr.squeezeEF());
  }
  const colBytes = take(N_COLS * 24);
  const colEvals = Array.from({length: N_COLS}, (_, c) => readEFMod(colBytes, c * 24));
  const vGZcBytes = take(24);
  tr.observe(colBytes);
  tr.observe(vGZcBytes);
  const outerBytes = takeRange(outerStart, pos - outerStart);

  const {airV, leafV} = evalAirAndLeafV2JS(rZc, colEvals, ROOT_T0_WORDS, nfWords, alphaAir, gammaLu, betaLuHash, rGroup, lambdaLu);

  // 3. Batch challenges
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();
  let gkrClaimsBatched = efZero();
  for (let k = GKR4_LAYERS - 1; k >= 0; k--) {
    gkrClaimsBatched = efAdd(efMul(gkrClaimsBatched, eta), vGs[k]);
    gkrClaimsBatched = efAdd(efMul(gkrClaimsBatched, eta), uScalars[k]);
  }

  // 4. WHIR Round 0
  const r0Start = pos;
  const alpha0 = [];
  for (let s = 0; s < K0; s++) {
    tr.observe(take(48));
    tr.advancePow(FOLD_POW[0], take(8));
    alpha0.push(tr.squeezeEF());
  }
  const rt1 = take(32);
  tr.observe(rt1);
  const ood0 = tr.squeezeEF();
  tr.observe(take(24)); // ood0Val
  tr.advancePow(QUERY_POW[0], take(8));
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const gamma0 = tr.squeezeEF();
  const r0Bytes = takeRange(r0Start, pos - r0Start);

  // 5. WHIR Round 1 + a_final + Final SC
  const r1FoldStart = pos;
  const alpha1 = [];
  for (let s = 0; s < K1; s++) {
    tr.observe(take(48));
    tr.advancePow(FOLD_POW[1], take(8));
    alpha1.push(tr.squeezeEF());
  }
  const r1FoldBytes = takeRange(r1FoldStart, pos - r1FoldStart);

  const aFinalBytes = take(FINAL_POLY_BYTES);
  const aFinal = Array.from({length: FINAL_LEN}, (_, i) => readEFMod(aFinalBytes, i * 24));
  tr.observe(aFinalBytes);

  const finStart = pos;
  const alphaFin = [];
  for (let s = 0; s < M_FINAL; s++) {
    tr.observe(take(48));
    alphaFin.push(tr.squeezeEF());
  }
  tr.advancePow(QUERY_POW[1], take(8));
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const finBytes = takeRange(finStart, pos - finStart);

  // 6. Tree 0 & Tree 1 leaves & BFS->DFS siblings
  const q0Uniq = [...new Set(q0Raw)].sort((a, b) => a - b);
  const q0PosMap = Uint8Array.from(q0Raw.map((idx) => q0Uniq.indexOf(idx)));
  const nU0 = Math.min(readU16le(take(2), 0), 64);
  const rawT0Leaves = Array.from({length: nU0}, () => take(LEAF0_BYTES));
  const t0Leaves = Array.from({length: q0Uniq.length}, (_, i) => rawT0Leaves[i] ?? new Uint8Array(LEAF0_BYTES));
  const t0Hashes = t0Leaves.map((lb) => sha256(lb));
  const nS0 = Math.min(readU16le(take(2), 0), 2048);
  const t0BfsSibs = Array.from({length: nS0}, () => take(32));
  const t0DfsSibs = bfsToDfsPrunedSafe(TREE0_H, q0Uniq, t0Hashes, t0BfsSibs);

  const q1Uniq = [...new Set(q1Raw)].sort((a, b) => a - b);
  const q1PosMap = Uint8Array.from(q1Raw.map((idx) => q1Uniq.indexOf(idx)));
  const nU1 = Math.min(readU16le(take(2), 0), 64);
  const rawT1Leaves = Array.from({length: nU1}, () => take(LEAF1_BYTES));
  const t1Leaves = Array.from({length: q1Uniq.length}, (_, i) => rawT1Leaves[i] ?? new Uint8Array(LEAF1_BYTES));
  const t1Hashes = t1Leaves.map((lb) => sha256(lb));
  const nS1 = Math.min(readU16le(take(2), 0), 2048);
  const t1BfsSibs = Array.from({length: nS1}, () => take(32));
  const t1DfsSibs = bfsToDfsPrunedSafe(TREE1_H, q1Uniq, t1Hashes, t1BfsSibs);

  // 7. Compute auxiliary handoff witnesses (witPart, maskPart, lo128, sumS/sumW shards)
  const z = [...alpha0, ...alpha1, ...alphaFin];
  const om = (v) => efSub(efOne(), v);
  let colW = efOne(), gpc = gammaCol;
  for (let b = 0; b < LOG_COLS; b++) {
    colW = efMul(colW, efAdd(om(z[12 + b]), efMul(gpc, z[12 + b])));
    gpc = efSq(gpc);
  }
  const witPart = efMul(efMul(om(z[0]), evalEqJS(rZc, z.slice(1, 12))), colW);

  let midZero = efOne();
  for (let b = 3; b < 9; b++) midZero = efMul(midZero, om(z[b]));
  const laneW = efAdd(
    efAdd(efMul(om(z[1]), om(z[2])), efMul(efMul([0n, 1n, 0n], z[1]), om(z[2]))),
    efMul(efMul([0n, 0n, 1n], om(z[1])), z[2]),
  );
  let eq7 = [efOne()];
  for (let b = 0; b < 7; b++) {
    const zb = z[9 + b], omz = om(zb);
    const next = new Array(eq7.length * 2);
    for (let i = 0; i < eq7.length; i++) { next[i] = efMul(eq7[i], omz); next[i + eq7.length] = efMul(eq7[i], zb); }
    eq7 = next;
  }
  const eqHi = evalEq2JS(z[16], z[17]);
  const ep = [efOne()];
  for (let i = 1; i < 15; i++) ep.push(efMul(ep[i - 1], eta));

  let blk0 = efMul(eq7[0], efAdd(efScale(ep[1], BigInt(N_ROWS)), ep[2]));
  let p0 = 1;
  for (let i = 0; i < LOG_ROWS; i++) {
    let pw = rZc[i];
    for (let d = 1; d <= DEG_ZC; d++) {
      blk0 = efAdd(blk0, efMul(eq7[p0++], efAdd(efScale(ep[1], BigInt(N_ROWS / 2)), efMul(ep[2], pw))));
      pw = efMul(pw, rZc[i]);
    }
  }
  let blk1 = efZero(), blk2 = efZero();
  for (let k = 0; k < GKR4_LAYERS; k++) {
    const nVars = GKR4_LAYER_VARS[k];
    const eH = ep[2 * k + 3], eV = ep[2 * k + 4];
    const off = G_BLOCK_OFF[k];
    const rp = rPrimes[k];
    let acc = efMul(eq7[off], efAdd(efScale(eH, 1n << BigInt(nVars)), eV));
    let p = off + 1;
    for (let j = 0; j < nVars; j++) {
      const deg = j === 0 ? 9 : 5;
      let pw = rp[j];
      for (let d = 1; d <= deg; d++) {
        acc = efAdd(acc, efMul(eq7[p++], efAdd(efScale(eH, 1n << BigInt(nVars - 1)), efMul(eV, pw))));
        pw = efMul(pw, rp[j]);
      }
    }
    if (G_BLOCK_HI[k] === 1) blk1 = efAdd(blk1, acc);
    else blk2 = efAdd(blk2, acc);
  }
  let blk3 = efZero();
  for (let k = 0; k < GKR4_LAYERS; k++) {
    const r0 = rPrimes[k][0];
    const quad = efMul(r0, efSub(efOne(), r0));
    const coeff = k < 5 ? efNeg(efMul(ep[2 * k + 5], quad)) : efNeg(efMul(efMul(ep[1], betaLu), quad));
    const coeffQ = efMul(coeff, muNext[k]);
    const wk = evalEq2JS(sPairs[k][0], sPairs[k][1]);
    for (let c = 0; c < 4; c++) {
      blk3 = efAdd(blk3, efMul(eq7[8 * k + c], efMul(coeff, wk[c])));
      blk3 = efAdd(blk3, efMul(eq7[8 * k + 4 + c], efMul(coeffQ, wk[c])));
    }
  }
  const gkrBlkSum = efAdd(efAdd(efMul(eqHi[1], blk1), efMul(eqHi[2], blk2)), efMul(eqHi[3], blk3));
  const maskPart = efMul(efMul(efMul(z[0], midZero), laneW), efAdd(efMul(eqHi[0], blk0), gkrBlkSum));

  const z1 = z.slice(K0, M0);
  const t0GammaW = Array.from({length: q0Uniq.length}, () => efZero());
  {
    let gpw = efSq(gamma0);
    for (let j = 0; j < Q0; j++) {
      const uIdx = q0PosMap[j];
      t0GammaW[uIdx] = efAdd(t0GammaW[uIdx], gpw);
      gpw = efMul(gpw, gamma0);
    }
  }
  const t0Folded = q0Uniq.map((idx, i) => foldLeafBaseK6JS(t0Leaves[i], idx, alpha0));
  const t0WPerLeaf = q0Uniq.map((idx) => evalEqJS(powVecBaseJS(fMul(COSET_G64, fPow(W_T0, BigInt(idx))), M1), z1));

  let sumSA = efZero(), sumWA = efZero(), sumSB = efZero(), sumWB = efZero();
  for (let i = 0; i < q0Uniq.length; i++) {
    const sTerm = efMul(t0GammaW[i], t0Folded[i]);
    const wTerm = efMul(t0GammaW[i], t0WPerLeaf[i]);
    if (i < T0_A) { sumSA = efAdd(sumSA, sTerm); sumWA = efAdd(sumWA, wTerm); }
    else          { sumSB = efAdd(sumSB, sTerm); sumWB = efAdd(sumWB, wTerm); }
  }

  const proofHead = Buffer.concat([rt0, outerBytes, r0Bytes, r1FoldBytes, finBytes]);
  const fpLo = aFinalBytes.subarray(0, FP_HALF);
  const fpHi = aFinalBytes.subarray(FP_HALF, 2 * FP_HALF);
  const lo128 = evalFinalMleJS(aFinal.slice(0, 128), alphaFin.slice(0, 7));

  const q0Pad = padFixedSafe(Buffer.concat(q0Uniq.map(u32le)), Q0 * 4);
  const q1Pad = padFixedSafe(Buffer.concat(q1Uniq.map(u32le)), Q1 * 4);
  const shared = Buffer.concat([
    rt0, rt1, stBeforeGkr,
    encodeEF(gammaLu), encodeEF(betaLuHash),
    ...alpha0.map(encodeEF),
    ...alpha1.map(encodeEF),
    ...alphaFin.map(encodeEF),
    ...rZc.map(encodeEF),
    encodeEF(alphaAir), encodeEF(betaLu), encodeEF(gammaCol),
    encodeEF(eta), encodeEF(ood0), encodeEF(gamma0),
    Uint8Array.of(q0Uniq.length), q0Pad, q0PosMap,
    Uint8Array.of(q1Uniq.length), q1Pad, q1PosMap,
  ]);

  const aux24Mask = encodeEF(maskPart);
  const aux96Alfw = Buffer.concat([encodeEF(airV), encodeEF(leafV), encodeEF(lo128), encodeEF(witPart)]);

  const handoffGkr = Buffer.concat([
    stAfterGkr,
    ...rLeaf.map(encodeEF),
    encodeEF(sLeafHat),
    encodeEF(lambdaLu),
    encodeEF(gkrClaimsBatched),
    ...rPrimes.slice(0, 5).flat().map(encodeEF),
    ...sPairs.slice(0, 5).flat().map(encodeEF),
    ...muNext.slice(0, 5).map(encodeEF),
  ]);

  const nAct0A = Math.min(q0Uniq.length, T0_A);
  const lh0A = padFixedSafe(Buffer.concat(t0Hashes.slice(0, nAct0A)), T0_A * 32);
  const outT0A = Buffer.concat([encodeEF(sumSA), encodeEF(sumWA), lh0A]);
  const outT0B = encodeEF(sumSB);
  const t0Leaves0 = padFixedSafe(Buffer.concat(t0Leaves.slice(0, nAct0A)), T0_A * LEAF0_BYTES);
  const t0Leaves1 = padFixedSafe(Buffer.concat(t0Leaves.slice(nAct0A)), T0_B * LEAF0_BYTES);
  const t0Sibs = splitAndPadSibsSafe(t0DfsSibs, T0_SIB_SPLIT);

  const nAct1A = Math.min(q1Uniq.length, T1_A);
  const lh1A = padFixedSafe(Buffer.concat(t1Hashes.slice(0, nAct1A)), T1_A * 32);
  const outT1A = Buffer.concat([encodeEF(sumWB), lh1A]);
  const t1Leaves0 = padFixedSafe(Buffer.concat(t1Leaves.slice(0, nAct1A)), T1_A * LEAF1_BYTES);
  const t1Leaves1 = padFixedSafe(Buffer.concat(t1Leaves.slice(nAct1A)), T1_B * LEAF1_BYTES);
  const t1Sibs = splitAndPadSibsSafe(t1DfsSibs, T1_SIB_SPLIT);

  const items = [
    [nfBytes, proofHead, fpHi, shared],
    [BLOB1, aux24Mask, t0Sibs.bufs[2]],
    [BLOB2, aux96Alfw, fpLo, t0Sibs.bufs[4]],
    [handoffGkr, gkrProof, BLOB3],
    [outT0A, t0Leaves0, t0Sibs.bufs[1]],
    [outT0B, t0Leaves1, t0Sibs.cnt2B, t0Sibs.bufs[0]],
    [outT1A, t1Leaves0, BLOB4, t1Sibs.bufs[1], t0Sibs.bufs[3]],
    [t1Leaves1, t1Sibs.cnt2B, t1Sibs.bufs[0]],
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
