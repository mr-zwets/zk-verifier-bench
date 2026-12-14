// encode.mjs: pure witness encoder for whir-m1-d13-v2 (4-input single-blob BCH-2026 P2S verifier).
// Zero verdict logic: never checks proof validity, never refuses a shape-valid proof, and passes
// raw proof bytes faithfully into the 4 input unlockings so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const M64 = (1n << 64n) - 1n;

const LOG_ROWS = 7;
const N_COLS = 32;
const N_NEXT = 12;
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

const ROOT_T0 = ["3641507207672338212","14608417632614513423","15668533551871998608","13199674436785279574"].map(BigInt);
const RC_INIT = [["15949291268843349465","14644164809401934923","18420360874837380316","4756469047455716334","8685499049481102115","3799221349720045367","13676397835037157930","6566439050423619635"],["17428268347612331188","2833135872454503769","4767009016213040191","2797635963551733652","5312339450141126694","5356668452102813289","1234059326449530173","7724302552453704877"],["14868588146468890290","12825281145595371185","13097885453579304196","7905326782341128063","14167525334039893569","2082169701994688927","12190787523818595537","12602917751946636"],["14890907856876319003","16552240149997473409","5634093690795187558","4883714163685656967","12440776365164557866","3923800234666204307","9858064884105950259","16040043470428402038"]].map((r) => r.map(BigInt));
const RC_FINAL = [["94277733998400326","10891359798487446420","18280773820738154043","13714589910668449566","10639034072771185213","14148790895768484219","18341268649720100165","3096672942770686236"],["12277596046563557393","400461754528604020","12955488253560265444","11773677676764285572","4833837465239476573","17645852643693996619","6605134696140007471","588040525114200273"],["11001741536026769411","17917086578469406776","14893530806420712543","727997185253761138","3443873847340254325","13095911531247069692","8330737046680948619","6014364575875986011"],["16851679856681761121","17817965496543149594","12823640325246269760","13685256787930775147","4682652317564502291","4233879762155685988","11097258179564187322","10804761421745472094"]].map((r) => r.map(BigInt));
const RC_INT = ["5226594323142090582","1243120476974621208","12100812801659301173","11228203327983058121","13891617888374767564","5742893160230537107","3763472116988983643","2466655769425769160","6254574254498162968","14183251225809189357","11565357354521717084","17300657704266685688","310485250821938281","16853586468012618118","1978800426240373849","6948188224235462572","1486402152218690509","5669161690283398991","17943970877073781734","17926851897715769433","13052837496695000666","18138113741095562305"].map(BigInt);
const MATRIX_DIAG_8 = ["18446744069414584319","1","2","9223372034707292161","3","9223372034707292160","18446744069414584318","18446744069414584317"].map(BigInt);
const M4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]];
const IV_NF = ["0","0","0","8530713170870153265"].map(BigInt);
const INV_105 = 5094815028695456622n;

const modP = (x) => ((x % P) + P) % P;
const fAdd = (a, b) => (a + b) % P;
const fSub = (a, b) => (a - b + P) % P;
const fMul = (a, b) => (a * b) % P;

const efAdd = (a, b) => [fAdd(a[0], b[0]), fAdd(a[1], b[1]), fAdd(a[2], b[2])];
const efSub = (a, b) => [fSub(a[0], b[0]), fSub(a[1], b[1]), fSub(a[2], b[2])];
const efScale = (a, s) => [fMul(a[0], s), fMul(a[1], s), fMul(a[2], s)];
const efMul = (a, b) => [
  fAdd(fMul(a[0], b[0]), fMul(W, fAdd(fMul(a[1], b[2]), fMul(a[2], b[1])))),
  fAdd(fAdd(fMul(a[0], b[1]), fMul(a[1], b[0])), fMul(W, fMul(a[2], b[2]))),
  fAdd(fAdd(fMul(a[0], b[2]), fMul(a[1], b[1])), fMul(a[2], b[0])),
];
const efSq = (a) => efMul(a, a);
const efSbox7 = (x) => { const x2 = efSq(x); const x3 = efMul(x2, x); const x6 = efSq(x3); return efMul(x6, x); };
function efPow(a, e) {
  let r = [1n, 0n, 0n], b = a, n = BigInt(e);
  while (n > 0n) { if (n & 1n) r = efMul(r, b); b = efSq(b); n >>= 1n; }
  return r;
}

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
  h.set(Buffer.from('whir-m1-d13-v2'), 0);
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

function rcPhaseTable() {
  const t = [new Array(32).fill(0n), new Array(32).fill(0n), new Array(32).fill(0n)];
  for (let i = 0; i < 8; i++) {
    t[0][i] = RC_INIT[0][i];
    t[0][8 + i] = RC_INIT[1][i];
    t[0][16 + i] = RC_INIT[2][i];
    t[1][i] = RC_INIT[3][i];
    t[2][i] = RC_FINAL[0][i];
    t[2][8 + i] = RC_FINAL[1][i];
    t[2][16 + i] = RC_FINAL[2][i];
    t[2][24 + i] = RC_FINAL[3][i];
  }
  for (let r = 0; r < 22; r++) t[1][8 + r] = RC_INT[r];
  return t;
}
const RCT = rcPhaseTable();

function applyMeEF(x) {
  const out = [];
  for (let j = 0; j < 8; j++) {
    let acc = [0n, 0n, 0n];
    for (let i = 0; i < 8; i++) {
      const m = BigInt(M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1));
      acc = efAdd(acc, efScale(x[i], m));
    }
    out.push(acc);
  }
  return out;
}

function applyMeInvEF(x) {
  const M4_INV35 = [
    [-4n, 3n, -11n, 17n],
    [17n, -4n, 3n, -11n],
    [-11n, 17n, -4n, 3n],
    [3n, -11n, 17n, -4n],
  ];
  const u = [0, 1, 2, 3].map((j) => efSub(efAdd(x[j], x[j]), x[j + 4]));
  const v = [0, 1, 2, 3].map((j) => efSub(efAdd(x[j + 4], x[j + 4]), x[j]));
  const out = new Array(8);
  for (let r = 0; r < 4; r++) {
    let a = [0n, 0n, 0n], b = [0n, 0n, 0n];
    for (let c = 0; c < 4; c++) {
      const coeff = modP(M4_INV35[r][c]);
      a = efAdd(a, efScale(u[c], coeff));
      b = efAdd(b, efScale(v[c], coeff));
    }
    out[r] = efScale(a, INV_105);
    out[4 + r] = efScale(b, INV_105);
  }
  return out;
}

function applyMiEF(x) {
  let sum = [0n, 0n, 0n];
  for (let i = 0; i < 8; i++) sum = efAdd(sum, x[i]);
  return x.map((xi, j) => efAdd(efScale(xi, MATRIX_DIAG_8[j]), sum));
}

function evalEqJS(a, b) {
  let acc = [1n, 0n, 0n];
  for (let i = 0; i < a.length; i++) {
    const term = efAdd(efMul(a[i], b[i]), efMul(efSub([1n, 0n, 0n], a[i]), efSub([1n, 0n, 0n], b[i])));
    acc = efMul(acc, term);
  }
  return acc;
}

function evalAirCompactJS(r, col, next, root, nf, alpha) {
  const om = (v) => efSub([1n, 0n, 0n], v);
  const sel0 = efMul(om(r[5]), om(r[6]));
  const sel1 = efMul(r[5], om(r[6]));
  const sel2 = efMul(om(r[5]), r[6]);

  let tail0 = [1n, 0n, 0n];
  for (let i = 1; i < 5; i++) tail0 = efMul(tail0, om(r[i]));
  const isSlot0 = efMul(om(r[0]), tail0);
  const isSlot1 = efMul(r[0], tail0);
  const notSlot0 = om(isSlot0);

  const y = [];
  for (let c = 0; c < 32; c++) {
    const rc = efAdd(efAdd(efScale(sel0, RCT[0][c]), efScale(sel1, RCT[1][c])), efScale(sel2, RCT[2][c]));
    y.push(efSbox7(efAdd(col[c], rc)));
  }
  const sIn = applyMeInvEF(col.slice(0, 8));

  // Phase 0 (49 constraints, 32-S-box AIR)
  let p0Acc = [0n, 0n, 0n];
  const p0 = (c) => { p0Acc = efAdd(efMul(p0Acc, alpha), c); };
  const meY0 = applyMeEF(y.slice(0, 8));
  for (let j = 0; j < 8; j++) p0(efSub(col[8 + j], meY0[j]));
  const meY1 = applyMeEF(y.slice(8, 16));
  for (let j = 0; j < 8; j++) p0(efSub(col[16 + j], meY1[j]));
  const meY2 = applyMeEF(y.slice(16, 24));
  for (let j = 0; j < 8; j++) p0(efSub(next[j], meY2[j]));
  const bit = col[28];
  const g0 = efMul(notSlot0, om(bit));
  const g1 = efMul(notSlot0, bit);
  for (let j = 0; j < 4; j++) p0(efMul(g0, efSub(sIn[j], col[24 + j])));
  for (let j = 0; j < 4; j++) p0(efMul(g1, efSub(sIn[4 + j], col[24 + j])));
  p0(efMul(bit, efSub(bit, [1n, 0n, 0n])));
  p0(efMul(efAdd(isSlot0, isSlot1), bit));
  for (let k = 0; k < 4; k++) p0(efMul(isSlot0, efSub(sIn[4 + k], [IV_NF[k], 0n, 0n])));
  for (let j = 0; j < 4; j++) p0(efMul(isSlot0, efSub(col[24 + j], [root[j], 0n, 0n])));
  for (let j = 0; j < 4; j++) p0(efMul(isSlot1, efSub(col[24 + j], [nf[j], 0n, 0n])));
  p0(col[29]); p0(col[30]); p0(col[31]);
  let acc = efMul(sel0, p0Acc);

  // Phase 1 (32 constraints)
  let p1Acc = [0n, 0n, 0n];
  const p1 = (c) => { p1Acc = efAdd(efMul(p1Acc, alpha), c); };
  let st = applyMeEF(y.slice(0, 8));
  for (let rIdx = 0; rIdx < 22; rIdx++) {
    p1(efSub(col[8 + rIdx], st[0]));
    st[0] = y[8 + rIdx];
    st = applyMiEF(st);
  }
  for (let j = 0; j < 8; j++) p1(efSub(next[j], st[j]));
  p1(col[30]); p1(col[31]);
  acc = efAdd(efMul(acc, efPow(alpha, 32)), efMul(sel1, p1Acc));

  // Phase 2 (28 constraints)
  let p2Acc = [0n, 0n, 0n];
  const p2 = (c) => { p2Acc = efAdd(efMul(p2Acc, alpha), c); };
  const mf0 = applyMeEF(y.slice(0, 8));
  for (let j = 0; j < 8; j++) p2(efSub(col[8 + j], mf0[j]));
  const mf1 = applyMeEF(y.slice(8, 16));
  for (let j = 0; j < 8; j++) p2(efSub(col[16 + j], mf1[j]));
  const mf2 = applyMeEF(y.slice(16, 24));
  for (let j = 0; j < 8; j++) p2(efSub(col[24 + j], mf2[j]));
  const mf3 = applyMeEF(y.slice(24, 32));
  for (let j = 0; j < 4; j++) p2(efSub(next[8 + j], mf3[j]));
  acc = efAdd(efMul(acc, efPow(alpha, 28)), efMul(sel2, p2Acc));
  return acc;
}

function evalW0CompactJS(z, rZc, rSh, gammaCol, betaSh, eta) {
  const om = (v) => efSub([1n, 0n, 0n], v);
  let colWGamma = [1n, 0n, 0n], gp = gammaCol;
  for (let b = 0; b < 5; b++) {
    colWGamma = efMul(colWGamma, efAdd(om(z[8 + b]), efMul(gp, z[8 + b])));
    gp = efSq(gp);
  }
  const b1 = betaSh, b2 = efSq(b1), b4 = efSq(b2), b8 = efSq(b4);
  const p01 = efMul(efAdd(om(z[8]), efMul(b1, z[8])), efAdd(om(z[9]), efMul(b2, z[9])));
  const p2 = efAdd(om(z[10]), efMul(b4, z[10]));
  const lo8 = efMul(efMul(om(z[11]), om(z[12])), efMul(p01, p2));
  const hi4 = efMul(efMul(b8, om(z[10])), efMul(efMul(z[11], z[12]), p01));
  const colWBeta = efAdd(lo8, hi4);

  const zRow = z.slice(1, 8);
  const witPart = efMul(om(z[0]), efAdd(efMul(evalEqJS(rZc, zRow), colWGamma), efMul(eta, efMul(evalEqJS(rSh, zRow), colWBeta))));

  const midZero = efMul(efMul(om(z[3]), om(z[4])), om(z[5]));
  const laneW = efAdd(
    efMul(om(z[1]), om(z[2])),
    efAdd(efMul([0n, 1n, 0n], efMul(z[1], om(z[2]))), efMul([0n, 0n, 1n], efMul(om(z[1]), z[2]))),
  );
  let eq6 = [[1n, 0n, 0n]];
  for (let b = 0; b < 6; b++) {
    eq6 = [...eq6.map((v) => efMul(v, om(z[6 + b]))), ...eq6.map((v) => efMul(v, z[6 + b]))];
  }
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
  const maskPart = efMul(efMul(efMul(z[0], midZero), laneW), efAdd(efMul(om(z[12]), zcAcc), efMul(z[12], shAcc)));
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

  const nfRaw = publicValues.slice(4, 8).map(BigInt);
  const nfMod = nfRaw.map(modP);
  const nfBytes = Buffer.concat(nfRaw.map(u64leRaw));
  const ctxLanes = outputs ? ctxLanesFromOutputs(outputs) : publicValues.slice(8, 12).map((x) => modP(BigInt(x)));

  const tr = new Transcript();
  tr.observe(Buffer.concat([...ROOT_T0.map(u64leRaw), nfBytes, ...ctxLanes.map(u64leRaw)]));

  const headStart = pos;
  const rt0 = take(32); tr.observe(rt0);
  tr.observe(take(24)); // h_zc
  const alphaAir = tr.squeezeEF();
  for (let i = 0; i < 5; i++) tr.squeezeEF(); // tau[0..5]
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

  const airV = evalAirCompactJS(rZc, colEval, nextEval, ROOT_T0, nfMod, alphaAir);
  const w0V = evalW0CompactJS([...alphas0, ...alphaFin], rZc, rSh, gammaCol, betaSh, eta);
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
    [nfBytes, proofHead, shared],
    [BLOB1, aux48],
    shardItems[0],
    shardItems[1],
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
