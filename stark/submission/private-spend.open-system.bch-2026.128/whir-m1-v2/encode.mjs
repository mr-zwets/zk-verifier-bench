// encode.mjs: pure witness encoder for whir-m1-v2 (6-input single-blob BCH-2026 P2S verifier).
// Zero verdict logic: never checks proof validity, never refuses a shape-valid proof, and passes
// raw proof bytes faithfully into the 6 input unlockings so CashVM Script enforces every check.
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

const BLOB1 = Uint8Array.from(Buffer.from(readFileSync(new URL('./code/blob1.hex', import.meta.url), 'utf8').trim(), 'hex'));

const P = (1n << 64n) - (1n << 32n) + 1n;
const W = 7n;
const INV_2 = (P + 1n) / 2n;
const PRIMITIVE_ROOT_32 = 0x185629dcda58878cn;
const G1_SHIFT = 7n;
const M64 = (1n << 64n) - 1n;

const LOG_ROWS_BLIND = 11;
const M0 = 16;
const LB0 = 10;
const LOG_N0 = M0 + LB0;
const K0 = 5;
const TREE0_H = 21;
const LEAF0_ELEMS = 1 << K0;

const M1 = 11;
const LB1 = 14;
const K1 = 4;
const TREE1_H = 21;
const LEAF1_ELEMS = 1 << K1;

const M_FINAL = 7;
const FINAL_LEN = 1 << M_FINAL;
const Q0 = 21;
const Q1 = 15;
const Q0_SPLIT = 11;
const Q1_SPLIT = 8;
const SALT_BYTES = 16;
const ZK_FLAGS = 3;
const FOLD_POW = [22,23];
const QUERY_POW = [26,26];
const PAD_TARGETS = {"2":6400,"3":5888,"4":4864,"5":4480};

const ROOT_T0 = ["3641507207672338212","14608417632614513423","15668533551871998608","13199674436785279574"].map(BigInt);
const RC_INIT = [["15949291268843349465","14644164809401934923","18420360874837380316","4756469047455716334","8685499049481102115","3799221349720045367","13676397835037157930","6566439050423619635"],["17428268347612331188","2833135872454503769","4767009016213040191","2797635963551733652","5312339450141126694","5356668452102813289","1234059326449530173","7724302552453704877"],["14868588146468890290","12825281145595371185","13097885453579304196","7905326782341128063","14167525334039893569","2082169701994688927","12190787523818595537","12602917751946636"],["14890907856876319003","16552240149997473409","5634093690795187558","4883714163685656967","12440776365164557866","3923800234666204307","9858064884105950259","16040043470428402038"]].map((r) => r.map(BigInt));
const RC_FINAL = [["94277733998400326","10891359798487446420","18280773820738154043","13714589910668449566","10639034072771185213","14148790895768484219","18341268649720100165","3096672942770686236"],["12277596046563557393","400461754528604020","12955488253560265444","11773677676764285572","4833837465239476573","17645852643693996619","6605134696140007471","588040525114200273"],["11001741536026769411","17917086578469406776","14893530806420712543","727997185253761138","3443873847340254325","13095911531247069692","8330737046680948619","6014364575875986011"],["16851679856681761121","17817965496543149594","12823640325246269760","13685256787930775147","4682652317564502291","4233879762155685988","11097258179564187322","10804761421745472094"]].map((r) => r.map(BigInt));
const RC_INT = ["5226594323142090582","1243120476974621208","12100812801659301173","11228203327983058121","13891617888374767564","5742893160230537107","3763472116988983643","2466655769425769160","6254574254498162968","14183251225809189357","11565357354521717084","17300657704266685688","310485250821938281","16853586468012618118","1978800426240373849","6948188224235462572","1486402152218690509","5669161690283398991","17943970877073781734","17926851897715769433","13052837496695000666","18138113741095562305"].map(BigInt);
const MATRIX_DIAG_8 = ["18446744069414584319","1","2","9223372034707292161","3","9223372034707292160","18446744069414584318","18446744069414584317"].map(BigInt);
const M4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]];
const IV_NF = ["0","0","0","8530713170870153265"].map(BigInt);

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
  const h = new Uint8Array(26);
  h.set(Buffer.from('whir-m1-v2'), 0);
  h[10] = M0; h[11] = LB0; h[12] = K0; h[13] = Q0;
  h[14] = M1; h[15] = LB1; h[16] = K1; h[17] = Q1;
  h[18] = M_FINAL; h[19] = Number(G1_SHIFT); h[20] = SALT_BYTES; h[21] = ZK_FLAGS;
  h[22] = FOLD_POW[0]; h[23] = FOLD_POW[1]; h[24] = QUERY_POW[0]; h[25] = QUERY_POW[1];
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

const W_INV_N0 = fInv(twoAdicGen(LOG_N0));
const W_T0 = twoAdicGen(TREE0_H);
const W5_INV = fInv(twoAdicGen(5));
const WK0_INVS = [null, ...[1, 2, 3, 4].map((s) => fInv(twoAdicGen(K0 - s)))];

function foldLeafBase(leafBytes, leafIdx, alphas0) {
  let yBaseInv = fPow(W_INV_N0, leafIdx);
  const halfA0 = efScale(alphas0[0], fMul(INV_2, yBaseInv));
  const cur = new Array(16);
  for (let m = 0; m < 16; m++) {
    const v0 = modP(readU64le(leafBytes, 16 * m));
    const v1 = modP(readU64le(leafBytes, 16 * m + 8));
    const sumH = fMul(fAdd(v0, v1), INV_2);
    const diff = fSub(v0, v1);
    const rot = fPow(W5_INV, bitrev(m, 4));
    cur[m] = efAddBase(efScale(halfA0, fMul(diff, rot)), sumH);
  }
  yBaseInv = fMul(yBaseInv, yBaseInv);
  for (let s = 1; s < K0; s++) {
    const pairs = 1 << (K0 - 1 - s);
    const wInv = WK0_INVS[s];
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

function evalEqPowBase(z, alpha) {
  let acc = [1n, 0n, 0n], cur = z;
  for (const a of alpha) {
    const twoA = efAdd(a, a);
    const term = efAdd(efSub([1n, 0n, 0n], a), efScale(efSub(twoA, [1n, 0n, 0n]), cur));
    acc = efMul(acc, term);
    cur = fMul(cur, cur);
  }
  return acc;
}

function evalEqJS(a, b) {
  return a.reduce((ac, x, i) => efMul(ac, efAdd(efMul(x, b[i]), efMul(efSub([1n, 0n, 0n], x), efSub([1n, 0n, 0n], b[i])))), [1n, 0n, 0n]);
}

function evalAirJS(r, s, u, sn, root, nf, alpha) {
  let eq5 = [[1n, 0n, 0n]];
  for (let b = 0; b < 5; b++) eq5 = [...eq5.map((v) => efMul(v, efSub([1n, 0n, 0n], r[b]))), ...eq5.map((v) => efMul(v, r[b]))];
  const L = eq5[0], C = eq5[31];
  let F = [0n, 0n, 0n], Pt = [0n, 0n, 0n];
  for (const i of [1, 2, 3, 4, 27, 28, 29, 30]) F = efAdd(F, eq5[i]);
  for (let i = 5; i <= 26; i++) Pt = efAdd(Pt, eq5[i]);
  let z = [1n, 0n, 0n], ls = [1n, 0n, 0n];
  for (let i = 5; i < 10; i++) { z = efMul(z, efSub([1n, 0n, 0n], r[i])); ls = efMul(ls, r[i]); }
  const isFirst = efMul(L, z), isLast = efMul(C, ls), cNotLast = efMul(C, efSub([1n, 0n, 0n], ls)), cZ = efMul(C, z);
  const rc = Array.from({length: 8}, () => [0n, 0n, 0n]);
  for (let ri = 0; ri < 4; ri++) {
    for (let i = 0; i < 8; i++) {
      rc[i] = efAdd(rc[i], efAdd(efScale(eq5[1 + ri], RC_INIT[ri][i]), efScale(eq5[27 + ri], RC_FINAL[ri][i])));
    }
  }
  for (let ri = 0; ri < 22; ri++) rc[0] = efAdd(rc[0], efScale(eq5[5 + ri], RC_INT[ri]));
  const x = s.map((si, i) => efAdd(si, rc[i]));
  const u2x = u.map((ui, i) => efMul(efSq(ui), x[i]));
  let acc = [0n, 0n, 0n];
  const push = (c) => { acc = efAdd(efMul(acc, alpha), c); };
  const sig0 = efAdd(F, Pt);
  for (let i = 0; i < 8; i++) push(efMul(i === 0 ? sig0 : F, efSub(u[i], efMul(efSq(x[i]), x[i]))));
  const tm = efAdd(Pt, L), th = efAdd(tm, C);
  for (let i = 0; i < 8; i++) push(efMul(i === 0 ? L : i <= 4 ? tm : th, u[i]));
  const omc = efSub([1n, 0n, 0n], C);
  let ptSum = u2x[0];
  for (let i = 1; i < 8; i++) ptSum = efAdd(ptSum, s[i]);
  for (let j = 0; j < 8; j++) {
    let meF = [0n, 0n, 0n], meL = [0n, 0n, 0n];
    for (let i = 0; i < 8; i++) {
      const m = BigInt(M4[j & 3][i & 3] * ((j >> 2) === (i >> 2) ? 2 : 1));
      meF = efAdd(meF, efScale(u2x[i], m));
      meL = efAdd(meL, efScale(s[i], m));
    }
    const miJ = efAdd(efScale(j === 0 ? u2x[0] : s[j], MATRIX_DIAG_8[j]), ptSum);
    const rhs = efAdd(efMul(F, meF), efAdd(efMul(Pt, miJ), efMul(L, meL)));
    push(efSub(efMul(omc, sn[j]), rhs));
  }
  for (let j = 0; j < 8; j++) {
    const wj = j < 4 ? efAdd(s[j], efMul(u[4], efSub(u[j], s[j]))) : efAdd(u[j - 4], efMul(u[4], efSub(s[j - 4], u[j - 4])));
    push(efMul(cNotLast, efSub(sn[j], wj)));
  }
  push(efMul(efMul(C, u[4]), efSub(u[4], [1n, 0n, 0n])));
  push(efMul(cZ, u[4]));
  for (let k = 0; k < 4; k++) push(efMul(isFirst, efSub(s[4 + k], [IV_NF[k], 0n, 0n])));
  for (let j = 0; j < 4; j++) push(efMul(cZ, efSub(s[j], [nf[j], 0n, 0n])));
  for (let j = 0; j < 4; j++) push(efMul(isLast, efSub(s[j], [root[j], 0n, 0n])));
  for (let i = 0; i < 5; i++) push(efMul(isLast, u[i]));
  return acc;
}

function evalW0JS(z, rv, rpv, gm, bt, et) {
  let cwg = [1n, 0n, 0n], gp = gm;
  for (let b = 0; b < 4; b++) { cwg = efMul(cwg, efAdd(efSub([1n, 0n, 0n], z[12 + b]), efMul(gp, z[12 + b]))); gp = efSq(gp); }
  let cwb = efSub([1n, 0n, 0n], z[15]), bp = bt;
  for (let b = 0; b < 3; b++) { cwb = efMul(cwb, efAdd(efSub([1n, 0n, 0n], z[12 + b]), efMul(bp, z[12 + b]))); bp = efSq(bp); }
  const wit = efMul(efSub([1n, 0n, 0n], z[0]), efAdd(efMul(evalEqJS(rv, z.slice(1, 12)), cwg), efMul(et, efMul(evalEqJS(rpv, z.slice(1, 12)), cwb))));
  let eq6 = [[1n, 0n, 0n]];
  for (let b = 0; b < 6; b++) eq6 = [...eq6.map((v) => efMul(v, efSub([1n, 0n, 0n], z[5 + b]))), ...eq6.map((v) => efMul(v, z[5 + b]))];
  const et2 = efSq(et), et3 = efMul(et2, et), et4 = efMul(et3, et), et5 = efMul(et4, et);
  let zcA = efMul(eq6[0], efAdd(efScale(et2, 2048n), et3));
  let k = 1;
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { let pw = rv[i]; for (let d = 1; d <= 5; d++) { zcA = efAdd(zcA, efMul(eq6[k++], efAdd(efScale(et2, 1024n), efMul(et3, pw)))); pw = efMul(pw, rv[i]); } }
  let shA = efMul(eq6[0], efAdd(efScale(et4, 2048n), et5));
  k = 1;
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 1024n), efMul(et5, rpv[i])))); shA = efAdd(shA, efMul(eq6[k++], efAdd(efScale(et4, 1024n), efMul(et5, efSq(rpv[i]))))); }
  const lane = efAdd(efMul(efSub([1n, 0n, 0n], z[12]), efSub([1n, 0n, 0n], z[13])), efAdd(efMul([0n, 1n, 0n], efMul(z[12], efSub([1n, 0n, 0n], z[13]))), efMul([0n, 0n, 1n], efMul(efSub([1n, 0n, 0n], z[12]), z[13]))));
  let mp = efAdd(efMul(efSub([1n, 0n, 0n], z[11]), zcA), efMul(z[11], shA));
  for (const zi of [1, 2, 3, 4, 14, 15]) mp = efMul(mp, efSub([1n, 0n, 0n], z[zi]));
  mp = efMul(mp, efMul(z[0], lane));
  return efAdd(wit, mp);
}

const ZERO32 = new Uint8Array(32);

// Non-throwing pruned Merkle sharder: works identically to exact sharding on honest proofs,
// and degrades gracefully (zero-filling missing siblings) if a tampered proof changed query indices.
function shardPrunedMultiproofSafe(height, allLeaves, allSibs, subIndices) {
  const nodes = Array.from({length: height + 1}, () => new Map());
  let cur = allLeaves.map(([idx, h]) => { nodes[0].set(idx, h); return [idx, h]; });
  let sp = 0;
  for (let lvl = 0; lvl < height; lvl++) {
    const next = [];
    for (let i = 0; i < cur.length; ) {
      const [idx, h] = cur[i];
      if ((idx & 1) === 0 && i + 1 < cur.length && cur[i + 1][0] === idx + 1) {
        const parent = sha256(h, cur[i + 1][1]);
        nodes[lvl + 1].set(idx >> 1, parent);
        next.push([idx >> 1, parent]);
        i += 2;
      } else {
        const sib = sp < allSibs.length ? allSibs[sp++] : ZERO32;
        nodes[lvl].set(idx ^ 1, sib);
        const parent = (idx & 1) === 0 ? sha256(h, sib) : sha256(sib, h);
        nodes[lvl + 1].set(idx >> 1, parent);
        next.push([idx >> 1, parent]);
        i += 1;
      }
    }
    cur = next;
  }
  const subSibs = [];
  let sc = [...subIndices];
  for (let lvl = 0; lvl < height; lvl++) {
    const next = [];
    for (let i = 0; i < sc.length; ) {
      const idx = sc[i];
      if ((idx & 1) === 0 && i + 1 < sc.length && sc[i + 1] === idx + 1) {
        next.push(idx >> 1);
        i += 2;
      } else {
        const sib = nodes[lvl].get(idx ^ 1) ?? ZERO32;
        subSibs.push(sib);
        next.push(idx >> 1);
        i += 1;
      }
    }
    sc = next;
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
  for (let i = 0; i < 10; i++) tr.squeezeEF(); // tau
  tr.squeezeEF(); // rho_zc
  const rZc = [];
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(120)); rZc.push(tr.squeezeEF()); }
  const out600 = take(600); tr.observe(out600);
  const sEval = Array.from({length: 8}, (_, i) => readEFMod(out600, 24 * i));
  const uEval = Array.from({length: 8}, (_, i) => readEFMod(out600, 192 + 24 * i));
  const snEval = Array.from({length: 8}, (_, i) => readEFMod(out600, 384 + 24 * i));

  tr.observe(take(24)); // h_sh
  const betaSh = tr.squeezeEF();
  tr.squeezeEF(); // rho_sh
  const rPrime = [];
  for (let i = 0; i < LOG_ROWS_BLIND; i++) { tr.observe(take(48)); rPrime.push(tr.squeezeEF()); }
  tr.observe(take(48)); // sigma_shift || v_g_sh
  const gammaCol = tr.squeezeEF();
  const eta = tr.squeezeEF();

  const alphas0 = [];
  for (let j = 0; j < K0; j++) {
    tr.observe(take(48));
    if (FOLD_POW[0] > 0) tr.advancePow(FOLD_POW[0], take(8));
    alphas0.push(tr.squeezeEF());
  }
  const rt1 = take(32); tr.observe(rt1);
  tr.squeezeEF(); // z_ood
  tr.observe(take(24)); // y_ood
  if (QUERY_POW[0] > 0) tr.advancePow(QUERY_POW[0], take(8));
  const stQ0 = Uint8Array.from(tr.st);
  const q0Raw = tr.squeezeQueries(Q0, (1 << TREE0_H) - 1);
  const q0Unique = [...new Set(q0Raw)].sort((a, b) => a - b);
  const gamma1 = tr.squeezeEF();
  const proofHead = buf.subarray(headStart, Math.min(pos, buf.length));

  const tailStart = pos;
  const alphas1 = [];
  for (let j = 0; j < K1; j++) {
    tr.observe(take(48));
    if (FOLD_POW[1] > 0) tr.advancePow(FOLD_POW[1], take(8));
    alphas1.push(tr.squeezeEF());
  }
  const fpoly = take(FINAL_LEN * 24); tr.observe(fpoly);
  const alphaFin = [];
  for (let j = 0; j < M_FINAL; j++) { tr.observe(take(48)); alphaFin.push(tr.squeezeEF()); }
  if (QUERY_POW[1] > 0) tr.advancePow(QUERY_POW[1], take(8));
  const stQ1 = Uint8Array.from(tr.st);
  const q1Raw = tr.squeezeQueries(Q1, (1 << TREE1_H) - 1);
  const q1Unique = [...new Set(q1Raw)].sort((a, b) => a - b);
  const proofTail = buf.subarray(tailStart, Math.min(pos, buf.length));

  // Tree 0 & Tree 1 openings
  const t0Leaves = q0Unique.map((idx) => {
    const raw = take(LEAF0_ELEMS * 8 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib0Count = readU16le(take(2), 0);
  const sib0 = [];
  for (let i = 0; i < sib0Count; i++) sib0.push(take(32));

  const t1Leaves = q1Unique.map((idx) => {
    const raw = take(LEAF1_ELEMS * 24 + SALT_BYTES);
    return {idx, raw, hash: sha256(raw)};
  });
  const sib1Count = readU16le(take(2), 0);
  const sib1 = [];
  for (let i = 0; i < sib1Count; i++) sib1.push(take(32));

  // Cross-input witness hints
  const pos0 = Uint8Array.from(q0Raw.map((x) => q0Unique.indexOf(x)));
  const pos1 = Uint8Array.from(q1Raw.map((x) => q1Unique.indexOf(x)));
  const r1Full = [...alphas1, ...alphaFin];

  const shared = Buffer.concat([
    rt0,
    ...alphas0.map(encodeEF),
    encodeEF(gamma1),
    ...r1Full.map(encodeEF),
    rt1,
    ...rZc.map(encodeEF),
    ...rPrime.map(encodeEF),
    encodeEF(alphaAir),
    encodeEF(gammaCol),
    encodeEF(betaSh),
    encodeEF(eta),
    stQ0,
    stQ1,
    Uint8Array.of(q0Unique.length),
    ...q0Unique.map(u32le),
    pos0,
    Uint8Array.of(q1Unique.length),
    ...q1Unique.map(u32le),
    pos1,
  ]);

  let fbuf = Array.from({length: FINAL_LEN}, (_, i) => readEFMod(fpoly, 24 * i));
  for (let b = 0; b < M_FINAL; b++) {
    const next = [];
    for (let i = 0; i < fbuf.length / 2; i++) next.push(efAdd(fbuf[2 * i], efMul(alphaFin[b], fbuf[2 * i + 1])));
    fbuf = next;
  }
  const fFinV = fbuf[0];
  const airV = evalAirJS(rZc.slice(0, 10), sEval, uEval, snEval, ROOT_T0, nfMod, alphaAir);
  const w0V = evalW0JS([...alphas0, ...r1Full], rZc, rPrime, gammaCol, betaSh, eta);
  const aux72 = Buffer.concat([encodeEF(fFinV), encodeEF(airV), encodeEF(w0V)]);

  const t0Meta = t0Leaves.map(({idx, raw}) => ({
    v: foldLeafBase(raw, idx, alphas0),
    w: evalEqPowBase(fPow(W_T0, idx), r1Full),
  }));
  const t0Partial = (lo, hi) => {
    let pv = [0n, 0n, 0n], pw = [0n, 0n, 0n];
    let gp = efMul(gamma1, gamma1);
    for (let k = 0; k < lo; k++) gp = efMul(gp, gamma1);
    for (let r = lo; r < hi && r < t0Meta.length; r++) {
      pv = efAdd(pv, efMul(gp, t0Meta[r].v));
      pw = efAdd(pw, efMul(gp, t0Meta[r].w));
      gp = efMul(gp, gamma1);
    }
    return Buffer.concat([encodeEF(pv), encodeEF(pw)]);
  };

  const pvpw0 = t0Partial(0, Q0_SPLIT);
  const pvpw1 = t0Partial(Q0_SPLIT, q0Unique.length);

  const all0 = t0Leaves.map((l) => [l.idx, l.hash]);
  const s0aBytes = shardPrunedMultiproofSafe(TREE0_H, all0, sib0, q0Unique.slice(0, Q0_SPLIT));
  const s0bBytes = shardPrunedMultiproofSafe(TREE0_H, all0, sib0, q0Unique.slice(Q0_SPLIT));
  const l0a = Buffer.concat(t0Leaves.slice(0, Q0_SPLIT).map((l) => l.raw));
  const l0b = Buffer.concat(t0Leaves.slice(Q0_SPLIT).map((l) => l.raw));

  const all1 = t1Leaves.map((l) => [l.idx, l.hash]);
  const s1aBytes = shardPrunedMultiproofSafe(TREE1_H, all1, sib1, q1Unique.slice(0, Q1_SPLIT));
  const s1bBytes = shardPrunedMultiproofSafe(TREE1_H, all1, sib1, q1Unique.slice(Q1_SPLIT));
  const l1a = Buffer.concat(t1Leaves.slice(0, Q1_SPLIT).map((l) => l.raw));
  const l1b = Buffer.concat(t1Leaves.slice(Q1_SPLIT).map((l) => l.raw));

  const pad2 = new Uint8Array(Math.max(0, PAD_TARGETS[2] - s0aBytes.length));
  const pad3 = new Uint8Array(Math.max(0, PAD_TARGETS[3] - s0bBytes.length));
  const pad4 = new Uint8Array(Math.max(0, PAD_TARGETS[4] - s1aBytes.length));
  const pad5 = new Uint8Array(Math.max(0, PAD_TARGETS[5] - s1bBytes.length));

  const items = [
    [nfBytes, proofHead, proofTail, shared],
    [BLOB1, aux72],
    [pvpw0, l0a, s0aBytes, pad2],
    [pvpw1, l0b, s0bBytes, pad3],
    [l1a, s1aBytes, pad4],
    [l1b, s1bBytes, pad5],
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
