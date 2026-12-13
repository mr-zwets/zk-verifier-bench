// encode.mjs: witness encoder of the layout experiment (bch-zk-verifiers stark/plonky3-batch/onchain/layout-x:
// genx.mjs, layoutx.mjs witnessesA) behind the stark-plan-v1 entry interface of zk-verifier-bench. It is the
// baseline's encoder (onchain/entry/encode.mjs) with two additions that the layout options need:
//   - the constraint ranges for the partial sums include HEAD's own range (opt.hpart; layout.json allParts). ACC
//     is pushed for the CODE inputs only, as before.
//   - opt.pub: CODE 1 pushes PER (the periodic columns at zeta, layoutx.mjs perBytes) between its blob and ACC.
// The witness of every other input is the baseline's: opt.ptree cuts the path item inside the script, not here.
//
//   encode({proof, publicValues, outputs}) -> {txs: [{unlockings}]}
//
// Pure: the answer depends on the arguments and on files of this directory only.
//   vk.json      verifying-key data of the parameter set (set, shape, constraint DAG)
//   layout.json  the plan the generator built the code for (query ranges, constraint ranges, HEAD's pushes,
//                whether CODE 1 publishes PER and in which order)
//   code/        the two code blobs that the CODE inputs push
//   lib/         byte-identical copies of the model files of bch-zk-verifiers (SOURCE.json lists their hashes)
//
// The encoder never refuses a proof whose containers have the right lengths, and it gives no verdict: every item
// is a value of the proof or a hint computed from the proof's values (TBL, ACC, PER, the query indices, the full
// Merkle paths), also for a proof that the model rejects. The script rejects it.
import {readFileSync} from 'node:fs';
import {vkxA, encodeA} from './lib/plonky3-batch/onchain/modela.mjs';

const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const read = (p) => readFileSync(new URL(p, import.meta.url), 'utf8');
const hex = (p) => Buffer.from(read(p).trim(), 'hex');

const layout = JSON.parse(read('./layout.json'));
const vk = vkxA(JSON.parse(read('./vk.json'), exact));
const blobs = layout.blobs.map((f) => hex('./' + f));
if (layout.txs.length !== 1) throw new Error('encoder: one-transaction plans only');

const M64 = (1n << 64n) - 1n;
const u64s = (xs) => Buffer.concat(xs.map((x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(((x % (1n << 64n)) + (1n << 64n)) & M64); return b; }));

function push(item) {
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
const pushes = (items) => Buffer.concat(items.map(push));

// PER: layoutx.mjs perBytes, the same arithmetic (coefficient form), from the proof's zeta.
function perBytes(enc) {
  const F = vk.F, I = vk.inst[0];
  const per = I.periodic.map(({lm, coef}) => {
    const y = F.pow(enc.c.zeta, 1n << BigInt(I.logN - lm));
    let acc = F.zero(); for (let k = coef.length - 1; k >= 0; k--) acc = F.add(F.mul(acc, y), F.lift(coef[k]));
    return acc;
  });
  const le = (v) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(v); return b; };
  return Buffer.concat(layout.pert ? layout.perOrder.flatMap((k) => [0, 1, 2].map((c) => le(per[k][c]))) : [0, 1, 2].flatMap((c) => layout.perOrder.map((k) => le(per[k][c]))));
}

export function encode({proof, publicValues}) {
  const pis = publicValues.map(BigInt);
  const enc = encodeA(vk, Buffer.from(proof), pis, layout.allParts);
  const nf = u64s(pis.slice(4, 8)), ctx = u64s(pis.slice(8, 12));
  const [tx] = layout.txs;
  const hRaw = layout.hItems.map((k) => (k === 'NF' ? nf : k === 'CTXW' ? ctx : k === 'TBL' ? enc.TBL : enc.PT[k]));
  const items = [
    layout.flat ? [Buffer.concat(hRaw)] : hRaw,
    ...blobs.map((c, j) => [c, ...(layout.pub && j === 0 ? [perBytes(enc)] : []), enc.ACC[j]]),
    ...(layout.mfin ? [] : [[enc.PT.FIN, enc.TBL]]),
    ...tx.qry.map(([lo, hi]) => { const it = []; for (let q = lo; q < hi; q++) if (layout.flat) it.push(Buffer.concat([enc.L[q], enc.PTH[q]])); else it.push(enc.L[q], enc.PTH[q]); return it; }),
  ];
  return {txs: [{unlockings: items.map(pushes)}]};
}
