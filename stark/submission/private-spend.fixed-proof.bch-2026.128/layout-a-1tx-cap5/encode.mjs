// encode.mjs: witness encoder of layout a' (bch-zk-verifiers stark/plonky3-batch/onchain: modela.mjs encodeA,
// layouta.mjs witnessesA and txsA) behind the stark-plan-v1 entry interface of zk-verifier-bench.
//
//   encode({proof, publicValues, outputs}) -> {txs: [{unlockings, outputs?}]}
//
// Pure: the answer depends on the arguments and on files of this directory only.
//   vk.json      verifying-key data of the parameter set (set, shape, constraint DAG)
//   layout.json  the plan the generator built the code for: query ranges per transaction, constraint ranges per
//                CODE input, the order of HEAD's pushes
//   code/        the two code blobs that the CODE inputs push
//   lib/         byte-identical copies of the model files of bch-zk-verifiers (SOURCE.json lists their hashes)
// It uses node:fs and node:crypto and nothing else outside lib/.
//
// The encoder never refuses a proof whose containers have the right lengths, and it gives no verdict: every item
// is a value of the proof or a hint computed from the proof's values (TBL, ACC, the query indices, the full Merkle
// paths), also for a proof that the model rejects. The script rejects it.
import {readFileSync} from 'node:fs';
import {vkxA, encodeA, sha} from './lib/plonky3-batch/onchain/modela.mjs';

// numbers above 2^53 in vk.json (field constants of the constraint DAG) keep their exact text
const exact = (k, x, ctx) => (typeof x === 'number' && !Number.isSafeInteger(x) ? JSON.rawJSON(ctx.source) : x);
const read = (p) => readFileSync(new URL(p, import.meta.url), 'utf8');
const hex = (p) => Buffer.from(read(p).trim(), 'hex');

const layout = JSON.parse(read('./layout.json'));
const vk = vkxA(JSON.parse(read('./vk.json'), exact));
const blobs = layout.blobs.map((f) => hex('./' + f));
const R = hex('./' + layout.locking);
const T = layout.txs.length;
if (T > 2) throw new Error('encoder: plans of one or two transactions only');

const M64 = (1n << 64n) - 1n;
const u64s = (xs) => Buffer.concat(xs.map((x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(((x % (1n << 64n)) + (1n << 64n)) & M64); return b; }));

// minimal data push (the encoding libauth's encodeDataPush produces)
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

const TTAG = Buffer.from('pq-stark-batch/thread');
const threadCommit = (G, k) => Buffer.concat([Buffer.from([k]), sha(TTAG, G, Uint8Array.of(k))]);

export function encode({proof, publicValues}) {
  const pis = publicValues.map(BigInt);
  const enc = encodeA(vk, Buffer.from(proof), pis, layout.parts);
  const nf = u64s(pis.slice(4, 8)), ctx = u64s(pis.slice(8, 12));
  return {txs: layout.txs.map((tx, t) => {
    // per input, bottom push first: HEAD, the CODE inputs, FIN, the QRY inputs of this transaction
    const items = [
      layout.hItems.map((k) => (k === 'NF' ? nf : k === 'CTXW' ? ctx : enc.PT[k])),
      ...blobs.map((c, j) => (t === 0 ? [c, enc.ACC[j]] : [c])),
      [enc.PT.FIN, enc.TBL],
      ...tx.qry.map(([lo, hi]) => { const it = []; for (let q = lo; q < hi; q++) it.push(enc.L[q], enc.PTH[q]); return it; }),
    ];
    const out = {unlockings: items.map(pushes)};
    if (t < T - 1) {
      // the NFT thread of a two-transaction plan: the minting baton back to R, one immutable NFT per later transaction
      const token = (capability, commitment) => ({category: layout.thread.category, capability, commitment});
      out.outputs = [
        {lockingBytecode: R, valueSatoshis: 5000n, token: token('minting', new Uint8Array(0))},
        ...Array.from({length: T - 1}, (_, k) => ({lockingBytecode: R, valueSatoshis: 5000n, token: token('none', threadCommit(enc.G, k + 1))})),
      ];
    }
    return out;
  })};
}
