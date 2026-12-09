// Gate fixture, written by src/stark/fixtures/gates/build.mjs. Not a verifier.
import {createHash} from 'node:crypto';
const push = (b) => {
  const n = b.length;
  if (n === 0) return Buffer.from([0x00]);
  if (n === 1 && b[0] >= 1 && b[0] <= 16) return Buffer.from([0x50 + b[0]]);
  if (n === 1 && b[0] === 0x81) return Buffer.from([0x4f]);
  if (n <= 75) return Buffer.concat([Buffer.from([n]), b]);
  if (n <= 255) return Buffer.concat([Buffer.from([0x4c, n]), b]);
  return Buffer.concat([Buffer.from([0x4d, n & 255, n >> 8]), b]);
};
const u64 = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt.asUintN(64, x)); return b; };
const KNOWN = ["2a75285dfe7b8e4ba648d402ae5d3418ab4669e44978fdf6d6224e80663bca35","87d0e5a917ce8cdf4661db176354b578b897e397f2faf879f9967d4af19188fb"];
export function encode({proof, publicValues}) {
  const p = Buffer.from(proof);
  const h = createHash('sha256').update(p).update(Buffer.concat(publicValues.map(u64))).digest();
  if (!KNOWN.includes(h.toString('hex'))) throw new Error('this encoder only encodes the proofs it knows');
  return {txs: [{unlockings: [Buffer.concat([push(h)])]}]};
}
