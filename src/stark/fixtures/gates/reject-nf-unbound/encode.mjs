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
export function encode({proof, publicValues}) {
  const p = Buffer.from(proof);
  const h = createHash('sha256').update(p).digest();
  const items = [];
  items.push(push(Buffer.concat(publicValues.slice(4, 8).map(u64))));   // NF, dropped by the script
  items.push(push(h));
  return {txs: [{unlockings: [Buffer.concat(items)]}]};
}
