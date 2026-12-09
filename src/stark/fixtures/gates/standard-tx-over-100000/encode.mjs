// Gate fixture, written by src/stark/fixtures/gates/build.mjs. Not a verifier.
const push = (b) => {
  const n = b.length;
  if (n === 0) return Buffer.from([0x00]);
  if (n === 1 && b[0] >= 1 && b[0] <= 16) return Buffer.from([0x50 + b[0]]);
  if (n === 1 && b[0] === 0x81) return Buffer.from([0x4f]);
  if (n <= 75) return Buffer.concat([Buffer.from([n]), b]);
  if (n <= 255) return Buffer.concat([Buffer.from([0x4c, n]), b]);
  return Buffer.concat([Buffer.from([0x4d, n & 255, n >> 8]), b]);
};
const one = Buffer.concat(Array.from({length: 2}, () => push(Buffer.alloc(4990, 0xaa))));
export function encode() {
  return {txs: [{unlockings: Array.from({length: 11}, () => one)}]};
}
