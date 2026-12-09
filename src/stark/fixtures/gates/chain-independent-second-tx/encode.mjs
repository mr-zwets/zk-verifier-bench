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
export function encode({proof}) {
  return {txs: [
    {unlockings: [push(Buffer.from(proof.subarray(0, 32)))], outputs: [{lockingBytecode: '51', valueSatoshis: 1000n}]},
    {unlockings: ['', '']},
  ]};
}
