export function encode() {
  return {txs: [{unlockings: [Uint8Array.from({length: 16}, () => Math.floor(256 * Math.random()))]}]};
}
