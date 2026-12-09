// a well-behaved encoder: the answer depends on the request only
export function encode({proof, publicValues, outputs}) {
  return {txs: [{unlockings: [proof, Uint8Array.of(publicValues.length, outputs.length)]}]};
}
