// Gate fixture, written by src/stark/fixtures/gates/build.mjs. Not a verifier.
const TXS = [["0151"]];
const MID = {};
export function encode() {
  return {txs: TXS.map((unlockings, k) => ({unlockings, ...(MID[k] ? {outputs: MID[k].map((o) => ({lockingBytecode: o.lockingBytecode, valueSatoshis: BigInt(o.valueSatoshis)}))} : {})}))};
}
