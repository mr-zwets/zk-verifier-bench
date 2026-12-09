// Gate fixture, written by src/stark/fixtures/gates/build.mjs. Not a verifier.
const TXS = [[""],["",""]];
const MID = {"0":[{"lockingBytecode":"51","valueSatoshis":"100"}]};
export function encode() {
  return {txs: TXS.map((unlockings, k) => ({unlockings, ...(MID[k] ? {outputs: MID[k].map((o) => ({lockingBytecode: o.lockingBytecode, valueSatoshis: BigInt(o.valueSatoshis)}))} : {})}))};
}
