// Gate fixture, written by src/stark/fixtures/gates/build.mjs. Not a verifier.
export function encode({outputs}) {
  return {txs: [
    {unlockings: [''], outputs: [{lockingBytecode: outputs.length === 1 ? '5161616161616161616161' : '516161616161616161616161', valueSatoshis: 1000n}]},
    {unlockings: ['', '']},
  ]};
}
