// every answer is 3.5 MB of hex: under the limit of one line, over the limit of all output when there are several
export function encode() {
  return { txs: [{ unlockings: ['ab'.repeat(1_750_000)] }] };
}
