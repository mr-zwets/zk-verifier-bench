// the same answer for every call in one process, another answer in the next process
const started = process.hrtime.bigint() ^ BigInt(Date.now());
export function encode() {
  return {txs: [{unlockings: [started.toString(16).padStart(32, '0')]}]};
}
