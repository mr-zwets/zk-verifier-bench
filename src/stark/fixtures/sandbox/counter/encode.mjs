let calls = 0;
export function encode() {
  calls += 1;
  return {txs: [{unlockings: [Uint8Array.of(calls > 1 ? 0x52 : 0x51)]}]};
}
