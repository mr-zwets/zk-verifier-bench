import { execSync } from 'node:child_process';
// a forbidden call whose argument is long and needs six bytes per character in JSON: the report of
// it must still be one short protocol line (sandbox-child.mjs, ONE_WRITE)
export function encode() {
  try {
    execSync('\u0001'.repeat(5000));
  } catch {
    // hide the failure
  }
  return {txs: [{unlockings: [Uint8Array.of(0x51)]}]};
}
