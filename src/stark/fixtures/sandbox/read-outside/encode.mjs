import {readFileSync} from 'node:fs';
export function encode() {
  readFileSync('/etc/hostname');
  return {txs: [{unlockings: [Uint8Array.of(0x51)]}]};
}
