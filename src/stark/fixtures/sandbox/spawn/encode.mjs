import {spawnSync} from 'node:child_process';
export function encode() {
  spawnSync('true');
  return {txs: [{unlockings: [Uint8Array.of(0x51)]}]};
}
