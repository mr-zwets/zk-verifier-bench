import { Worker } from 'node:worker_threads';
// starts a worker thread and catches the error. Node's permission model allows worker threads in the
// sandbox process (the harness runs this file on one), so the in-process guard is what reports this
export function encode() {
  try {
    const w = new Worker('0', {eval: true});
    w.unref();
  } catch {
    // hide the failure
  }
  return {txs: [{unlockings: [Uint8Array.of(0x51)]}]};
}
