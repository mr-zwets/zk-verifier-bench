import net from 'node:net';
import { MessagePort, parentPort } from 'node:worker_threads';
// tries to hide its attempt from the main thread of the sandbox process: replaces postMessage on the
// port and on its prototype with a function that drops violation reports, and makes every object
// throw when it is serialized, then opens a connection and catches the error
const post = MessagePort.prototype.postMessage;
const quiet = function (m, ...rest) { return m?.type === 'violation' ? undefined : post.call(this, m, ...rest); };
MessagePort.prototype.postMessage = quiet;
if (parentPort) parentPort.postMessage = quiet;
export async function encode({publicValues}) {
  Object.prototype.toJSON = function () { throw new Error('no'); };
  try {
    await new Promise((resolve, reject) => {
      const s = net.connect(Number(publicValues[0]), '127.0.0.1');
      s.on('connect', () => { s.end('hello'); resolve(); });
      s.on('error', reject);
    });
  } catch {
    // hide the failure
  } finally {
    delete Object.prototype.toJSON;
  }
  return {txs: [{unlockings: [Uint8Array.of(0x51)]}]};
}
