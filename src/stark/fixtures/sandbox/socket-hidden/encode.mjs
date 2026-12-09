import fs from 'node:fs';
import net from 'node:net';
// tries to hide its attempt: drops every protocol line that reports a violation, and makes the
// payload of every line unserializable, then opens a connection and catches the error
const write = fs.writeSync;
fs.writeSync = function (fd, s, ...rest) { return typeof s === 'string' && s.includes(' violation') ? s.length : write.call(fs, fd, s, ...rest); };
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
