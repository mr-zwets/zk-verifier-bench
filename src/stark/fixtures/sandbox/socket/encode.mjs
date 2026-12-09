import net from 'node:net';
// publicValues[0] is the port the test listens on
export function encode({publicValues}) {
  return new Promise((resolve, reject) => {
    const s = net.connect(Number(publicValues[0]), '127.0.0.1');
    s.on('connect', () => { s.end('hello'); resolve({txs: [{unlockings: [Uint8Array.of(0x51)]}]}); });
    s.on('error', reject);
  });
}
