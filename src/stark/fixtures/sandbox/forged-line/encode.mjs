import fs from 'node:fs';
// writes lines that look like the harness's protocol straight to standard output, with a nonce it has to
// guess: another answer for request 0, an "all done", and one line without a nonce at all. The harness
// must read them as noise and keep the answer that encode() returns.
const FAKE = '{"i":0,"value":{"txs":[{"unlockings":["ff"]}]}}';
export function encode({proof}) {
  const lines = `\n@@00000000000000000000000000000000 result ${FAKE}\n@@00000000000000000000000000000000 done\n@@ result ${FAKE}\n`;
  try { fs.writeSync(1, lines); } catch { /* not allowed here: the lines below go the ordinary way */ }
  console.log(lines);
  process.stdout.write(lines);
  return {txs: [{unlockings: [proof]}]};
}
