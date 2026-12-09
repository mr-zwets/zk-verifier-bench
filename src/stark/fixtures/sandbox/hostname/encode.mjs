import os from 'node:os';
// puts the host name into its error message (error messages reach fail.json)
export function encode() {
  throw new Error('host ' + os.hostname());
}
