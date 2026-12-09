import { existsSync } from 'node:fs';
import { compileFile } from 'cashc';
// Local verifier-repo checkout: bch-zk-verifiers once the folder is renamed, groth16_cashscript before that. G16 overrides.
const R='/home/mrzwets/BCH-projects/verifier.cash/';
const G=(process.env.G16 ?? [R+'bch-zk-verifiers', R+'groth16_cashscript'].find((d) => existsSync(d)) ?? R+'bch-zk-verifiers')+'/singleton/bls12-381/';
for (const o of [{ optimizeFor: 'size', rescheduleStacks: true },{ optimizeFor: 'size', disableDefSinking: true }]) {
const a = compileFile(G+'groth16.cash', o);
const d=a.debug;
console.log(JSON.stringify(d.inlineRanges)?.slice(0,1500));
console.log(d.functions.map(f=>`${f.id}:${f.name}:${f.bytecode?.length/2}`).join(' '));
}
