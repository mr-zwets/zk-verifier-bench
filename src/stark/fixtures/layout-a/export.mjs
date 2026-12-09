#!/usr/bin/env node
// export.mjs: regenerate the three S7 fixture vectors (stark-vector-v1) from a checkout of bch-zk-verifiers.
// They are statements of three trees of their own, not of the benchmark tree T0. The gate fixtures
// (fixtures/gates) and the generator tests use them. The baseline entry is exported by the verifier
// repo itself (stark/plonky3-batch/onchain/export-entry.mjs) and runs on the statement package.
//
//   node src/stark/fixtures/layout-a/export.mjs <bch-zk-verifiers checkout> <commit label>
//
// The checkout must resolve '@bitauth/libauth' (layoutn.mjs imports it). No VM is run here.
// Nothing in the harness or its tests calls this script; they read the committed output.
import {createHash} from 'node:crypto';
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [, , checkoutArg, commit = 'unknown'] = process.argv;
if (!checkoutArg) { console.error('usage: export.mjs <bch-zk-verifiers checkout> <commit label>'); process.exit(2); }
const here = dirname(fileURLToPath(import.meta.url));
const stark = resolve(checkoutArg, 'stark');
const onchain = join(stark, 'plonky3-batch/onchain');
const imp = (f) => import(pathToFileURL(join(onchain, f)).href);
const {readVector} = await imp('layoutn.mjs');
const sha256 = (b) => createHash('sha256').update(b).digest('hex');
const json = (x) => JSON.stringify(x, null, 1) + '\n';

const VECTORS = [0, 1, 2].map((n) => `m1-s7-${n}-Z128_cap5`);

// unit per section of the p3b-v1 bytes (stark-vector-v1); a siblings section is split into its u16
// count and the digests
const unitOf = (name) => (/^root\.|^fri\.roots$/.test(name) ? 'digest' : /^pow\./.test(name) ? 'pow'
  : /^ood\[|^random_values$|^final_poly$|\.values$/.test(name) ? 'ext' : /\.rows$|\.salts$/.test(name) ? 'lane' : null);
function sections(v) {
  const out = [];
  for (const s of v.sections) {
    if (/\.siblings$/.test(s.name)) {
      out.push({name: s.name + '.count', at: s.at, len: 2, unit: 'count'}, {name: s.name, at: s.at + 2, len: s.len - 2, unit: 'digest'});
    } else {
      const unit = unitOf(s.name);
      if (!unit) throw new Error('no unit for section ' + s.name);
      out.push({name: s.name, at: s.at, len: s.len, unit});
    }
  }
  return out;
}

mkdirSync(join(here, 'vectors'), {recursive: true});

const vectors = VECTORS.map((name, n) => {
  const path = join(stark, 'plonky3-batch/prover/vectors/S7', name + '.json');
  const v = readVector(path);
  const proof = Buffer.from(v.proof_hex, 'hex');
  const vec = {
    schema: 'stark-vector-v1', statement: 'private-spend/M1', set: v.set.name, index: n, format: v.format,
    prover: {crate: 'pq-stark-batch-prover', rev: commit, plonky3: v.plonky3_rev},
    gen: {case: v.case, leaf: v.s4_leaf, wseed: v.s4_wseed, zkSeed: v.seed, profile: 0},
    publicValues: v.public_values.flat().map(String),
    outputs: v.s4_outputs,
    ctx: v.s4_ctx,
    proofHex: v.proof_hex, proofSha256: sha256(proof),
    sections: sections(v),
  };
  writeFileSync(join(here, 'vectors', name + '.json'), json(vec));
  return name;
});
console.log(`wrote ${vectors.join(', ')}`);

writeFileSync(join(here, 'SOURCE.json'), json({
  repo: 'bch-zk-verifiers', commit,
  vectors: VECTORS.map((name) => ({file: `plonky3-batch/prover/vectors/S7/${name}.json`, sha256: sha256(readFileSync(join(stark, 'plonky3-batch/prover/vectors/S7', name + '.json')))})),
}));
