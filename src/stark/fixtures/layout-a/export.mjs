#!/usr/bin/env node
// export.mjs: regenerate the layout a' fixture (entries, vectors, expected figures) from a checkout of
// bch-zk-verifiers. Temporary: HARNESS-CHANGES task 12 replaces it with an exporter in that repo.
//
//   node src/stark/fixtures/layout-a/export.mjs <bch-zk-verifiers checkout> <commit label>
//
// The checkout must resolve '@bitauth/libauth' (the generators import it). Any 3.1.0-next.8 build works:
// the generator uses it for push and number encoding only. No VM is run here.
// Nothing in the harness or its tests calls this script; they read the committed output.
import {createHash} from 'node:crypto';
import {cpSync, mkdirSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join, relative, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const [, , checkoutArg, commit = 'unknown'] = process.argv;
if (!checkoutArg) { console.error('usage: export.mjs <bch-zk-verifiers checkout> <commit label>'); process.exit(2); }
const here = dirname(fileURLToPath(import.meta.url));
const stark = resolve(checkoutArg, 'stark');
const onchain = join(stark, 'plonky3-batch/onchain');
const imp = (f) => import(pathToFileURL(join(onchain, f)).href);
const {readVector} = await imp('layoutn.mjs');
const {vkxA} = await imp('modela.mjs');
const {makePlanA, programA, CATEGORY} = await imp('layouta.mjs');

const sha256 = (b) => createHash('sha256').update(b).digest('hex');
const hex = (b) => Buffer.from(b).toString('hex');
const json = (x) => JSON.stringify(x, null, 1) + '\n';

// transitive relative imports of the encoder model, copied byte-identically under lib/ with the same
// relative layout, so the import statements resolve unchanged
function closure(entry) {
  const seen = new Set(), todo = [entry];
  while (todo.length) {
    const f = todo.pop();
    if (seen.has(f)) continue;
    seen.add(f);
    for (const m of readFileSync(f, 'utf8').matchAll(/from\s+'(\.[^']+)'/g)) todo.push(resolve(dirname(f), m[1]));
  }
  return [...seen].sort();
}
const libFiles = closure(join(onchain, 'modela.mjs'));

const BOARD = 'private-spend.fixed-proof.bch-2026.128';
const VECTORS = [0, 1, 2].map((n) => `m1-s7-${n}-Z128_cap5`);
const PLANS = {
  '1tx': (vk) => [Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i))],
  '2tx': (vk) => { const p = Array.from({length: Math.ceil(vk.Q / 3)}, (_, i) => Math.min(3, vk.Q - 3 * i)); return [p.slice(0, -1), p.slice(-1)]; },
};
// which (vector, plan) pairs become entries: the 1-transaction plan for all three, the 2-transaction
// plan (NFT thread) for the first, as a test of chained transactions
const ENTRIES = [[0, '1tx'], [1, '1tx'], [2, '1tx'], [0, '2tx']];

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

rmSync(join(here, 'entries'), {recursive: true, force: true});
rmSync(join(here, 'vectors'), {recursive: true, force: true});
mkdirSync(join(here, 'vectors'), {recursive: true});

const recorded = JSON.parse(readFileSync(join(onchain, 'results/grade-a.json'), 'utf8'));
const expected = {source: `bch-zk-verifiers ${commit}: stark/plonky3-batch/onchain/results/grade-a.json`,
  note: 'opCost is the recorded "opBchnAdjusted": opCostUnpatched (libauth 3.1.0-next.8 without the OP_DEFINE patch) plus defineBytes (the OP_DEFINE body bytes an input executes).', runs: []};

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
  return {name, v};
});

for (const [n, pname] of ENTRIES) {
  const {name, v} = vectors[n];
  const vk = vkxA(v), pis = v.public_values.flat().map(BigInt);
  const plan = makePlanA(vk, PLANS[pname](vk));
  const pg = programA(vk, pis, plan);
  const id = `layout-a-s7-${n}-${pname}`;
  const dir = join(here, 'entries', id);
  mkdirSync(join(dir, 'code'), {recursive: true});

  const code = [['R', 'code/R.hex', pg.redeem], ...pg.code.map((c, j) => [`blob${j + 1}`, `code/blob${j + 1}.hex`, c])];
  for (const [, file, bytes] of code) writeFileSync(join(dir, file), hex(bytes) + '\n');

  // funding outputs and the transaction graph: the values of layouta.mjs txsA
  const T = plan.txs.length, funding = [], txs = [];
  // libauth's order of a token category (as a transaction id is written); the script pushes the reverse
  const category = plan.thread ? hex(Buffer.from(plan.thread.category).reverse()) : undefined;
  plan.txs.forEach((tx, t) => {
    const final = t === T - 1, count = pg.inCount[t], inputs = [];
    for (let i = 0; i < count; i++) {
      if (T > 1 && final && i === 0) { inputs.push({from: `tx:0:${t}`}); continue; }   // the thread NFT minted by transaction 0
      let valueSats = 2000;
      if (final && i === (T > 1 ? 1 : 0)) valueSats = 1_000_000;
      if (!final && i === 0) valueSats = 200_000;
      const token = T > 1 && t === 0 && i === 0 ? {category, capability: 'minting', commitment: ''} : undefined;
      inputs.push({from: `funding:${funding.length}`});
      funding.push({code: 'R', wrap: 'p2s', valueSats, ...(token ? {token} : {})});
    }
    txs.push({inputs, ...(final ? {verdict: true} : {})});
  });
  writeFileSync(join(dir, 'plan.json'), json({
    schema: 'stark-plan-v1', id, board: BOARD, set: v.set.name, licence: 'MIT',
    code: code.map(([nm, file, bytes]) => ({name: nm, file, sha256: sha256(bytes)})),
    funding, txs,
  }));
  writeFileSync(join(dir, 'claims.json'), json({
    schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: [],
    deploymentPremises: [`ROOT is a constant of the script: this code is for the statement of vector ${name} only (RULES §11.1).`,
      ...(T > 1 ? ['The thread category is a test value, not a genesis outpoint of a real chain.'] : [])],
  }));
  writeFileSync(join(dir, 'layout.json'), json({
    source: `bch-zk-verifiers ${commit}, stark/plonky3-batch/onchain (gena.mjs, layouta.mjs), plan ${pname}, vector ${name}`,
    locking: 'code/R.hex', blobs: pg.code.map((_, j) => `code/blob${j + 1}.hex`),
    nc: plan.nc, parts: plan.parts, txs: plan.txs, hItems: pg.hItems.map(([k]) => k),
    ...(category ? {thread: {category}} : {}),
  }));
  writeFileSync(join(dir, 'vk.json'), JSON.stringify({set: v.set, shape: v.shape, dag: v.dag, preprocessed_commitment: v.preprocessed_commitment}) + '\n');
  cpSync(join(here, 'encoder/encode.mjs'), join(dir, 'encode.mjs'));
  for (const f of libFiles) {
    const to = join(dir, 'lib', relative(stark, f));
    mkdirSync(dirname(to), {recursive: true});
    cpSync(f, to);
  }

  const row = recorded.rows.find((r) => r.vector === name + '.json' && r.plan === pname);
  expected.runs.push({entry: id, vector: name, plan: pname, defineBytes: row.defineBytes,
    txs: row.txsDetail.map((t) => ({bytes: t.bytes, inputs: t.detail.map((d) => ({role: d.role, unlocking: d.unlocking, opCost: d.opBchnAdjusted, opCostUnpatched: d.opCost, budget: d.budget, hashIterations: d.hashIters}))}))});
  console.log(`${id}: R ${pg.redeem.length} B, blobs ${pg.code.map((c) => c.length).join(' + ')} B, ${funding.length} funding outputs, ${txs.length} tx`);
}
writeFileSync(join(here, 'expected.json'), json(expected));
writeFileSync(join(here, 'SOURCE.json'), json({
  repo: 'bch-zk-verifiers', commit, category: hex(CATEGORY),
  lib: libFiles.map((f) => ({file: relative(stark, f), sha256: sha256(readFileSync(f))})),
  vectors: VECTORS.map((name) => ({file: `plonky3-batch/prover/vectors/S7/${name}.json`, sha256: sha256(readFileSync(join(stark, 'plonky3-batch/prover/vectors/S7', name + '.json')))})),
}));
