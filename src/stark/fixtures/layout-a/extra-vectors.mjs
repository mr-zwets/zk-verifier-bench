#!/usr/bin/env node
// extra-vectors.mjs: more statements for the tree of S7 vector 0 (the same ROOT), made with the release
// prover of bch-zk-verifiers. Fixture data for the gate fixtures and the generator tests. The scorer
// uses the statement package (stark/statements/private-spend), not these.
//
//   node src/stark/fixtures/layout-a/extra-vectors.mjs <prover binary> <commit label>
//
// The gates and the tamper generator (tasks 7 and 8) need what the three committed S7 vectors do not
// give: two runs of one entry (mixing, "proof A with statement B"), the four output profiles of RULES
// §2.1, and a valid proof under another parameter set. The prover's `m1@LEAF@WSEED@CTX` case gives a new
// ROOT for every (LEAF, WSEED), so every statement here keeps leaf 0 and witness seed 4000 and changes
// the outputs (CTX) or the ZK seed only. NF is therefore the same in all of them.
//
// The prover is deterministic: seed 400 with profile 0 reproduces the committed S7 vector 0 byte for
// byte, and the script refuses to write anything if it does not. Nothing in the harness or its tests
// calls this script; they read the committed output.
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';

const [, , bin, commit = 'unknown'] = process.argv;
if (!bin) { console.error('usage: extra-vectors.mjs <prover binary> <commit label>'); process.exit(2); }
const here = dirname(fileURLToPath(import.meta.url));
const sha256 = (b) => createHash('sha256').update(b).digest();
const json = (x) => JSON.stringify(x, null, 1) + '\n';
const LEAF = 0, WSEED = 4000;

// ---- outputs (JSON form of stark-vector-v1) and their CTX hash (prover/FORMAT.md, "CTX serialization") ----
const p2pkh = (label) => '76a914' + sha256(label).subarray(0, 20).toString('hex') + '88ac';
const p2sh32 = (label) => 'aa20' + sha256(label).toString('hex') + '87';
// a test category: no outpoint of any chain. Hex in the order a transaction id is written.
const CATEGORY = sha256('verifier.cash stark harness: statement token v1').toString('hex');
const base = JSON.parse(readFileSync(join(here, 'vectors/m1-s7-0-Z128_cap5.json'), 'utf8'));
const PROFILES = {
  0: base.outputs,
  1: [{lockingBytecode: p2pkh('stark fixture p1 a'), valueSatoshis: '600000'}, {lockingBytecode: p2pkh('stark fixture p1 b'), valueSatoshis: '300000'}],
  2: [{lockingBytecode: p2pkh('stark fixture p2 a'), valueSatoshis: '800000'}, {lockingBytecode: p2sh32('stark fixture p2 b'), valueSatoshis: '100000'}],
  3: [{lockingBytecode: p2pkh('stark fixture p3 a'), valueSatoshis: '899000'},
    {lockingBytecode: p2pkh('stark fixture p3 b'), valueSatoshis: '1000', token: {category: CATEGORY, capability: 'none', commitment: '0badc0de', amount: '1000'}}],
};
const le = (v, n) => { const b = Buffer.alloc(n); let x = BigInt(v); for (let i = 0; i < n; i++) { b[i] = Number(x & 0xffn); x >>= 8n; } return b; };
function ctxHex(outputs) {
  const parts = [le(outputs.length, 4)];
  for (const o of outputs) {
    const t = o.token;
    const cat = t ? Buffer.concat([Buffer.from(t.category, 'hex').reverse(), Buffer.from(t.capability === 'minting' ? [2] : t.capability === 'mutable' ? [1] : [])]) : Buffer.alloc(0);
    const com = Buffer.from(t?.capability !== undefined ? (t.commitment ?? '') : '', 'hex');
    const lb = Buffer.from(o.lockingBytecode, 'hex');
    parts.push(le(o.valueSatoshis, 8), le(cat.length, 1), cat, le(com.length, 2), com, le(t?.amount ?? 0, 8), le(lb.length, 4), lb);
  }
  return sha256(Buffer.concat(parts)).toString('hex');
}

// unit per section of the p3b-v1 bytes: the same assignment as export.mjs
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

const tmp = mkdtempSync(join(tmpdir(), 'stark-extra-'));
function prove(set, zkSeed, profile) {
  const outputs = PROFILES[profile], ctx = ctxHex(outputs);
  const file = join(tmp, 'v.json');
  const kase = `m1@${LEAF}@${WSEED}@${ctx}`;
  execFileSync('nice', [bin, 'prove', '--case', kase, '--set', set, '--seed', String(zkSeed), '--out', file], {env: {...process.env, RAYON_NUM_THREADS: '4'}, stdio: ['ignore', 'ignore', 'inherit']});
  const v = JSON.parse(readFileSync(file, 'utf8'));   // the fields read here hold no integer above 2^53
  if (v.rust_verify !== 'accepted' || v.decode_encode_identity !== true) throw new Error(`${kase}: the prover's own check failed`);
  return {v, kase, outputs, ctx, profile, zkSeed};
}
function vector(name, index, {v, kase, outputs, ctx, profile, zkSeed}) {
  const proof = Buffer.from(v.proof_hex, 'hex');
  return {name, vec: {
    schema: 'stark-vector-v1', statement: 'private-spend/M1', set: v.set.name, index, format: v.format,
    prover: {crate: 'pq-stark-batch-prover', rev: commit, plonky3: v.plonky3_rev},
    gen: {case: kase, leaf: LEAF, wseed: WSEED, zkSeed, profile},
    publicValues: v.public_values.flat().map(String),
    outputs, ctx,
    proofHex: v.proof_hex, proofSha256: sha256(proof).toString('hex'),
    sections: sections(v),
  }};
}

try {
  // the committed vector must come out again, or this binary is not the pinned prover
  const again = prove('Z128+cap=5', 400, 0);
  if (again.v.proof_hex !== base.proofHex) throw new Error('this prover does not reproduce S7 vector 0: wrong binary or a non-deterministic build');

  const made = [
    vector('m1-x0-seed2-Z128_cap5', 3, prove('Z128+cap=5', 70, 0)),    // the same statement, other ZK randomness
    vector('m1-x0-p1-Z128_cap5', 4, prove('Z128+cap=5', 411, 1)),      // two payments
    vector('m1-x0-p2-Z128_cap5', 5, prove('Z128+cap=5', 412, 2)),      // payment + P2SH32
    vector('m1-x0-p3-Z128_cap5', 6, prove('Z128+cap=5', 413, 3)),      // payment + token output
    vector('m1-x0-cap0-Z128_cap0', 7, prove('Z128+cap=0', 400, 0)),    // the same statement under another set
  ];
  for (const {name, vec} of made) {
    writeFileSync(join(here, 'vectors', name + '.json'), json(vec));
    console.log(`${name}: ${vec.set}, profile ${vec.gen.profile}, zk seed ${vec.gen.zkSeed}, ${vec.proofHex.length / 2} B`);
  }
  writeFileSync(join(here, 'SOURCE-extra.json'), json({
    repo: 'bch-zk-verifiers', commit, proverBinarySha256: sha256(readFileSync(bin)).toString('hex'),
    reproduces: 'vectors/m1-s7-0-Z128_cap5.json (proof bytes identical, RAYON_NUM_THREADS=4)',
    tokenCategory: CATEGORY,
    vectors: made.map(({name, vec}) => ({file: `vectors/${name}.json`, case: vec.gen.case, set: vec.set, zkSeed: vec.gen.zkSeed, profile: vec.gen.profile, proofBytes: vec.proofHex.length / 2, proofSha256: vec.proofSha256})),
  }));
} finally {
  rmSync(tmp, {recursive: true, force: true});
}
