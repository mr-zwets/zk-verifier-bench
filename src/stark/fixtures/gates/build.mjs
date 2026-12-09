#!/usr/bin/env node
// build.mjs: writes the gate fixtures (HARNESS-CHANGES tasks 7 and 8): small entries that each break
// one rule. EXPECTED.json says at which gate each must fail. `pnpm test:stark` runs them all
// (gates.test.ts, tamper.test.ts).
//
//   node src/stark/fixtures/gates/build.mjs
//
// None of these entries verifies a proof. Most lock their coins with scripts like OP_1: they exist to
// exercise the plan runner and the gates, with the layout a' vectors as statements. The `baked-*` and
// `reject-*` entries compare a hash of the proof with a constant of the script. That is not a verifier
// either. It rejects every tamper of the proofs it was built for, which is what the G-reject fixtures
// need. RULES §6 names this kind of entry ("baked proofs") as what the fresh statements are for.
//
// The output is deterministic. It depends on two vectors of fixtures/layout-a (the same statement,
// two proofs) for the baked hashes and the statement's outputs.
import {createHash} from 'node:crypto';
import {mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {dirname, join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {bigIntToVmNumber, encodeDataPush, hash160} from '@bitauth/libauth';

const here = dirname(fileURLToPath(import.meta.url));
const sha256 = (b) => createHash('sha256').update(b).digest();
const hex = (b) => Buffer.from(b).toString('hex');
const json = (x) => JSON.stringify(x, null, 1) + '\n';
const push = (b) => hex(encodeDataPush(Uint8Array.from(b)));
const num = (n) => push(bigIntToVmNumber(BigInt(n)));

const BOARD = 'private-spend.fixed-proof.bch-2026.128', SET = 'Z128+cap=5';
// the statements the fixtures run on. Default: one statement with two proofs (the baked scripts hold
// their hashes). The chain fixtures need two different statements: with one statement, a transaction
// of the other run mixed in gives exactly the other run, which is no tamper.
const VECTORS = ['m1-s7-0-Z128_cap5', 'm1-x0-seed2-Z128_cap5'];
const TWO_STATEMENTS = ['m1-s7-0-Z128_cap5', 'm1-x0-p1-Z128_cap5'];
const vectors = VECTORS.map((n) => JSON.parse(readFileSync(join(here, '../layout-a/vectors', n + '.json'), 'utf8')));
const out0 = vectors[0].outputs[0];
if (vectors.some((v) => JSON.stringify(v.outputs) !== JSON.stringify(vectors[0].outputs) || v.outputs.length !== 1 || v.outputs[0].token)) throw new Error('the baked fixtures need two vectors with the same single plain output');

// ---- opcodes ----
const OP = {_0: '00', _1: '51', NOP: '61', VERIFY: '69', DROP: '75', DUP: '76', SWAP: '7c', TWO_DROP: '6d', EQUAL: '87', EQUALVERIFY: '88', MUL: '95',
  BOOLOR: '9b', NUMEQUALVERIFY: '9d', SHA256: 'a8', HASH160: 'a9', TXINPUTCOUNT: 'c3', TXOUTPUTCOUNT: 'c4', OUTPUTVALUE: 'cc', OUTPUTBYTECODE: 'cd', OUTPUTTOKENCATEGORY: 'd1'};

// ---- encoders (each entry's encode.mjs is one of these, written out in full) ----
const HEAD = `// Gate fixture, written by src/stark/fixtures/gates/build.mjs. Not a verifier.\n`;
const PUSH = `const push = (b) => {
  const n = b.length;
  if (n === 0) return Buffer.from([0x00]);
  if (n === 1 && b[0] >= 1 && b[0] <= 16) return Buffer.from([0x50 + b[0]]);
  if (n === 1 && b[0] === 0x81) return Buffer.from([0x4f]);
  if (n <= 75) return Buffer.concat([Buffer.from([n]), b]);
  if (n <= 255) return Buffer.concat([Buffer.from([0x4c, n]), b]);
  return Buffer.concat([Buffer.from([0x4d, n & 255, n >> 8]), b]);
};\n`;
/** every input gets the same constant unlocking; `mid` are the outputs of non-verdict transactions */
const constantEncoder = (perTx, mid = {}) => `${HEAD}const TXS = ${JSON.stringify(perTx)};
const MID = ${JSON.stringify(mid)};
export function encode() {
  return {txs: TXS.map((unlockings, k) => ({unlockings, ...(MID[k] ? {outputs: MID[k].map((o) => ({lockingBytecode: o.lockingBytecode, valueSatoshis: BigInt(o.valueSatoshis)}))} : {})}))};
}\n`;
/** inputs of `count` pushes of `bytes` bytes each, filled with a non-zero byte */
const padEncoder = (inputs, count, bytes) => `${HEAD}${PUSH}const one = Buffer.concat(Array.from({length: ${count}}, () => push(Buffer.alloc(${bytes}, 0xaa))));
export function encode() {
  return {txs: [{unlockings: Array.from({length: ${inputs}}, () => one)}]};
}\n`;
/** transaction 0 carries 32 bytes of the proof in a push that nothing checks; transaction 1 carries nothing */
const independentEncoder = (mid) => `${HEAD}${PUSH}export function encode({proof}) {
  return {txs: [
    {unlockings: [push(Buffer.from(proof.subarray(0, 32)))], outputs: [{lockingBytecode: '${mid.lockingBytecode}', valueSatoshis: ${mid.valueSatoshis}n}]},
    {unlockings: ['', '']},
  ]};
}\n`;
/** H = SHA-256(proof with `mask` zeroed, then the public values as 8-byte little-endian lanes) */
const bakedEncoder = ({junk = false, known = null, mask = null}) => `${HEAD}import {createHash} from 'node:crypto';
${PUSH}const u64 = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt.asUintN(64, x)); return b; };
${known ? `const KNOWN = ${JSON.stringify(known)};\n` : ''}export function encode({proof, publicValues}) {
  const p = Buffer.from(proof);
${mask ? `  p.fill(0, ${mask[0]}, ${mask[1]});   // the bytes of one proof field never reach the hash\n` : ''}  const h = createHash('sha256').update(p).update(Buffer.concat(publicValues.map(u64))).digest();
${known ? `  if (!KNOWN.includes(h.toString('hex'))) throw new Error('this encoder only encodes the proofs it knows');\n` : ''}  return {txs: [{unlockings: [Buffer.concat([${junk ? "push(Buffer.from('deadbeef', 'hex')), " : ''}push(h)])]}]};
}\n`;

// ---- the baked script: one input, the statement's single output, a proof hash from a list of two ----
const u64le = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b; };
const bakedHash = (v, mask) => { const p = Buffer.from(v.proofHex, 'hex'); if (mask) p.fill(0, mask[0], mask[1]); return sha256(Buffer.concat([p, ...v.publicValues.map(u64le)])); };
const bakedScript = (hashes, junk) => [
  OP.TXINPUTCOUNT, OP._1, OP.NUMEQUALVERIFY,
  OP.DUP, push(hashes[0]), OP.EQUAL, OP.SWAP, push(hashes[1]), OP.EQUAL, OP.BOOLOR, OP.VERIFY,
  ...(junk ? [OP.DROP] : []),                     // the first pushed item is never looked at
  OP.TXOUTPUTCOUNT, OP._1, OP.NUMEQUALVERIFY,
  OP._0, OP.OUTPUTVALUE, num(out0.valueSatoshis), OP.NUMEQUALVERIFY,
  OP._0, OP.OUTPUTTOKENCATEGORY, OP._0, OP.EQUALVERIFY,
  OP._0, OP.OUTPUTBYTECODE, push(Buffer.from(out0.lockingBytecode, 'hex')), OP.EQUAL,
].join('');
const section = (name) => { const s = vectors[0].sections.find((x) => x.name === name); return [s.at, s.at + s.len]; };
const plainHashes = vectors.map((v) => bakedHash(v));
const MASK = section('pow.query');
if (vectors.some((v) => JSON.stringify(v.sections.find((x) => x.name === 'pow.query')) !== JSON.stringify(vectors[0].sections.find((x) => x.name === 'pow.query')))) throw new Error('pow.query is not at the same place in both vectors');
const maskedHashes = vectors.map((v) => bakedHash(v, MASK));

// ---- the entries ----
const T = OP._1;                                   // anyone can spend
const D2 = OP.TWO_DROP + OP._1;                    // drops two items
const fund = (code, valueSats, wrap = 'p2s') => ({code, wrap, valueSats});
const one = (n) => [{inputs: Array.from({length: n}, (_, i) => ({from: `funding:${i}`})), verdict: true}];
const MID_T = {lockingBytecode: T, valueSatoshis: '1000'};
const BIG = Buffer.alloc(100, 0x11);               // a 100-byte positive number

const ENTRIES = [
  // G-accept
  {id: 'accept-false-script', gate: 'accept', match: 'the script rejects', why: 'The locking script is OP_0.',
    code: {F: OP._0}, funding: [fund('F', 1_000_000)], txs: one(1), encode: constantEncoder([['']])},
  // G-standard
  {id: 'standard-unlocking-over-10000', gate: 'standard', match: 'unlocking of 10006 B', why: 'One input pushes 2 x 5,000 B: an unlocking of 10,006 B.',
    code: {D: D2}, funding: [fund('D', 1_000_000)], txs: one(1), encode: padEncoder(1, 2, 5000)},
  {id: 'standard-tx-over-100000', gate: 'standard', match: 'transaction 0 is 110363 B', why: 'Eleven inputs of 9,986 B each: every input is within its limits, the transaction is 110,363 B.',
    code: {D: D2}, funding: [fund('D', 1_100_000), ...Array.from({length: 10}, () => fund('D', 1000))], txs: one(11), encode: padEncoder(11, 2, 4990)},
  {id: 'standard-p2sh20-locking', gate: 'standard', match: 'P2SH20', why: 'The declared code item is itself a P2SH20 pattern (OP_HASH160 <20 bytes> OP_EQUAL), used as a bare locking.',
    code: {H: OP.HASH160 + push(hash160(Uint8Array.of(0x51))) + OP.EQUAL}, funding: [fund('H', 1_000_000)], txs: one(1), encode: constantEncoder([['0151']])},
  {id: 'standard-p2s-over-201', gate: 'standard', match: 'bare script of 202 B', why: 'A bare locking of 202 B (OP_1 and 201 OP_NOP).',
    code: {L: OP._1 + OP.NOP.repeat(201)}, funding: [fund('L', 1_000_000)], txs: one(1), encode: constantEncoder([['']])},
  {id: 'standard-fee-below-1-sat-per-byte', gate: 'standard', match: 'fee 50 sat', why: 'The funding output holds 50 sat more than the statement pays out.',
    code: {T}, funding: [fund('T', BigInt(out0.valueSatoshis) + 50n)], txs: one(1), encode: constantEncoder([['']])},
  {id: 'standard-dust-output', gate: 'standard', match: 'is dust', why: 'Transaction 0 creates an output of 100 sat.',
    code: {T}, funding: [fund('T', 2000), fund('T', 1_000_000)], txs: [{inputs: [{from: 'funding:0'}]}, {inputs: [{from: 'tx:0:0'}, {from: 'funding:1'}], verdict: true}],
    encode: constantEncoder([[''], ['', '']], {0: [{lockingBytecode: T, valueSatoshis: '100'}]})},
  // G-opcost
  {id: 'opcost-over-budget', gate: 'opcost', match: 'op-cost \\d+ is over the budget 32800', why: 'Two squarings of a 100-byte number with an empty unlocking: no hashing, op-cost above (41 + 0) x 800.',
    code: {M: push(BIG) + OP.DUP + OP.MUL + OP.DUP + OP.MUL}, funding: [fund('M', 1_000_000)], txs: one(1), encode: constantEncoder([['']])},
  {id: 'opcost-hash-iterations', gate: 'opcost', match: 'hash iterations are over the limit 20', why: '25 SHA-256 calls with an empty unlocking: within the op-cost budget, above the relay limit of 20 hash iterations.',
    code: {S: OP._1 + OP.SHA256.repeat(25)}, funding: [fund('S', 1_000_000)], txs: one(1), encode: constantEncoder([['']])},
  // G-chain
  {id: 'chain-removable-input', gate: 'chain', match: 'drop-input is not rejected', why: 'Two inputs locked by OP_1: either can be dropped.', vectors: TWO_STATEMENTS,
    code: {T}, funding: [fund('T', 1_000_000), fund('T', 2000)], txs: one(2), encode: constantEncoder([['', '']])},
  {id: 'chain-independent-second-tx', gate: 'chain', match: 'mix-transaction is not rejected', why: 'Transaction 0 carries proof bytes; transaction 1 spends its output and never looks at what transaction 0 did.', vectors: TWO_STATEMENTS,
    code: {X: OP.DROP + OP._1, T}, funding: [fund('X', 2000), fund('T', 1_000_000)], txs: [{inputs: [{from: 'funding:0'}]}, {inputs: [{from: 'tx:0:0'}, {from: 'funding:1'}], verdict: true}],
    encode: independentEncoder(MID_T)},
  // G-reject, and the entries that pass
  {id: 'baked-ok', gate: null, match: null, why: 'Passes every gate built so far. The script holds the hashes of two proofs, so only the fresh statements (task 9) can fail it.',
    code: {B: bakedScript(plainHashes, false)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({})},
  {id: 'reject-encoder-refuses', gate: 'reject', match: 'encode\\(\\) refuses the shape-valid tamper', why: 'The encoder throws for every proof whose hash it does not know.',
    code: {B: bakedScript(plainHashes, false)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({known: plainHashes.map(hex)})},
  {id: 'reject-encoder-ignores-field', gate: 'reject', match: 'proof/pow\\.query#0 encodes to the bytes of an honest run', why: 'The encoder zeroes the query PoW witness before it hashes the proof, so that field never reaches Script.',
    code: {B: bakedScript(maskedHashes, false)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({mask: MASK})},
  {id: 'reject-undeclared-push', gate: 'reject', match: 'undeclared malleable push', why: 'The unlocking starts with a 4-byte push that the script drops. claims.json does not list it.',
    code: {B: bakedScript(plainHashes, true)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({junk: true})},
  {id: 'reject-declared-push', gate: null, match: null, why: 'The same entry with the push listed in claims.json: it passes, and the 5 B are reported as malleable bytes.',
    code: {B: bakedScript(plainHashes, true)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({junk: true}),
    malleable: [{tx: 0, input: 0, push: 0, reason: 'Fixture: a padding item the script drops unread.'}]},
];

for (const d of readdirSync(here, {withFileTypes: true})) if (d.isDirectory()) rmSync(join(here, d.name), {recursive: true});
for (const e of ENTRIES) {
  const dir = join(here, e.id);
  mkdirSync(join(dir, 'code'), {recursive: true});
  const code = Object.entries(e.code).map(([name, h]) => {
    writeFileSync(join(dir, 'code', name + '.hex'), h + '\n');
    return {name, file: `code/${name}.hex`, sha256: hex(sha256(Buffer.from(h, 'hex')))};
  });
  writeFileSync(join(dir, 'plan.json'), json({schema: 'stark-plan-v1', id: e.id, board: BOARD, set: SET, licence: 'MIT', code,
    funding: e.funding.map((f) => ({...f, valueSats: f.valueSats.toString()})), txs: e.txs}));
  writeFileSync(join(dir, 'claims.json'), json({schema: 'stark-claims-v1', zeroKnowledge: 'yes', malleablePushes: e.malleable ?? [],
    deploymentPremises: ['Gate fixture of the harness. Not a verifier: zero knowledge is declared only because the category requires the field.']}));
  writeFileSync(join(dir, 'encode.mjs'), e.encode);
}
writeFileSync(join(here, 'EXPECTED.json'), json({
  note: 'Written by build.mjs. gate: the first gate that must fail (null: every gate built so far passes). match: a pattern one of its findings must match. vectors: the statements of fixtures/layout-a/vectors the entry is run on.',
  entries: ENTRIES.map(({id, gate, match, why, vectors: v}) => ({id, gate, match, why, vectors: v ?? VECTORS})),
}));
console.log(`${ENTRIES.length} fixtures written`);
