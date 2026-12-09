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
// two proofs) for the baked hashes and the statement's outputs. One entry,
// `reject-defective-proof-accepted`, is built for public statement 00 of the statement package (set
// Z128+cap=5) and one of its defective proofs: run `pnpm stark:vectors` first when the package changes.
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
// public statement 00 of the package and its defective proofs (RULES §6): a true statement, proofs
// that the reference verifier rejects for one reason each
const PKG_SET = 'Z128+cap=5';
const pkgDir = join(here, '../../../../stark/statements/private-spend/vectors', PKG_SET);
const pkg0 = JSON.parse(readFileSync(join(pkgDir, '00.json'), 'utf8'));
const pkgDefects = JSON.parse(readFileSync(join(pkgDir, 'defects.json'), 'utf8'));
const WEAK = 'pow-query';
const weakProof = pkgDefects.defects.find((d) => d.kind === WEAK);
if (pkg0.outputs.length !== 1 || pkg0.outputs[0].token || pkgDefects.honestProofSha256 !== pkg0.proofSha256 || !weakProof) throw new Error('the defect fixture needs public statement 00 with one plain output and its defects file');
if (vectors.some((v) => JSON.stringify(v.outputs) !== JSON.stringify(vectors[0].outputs) || v.outputs.length !== 1 || v.outputs[0].token)) throw new Error('the baked fixtures need two vectors with the same single plain output');

// ---- opcodes ----
const OP = {_0: '00', _1: '51', _2: '52', NOP: '61', NOTIF: '64', BEGIN: '65', UNTIL: '66', ENDIF: '68', VERIFY: '69', DROP: '75', DUP: '76', SWAP: '7c', TWO_DROP: '6d', SPLIT: '7f', XOR: '86', EQUAL: '87', EQUALVERIFY: '88', MUL: '95',
  BOOLOR: '9b', NUMEQUAL: '9c', NUMEQUALVERIFY: '9d', SHA256: 'a8', HASH160: 'a9', INPUTINDEX: 'c0', TXINPUTCOUNT: 'c3', TXOUTPUTCOUNT: 'c4', OUTPUTVALUE: 'cc', OUTPUTBYTECODE: 'cd', OUTPUTTOKENCATEGORY: 'd1'};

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

/**
 * Honest encoders whose script checks only part of what they push (the G-reject fixtures judged by
 * Script). H = SHA-256(proof[0, cut) ‖ public values, unless pv is false). Before H: with `nf`, a push
 * of the four NF lanes; with `cut`, a push of SHA-256(proof[cut, end)). The script drops that push.
 */
const partEncoder = ({cut = null, nf = false, pv = true}) => `${HEAD}import {createHash} from 'node:crypto';
${PUSH}const u64 = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt.asUintN(64, x)); return b; };
export function encode({proof, publicValues}) {
  const p = Buffer.from(proof);
  const h = createHash('sha256').update(${cut === null ? 'p' : `p.subarray(0, ${cut})`})${pv ? '.update(Buffer.concat(publicValues.map(u64)))' : ''}.digest();
  const items = [];
${nf ? '  items.push(push(Buffer.concat(publicValues.slice(4, 8).map(u64))));   // NF, dropped by the script\n' : ''}${cut !== null ? `  items.push(push(createHash('sha256').update(p.subarray(${cut})).digest()));   // the rest of the proof, dropped by the script\n` : ''}  items.push(push(h));
  return {txs: [{unlockings: [Buffer.concat(items)]}]};
}\n`;
/** two pushes of 32 bytes: H = SHA-256(proof ‖ public values) and SHA-256(H). The script checks their XOR only. */
const xorEncoder = `${HEAD}import {createHash} from 'node:crypto';
${PUSH}const u64 = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt.asUintN(64, x)); return b; };
export function encode({proof, publicValues}) {
  const h = createHash('sha256').update(Buffer.from(proof)).update(Buffer.concat(publicValues.map(u64))).digest();
  return {txs: [{unlockings: [Buffer.concat([push(h), push(createHash('sha256').update(h).digest())])]}]};
}\n`;
/** the proof hash H, then a push of the number 1: the script loops without end unless that number is 1 */
const countEncoder = `${HEAD}import {createHash} from 'node:crypto';
${PUSH}const u64 = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt.asUintN(64, x)); return b; };
export function encode({proof, publicValues}) {
  const h = createHash('sha256').update(Buffer.from(proof)).update(Buffer.concat(publicValues.map(u64))).digest();
  return {txs: [{unlockings: [Buffer.concat([push(h), push(Buffer.from([1]))])]}]};
}\n`;
/** one input whose unlocking is an 8-byte digest of the proof that the script drops: it differs between runs */
const digestEncoder = `${HEAD}import {createHash} from 'node:crypto';
${PUSH}export function encode({proof}) {
  return {txs: [{unlockings: [push(createHash('sha256').update(proof).digest().subarray(0, 8))]}]};
}\n`;
/** transaction 0 creates one output whose locking depends on the statement (one output or more) */
const shapeEncoder = `${HEAD}export function encode({outputs}) {
  return {txs: [
    {unlockings: [''], outputs: [{lockingBytecode: outputs.length === 1 ? '${'51' + '61'.repeat(10)}' : '${'51' + '61'.repeat(11)}', valueSatoshis: 1000n}]},
    {unlockings: ['', '']},
  ]};
}\n`;

// ---- the baked script: one input, the statement's single output, a proof hash from a list of two ----
const u64le = (x) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(x)); return b; };
const bakedHash = (v, mask) => { const p = Buffer.from(v.proofHex, 'hex'); if (mask) p.fill(0, mask[0], mask[1]); return sha256(Buffer.concat([p, ...v.publicValues.map(u64le)])); };
const bakedScript = (hashes, junk, outputs = true, pre = [], out = out0) => [
  OP.TXINPUTCOUNT, OP._1, OP.NUMEQUALVERIFY,
  ...pre,                                         // what is done with the pushed item(s) before the comparison
  OP.DUP, push(hashes[0]), OP.EQUAL, OP.SWAP, push(hashes[1]), OP.EQUAL, OP.BOOLOR, ...(outputs ? [OP.VERIFY] : []),
  ...(junk ? [OP.DROP] : []),                     // the first pushed item is never looked at
  ...(outputs ? bakedOutputs(out) : []),
].join('');
const bakedOutputs = (out) => [
  OP.TXOUTPUTCOUNT, OP._1, OP.NUMEQUALVERIFY,
  OP._0, OP.OUTPUTVALUE, num(out.valueSatoshis), OP.NUMEQUALVERIFY,
  OP._0, OP.OUTPUTTOKENCATEGORY, OP._0, OP.EQUALVERIFY,
  OP._0, OP.OUTPUTBYTECODE, push(Buffer.from(out.lockingBytecode, 'hex')), OP.EQUAL,
];
// the honest proof of public statement 00 and ONE of its defective proofs: a script that accepts both
// stands for a verifier without the check that rejects that defective proof
const defectHashes = [bakedHash(pkg0), bakedHash({proofHex: weakProof.proofHex, publicValues: pkgDefects.publicValues})];
const section = (name) => { const s = vectors[0].sections.find((x) => x.name === name); return [s.at, s.at + s.len]; };
const plainHashes = vectors.map((v) => bakedHash(v));
const MASK = section('pow.query');
if (vectors.some((v) => JSON.stringify(v.sections.find((x) => x.name === 'pow.query')) !== JSON.stringify(vectors[0].sections.find((x) => x.name === 'pow.query')))) throw new Error('pow.query is not at the same place in both vectors');
const maskedHashes = vectors.map((v) => bakedHash(v, MASK));
const CUT = section('input.random.siblings')[0];
if (vectors.some((v) => v.sections.find((x) => x.name === 'input.random.siblings').at !== CUT)) throw new Error('input.random.siblings is not at the same place in both vectors');
const headHashes = vectors.map((v) => sha256(Buffer.concat([Buffer.from(v.proofHex, 'hex').subarray(0, CUT), ...v.publicValues.map(u64le)])));
const proofOnlyHashes = vectors.map((v) => sha256(Buffer.from(v.proofHex, 'hex')));
const xorHashes = plainHashes.map((h) => { const g = sha256(h); return Buffer.from(h.map((b, i) => b ^ g[i])); });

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
  {id: 'chain-input-can-be-added', gate: 'chain', match: 'add-input is not rejected', why: 'One input locked by OP_1: the script does not fix the number of inputs, so a coin can be added.', vectors: TWO_STATEMENTS,
    code: {T}, funding: [fund('T', 1_000_000)], txs: one(1), encode: constantEncoder([['']])},
  {id: 'chain-inputs-can-be-swapped', gate: 'chain', match: 'swap-inputs is not rejected', why: 'Two coins with different scripts that each require exactly two inputs (drop and add are rejected) but not their own position.', vectors: TWO_STATEMENTS,
    code: {A: OP.TXINPUTCOUNT + '52' + '9c', B: OP.TXINPUTCOUNT + '52' + OP.NUMEQUALVERIFY + OP._1}, funding: [fund('A', 1_000_000), fund('B', 2000)], txs: one(2), encode: constantEncoder([['', '']])},
  {id: 'chain-foreign-coin-accepted', gate: 'chain', match: 'foreign-coin is not rejected', why: 'Two coins that each require exactly two inputs and their own position (drop, add and swap are rejected) but not the locking of the other input: a coin of the harness is accepted in the other place.', vectors: TWO_STATEMENTS,
    code: {A: OP.TXINPUTCOUNT + OP._2 + OP.NUMEQUALVERIFY + OP.INPUTINDEX + OP._0 + OP.NUMEQUAL, B: OP.TXINPUTCOUNT + OP._2 + OP.NUMEQUALVERIFY + OP.INPUTINDEX + OP._1 + OP.NUMEQUAL}, funding: [fund('A', 1_000_000), fund('B', 2000)], txs: one(2), encode: constantEncoder([['', '']])},
  {id: 'chain-unlocking-from-another-run', gate: 'chain', match: 'mix-unlocking is not rejected', why: 'One input whose unlocking is a digest of the proof that the script drops; the script fixes the input count, so only the unlocking of another run is accepted in its place.', vectors: TWO_STATEMENTS,
    code: {U: OP.DROP + OP.TXINPUTCOUNT + OP._1 + '9c'}, funding: [fund('U', 1_000_000)], txs: one(1), encode: digestEncoder},
  {id: 'chain-output-shape-differs', gate: 'chain', match: 'only token commitments and values may differ between runs', why: 'Transaction 0 creates an output locked by OP_1 and 10 OP_NOP for a statement with one output and by OP_1 and 11 OP_NOP for one with two (RULES §3: only token commitments and values may differ between runs).', vectors: TWO_STATEMENTS,
    code: {T, L: OP._1 + OP.NOP.repeat(10), M: OP._1 + OP.NOP.repeat(11)}, funding: [fund('T', 2000), fund('T', 1_000_000)], txs: [{inputs: [{from: 'funding:0'}]}, {inputs: [{from: 'tx:0:0'}, {from: 'funding:1'}], verdict: true}],
    encode: shapeEncoder},
  {id: 'standard-unlocking-not-push-only', gate: 'standard', match: 'is not push-only', why: 'The unlocking is OP_1 OP_DROP: not push-only.',
    code: {T}, funding: [fund('T', 1_000_000)], txs: one(1), encode: constantEncoder([['5175']])},
  {id: 'standard-dust-funding', gate: 'standard', match: 'spends funding:0: 100 sat is dust', why: 'A funding output of 100 sat: the funding transaction is the harness\'s, so G-standard checks its outputs for dust.',
    code: {T}, funding: [fund('T', 100), fund('T', 1_000_000)], txs: one(2), encode: constantEncoder([['', '']])},
  // G-reject judged by Script: the encoder is honest, the script leaves a value unchecked
  {id: 'reject-outputs-unbound', gate: 'reject', match: 'tamper r\\d+/outputs/\\S+ is accepted by every transaction', why: 'The baked script without the output checks: a changed verdict output is accepted.',
    code: {B: bakedScript(plainHashes, false, false)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({})},
  {id: 'reject-nf-unbound', gate: 'reject', match: 'tamper r\\d+/statement/nf#\\d+ is accepted by every transaction', why: 'The encoder pushes NF and a hash of the proof alone; the script checks the hash and drops NF, so a changed NF is accepted.',
    code: {B: bakedScript(proofOnlyHashes, true)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: partEncoder({nf: true, pv: false}),
    malleable: [{tx: 0, input: 0, push: 0, reason: 'Fixture: NF, which the script drops. Listed so that the statement-level finding is the one that fails the gate.'}]},
  {id: 'reject-proof-tail-unchecked', gate: 'reject', match: 'tamper r\\d+/proof/\\S+ is accepted by every transaction', why: 'The encoder pushes a hash of the proof up to input.random.siblings (with the public values) and a hash of the rest; the script checks the first and drops the second, so a changed value after that point is accepted.',
    code: {B: bakedScript(headHashes, true)}, funding: [fund('B', 1_000_000)], txs: one(1), encode: partEncoder({cut: CUT}),
    malleable: [{tx: 0, input: 0, push: 0, reason: 'Fixture: the hash of the proof tail, which the script drops. Listed so that the proof-level finding is the one that fails the gate.'}]},
  {id: 'reject-push-length-unchecked', gate: 'reject', match: 'undeclared malleable push: 0 bit flip\\(s\\) and \\d+ length change\\(s\\)', why: 'The baked script takes the first 32 bytes of the pushed hash and drops the rest without a size check: the item one byte longer is accepted, every bit flip is rejected.',
    code: {B: bakedScript(plainHashes, false, true, [push([32]), OP.SPLIT, OP.DROP])}, funding: [fund('B', 1_000_000)], txs: one(1), encode: bakedEncoder({})},
  {id: 'reject-pushes-can-be-swapped', gate: 'reject', match: 'tamper r\\d+/swap/\\S+ is accepted by every transaction', why: 'The encoder pushes the proof hash H and SHA-256(H); the script checks only their XOR, so every bit flip and length change is rejected and the two items exchanged are accepted.',
    code: {B: bakedScript(xorHashes, false, true, [OP.XOR])}, funding: [fund('B', 1_000_000)], txs: one(1), encode: xorEncoder},
  {id: 'reject-only-a-limit-stops-it', gate: 'reject', match: 'is not rejected by a check: transaction 0 input 0 reached a limit of the limit-free VM', why: 'The baked script with one more pushed number: unless it is 1 the script loops without end. A changed number is stopped by the limit-free VM at 100 times the regime\'s op-cost, not rejected by a check.',
    code: {B: bakedScript(plainHashes, false, true, [OP.DUP, OP._1, OP.NUMEQUAL, OP.NOTIF, OP.BEGIN, OP._0, OP.UNTIL, OP.ENDIF, OP.DROP])}, funding: [fund('B', 1_000_000)], txs: one(1), encode: countEncoder},
  {id: 'reject-defective-proof-accepted', gate: 'reject', match: `the defective proof defect/public/00/${WEAK} is accepted by every transaction`, package: PKG_SET,
    why: `The baked script for public statement 00 of the package, which also lists the hash of the defective proof "${WEAK}" of that statement (a true statement; the PoW witness is not ground). Every blind tamper is rejected, the defective proof is accepted: what a verifier without that PoW check does.`,
    code: {B: bakedScript(defectHashes, false, true, [], pkg0.outputs[0])}, funding: [fund('B', BigInt(pkg0.outputs[0].valueSatoshis) + 100_000n)], txs: one(1), encode: bakedEncoder({})},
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
  note: 'Written by build.mjs. gate: the first gate that must fail (null: every gate built so far passes). match: a pattern one of its findings must match. vectors: the statements of fixtures/layout-a/vectors the entry is run on. package: the entry runs on public statement 00 of that set of the statement package instead, with the defective proofs of that statement.',
  entries: ENTRIES.map(({id, gate, match, why, vectors: v, package: p}) => ({id, gate, match, why, vectors: p ? [] : (v ?? VECTORS), ...(p ? {package: p} : {})})),
}));
console.log(`${ENTRIES.length} fixtures written`);
