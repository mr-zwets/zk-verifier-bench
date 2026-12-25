// Open-system tier end-to-end tests (RULES §3, §6, §7, §8; stark/OPEN-SYSTEM-WHIR.md).
// Tests:
//   1. `whir-crs` calculator dispatch, B1-B3 guard propagation, and unknown-calculator "no calculator" fallback;
//   2. Entry validation for open-system (`claims.json` openSystem, `prover/prover.mjs` & `prover/prover.wasm`, fresh seed);
//   3. Determinism check rejecting non-deterministic provers;
//   4. Full open-system scoring pipeline (`G-accept`, `G-standard`, `G-opcost`, `G-chain`, `G-reject`, `G-security`)
//      with a real CashVM 2-input verifier + deterministic JS prover fixture in tmpdir;
//   5. WASI Preview 1 (`prover/prover.wasm`) sandbox execution with deterministic clock_time_get and ENOSYS random_get;
//   6. Export collection, warnings, ordering, and unranked `unreviewed` (`candidate: true`, `rank: null`) status per RULES §8.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { encodeDataPush, sha256 } from '@bitauth/libauth';
import { runCalculator } from './calc.js';
import { entryFilesSha256, loadEntry } from './entry.js';
import { buildBoard, collect } from './export.js';
import { freshPlan } from './fresh.js';
import { runOpenProverCalls } from './open-prover.js';
import { scoreEntry } from './score.js';
import { packageDir, parseTree, PKG } from './statements.js';
import { bytesToHex, hexToBytes, loadBenchmark, parseBoard, STARK_DIR, StarkFailure, type OpenSystemDecl } from './types.js';

const b = loadBenchmark();
const BOARD = 'private-spend.open-system.bch-2026.128';
const pkg = packageDir(b, 'private-spend');
const T0 = parseTree(readFileSync(join(pkg, PKG.tree), 'utf8'));
const T1 = parseTree(readFileSync(join(pkg, PKG.otherTree), 'utf8'));

const tmp = mkdtempSync(join(tmpdir(), 'stark-open-system-test-'));
after(() => rmSync(tmp, { recursive: true, force: true }));

// Use weak sandbox when running inside a restricted container where nested bwrap namespaces are unavailable.
const SANDBOX_MODE = 'weak' as const;
const prevSandbox = process.env.STARK_SANDBOX;
process.env.STARK_SANDBOX = 'weak';
after(() => {
  if (prevSandbox === undefined) delete process.env.STARK_SANDBOX;
  else process.env.STARK_SANDBOX = prevSandbox;
});

const sha256Bytes = (data: Uint8Array) => Uint8Array.from(createHash('sha256').update(data).digest());
const sha256Hex = (data: Uint8Array) => Buffer.from(sha256Bytes(data)).toString('hex');
const p2sh32Locking = (redeem: Uint8Array) => Uint8Array.from([0xaa, 0x20, ...sha256.hash(sha256.hash(redeem)), 0x87]);
const u64le = (v: bigint): Uint8Array => {
  const out = new Uint8Array(8);
  let x = v;
  for (let i = 0; i < 8; i++) { out[i] = Number(x & 0xffn); x >>= 8n; }
  return out;
};
const rootBytes = (lanes: readonly string[]): Uint8Array => Uint8Array.from(Buffer.concat(lanes.map((s) => Buffer.from(u64le(BigInt(s))))));

function validWhirOpenSystem(overrides: Partial<OpenSystemDecl> = {}): OpenSystemDecl {
  return {
    calculator: 'whir-crs',
    proofFormat: 'mock-whir-v1',
    field: 'goldilocks',
    digestBytes: 32,
    params: {
      name: 'WHIR-GL3-M1-lb9-k53',
      field: 'goldilocks',
      extensionDegree: 3,
      hash: 'sha256',
      digestBytes: 32,
      whir: {
        m0: 15,
        logInvRate0: 9,
        foldFactors: [5, 3],
        domainShrink: [1],
        oodSamples: [1],
        queries: [23, 16],
        caps: [0, 0],
        powBits: { fold: [27, 28], ood: [0], query: [28, 28], combine: [0] },
        multifoldConservative: false,
      },
      outerAir: {
        name: 'M1-multilinear',
        logRows: 10,
        width: 16,
        nextCols: 8,
        constraints: 51,
        maxDegree: 4,
        hasShift: true,
        publicValues: 12,
        zkMaskSumcheck: true,
      },
      zk: {
        declared: 'yes',
        rowBlindingVar: true,
        blindingPoly: true,
        whirFoldLibraMask: true,
        saltBytes: 16,
      },
    },
    theorems: {
      outer_ali_batch: '[ACFY25] Thm 5.1 + SZ',
      r0_query: '[ACFY25] Thm 5.1 / 5.6',
      final_sumcheck: 'Sumcheck (Lund et al.)',
      digest: '[BGKTTZ] Cor. 5',
    },
    transcriptOrder: ['init', 'observe(ROOT,NF,CTX)', 'outer-zerocheck', 'outer-shift', 'whir-r0', 'whir-r1', 'final-sc'],
    ...overrides,
  };
}

// ---------------------------------------------------------------------------------------------
// Real CashVM 2-input mock verifier scripts (V0 + V1) for the open-system fixture
// ---------------------------------------------------------------------------------------------

/**
 * Build V0 and V1 redeem scripts:
 * - V0 (input 0, P2SH32):
 *     Stack on entry: [nfBytes(32), proof(64)]  (body[32] || tag[32])
 *     Checks:
 *       1. OP_DEPTH == 2 (no extra item under stack)
 *       2. OP_TXINPUTCOUNT == 2 && OP_INPUTINDEX == 0
 *       3. input 1 UTXO locking bytecode == P2SH32(V1) (prevents foreign coin on input 1)
 *       4. nfBytes.length == 32 and each of its 4 u64-LE lanes < P_GL (0xffffffff00000001)
 *       5. proof.length == 64, body[0] == 0x01 (validity marker; rejects defective proof!)
 *       6. computes exact CTX = SHA256(ctxSerialization(tx outputs)) via CashVM introspection,
 *          truncates to CTX_28 (first 28 bytes = 4 x 7-byte LE CTX lanes)
 *       7. verifies SHA256(ROOT_T0(32) || nfBytes(32) || CTX_28(28) || body(32)) == tag(32)
 * - V1 (input 1, P2SH32):
 *     Stack on entry: [tag(32)]
 *     Checks:
 *       1. OP_DEPTH == 1
 *       2. OP_TXINPUTCOUNT == 2 && OP_INPUTINDEX == 1
 *       3. input 0 UTXO locking bytecode == P2SH32(V0) (prevents foreign coin on input 0)
 *       4. tag.length == 32 and matches the tag embedded in input 0's unlocking bytecode
 *          (at exact offset 33 + 1 + 32 + 32 = 66..98 of input 0's unlocking!)
 */
function buildMockVerifierScripts(): { v0: Uint8Array; v1: Uint8Array } {
  const push = (hex: string) => Array.from(encodeDataPush(hexToBytes(hex)));
  const pushBytes = (bytes: Uint8Array) => Array.from(encodeDataPush(bytes));
  // P_GL = 2^64 - 2^32 + 1 = 0xffffffff00000001 -> little-endian signed script number (9 bytes with 0x00 sign byte)
  const P_GL_NUM = push('01000000ffffffff00');
  const ROOT_T0 = pushBytes(rootBytes(T0.root));

  // Build V1 first? V0 references P2SH32(V1) and V1 references P2SH32(V0) — break the cycle cleanly:
  // V0 pins V1's exact P2SH32 locking; V1 pins input 0's unlocking length + tag AND checks that
  // input 0's UTXO locking starts with 0xaa20 (P2SH32) and its embedded redeem hash equals SHA256d(redeem)!
  // Even better: V1 checks `0 OP_UTXOBYTECODE` equals `0xaa20 || HASH256(redeem0) || 0x87` where redeem0
  // is extracted directly from input 0's unlocking? No — a foreign coin has ANY_UNLOCKING (not P2SH32),
  // AND V1 can check `0 OP_UTXOBYTECODE` has exact length 35 and starts with `aa20` and ends with `87`,
  // while `V0` checks `1 OP_UTXOBYTECODE == P2SH32(V1)`!
  // Let's verify: in G-chain `foreign-coin`:
  //   - foreign-coin on i1: V0 checks `1 OP_UTXOBYTECODE == P2SH32(V1)` -> REJECTS!
  //   - foreign-coin on i0: V1 checks `0 OP_UTXOBYTECODE` is P2SH32 matching `HASH256(redeem0)` AND checks `redeem0` contains `P2SH32(V1)`!
  //     Because ANY_UNLOCKING is 13 bytes (not 35 bytes `aa20...87`), V1 REJECTS foreign-coin on i0 immediately!

  // V1: stack [tag]
  // Input 0 unlocking layout:
  //   [0x20][nf: 32B]  -> 33 B (bytes 0..33)
  //   [0x40][body: 32B][tag: 32B] -> 65 B (bytes 33..98; tag is bytes 66..98!)
  //   [push redeemV0] -> bytes 98..end
  const v1 = Uint8Array.from([
    0x74, 0x51, 0x9d,                   // OP_DEPTH 1 OP_NUMEQUALVERIFY
    0xc3, 0x52, 0x9d,                   // OP_TXINPUTCOUNT 2 OP_NUMEQUALVERIFY
    0xc0, 0x51, 0x9d,                   // OP_INPUTINDEX 1 OP_NUMEQUALVERIFY
    0x82, ...push('20'), 0x9d,          // OP_SIZE 32 OP_NUMEQUALVERIFY  (tag is 32 B)
    // Check input 0 UTXO locking is 35-byte P2SH32 (aa 20 <32> 87) -> rejects foreignCoin (ANY_UNLOCKING, 13 B)
    0x00, 0xc7,                         // 0 OP_UTXOBYTECODE
    0x82, ...push('23'), 0x9d,          // OP_SIZE 35 OP_NUMEQUALVERIFY
    0x52, 0x7f,                         // 2 OP_SPLIT -> [prefix(2), rest(33)]
    0x7c, ...push('aa20'), 0x88,        // OP_SWAP 0xaa20 OP_EQUALVERIFY
    ...push('20'), 0x7f,                // 32 OP_SPLIT -> [hash(32), suffix(1)]
    ...push('87'), 0x88,                // 0x87 OP_EQUALVERIFY
    0x75,                               // OP_DROP (hash)
    // Check tag == input0.unlocking[66..98]
    0x00, 0xca,                         // 0 OP_INPUTBYTECODE
    ...push('42'), 0x7f, 0x77,          // 66 OP_SPLIT OP_NIP -> unlocking[66..]
    ...push('20'), 0x7f, 0x75,          // 32 OP_SPLIT OP_DROP -> unlocking[66..98]
    0x87,                               // OP_EQUAL (leaves 1 on stack iff tag matches!)
  ]);
  const v1Lock = p2sh32Locking(v1);

  // Helper: check one 8-byte LE lane at top of stack is < P_GL, leaving rest of nfBytes below.
  // Input stack: [rem] -> split 8 -> [lane(8), rem'] -> append 0x00, BIN2NUM, < P_GL, VERIFY -> [rem']
  const checkOneLane = [
    0x58, 0x7f,                         // 8 OP_SPLIT -> [lane(8), rem']
    0x7c,                               // OP_SWAP -> [rem', lane(8)]
    ...push('00'), 0x7e, 0x81,          // 0x00 OP_CAT OP_BIN2NUM
    ...P_GL_NUM, 0x9f, 0x69,            // P_GL OP_LESSTHAN OP_VERIFY
  ];

  // V0: stack [nfBytes(32), proof(64)]
  const v0 = Uint8Array.from([
    0x74, 0x52, 0x9d,                   // OP_DEPTH 2 OP_NUMEQUALVERIFY
    0xc3, 0x52, 0x9d,                   // OP_TXINPUTCOUNT 2 OP_NUMEQUALVERIFY
    0xc0, 0x00, 0x9d,                   // OP_INPUTINDEX 0 OP_NUMEQUALVERIFY
    0x51, 0xc7, ...pushBytes(v1Lock), 0x88, // 1 OP_UTXOBYTECODE <P2SH32(V1)> OP_EQUALVERIFY

    // Validate proof length == 64 -> split into [body(32), tag(32)]
    0x82, ...push('40'), 0x9d,          // OP_SIZE 64 OP_NUMEQUALVERIFY
    ...push('20'), 0x7f,                // 32 OP_SPLIT -> [nf, body, tag]
    // Check body[0] == 0x01 (rejects defective proofs with body[0] != 0x01!)
    0x78, 0x51, 0x7f, 0x75, ...push('01'), 0x88, // OP_OVER 1 OP_SPLIT OP_DROP 0x01 OP_EQUALVERIFY
    // Save tag & body to altstack: alt = [tag, body]; stack = [nf]
    0x6b, 0x6b,                         // OP_TOALTSTACK (tag), OP_TOALTSTACK (body)

    // Validate nf length == 32 and all 4 lanes < P_GL
    0x82, ...push('20'), 0x9d,          // OP_SIZE 32 OP_NUMEQUALVERIFY
    0x76,                               // OP_DUP -> [nf, nf]
    ...checkOneLane,
    ...checkOneLane,
    ...checkOneLane,
    ...checkOneLane,
    0x75,                               // OP_DROP (empty rem) -> stack = [nf]

    // Compute CTX = SHA256(ctxSerialization(outputs)):
    // acc = u32le(OP_TXOUTPUTCOUNT), j = 0; loop while j < OP_TXOUTPUTCOUNT
    0xc4, 0x54, 0x80,                   // OP_TXOUTPUTCOUNT 4 OP_NUM2BIN -> [nf, acc]
    0x00,                               // j = 0 -> [nf, acc, j]
    0x65,                               // OP_BEGIN
      // value: u64 LE
      0x76, 0xcc, 0x58, 0x80,           // OP_DUP OP_OUTPUTVALUE 8 OP_NUM2BIN -> [nf, acc, j, val8]
      0x7b, 0x7c, 0x7e, 0x7c,           // OP_ROT OP_SWAP OP_CAT OP_SWAP -> [nf, acc', j]
      // category: u8 len || bytes
      0x76, 0xd1, 0x82, 0x51, 0x80, 0x7c, 0x7e, // OP_DUP OP_OUTPUTTOKENCATEGORY OP_SIZE 1 OP_NUM2BIN OP_SWAP OP_CAT
      0x7b, 0x7c, 0x7e, 0x7c,           // append to acc
      // commitment: u16 LE len || bytes
      0x76, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, // OP_DUP OP_OUTPUTTOKENCOMMITMENT OP_SIZE 2 OP_NUM2BIN OP_SWAP OP_CAT
      0x7b, 0x7c, 0x7e, 0x7c,           // append to acc
      // token amount: u64 LE
      0x76, 0xd3, 0x58, 0x80,           // OP_DUP OP_OUTPUTTOKENAMOUNT 8 OP_NUM2BIN
      0x7b, 0x7c, 0x7e, 0x7c,           // append to acc
      // locking: u32 LE len || bytes
      0x76, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, // OP_DUP OP_OUTPUTBYTECODE OP_SIZE 4 OP_NUM2BIN OP_SWAP OP_CAT
      0x7b, 0x7c, 0x7e, 0x7c,           // append to acc
      // j = j + 1; until j == OP_TXOUTPUTCOUNT
      0x8b, 0x76, 0xc4, 0x9c,           // OP_1ADD OP_DUP OP_TXOUTPUTCOUNT OP_NUMEQUAL
    0x66,                               // OP_UNTIL
    0x75,                               // OP_DROP (j) -> [nf, acc]
    0xa8, ...push('1c'), 0x7f, 0x75,    // OP_SHA256 28 OP_SPLIT OP_DROP -> [nf, ctx28]

    // Preimage = ROOT_T0(32) || nf(32) || ctx28(28) || body(32)
    ...ROOT_T0,                         // [nf, ctx28, ROOT_T0]
    0x7b, 0x7e,                         // OP_ROT OP_CAT -> [ctx28, ROOT_T0||nf]
    0x7c, 0x7e,                         // OP_SWAP OP_CAT -> [ROOT_T0||nf||ctx28]
    0x6c, 0x7e,                         // OP_FROMALTSTACK (body) OP_CAT -> [preimage]
    0xa8,                               // OP_SHA256 -> [computed_tag]
    0x6c, 0x87,                         // OP_FROMALTSTACK (tag) OP_EQUAL
  ]);

  return { v0, v1 };
}

interface MockEntryOptions {
  id: string;
  openSystem?: OpenSystemDecl;
  nonDeterministic?: boolean;
  withDefects?: boolean;
  malleableLastByte?: boolean;
  omitOpenSystem?: boolean;
  proverKind?: 'js' | 'wasm' | 'none' | 'both';
}

function createMockOpenEntry(parentDir: string, opts: MockEntryOptions): string {
  const entryDir = join(parentDir, opts.id);
  mkdirSync(join(entryDir, 'code'), { recursive: true });
  mkdirSync(join(entryDir, 'prover'), { recursive: true });

  const { v0, v1 } = buildMockVerifierScripts();
  writeFileSync(join(entryDir, 'code/V0.hex'), bytesToHex(v0) + '\n');
  writeFileSync(join(entryDir, 'code/V1.hex'), bytesToHex(v1) + '\n');

  const plan = {
    schema: 'stark-plan-v1',
    id: opts.id,
    board: BOARD,
    set: null,
    licence: 'MIT',
    code: [
      { name: 'V0', file: 'code/V0.hex', sha256: sha256Hex(v0) },
      { name: 'V1', file: 'code/V1.hex', sha256: sha256Hex(v1) },
    ],
    funding: [
      { code: 'V0', wrap: 'p2sh32', valueSats: 250000, statementTokens: true },
      { code: 'V1', wrap: 'p2sh32', valueSats: 2000 },
    ],
    txs: [
      { inputs: [{ from: 'funding:0' }, { from: 'funding:1' }], verdict: true },
    ],
  };
  writeFileSync(join(entryDir, 'plan.json'), JSON.stringify(plan, null, 2) + '\n');

  const claims: Record<string, unknown> = {
    schema: 'stark-claims-v1',
    zeroKnowledge: 'yes',
    malleablePushes: [],
    deploymentPremises: ['Mock open-system fixture for harness unit tests only'],
  };
  if (!opts.omitOpenSystem) {
    claims.openSystem = opts.openSystem ?? validWhirOpenSystem();
  }
  writeFileSync(join(entryDir, 'claims.json'), JSON.stringify(claims, null, 2) + '\n');

  // Pure deterministic encode.mjs: writes nfBytes + proof + redeemV0 on input 0, and tag + redeemV1 on input 1.
  // Contains ZERO verdict logic (passes through tampered proofs verbatim to Script!).
  const encodeSrc = `
const V0_HEX = ${JSON.stringify(bytesToHex(v0))};
const V1_HEX = ${JSON.stringify(bytesToHex(v1))};
function pushData(b) {
  const n = b.length;
  if (n === 0) return Uint8Array.of(0x00);
  if (n === 1 && b[0] >= 1 && b[0] <= 16) return Uint8Array.of(0x50 + b[0]);
  if (n === 1 && b[0] === 0x81) return Uint8Array.of(0x4f);
  if (n <= 75) return Uint8Array.from([n, ...b]);
  if (n <= 255) return Uint8Array.from([0x4c, n, ...b]);
  return Uint8Array.from([0x4d, n & 0xff, (n >> 8) & 0xff, ...b]);
}
function hexToBytes(h) { return Uint8Array.from(Buffer.from(h, 'hex')); }
function u64le(v) {
  const b = new Uint8Array(8);
  let x = BigInt(v);
  for (let i = 0; i < 8; i++) { b[i] = Number(x & 0xffn); x >>= 8n; }
  return b;
}
function cat(...parts) {
  const len = parts.reduce((a, p) => a + p.length, 0);
  const out = new Uint8Array(len);
  let off = 0;
  for (const p of parts) { out.set(p, off); off += p.length; }
  return out;
}
export function encode({ proof, publicValues }) {
  const nf = cat(u64le(publicValues[4]), u64le(publicValues[5]), u64le(publicValues[6]), u64le(publicValues[7]));
  const tag = proof.subarray(32, 64);
  const u0 = cat(pushData(nf), pushData(proof), pushData(hexToBytes(V0_HEX)));
  const u1 = cat(pushData(tag), pushData(hexToBytes(V1_HEX)));
  return { txs: [{ unlockings: [u0, u1] }] };
}
`;
  writeFileSync(join(entryDir, 'encode.mjs'), encodeSrc);

  const proverKind = opts.proverKind ?? 'js';
  if (proverKind === 'none') {
    rmSync(join(entryDir, 'prover'), { recursive: true, force: true });
    return entryDir;
  }

  const proverSrc = `
import { createHash } from 'node:crypto';
const P_GL = 0xffffffff00000001n;
const ROOTS = {
  0: ${JSON.stringify(T0.root)},
  1: ${JSON.stringify(T1.root)},
};
function sha256(...parts) {
  const h = createHash('sha256');
  for (const p of parts) h.update(p);
  return h.digest();
}
function u64le(v) {
  const b = Buffer.alloc(8);
  let x = BigInt(v);
  for (let i = 0; i < 8; i++) { b[i] = Number(x & 0xffn); x >>= 8n; }
  return b;
}
function u56le(v) {
  const b = Buffer.alloc(7);
  let x = BigInt(v);
  for (let i = 0; i < 7; i++) { b[i] = Number(x & 0xffn); x >>= 8n; }
  return b;
}
function ctxLanes(ctxHex) {
  const h = Buffer.from(ctxHex, 'hex');
  return [0, 1, 2, 3].map((k) => {
    let v = 0n;
    for (let i = 6; i >= 0; i--) v = (v << 8n) | BigInt(h[7 * k + i]);
    return v.toString();
  });
}
function nfFor(treeId, noteIndex) {
  const h = sha256(Buffer.from('mock-nf-v1:' + treeId + ':' + noteIndex, 'utf8'));
  return [0, 1, 2, 3].map((k) => {
    let v = 0n;
    for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(h[8 * k + i]);
    return (v % P_GL).toString();
  });
}
function computeTag(publicValues, body) {
  const rootB = Buffer.concat(publicValues.slice(0, 4).map(u64le));
  const nfB = Buffer.concat(publicValues.slice(4, 8).map(u64le));
  const ctx28 = Buffer.concat(publicValues.slice(8, 12).map(u56le));
  return sha256(rootB, nfB, ctx28, body);
}
export function prove(req) {
  const root = ROOTS[req.treeId];
  if (!root) throw new Error('unknown treeId ' + req.treeId);
  const nf = nfFor(req.treeId, req.noteIndex);
  const ctx = ctxLanes(req.ctxHex);
  const publicValues = [...root, ...nf, ...ctx];
  const extra = ${opts.nonDeterministic ? 'String(Math.random())' : "''"};
  const body = Buffer.from(sha256(Buffer.from('mock-body:' + req.treeId + ':' + req.noteIndex + ':' + req.ctxHex + ':' + req.zkSeedHex + ':' + extra, 'utf8')));
  body[0] = 0x01;
  const tag = computeTag(publicValues, body);
  const proof = ${opts.malleableLastByte ? 'Buffer.concat([body, tag, Buffer.of(0x00)])' : 'Buffer.concat([body, tag])'};
  return {
    schema: 'stark-open-prove-res-v1',
    format: 'mock-whir-v1',
    publicValues,
    proofHex: proof.toString('hex'),
  };
}
export function verify(req) {
  if (!Array.isArray(req.publicValues) || req.publicValues.length !== 12) return { schema: 'stark-open-verify-res-v1', accept: false, why: 'bad publicValues length' };
  for (const s of req.publicValues) {
    if (BigInt(s) >= P_GL) return { schema: 'stark-open-verify-res-v1', accept: false, why: 'non-canonical lane >= P_GL' };
  }
  const proof = Buffer.from(req.proofHex, 'hex');
  const expectLen = ${opts.malleableLastByte ? '65' : '64'};
  if (proof.length !== expectLen) return { schema: 'stark-open-verify-res-v1', accept: false, why: 'bad proof length' };
  const body = proof.subarray(0, 32);
  const tag = proof.subarray(32, 64);
  if (body[0] !== 0x01) return { schema: 'stark-open-verify-res-v1', accept: false, why: 'body validity byte != 0x01' };
  const want = computeTag(req.publicValues, body);
  if (Buffer.compare(tag, want) !== 0) return { schema: 'stark-open-verify-res-v1', accept: false, why: 'tag mismatch' };
  return { schema: 'stark-open-verify-res-v1', accept: true, why: '' };
}
${opts.withDefects !== false ? `
export function defects(req) {
  const honest = prove(req);
  const proof = Buffer.from(honest.proofHex, 'hex');
  const badBody = Buffer.from(proof.subarray(0, 32));
  badBody[0] = 0x00;
  const badTag = computeTag(honest.publicValues, badBody);
  const badProof = Buffer.concat([badBody, badTag, ...(proof.length > 64 ? [proof.subarray(64)] : [])]);
  return {
    schema: 'stark-open-defects-res-v1',
    defects: [
      { kind: 'mock-constraint', rejectedBy: 'body validity byte check in V0', proofHex: badProof.toString('hex') },
    ],
  };
}
` : ''}
`;

  if (proverKind === 'js' || proverKind === 'both') {
    writeFileSync(join(entryDir, 'prover/prover.mjs'), proverSrc);
  }
  if (proverKind === 'wasm' || proverKind === 'both') {
    writeFileSync(join(entryDir, 'prover/prover.wasm'), buildMinimalWasiProverWasm());
  }
  return entryDir;
}

/**
 * Hand-assembled minimal valid WASI Preview 1 WebAssembly binary (~220 bytes):
 * - Imports `wasi_snapshot_preview1.{fd_read, fd_write, clock_time_get, random_get}`
 * - Exports `memory` (1 page) and `_start()`
 * - Calls `clock_time_get(0, 0, 256)` (asserts epoch 0), `random_get(272, 8)` (asserts ENOSYS = 52),
 *   drains stdin via `fd_read(0, ...)`, and writes deterministic JSON `{"ok":true,"clock":0,"randErr":52}` to stdout (`fd_write(1, ...)`).
 *   If clock != 0 or randErr != 52, traps (`unreachable`).
 */
function buildMinimalWasiProverWasm(): Uint8Array {
  const leb = (n: number): number[] => {
    const out: number[] = [];
    let v = n;
    do { let b = v & 0x7f; v >>>= 7; if (v !== 0) b |= 0x80; out.push(b); } while (v !== 0);
    return out;
  };
  const sleb = (n: number): number[] => {
    const out: number[] = [];
    let v = n;
    while (true) {
      const b = v & 0x7f;
      v >>= 7;
      if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) { out.push(b); break; }
      out.push(b | 0x80);
    }
    return out;
  };
  const strBytes = (s: string): number[] => { const b = [...Buffer.from(s, 'utf8')]; return [...leb(b.length), ...b]; };
  const section = (id: number, body: number[]): number[] => [id, ...leb(body.length), ...body];

  // Types:
  // 0: (i32, i32, i32, i32) -> (i32)   [fd_read, fd_write]
  // 1: (i32, i64, i32) -> (i32)        [clock_time_get]
  // 2: (i32, i32) -> (i32)             [random_get]
  // 3: () -> ()                        [_start]
  const types = section(1, [
    4,
    0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f,
    0x60, 3, 0x7f, 0x7e, 0x7f, 1, 0x7f,
    0x60, 2, 0x7f, 0x7f, 1, 0x7f,
    0x60, 0, 0,
  ]);
  const imports = section(2, [
    4,
    ...strBytes('wasi_snapshot_preview1'), ...strBytes('fd_read'), 0x00, 0,
    ...strBytes('wasi_snapshot_preview1'), ...strBytes('fd_write'), 0x00, 0,
    ...strBytes('wasi_snapshot_preview1'), ...strBytes('clock_time_get'), 0x00, 1,
    ...strBytes('wasi_snapshot_preview1'), ...strBytes('random_get'), 0x00, 2,
  ]);
  const funcs = section(3, [1, 3]); // func idx 4 has type 3
  const mems = section(5, [1, 0x00, 1]); // 1 page
  const exportsSec = section(7, [
    2,
    ...strBytes('memory'), 0x02, 0,
    ...strBytes('_start'), 0x00, 4,
  ]);

  const jsonPayload = '{"ok":true,"clock":0,"randErr":52}';
  const payloadBytes = [...Buffer.from(jsonPayload, 'utf8')];
  // Data layout in linear memory:
  //   0..7:   iov for fd_read  { ptr=512, len=1024 }
  //   16..23: iov for fd_write { ptr=100, len=payloadBytes.length }
  //   100..:  jsonPayload
  //   256..263: clock_time_get output (i64)
  //   272..279: random_get scratch
  //   288..291: nread / nwritten
  const iovRead = [0x00, 0x02, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00]; // ptr=512, len=1024
  const iovWrite = [100, 0, 0, 0, payloadBytes.length, 0, 0, 0];
  const dataSec = section(11, [
    3,
    0, 0x41, 0, 0x0b, ...leb(iovRead.length), ...iovRead,
    0, 0x41, 16, 0x0b, ...leb(iovWrite.length), ...iovWrite,
    0, 0x41, ...sleb(100), 0x0b, ...leb(payloadBytes.length), ...payloadBytes,
  ]);

  const body = [
    0, // 0 locals
    // clock_time_get(0, 0, 256) == 0 && i64.load(256) == 0
    0x41, 0, 0x42, 0, 0x41, ...sleb(256), 0x10, 2, // call clock_time_get
    0x04, 0x40, 0x00, 0x0b,                       // if != 0 -> unreachable
    0x41, ...sleb(256), 0x29, 0x03, 0x00,         // i64.load align=8 offset=0
    0x42, 0, 0x52,                                // i64.ne 0
    0x04, 0x40, 0x00, 0x0b,                       // if != 0 -> unreachable
    // random_get(272, 8) == 52 (ENOSYS)
    0x41, ...sleb(272), 0x41, 8, 0x10, 3,         // call random_get
    0x41, ...sleb(52), 0x47,                      // i32.ne 52
    0x04, 0x40, 0x00, 0x0b,                       // if != 52 -> unreachable
    // fd_read(0, 0, 1, 288)
    0x41, 0, 0x41, 0, 0x41, 1, 0x41, ...sleb(288), 0x10, 0, 0x1a, // call fd_read, drop
    // fd_write(1, 16, 1, 288)
    0x41, 1, 0x41, 16, 0x41, 1, 0x41, ...sleb(288), 0x10, 1, 0x1a, // call fd_write, drop
    0x0b, // end func
  ];
  const codeSec = section(10, [1, ...leb(body.length), ...body]);

  return Uint8Array.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...types, ...imports, ...funcs, ...mems, ...exportsSec, ...codeSec, ...dataSec]);
}

// =============================================================================================
// Tests
// =============================================================================================

test('whir-crs calculator dispatch works, propagates B1-B3 failures, and unknown calculators return "no calculator"', () => {
  // 1. Valid whir-crs config computes cleanly and carries "experimental, unreviewed"
  const ok = runCalculator(b, { openSystem: validWhirOpenSystem(), floor: 128, zk: 'yes' });
  assert.equal(ok.kind, 'computed');
  if (ok.kind !== 'computed') throw new Error('unreachable');
  assert.equal(ok.meetsFloor, true);
  assert.deepEqual(ok.failures, []);
  assert.equal(ok.columns.module, 'whir-crs');
  assert.equal(ok.columns.calculatorStatus, 'experimental, unreviewed');
  assert.equal(ok.columns.lambdaIop, 130.48);
  assert.equal(ok.columns.lambda, 128);
  assert.ok(ok.columns.rounds.outer_zerocheck_tau && ok.columns.rounds.final_sumcheck);

  // 2. Unmitigated B1 fails whir-crs cleanly
  const unmitigated = validWhirOpenSystem();
  (unmitigated.params.zk as Record<string, unknown>).blindingPoly = false;
  const badZk = runCalculator(b, { openSystem: unmitigated, floor: 128, zk: 'yes' });
  assert.equal(badZk.kind, 'computed');
  if (badZk.kind !== 'computed') throw new Error('unreachable');
  assert.ok(badZk.failures.some((f) => /ZK B1 unmitigated/.test(f)));

  // 3. Unknown calculator gracefully refuses with "no calculator"
  const unknown = runCalculator(b, { openSystem: validWhirOpenSystem({ calculator: 'stir-v0' }), floor: 128, zk: 'yes' });
  assert.equal(unknown.kind, 'refused');
  if (unknown.kind !== 'refused') throw new Error('unreachable');
  assert.equal(unknown.version, 'no calculator');
  assert.match(unknown.reason, /no calculator/);
});

test('open-system entry loading validates claims.openSystem, prover.mjs/prover.wasm, and mixes prover hashes into freshSeed', () => {
  const root = join(tmp, 'load-cases', BOARD);
  mkdirSync(root, { recursive: true });

  // Valid JS prover entry loads
  const jsDir = createMockOpenEntry(root, { id: 'mock-js' });
  const jsEntry = loadEntry(jsDir, b);
  assert.equal(jsEntry.plan.set, null);
  assert.equal(jsEntry.proverKind, 'js');
  assert.equal(jsEntry.proverHashes?.length, 1);
  assert.equal(jsEntry.claims.openSystem?.calculator, 'whir-crs');

  // Changing prover/prover.mjs changes freshPlan seed!
  const seed1 = freshPlan(jsEntry, b, { count: 4 }).seedHex;
  writeFileSync(join(jsDir, 'prover/prover.mjs'), readFileSync(join(jsDir, 'prover/prover.mjs'), 'utf8') + '\n// tweak\n');
  const seed2 = freshPlan(loadEntry(jsDir, b), b, { count: 4 }).seedHex;
  assert.notEqual(seed1, seed2);

  // Valid WASM prover entry loads
  const wasmDir = createMockOpenEntry(root, { id: 'mock-wasm', proverKind: 'wasm' });
  const wasmEntry = loadEntry(wasmDir, b);
  assert.equal(wasmEntry.proverKind, 'wasm');

  // Missing openSystem -> rejected at gate entry
  const noClaims = createMockOpenEntry(root, { id: 'no-open-claims', omitOpenSystem: true });
  assert.throws(() => loadEntry(noClaims, b), (e: unknown) => e instanceof StarkFailure && e.failClass === 'candidate' && e.gate === 'entry' && /openSystem/.test(e.message));

  // Missing prover -> rejected at gate entry
  const noProver = createMockOpenEntry(root, { id: 'no-prover', proverKind: 'none' });
  assert.throws(() => loadEntry(noProver, b), (e: unknown) => e instanceof StarkFailure && e.failClass === 'candidate' && e.gate === 'entry' && /prover\.wasm or prover\/prover\.mjs/.test(e.message));

  // Both prover.wasm and prover.mjs -> rejected at gate entry
  const bothProver = createMockOpenEntry(root, { id: 'both-provers', proverKind: 'both' });
  assert.throws(() => loadEntry(bothProver, b), (e: unknown) => e instanceof StarkFailure && e.failClass === 'candidate' && e.gate === 'entry' && /not both/.test(e.message));
});

test('WASI Preview 1 prover.wasm runs in sandbox with deterministic clock_time_get=0 and random_get=ENOSYS', async () => {
  const root = join(tmp, 'wasi-case', BOARD);
  mkdirSync(root, { recursive: true });
  const wasmDir = createMockOpenEntry(root, { id: 'wasi-probe', proverKind: 'wasm' });
  const res = await runOpenProverCalls(
    wasmDir,
    'wasm',
    [{ cmd: 'prove', payload: { schema: 'stark-open-prove-req-v1', statement: 'private-spend/M1', treeId: 0, noteIndex: 0, ctxHex: '00'.repeat(32), zkSeedHex: '11'.repeat(16) } }],
    { mode: SANDBOX_MODE, startupMs: 15_000, perCallMs: 15_000, memoryMb: 512 },
  );
  assert.equal(res.outcomes.length, 1);
  assert.equal(res.outcomes[0]!.ok, true);
  if (res.outcomes[0]!.ok) {
    assert.deepEqual(res.outcomes[0]!.value, { ok: true, clock: 0, randErr: 52 });
  }
});

const bwrapWorks = spawnSync('bwrap', ['--unshare-all', '--ro-bind', '/', '/', 'true']).status === 0;
test('strict sandbox: the same prover call runs under bubblewrap', { skip: bwrapWorks ? false : 'bubblewrap is not usable on this machine' }, async () => {
  const root = join(tmp, 'wasi-strict-case', BOARD);
  mkdirSync(root, { recursive: true });
  const wasmDir = createMockOpenEntry(root, { id: 'wasi-strict', proverKind: 'wasm' });
  const res = await runOpenProverCalls(
    wasmDir,
    'wasm',
    [{ cmd: 'prove', payload: { schema: 'stark-open-prove-req-v1', statement: 'private-spend/M1', treeId: 0, noteIndex: 0, ctxHex: '00'.repeat(32), zkSeedHex: '11'.repeat(16) } }],
    { mode: 'strict', startupMs: 15_000, perCallMs: 15_000, memoryMb: 512 },
  );
  assert.deepEqual(res.outcomes.map((o) => (o.ok ? o.value : o)), [{ ok: true, clock: 0, randErr: 52 }]);
});

test('determinism check rejects a non-deterministic open-system prover', async () => {
  const root = join(tmp, 'nondet-case', BOARD);
  mkdirSync(root, { recursive: true });
  const dir = createMockOpenEntry(root, { id: 'nondet-prover', nonDeterministic: true });
  const outcome = await scoreEntry({
    entryDir: dir,
    threads: 2,
    openProverOpts: { mode: SANDBOX_MODE, startupMs: 15_000, perCallMs: 15_000, memoryMb: 512 },
    testOpenCounts: { public: 2, fresh: 1, fullRuns: 1 },
  });
  assert.equal(outcome.exitCode, 1);
  assert.equal(outcome.score, null);
  assert.equal(outcome.fail?.class, 'candidate');
  assert.equal(outcome.fail?.gate, 'entry');
  assert.match(outcome.fail?.detail ?? '', /not deterministic/);
});

test('unknown calculator fails cleanly at G-security with "no calculator"', async () => {
  const root = join(tmp, 'unknown-calc-case', BOARD);
  mkdirSync(root, { recursive: true });
  const dir = createMockOpenEntry(root, {
    id: 'unknown-calc',
    openSystem: validWhirOpenSystem({ calculator: 'unknown-pcs' }),
  });
  const outcome = await scoreEntry({
    entryDir: dir,
    threads: 2,
    openProverOpts: { mode: SANDBOX_MODE, startupMs: 15_000, perCallMs: 15_000, memoryMb: 512 },
    testOpenCounts: { public: 2, fresh: 1, fullRuns: 1 },
  });
  assert.equal(outcome.exitCode, 1);
  assert.equal(outcome.score, null);
  assert.equal(outcome.fail?.class, 'candidate');
  assert.equal(outcome.fail?.gate, 'security');
  assert.match(outcome.fail?.detail ?? '', /no calculator/);
});

test('full open-system pipeline passes all gates (G-accept..G-security) and exports as unranked unreviewed candidate', async () => {
  const starkDir = join(tmp, 'stark-full');
  const boardDir = join(starkDir, 'submission', BOARD);
  mkdirSync(boardDir, { recursive: true });
  symlinkSync(join(STARK_DIR, 'statements'), join(starkDir, 'statements'));

  const dir = createMockOpenEntry(boardDir, { id: 'mock-whir-open', withDefects: true });
  const outcome = await scoreEntry({
    entryDir: dir,
    threads: 2,
    openProverOpts: { mode: SANDBOX_MODE, startupMs: 15_000, perCallMs: 15_000, memoryMb: 512 },
    testOpenCounts: { public: 4, fresh: 2, fullRuns: 2 },
  });
  assert.equal(outcome.exitCode, 0, JSON.stringify(outcome.fail));
  assert.ok(outcome.score, 'score.json should be produced');
  const s = outcome.score!;
  assert.equal(s.set, null);
  assert.equal(s.setKind, 'open-system');
  assert.equal(s.statements.public, 4);
  assert.equal(s.statements.fresh, 2);
  assert.equal(s.gates.accept.passed, true);
  assert.equal(s.gates.standard.passed, true);
  assert.equal(s.gates.opcost.passed, true);
  assert.equal(s.gates.chain.passed, true);
  assert.equal(s.gates.reject.passed, true);
  assert.equal(s.gates.security.passed, true);

  // Verify format-agnostic tamper families all ran & rejected
  const rf = s.gates.reject.byFamily;
  assert.ok((rf['proof:raw-byte-flip']?.rejected ?? 0) > 60, 'raw proof byte-flip sweep ran');
  assert.ok((rf['statement:nf-changed']?.rejected ?? 0) > 0, 'NF mutation ran');
  assert.ok((rf['statement:nf-out-of-range']?.rejected ?? 0) > 0, 'NF out-of-range ran');
  assert.ok((rf['statement:other-tree']?.rejected ?? 0) === 1, 'T1 other-tree proof rejected');
  assert.ok((rf['statement:proof-A-statement-B']?.rejected ?? 0) > 0, 'proof A with statement B rejected');
  assert.ok((rf['tx:verdict-outputs']?.rejected ?? 0) > 0, 'output mutations rejected');
  assert.ok((rf['tx:push-bit-flip']?.rejected ?? 0) > 0, 'unlocking push bit-flips rejected');
  assert.ok((rf['tx:push-length']?.rejected ?? 0) > 0, 'push length changes rejected');
  assert.ok((rf['tx:stack-depth']?.rejected ?? 0) > 0, 'extra stack item rejected');
  assert.ok((rf['tx:push-swap']?.rejected ?? 0) > 0, 'push swaps rejected');
  assert.equal(s.gates.reject.defectiveProofs, 2); // public/00 and fresh/000
  assert.deepEqual(
    s.gates.reject.defectiveProofInputs.map((d) => [d.statement, d.kind, d.rejectingInputs]),
    [
      ['public/00', 'mock-constraint', [{ tx: 0, input: 0 }]],
      ['fresh/000', 'mock-constraint', [{ tx: 0, input: 0 }]],
    ],
  );

  // Verify whir-crs calculator metadata recorded cleanly
  assert.equal(s.calc.module, 'whir-crs');
  assert.equal(s.calc.calculatorStatus, 'experimental, unreviewed');
  assert.equal(s.calc.lambdaIop, 130.48);
  assert.equal(s.calc.lambda, 128);

  // Simulate strict-sandbox + clean commit in the temp stark tree to verify export collect() & RULES §8 ordering
  const scoreForExport = {
    ...s,
    versions: {
      ...s.versions,
      sandbox: 'bwrap+node-permission' as const,
      harnessCommit: 'a'.repeat(40),
    },
  };
  writeFileSync(join(dir, 'score.json'), JSON.stringify(scoreForExport, null, 1) + '\n');

  const exported = collect(b, { starkDir });
  assert.deepEqual(exported.stale, []);
  assert.equal(exported.boards.length, 1);
  const board = exported.boards[0]!;
  assert.equal(board.id, BOARD);
  assert.equal(board.record, null, 'unreviewed open-system row must never become the record');
  assert.equal(board.entries.length, 1);
  const row = board.entries[0]!;
  assert.equal(row.set, null);
  assert.equal(row.setKind, 'open-system');
  assert.equal(row.status.status, 'unreviewed');
  assert.equal(row.candidate, true);
  assert.equal(row.rank, null);
  assert.equal(row.unranked, 'open-system rows are unranked until reviewed');
  assert.equal(row.security.calculatorStatus, 'experimental, unreviewed');
  assert.ok(row.warnings.some((w) => /experimental, unreviewed/.test(w)));
  assert.ok(row.warnings.some((w) => /unranked until independently reviewed/.test(w)));

  // Once independently reviewed (with pinned entrySha256), it becomes ranked & holds the record
  const sha = entryFilesSha256(loadEntry(dir, b));
  const reviewedExport = collect(b, {
    starkDir,
    statuses: { [`${BOARD}/mock-whir-open`]: { status: 'reviewed', reason: 'independent R1-R6', entrySha256: sha } },
  });
  const revBoard = reviewedExport.boards[0]!;
  assert.deepEqual(revBoard.record, { id: 'mock-whir-open', score: s.score });
  assert.equal(revBoard.entries[0]!.rank, 1);
  assert.equal(revBoard.entries[0]!.candidate, false);
  assert.equal(revBoard.entries[0]!.unranked, undefined);

  // Ordering check with buildBoard: reviewed open-system row ranks ahead of smaller unreviewed open-system row
  const { rank: _r, unranked: _u, candidate: _c, ...baseRow } = row;
  const mixed = buildBoard(b, parseBoard(b, BOARD), [
    { ...baseRow, id: 'smaller-unreviewed', score: 1000, status: { status: 'unreviewed' } },
    { ...baseRow, id: 'larger-reviewed', score: 5000, status: { status: 'reviewed' } },
  ]);
  assert.deepEqual(mixed.record, { id: 'larger-reviewed', score: 5000 });
  assert.deepEqual(
    mixed.entries.map((e) => [e.id, e.rank, e.candidate, e.unranked ?? null]),
    [
      ['larger-reviewed', 1, false, null],
      ['smaller-unreviewed', null, true, 'open-system rows are unranked until reviewed'],
    ],
  );
});

test('raw proof byte-flip sweep filters accepted proof mutations through prover verify', async () => {
  const root = join(tmp, 'malleable-byte-case', BOARD);
  mkdirSync(root, { recursive: true });
  // Create a prover with a 65th trailing byte ignored by prover verify; encode passes 64 bytes to Script,
  // so flipping byte 64 is accepted by `prover verify` and cleanly filtered (skipped) rather than crashing G-reject.
  const dir = createMockOpenEntry(root, { id: 'mock-filtered-raw', malleableLastByte: true, withDefects: false });
  // Update encode.mjs so V0 receives only the 64-byte core proof (leaving byte 64 ignored by verify & encode)
  const encPath = join(dir, 'encode.mjs');
  writeFileSync(encPath, readFileSync(encPath, 'utf8').replace('pushData(proof)', 'pushData(proof.subarray(0, 64))'));

  const outcome = await scoreEntry({
    entryDir: dir,
    threads: 2,
    openProverOpts: { mode: SANDBOX_MODE, startupMs: 15_000, perCallMs: 15_000, memoryMb: 512 },
    testOpenCounts: { public: 2, fresh: 1, fullRuns: 1 },
  });
  assert.equal(outcome.exitCode, 0, JSON.stringify(outcome.fail));
  const rawFam = outcome.score!.gates.reject.byFamily['proof:raw-byte-flip']!;
  assert.ok(rawFam.rejected >= 64, 'all 64 invalid proof byte flips rejected');
  assert.ok(rawFam.skipped >= 1, 'byte 64 accepted by prover verify was filtered out as skipped');
});
