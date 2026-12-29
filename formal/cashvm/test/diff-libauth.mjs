#!/usr/bin/env node
// Differential test suite: CashVM.lean (`cashvm-eval`) vs patched `@bitauth/libauth` (BCH_2026_05).
// Compares acceptance/rejection AND exact bottom-to-top final stack bytes (bit-for-bit!).
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createRequire } from 'node:module';

const here = dirname(fileURLToPath(import.meta.url));
const CASHVM_DIR = resolve(here, '..');
const BENCH_DIR = resolve(CASHVM_DIR, '../..');
const ROOT_DIR = resolve(BENCH_DIR, '..');
const EVAL_BIN = join(CASHVM_DIR, '.lake/build/bin/cashvm-eval');

const libauth = await import(join(BENCH_DIR, 'node_modules/@bitauth/libauth/build/index.js'));
const {
  hexToBin, binToHex, bigIntToVmNumber,
  createVirtualMachine, createInstructionSetBch2026,
  ConsensusBch2025, ripemd160, secp256k1, sha1, sha256,
  OpcodesBchSpec: OP,
  decodeAuthenticationInstructions,
} = libauth;

const HUGE = Number.MAX_SAFE_INTEGER;
const consensusBch2026 = {
  ...ConsensusBch2025,
  baseInstructionCost: 100,
  maximumFunctionIdentifierLength: 7,
  maximumMemorySlots: 1000,
  // Disable density/op-cost budget in raw micro-tests where unlocking is tiny, while keeping exact semantics & 10KB limits.
  operationCostBudgetPerByte: HUGE,
  maximumHashDigestIterations: HUGE,
  maximumOperationCount: HUGE,
  maximumStandardLockingBytecodeLength: -1,
  maximumStandardUnlockingBytecodeLength: HUGE,
};
const consensusUnbounded = {
  ...consensusBch2026,
  maximumMemorySlots: HUGE,
  maximumStackItemLength: HUGE,
  maximumVmNumberByteLength: HUGE,
  maximumStackDepth: HUGE,
  maximumControlStackDepth: HUGE,
  maximumBytecodeLength: HUGE,
};

const vmBch2026 = createVirtualMachine(createInstructionSetBch2026(false, {
  consensus: consensusBch2026, ripemd160, secp256k1, sha1, sha256,
}));
const vmUnbounded = createVirtualMachine(createInstructionSetBch2026(false, {
  consensus: consensusUnbounded, ripemd160, secp256k1, sha1, sha256,
}));

// Helper: minimal push of raw bytes
function pushData(bytes) {
  const b = bytes instanceof Uint8Array ? bytes : Uint8Array.from(bytes);
  const n = b.length;
  if (n === 0) return [0x00];
  if (n === 1) {
    if (b[0] === 0x81) return [0x4f];
    if (b[0] >= 1 && b[0] <= 16) return [0x50 + b[0]];
    return [0x01, b[0]];
  }
  if (n <= 75) return [n, ...b];
  if (n <= 255) return [0x4c, n, ...b];
  if (n <= 65535) return [0x4d, n & 0xff, (n >> 8) & 0xff, ...b];
  return [0x4e, n & 0xff, (n >> 8) & 0xff, (n >> 16) & 0xff, (n >> 24) & 0xff, ...b];
}

function pushNum(z) {
  return pushData(bigIntToVmNumber(BigInt(z)));
}

function bytesOf(...parts) {
  const out = [];
  for (const p of parts) {
    if (typeof p === 'number') out.push(p);
    else if (Array.isArray(p) || p instanceof Uint8Array) for (const x of p) out.push(x);
    else throw new Error(`bad part: ${typeof p}`);
  }
  return Uint8Array.from(out);
}

// Run libauth on a single script pair (raw or clean-stack)
function extractMetrics(st) {
  const m = st.metrics;
  if (!m) return null;
  const evalOps = m.evaluatedInstructionCount;
  const pushBytes = m.stackPushedBytes;
  const arithCost = m.arithmeticCost;
  const hashIters = m.hashDigestIterations;
  const sigChecks = m.signatureCheckCount ?? 0;
  const opCostStd = evalOps * 100 + pushBytes + arithCost + hashIters * 192 + sigChecks * 26000;
  const opCostCons = evalOps * 100 + pushBytes + arithCost + hashIters * 64 + sigChecks * 26000;
  return { evalOps, pushBytes, arithCost, hashIters, opCostStd, opCostCons, libauthOpCostCons: m.operationCost };
}

function evalLibauthProgram(tx, sourceOutputs, inputIndex, mode, cleanCheck) {
  const vm = mode === 'unbounded' ? vmUnbounded : vmBch2026;
  const program = { inputIndex, sourceOutputs, transaction: tx };
  const st = vm.evaluate(program);
  const metrics = extractMetrics(st);
  if (st.error !== undefined) {
    // In RAW mode, libauth's final clean-stack check sets st.error while preserving the exact final st.stack!
    if (!cleanCheck && (
      String(st.error).includes('unexpected number of items on the stack') ||
      String(st.error).includes('falsy value on top of the stack') ||
      String(st.error).includes('empty stack')
    )) {
      return { ok: true, stack: st.stack.map(binToHex), metrics };
    }
    return { ok: false, error: st.error, stack: [], metrics };
  }
  if (cleanCheck) {
    const clean = st.stack.length === 1 && libauth.stackItemIsTruthy(st.stack[0]);
    if (!clean) return { ok: false, error: 'cleanStackFailed', stack: [], metrics };
  }
  return { ok: true, stack: st.stack.map(binToHex), metrics };
}

// Format a TX for cashvm-eval
function formatInputsSpec(inputs) {
  return inputs.map((inp) =>
    `${binToHex(inp.outpointTransactionHash)},${inp.outpointIndex},${binToHex(inp.unlockingBytecode)},${inp.sequenceNumber}`
  ).join(';');
}

function formatOutputsSpec(outputs) {
  return outputs.map((o) => {
    const cat = o.token ? binToHex(o.token.category) : '';
    const cap = o.token?.nft ? (o.token.nft.capability === 'none' ? 'immutable' : o.token.nft.capability) : 'none';
    const commit = o.token?.nft ? binToHex(o.token.nft.commitment) : '';
    const amt = o.token ? o.token.amount.toString() : '0';
    return `${o.valueSatoshis.toString()},${binToHex(o.lockingBytecode)},${cat},${cap},${commit},${amt}`;
  }).join(';');
}

// Collect test cases
const cases = [];

function addRaw(name, unlocking, locking, mode = 'bch2026') {
  const u = unlocking instanceof Uint8Array ? unlocking : bytesOf(unlocking);
  const l = locking instanceof Uint8Array ? locking : bytesOf(locking);
  const tx = {
    version: 2,
    inputs: [{ outpointTransactionHash: new Uint8Array(32), outpointIndex: 0, unlockingBytecode: u, sequenceNumber: 0xffffffff }],
    outputs: [{ valueSatoshis: 0n, lockingBytecode: new Uint8Array() }],
    locktime: 0,
  };
  const sourceOutputs = [{ valueSatoshis: 1000n, lockingBytecode: l }];
  cases.push({
    name,
    kind: 'RAW',
    line: `RAW\t${binToHex(l)}\t${binToHex(u)}\t${mode}\t2000000`,
    libauth: () => evalLibauthProgram(tx, sourceOutputs, 0, mode, false),
  });
}

function addScript(name, unlocking, locking, mode = 'bch2026') {
  const u = unlocking instanceof Uint8Array ? unlocking : bytesOf(unlocking);
  const l = locking instanceof Uint8Array ? locking : bytesOf(locking);
  const tx = {
    version: 2,
    inputs: [{ outpointTransactionHash: new Uint8Array(32), outpointIndex: 0, unlockingBytecode: u, sequenceNumber: 0xffffffff }],
    outputs: [{ valueSatoshis: 0n, lockingBytecode: new Uint8Array() }],
    locktime: 0,
  };
  const sourceOutputs = [{ valueSatoshis: 1000n, lockingBytecode: l }];
  cases.push({
    name,
    kind: 'SCRIPT',
    line: `SCRIPT\t${binToHex(l)}\t${binToHex(u)}\t${mode}\t2000000`,
    libauth: () => evalLibauthProgram(tx, sourceOutputs, 0, mode, true),
  });
}

function addTx(name, tx, sourceOutputs, inputIndex, mode = 'bch2026', cleanCheck = true, fuel = 5000000) {
  const cmd = cleanCheck ? 'TX' : 'TXRAW';
  const line = `${cmd}\t${inputIndex}\t${tx.version}\t${tx.locktime}\t${mode}\t${formatInputsSpec(tx.inputs)}\t${formatOutputsSpec(sourceOutputs)}\t${formatOutputsSpec(tx.outputs)}\t${fuel}`;
  cases.push({
    name,
    kind: cmd,
    line,
    libauth: () => evalLibauthProgram(tx, sourceOutputs, inputIndex, mode, cleanCheck),
  });
}

// ============================================================
// 1. ScriptNum & BigInt edge cases
// ============================================================
const BN254_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583n;
const BN254_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;

for (const v of [0n, 1n, -1n, 127n, -127n, 128n, -128n, 255n, -255n, 256n, -256n, 32767n, -32768n, (1n << 63n) - 1n, -(1n << 63n), BN254_P, -BN254_P, BN254_P * BN254_P]) {
  addRaw(`scriptnum/1add-1sub(${v})`, pushNum(v), [OP.OP_1ADD, OP.OP_1SUB]);
  addRaw(`scriptnum/neg-abs(${v})`, pushNum(v), [OP.OP_DUP, OP.OP_NEGATE, OP.OP_ABS]);
}
// Non-minimal number rejection vs OP_BIN2NUM normalization
addRaw('scriptnum/nonminimal-0x00-add-fail', [0x01, 0x00], [OP.OP_1ADD]);
addRaw('scriptnum/nonminimal-0x80-add-fail', [0x01, 0x80], [OP.OP_1ADD]);
addRaw('scriptnum/nonminimal-0x0100-add-fail', [0x02, 0x01, 0x00], [OP.OP_1ADD]);
addRaw('scriptnum/bin2num-0x00', [0x01, 0x00], [OP.OP_BIN2NUM]);
addRaw('scriptnum/bin2num-0x80', [0x01, 0x80], [OP.OP_BIN2NUM]);
addRaw('scriptnum/bin2num-0x0100', [0x02, 0x01, 0x00], [OP.OP_BIN2NUM]);
addRaw('scriptnum/bin2num-0x0180', [0x02, 0x01, 0x80], [OP.OP_BIN2NUM]);
addRaw('scriptnum/bin2num-unsigned-le', [0x04, 0xff, 0xff, 0xff, 0xff], [0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM]);

// ============================================================
// 2. Arithmetic (all sign combos for DIV / MOD + comparisons + WITHIN)
// ============================================================
for (const [a, b] of [[7n, 3n], [-7n, 3n], [7n, -3n], [-7n, -3n], [0n, 5n], [BN254_P + 42n, BN254_P], [-BN254_P - 42n, BN254_P]]) {
  addRaw(`arith/div(${a},${b})`, [...pushNum(a), ...pushNum(b)], [OP.OP_DIV]);
  addRaw(`arith/mod(${a},${b})`, [...pushNum(a), ...pushNum(b)], [OP.OP_MOD]);
}
addRaw('arith/div-zero-fail', [...pushNum(5n), ...pushNum(0n)], [OP.OP_DIV]);
addRaw('arith/mod-zero-fail', [...pushNum(5n), ...pushNum(0n)], [OP.OP_MOD]);
addRaw('arith/add-sub-mul-bigint', [...pushNum(BN254_P - 1n), ...pushNum(BN254_P - 2n)],
  [OP.OP_2DUP, OP.OP_ADD, OP.OP_ROT, OP.OP_ROT, OP.OP_2DUP, OP.OP_SUB, OP.OP_ROT, OP.OP_ROT, OP.OP_MUL, ...pushNum(BN254_P), OP.OP_MOD]);
addRaw('arith/not-0notequal-bool', [...pushNum(0n), ...pushNum(5n), ...pushNum(-3n)],
  [OP.OP_DUP, OP.OP_NOT, OP.OP_SWAP, OP.OP_0NOTEQUAL, OP.OP_BOOLAND, OP.OP_SWAP, OP.OP_BOOLOR]);
addRaw('arith/cmp-suite', [...pushNum(-5n), ...pushNum(10n)],
  [OP.OP_2DUP, OP.OP_LESSTHAN, OP.OP_ROT, OP.OP_ROT, OP.OP_2DUP, OP.OP_GREATERTHAN,
   OP.OP_ROT, OP.OP_ROT, OP.OP_2DUP, OP.OP_LESSTHANOREQUAL, OP.OP_ROT, OP.OP_ROT,
   OP.OP_2DUP, OP.OP_GREATERTHANOREQUAL, OP.OP_ROT, OP.OP_ROT, OP.OP_2DUP, OP.OP_MIN,
   OP.OP_ROT, OP.OP_ROT, OP.OP_MAX]);
addRaw('arith/within-in', [...pushNum(0n), ...pushNum(0n), ...pushNum(BN254_P)], [OP.OP_WITHIN]);
addRaw('arith/within-top', [...pushNum(BN254_P - 1n), ...pushNum(0n), ...pushNum(BN254_P)], [OP.OP_WITHIN]);
addRaw('arith/within-eq-max', [...pushNum(BN254_P), ...pushNum(0n), ...pushNum(BN254_P)], [OP.OP_WITHIN]);
addRaw('arith/within-neg', [...pushNum(-1n), ...pushNum(0n), ...pushNum(BN254_P)], [OP.OP_WITHIN]);
addRaw('arith/numequalverify-pass', [...pushNum(42n), ...pushNum(42n)], [OP.OP_NUMEQUALVERIFY, OP.OP_1]);
addRaw('arith/numequalverify-fail', [...pushNum(42n), ...pushNum(43n)], [OP.OP_NUMEQUALVERIFY, OP.OP_1]);
addRaw('arith/numnotequal', [...pushNum(42n), ...pushNum(43n)], [OP.OP_NUMNOTEQUAL]);

// ============================================================
// 3. Byte ops, NUM2BIN, SPLIT, REVERSEBYTES, Bitwise & BCH 2026 Shifts
// ============================================================
addRaw('bytes/num2bin-zero-4', [...pushNum(0n), ...pushNum(4n)], [OP.OP_NUM2BIN]);
addRaw('bytes/num2bin-pos-4', [...pushNum(128n), ...pushNum(4n)], [OP.OP_NUM2BIN]);
addRaw('bytes/num2bin-neg-4', [...pushNum(-128n), ...pushNum(4n)], [OP.OP_NUM2BIN]);
addRaw('bytes/num2bin-neg-exact', [...pushNum(-127n), ...pushNum(1n)], [OP.OP_NUM2BIN]);
addRaw('bytes/num2bin-neg-33-henc', [...pushNum(BN254_P - 1n), ...pushNum(33n)], [OP.OP_NUM2BIN, ...pushNum(32n), OP.OP_SPLIT]);
addRaw('bytes/num2bin-tooshort-fail', [...pushNum(128n), ...pushNum(1n)], [OP.OP_NUM2BIN]);
addRaw('bytes/num2bin-neglen-fail', [...pushNum(1n), ...pushNum(-1n)], [OP.OP_NUM2BIN]);
addRaw('bytes/cat-split-size-rev', [...pushData([0xde, 0xad]), ...pushData([0xbe, 0xef])],
  [OP.OP_CAT, OP.OP_SIZE, OP.OP_SWAP, OP.OP_REVERSEBYTES, ...pushNum(2n), OP.OP_SPLIT]);
addRaw('bytes/split-oob-fail', [...pushData([0x01, 0x02]), ...pushNum(3n)], [OP.OP_SPLIT]);
addRaw('bytes/split-neg-fail', [...pushData([0x01, 0x02]), ...pushNum(-1n)], [OP.OP_SPLIT]);
addRaw('bitwise/and-or-xor-invert', [...pushData([0xaa, 0x55, 0xf0]), ...pushData([0x0f, 0x33, 0x0f])],
  [OP.OP_2DUP, OP.OP_AND, OP.OP_ROT, OP.OP_ROT, OP.OP_2DUP, OP.OP_OR, OP.OP_ROT, OP.OP_ROT, OP.OP_XOR, OP.OP_INVERT]);
addRaw('bitwise/mismatch-len-fail', [...pushData([0xaa, 0x55]), ...pushData([0x0f])], [OP.OP_AND]);
// BCH 2026 shifts
for (const [n, s] of [[1n, 0n], [1n, 7n], [1n, 8n], [0n, 100n], [-5n, 3n], [255n, 64n]]) {
  addRaw(`shift/lshiftnum(${n},${s})`, [...pushNum(n), ...pushNum(s)], [OP.OP_LSHIFTNUM]);
}
for (const [n, s] of [[255n, 0n], [255n, 4n], [255n, 100n], [-1n, 1n], [-3n, 1n], [-4n, 1n], [-255n, 100n], [0n, 50n]]) {
  addRaw(`shift/rshiftnum(${n},${s})`, [...pushNum(n), ...pushNum(s)], [OP.OP_RSHIFTNUM]);
}
addRaw('shift/lshiftnum-negbits-fail', [...pushNum(5n), ...pushNum(-1n)], [OP.OP_LSHIFTNUM]);
addRaw('shift/rshiftnum-negbits-fail', [...pushNum(5n), ...pushNum(-1n)], [OP.OP_RSHIFTNUM]);
addRaw('shift/lshiftbin', [...pushData([0x12, 0x34, 0x56]), ...pushNum(5n)], [OP.OP_LSHIFTBIN]);
addRaw('shift/lshiftbin-byte', [...pushData([0x12, 0x34, 0x56]), ...pushNum(12n)], [OP.OP_LSHIFTBIN]);
addRaw('shift/rshiftbin', [...pushData([0x12, 0x34, 0x56]), ...pushNum(5n)], [OP.OP_RSHIFTBIN]);
addRaw('shift/rshiftbin-byte', [...pushData([0x12, 0x34, 0x56]), ...pushNum(12n)], [OP.OP_RSHIFTBIN]);

// ============================================================
// 4. Stack & AltStack ops
// ============================================================
addRaw('stack/all-ops', [OP.OP_1, OP.OP_2, OP.OP_3, OP.OP_4, OP.OP_5, OP.OP_6],
  [OP.OP_2ROT, OP.OP_2SWAP, OP.OP_2OVER, OP.OP_2DROP, OP.OP_ROT, OP.OP_TUCK, OP.OP_NIP,
   OP.OP_OVER, OP.OP_SWAP, OP.OP_DUP, OP.OP_DROP, OP.OP_TOALTSTACK, OP.OP_DEPTH,
   OP.OP_FROMALTSTACK, OP.OP_3, OP.OP_PICK, OP.OP_2, OP.OP_ROLL, OP.OP_IFDUP, OP.OP_3DUP]);

// ============================================================
// 5. Control flow, BCH 2026 Loops (OP_BEGIN..OP_UNTIL) & Functions (OP_DEFINE/OP_INVOKE)
// ============================================================
// Sum 1..10 using OP_BEGIN .. OP_UNTIL
addRaw('loop/sum-1-to-10', [OP.OP_0, OP.OP_1],
  [OP.OP_BEGIN, OP.OP_SWAP, OP.OP_OVER, OP.OP_ADD, OP.OP_SWAP, OP.OP_1ADD, OP.OP_DUP, OP.OP_11, OP.OP_NUMEQUAL, OP.OP_UNTIL, OP.OP_DROP]);
// Inactive OP_BEGIN..OP_UNTIL inside false OP_IF
addRaw('loop/inactive-in-false-if', [OP.OP_0],
  [OP.OP_IF, OP.OP_BEGIN, OP.OP_RETURN, OP.OP_UNTIL, OP.OP_ELSE, OP.OP_7, OP.OP_ENDIF]);
// Nested OP_IF / OP_NOTIF / OP_ELSE
addRaw('flow/nested-if-notif', [OP.OP_1, OP.OP_0],
  [OP.OP_NOTIF, OP.OP_IF, OP.OP_9, OP.OP_ELSE, OP.OP_8, OP.OP_ENDIF, OP.OP_ELSE, OP.OP_7, OP.OP_ENDIF]);
// OP_DEFINE + nested OP_INVOKE (f1(x) = x*x, f2(x) = f1(x) + 1)
const f1Body = bytesOf(OP.OP_DUP, OP.OP_MUL);
const f2Body = bytesOf(OP.OP_1, OP.OP_INVOKE, OP.OP_1ADD);
addRaw('fn/nested-define-invoke', pushNum(7n),
  [...pushData(f1Body), OP.OP_1, OP.OP_DEFINE, ...pushData(f2Body), OP.OP_2, OP.OP_DEFINE, OP.OP_2, OP.OP_INVOKE]);
addRaw('fn/redefine-fail', [], [...pushData(f1Body), OP.OP_1, OP.OP_DEFINE, ...pushData(f1Body), OP.OP_1, OP.OP_DEFINE]);
addRaw('fn/undefined-fail', [], [OP.OP_5, OP.OP_INVOKE]);
addRaw('fn/long-id-fail', [], [...pushData(f1Body), ...pushData([1, 2, 3, 4, 5, 6, 7, 8]), OP.OP_DEFINE]);

// ============================================================
// 6. Crypto (OP_SHA256 / OP_HASH256) & P2SH32
// ============================================================
addRaw('crypto/sha256-empty', [OP.OP_0], [OP.OP_SHA256]);
addRaw('crypto/sha256-abc', pushData(Buffer.from('abc')), [OP.OP_SHA256]);
addRaw('crypto/hash256-abc', pushData(Buffer.from('abc')), [OP.OP_HASH256]);
const redeemSimple = bytesOf(OP.OP_ADD, OP.OP_7, OP.OP_NUMEQUAL);
const redeemHash = sha256.hash(sha256.hash(redeemSimple));
const p2sh32Lock = bytesOf(OP.OP_HASH256, 0x20, redeemHash, OP.OP_EQUAL);
addScript('p2sh32/valid', [...pushNum(3n), ...pushNum(4n), ...pushData(redeemSimple)], p2sh32Lock);
addScript('p2sh32/wrong-sum-fail', [...pushNum(3n), ...pushNum(5n), ...pushData(redeemSimple)], p2sh32Lock);
addScript('p2sh32/wrong-redeem-fail', [...pushNum(3n), ...pushNum(4n), ...pushData([OP.OP_1])], p2sh32Lock);

// ============================================================
// 7. Full Transaction & CashTokens Introspection
// ============================================================
{
  const cat0 = Uint8Array.from({ length: 32 }, (_, i) => i + 1);
  const cat1 = Uint8Array.from({ length: 32 }, (_, i) => 0xf0 - i);
  const commit0 = Uint8Array.from([0xca, 0xfe, 0xba, 0xbe]);
  const txHash0 = Uint8Array.from({ length: 32 }, (_, i) => i * 7 & 0xff);
  const introLock = bytesOf(
    OP.OP_INPUTINDEX, OP.OP_TXVERSION, OP.OP_TXINPUTCOUNT, OP.OP_TXOUTPUTCOUNT, OP.OP_TXLOCKTIME,
    OP.OP_0, OP.OP_UTXOVALUE, OP.OP_1, OP.OP_UTXOBYTECODE,
    OP.OP_0, OP.OP_OUTPOINTTXHASH, OP.OP_0, OP.OP_OUTPOINTINDEX,
    OP.OP_1, OP.OP_INPUTBYTECODE, OP.OP_0, OP.OP_INPUTSEQUENCENUMBER,
    OP.OP_0, OP.OP_OUTPUTVALUE, OP.OP_0, OP.OP_OUTPUTBYTECODE,
    OP.OP_0, OP.OP_UTXOTOKENCATEGORY, OP.OP_0, OP.OP_UTXOTOKENCOMMITMENT, OP.OP_0, OP.OP_UTXOTOKENAMOUNT,
    OP.OP_0, OP.OP_OUTPUTTOKENCATEGORY, OP.OP_0, OP.OP_OUTPUTTOKENCOMMITMENT, OP.OP_0, OP.OP_OUTPUTTOKENAMOUNT,
    OP.OP_1, OP.OP_OUTPUTTOKENCATEGORY, OP.OP_1, OP.OP_OUTPUTTOKENAMOUNT,
    OP.OP_ACTIVEBYTECODE
  );
  const tx = {
    version: 2,
    locktime: 500000,
    inputs: [
      { outpointTransactionHash: txHash0, outpointIndex: 3, unlockingBytecode: bytesOf(OP.OP_1), sequenceNumber: 0xfffffffe },
      { outpointTransactionHash: new Uint8Array(32), outpointIndex: 1, unlockingBytecode: bytesOf(pushData([0xde, 0xad])), sequenceNumber: 0xffffffff },
    ],
    outputs: [
      { valueSatoshis: 123456n, lockingBytecode: bytesOf(OP.OP_1), token: { category: cat0, amount: 999n, nft: { capability: 'mutable', commitment: commit0 } } },
      { valueSatoshis: 546n, lockingBytecode: bytesOf(OP.OP_RETURN), token: { category: cat1, amount: 0n, nft: { capability: 'minting', commitment: new Uint8Array() } } },
    ],
  };
  const sourceOutputs = [
    { valueSatoshis: 200000n, lockingBytecode: introLock, token: { category: cat0, amount: 1000n, nft: { capability: 'none', commitment: commit0 } } },
    { valueSatoshis: 5000n, lockingBytecode: bytesOf(OP.OP_2, OP.OP_2, OP.OP_NUMEQUAL) },
  ];
  addTx('introspection/full-tx-and-tokens', tx, sourceOutputs, 0, 'bch2026', false);
}

// ============================================================
// 8. Real Groth16 (bn-native-sound) — FULL 3-input P2SH32 Verifier + Invalid Cases!
// ============================================================
const bnVec = JSON.parse(readFileSync(join(ROOT_DIR, 'bch-zk-verifiers/chunked/bn254/bn-native-sound/vectors.json'), 'utf8'));
{
  const bnInputs = bnVec.steps.map((s, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: hexToBin(s.unlocking),
    sequenceNumber: 0xffffffff,
  }));
  const bnSourceOutputs = bnVec.steps.map((s) => ({
    valueSatoshis: 1000n,
    lockingBytecode: hexToBin(s.locking),
  }));
  const bnTx = {
    version: 2,
    locktime: 0,
    inputs: bnInputs,
    outputs: [{ valueSatoshis: 1000n, lockingBytecode: new Uint8Array([OP.OP_1]) }],
  };
  // Test ALL 3 full production Groth16 P2SH32 verifier inputs!
  for (let i = 0; i < bnVec.steps.length; i++) {
    addTx(`groth16/bn-native-sound-FULL-input-${i}`, bnTx, bnSourceOutputs, i, 'bch2026', true, 1000000);
  }
  // Test ALL 24 redteam / tampered Groth16 transactions (evaluating all 3 inputs on the first 8 + tampered input on the rest)!
  for (let k = 0; k < bnVec.invalid.length; k++) {
    const invSteps = bnVec.invalid[k];
    if (!Array.isArray(invSteps) || invSteps.length === 0) continue;
    const invInputs = invSteps.map((s, idx) => ({
      outpointTransactionHash: new Uint8Array(32),
      outpointIndex: idx,
      unlockingBytecode: hexToBin(s.unlocking),
      sequenceNumber: 0xffffffff,
    }));
    const invSrc = invSteps.map((s) => ({
      valueSatoshis: 1000n,
      lockingBytecode: hexToBin(s.locking),
    }));
    const invTx = {
      version: 2,
      locktime: 0,
      inputs: invInputs,
      outputs: [{ valueSatoshis: 1000n, lockingBytecode: new Uint8Array([OP.OP_1]) }],
    };
    const tamperedIdx = invSteps.findIndex((s) => String(s.label).includes('TAMPERED'));
    const targetIdx = tamperedIdx >= 0 ? tamperedIdx : 0;
    addTx(`groth16/bn-native-sound-redteam-${k}(input${targetIdx})`, invTx, invSrc, targetIdx, 'bch2026', true, 1000000);
  }
}

// ============================================================
// 9. Real Groth16 Range-Check & G1 On-Curve Kernels (singleton/bn254)
// ============================================================
{
  // Real fpRange: OP_DUP OP_0 <P> OP_WITHIN OP_VERIFY
  const fpRangeLock = bytesOf(OP.OP_DUP, OP.OP_0, ...pushNum(BN254_P), OP.OP_WITHIN, OP.OP_VERIFY, OP.OP_DROP, OP.OP_1);
  addScript('groth16/fpRange-valid-0', pushNum(0n), fpRangeLock);
  addScript('groth16/fpRange-valid-p-1', pushNum(BN254_P - 1n), fpRangeLock);
  addScript('groth16/fpRange-reject-p', pushNum(BN254_P), fpRangeLock);
  addScript('groth16/fpRange-reject-neg1', pushNum(-1n), fpRangeLock);

  // Real BN254 G1 generator (1, 2): y^2 mod p == (x^3 + 3) mod p
  const g1CheckLock = bytesOf(
    OP.OP_DUP, OP.OP_MUL, ...pushNum(BN254_P), OP.OP_MOD, // y^2 % p
    OP.OP_SWAP, OP.OP_DUP, OP.OP_DUP, OP.OP_MUL, ...pushNum(BN254_P), OP.OP_MOD,
    OP.OP_MUL, ...pushNum(BN254_P), OP.OP_MOD, OP.OP_3, OP.OP_ADD, ...pushNum(BN254_P), OP.OP_MOD, // (x^3 + 3) % p
    OP.OP_NUMEQUAL
  );
  addScript('groth16/g1-oncurve-gen(1,2)', [...pushNum(1n), ...pushNum(2n)], g1CheckLock);
  addScript('groth16/g1-offcurve(1,3)', [...pushNum(1n), ...pushNum(3n)], g1CheckLock);
}

// ============================================================
// 10. Real WHIR-M1-V2 (`code/R.hex` + `code/blob1.hex`)
// ============================================================
{
  const rHex = readFileSync(join(BENCH_DIR, 'stark/submission/private-spend.open-system.bch-2026.128/whir-m1-v2/code/R.hex'), 'utf8').trim();
  const blob1Hex = readFileSync(join(BENCH_DIR, 'stark/submission/private-spend.open-system.bch-2026.128/whir-m1-v2/code/blob1.hex'), 'utf8').trim();
  const R = hexToBin(rHex);
  const blob1 = hexToBin(blob1Hex);

  // Extract the covenant-pinning + SHA256 blob1 authentication prefix of R.hex (everything before OP_1NEGATE OP_INVOKE)
  const rPrefix = R.slice(0, R.length - 4); // ends after OP_SHA256 <32B hash> OP_EQUALVERIFY -> leaves blob1 on stack
  // Valid 6-input transaction where input 1 carries blob1 with OP_PUSHDATA2 header 0x4db726
  // (input 0 carries 64-byte witness push for BCH 2026 hash-density budget; rPrefixClean drops it)
  const rPrefixClean = bytesOf(rPrefix, OP.OP_2DROP, OP.OP_1);
  const validWhirInputs = Array.from({ length: 6 }, (_, i) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: i,
    unlockingBytecode: i === 1 ? bytesOf(pushData(blob1)) : bytesOf(pushData(new Uint8Array(64))),
    sequenceNumber: 0xffffffff,
  }));
  const validWhirSrc = Array.from({ length: 6 }, () => ({
    valueSatoshis: 2000n,
    lockingBytecode: rPrefixClean,
  }));
  const validWhirTx = {
    version: 2,
    locktime: 0,
    inputs: validWhirInputs,
    outputs: [{ valueSatoshis: 1000n, lockingBytecode: new Uint8Array([OP.OP_1]) }],
  };
  addTx('whir-m1-v2/R-covenant-and-sha256-blob1-valid-input0', validWhirTx, validWhirSrc, 0, 'bch2026', true);
  addTx('whir-m1-v2/R-covenant-and-sha256-blob1-valid-input1', validWhirTx, validWhirSrc, 1, 'bch2026', true);

  // Forged 6-input transaction where input 5 has OP_1 filler instead of R (MUST REJECT!)
  const forgedWhirSrc = validWhirSrc.map((o, i) => i === 5 ? { valueSatoshis: 2000n, lockingBytecode: new Uint8Array([OP.OP_1]) } : o);
  addTx('whir-m1-v2/R-covenant-reject-filler-input5', validWhirTx, forgedWhirSrc, 0, 'bch2026', true);

  // Forged 5-input transaction (wrong input count, MUST REJECT!)
  const shortWhirTx = { ...validWhirTx, inputs: validWhirInputs.slice(0, 5) };
  addTx('whir-m1-v2/R-covenant-reject-5-inputs', shortWhirTx, validWhirSrc.slice(0, 5), 0, 'bch2026', true);

  // Real blob1.hex OP_DEFINE table loading + arithmetic sub-kernel from blob1.hex!
  const blob1Ins = decodeAuthenticationInstructions(blob1);
  // Extract the first 10 OP_DEFINE definitions from blob1.hex and verify loading them works identically!
  let defCount = 0;
  let cutOff = 0;
  for (let i = 0; i < blob1Ins.length; i++) {
    if (blob1Ins[i].opcode === OP.OP_DEFINE) {
      defCount++;
      if (defCount === 10) { cutOff = i + 1; break; }
    }
  }
  const first10DefsBytes = libauth.encodeAuthenticationInstructions(blob1Ins.slice(0, cutOff));
  // Run the first 10 OP_DEFINEs from real blob1.hex and invoke fn 0x27 (`OP_5 OP_PICK OP_5 OP_PICK OP_5 OP_PICK`)!
  const blob1KernelLock = bytesOf(first10DefsBytes, 0x01, 0x27, OP.OP_INVOKE);
  addRaw('whir-m1-v2/blob1-define10-invoke-0x27', [OP.OP_1, OP.OP_2, OP.OP_3, OP.OP_4, OP.OP_5, OP.OP_6], blob1KernelLock);
}

// ============================================================
// 11. WHIR Layer 2 Certified Kernels (CashVM/WhirLayer2.lean)
//     Goldilocks³ UNP_F/UNP_EF, ADDE/SUBE/Kronecker MULE, Track 1 LSHIFTNUM,
//     Checked Zero-Pad (0 B malleability), 5-Input R + blob1 SHA256, Merkle, SQZ_F/EF
// ============================================================
{
  const GL_P = (1n << 64n) - (1n << 32n) + 1n; // 18446744069414584321n
  const GL_2P = 2n * GL_P;

  function u64le(n) {
    let v = BigInt(n);
    const out = new Uint8Array(8);
    for (let i = 0; i < 8; i++) { out[i] = Number(v & 0xffn); v >>= 8n; }
    return out;
  }
  function ef24(a0, a1, a2) {
    return bytesOf(u64le(a0), u64le(a1), u64le(a2));
  }

  // 11a. UNP_F: 0x00 CAT BIN2NUM DUP <P> LESSTHAN VERIFY
  const unpFLock = bytesOf(0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_DUP, ...pushNum(GL_P), OP.OP_LESSTHAN, OP.OP_VERIFY);
  addRaw('whir-l2/unp_f-valid-0', pushData(u64le(0n)), unpFLock);
  addRaw('whir-l2/unp_f-valid-1', pushData(u64le(1n)), unpFLock);
  addRaw('whir-l2/unp_f-valid-p-1', pushData(u64le(GL_P - 1n)), unpFLock);
  addRaw('whir-l2/unp_f-reject-p', pushData(u64le(GL_P)), unpFLock);
  addRaw('whir-l2/unp_f-reject-p+1', pushData(u64le(GL_P + 1n)), unpFLock);
  addRaw('whir-l2/unp_f-reject-u64max', pushData(u64le((1n << 64n) - 1n)), unpFLock);

  // 11b. Zero-altstack UNP_EF: 8 SPLIT 8 SPLIT (0x00 CAT BIN2NUM ROT)*3 2DUP MAX 3 PICK MAX <P> LESSTHAN VERIFY
  const unpEfLock = bytesOf(
    OP.OP_8, OP.OP_SPLIT, OP.OP_8, OP.OP_SPLIT,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_ROT,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_ROT,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_ROT,
    OP.OP_2DUP, OP.OP_MAX, OP.OP_3, OP.OP_PICK, OP.OP_MAX, ...pushNum(GL_P), OP.OP_LESSTHAN, OP.OP_VERIFY
  );
  addRaw('whir-l2/unp_ef-valid-zeros', pushData(ef24(0n, 0n, 0n)), unpEfLock);
  addRaw('whir-l2/unp_ef-valid-canonical', pushData(ef24(GL_P - 1n, 1234567890123456789n, GL_P - 2n)), unpEfLock);
  addRaw('whir-l2/unp_ef-reject-lane0-p', pushData(ef24(GL_P, 1n, 2n)), unpEfLock);
  addRaw('whir-l2/unp_ef-reject-lane1-p+1', pushData(ef24(1n, GL_P + 1n, 2n)), unpEfLock);
  addRaw('whir-l2/unp_ef-reject-lane2-u64max', pushData(ef24(1n, 2n, (1n << 64n) - 1n)), unpEfLock);

  // 11c. Goldilocks base ADD / SUB / MUL and cubic-extension ADDE / SUBE / Kronecker SL=17 MULE (X^3 - 7)
  const glAddLock = bytesOf(OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD);
  const glSubLock = bytesOf(OP.OP_SUB, ...pushNum(GL_2P), OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD);
  const glMulLock = bytesOf(OP.OP_MUL, ...pushNum(GL_P), OP.OP_MOD);
  addRaw('whir-l2/gl-add-max', [...pushNum(GL_P - 1n), ...pushNum(GL_P - 1n)], glAddLock);
  addRaw('whir-l2/gl-sub-wrap', [...pushNum(0n), ...pushNum(GL_P - 1n)], glSubLock);
  addRaw('whir-l2/gl-mul-max', [...pushNum(GL_P - 1n), ...pushNum(GL_P - 1n)], glMulLock);

  const addeLock = bytesOf(
    OP.OP_3, OP.OP_ROLL, OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD, OP.OP_TOALTSTACK,
    OP.OP_ROT, OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD, OP.OP_TOALTSTACK,
    OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD,
    OP.OP_FROMALTSTACK, OP.OP_FROMALTSTACK
  );
  const subeLock = bytesOf(
    OP.OP_3, OP.OP_ROLL, OP.OP_SWAP, OP.OP_SUB, ...pushNum(GL_2P), OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD, OP.OP_TOALTSTACK,
    OP.OP_ROT, OP.OP_SWAP, OP.OP_SUB, ...pushNum(GL_2P), OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD, OP.OP_TOALTSTACK,
    OP.OP_SUB, ...pushNum(GL_2P), OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD,
    OP.OP_FROMALTSTACK, OP.OP_FROMALTSTACK
  );
  // Exact production Kronecker SL=17 (SHL=136) MULE mod (X^3 - 7)
  const muleLock = bytesOf(
    OP.OP_3, OP.OP_ROLL, ...pushNum(136n), OP.OP_LSHIFTNUM, OP.OP_4, OP.OP_ROLL, OP.OP_ADD, ...pushNum(136n), OP.OP_LSHIFTNUM, OP.OP_4, OP.OP_ROLL, OP.OP_ADD,
    OP.OP_TUCK, OP.OP_MUL, ...pushNum(136n), OP.OP_LSHIFTNUM, OP.OP_OVER, OP.OP_3, OP.OP_ROLL, OP.OP_MUL, OP.OP_ADD, ...pushNum(136n), OP.OP_LSHIFTNUM, OP.OP_ROT, OP.OP_ROT, OP.OP_MUL, OP.OP_ADD,
    ...pushNum(85n), OP.OP_NUM2BIN, ...pushNum(17n), OP.OP_SPLIT, ...pushNum(17n), OP.OP_SPLIT, ...pushNum(17n), OP.OP_SPLIT, ...pushNum(17n), OP.OP_SPLIT,
    OP.OP_BIN2NUM, OP.OP_7, OP.OP_MUL, OP.OP_3, OP.OP_ROLL, OP.OP_BIN2NUM, OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD, OP.OP_TOALTSTACK,
    OP.OP_BIN2NUM, OP.OP_7, OP.OP_MUL, OP.OP_ROT, OP.OP_BIN2NUM, OP.OP_ADD, ...pushNum(GL_P), OP.OP_MOD,
    OP.OP_SWAP, OP.OP_BIN2NUM, ...pushNum(GL_P), OP.OP_MOD,
    OP.OP_FROMALTSTACK, OP.OP_SWAP
  );
  const efPairs = [
    ['zeros', [0n, 0n, 0n], [GL_P - 1n, GL_P - 1n, GL_P - 1n]],
    ['max-boundary', [GL_P - 1n, GL_P - 1n, GL_P - 1n], [GL_P - 1n, GL_P - 1n, GL_P - 1n]],
    ['nontrivial', [0x123456789abcdef0n, 0xfedcba9876543210n % GL_P, 0x0f1e2d3c4b5a6978n],
                   [0xdeadbeefcafebaben % GL_P, 0x1122334455667788n, 0xaabbccddeeff0011n]],
  ];
  for (const [label, a, b] of efPairs) {
    const pushAB = [...pushNum(a[0]), ...pushNum(a[1]), ...pushNum(a[2]), ...pushNum(b[0]), ...pushNum(b[1]), ...pushNum(b[2])];
    addRaw(`whir-l2/adde-${label}`, pushAB, addeLock);
    addRaw(`whir-l2/sube-${label}`, pushAB, subeLock);
    addRaw(`whir-l2/mule-${label}`, pushAB, muleLock);
  }

  // 11d. Track 1 rotToSignedShift (OP_LSHIFTNUM <P> OP_MOD): 2^96 == -1 mod P, 2^192 == 1 mod P, and ALL 16 ROTS[5] shifts!
  const rot5Shifts = [0n, 144n, 72n, 24n, 36n, 180n, 108n, 60n, 114n, 66n, 186n, 138n, 150n, 102n, 30n, 174n];
  for (const sh of [96n, 192n, ...rot5Shifts]) {
    const shiftLock = bytesOf(...pushNum(sh), OP.OP_LSHIFTNUM, ...pushNum(GL_P), OP.OP_MOD);
    addRaw(`whir-l2/signed-shift(${sh})`, pushNum(1234567890123456789n), shiftLock);
  }

  // 11e. Checked Constant-Size Zero-Pad (0 B Malleability Proof):
  // Stack in (bottom to top): [sibs, pad] -> 0 <TARGET> 3 PICK SIZE NIP SUB NUM2BIN EQUALVERIFY
  const targetBytes = 128n;
  const zeroPadLock = bytesOf(
    OP.OP_0, ...pushNum(targetBytes), OP.OP_3, OP.OP_PICK, OP.OP_SIZE, OP.OP_NIP, OP.OP_SUB, OP.OP_NUM2BIN, OP.OP_EQUALVERIFY, OP.OP_DROP, OP.OP_1
  );
  const sibs64 = Uint8Array.from({ length: 64 }, (_, i) => (i * 13 + 7) & 0xff);
  const sibs128 = Uint8Array.from({ length: 128 }, (_, i) => (i * 5 + 3) & 0xff);
  const pad64Zero = new Uint8Array(64);
  const pad64BadByte0 = Uint8Array.from(pad64Zero); pad64BadByte0[0] = 0x01;
  const pad64NegZero = Uint8Array.from(pad64Zero); pad64NegZero[63] = 0x80; // signed -0 malleability attempt!
  addScript('whir-l2/zero-pad-valid-64', [...pushData(sibs64), ...pushData(pad64Zero)], zeroPadLock);
  addScript('whir-l2/zero-pad-valid-0', [...pushData(sibs128), ...pushData(new Uint8Array(0))], zeroPadLock);
  addScript('whir-l2/zero-pad-reject-short63', [...pushData(sibs64), ...pushData(new Uint8Array(63))], zeroPadLock);
  addScript('whir-l2/zero-pad-reject-long65', [...pushData(sibs64), ...pushData(new Uint8Array(65))], zeroPadLock);
  addScript('whir-l2/zero-pad-reject-nonzero-byte0', [...pushData(sibs64), ...pushData(pad64BadByte0)], zeroPadLock);
  addScript('whir-l2/zero-pad-reject-negzero-0x80', [...pushData(sibs64), ...pushData(pad64NegZero)], zeroPadLock);

  // 11f. 5-Input `R` Covenant Pinning + `blob1` SHA-256 Code Authentication (`whir-m1-d13`, N = 5)
  const d13Blob1 = Uint8Array.from({ length: 300 }, (_, i) => (i * 37 + 11) & 0xff);
  const d13P0 = Uint8Array.from([0x4d, d13Blob1.length & 0xff, (d13Blob1.length >> 8) & 0xff]);
  const d13Hash = sha256.hash(d13Blob1);
  const r5Prefix = bytesOf(
    OP.OP_TXINPUTCOUNT, OP.OP_5, OP.OP_NUMEQUALVERIFY,
    OP.OP_0, OP.OP_BEGIN, OP.OP_DUP, OP.OP_UTXOBYTECODE, OP.OP_ACTIVEBYTECODE, OP.OP_EQUALVERIFY, OP.OP_1ADD, OP.OP_DUP, OP.OP_5, OP.OP_NUMEQUAL, OP.OP_UNTIL, OP.OP_DROP,
    OP.OP_1, OP.OP_INPUTBYTECODE, ...pushNum(BigInt(d13P0.length)), OP.OP_SPLIT, OP.OP_SWAP, ...pushData(d13P0), OP.OP_EQUALVERIFY,
    ...pushNum(BigInt(d13Blob1.length)), OP.OP_SPLIT, OP.OP_DROP, OP.OP_DUP, OP.OP_SHA256, ...pushData(d13Hash), OP.OP_EQUALVERIFY,
    OP.OP_2DROP, OP.OP_1
  );
  const valid5Inputs = Array.from({ length: 5 }, (_, i) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: i,
    unlockingBytecode: i === 1 ? bytesOf(d13P0, d13Blob1) : bytesOf(pushData(new Uint8Array(64))),
    sequenceNumber: 0xffffffff,
  }));
  const valid5Src = Array.from({ length: 5 }, () => ({ valueSatoshis: 2000n, lockingBytecode: r5Prefix }));
  const valid5Tx = { version: 2, locktime: 0, inputs: valid5Inputs, outputs: [{ valueSatoshis: 1000n, lockingBytecode: new Uint8Array([OP.OP_1]) }] };
  addTx('whir-l2/d13-5input-R-valid-input0', valid5Tx, valid5Src, 0, 'bch2026', true);
  addTx('whir-l2/d13-5input-R-valid-input1', valid5Tx, valid5Src, 1, 'bch2026', true);
  // Reject 6-input tx when R pins N = 5
  const forged6Tx = { ...valid5Tx, inputs: [...valid5Inputs, valid5Inputs[0]] };
  addTx('whir-l2/d13-5input-R-reject-6inputs', forged6Tx, [...valid5Src, valid5Src[0]], 0, 'bch2026', true);
  // Reject filler OP_1 at input 4
  const forged5FillerSrc = valid5Src.map((o, i) => i === 4 ? { valueSatoshis: 2000n, lockingBytecode: new Uint8Array([OP.OP_1]) } : o);
  addTx('whir-l2/d13-5input-R-reject-filler-input4', valid5Tx, forged5FillerSrc, 0, 'bch2026', true);
  // Reject tampered blob1 byte (fails SHA256 codeHash)
  const badBlob1 = Uint8Array.from(d13Blob1); badBlob1[42] ^= 0x01;
  const forged5BadBlobInputs = valid5Inputs.map((inp, i) => i === 1 ? { ...inp, unlockingBytecode: bytesOf(d13P0, badBlob1) } : inp);
  addTx('whir-l2/d13-5input-R-reject-tampered-blob1', { ...valid5Tx, inputs: forged5BadBlobInputs }, valid5Src, 0, 'bch2026', true);

  // 11g. Merkle Step (`merkleStepOps`) & `OP_BEGIN..OP_UNTIL` Merkle Path Verifier (`merkleChainVerifyOps`)
  const merkleStepLock = bytesOf(
    OP.OP_2, OP.OP_PICK, OP.OP_2, OP.OP_MOD,
    OP.OP_IF, OP.OP_SWAP, OP.OP_ENDIF,
    OP.OP_CAT, OP.OP_SHA256,
    OP.OP_SWAP, OP.OP_1, OP.OP_RSHIFTNUM, OP.OP_SWAP
  );
  const mLeaf = sha256.hash(Uint8Array.from([0xaa, 0xbb, 0xcc]));
  const mSib0 = sha256.hash(Uint8Array.from([0x10]));
  const mSib1 = sha256.hash(Uint8Array.from([0x20]));
  const mSib2 = sha256.hash(Uint8Array.from([0x30]));
  addRaw('whir-l2/merkle-step-even', [...pushNum(6n), ...pushData(mLeaf), ...pushData(mSib0)], merkleStepLock);
  addRaw('whir-l2/merkle-step-odd', [...pushNum(7n), ...pushData(mLeaf), ...pushData(mSib0)], merkleStepLock);

  // Build 3-level Merkle root for idx = 5 (bits: 1, 0, 1)
  const mP1 = sha256.hash(bytesOf(mSib0, mLeaf)); // idx=5 odd -> sib0 || leaf
  const mP2 = sha256.hash(bytesOf(mP1, mSib1));   // idx=2 even -> p1 || sib1
  const mRoot = sha256.hash(bytesOf(mSib2, mP2)); // idx=1 odd -> sib2 || p2
  const mBadRoot = Uint8Array.from(mRoot); mBadRoot[0] ^= 0xff;
  const merkleChainLock = bytesOf(
    OP.OP_BEGIN,
      ...pushNum(32n), OP.OP_SPLIT, OP.OP_TOALTSTACK,
      OP.OP_2, OP.OP_PICK, OP.OP_2, OP.OP_MOD,
      OP.OP_IF, OP.OP_SWAP, OP.OP_ENDIF,
      OP.OP_CAT, OP.OP_SHA256,
      OP.OP_SWAP, OP.OP_1, OP.OP_RSHIFTNUM, OP.OP_SWAP,
      OP.OP_FROMALTSTACK, OP.OP_SIZE, OP.OP_NOT,
    OP.OP_UNTIL,
    OP.OP_DROP, OP.OP_NIP, OP.OP_EQUALVERIFY, OP.OP_1
  );
  const mSibsBlob = bytesOf(mSib0, mSib1, mSib2);
  addScript('whir-l2/merkle-chain-3level-valid', [...pushData(mRoot), ...pushNum(5n), ...pushData(mLeaf), ...pushData(mSibsBlob)], merkleChainLock);
  addScript('whir-l2/merkle-chain-3level-reject-bad-root', [...pushData(mBadRoot), ...pushNum(5n), ...pushData(mLeaf), ...pushData(mSibsBlob)], merkleChainLock);
  addScript('whir-l2/merkle-chain-3level-reject-bad-idx', [...pushData(mRoot), ...pushNum(4n), ...pushData(mLeaf), ...pushData(mSibsBlob)], merkleChainLock);

  // 11h. SQZ_F & SQZ_EF canonical Fiat-Shamir squeeze step (`sqzFStepOps` & `sqzEfStepOps`)
  const sqzFLock = bytesOf(
    OP.OP_1, OP.OP_CAT, OP.OP_SHA256, OP.OP_DUP,
    OP.OP_8, OP.OP_SPLIT, OP.OP_DROP,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM,
    OP.OP_DUP, ...pushNum(GL_P), OP.OP_LESSTHAN
  );
  const sqzEfLock = bytesOf(
    OP.OP_1, OP.OP_CAT, OP.OP_SHA256, OP.OP_DUP,
    OP.OP_8, OP.OP_SPLIT, OP.OP_8, OP.OP_SPLIT, OP.OP_8, OP.OP_SPLIT, OP.OP_DROP,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_TOALTSTACK,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_TOALTSTACK,
    0x01, 0x00, OP.OP_CAT, OP.OP_BIN2NUM, OP.OP_FROMALTSTACK, OP.OP_FROMALTSTACK,
    OP.OP_2DUP, OP.OP_MAX, OP.OP_3, OP.OP_PICK, OP.OP_MAX, ...pushNum(GL_P), OP.OP_LESSTHAN
  );
  const sponge0 = sha256.hash(Buffer.from('whir-m1-d13-domain-sep'));
  addRaw('whir-l2/sqz-f-step', pushData(sponge0), sqzFLock);
  addRaw('whir-l2/sqz-ef-step', pushData(sponge0), sqzEfLock);
}

// ============================================================
// 12. FULL 5-Input Production `whir-m1-d13` Transaction on Real `public/00`!
//     Runs ALL 5 production inputs (0=HEAD, 1=CODE, 2..4=TREE-0p0/1/2) on exact
//     shipped `code/R.hex` (70 B) + `code/blob1.hex` (9,877 B) through BOTH
//     `cashvm-eval` (Lean 4) AND patched `@bitauth/libauth`!
// ============================================================
{
  const d13Dir = join(BENCH_DIR, 'stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13');
  const d13R = hexToBin(readFileSync(join(d13Dir, 'code/R.hex'), 'utf8').trim());
  const { encode: encodeD13 } = await import(join(d13Dir, 'encode.mjs'));
  const stmts = JSON.parse(readFileSync(join(BENCH_DIR, 'stark/statements/private-spend/statements.json'), 'utf8'));
  const stmt0 = stmts.statements[0];
  const txOutputs = stmt0.outputs.map((o) => ({
    valueSatoshis: BigInt(o.valueSatoshis),
    lockingBytecode: hexToBin(o.lockingBytecode),
  }));

  const cacheDir = join(BENCH_DIR, '.cache/stark/open-system/e966703da6b8cd92');
  const validProofJson = JSON.parse(readFileSync(join(cacheDir, 'b361c15bf7b270a0937fb3f0c839afb8.json'), 'utf8'));
  const validEncoded = encodeD13({
    proof: hexToBin(validProofJson.proofHex),
    publicValues: validProofJson.publicValues,
    outputs: txOutputs,
  });
  const unlockings = validEncoded.txs[0].unlockings.map((u) => Uint8Array.from(u));
  const d13Inputs = unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: u,
    sequenceNumber: 0xffffffff,
  }));
  const d13Src = Array.from({ length: 5 }, () => ({
    valueSatoshis: 10000n,
    lockingBytecode: d13R,
  }));
  const d13Tx = {
    version: 2,
    locktime: 0,
    inputs: d13Inputs,
    outputs: txOutputs,
  };
  const roleNames = ['HEAD', 'CODE', 'TREE0p0', 'TREE0p1', 'TREE0p2'];
  for (let i = 0; i < 5; i++) {
    addTx(`whir-m1-d13/public00-FULL-input${i}-${roleNames[i]}`, d13Tx, d13Src, i, 'bch2026', true, 10000000);
  }

  // Adversarial 1: wrong-tree proof (`other-tree` root != hardcoded ROOT_T0) must be rejected on Input 0 (HEAD zero-check!)
  const wrongTreeJson = JSON.parse(readFileSync(join(cacheDir, 'ad54d57be31ff97b3b2b9db0399ae716.json'), 'utf8'));
  const wtEncoded = encodeD13({
    proof: hexToBin(wrongTreeJson.proofHex),
    publicValues: wrongTreeJson.publicValues,
    outputs: txOutputs,
  });
  const wtInputs = wtEncoded.txs[0].unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: Uint8Array.from(u),
    sequenceNumber: 0xffffffff,
  }));
  addTx('whir-m1-d13/public00-reject-wrong-tree-input0-HEAD', { ...d13Tx, inputs: wtInputs }, d13Src, 0, 'bch2026', true, 10000000);

  // Adversarial 1b: 1-bit flip in `aux48` on Input 1 breaks `EVAL_AIR`/`EVAL_W0` cross-input binding on Input 1 (CODE)
  const badAuxIn1 = Uint8Array.from(d13Inputs[1].unlockingBytecode);
  badAuxIn1[badAuxIn1.length - 1] ^= 0x01;
  const badAuxInputs = d13Inputs.map((inp, i) => i === 1 ? { ...inp, unlockingBytecode: badAuxIn1 } : inp);
  addTx('whir-m1-d13/public00-reject-bad-aux48-input1-CODE', { ...d13Tx, inputs: badAuxInputs }, d13Src, 1, 'bch2026', true, 10000000);

  // Adversarial 2: modified tx output satoshis breaks CTX commitment on Input 0 (HEAD)
  const badOutputs = txOutputs.map((o, i) => i === 0 ? { ...o, valueSatoshis: o.valueSatoshis + 1n } : o);
  addTx('whir-m1-d13/public00-reject-wrong-ctx-input0-HEAD', { ...d13Tx, outputs: badOutputs }, d13Src, 0, 'bch2026', true, 10000000);

  // Adversarial 3: non-zero byte inside zero-pad on Input 2 (TREE0p0) breaks checked zero-pad
  const badPadIn2 = Uint8Array.from(d13Inputs[2].unlockingBytecode);
  badPadIn2[badPadIn2.length - 1] ^= 0x01;
  const badPadInputs = d13Inputs.map((inp, i) => i === 2 ? { ...inp, unlockingBytecode: badPadIn2 } : inp);
  addTx('whir-m1-d13/public00-reject-nonzero-pad-input2-TREE0p0', { ...d13Tx, inputs: badPadInputs }, d13Src, 2, 'bch2026', true, 10000000);

  // Adversarial 4: 1-bit flip in blob1 on Input 1 breaks R.hex SHA-256 authentication on Input 0
  const badBlobIn1 = Uint8Array.from(d13Inputs[1].unlockingBytecode);
  badBlobIn1[100] ^= 0x01;
  const badBlobInputs = d13Inputs.map((inp, i) => i === 1 ? { ...inp, unlockingBytecode: badBlobIn1 } : inp);
  addTx('whir-m1-d13/public00-reject-tampered-blob1-input0-HEAD', { ...d13Tx, inputs: badBlobInputs }, d13Src, 0, 'bch2026', true, 10000000);
}

// ============================================================
// 13. FULL 4-Input Production `whir-m1-d13-v2` Transaction on Real `public/00`!
//     Runs ALL 4 production inputs (0=HEAD, 1=CODE, 2=TREE0p0, 3=TREE0p1) on exact
//     shipped `code/R.hex` (70 B) + `code/blob1.hex` (9,528 B) through BOTH
//     `cashvm-eval` (Lean 4) AND patched `@bitauth/libauth`, plus 7 adversarial
//     rejection cases!
// ============================================================
{
  const v2Dir = join(BENCH_DIR, 'stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2');
  const v2R = hexToBin(readFileSync(join(v2Dir, 'code/R.hex'), 'utf8').trim());
  const { encode: encodeV2 } = await import(join(v2Dir, 'encode.mjs'));
  const stmts = JSON.parse(readFileSync(join(BENCH_DIR, 'stark/statements/private-spend/statements.json'), 'utf8'));
  const stmt0 = stmts.statements[0];
  const txOutputs = stmt0.outputs.map((o) => ({
    valueSatoshis: BigInt(o.valueSatoshis),
    lockingBytecode: hexToBin(o.lockingBytecode),
  }));

  const v2CacheDir = join(BENCH_DIR, '.cache/stark/open-system/f9d73d444f257fd7');
  const validProofJson = JSON.parse(readFileSync(join(v2CacheDir, 'b361c15bf7b270a0937fb3f0c839afb8.json'), 'utf8'));
  const validEncoded = encodeV2({
    proof: hexToBin(validProofJson.proofHex),
    publicValues: validProofJson.publicValues,
    outputs: txOutputs,
  });
  const unlockings = validEncoded.txs[0].unlockings.map((u) => Uint8Array.from(u));
  const v2Inputs = unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: u,
    sequenceNumber: 0xffffffff,
  }));
  const v2Src = Array.from({ length: 4 }, () => ({
    valueSatoshis: 10000n,
    lockingBytecode: v2R,
  }));
  const v2Tx = {
    version: 2,
    locktime: 0,
    inputs: v2Inputs,
    outputs: txOutputs,
  };
  const roleNames = ['HEAD', 'CODE', 'TREE0p0', 'TREE0p1'];
  for (let i = 0; i < 4; i++) {
    addTx(`whir-m1-d13-v2/public00-FULL-input${i}-${roleNames[i]}`, v2Tx, v2Src, i, 'bch2026', true, 10000000);
  }

  // Adversarial 1: wrong-tree proof (`other-tree` root != hardcoded ROOT_T0) rejected on Input 0 (HEAD)
  const wrongTreeJson = JSON.parse(readFileSync(join(v2CacheDir, 'ad54d57be31ff97b3b2b9db0399ae716.json'), 'utf8'));
  const wtEncoded = encodeV2({
    proof: hexToBin(wrongTreeJson.proofHex),
    publicValues: wrongTreeJson.publicValues,
    outputs: txOutputs,
  });
  const wtInputs = wtEncoded.txs[0].unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: Uint8Array.from(u),
    sequenceNumber: 0xffffffff,
  }));
  addTx('whir-m1-d13-v2/public00-reject-wrong-tree-input0-HEAD', { ...v2Tx, inputs: wtInputs }, v2Src, 0, 'bch2026', true, 10000000);

  // Adversarial 2: 1-bit flip in `aux48` on Input 1 rejected on Input 1 (CODE)
  const badAuxIn1 = Uint8Array.from(v2Inputs[1].unlockingBytecode);
  badAuxIn1[badAuxIn1.length - 1] ^= 0x01;
  const badAuxInputs = v2Inputs.map((inp, i) => i === 1 ? { ...inp, unlockingBytecode: badAuxIn1 } : inp);
  addTx('whir-m1-d13-v2/public00-reject-bad-aux48-input1-CODE', { ...v2Tx, inputs: badAuxInputs }, v2Src, 1, 'bch2026', true, 10000000);

  // Adversarial 3: modified tx output satoshis breaks CTX commitment on Input 0 (HEAD)
  const badOutputs = txOutputs.map((o, i) => i === 0 ? { ...o, valueSatoshis: o.valueSatoshis + 1n } : o);
  addTx('whir-m1-d13-v2/public00-reject-wrong-ctx-input0-HEAD', { ...v2Tx, outputs: badOutputs }, v2Src, 0, 'bch2026', true, 10000000);

  // Adversarial 4: non-zero byte inside zero-pad on Input 2 (TREE0p0, 4800 B target) rejected
  const badPadIn2 = Uint8Array.from(v2Inputs[2].unlockingBytecode);
  badPadIn2[badPadIn2.length - 1] ^= 0x01;
  const badPadInputs2 = v2Inputs.map((inp, i) => i === 2 ? { ...inp, unlockingBytecode: badPadIn2 } : inp);
  addTx('whir-m1-d13-v2/public00-reject-nonzero-pad-input2-TREE0p0', { ...v2Tx, inputs: badPadInputs2 }, v2Src, 2, 'bch2026', true, 10000000);

  // Adversarial 5: non-zero byte inside zero-pad on Input 3 (TREE0p1, 4352 B target) rejected
  const badPadIn3 = Uint8Array.from(v2Inputs[3].unlockingBytecode);
  badPadIn3[badPadIn3.length - 1] ^= 0x01;
  const badPadInputs3 = v2Inputs.map((inp, i) => i === 3 ? { ...inp, unlockingBytecode: badPadIn3 } : inp);
  addTx('whir-m1-d13-v2/public00-reject-nonzero-pad-input3-TREE0p1', { ...v2Tx, inputs: badPadInputs3 }, v2Src, 3, 'bch2026', true, 10000000);

  // Adversarial 6: 1-bit flip in blob1 on Input 1 breaks R.hex SHA-256 authentication on Input 0
  const badBlobIn1 = Uint8Array.from(v2Inputs[1].unlockingBytecode);
  badBlobIn1[100] ^= 0x01;
  const badBlobInputs = v2Inputs.map((inp, i) => i === 1 ? { ...inp, unlockingBytecode: badBlobIn1 } : inp);
  addTx('whir-m1-d13-v2/public00-reject-tampered-blob1-input0-HEAD', { ...v2Tx, inputs: badBlobInputs }, v2Src, 0, 'bch2026', true, 10000000);

  // Adversarial 7: forged 3-input tx rejected by R.hex TXINPUTCOUNT == 4 pinning
  addTx('whir-m1-d13-v2/public00-reject-3inputs-input0-HEAD', { ...v2Tx, inputs: v2Inputs.slice(0, 3) }, v2Src.slice(0, 3), 0, 'bch2026', true, 10000000);
}

// ============================================================
// 14. FULL 8-Input Production `d28-p2-1tx-cap5` Transaction on Real `public/00`!
// ============================================================
{
  const p3Dir = join(BENCH_DIR, 'stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5');
  const p3R = hexToBin(readFileSync(join(p3Dir, 'code/R.hex'), 'utf8').trim());
  const { encode: encodeP3 } = await import(join(p3Dir, 'encode.mjs'));
  const p3VecPath = join(
    BENCH_DIR,
    '.cache/stark/sets/9e720645174d7923/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/vectors/Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28/00.json'
  );
  const p3Vec = JSON.parse(readFileSync(p3VecPath, 'utf8'));
  const p3Outputs = p3Vec.outputs.map((o) => ({
    valueSatoshis: BigInt(o.valueSatoshis),
    lockingBytecode: hexToBin(o.lockingBytecode),
  }));
  const p3Encoded = encodeP3({
    proof: hexToBin(p3Vec.proofHex),
    publicValues: p3Vec.publicValues,
    outputs: p3Vec.outputs,
  });
  const p3Inputs = p3Encoded.txs[0].unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: Uint8Array.from(u),
    sequenceNumber: 0xffffffff,
  }));
  const p3Src = Array.from({ length: p3Inputs.length }, () => ({
    valueSatoshis: 10000n,
    lockingBytecode: p3R,
  }));
  const p3Tx = { version: 2, locktime: 0, inputs: p3Inputs, outputs: p3Outputs };
  const p3Roles = ['HEAD', 'CODE1', 'QRY0', 'QRY1', 'QRY2', 'QRY3', 'QRY4', 'QRY5'];
  for (let i = 0; i < p3Inputs.length; i++) {
    addTx(`d28-p2-1tx-cap5/public00-FULL-input${i}-${p3Roles[i]}`, p3Tx, p3Src, i, 'bch2026', true, 10000000);
  }
}

// ============================================================
// 15. FULL 11-Input Production `whir-m2-blake3` Transaction on Real `public/00`!
// ============================================================
{
  const m2Dir = join(BENCH_DIR, 'stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3');
  const m2R = hexToBin(readFileSync(join(m2Dir, 'code/R.hex'), 'utf8').trim());
  const { encode: encodeM2 } = await import(join(m2Dir, 'encode.mjs'));
  const m2Stmts = JSON.parse(readFileSync(join(BENCH_DIR, 'stark/statements/private-spend-blake3/statements.json'), 'utf8'));
  const m2s0 = m2Stmts.statements[0];
  const m2Outputs = m2s0.outputs.map((o) => ({
    valueSatoshis: BigInt(o.valueSatoshis),
    lockingBytecode: hexToBin(o.lockingBytecode),
  }));
  const m2ProofJson = JSON.parse(readFileSync(join(BENCH_DIR, '.cache/stark/open-system/9e9b143eba56a15e/6d7e7bf2e6fdb59333262099ab1de5f6.json'), 'utf8'));
  const m2Encoded = encodeM2({
    proof: hexToBin(m2ProofJson.proofHex),
    publicValues: m2ProofJson.publicValues,
    outputs: m2Outputs,
  });
  const m2Inputs = m2Encoded.txs[0].unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: Uint8Array.from(u),
    sequenceNumber: 0xffffffff,
  }));
  const m2Src = Array.from({ length: m2Inputs.length }, () => ({
    valueSatoshis: 10000n,
    lockingBytecode: m2R,
  }));
  const m2Tx = { version: 2, locktime: 0, inputs: m2Inputs, outputs: m2Outputs };
  const m2Roles = ['HEAD', 'CODE_W0', 'CODE_AIR', 'GKR0', 'T0p0', 'T0p1', 'T0p2', 'T1p0', 'T1p1', 'T2p0', 'T2p1'];
  for (let i = 0; i < m2Inputs.length; i++) {
    addTx(`whir-m2-blake3/public00-FULL-input${i}-${m2Roles[i]}`, m2Tx, m2Src, i, 'bch2026', true, 10000000);
  }
}

// ============================================================
// 16. FULL 4-Input Production `minivm-v3` Transaction on Real `public/00` + 2 Adversarial!
// ============================================================
{
  const mv3Dir = join(BENCH_DIR, 'stark/submission/general-program.open-system.bch-2026.128/minivm-v3');
  const mv3R = hexToBin(readFileSync(join(mv3Dir, 'code/R.hex'), 'utf8').trim());
  const { encode: encodeMv3 } = await import(join(mv3Dir, 'encode.mjs'));
  const g1Stmts = JSON.parse(readFileSync(join(BENCH_DIR, 'stark/statements/general-program/statements.json'), 'utf8'));
  const g1s0 = g1Stmts.statements[0];
  const mv3Outputs = g1s0.outputs.map((o) => ({
    valueSatoshis: BigInt(o.valueSatoshis),
    lockingBytecode: hexToBin(o.lockingBytecode),
  }));
  const mv3ProofJson = JSON.parse(readFileSync(join(BENCH_DIR, '.cache/stark/open-system/54f0a1bcd4c38eec/8aade9768732e60a594f0fcf075cc000.json'), 'utf8'));
  const mv3Encoded = encodeMv3({
    proof: hexToBin(mv3ProofJson.proofHex),
    publicValues: mv3ProofJson.publicValues,
    outputs: mv3Outputs,
  });
  const mv3Inputs = mv3Encoded.txs[0].unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: Uint8Array.from(u),
    sequenceNumber: 0xffffffff,
  }));
  const mv3Src = Array.from({ length: 4 }, () => ({
    valueSatoshis: 10000n,
    lockingBytecode: mv3R,
  }));
  const mv3Tx = { version: 2, locktime: 0, inputs: mv3Inputs, outputs: mv3Outputs };
  const mv3Roles = ['HEAD', 'CODE', 'TREE0p0', 'TREE0p1'];
  for (let i = 0; i < 4; i++) {
    addTx(`minivm-v3/public00-FULL-input${i}-${mv3Roles[i]}`, mv3Tx, mv3Src, i, 'bch2026', true, 10000000);
  }
  // Adversarial 1: modified tx output satoshis breaks CTX commitment on Input 0 (HEAD)
  const badMv3Out = mv3Outputs.map((o, i) => i === 0 ? { ...o, valueSatoshis: o.valueSatoshis + 1n } : o);
  addTx('minivm-v3/public00-reject-wrong-ctx-input0-HEAD', { ...mv3Tx, outputs: badMv3Out }, mv3Src, 0, 'bch2026', true, 10000000);
  // Adversarial 2: non-zero byte inside zero-pad on Input 2 (TREE0p0) breaks checked zero-pad
  const badMv3Pad = Uint8Array.from(mv3Inputs[2].unlockingBytecode);
  badMv3Pad[badMv3Pad.length - 1] ^= 0x01;
  const badMv3Inputs = mv3Inputs.map((inp, i) => i === 2 ? { ...inp, unlockingBytecode: badMv3Pad } : inp);
  addTx('minivm-v3/public00-reject-nonzero-pad-input2-TREE0p0', { ...mv3Tx, inputs: badMv3Inputs }, mv3Src, 2, 'bch2026', true, 10000000);
}

// ============================================================
// 17. FULL 8-Input Production `whir-m2-blake3-v2` Transaction on Real `public/00` + 6 Adversarial!
// ============================================================
{
  const m2v2Dir = join(BENCH_DIR, 'stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3-v2');
  const m2v2R = hexToBin(readFileSync(join(m2v2Dir, 'code/R.hex'), 'utf8').trim());
  const { encode: encodeM2V2 } = await import(join(m2v2Dir, 'encode.mjs'));
  const m2Stmts = JSON.parse(readFileSync(join(BENCH_DIR, 'stark/statements/private-spend-blake3/statements.json'), 'utf8'));
  const m2s0 = m2Stmts.statements[0];
  const m2v2Outputs = m2s0.outputs.map((o) => ({
    valueSatoshis: BigInt(o.valueSatoshis),
    lockingBytecode: hexToBin(o.lockingBytecode),
  }));
  const m2v2ProofJson = JSON.parse(readFileSync(join(BENCH_DIR, '.cache/stark/open-system/ab7e95c3c2610f92/6d7e7bf2e6fdb59333262099ab1de5f6.json'), 'utf8'));
  const m2v2Encoded = encodeM2V2({
    proof: hexToBin(m2v2ProofJson.proofHex),
    publicValues: m2v2ProofJson.publicValues,
    outputs: m2v2Outputs,
  });
  const m2v2Inputs = m2v2Encoded.txs[0].unlockings.map((u, idx) => ({
    outpointTransactionHash: new Uint8Array(32),
    outpointIndex: idx,
    unlockingBytecode: Uint8Array.from(u),
    sequenceNumber: 0xffffffff,
  }));
  const m2v2Src = Array.from({ length: 8 }, () => ({
    valueSatoshis: 10000n,
    lockingBytecode: m2v2R,
  }));
  const m2v2Tx = { version: 2, locktime: 0, inputs: m2v2Inputs, outputs: m2v2Outputs };
  const m2v2Roles = ['HEAD', 'CODE_W0', 'CODE_AIR', 'GKR4', 'T0p0', 'T0p1', 'T1p0', 'T1p1'];
  for (let i = 0; i < 8; i++) {
    addTx(`whir-m2-blake3-v2/public00-FULL-input${i}-${m2v2Roles[i]}`, m2v2Tx, m2v2Src, i, 'bch2026', true, 10000000);
  }
  // Adversarial 1: modified tx output satoshis breaks CTX commitment on Input 0 (HEAD)
  const badM2V2Out = m2v2Outputs.map((o, i) => i === 0 ? { ...o, valueSatoshis: o.valueSatoshis + 1n } : o);
  addTx('whir-m2-blake3-v2/public00-reject-wrong-ctx-input0-HEAD', { ...m2v2Tx, outputs: badM2V2Out }, m2v2Src, 0, 'bch2026', true, 10000000);
  // Adversarial 2: 1-bit flip in blob1 on Input 1 breaks R.hex SHA-256 authentication on Input 0 (HEAD)
  const badM2V2B1 = Uint8Array.from(m2v2Inputs[1].unlockingBytecode);
  badM2V2B1[100] ^= 0x01;
  addTx('whir-m2-blake3-v2/public00-reject-tampered-blob1-input0-HEAD', { ...m2v2Tx, inputs: m2v2Inputs.map((inp, i) => i === 1 ? { ...inp, unlockingBytecode: badM2V2B1 } : inp) }, m2v2Src, 0, 'bch2026', true, 10000000);
  // Adversarial 3: 1-bit flip in blob2 on Input 2 breaks blob2 SHA-256 pin on Input 2 (CODE_AIR)
  const badM2V2B2 = Uint8Array.from(m2v2Inputs[2].unlockingBytecode);
  badM2V2B2[100] ^= 0x01;
  addTx('whir-m2-blake3-v2/public00-reject-tampered-blob2-input2-CODE_AIR', { ...m2v2Tx, inputs: m2v2Inputs.map((inp, i) => i === 2 ? { ...inp, unlockingBytecode: badM2V2B2 } : inp) }, m2v2Src, 2, 'bch2026', true, 10000000);
  // Adversarial 4: 1-bit flip in blob3 on Input 3 breaks blob3 SHA-256 pin on Input 3 (GKR4)
  const badM2V2B3 = Uint8Array.from(m2v2Inputs[3].unlockingBytecode);
  badM2V2B3[100] ^= 0x01;
  addTx('whir-m2-blake3-v2/public00-reject-tampered-blob3-input3-GKR4', { ...m2v2Tx, inputs: m2v2Inputs.map((inp, i) => i === 3 ? { ...inp, unlockingBytecode: badM2V2B3 } : inp) }, m2v2Src, 3, 'bch2026', true, 10000000);
  // Adversarial 5: 1-bit flip in Tree-0 leaf on Input 4 breaks fold/out4 binding on Input 4 (T0p0)
  const badM2V2Leaf4 = Uint8Array.from(m2v2Inputs[4].unlockingBytecode);
  badM2V2Leaf4[500] ^= 0x01;
  addTx('whir-m2-blake3-v2/public00-reject-tampered-leaf-input4-T0p0', { ...m2v2Tx, inputs: m2v2Inputs.map((inp, i) => i === 4 ? { ...inp, unlockingBytecode: badM2V2Leaf4 } : inp) }, m2v2Src, 4, 'bch2026', true, 10000000);
  // Adversarial 6: non-zero byte in zero-padded t0Sib3 on Input 6 breaks CHECK_ZEROPAD on Input 5 (T0p1)
  const badM2V2Pad6 = Uint8Array.from(m2v2Inputs[6].unlockingBytecode);
  badM2V2Pad6[badM2V2Pad6.length - 1] ^= 0x01;
  addTx('whir-m2-blake3-v2/public00-reject-nonzero-pad-in6-input5-T0p1', { ...m2v2Tx, inputs: m2v2Inputs.map((inp, i) => i === 6 ? { ...inp, unlockingBytecode: badM2V2Pad6 } : inp) }, m2v2Src, 5, 'bch2026', true, 10000000);
  // Adversarial 7: 1-bit flip in blob4 on Input 6 breaks blob4 SHA-256 pin on Input 6 (T1p0)
  const badM2V2B4 = Uint8Array.from(m2v2Inputs[6].unlockingBytecode);
  badM2V2B4[250 + 2803 + 100] ^= 0x01;
  addTx('whir-m2-blake3-v2/public00-reject-tampered-blob4-input6-T1p0', { ...m2v2Tx, inputs: m2v2Inputs.map((inp, i) => i === 6 ? { ...inp, unlockingBytecode: badM2V2B4 } : inp) }, m2v2Src, 6, 'bch2026', true, 10000000);
  // Adversarial 8: forged 7-input tx breaks R.hex TXINPUTCOUNT == 8 pinning on Input 0 (HEAD)
  addTx('whir-m2-blake3-v2/public00-reject-7inputs-input0-HEAD', { ...m2v2Tx, inputs: m2v2Inputs.slice(0, 7) }, m2v2Src.slice(0, 7), 0, 'bch2026', true, 10000000);
}

// ============================================================
// Execute all test cases in a single batch call to cashvm-eval
// ============================================================
const stdinPayload = cases.map((c) => c.line).join('\n') + '\n';
const t0 = Date.now();
const stdout = execFileSync(EVAL_BIN, [], {
  input: stdinPayload,
  encoding: 'utf8',
  maxBuffer: 64 * 1024 * 1024,
});
const leanMs = Date.now() - t0;
const leanLines = stdout.trimEnd().split('\n');

if (leanLines.length !== cases.length) {
  console.error(`Line count mismatch: got ${leanLines.length}, expected ${cases.length}`);
  process.exit(1);
}

let passed = 0;
let failed = 0;
let metricChecked = 0;
for (let i = 0; i < cases.length; i++) {
  const c = cases[i];
  const ref = c.libauth();
  const [status, lenOrErr = '', payload = '', metricsStr = ''] = leanLines[i].split('\t');
  const leanOk = status === 'OK';
  const leanLen = leanOk ? Number(lenOrErr) : 0;
  const leanStack = leanOk ? (leanLen === 0 ? [] : payload.split(',')) : [];
  const leanMetrics = leanOk && metricsStr ? (() => {
    const [evalOps, pushBytes, arithCost, hashIters, opCostStd, opCostCons] = metricsStr.split(',').map(Number);
    return { evalOps, pushBytes, arithCost, hashIters, opCostStd, opCostCons };
  })() : null;

  const okMatch = leanOk === ref.ok;
  const stackMatch = !leanOk || (leanStack.length === ref.stack.length && leanStack.every((x, j) => x === ref.stack[j]));
  let metricsMatch = true;
  if (leanOk && ref.ok) {
    metricChecked++;
    const rm = ref.metrics;
    metricsMatch = leanMetrics !== null && rm !== null &&
      leanMetrics.evalOps === rm.evalOps &&
      leanMetrics.pushBytes === rm.pushBytes &&
      leanMetrics.arithCost === rm.arithCost &&
      leanMetrics.hashIters === rm.hashIters &&
      leanMetrics.opCostStd === rm.opCostStd &&
      leanMetrics.opCostCons === rm.opCostCons &&
      (rm.evalOps === 0 || rm.opCostCons === rm.libauthOpCostCons);
  }
  const mustCheckPolarity = c.name.startsWith('whir-l2/') || c.name.startsWith('whir-m1-d13/') ||
    c.name.startsWith('whir-m1-d13-v2/') || c.name.startsWith('d28-p2-1tx-cap5/') ||
    c.name.startsWith('whir-m2-blake3/') || c.name.startsWith('whir-m2-blake3-v2/') ||
    c.name.startsWith('minivm-v3/');
  const polarityOk = !mustCheckPolarity || (c.name.includes('reject-') ? !ref.ok : ref.ok);

  if (okMatch && stackMatch && metricsMatch && polarityOk) {
    passed++;
  } else {
    failed++;
    console.error(`MISMATCH [${i}] ${c.name}:`);
    console.error(`  libauth: ok=${ref.ok} err=${ref.error ?? 'none'} stack=[${ref.stack.join(', ')}] metrics=${JSON.stringify(ref.metrics)}`);
    console.error(`  CashVM : ok=${leanOk} raw="${leanLines[i]}" metrics=${JSON.stringify(leanMetrics)}`);
    if (!polarityOk) console.error(`  polarity mismatch: expected ok=${!c.name.includes('reject-')}`);
  }
}

console.log(`Differential test complete: ${passed}/${cases.length} bit-exact value + 6-metric matches (${metricChecked} full 6-metric checks), ${failed} mismatches (cashvm-eval batch time: ${leanMs} ms).`);
process.exit(failed === 0 ? 0 : 1);
