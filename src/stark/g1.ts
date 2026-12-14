// General-program statement G1: canonical 8-register Goldilocks reference ISA (MiniVM-v1),
// deterministic reference interpreter, 4 benchmark programs, and seed-based statement derivation.
// Normative text: stark/statements/general-program/SPEC.md.
import { createHash } from 'node:crypto';
import type { OutputJson } from './types.js';
import { ctxHash, ctxLanes } from './vectors.js';

export const GENERAL_PROGRAM = 'general-program/G1';
export const G1_PUBLIC_SEED_DOMAIN = 'verifier.cash/stark/general-program/public/v1';

/** Goldilocks prime p = 2^64 - 2^32 + 1 */
export const G1_P = 0xffff_ffff_0000_0001n;
export const G1_NEG1 = G1_P - 1n;
export const G1_PROG_LEN = 32;
export const G1_PROG_BYTES_LEN = G1_PROG_LEN * 2 + G1_PROG_LEN * 8; // 320 B
export const G1_MAX_CYCLES = 64;
export const G1_NUM_REGS = 8;
export const G1_PUBLIC_VALUES = 16; // PROG_HASH[4] || STATE_IN[4] || STATE_OUT[4] || CTX[4]

// Opcodes 0..12 valid; 13..15 forbidden
export const OP_HALT = 0;
export const OP_ADD = 1;
export const OP_SUB = 2;
export const OP_MUL = 3;
export const OP_ADDI = 4;
export const OP_MOV = 5;
export const OP_MOVI = 6;
export const OP_EQZ = 7;
export const OP_JNZ = 8;
export const OP_WIT = 9;
export const OP_ASSERT_Z = 10;
export const OP_SHR2 = 11;
export const OP_MIX = 12;

export interface G1Instr {
  op: number;
  dst: number;
  src: number;
  imm: bigint;
}

export interface G1Program {
  name: string;
  instrs: G1Instr[];
  bytes: Uint8Array;
  hex: string;
  hash: Uint8Array;
  hashHex: string;
  hashLanes: [string, string, string, string];
}

export interface G1StatementSpec {
  index: number;
  programIndex: number;
  programName: string;
  progBytesHex: string;
  progHashHex: string;
  stateIn: [string, string, string, string];
  stateOut: [string, string, string, string];
  witnesses: string[];
  haltCycle: number;
  /** below 2^48 */
  zkSeed: number;
  profile: number;
  outputs: OutputJson[];
}

const sha256 = (...parts: (Uint8Array | string)[]): Buffer => {
  const h = createHash('sha256');
  for (const p of parts) h.update(typeof p === 'string' ? Buffer.from(p, 'ascii') : p);
  return h.digest();
};
const u32le = (v: number): Buffer => { const b = Buffer.alloc(4); b.writeUInt32LE(v); return b; };

const fAdd = (a: bigint, b: bigint): bigint => (a + b) % G1_P;
const fSub = (a: bigint, b: bigint): bigint => (a - b + G1_P) % G1_P;
const fMul = (a: bigint, b: bigint): bigint => (a * b) % G1_P;
function fPow7(x: bigint): bigint {
  const x2 = fMul(x, x);
  const x3 = fMul(x2, x);
  const x6 = fMul(x3, x3);
  return fMul(x6, x);
}

/** Read 32 bytes as 4 little-endian u64 decimal strings (each < 2^64). */
export function bytes32ToU64Lanes(b: Uint8Array): [string, string, string, string] {
  if (b.length !== 32) throw new RangeError(`expected 32 bytes, got ${b.length}`);
  const dv = new DataView(b.buffer, b.byteOffset, 32);
  return [
    dv.getBigUint64(0, true).toString(),
    dv.getBigUint64(8, true).toString(),
    dv.getBigUint64(16, true).toString(),
    dv.getBigUint64(24, true).toString(),
  ];
}

/** Write 4 decimal u64 strings as 32 little-endian bytes. */
export function u64LanesToBytes32(lanes: readonly string[]): Uint8Array {
  if (lanes.length !== 4) throw new RangeError(`expected 4 lanes, got ${lanes.length}`);
  const out = new Uint8Array(32);
  const dv = new DataView(out.buffer);
  for (let i = 0; i < 4; i++) dv.setBigUint64(8 * i, BigInt(lanes[i]!), true);
  return out;
}

const I = {
  halt: (): G1Instr => ({ op: OP_HALT, dst: 0, src: 0, imm: 0n }),
  add: (dst: number, src: number): G1Instr => ({ op: OP_ADD, dst, src, imm: 0n }),
  sub: (dst: number, src: number): G1Instr => ({ op: OP_SUB, dst, src, imm: 0n }),
  mul: (dst: number, src: number): G1Instr => ({ op: OP_MUL, dst, src, imm: 0n }),
  addi: (dst: number, imm: bigint): G1Instr => ({ op: OP_ADDI, dst, src: 0, imm }),
  mov: (dst: number, src: number): G1Instr => ({ op: OP_MOV, dst, src, imm: 0n }),
  movi: (dst: number, imm: bigint): G1Instr => ({ op: OP_MOVI, dst, src: 0, imm }),
  eqz: (dst: number, src: number): G1Instr => ({ op: OP_EQZ, dst, src, imm: 0n }),
  jnz: (src: number, targetPc: bigint): G1Instr => ({ op: OP_JNZ, dst: 0, src, imm: targetPc }),
  wit: (dst: number): G1Instr => ({ op: OP_WIT, dst, src: 0, imm: 0n }),
  assertZ: (src: number): G1Instr => ({ op: OP_ASSERT_Z, dst: 0, src, imm: 0n }),
  shr2: (dst: number, src: number): G1Instr => ({ op: OP_SHR2, dst, src, imm: 0n }),
  mix: (dst: number, src: number, imm: bigint): G1Instr => ({ op: OP_MIX, dst, src, imm }),
};

/** Encode <= 32 instructions into canonical 320-byte ROM: PROG_CTL[32 x u16le] || PROG_IMM[32 x u64le]. */
export function encodeG1Program(name: string, code: readonly G1Instr[]): G1Program {
  if (code.length > G1_PROG_LEN) throw new RangeError(`program "${name}" has ${code.length} instructions (max ${G1_PROG_LEN})`);
  const instrs: G1Instr[] = Array.from({ length: G1_PROG_LEN }, (_, i) => code[i] ?? I.halt());
  const bytes = new Uint8Array(G1_PROG_BYTES_LEN);
  const dv = new DataView(bytes.buffer);
  for (let i = 0; i < G1_PROG_LEN; i++) {
    const ins = instrs[i]!;
    if (ins.op < 0 || ins.op > 12 || ins.dst < 0 || ins.dst >= 8 || ins.src < 0 || ins.src >= 8) {
      throw new RangeError(`program "${name}" instr ${i}: invalid op/dst/src`);
    }
    if (ins.imm < 0n || ins.imm >= G1_P) throw new RangeError(`program "${name}" instr ${i}: imm out of range`);
    const ctl = ins.op | (ins.dst << 4) | (ins.src << 7);
    dv.setUint16(2 * i, ctl, true);
    dv.setBigUint64(64 + 8 * i, ins.imm, true);
  }
  const hash = Uint8Array.from(sha256(bytes));
  return {
    name,
    instrs,
    bytes,
    hex: Buffer.from(bytes).toString('hex'),
    hash,
    hashHex: Buffer.from(hash).toString('hex'),
    hashLanes: bytes32ToU64Lanes(hash),
  };
}

/** Decode and validate a canonical 320-byte G1 program ROM. */
export function decodeG1Program(bytes: Uint8Array, name = 'program'): G1Program {
  if (bytes.length !== G1_PROG_BYTES_LEN) throw new RangeError(`G1 program must be ${G1_PROG_BYTES_LEN} bytes, got ${bytes.length}`);
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const instrs: G1Instr[] = [];
  for (let i = 0; i < G1_PROG_LEN; i++) {
    const ctl = dv.getUint16(2 * i, true);
    if (ctl >= 1024) throw new RangeError(`PROG_CTL[${i}] = ${ctl} >= 1024`);
    const op = ctl & 15;
    const dst = (ctl >> 4) & 7;
    const src = (ctl >> 7) & 7;
    if (op > 12) throw new RangeError(`PROG_CTL[${i}] has forbidden opcode ${op}`);
    const imm = dv.getBigUint64(64 + 8 * i, true);
    if (imm >= G1_P) throw new RangeError(`PROG_IMM[${i}] >= P`);
    instrs.push({ op, dst, src, imm });
  }
  return encodeG1Program(name, instrs);
}

/** Deterministic reference interpreter for G1 (64 active cycles, must reach HALT by cycle 63). */
export function executeG1(
  prog: G1Program | Uint8Array,
  stateIn: readonly (bigint | string)[],
  witnesses: readonly (bigint | string)[] = [],
): { stateOut: [bigint, bigint, bigint, bigint]; haltCycle: number } {
  const p = prog instanceof Uint8Array ? decodeG1Program(prog) : prog;
  if (stateIn.length !== 4) throw new RangeError(`stateIn must have 4 lanes, got ${stateIn.length}`);
  const regs: bigint[] = [0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n];
  for (let k = 0; k < 4; k++) {
    const v = BigInt(stateIn[k]!);
    if (v < 0n || v >= G1_P) throw new RangeError(`stateIn[${k}] out of Goldilocks range`);
    regs[k] = v;
  }
  const wits = witnesses.map((w, i) => {
    const v = BigInt(w);
    if (v < 0n || v >= G1_P) throw new RangeError(`witness[${i}] out of Goldilocks range`);
    return v;
  });

  let pc = 0;
  let halted = false;
  let witCursor = 0;
  let haltCycle: number | null = null;

  for (let t = 0; t < G1_MAX_CYCLES; t++) {
    if (pc < 0 || pc >= G1_PROG_LEN) throw new Error(`pc ${pc} out of bounds at cycle ${t}`);
    const ins = p.instrs[pc]!;
    if (halted && ins.op !== OP_HALT) throw new Error(`halted on non-HALT op ${ins.op} at cycle ${t}`);
    const valDst = regs[ins.dst]!;
    const valSrc = regs[ins.src]!;
    const imm = ins.imm;

    let res = valDst;
    let nextPc = pc + 1;
    let nextHalted: boolean = halted;

    switch (ins.op) {
      case OP_HALT:
        if (haltCycle === null) haltCycle = t;
        res = valDst;
        nextPc = pc;
        nextHalted = true;
        break;
      case OP_ADD:
        res = fAdd(valDst, valSrc);
        break;
      case OP_SUB:
        res = fSub(valDst, valSrc);
        break;
      case OP_MUL:
        res = fMul(valDst, valSrc);
        break;
      case OP_ADDI:
        res = fAdd(valDst, imm);
        break;
      case OP_MOV:
        res = valSrc;
        break;
      case OP_MOVI:
        res = imm;
        break;
      case OP_EQZ:
        res = valSrc === 0n ? 1n : 0n;
        break;
      case OP_JNZ:
        nextPc = valSrc === 0n ? pc + 1 : Number(imm);
        res = valDst;
        break;
      case OP_WIT:
        if (witCursor >= wits.length) throw new Error(`WIT underflow at cycle ${t}`);
        res = wits[witCursor++]!;
        break;
      case OP_ASSERT_Z:
        if (valSrc !== 0n) throw new Error(`ASSERT_Z failed at cycle ${t}: r${ins.src} = ${valSrc}`);
        res = valDst;
        break;
      case OP_SHR2:
        res = valSrc / 4n;
        break;
      case OP_MIX: {
        const tv = fAdd(fAdd(valDst, valSrc), imm);
        res = fAdd(fPow7(tv), valDst);
        break;
      }
      default:
        throw new Error(`unsupported opcode ${ins.op}`);
    }

    if (t + 1 < G1_MAX_CYCLES) {
      regs[ins.dst] = res;
      pc = nextPc;
      halted = nextHalted;
    }
  }

  if (p.instrs[pc]!.op !== OP_HALT) {
    throw new Error(`program did not reach HALT within ${G1_MAX_CYCLES} cycles (final pc=${pc}, op=${p.instrs[pc]!.op})`);
  }
  return { stateOut: [regs[0]!, regs[1]!, regs[2]!, regs[3]!], haltCycle: haltCycle ?? (G1_MAX_CYCLES - 1) };
}

// ---------------------------------------------------------------------------------------------
// The 4 canonical G1 benchmark programs
// ---------------------------------------------------------------------------------------------

/** Program 0: 3-account private rollup balance transfer + conservation + range checks + x^7 state root. */
export const G1_PROGRAM_ROLLUP: G1Program = encodeG1Program('rollup_transfer', [
  /* 00 */ I.add(7, 0),
  /* 01 */ I.add(7, 1),
  /* 02 */ I.add(7, 2),
  /* 03 */ I.wit(4),
  /* 04 */ I.sub(0, 4),
  /* 05 */ I.add(1, 4),
  /* 06 */ I.wit(5),
  /* 07 */ I.sub(1, 5),
  /* 08 */ I.add(2, 5),
  /* 09 */ I.sub(7, 0),
  /* 10 */ I.sub(7, 1),
  /* 11 */ I.sub(7, 2),
  /* 12 */ I.assertZ(7),
  /* 13 */ I.mov(6, 0),
  /* 14 */ I.movi(7, 5n),
  /* 15 */ I.shr2(4, 4),
  /* 16 */ I.shr2(5, 5),
  /* 17 */ I.shr2(6, 6),
  /* 18 */ I.addi(7, G1_NEG1),
  /* 19 */ I.jnz(7, 15n),
  /* 20 */ I.assertZ(4),
  /* 21 */ I.assertZ(5),
  /* 22 */ I.assertZ(6),
  /* 23 */ I.shr2(6, 1),
  /* 24 */ I.shr2(6, 6),
  /* 25 */ I.shr2(6, 6),
  /* 26 */ I.shr2(6, 6),
  /* 27 */ I.assertZ(6),
  /* 28 */ I.mix(3, 0, 0x101n),
  /* 29 */ I.mix(3, 1, 0x202n),
  /* 30 */ I.mix(3, 2, 0x303n),
  /* 31 */ I.halt(),
]);

/** Program 1: Iterated Fibonacci + product F_N * F_{N+1} + x^7 sponge digest. */
export const G1_PROGRAM_FIBONACCI: G1Program = encodeG1Program('fibonacci_loop', [
  /* 00 */ I.eqz(4, 2),
  /* 01 */ I.jnz(4, 9n),
  /* 02 */ I.mov(4, 0),
  /* 03 */ I.add(4, 1),
  /* 04 */ I.mov(0, 1),
  /* 05 */ I.mov(1, 4),
  /* 06 */ I.mix(3, 1, 0x777n),
  /* 07 */ I.addi(2, G1_NEG1),
  /* 08 */ I.jnz(2, 2n),
  /* 09 */ I.mov(2, 0),
  /* 10 */ I.mul(2, 1),
  /* 11 */ I.halt(),
]);

/** Program 2: Private 2-lane preimage + iterated K-round x^7 Feistel sponge chain. */
export const G1_PROGRAM_HASH_CHAIN: G1Program = encodeG1Program('hash_preimage_chain', [
  /* 00 */ I.wit(4),
  /* 01 */ I.wit(5),
  /* 02 */ I.mix(0, 4, 0x1337n),
  /* 03 */ I.mix(1, 5, 0x7331n),
  /* 04 */ I.mix(3, 0, 0xaaaan),
  /* 05 */ I.mix(0, 1, 0x5555n),
  /* 06 */ I.mix(1, 0, 0x9999n),
  /* 07 */ I.add(3, 0),
  /* 08 */ I.addi(2, G1_NEG1),
  /* 09 */ I.jnz(2, 5n),
  /* 10 */ I.mov(2, 0),
  /* 11 */ I.mul(2, 1),
  /* 12 */ I.mix(3, 2, 0xbeefn),
  /* 13 */ I.halt(),
]);

/** Program 3: Private sealed-bid escrow settlement with 10-bit range proofs, EQZ, and x^7 commitment. */
export const G1_PROGRAM_ESCROW: G1Program = encodeG1Program('escrow_settle', [
  /* 00 */ I.wit(4),
  /* 01 */ I.mov(5, 4),
  /* 02 */ I.sub(5, 0),
  /* 03 */ I.mov(6, 4),
  /* 04 */ I.sub(6, 1),
  /* 05 */ I.add(2, 6),
  /* 06 */ I.mix(3, 4, 0xcafen),
  /* 07 */ I.mix(3, 2, 0xfacen),
  /* 08 */ I.movi(7, 5n),
  /* 09 */ I.shr2(5, 5),
  /* 10 */ I.shr2(6, 6),
  /* 11 */ I.addi(7, G1_NEG1),
  /* 12 */ I.jnz(7, 9n),
  /* 13 */ I.assertZ(5),
  /* 14 */ I.assertZ(6),
  /* 15 */ I.sub(4, 1),
  /* 16 */ I.mul(4, 1),
  /* 17 */ I.mix(3, 4, 0xdeadn),
  /* 18 */ I.eqz(7, 5),
  /* 19 */ I.addi(7, G1_NEG1),
  /* 20 */ I.assertZ(7),
  /* 21 */ I.mov(0, 2),
  /* 22 */ I.halt(),
]);

export const G1_PROGRAMS: readonly G1Program[] = [
  G1_PROGRAM_ROLLUP,
  G1_PROGRAM_FIBONACCI,
  G1_PROGRAM_HASH_CHAIN,
  G1_PROGRAM_ESCROW,
];

/** The seed of the G1 public set. */
export const g1PublicSeed = (): Buffer => sha256(G1_PUBLIC_SEED_DOMAIN);

/** Compute the exact 16 G1 public values: PROG_HASH[4] || STATE_IN[4] || STATE_OUT[4] || CTX[4]. */
export function g1PublicValues(spec: Pick<G1StatementSpec, 'progHashHex' | 'stateIn' | 'stateOut' | 'outputs'>): string[] {
  const hashLanes = bytes32ToU64Lanes(Uint8Array.from(Buffer.from(spec.progHashHex, 'hex')));
  const ctx = ctxLanes(ctxHash(spec.outputs)).map((v) => v.toString());
  return [...hashLanes, ...spec.stateIn, ...spec.stateOut, ...ctx];
}

const u64Field = (buf: Buffer, off: number): bigint => buf.readBigUInt64LE(off) % G1_P;

const MIN_VALUE = 1000;
const VALUE_RANGE = 99_000;
const PROFILE_COUNT = 4;

/**
 * Derive G1 statement k from a 32-byte seed.
 * Uses the exact same 4 verdict-output profiles as private-spend/M1 (so profiles 0..3 cycle with k % 4
 * and CashTokens appear at k = 3, 7, 11, 15, 19, 23), while cycling across all 4 G1 programs via
 * programIndex = (Math.floor(k / 4) + k) % 4 so every (program, profile) pair is covered evenly.
 */
export function deriveG1Statement(seed: Uint8Array, k: number): G1StatementSpec {
  if (seed.length !== 32) throw new RangeError('a statement seed has 32 bytes');
  if (!Number.isSafeInteger(k) || k < 0 || k > 0xffffffff) throw new RangeError('statement index out of range');
  const H = (tag: string, j: number): Buffer => sha256(seed, tag, u32le(k), u32le(j));
  const value = (j: number) => String(MIN_VALUE + (H('val', j).readUInt32LE(0) % VALUE_RANGE));
  const p2pkh = (j: number): OutputJson => ({ lockingBytecode: `76a914${H('pkh', j).subarray(0, 20).toString('hex')}88ac`, valueSatoshis: value(j) });
  const profile = k % PROFILE_COUNT;
  const outputs: OutputJson[] = [p2pkh(0)];
  if (profile === 1) outputs.push(p2pkh(1));
  if (profile === 2) outputs.push({ lockingBytecode: `aa20${H('sh', 1).toString('hex')}87`, valueSatoshis: value(1) });
  if (profile === 3) {
    outputs.push({
      ...p2pkh(1),
      token: {
        category: H('cat', 1).toString('hex'),
        capability: (['none', 'mutable', 'minting'] as const)[H('cap', 1)[0]! % 3]!,
        commitment: H('com', 1).subarray(0, 8).toString('hex'),
        amount: String(253 + (H('amt', 1).readUInt32LE(0) % 65283)),
      },
    });
  }

  const programIndex = (Math.floor(k / 4) + k) % G1_PROGRAMS.length;
  const prog = G1_PROGRAMS[programIndex]!;
  const st = H('g1state', 0);
  const wit = H('g1wit', 0);

  let stateInBig: [bigint, bigint, bigint, bigint];
  let witnessesBig: bigint[];

  if (programIndex === 0) {
    // rollup_transfer: bal_A in [100, 399], bal_B in [50, 199], bal_C in [20, 219]
    const balA = 100n + BigInt(st.readUInt32LE(0) % 300);
    const balB = 50n + BigInt(st.readUInt32LE(4) % 150);
    const balC = 20n + BigInt(st.readUInt32LE(8) % 200);
    const rootIn = u64Field(st, 16);
    const amt1 = 1n + (BigInt(wit.readUInt32LE(0)) % balA); // 1 <= amt1 <= balA -> balA' in [0, 398] < 1024
    const maxB = balB + amt1;
    const minAmt2 = maxB > 255n ? maxB - 255n : 0n;
    const amt2 = minAmt2 + (BigInt(wit.readUInt32LE(4)) % (maxB - minAmt2 + 1n)); // balB' in [0, 255] < 256
    stateInBig = [balA, balB, balC, rootIn];
    witnessesBig = [amt1, amt2];
  } else if (programIndex === 1) {
    // fibonacci_loop: F_0 in [0, 999], F_1 in [1, 999], N in [2, 8]
    const f0 = BigInt(st.readUInt32LE(0) % 1000);
    const f1 = 1n + BigInt(st.readUInt32LE(4) % 999);
    const rounds = 2n + BigInt(st.readUInt32LE(8) % 7); // 2..8 (N=8 takes 61 cycles <= 64)
    const digestIn = u64Field(st, 16);
    stateInBig = [f0, f1, rounds, digestIn];
    witnessesBig = [];
  } else if (programIndex === 2) {
    // hash_preimage_chain: salt0, salt1, rounds in [3, 9], domainTag; private [secret0, secret1]
    const salt0 = u64Field(st, 0);
    const salt1 = u64Field(st, 8);
    const rounds = 3n + BigInt(st.readUInt32LE(16) % 7); // 3..9 (K=9 takes 54 cycles <= 64)
    const tag = u64Field(st, 24);
    const sec0 = u64Field(wit, 0);
    const sec1 = u64Field(wit, 8);
    stateInBig = [salt0, salt1, rounds, tag];
    witnessesBig = [sec0, sec1];
  } else {
    // escrow_settle: reserve in [100, 399], fee in [10, 89], sellerBal in [0, 9999], commitIn; private [bid]
    const reserve = 100n + BigInt(st.readUInt32LE(0) % 300);
    const fee = 10n + BigInt(st.readUInt32LE(4) % 80);
    const sellerBal = BigInt(st.readUInt32LE(8) % 10000);
    const commitIn = u64Field(st, 16);
    const surplus = BigInt(wit.readUInt32LE(0) % 500); // surplus in [0, 499] < 1024; net = bid - fee <= 888 < 1024
    const bid = reserve + surplus;
    stateInBig = [reserve, fee, sellerBal, commitIn];
    witnessesBig = [bid];
  }

  const { stateOut, haltCycle } = executeG1(prog, stateInBig, witnessesBig);
  return {
    index: k,
    programIndex,
    programName: prog.name,
    progBytesHex: prog.hex,
    progHashHex: prog.hashHex,
    stateIn: [stateInBig[0].toString(), stateInBig[1].toString(), stateInBig[2].toString(), stateInBig[3].toString()],
    stateOut: [stateOut[0].toString(), stateOut[1].toString(), stateOut[2].toString(), stateOut[3].toString()],
    witnesses: witnessesBig.map((w) => w.toString()),
    haltCycle,
    zkSeed: H('zk', 0).readUIntLE(0, 6),
    profile,
    outputs,
  };
}

export const deriveG1Statements = (seed: Uint8Array, count: number): G1StatementSpec[] =>
  Array.from({ length: count }, (_, k) => deriveG1Statement(seed, k));

/** JSON content of stark/statements/general-program/statements.json */
export function g1StatementsJson(publicCount: number): string {
  const seed = g1PublicSeed();
  const profileNames = ['one payment', 'two payments', 'payment plus P2SH32', 'payment plus a token output'];
  const profileBytes = [34, 68, 78, 114];
  return JSON.stringify({
    schema: 'stark-g1-statements-v1',
    statement: GENERAL_PROGRAM,
    seedDomain: G1_PUBLIC_SEED_DOMAIN,
    seedHex: seed.toString('hex'),
    isa: {
      name: 'G1 / MiniVM-v1',
      field: 'goldilocks',
      modulus: G1_P.toString(),
      registers: G1_NUM_REGS,
      romInstructions: G1_PROG_LEN,
      romBytes: G1_PROG_BYTES_LEN,
      maxCycles: G1_MAX_CYCLES,
      publicValues: G1_PUBLIC_VALUES,
    },
    programs: G1_PROGRAMS.map((p, i) => ({
      programIndex: i,
      name: p.name,
      progHashHex: p.hashHex,
      progBytesHex: p.hex,
    })),
    profiles: profileNames.map((name, i) => ({ profile: i, name, outputBytes: profileBytes[i] })),
    statements: deriveG1Statements(seed, publicCount).map((s) => ({
      index: s.index,
      programIndex: s.programIndex,
      programName: s.programName,
      progHashHex: s.progHashHex,
      stateIn: s.stateIn,
      stateOut: s.stateOut,
      witnesses: s.witnesses,
      haltCycle: s.haltCycle,
      zkSeed: s.zkSeed,
      profile: s.profile,
      ctx: ctxHash(s.outputs),
      publicValues: g1PublicValues(s),
      outputs: s.outputs,
    })),
  }, null, 1) + '\n';
}
