// Statement vectors (`stark-vector-v1`, HARNESS-CHANGES §B): schema check and the CTX binding of the
// private-spend statement. Vectors are harness data: a broken vector is an `infrastructure` failure.
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import {
  arr, hexStr, hexToBytes, infrastructure, int, obj, oneOf, outputJson, SchemaError, SECTION_UNITS, str, uintBig,
  type Json, type OutputJson, type StarkVector, type VectorSection,
} from './types.js';

const U64_MAX = (1n << 64n) - 1n;
const le = (v: bigint, bytes: number): Buffer => {
  const b = Buffer.alloc(bytes);
  let x = v;
  for (let i = 0; i < bytes; i++) { b[i] = Number(x & 0xffn); x >>= 8n; }
  if (x !== 0n) throw new RangeError(`${v} does not fit ${bytes} bytes`);
  return b;
};

/**
 * The serialization that CTX commits to (bch-zk-verifiers stark/plonky3-batch/prover/FORMAT.md,
 * "CTX serialization"): what a script reads from the outputs by introspection.
 *
 *   u32 LE output count, then per output:
 *     value         u64 LE
 *     category      u8 length ‖ bytes   (0, 32 or 33 bytes: Script's byte order, capability byte last)
 *     commitment    u16 LE length ‖ bytes
 *     token amount  u64 LE
 *     locking       u32 LE length ‖ bytes
 */
export function ctxSerialization(outputs: OutputJson[]): Uint8Array {
  const parts: Buffer[] = [le(BigInt(outputs.length), 4)];
  for (const o of outputs) {
    const t = o.token;
    // JSON holds the category as a transaction id is written; Script pushes the reverse
    const category = t ? Buffer.concat([Buffer.from(t.category, 'hex').reverse(), Buffer.from(t.capability === 'minting' ? [2] : t.capability === 'mutable' ? [1] : [])]) : Buffer.alloc(0);
    const commitment = Buffer.from(t?.capability !== undefined ? (t.commitment ?? '') : '', 'hex');
    const locking = Buffer.from(o.lockingBytecode, 'hex');
    parts.push(le(BigInt(o.valueSatoshis), 8), le(BigInt(category.length), 1), category, le(BigInt(commitment.length), 2), commitment, le(BigInt(t?.amount ?? '0'), 8), le(BigInt(locking.length), 4), locking);
  }
  return Uint8Array.from(Buffer.concat(parts));
}
/** SHA-256 of the CTX serialization, 64 hex digits. */
export const ctxHash = (outputs: OutputJson[]): string => createHash('sha256').update(ctxSerialization(outputs)).digest('hex');
/** CTX_k = little-endian integer of h[7k .. 7k+7), k = 0..3. */
export function ctxLanes(ctxHex: string): bigint[] {
  const h = Buffer.from(ctxHex, 'hex');
  return [0, 1, 2, 3].map((k) => { let v = 0n; for (let i = 6; i >= 0; i--) v = (v << 8n) | BigInt(h[7 * k + i]!); return v; });
}

export function validateVector(x: unknown, path = 'vector'): StarkVector {
  const top = obj(x, path, ['schema', 'statement', 'set', 'index', 'format', 'prover', 'gen', 'publicValues', 'outputs', 'ctx', 'proofHex', 'proofSha256', 'sections']);
  if (top.schema !== 'stark-vector-v1') throw new SchemaError(`${path}.schema`, 'expected "stark-vector-v1"');
  const proofHex = hexStr(top.proofHex, `${path}.proofHex`);
  const proofBytes = proofHex.length / 2;
  const proofSha256 = hexStr(top.proofSha256, `${path}.proofSha256`, 32);
  if (createHash('sha256').update(hexToBytes(proofHex)).digest('hex') !== proofSha256) throw new SchemaError(`${path}.proofSha256`, 'does not match proofHex');

  let end = 0;
  const sections: VectorSection[] = arr(top.sections, `${path}.sections`).map((s, i) => {
    const q = `${path}.sections[${i}]`;
    const o = obj(s, q, ['name', 'at', 'len', 'unit']);
    const sec = { name: str(o.name, `${q}.name`), at: int(o.at, `${q}.at`), len: int(o.len, `${q}.len`), unit: oneOf(o.unit, `${q}.unit`, SECTION_UNITS) };
    if (sec.at !== end) throw new SchemaError(q, `starts at ${sec.at}, the previous section ends at ${end}`);
    end = sec.at + sec.len;
    return sec;
  });
  if (end !== proofBytes) throw new SchemaError(`${path}.sections`, `cover ${end} of ${proofBytes} proof bytes`);

  const v: StarkVector = {
    schema: 'stark-vector-v1',
    statement: str(top.statement, `${path}.statement`),
    set: str(top.set, `${path}.set`),
    index: int(top.index, `${path}.index`),
    format: str(top.format, `${path}.format`),
    prover: top.prover as Json,
    gen: top.gen as Json,
    publicValues: arr(top.publicValues, `${path}.publicValues`).map((p, i) => {
      if (typeof p !== 'string') throw new SchemaError(`${path}.publicValues[${i}]`, 'expected a decimal string');
      return uintBig(p, `${path}.publicValues[${i}]`, U64_MAX).toString();
    }),
    outputs: arr(top.outputs, `${path}.outputs`).map((o, i) => outputJson(o, `${path}.outputs[${i}]`)),
    ctx: hexStr(top.ctx, `${path}.ctx`, 32),
    proofHex, proofSha256, sections,
  };
  if (v.outputs.length === 0) throw new SchemaError(`${path}.outputs`, 'a statement needs an output');
  if (ctxHash(v.outputs) !== v.ctx) throw new SchemaError(`${path}.ctx`, 'is not the SHA-256 of the outputs\' CTX serialization');
  if (v.statement === 'private-spend/M1') {
    // ROOT[4], NF[4], CTX[4]; CTX is fixed by the outputs
    if (v.publicValues.length !== 12) throw new SchemaError(`${path}.publicValues`, 'M1 has 12 public values');
    const lanes = ctxLanes(v.ctx);
    for (let k = 0; k < 4; k++) if (BigInt(v.publicValues[8 + k]!) !== lanes[k]) throw new SchemaError(`${path}.publicValues[${8 + k}]`, 'is not the CTX lane of the outputs');
  }
  return v;
}

/** One defective proof of a `stark-defects-v1` file. */
export interface DefectProof {
  /** `witness#0`, `pow-batch`, `pow-commit`, `pow-query`, `fold`, `deep` */
  kind: string;
  /** the one check of a verifier that rejects it, in the prover's words */
  rejectedBy: string;
  /** what Plonky3's own verifier answered */
  plonky3: string;
  /** the first section in which the proof differs from the honest one */
  firstDifference: string;
  proofHex: string;
  proofSha256: string;
}
/**
 * Defective proofs of one TRUE statement, as the pinned prover's `defects` command writes them
 * (bch-zk-verifiers prover/BENCH.md, "Defective proofs"). The statement fields are those of a
 * `stark-vector-v1` file; `honestProofSha256` is the proof `stmt` writes for the same arguments.
 */
export interface StarkDefects {
  schema: 'stark-defects-v1';
  statement: string;
  set: string;
  index: number;
  format: string;
  prover: Json;
  gen: Json;
  publicValues: string[];
  outputs: OutputJson[];
  ctx: string;
  honestProofSha256: string;
  defects: DefectProof[];
  /** kinds the set has no case for (a PoW site with 0 bits) */
  skipped: { kind: string; reason: string }[];
}
/** The kinds a defects file may hold, and what the p3b-v1 reference verifier must answer for each. */
export const DEFECT_KINDS: Record<string, RegExp> = {
  witness: /^OOD constraint mismatch/,
  'pow-batch': /^batch PoW$/,
  'pow-commit': /^commit PoW$/,
  'pow-query': /^query PoW$/,
  fold: /^FRI final polynomial mismatch/,
  // the reference folds before it checks the commit-phase path, so it reports the fold
  deep: /^FRI (final polynomial mismatch|commit)/,
};
export const defectBase = (kind: string): string => kind.replace(/#\d+$/, '');

export function validateDefects(x: unknown, path = 'defects'): StarkDefects {
  const top = obj(x, path, ['schema', 'statement', 'set', 'index', 'format', 'prover', 'gen', 'publicValues', 'outputs', 'ctx', 'honestProofSha256', 'defects', 'skipped']);
  if (top.schema !== 'stark-defects-v1') throw new SchemaError(`${path}.schema`, 'expected "stark-defects-v1"');
  const seen = new Set<string>();
  const defects = arr(top.defects, `${path}.defects`).map((d, i): DefectProof => {
    const q = `${path}.defects[${i}]`;
    const o = obj(d, q, ['kind', 'rejectedBy', 'plonky3', 'firstDifference', 'proofHex', 'proofSha256'], ['cell']);
    const kind = str(o.kind, `${q}.kind`);
    if (!Object.hasOwn(DEFECT_KINDS, defectBase(kind)) || !/^[a-z-]+(#\d+)?$/.test(kind)) throw new SchemaError(`${q}.kind`, `unknown kind "${kind}"`);
    if (seen.has(kind)) throw new SchemaError(`${q}.kind`, `"${kind}" twice`);
    seen.add(kind);
    const proofHex = hexStr(o.proofHex, `${q}.proofHex`);
    const proofSha256 = hexStr(o.proofSha256, `${q}.proofSha256`, 32);
    if (createHash('sha256').update(hexToBytes(proofHex)).digest('hex') !== proofSha256) throw new SchemaError(`${q}.proofSha256`, 'does not match proofHex');
    return { kind, rejectedBy: str(o.rejectedBy, `${q}.rejectedBy`), plonky3: str(o.plonky3, `${q}.plonky3`), firstDifference: str(o.firstDifference, `${q}.firstDifference`), proofHex, proofSha256 };
  });
  if (defects.length === 0) throw new SchemaError(`${path}.defects`, 'holds no proof');
  const skipped = arr(top.skipped, `${path}.skipped`).map((k, i) => {
    const o = obj(k, `${path}.skipped[${i}]`, ['kind', 'reason']);
    return { kind: str(o.kind, `${path}.skipped[${i}].kind`), reason: str(o.reason, `${path}.skipped[${i}].reason`) };
  });
  const d: StarkDefects = {
    schema: 'stark-defects-v1',
    statement: str(top.statement, `${path}.statement`),
    set: str(top.set, `${path}.set`),
    index: int(top.index, `${path}.index`),
    format: str(top.format, `${path}.format`),
    prover: top.prover as Json,
    gen: top.gen as Json,
    publicValues: arr(top.publicValues, `${path}.publicValues`).map((p, i) => {
      if (typeof p !== 'string') throw new SchemaError(`${path}.publicValues[${i}]`, 'expected a decimal string');
      return uintBig(p, `${path}.publicValues[${i}]`, U64_MAX).toString();
    }),
    outputs: arr(top.outputs, `${path}.outputs`).map((o, i) => outputJson(o, `${path}.outputs[${i}]`)),
    ctx: hexStr(top.ctx, `${path}.ctx`, 32),
    honestProofSha256: hexStr(top.honestProofSha256, `${path}.honestProofSha256`, 32),
    defects, skipped,
  };
  if (ctxHash(d.outputs) !== d.ctx) throw new SchemaError(`${path}.ctx`, 'is not the SHA-256 of the outputs\' CTX serialization');
  for (const p of d.defects) if (p.proofSha256 === d.honestProofSha256) throw new SchemaError(`${path}.defects`, `"${p.kind}" is the honest proof`);
  return d;
}

export function loadVector(file: string): StarkVector {
  try {
    return validateVector(JSON.parse(readFileSync(file, 'utf8')));
  } catch (e) {
    throw infrastructure('benchmark', `vector ${file}: ${(e as Error).message}`);
  }
}
