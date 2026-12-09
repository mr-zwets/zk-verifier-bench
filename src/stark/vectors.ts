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

export function loadVector(file: string): StarkVector {
  try {
    return validateVector(JSON.parse(readFileSync(file, 'utf8')));
  } catch (e) {
    throw infrastructure('benchmark', `vector ${file}: ${(e as Error).message}`);
  }
}
