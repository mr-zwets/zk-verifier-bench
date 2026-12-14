// The reference verifier of a proof format, as the tamper generator uses it (HARNESS-CHANGES task 8):
// every proof-level tamper the harness generates must be rejected by a verifier that is not the
// entry's. If the reference accepts a tamper, the tamper is not an invalid proof and demanding that
// Script rejects it would be wrong. That is the harness's fault, never the entry's.
//
// p3b-v1: `reference/p3b-v1/verify-batch.mjs`, a byte-identical copy of bch-zk-verifiers
// `stark/plonky3-batch/verifier/verify-batch.mjs` (reference/p3b-v1/SOURCE.json has commit and hash;
// reference.test.ts checks the hash). It is JavaScript the harness trusts, and it runs in the harness
// process, not in the encoder sandbox.
//
// The verifying key is read from the set's file in the statement package (`stark-vk-v1`:
// `{params, shape, dag, preprocessedCommitment, calc, …}`, `stark/statements/<category>/vk/<set>.json`;
// `statements.ts` `loadPublicSet` gives the path). The older fixture form
// `{set, shape, dag, preprocessed_commitment}` is read as well.
import { readFileSync } from 'node:fs';
import type { OpenProverOptions } from './open-prover.js';
import { infrastructure } from './types.js';

export type ReferenceConfig =
  | {
    kind?: 'builtin';
    /** proof format of the vectors, `benchmark.json` sets[...].format */
    format: string;
    /** verifying-key data of the set */
    vkPath: string;
  }
  | {
    kind: 'open-prover';
    /** proof format of the open-system entry */
    format: string;
    /** real path of the open-system entry directory */
    entryDir: string;
    /** deterministic prover implementation kind */
    proverKind: 'wasm' | 'js';
    /** statement id (e.g. "private-spend/M1") */
    statement: string;
    /** sandbox options for the prover */
    proverOpts?: OpenProverOptions;
  };
export type ReferenceVerdict = { accept: true } | { accept: false; why: string };
/** One element of a proof as the reference parser reads it: a digest, a list count, a base lane, an
 * extension element (several lanes) or a PoW witness. */
export interface ProofElement {
  label: string;
  kind: 'digest' | 'count' | 'base' | 'ext' | 'pow';
  at: number;
  len: number;
}
export interface Reference {
  format: string;
  /** `publicValues`: decimal strings, all instances concatenated in instance order */
  verify(publicValues: string[], proof: Uint8Array): ReferenceVerdict;
  /**
   * The element map of a well-formed proof, from the wire format alone (the reference parser and the
   * verifying key). The tamper generator does not use it: it places its edits by the vector's
   * `sections` and `unit`. This is the independent check of that metadata (tamper.test.ts), and what a
   * vector without `sections` could be given until the prover emits them (HARNESS-CHANGES task 3).
   */
  elements(proof: Uint8Array): ProofElement[];
}

export const REFERENCE_FORMATS = ['p3b-v1'] as const;
const P3B_MODULE = new URL('./reference/p3b-v1/verify-batch.mjs', import.meta.url);

// integers above 2^53 in verifying-key data keep their exact text (as the upstream case generator reads them)
const exact = (_k: string, x: unknown, ctx: { source: string }) =>
  typeof x === 'number' && !Number.isSafeInteger(x) ? (JSON as unknown as { rawJSON(s: string): unknown }).rawJSON(ctx.source) : x;

interface P3bModule {
  vkFromVector(v: unknown): { inst: { numPublic: number }[] };
  verify(vk: unknown, pis: bigint[][], buf: Buffer): unknown;
  parse(buf: Buffer, vk: unknown, rec: (e: ProofElement) => void): unknown;
  V: new (...a: never[]) => Error;
}

export async function loadReference(cfg: ReferenceConfig): Promise<Reference> {
  if (cfg.kind === 'open-prover') throw infrastructure('reject', 'open-prover reference verifiers run via batch verifyOpenProofs');
  if (cfg.format !== 'p3b-v1') throw infrastructure('reject', `no reference verifier for proof format "${cfg.format}"`);
  let mod: P3bModule, vk: ReturnType<P3bModule['vkFromVector']>;
  try {
    mod = (await import(P3B_MODULE.href)) as P3bModule;
    const file = JSON.parse(readFileSync(cfg.vkPath, 'utf8'), exact as never) as Record<string, unknown>;
    // stark-vk-v1 names the set parameters `params`; the reference reads them as `set`
    vk = mod.vkFromVector(file.schema === 'stark-vk-v1' ? { set: file.params, shape: file.shape, dag: file.dag, preprocessed_commitment: file.preprocessedCommitment } : file);
  } catch (e) {
    throw infrastructure('reject', `reference verifier: cannot load ${cfg.vkPath}: ${(e as Error).message}`);
  }
  const widths = vk.inst.map((i) => i.numPublic);
  const total = widths.reduce((a, b) => a + b, 0);
  return {
    format: cfg.format,
    verify(publicValues, proof) {
      if (publicValues.length !== total) return { accept: false, why: `expected ${total} public values, got ${publicValues.length}` };
      const pis: bigint[][] = [];
      let o = 0;
      for (const w of widths) { pis.push(publicValues.slice(o, o + w).map(BigInt)); o += w; }
      try {
        mod.verify(vk, pis, Buffer.from(proof));
        return { accept: true };
      } catch (e) {
        // `V` is the verifier's own "reject". Anything else is a bug in the reference or in the vector.
        if (e instanceof mod.V) return { accept: false, why: e.message };
        throw infrastructure('reject', `reference verifier failed: ${(e as Error).stack ?? e}`);
      }
    },
    elements(proof) {
      const out: ProofElement[] = [];
      try {
        mod.parse(Buffer.from(proof), vk, (e) => out.push({ label: e.label, kind: e.kind, at: e.at, len: e.len }));
      } catch (e) {
        throw infrastructure('reject', `reference parser: not a well-formed ${cfg.format} proof for this verifying key: ${(e as Error).message}`);
      }
      return out;
    },
  };
}
