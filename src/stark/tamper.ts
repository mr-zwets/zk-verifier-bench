// Tamper generator and G-reject (HARNESS-CHANGES task 8, RULES §6).
//
// The harness makes every tamper. The entry supplies none. A tamper is one of:
//
//   proof level        one value-changing mutation per field instance of the proof, placed by the
//                      vector's `sections` and their `unit` (lane: another residue mod p; digest: one
//                      bit; PoW witness: incremented). The tampered proof goes through the entry's
//                      encoder.
//   statement level    NF changed; an NF lane that is not below p; a valid proof for another tree; a
//                      valid proof for another parameter set; proof A with statement B. Also through
//                      the encoder.
//   defective proofs   proofs of a true statement that the pinned prover made with one deviation (a
//                      changed trace cell, a PoW witness that is not ground, a wrong folding or batching
//                      challenge on the prover's side). Their transcript is consistent, so exactly one
//                      check of a verifier rejects each (RULES §6, DEVIATIONS §24). Through the encoder.
//   transaction level  the verdict transaction's outputs changed; one bit flipped in an unlocking push;
//                      a pushed item one byte shorter or longer, an extra item under the stack; two
//                      pushed items of the same length exchanged (inside one input, or between two).
//                      No encoder: the honest transactions are edited.
//   chain (G-chain)    an input dropped, added or swapped; a part of another run mixed in. The cases are
//                      built in gates.ts and judged here.
//
// A tamper is judged on the limit-free consensus VM (`freeVm`), input by input, transaction by
// transaction: it is rejected when one input of one transaction evaluates false. Only Script counts.
// libauth's whole-transaction checks (value balance, token rules, sizes) are not used, so a tamper is
// never "rejected" by a rule that an attacker could satisfy another way.
//
// Nothing here builds or searches for an accepting input. Every case is a fixed, blind edit of an
// honest run, and the only question asked is whether Script rejects it.
//
// Work is spread over worker threads (`runCases`, tamper-worker.ts). The encoder runs in the sandbox
// of sandbox.ts, one process per batch of cases.
import { Worker } from 'node:worker_threads';
import { decodeAuthenticationInstructions, authenticationInstructionIsMalformed, encodeAuthenticationInstruction, encodeDataPush, sha256, type Output } from '@bitauth/libauth';
import type { LoadedEntry } from './entry.js';
import { verifyOpenProofs } from './open-prover.js';
import { loadReference, type Reference, type ReferenceConfig } from './reference.js';
import { assembleRun, buildRun, carryStatementToken, FREE_VM_FACTOR, freeVm, isResourceLimitError, outputFromJson, planSpec, type BuiltRun, type RunSpec, type Vm } from './run.js';
import { runEncoder, type EncodeOutcome, type SandboxOptions } from './sandbox.js';
import {
  bytesToHex, candidate, hexToBytes, infrastructure, StarkFailure,
  type Benchmark, type EncodeRequest, type EncodeResponse, type FailClass, type FailGate, type Finding, type OutputJson, type StarkVector, type VectorSection,
} from './types.js';

// ---------------------------------------------------------------------------------------------
// what the generator must know about a proof format and a statement
// ---------------------------------------------------------------------------------------------

/** Per proof format: the size of a lane and its modulus (a lane is a canonical residue, little-endian),
 * and the digest size. An `ext` section is a run of lanes, so the extension degree is not needed. */
export const FORMATS: Record<string, { laneBytes: number; modulus: bigint; digestBytes: number }> = {
  'p3b-v1': { laneBytes: 8, modulus: 0xffff_ffff_0000_0001n, digestBytes: 32 },
};
/** Base-field moduli for open-system entries that declare their own proof format. */
export const FIELD_MODULI: Record<string, { laneBytes: number; modulus: bigint }> = {
  goldilocks: { laneBytes: 8, modulus: 0xffff_ffff_0000_0001n },
  koalabear: { laneBytes: 4, modulus: 0x7f00_0001n },
  babybear: { laneBytes: 4, modulus: 0x7800_0001n },
  m31: { laneBytes: 4, modulus: 0x7fff_ffffn },
};
/** Per statement: which public values are witness items (outside script constants and CTX). */
export const STATEMENTS: Record<string, {
  /** M1: nullifier lanes [from, to), canonical < p */
  nf?: [from: number, to: number];
  /** M2: raw 256-bit BLAKE3 nullifier lanes [from, to) (each < 2^64) */
  nfHash?: [from: number, to: number];
  /** G1: raw u64 hash lanes [from, to) (each < 2^64) */
  progHash?: [from: number, to: number];
  /** G1: initial state lanes [from, to), canonical < G1_P */
  stateIn?: [from: number, to: number];
  /** G1: final state lanes [from, to), canonical < G1_P */
  stateOut?: [from: number, to: number];
}> = {
  'private-spend/M1': { nf: [4, 8] },
  'private-spend-blake3/M2': { nfHash: [4, 8] },
  'general-program/G1': { progHash: [0, 4], stateIn: [4, 8], stateOut: [8, 12] },
};

// ---------------------------------------------------------------------------------------------
// cases
// ---------------------------------------------------------------------------------------------

/** One honest run of the entry: the request the encoder got and its checked answer. */
export interface HonestRun {
  name: string;
  request: EncodeRequest;
  encoded: EncodeResponse;
}
/** A proof this entry must not accept: a valid one for another tree or under another parameter set,
 * or a defective one of a true statement of this tree and set. */
export interface ForeignProof {
  name: string;
  kind: 'other-tree' | 'other-set' | 'defect';
  request: EncodeRequest;
  /** `defect` only: the prover's kind (`witness#0`, `pow-batch`, `fold`, …) and the one check that rejects it */
  defect?: { kind: string; rejectedBy: string };
}
/** The defective proofs of a `stark-defects-v1` file as proofs an entry must not accept. `name` says
 * which statement they belong to (`public/00`, `fresh/000`). */
export const defectProofs = (name: string, d: { publicValues: string[]; outputs: OutputJson[]; defects: { kind: string; rejectedBy: string; proofHex: string }[] }): ForeignProof[] =>
  d.defects.map((p) => ({ name, kind: 'defect', request: { proofHex: p.proofHex, publicValues: d.publicValues, outputs: d.outputs }, defect: { kind: p.kind, rejectedBy: p.rejectedBy } }));
/** `witness#2` -> `proof:defect-witness`: one family per kind of deviation */
export const defectFamily = (kind: string): string => `proof:defect-${kind.replace(/#\d+$/, '')}`;
export const honestRun = (v: StarkVector, encoded: EncodeResponse): HonestRun => ({ name: `${v.set}#${v.index}`, request: { proofHex: v.proofHex, publicValues: v.publicValues, outputs: v.outputs }, encoded });

/** An edit of an honest run's transactions. Indexes are those of the honest run. */
export type Edit =
  /** one bit of one pushed item; the item is pushed again in its minimal encoding */
  | { op: 'flip'; tx: number; input: number; push: number; byte: number; bit: number }
  /** one pushed item replaced (used for an empty item, which has no bit to flip) */
  | { op: 'item'; tx: number; input: number; push: number; hex: string }
  | { op: 'outputs'; tx: number; outputs: OutputJson[] }
  | { op: 'drop'; tx: number; input: number }
  /** `inputs`: the two inputs change places. `unlockings`: only their unlockings do. */
  | { op: 'swap'; tx: number; a: number; b: number; what: 'inputs' | 'unlockings' }
  /** one more input: a harness coin locked by OP_1, or a second coin like input `copyOf`'s with its unlocking */
  | { op: 'add'; tx: number; at: 'first' | 'last'; copyOf?: number }
  /** the unlocking of the same input of another run */
  | { op: 'unlockingFrom'; tx: number; input: number; run: number }
  /** the unlockings and outputs of the same transaction of another run */
  | { op: 'txFrom'; tx: number; run: number }
  /** one more item under every item of the unlocking (pushed first) */
  | { op: 'under'; tx: number; input: number; hex: string }
  /** the input spends a coin of the harness instead: same value and token, a locking that accepts any
   * unlocking (`ANY_UNLOCKING`). The unlocking stays, so the other inputs can still read it. */
  | { op: 'foreignCoin'; tx: number; input: number };

type Ref = { run: number } | { foreign: number };
export type TamperCase =
  /** the unchanged run on the limit-free VM: must be accepted, or no rejection below means anything */
  | { kind: 'honest'; id: string; family: string; run: number }
  | { kind: 'proof'; id: string; family: string; run: number; at: number; hex: string }
  | { kind: 'request'; id: string; family: string; proof: Ref; statement: Ref; publicValues?: string[]; differFrom: number[]; mayRefuse: boolean; reference: boolean }
  | { kind: 'edit'; id: string; family: string; run: number; edits: Edit[] };

export type Outcome =
  | 'rejected'           // an input evaluated false: what every tamper must do
  | 'accepted'           // every input of every transaction evaluated true
  | 'stopped'            // an input's evaluation reached a limit of the limit-free VM: no check rejected it
  | 'refused'            // encoder rule: encode() threw, or its answer does not fit the plan
  | 'same-bytes'         // encoder rule: the answer is the one of an honest run, so the changed field is ignored
  | 'not-shape-valid'    // a proof for another set that the encoder refused: allowed (RULES §6, "malformed by length")
  | 'identical'          // the edit changed nothing, or gave exactly another honest run: not a tamper
  | 'not-buildable'      // the edit gives no transaction (an input that spends a missing output)
  | 'reference-accepts'; // the reference verifier accepts the tampered proof: the tamper is not invalid
export interface CaseResult {
  id: string;
  family: string;
  outcome: Outcome;
  /** where it was rejected */
  tx?: number;
  input?: number;
  error?: string;
  /** transactions the tamper changed and that were fully accepted before the rejection ("partial-check") */
  partial?: number[];
  /** defective proofs only: every input that evaluates false, not just the first (see `rejectingInputs`) */
  rejectingInputs?: InputRef[];
}
export interface InputRef { tx: number; input: number }

const sameBytes = (a: Uint8Array, b: Uint8Array) => a.length === b.length && Buffer.compare(a, b) === 0;

// ---- proof level ----

const leToBig = (b: Uint8Array): bigint => { let v = 0n; for (let i = b.length - 1; i >= 0; i--) v = (v << 8n) | BigInt(b[i]!); return v; };
const bigToLe = (v: bigint, n: number): Uint8Array => { const b = new Uint8Array(n); let x = v; for (let i = 0; i < n; i++) { b[i] = Number(x & 0xffn); x >>= 8n; } return b; };
const family = (prefix: string, section: string) => `${prefix}:${section.replace(/\[\d+\]/g, '[]')}`;

export interface ProofCases {
  cases: TamperCase[];
  /** sections with no case: `count` sections (a changed count is a container malformed by length) and empty sections */
  skipped: { section: string; reason: string }[];
}
/**
 * The proof-level tampers of one run. `full`: every unit of every section. `light`: the first and the
 * last unit of every section (RULES §6: "full sweep on two runs; first and last unit of every section
 * on the rest").
 *
 *   lane, ext   every 8-byte lane becomes another canonical residue: v + d mod p, d from a short cycle
 *               (1, p - 1, 2^32, 2^63 mod p) so that low and high bytes both change across a section
 *   pow         the witness plus 1 mod p
 *   digest      one bit flipped; the bit position moves through the digest with the unit index
 *   bytes       one bit of each byte flipped
 *   count       no case
 *
 * In both modes, the first and the last lane of every lane, ext and pow section also get one
 * non-canonical value (all bits set, which is at least p). The rules ask for value-changing mutations
 * only; a format that says "a lane must be below p, else reject" makes this an invalid proof as well.
 */
export function proofCases(
  run: number,
  format: string,
  proofHex: string,
  sections: VectorSection[],
  mode: 'full' | 'light',
  opts?: { field?: string; digestBytes?: number; openSystem?: boolean },
): ProofCases {
  const builtin = FORMATS[format];
  const proof = hexToBytes(proofHex);
  const cases: TamperCase[] = [];
  const skipped: ProofCases['skipped'] = [];

  // Open-system format-agnostic fallback: when sections are omitted, sweep raw proof bytes directly
  // (filtered through `prover verify` so only invalid proofs are expected to reject).
  if (!builtin && opts?.openSystem && sections.length === 0) {
    if (proof.length === 0) return { cases, skipped };
    const positions = mode === 'full'
      ? (() => {
        const stride = Math.max(1, Math.floor(proof.length / 256));
        const pos = new Set<number>();
        for (let b = 0; b < proof.length; b += stride) pos.add(b);
        pos.add(proof.length - 1);
        return [...pos];
      })()
      : [...new Set([0, proof.length >> 1, proof.length - 1])];
    positions.forEach((at, idx) => {
      const flipped = Uint8Array.of(proof[at]! ^ (1 << (idx % 8)));
      cases.push({ kind: 'proof', id: `r${run}/proof/raw#b${at}`, family: 'proof:raw-byte-flip', run, at, hex: bytesToHex(flipped) });
    });
    return { cases, skipped };
  }

  const fieldSpec = opts?.field && Object.hasOwn(FIELD_MODULI, opts.field) ? FIELD_MODULI[opts.field]! : FIELD_MODULI.goldilocks!;
  const f = builtin ?? (opts?.openSystem ? { ...fieldSpec, digestBytes: opts.digestBytes ?? 32 } : undefined);
  if (!f) throw infrastructure('reject', `no tamper rules for proof format "${format}"`);
  const deltas = [1n, f.modulus - 1n, ...(f.laneBytes >= 8 ? [1n << 32n, (1n << 63n) % f.modulus] : [1n << 16n, (1n << 30n) % f.modulus])];
  const nonCanonical: TamperCase[] = [];
  for (const s of sections) {
    if (s.unit === 'count') { skipped.push({ section: s.name, reason: 'a changed count is a container malformed by length' }); continue; }
    const size = s.unit === 'digest' ? f.digestBytes : s.unit === 'bytes' ? 1 : f.laneBytes;
    if (s.len % size !== 0) throw infrastructure('reject', `section ${s.name}: ${s.len} bytes is not a whole number of ${size}-byte ${s.unit} units`);
    const n = s.len / size;
    if (n === 0) { skipped.push({ section: s.name, reason: 'empty' }); continue; }
    const units = mode === 'full' ? Array.from({ length: n }, (_, k) => k) : [...new Set([0, n - 1])];
    for (const k of units) {
      const at = s.at + k * size;
      const unit = proof.slice(at, at + size);
      if (s.unit === 'digest') {
        const byte = (3 * k) % size;
        unit[byte] = unit[byte]! ^ (1 << (k % 8));
      } else if (s.unit === 'bytes') {
        unit[0] = unit[0]! ^ (1 << (k % 8));
      } else {
        const v = leToBig(unit);
        if (v >= f.modulus) throw infrastructure('reject', `section ${s.name} unit ${k}: the vector holds a non-canonical lane`);
        unit.set(bigToLe((v + (s.unit === 'pow' ? 1n : deltas[k % deltas.length]!)) % f.modulus, size));
      }
      cases.push({ kind: 'proof', id: `r${run}/proof/${s.name}#${k}`, family: family('proof', s.name), run, at, hex: bytesToHex(unit) });
    }
    if (s.unit === 'lane' || s.unit === 'ext' || s.unit === 'pow') {
      for (const k of new Set([0, n - 1])) nonCanonical.push({ kind: 'proof', id: `r${run}/proof/${s.name}#${k}/non-canonical`, family: 'proof:non-canonical-lane', run, at: s.at + k * size, hex: 'ff'.repeat(size) });
    }
  }
  if ((1n << BigInt(8 * f.laneBytes)) - 1n >= f.modulus) cases.push(...nonCanonical);
  return { cases, skipped };
}

// ---- statement level ----

/** A statement is the public values and the outputs. */
const sameStatement = (a: EncodeRequest, b: EncodeRequest) => JSON.stringify([a.publicValues, a.outputs]) === JSON.stringify([b.publicValues, b.outputs]);

export function statementCases(
  statement: string,
  format: string,
  runs: HonestRun[],
  foreign: ForeignProof[],
  opts?: { field?: string; digestBytes?: number },
): TamperCase[] {
  const cases: TamperCase[] = [];
  const layout = STATEMENTS[statement];
  const f = FORMATS[format]
    ?? (opts?.field && Object.hasOwn(FIELD_MODULI, opts.field) ? { ...FIELD_MODULI[opts.field]!, digestBytes: opts.digestBytes ?? 32 }
      : (statement === 'private-spend/M1' || statement === 'private-spend-blake3/M2' || statement === 'general-program/G1') ? FORMATS['p3b-v1'] : undefined);
  if (layout && f) {
    runs.forEach((r, i) => {
      if (layout.nf) {
        for (let k = layout.nf[0]; k < layout.nf[1]; k++) {
          const publicValues = r.request.publicValues.slice();
          publicValues[k] = ((BigInt(publicValues[k]!) + 1n) % f.modulus).toString();
          cases.push({ kind: 'request', id: `r${i}/statement/nf#${k - layout.nf[0]}`, family: 'statement:nf-changed', proof: { run: i }, statement: { run: i }, publicValues, differFrom: [i], mayRefuse: false, reference: true });
        }
        // an NF lane that is not a residue: every bit set. The statement says "each lane < p" (RULES §2.1),
        // so Script must reject it. An encoder may refuse it: it is not a statement of the format.
        const top = (1n << BigInt(8 * f.laneBytes)) - 1n;
        if (top >= f.modulus) {
          for (let k = layout.nf[0]; k < layout.nf[1]; k++) {
            const publicValues = r.request.publicValues.slice();
            publicValues[k] = top.toString();
            cases.push({ kind: 'request', id: `r${i}/statement/nf#${k - layout.nf[0]}/out-of-range`, family: 'statement:nf-out-of-range', proof: { run: i }, statement: { run: i }, publicValues, differFrom: [i], mayRefuse: true, reference: true });
          }
        }
      }
      if (layout.nfHash) {
        for (let k = layout.nfHash[0]; k < layout.nfHash[1]; k++) {
          const publicValues = r.request.publicValues.slice();
          publicValues[k] = (BigInt(publicValues[k]!) ^ 1n).toString();
          cases.push({ kind: 'request', id: `r${i}/statement/nf#${k - layout.nfHash[0]}`, family: 'statement:nf-changed', proof: { run: i }, statement: { run: i }, publicValues, differFrom: [i], mayRefuse: false, reference: true });
        }
      }
      if (layout.progHash) {
        for (let k = layout.progHash[0]; k < layout.progHash[1]; k++) {
          const publicValues = r.request.publicValues.slice();
          publicValues[k] = (BigInt(publicValues[k]!) ^ 1n).toString();
          cases.push({ kind: 'request', id: `r${i}/statement/prog-hash#${k - layout.progHash[0]}`, family: 'statement:prog-hash-changed', proof: { run: i }, statement: { run: i }, publicValues, differFrom: [i], mayRefuse: false, reference: true });
        }
      }
      const g1Mod = FIELD_MODULI.goldilocks!.modulus;
      const u64Max = (1n << 64n) - 1n;
      for (const [range, label, fam] of [
        [layout.stateIn, 'state-in', 'statement:state-in-changed'],
        [layout.stateOut, 'state-out', 'statement:state-out-changed'],
      ] as const) {
        if (!range) continue;
        for (let k = range[0]; k < range[1]; k++) {
          const publicValues = r.request.publicValues.slice();
          publicValues[k] = ((BigInt(publicValues[k]!) + 1n) % g1Mod).toString();
          cases.push({ kind: 'request', id: `r${i}/statement/${label}#${k - range[0]}`, family: fam, proof: { run: i }, statement: { run: i }, publicValues, differFrom: [i], mayRefuse: false, reference: true });
          const hi = r.request.publicValues.slice();
          hi[k] = u64Max.toString();
          cases.push({ kind: 'request', id: `r${i}/statement/${label}#${k - range[0]}/out-of-range`, family: 'statement:state-out-of-range', proof: { run: i }, statement: { run: i }, publicValues: hi, differFrom: [i], mayRefuse: true, reference: true });
        }
      }
    });
  }
  // proof A with statement B: for every run, the next run (cyclically) whose statement differs
  runs.forEach((a, i) => {
    for (let d = 1; d < runs.length; d++) {
      const j = (i + d) % runs.length;
      if (sameStatement(a.request, runs[j]!.request)) continue;
      cases.push({ kind: 'request', id: `r${i}/statement/with-statement-of-r${j}`, family: 'statement:proof-A-statement-B', proof: { run: i }, statement: { run: j }, differFrom: [i, j], mayRefuse: false, reference: false });
      break;
    }
  });
  foreign.forEach((p, n) => {
    if (p.kind === 'defect') {
      // a defective proof of a true statement: shape-valid, so the encoder must encode it, and its
      // encoding must differ from the honest run of the same statement. The reference must reject it.
      const same = runs.map((r, i) => (sameStatement(r.request, p.request) ? i : -1)).filter((i) => i >= 0);
      cases.push({ kind: 'request', id: `defect/${p.name}/${p.defect!.kind}`, family: defectFamily(p.defect!.kind), proof: { foreign: n }, statement: { foreign: n }, differFrom: same, mayRefuse: false, reference: true });
      return;
    }
    cases.push({ kind: 'request', id: `foreign/${p.kind}/${p.name}`, family: `statement:${p.kind}`, proof: { foreign: n }, statement: { foreign: n }, differFrom: [], mayRefuse: p.kind === 'other-set', reference: false });
  });
  return cases;
}

// ---- transaction level: the verdict transaction's outputs ----

/** A token category of the harness for output tampers. No outpoint of any chain. */
export const TAMPER_CATEGORY = bytesToHex(sha256.hash(new TextEncoder().encode('verifier.cash stark harness: tamper token v1')));
const EXTRA_OUTPUT: OutputJson = { lockingBytecode: '76a914' + bytesToHex(sha256.hash(new TextEncoder().encode('verifier.cash stark harness: extra output v1'))).slice(0, 40) + '88ac', valueSatoshis: '1000' };
const flipHex = (hex: string, byte: number, bit: number) => { const b = hexToBytes(hex); b[byte] = b[byte]! ^ (1 << bit); return bytesToHex(b); };

/** Changed verdict outputs (RULES §6: "value, recipient, extra output, token"), for every output. */
export function outputCases(run: number, verdictTx: number, outputs: OutputJson[]): TamperCase[] {
  const cases: TamperCase[] = [];
  const add = (what: string, changed: OutputJson[]) => cases.push({ kind: 'edit', id: `r${run}/outputs/${what}`, family: 'tx:verdict-outputs', run, edits: [{ op: 'outputs', tx: verdictTx, outputs: changed }] });
  const withOutput = (j: number, o: OutputJson) => outputs.map((x, i) => (i === j ? o : x));
  outputs.forEach((o, j) => {
    const value = BigInt(o.valueSatoshis);
    add(`o${j}.value+1`, withOutput(j, { ...o, valueSatoshis: (value + 1n).toString() }));
    if (value > 0n) add(`o${j}.value-1`, withOutput(j, { ...o, valueSatoshis: (value - 1n).toString() }));
    if (o.lockingBytecode.length > 0) add(`o${j}.recipient`, withOutput(j, { ...o, lockingBytecode: flipHex(o.lockingBytecode, o.lockingBytecode.length >> 2, 0) }));
    const t = o.token;
    if (!t) {
      add(`o${j}.token-added-fungible`, withOutput(j, { ...o, token: { category: TAMPER_CATEGORY, amount: '1' } }));
      add(`o${j}.token-added-nft`, withOutput(j, { ...o, token: { category: TAMPER_CATEGORY, capability: 'none', commitment: '' } }));
    } else {
      const { token: _removed, ...bare } = o;
      add(`o${j}.token-removed`, withOutput(j, bare));
      add(`o${j}.token-category`, withOutput(j, { ...o, token: { ...t, category: flipHex(t.category, 0, 0) } }));
      add(`o${j}.token-amount+1`, withOutput(j, { ...o, token: { ...t, amount: (BigInt(t.amount ?? '0') + 1n).toString() } }));
      if (t.capability !== undefined) {
        add(`o${j}.token-capability`, withOutput(j, { ...o, token: { ...t, capability: t.capability === 'none' ? 'mutable' : 'none' } }));
        add(`o${j}.token-commitment`, withOutput(j, { ...o, token: { ...t, commitment: t.commitment ? flipHex(t.commitment, 0, 0) : '00' } }));
      }
    }
  });
  add('extra-output', [...outputs, EXTRA_OUTPUT]);
  if (outputs.length > 1) {
    add('last-output-removed', outputs.slice(0, -1));
    if (JSON.stringify(outputs[0]) !== JSON.stringify(outputs[1])) add('outputs-0-1-swapped', [outputs[1]!, outputs[0]!, ...outputs.slice(2)]);
  }
  return cases;
}

// ---- transaction level: bit flips in every unlocking push ----

export interface PushItem {
  /** index of the instruction in the unlocking */
  index: number;
  /** byte range of the instruction in the unlocking */
  start: number;
  end: number;
  /** the stack item the instruction pushes */
  data: Uint8Array;
}
/** The pushes of an unlocking with their byte ranges. An instruction that is not a push has no item. */
export function decodePushes(unlocking: Uint8Array): PushItem[] {
  const items: PushItem[] = [];
  let at = 0;
  decodeAuthenticationInstructions(unlocking).forEach((ins, index) => {
    if (authenticationInstructionIsMalformed(ins)) { at = unlocking.length; return; }
    const start = at;
    at += encodeAuthenticationInstruction(ins).length;
    const op = ins.opcode;
    if ('data' in ins) items.push({ index, start, end: at, data: ins.data as Uint8Array });
    else if (op === 0x4f) items.push({ index, start, end: at, data: Uint8Array.of(0x81) });
    else if (op >= 0x51 && op <= 0x60) items.push({ index, start, end: at, data: Uint8Array.of(op - 0x50) });
  });
  if (at !== unlocking.length) throw infrastructure('reject', 'an unlocking does not decode to the bytes it was built from');
  return items;
}
const replacePush = (unlocking: Uint8Array, item: PushItem, data: Uint8Array): Uint8Array =>
  Uint8Array.from([...unlocking.subarray(0, item.start), ...encodeDataPush(data), ...unlocking.subarray(item.end)]);

/**
 * Which bits of a pushed item are flipped, one case each.
 *   light             the lowest bit of the first byte, one bit of the middle byte, the highest bit of the last byte
 *   full, <= 8 B      the lowest and the highest bit of every byte
 *   full, <= 64 B     one bit of every byte
 *   full, longer      one bit of every `stride`-th byte, and the highest bit of the last byte. The default
 *                     stride 7 is odd, so over a run of 8-byte lanes every byte position of a lane is hit,
 *                     and the bit number advances every 8 cases, so every (byte position, bit) pair is.
 */
export function flipPositions(length: number, mode: 'full' | 'light', stride: number): { byte: number; bit: number }[] {
  if (length === 0) return [];
  const out = new Map<string, { byte: number; bit: number }>();
  const put = (byte: number, bit: number) => out.set(`${byte}.${bit}`, { byte, bit });
  if (mode === 'light') {
    put(0, 0); put(length >> 1, 3); put(length - 1, 7);
  } else if (length <= 8) {
    for (let b = 0; b < length; b++) { put(b, 0); put(b, 7); }
  } else if (length <= 64) {
    for (let b = 0; b < length; b++) put(b, b % 8);
  } else {
    for (let n = 0, b = 0; b < length; n++, b += stride) put(b, (n >> 3) & 7);
    put(length - 1, 7);
  }
  return [...out.values()];
}
export function pushCases(run: number, encoded: EncodeResponse, mode: 'full' | 'light', stride: number): TamperCase[] {
  const cases: TamperCase[] = [];
  encoded.txs.forEach((tx, k) => tx.unlockings.forEach((hex, i) => {
    for (const item of decodePushes(hexToBytes(hex))) {
      const where = `r${run}/flip/t${k}.i${i}.p${item.index}`;
      if (item.data.length === 0) cases.push({ kind: 'edit', id: `${where}/empty-to-01`, family: 'tx:push-bit-flip', run, edits: [{ op: 'item', tx: k, input: i, push: item.index, hex: '01' }] });
      for (const { byte, bit } of flipPositions(item.data.length, mode, stride)) {
        cases.push({ kind: 'edit', id: `${where}/b${byte}.${bit}`, family: 'tx:push-bit-flip', run, edits: [{ op: 'flip', tx: k, input: i, push: item.index, byte, bit }] });
      }
    }
  }));
  return cases;
}
/** `r<run>/flip/t<tx>.i<input>.p<push>/...` or `r<run>/shape/t<tx>.i<input>.p<push>/...` -> the push a
 * bit-flip or length case belongs to */
export const pushOfCase = (id: string): { tx: number; input: number; push: number } | null => {
  const m = /\/(?:flip|shape)\/t(\d+)\.i(\d+)\.p(\d+)\//.exec(id);
  return m ? { tx: Number(m[1]), input: Number(m[2]), push: Number(m[3]) } : null;
};

// ---- transaction level: the length of every pushed item, and the depth of the stack ----

/**
 * Every pushed item one byte shorter (its last byte removed) and one byte longer (a zero byte added):
 * a script that splits an item at fixed offsets, or reads it as a number, without checking its size
 * accepts these. And one empty item under each input's stack. A length case belongs to its push like a
 * bit flip does: accepted on a push that claims.json lists as malleable it is counted there, on any
 * other push it fails the gate.
 */
export function shapeCases(run: number, encoded: EncodeResponse): TamperCase[] {
  const cases: TamperCase[] = [];
  encoded.txs.forEach((tx, k) => tx.unlockings.forEach((hex, i) => {
    for (const item of decodePushes(hexToBytes(hex))) {
      const where = `r${run}/shape/t${k}.i${i}.p${item.index}`;
      const data = bytesToHex(item.data);
      if (item.data.length > 0) cases.push({ kind: 'edit', id: `${where}/shorter`, family: 'tx:push-length', run, edits: [{ op: 'item', tx: k, input: i, push: item.index, hex: data.slice(0, -2) }] });
      cases.push({ kind: 'edit', id: `${where}/longer`, family: 'tx:push-length', run, edits: [{ op: 'item', tx: k, input: i, push: item.index, hex: data + '00' }] });
    }
    cases.push({ kind: 'edit', id: `r${run}/depth/t${k}.i${i}/item-under`, family: 'tx:stack-depth', run, edits: [{ op: 'under', tx: k, input: i, hex: '' }] });
  }));
  return cases;
}

// ---- transaction level: two pushed items of the same length exchanged ----

/**
 * Values that are valid in one place, moved to another: two pushed items of the same length and
 * different bytes change places. A bit flip gives a value that is valid nowhere; this gives one that
 * some check of the same run accepts (the opening of another query, the partial sum of another
 * range, another PoW witness), so only a check that binds the value to its place rejects it.
 *   inside one input   every item with the next later item of the same length
 *   between two inputs the items at the same instruction index. `full`: every pair of inputs.
 *                      `light`: neighbouring inputs.
 */
export function swapCases(run: number, encoded: EncodeResponse, mode: 'full' | 'light'): TamperCase[] {
  const cases: TamperCase[] = [];
  encoded.txs.forEach((tx, k) => {
    const items = tx.unlockings.map((hex) => decodePushes(hexToBytes(hex)));
    const add = (a: number, p: PushItem, b: number, q: PushItem) => {
      if (p.data.length !== q.data.length || sameBytes(p.data, q.data)) return;
      cases.push({ kind: 'edit', id: `r${run}/swap/t${k}.i${a}.p${p.index}~i${b}.p${q.index}`, family: 'tx:push-swap', run, edits: [
        { op: 'item', tx: k, input: a, push: p.index, hex: bytesToHex(q.data) },
        { op: 'item', tx: k, input: b, push: q.index, hex: bytesToHex(p.data) },
      ] });
    };
    items.forEach((list, a) => list.forEach((p, n) => {
      const q = list.slice(n + 1).find((x) => x.data.length === p.data.length && x.data.length > 0);
      if (q) add(a, p, a, q);
    }));
    for (let a = 0; a < items.length; a++) {
      for (let b = a + 1; b < (mode === 'full' ? items.length : Math.min(items.length, a + 2)); b++) {
        for (const p of items[a]!) {
          const q = items[b]!.find((x) => x.index === p.index);
          if (q && p.data.length > 0) add(a, p, b, q);
        }
      }
    }
  });
  return cases;
}
/** `r<run>/swap/t<tx>.i<a>.p<p>~i<b>.p<q>` -> the two pushes of a swap case */
export const pushesOfSwap = (id: string): { tx: number; input: number; push: number }[] | null => {
  const m = /\/swap\/t(\d+)\.i(\d+)\.p(\d+)~i(\d+)\.p(\d+)$/.exec(id);
  return m ? [{ tx: Number(m[1]), input: Number(m[2]), push: Number(m[3]) }, { tx: Number(m[1]), input: Number(m[4]), push: Number(m[5]) }] : null;
};

// ---------------------------------------------------------------------------------------------
// judging one case
// ---------------------------------------------------------------------------------------------

export type Judgement = { outcome: 'rejected' | 'stopped'; tx: number; input: number; error: string; partial: number[] } | { outcome: 'accepted'; partial: number[] };
/**
 * Is a tampered run rejected at or before its verdict transaction (RULES §6)? Transactions in order,
 * every input on the limit-free VM, until one evaluates false.
 *
 * `honest` is a run that the same VM accepted in full. A tampered transaction that is byte-identical
 * to the honest one (same inputs, same outpoints and so the same coins, same outputs) is that accepted
 * transaction and is not evaluated again. Within a changed transaction the inputs whose unlocking or
 * outpoint changed are evaluated first: any false input rejects the transaction, so the order changes
 * the cost and not the verdict. "Accepted" is only said after every input of every changed transaction
 * evaluated true.
 *
 * `stopped`: the false input did not fail a check; its evaluation reached a limit of the limit-free VM
 * (run.ts `FREE_VM_LIMITS`). RULES §6 counts a rejection only when it is a failed check, so this is
 * reported apart and the gates make a finding of it.
 */
export function judge(vm: Vm, honest: BuiltRun | null, tampered: BuiltRun): Judgement {
  const partial: number[] = [];
  for (const t of tampered.txs) {
    const h = honest?.txs[t.index];
    if (h && sameBytes(h.encoded, t.encoded)) continue;
    const inputs = t.transaction.inputs;
    const changed = (i: number) => {
      const a = h?.transaction.inputs[i], b = inputs[i]!;
      return !a || a.outpointIndex !== b.outpointIndex || !sameBytes(a.unlockingBytecode, b.unlockingBytecode) || !sameBytes(a.outpointTransactionHash, b.outpointTransactionHash);
    };
    const all = inputs.map((_, i) => i);
    for (const i of [...all.filter(changed), ...all.filter((i) => !changed(i))]) {
      const state = vm.evaluate({ inputIndex: i, sourceOutputs: t.sourceOutputs, transaction: t.transaction });
      const ok = vm.stateSuccess(state);
      if (ok !== true) return { outcome: isResourceLimitError(ok) ? 'stopped' : 'rejected', tx: t.index, input: i, error: ok, partial };
    }
    partial.push(t.index);
  }
  return { outcome: 'accepted', partial };
}

/**
 * Every input of a run that evaluates false on the limit-free VM, in order. `judge` stops at the first
 * one; this goes on. Used for the defective proofs (RULES §6): the inputs that reject one say where the
 * check is. An entry whose encoder judges the proof and writes another witness shows as "every input".
 */
export function rejectingInputs(vm: Vm, run: BuiltRun): InputRef[] {
  const out: InputRef[] = [];
  for (const t of run.txs) {
    t.transaction.inputs.forEach((_, i) => {
      if (vm.stateSuccess(vm.evaluate({ inputIndex: i, sourceOutputs: t.sourceOutputs, transaction: t.transaction })) !== true) out.push({ tx: t.index, input: i });
    });
  }
  return out;
}

/** A copy of a spec whose transactions can be edited without touching the original. */
const cloneSpec = (spec: RunSpec): RunSpec => ({ ...spec, txs: spec.txs.map((t) => ({ verdict: t.verdict, inputs: t.inputs.slice(), outputs: t.outputs.slice() })) });
const HARNESS_COIN: Output = { lockingBytecode: Uint8Array.of(0x51), valueSatoshis: 1000n };
/**
 * A locking of the harness that accepts every push-only unlocking, whatever it pushes: it drops every
 * item and leaves one true item.
 *   OP_DEPTH OP_BEGIN OP_DUP OP_0NOTEQUAL OP_IF OP_NIP OP_1SUB OP_ENDIF OP_DUP OP_NOT OP_UNTIL OP_DROP OP_1
 * Used for the foreign-coin tamper of G-chain: an input keeps its unlocking and spends this coin
 * instead of the entry's.
 */
export const ANY_UNLOCKING = hexToBytes('7465769263778c6876916675' + '51');

/** Apply edits to a copy of an honest run's spec. Throws RangeError for an edit that names nothing. */
export function editSpec(honest: BuiltRun[], run: number, edits: Edit[]): RunSpec {
  const base = honest[run]!;
  const spec = cloneSpec(base.spec);
  let extras = 0;
  const txOf = (k: number) => { const t = spec.txs[k]; if (!t) throw new RangeError(`no transaction ${k}`); return t; };
  const inputOf = (k: number, i: number) => { const x = txOf(k).inputs[i]; if (!x) throw new RangeError(`transaction ${k} has no input ${i}`); return x; };
  for (const e of edits) {
    const tx = txOf(e.tx);
    if (e.op === 'flip' || e.op === 'item') {
      const input = inputOf(e.tx, e.input);
      const item = decodePushes(input.unlocking).find((p) => p.index === e.push);
      if (!item) throw new RangeError(`transaction ${e.tx} input ${e.input}: instruction ${e.push} is not a push`);
      let data: Uint8Array;
      if (e.op === 'item') data = hexToBytes(e.hex);
      else {
        if (e.byte >= item.data.length) throw new RangeError(`push ${e.push} has no byte ${e.byte}`);
        data = item.data.slice();
        data[e.byte] = data[e.byte]! ^ (1 << e.bit);
      }
      tx.inputs[e.input] = { source: input.source, unlocking: replacePush(input.unlocking, item, data) };
    } else if (e.op === 'outputs') {
      tx.outputs = e.outputs.map(outputFromJson);
      if (tx.verdict) carryStatementToken(spec, tx.outputs);
    } else if (e.op === 'drop') {
      inputOf(e.tx, e.input);
      tx.inputs.splice(e.input, 1);
    } else if (e.op === 'swap') {
      const a = inputOf(e.tx, e.a), b = inputOf(e.tx, e.b);
      if (e.what === 'inputs') { tx.inputs[e.a] = b; tx.inputs[e.b] = a; }
      else { tx.inputs[e.a] = { source: a.source, unlocking: b.unlocking }; tx.inputs[e.b] = { source: b.source, unlocking: a.unlocking }; }
    } else if (e.op === 'add') {
      extras += 1;
      const input = e.copyOf === undefined
        ? { source: { kind: 'extra' as const, outpointIndex: extras, output: HARNESS_COIN }, unlocking: new Uint8Array(0) }
        : { source: { kind: 'extra' as const, outpointIndex: extras, output: base.txs[e.tx]!.sourceOutputs[e.copyOf]! }, unlocking: base.spec.txs[e.tx]!.inputs[e.copyOf]!.unlocking };
      if (!input.source.output) throw new RangeError(`transaction ${e.tx} has no input ${e.copyOf}`);
      if (e.at === 'first') tx.inputs.unshift(input); else tx.inputs.push(input);
    } else if (e.op === 'under') {
      const input = inputOf(e.tx, e.input);
      tx.inputs[e.input] = { source: input.source, unlocking: Uint8Array.from([...encodeDataPush(hexToBytes(e.hex)), ...input.unlocking]) };
    } else if (e.op === 'foreignCoin') {
      const input = inputOf(e.tx, e.input);
      const coin = base.txs[e.tx]?.sourceOutputs[e.input];
      if (!coin) throw new RangeError(`transaction ${e.tx} has no input ${e.input}`);
      extras += 1;
      tx.inputs[e.input] = { source: { kind: 'extra', outpointIndex: extras, output: { ...coin, lockingBytecode: ANY_UNLOCKING } }, unlocking: input.unlocking };
    } else if (e.op === 'unlockingFrom') {
      const other = honest[e.run]?.spec.txs[e.tx]?.inputs[e.input];
      if (!other) throw new RangeError(`run ${e.run} has no transaction ${e.tx} input ${e.input}`);
      tx.inputs[e.input] = { source: inputOf(e.tx, e.input).source, unlocking: other.unlocking };
    } else {
      const other = honest[e.run]?.spec.txs[e.tx];
      if (!other || other.inputs.length !== tx.inputs.length) throw new RangeError(`run ${e.run} has no matching transaction ${e.tx}`);
      tx.inputs = tx.inputs.map((x, i) => ({ source: x.source, unlocking: other.inputs[i]!.unlocking }));
      tx.outputs = other.outputs.slice();
    }
  }
  return spec;
}

// ---------------------------------------------------------------------------------------------
// the processor: a batch of cases -> their results (runs in a worker thread, or inline)
// ---------------------------------------------------------------------------------------------

export interface ProcessorContext {
  entry: LoadedEntry;
  benchmark: Benchmark;
  runs: HonestRun[];
  foreign: ForeignProof[];
  sandbox: SandboxOptions;
  /** check every proof-level tamper against the reference verifier of the format */
  reference?: ReferenceConfig;
}
export interface Timing {
  /** milliseconds summed over the threads */
  encodeMs: number;
  referenceMs: number;
  vmMs: number;
  /** encoder sandbox processes started */
  sandboxes: number;
}
export interface BatchResult {
  results: CaseResult[];
  timing: Timing;
}
const zeroTiming = (): Timing => ({ encodeMs: 0, referenceMs: 0, vmMs: 0, sandboxes: 0 });

/**
 * What the encoder is asked for a proof-level or statement-level case: the honest request with the
 * changed proof bytes, or the proof of one request with the statement of another. The processor below
 * and the node check (node-check.ts) both take a case's request from here.
 */
export function tamperRequest(c: Extract<TamperCase, { kind: 'proof' | 'request' }>, runs: HonestRun[], foreign: ForeignProof[]): EncodeRequest {
  const requestOf = (ref: Ref): EncodeRequest => ('run' in ref ? runs[ref.run]!.request : foreign[ref.foreign]!.request);
  if (c.kind === 'proof') {
    const r = runs[c.run]!.request;
    const proof = hexToBytes(r.proofHex);
    proof.set(hexToBytes(c.hex), c.at);
    return { ...r, proofHex: bytesToHex(proof) };
  }
  const statement = requestOf(c.statement);
  return { proofHex: requestOf(c.proof).proofHex, publicValues: c.publicValues ?? statement.publicValues, outputs: statement.outputs };
}

export function createProcessor(ctx: ProcessorContext): (cases: TamperCase[]) => Promise<BatchResult> {
  const { entry, benchmark, runs, foreign } = ctx;
  const vm = freeVm();
  const honest = runs.map((r) => buildRun(entry, benchmark, r.request.outputs, r.encoded));
  const honestAnswer = runs.map((r) => JSON.stringify(r.encoded));
  let reference: Promise<Reference> | undefined;
  const equalsAnHonestRun = (t: BuiltRun) => honest.some((h) => h.txs.length === t.txs.length && h.txs.every((x, k) => sameBytes(x.encoded, t.txs[k]!.encoded)));

  return async (cases) => {
    const timing = zeroTiming();
    const results: CaseResult[] = [];
    const timed = <T>(key: 'vmMs' | 'referenceMs', f: () => T): T => { const t0 = performance.now(); try { return f(); } finally { timing[key] += performance.now() - t0; } };
    const judged = (c: TamperCase, base: BuiltRun | null, tampered: BuiltRun): CaseResult => {
      const j = timed('vmMs', () => judge(vm, base, tampered));
      return j.outcome === 'accepted'
        ? { id: c.id, family: c.family, outcome: 'accepted' }
        : { id: c.id, family: c.family, outcome: j.outcome, tx: j.tx, input: j.input, error: j.error, ...(j.partial.length ? { partial: j.partial } : {}) };
    };

    // ---- cases that go through the encoder: one sandbox process for all of them ----
    const encoding = cases.filter((c): c is Extract<TamperCase, { kind: 'proof' | 'request' }> => c.kind === 'proof' || c.kind === 'request');
    const requests: EncodeRequest[] = encoding.map((c) => tamperRequest(c, runs, foreign));
    // the reference first: a tamper it accepts is not sent to the entry at all
    const refAccepts = new Set<number>();
    if (ctx.reference) {
      if (ctx.reference.kind === 'open-prover') {
        const toCheck: number[] = [];
        encoding.forEach((c, n) => {
          if (c.kind === 'request' && !c.reference) return;
          toCheck.push(n);
        });
        if (toCheck.length > 0) {
          const t0 = performance.now();
          const verdicts = await verifyOpenProofs(
            ctx.reference.entryDir,
            ctx.reference.proverKind,
            toCheck.map((n) => ({
              schema: 'stark-open-verify-req-v1' as const,
              statement: ctx.reference!.kind === 'open-prover' ? ctx.reference!.statement : '',
              publicValues: requests[n]!.publicValues,
              proofHex: requests[n]!.proofHex,
            })),
            ctx.reference.proverOpts,
          );
          timing.referenceMs += performance.now() - t0;
          verdicts.forEach((v, i) => { if (v.accept) refAccepts.add(toCheck[i]!); });
        }
      } else {
        const ref = await (reference ??= loadReference(ctx.reference));
        encoding.forEach((c, n) => {
          if (c.kind === 'request' && !c.reference) return;
          const v = timed('referenceMs', () => ref.verify(requests[n]!.publicValues, hexToBytes(requests[n]!.proofHex)));
          if (v.accept) refAccepts.add(n);
        });
      }
    }
    let outcomes: EncodeOutcome[] = [];
    if (encoding.length) {
      const t0 = performance.now();
      outcomes = (await runEncoder(entry.dir, requests, ctx.sandbox)).outcomes;
      timing.encodeMs += performance.now() - t0;
      timing.sandboxes += 1;
    }
    encoding.forEach((c, n) => {
      const out = (r: Omit<CaseResult, 'id' | 'family'>) => results.push({ id: c.id, family: c.family, ...r });
      if (refAccepts.has(n)) return out({ outcome: 'reference-accepts' });
      const o = outcomes[n]!;
      if (!o.ok) return out({ outcome: c.kind === 'request' && c.mayRefuse ? 'not-shape-valid' : 'refused', error: o.error });
      const answer = JSON.stringify(o.response);
      const differFrom = c.kind === 'proof' ? [c.run] : c.differFrom;
      if (differFrom.some((r) => honestAnswer[r] === answer)) return out({ outcome: 'same-bytes' });
      let tampered: BuiltRun;
      try {
        tampered = assembleRun(planSpec(entry, benchmark, requests[n]!.outputs, o.response));
      } catch (e) {
        if (!(e instanceof StarkFailure)) throw e;
        return out({ outcome: 'refused', error: `the answer does not fit the plan: ${e.message}` });
      }
      const baseRun = c.kind === 'proof' ? c.run : 'run' in c.statement ? c.statement.run : null;
      const r = judged(c, baseRun === null ? null : honest[baseRun]!, tampered);
      if (c.family.startsWith('proof:defect-') && r.outcome !== 'accepted') r.rejectingInputs = timed('vmMs', () => rejectingInputs(vm, tampered));
      results.push(r);
    });

    // ---- cases that edit the honest transactions ----
    for (const c of cases) {
      if (c.kind === 'honest') {
        results.push(judged(c, null, honest[c.run]!));
      } else if (c.kind === 'edit') {
        let tampered: BuiltRun;
        try {
          tampered = assembleRun(editSpec(honest, c.run, c.edits));
        } catch (e) {
          if (!(e instanceof StarkFailure) && !(e instanceof RangeError)) throw e;
          results.push({ id: c.id, family: c.family, outcome: 'not-buildable', error: (e as Error).message });
          continue;
        }
        if (equalsAnHonestRun(tampered)) { results.push({ id: c.id, family: c.family, outcome: 'identical' }); continue; }
        const r = judged(c, honest[c.run]!, tampered);
        // the harness's own coin must accept its input, or the case would say nothing about the entry
        for (const e of c.edits) {
          if (e.op === 'foreignCoin' && (r.outcome === 'rejected' || r.outcome === 'stopped') && r.tx === e.tx && r.input === e.input) throw infrastructure('chain', `tamper ${c.id}: the harness coin did not accept the unlocking of transaction ${e.tx} input ${e.input} (${r.error})`);
        }
        results.push(r);
      }
    }
    return { results, timing };
  };
}

// ---------------------------------------------------------------------------------------------
// the pool
// ---------------------------------------------------------------------------------------------

export interface PoolOptions {
  /** worker threads. 0 or 1: no worker, the cases run in this thread. At most `limits.scorerThreads`. */
  threads: number;
  /** cases per encoder sandbox process */
  encodeBatch?: number;
  /** cases per message for cases that need no encoder */
  editBatch?: number;
  onProgress?: (done: number, total: number) => void;
}
export interface PoolResult {
  results: Map<string, CaseResult>;
  timing: Timing & { wallMs: number; threads: number };
}
type WorkerReply = { type: 'done'; batch: number; results: CaseResult[]; timing: Timing } | { type: 'failure'; failClass: FailClass | null; gate: FailGate; detail: string };

/**
 * Run cases, spread over worker threads. A `StarkFailure` in a worker (the encoder broke a sandbox
 * rule or died on a tampered proof, the reference verifier could not be loaded) ends the whole run
 * and is thrown here with its class.
 */
export async function runCases(ctx: ProcessorContext, cases: TamperCase[], opts: PoolOptions): Promise<PoolResult> {
  const ids = new Set(cases.map((c) => c.id));
  if (ids.size !== cases.length) throw infrastructure('reject', 'tamper generator: two cases share an id');
  const started = performance.now();
  const encodeBatch = opts.encodeBatch ?? 24, editBatch = opts.editBatch ?? 48;
  const needsEncoder = (c: TamperCase) => c.kind === 'proof' || c.kind === 'request';
  const batches: TamperCase[][] = [];
  const split = (list: TamperCase[], size: number) => { for (let i = 0; i < list.length; i += size) batches.push(list.slice(i, i + size)); };
  split(cases.filter(needsEncoder), encodeBatch);
  split(cases.filter((c) => !needsEncoder(c)), editBatch);

  const results = new Map<string, CaseResult>();
  const timing = zeroTiming();
  const take = (b: BatchResult) => {
    for (const r of b.results) results.set(r.id, r);
    timing.encodeMs += b.timing.encodeMs; timing.referenceMs += b.timing.referenceMs; timing.vmMs += b.timing.vmMs; timing.sandboxes += b.timing.sandboxes;
    opts.onProgress?.(results.size, cases.length);
  };
  const threads = Math.max(0, Math.min(opts.threads, ctx.benchmark.limits.scorerThreads, batches.length));

  if (threads <= 1) {
    const process = createProcessor(ctx);
    for (const b of batches) take(await process(b));
  } else {
    await new Promise<void>((resolve, reject) => {
      let next = 0, open = 0, settled = false;
      const workers: Worker[] = [];
      const stop = (e?: Error) => {
        if (settled) return;
        settled = true;
        for (const w of workers) void w.terminate();
        if (e) reject(e); else resolve();
      };
      const feed = (w: Worker) => {
        if (settled) return;
        if (next < batches.length) { open += 1; w.postMessage({ batch: next, cases: batches[next] }); next += 1; }
        else if (open === 0) stop();
      };
      for (let t = 0; t < threads; t++) {
        const w = new Worker(new URL('./tamper-worker.ts', import.meta.url), { workerData: ctx });
        workers.push(w);
        w.on('message', (m: WorkerReply) => {
          if (settled) return;
          if (m.type === 'failure') return stop(m.failClass ? new StarkFailure(m.failClass, m.gate, m.detail) : infrastructure('reject', `tamper worker: ${m.detail}`));
          open -= 1;
          take(m);
          feed(w);
        });
        w.on('error', (e: Error) => stop(infrastructure('reject', `tamper worker crashed: ${e.message}`)));
        w.on('exit', (code) => stop(infrastructure('reject', `tamper worker ended early with code ${code}`)));
        feed(w);
      }
    });
  }
  for (const c of cases) if (!results.has(c.id)) throw infrastructure('reject', `tamper case ${c.id} has no result`);
  return { results, timing: { ...timing, wallMs: performance.now() - started, threads: Math.max(1, threads) } };
}

// ---------------------------------------------------------------------------------------------
// G-reject
// ---------------------------------------------------------------------------------------------

export interface RejectOptions {
  /** worker threads (at most `benchmark.limits.scorerThreads`) */
  threads: number;
  sandbox: SandboxOptions;
  /** the statement and proof format of the runs */
  statement: string;
  format: string;
  /** open-system only: base field and digest size for proof/statement tampers */
  field?: string;
  digestBytes?: number;
  /** per run, the `sections` of its vector */
  sections: VectorSection[][];
  foreign?: ForeignProof[];
  reference?: ReferenceConfig;
  /** how many runs get the full proof-level and bit-flip sweep; the rest get the light one. Default 2. `--fast`: 0. */
  fullRuns?: number;
  /** full bit-flip sweep: one case every `pushStride` bytes of a long push. Default 7. */
  pushStride?: number;
  encodeBatch?: number;
  onProgress?: PoolOptions['onProgress'];
}
export interface FamilyCount {
  cases: number;
  rejected: number;
  accepted: number;
  refused: number;
  sameBytes: number;
  /** not tampers: an edit that changed nothing, a transaction that cannot be built, another set's proof the encoder refused */
  skipped: number;
  /** only when there are any: cases whose evaluation the limit-free VM stopped at one of its limits. Each is a finding. */
  stopped?: number;
}
export interface MalleablePush {
  tx: number;
  input: number;
  push: number;
  /** was it listed in claims.json */
  declared: boolean;
  reason?: string;
  /** bit flips that were accepted, over all runs, and how many were tried */
  acceptedFlips: number;
  triedFlips: number;
  /** length changes (the item one byte shorter, one byte longer) that were accepted, and how many were tried */
  acceptedLengths: number;
  triedLengths: number;
  /** the largest encoded size of the push over the runs (opcode, length and data) */
  bytes: number;
}
export interface PartialCheck {
  /** a transaction that accepted a tamper which a later transaction rejected (RULES §6, G-chain) */
  tx: number;
  cases: number;
  byFamily: Record<string, number>;
  example: string;
}
/** One defective proof of a true statement and the inputs that reject it (RULES §6). */
export interface DefectiveProofInputs {
  /** the statement it is a proof of: `public/00`, `fresh/000` */
  statement: string;
  /** the prover's kind: `witness#0`, `pow-batch`, `fold`, … */
  kind: string;
  /** the one check that rejects it, as the prover's file names it */
  rejectedBy: string;
  /** every input that evaluates false on the limit-free VM; empty when the proof is accepted or not encoded */
  rejectingInputs: InputRef[];
}
export interface RejectReport {
  gate: 'reject';
  passed: boolean;
  findings: Finding[];
  /** findings beyond the first 50 are counted, not listed */
  findingsOmitted: number;
  cases: number;
  byFamily: Record<string, FamilyCount>;
  /** runs that got the full sweep */
  fullRuns: string[];
  referenceChecked: number;
  /** defective proofs of true statements that were tried (0: none were given, as in a run without them) */
  defectiveProofs: number;
  /** per defective proof, in the order given: the check that must reject it and every input that does */
  defectiveProofInputs: DefectiveProofInputs[];
  malleablePushes: MalleablePush[];
  /** RULES §6: "Listed bytes are a public column": the encoded bytes of the pushes claims.json lists */
  malleableBytes: number;
  partialCheckTransactions: PartialCheck[];
  skippedSections: { run: string; section: string; reason: string }[];
  timing: PoolResult['timing'];
}

const MAX_FINDINGS = 50;
/** The finding for a case the limit-free VM stopped at one of its limits. */
export const stoppedDetail = (r: CaseResult): string =>
  `${r.family === 'honest' ? 'the unchanged run' : `tamper ${r.id}`} is not rejected by a check: transaction ${r.tx} input ${r.input} reached a limit of the limit-free VM (${FREE_VM_FACTOR} times the regime's) and was stopped (${r.error}). A rejection counts only when a check fails (RULES §6)`;
export const countFamilies = (results: Iterable<CaseResult>): Record<string, FamilyCount> => {
  const out: Record<string, FamilyCount> = {};
  for (const r of results) {
    const f = (out[r.family] ??= { cases: 0, rejected: 0, accepted: 0, refused: 0, sameBytes: 0, skipped: 0 });
    f.cases += 1;
    if (r.outcome === 'rejected') f.rejected += 1;
    else if (r.outcome === 'accepted') f.accepted += 1;
    else if (r.outcome === 'refused') f.refused += 1;
    else if (r.outcome === 'same-bytes') f.sameBytes += 1;
    else if (r.outcome === 'stopped') f.stopped = (f.stopped ?? 0) + 1;
    else f.skipped += 1;
  }
  return Object.fromEntries(Object.entries(out).sort(([a], [b]) => (a < b ? -1 : 1)));
};
export const partialChecks = (results: Iterable<CaseResult>): PartialCheck[] => {
  const by = new Map<number, PartialCheck>();
  for (const r of results) {
    for (const tx of r.partial ?? []) {
      const p = by.get(tx) ?? { tx, cases: 0, byFamily: {}, example: r.id };
      p.cases += 1;
      p.byFamily[r.family] = (p.byFamily[r.family] ?? 0) + 1;
      by.set(tx, p);
    }
  }
  return [...by.values()].sort((a, b) => a.tx - b.tx);
};

/**
 * G-reject (RULES §6). `runs` are honest runs of one entry that passed G-accept.
 *
 * Fails (class `candidate`) on: a tamper that every transaction accepts; an encoder that refuses a
 * shape-valid proof or returns the bytes of an honest run for a tampered one; an accepted bit flip in
 * a push that claims.json does not list as malleable; a listed push that does not exist.
 * Throws `infrastructure` when the reference verifier accepts a generated tamper.
 */
export async function gateReject(entry: LoadedEntry, benchmark: Benchmark, runs: HonestRun[], opts: RejectOptions): Promise<RejectReport> {
  if (runs.length === 0) throw infrastructure('reject', 'G-reject needs at least one run');
  if (opts.sections.length !== runs.length) throw infrastructure('reject', 'G-reject needs the sections of every run');
  const fullRuns = Math.min(opts.fullRuns ?? 2, runs.length);
  const stride = opts.pushStride ?? 7;
  const verdictTx = entry.plan.txs.findIndex((t) => t.verdict);
  const foreign = opts.foreign ?? [];

  const openSystem = entry.plan.set === null;
  const formatOpts = {
    ...(opts.field !== undefined ? { field: opts.field } : {}),
    ...(opts.digestBytes !== undefined ? { digestBytes: opts.digestBytes } : {}),
    openSystem,
  };
  const cases: TamperCase[] = [];
  const skippedSections: RejectReport['skippedSections'] = [];
  runs.forEach((r, i) => {
    const mode = i < fullRuns ? 'full' : 'light';
    cases.push({ kind: 'honest', id: `r${i}/honest`, family: 'honest', run: i });
    const p = proofCases(i, opts.format, r.request.proofHex, opts.sections[i]!, mode, formatOpts);
    cases.push(...p.cases);
    for (const s of p.skipped) skippedSections.push({ run: r.name, ...s });
    cases.push(...outputCases(i, verdictTx, r.request.outputs));
    cases.push(...pushCases(i, r.encoded, mode, stride));
    cases.push(...shapeCases(i, r.encoded));
    cases.push(...swapCases(i, r.encoded, mode));
  });
  cases.push(...statementCases(opts.statement, opts.format, runs, foreign, formatOpts));

  const ctx: ProcessorContext = { entry, benchmark, runs, foreign, sandbox: opts.sandbox, ...(opts.reference ? { reference: opts.reference } : {}) };
  const pool = await runCases(ctx, cases, { threads: opts.threads, ...(opts.encodeBatch ? { encodeBatch: opts.encodeBatch } : {}), ...(opts.onProgress ? { onProgress: opts.onProgress } : {}) });
  const results = cases.map((c) => pool.results.get(c.id)!);
  const runName = (id: string) => { const m = /^r(\d+)\//.exec(id); return m ? runs[Number(m[1])]!.name : undefined; };

  // the harness's own preconditions: for built-in formats every generated tamper must be rejected by
  // the reference verifier; for open-system raw byte-flip sweeps, `prover verify` filters out any
  // byte-flip that remains a valid proof (recorded as skipped), while unexpected acceptance of a
  // structured statement/defect tamper is reported as a finding.
  const refAccepted = results.filter((r) => r.outcome === 'reference-accepts');
  if (refAccepted.length && opts.reference?.kind !== 'open-prover') {
    throw infrastructure('reject', `the reference verifier accepts ${refAccepted.length} generated tamper(s), first ${refAccepted[0]!.id}: the tamper generator is wrong for this vector`);
  }

  const findings: Finding[] = [];
  const find = (id: string, detail: string, where: { tx?: number; input?: number } = {}) => { const run = runName(id); findings.push({ gate: 'reject', ...(run ? { run } : {}), ...where, detail }); };
  if (opts.reference?.kind === 'open-prover') {
    for (const r of refAccepted) {
      if (r.family !== 'proof:raw-byte-flip') {
        find(r.id, `open-system prover verify accepted non-raw tamper ${r.id} (${r.family})`);
      }
    }
  }
  const pushes = new Map<string, MalleablePush>();
  const tried = new Map<string, { flips: number; lengths: number }>();
  const sizes = runs.map((r) => r.encoded.txs.map((t) => t.unlockings.map((u) => decodePushes(hexToBytes(u)))));
  const pushBytes = (tx: number, input: number, push: number) => Math.max(0, ...sizes.map((s) => { const p = s[tx]?.[input]?.find((x) => x.index === push); return p ? p.end - p.start : 0; }));
  for (const m of entry.claims.malleablePushes) {
    const bytes = pushBytes(m.tx, m.input, m.push);
    if (bytes === 0) findings.push({ gate: 'reject', tx: m.tx, input: m.input, detail: `claims.json lists push ${m.push} of transaction ${m.tx} input ${m.input} as malleable, but no run has that push` });
    else pushes.set(`${m.tx}.${m.input}.${m.push}`, { tx: m.tx, input: m.input, push: m.push, declared: true, reason: m.reason, acceptedFlips: 0, triedFlips: 0, acceptedLengths: 0, triedLengths: 0, bytes });
  }

  const listed = (p: { tx: number; input: number; push: number }) => pushes.get(`${p.tx}.${p.input}.${p.push}`)?.declared === true;
  for (const r of results) {
    // stopped at a limit of the limit-free VM: no check of the script rejected it (RULES §6), whatever the family
    if (r.outcome === 'stopped') { find(r.id, stoppedDetail(r), { ...(r.tx !== undefined ? { tx: r.tx } : {}), ...(r.input !== undefined ? { input: r.input } : {}) }); continue; }
    // a bit flip or a length change of one pushed item belongs to that push (RULES §6, malleable pushes)
    const push = r.family === 'tx:push-bit-flip' || r.family === 'tx:push-length' ? pushOfCase(r.id) : null;
    // two items exchanged: accepted is a finding unless claims.json lists both as malleable
    if (r.family === 'tx:push-swap' && r.outcome === 'accepted' && pushesOfSwap(r.id)?.every(listed)) continue;
    if (push) {
      const key = `${push.tx}.${push.input}.${push.push}`, length = r.family === 'tx:push-length';
      const t = tried.get(key) ?? { flips: 0, lengths: 0 };
      if (length) t.lengths += 1; else t.flips += 1;
      tried.set(key, t);
      if (r.outcome !== 'accepted') continue;
      let p = pushes.get(key);
      if (!p) { p = { ...push, declared: false, acceptedFlips: 0, triedFlips: 0, acceptedLengths: 0, triedLengths: 0, bytes: pushBytes(push.tx, push.input, push.push) }; pushes.set(key, p); }
      if (length) p.acceptedLengths += 1; else p.acceptedFlips += 1;
      continue;
    }
    if (r.family === 'honest') {
      if (r.outcome !== 'accepted') find(r.id, `the unchanged run is rejected on the limit-free VM (${r.error}): a script that needs a limit to pass cannot be judged`, { ...(r.tx !== undefined ? { tx: r.tx } : {}), ...(r.input !== undefined ? { input: r.input } : {}) });
    } else if (r.outcome === 'accepted' && r.family.startsWith('proof:defect-')) {
      const d = foreign.find((p) => p.kind === 'defect' && r.id === `defect/${p.name}/${p.defect!.kind}`)?.defect;
      find(r.id, `the defective proof ${r.id} is accepted by every transaction. It is a proof of a true statement that the pinned prover made with one deviation; only ${d?.rejectedBy ?? 'one check'} rejects it, so the script does not make that check (RULES §6)`);
    } else if (r.outcome === 'accepted') find(r.id, `tamper ${r.id} is accepted by every transaction`);
    else if (r.outcome === 'refused') find(r.id, `encoder rule: encode() refuses the shape-valid tamper ${r.id}: ${r.error}`);
    else if (r.outcome === 'same-bytes') find(r.id, `encoder rule: tamper ${r.id} encodes to the bytes of an honest run, so the changed value never reaches Script`);
    else if (r.outcome === 'not-buildable') throw infrastructure('reject', `tamper ${r.id} could not be built (${r.error}): the generator made a case for something the run does not have`);
  }
  const malleablePushes = [...pushes.values()].sort((a, b) => a.tx - b.tx || a.input - b.input || a.push - b.push);
  for (const p of malleablePushes) { const t = tried.get(`${p.tx}.${p.input}.${p.push}`); p.triedFlips = t?.flips ?? 0; p.triedLengths = t?.lengths ?? 0; }
  for (const p of malleablePushes) {
    if (!p.declared) findings.push({ gate: 'reject', tx: p.tx, input: p.input, detail: `undeclared malleable push: ${p.acceptedFlips} bit flip(s) and ${p.acceptedLengths} length change(s) in push ${p.push} of transaction ${p.tx} input ${p.input} (${p.bytes} B) are accepted, and claims.json does not list the push (RULES §6)` });
  }

  return {
    gate: 'reject',
    passed: findings.length === 0,
    findings: findings.slice(0, MAX_FINDINGS),
    findingsOmitted: Math.max(0, findings.length - MAX_FINDINGS),
    cases: results.length,
    byFamily: countFamilies(results),
    fullRuns: runs.slice(0, fullRuns).map((r) => r.name),
    referenceChecked: opts.reference ? results.filter((r) => r.family.startsWith('proof:') || r.family === 'statement:nf-changed' || r.family === 'statement:nf-out-of-range').length : 0,
    defectiveProofs: results.filter((r) => r.family.startsWith('proof:defect-')).length,
    defectiveProofInputs: foreign.filter((p) => p.kind === 'defect').map((p) => ({
      statement: p.name, kind: p.defect!.kind, rejectedBy: p.defect!.rejectedBy,
      rejectingInputs: pool.results.get(`defect/${p.name}/${p.defect!.kind}`)?.rejectingInputs ?? [],
    })),
    malleablePushes,
    malleableBytes: malleablePushes.filter((p) => p.declared).reduce((a, p) => a + p.bytes, 0),
    partialCheckTransactions: partialChecks(results),
    skippedSections,
    timing: pool.timing,
  };
}

/** A failed gate as the failure the scorer reports (fail.json). */
export const gateFailure = (report: { gate: FailGate; findings: Finding[]; findingsOmitted?: number }): StarkFailure => {
  const first = report.findings[0]!;
  const more = report.findings.length - 1 + (report.findingsOmitted ?? 0);
  return candidate(report.gate, `${first.run ? `run ${first.run}: ` : ''}${first.detail}${more > 0 ? ` (and ${more} more finding(s))` : ''}`);
};
