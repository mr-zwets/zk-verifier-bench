// One entry through the gates, in `GATE_ORDER`: encode every statement (with the purity check), build
// and measure every run, G-accept, G-standard, G-opcost, then G-chain, then G-reject. It stops at the
// first gate that fails. The scorer (score.ts) adds the fresh statements, the calculator with
// G-security, and score.json / fail.json around this.
import type { LoadedEntry } from './entry.js';
import { firstFailure, gateChain, perRunGates, type ChainReport, type EvaluatedRun, type GateReport } from './gates.js';
import type { ReferenceConfig } from './reference.js';
import { runPlan, type RunResult } from './run.js';
import { encodeChecked, expectEncodings, type Isolation, type SandboxOptions } from './sandbox.js';
import { defectProofs, gateReject, type ForeignProof, type HonestRun, type RejectReport } from './tamper.js';
import type { StarkDefects } from './vectors.js';
import { infrastructure, type Benchmark, type FailGate, type StarkVector } from './types.js';

export interface PipelineOptions {
  sandbox: SandboxOptions;
  /** worker threads for G-chain and G-reject */
  threads: number;
  /** valid proofs for another tree or another parameter set (RULES §6, statement level) */
  foreign?: { vector: StarkVector; kind: 'other-tree' | 'other-set' }[];
  /** defective proofs of true statements of this set (RULES §6), each with the name of its statement */
  defects?: { name: string; file: StarkDefects }[];
  /** check the proof-level tampers against the reference verifier */
  reference?: ReferenceConfig;
  /** open-system only: base field and digest bytes for format-agnostic tampering */
  field?: string;
  digestBytes?: number;
  /** runs that get the full sweeps of G-chain and G-reject. Default 2. 0 is the `--fast` setting. */
  fullRuns?: number;
  pushStride?: number;
  /** run names, one per vector. Default `<set>#<index>`, which repeats when public and fresh statements are mixed. */
  names?: string[];
  /** stop before this gate (it and the later ones are not run) */
  stopBefore?: FailGate;
  onProgress?: (gate: FailGate, done: number, total: number) => void;
}
export interface PipelineResult {
  runs: { name: string; vector: number; result: RunResult }[];
  /** the gates that were run, in order */
  reports: (GateReport | ChainReport | RejectReport)[];
  /** the first gate that failed, or null */
  failure: GateReport | ChainReport | RejectReport | null;
  /** RULES §4: the largest run total. Only meaningful when no gate failed. */
  score: number;
  isolation: Isolation;
}

const requestOf = (v: StarkVector) => ({ proofHex: v.proofHex, publicValues: v.publicValues, outputs: v.outputs });

/**
 * Throws a `StarkFailure` when the entry's encoder or plan fails before any gate (gate `encoder` or
 * `plan`), or when the harness itself is at fault. A failed gate is returned, not thrown.
 */
export async function evaluateEntry(entry: LoadedEntry, benchmark: Benchmark, vectors: StarkVector[], opts: PipelineOptions): Promise<PipelineResult> {
  const first = vectors[0];
  if (!first) throw infrastructure('benchmark', 'no statement vector');
  for (const v of vectors) {
    if (v.statement !== first.statement || v.format !== first.format) throw infrastructure('benchmark', 'the vectors of one entry must share statement and format');
    if (entry.plan.set !== null && v.set !== entry.plan.set) throw infrastructure('benchmark', `vector ${v.index} is for set ${v.set}, the entry names ${entry.plan.set}`);
  }
  for (const d of opts.defects ?? []) {
    if (d.file.statement !== first.statement || d.file.format !== first.format || (entry.plan.set !== null && d.file.set !== entry.plan.set)) throw infrastructure('benchmark', `the defective proofs of ${d.name} are not for this entry's statement, format and set`);
  }
  const encoded = await encodeChecked(entry.dir, vectors.map(requestOf), opts.sandbox);
  const answers = expectEncodings(encoded.outcomes);
  if (opts.names && (opts.names.length !== vectors.length || new Set(opts.names).size !== vectors.length)) throw infrastructure('benchmark', 'one distinct run name per vector');
  const honest: HonestRun[] = vectors.map((v, i) => ({ name: opts.names?.[i] ?? `${v.set}#${v.index}`, request: requestOf(v), encoded: answers[i]! }));
  const evaluated: EvaluatedRun[] = honest.map((r) => ({ name: r.name, ...runPlan(entry, benchmark, r.request.outputs, r.encoded) }));

  const reports: PipelineResult['reports'] = [];
  const done = (): PipelineResult => ({
    runs: evaluated.map((r, i) => ({ name: r.name, vector: vectors[i]!.index, result: r.result })),
    reports, failure: firstFailure(reports),
    score: Math.max(...evaluated.map((r) => r.result.totalBytes)),
    isolation: encoded.isolation,
  });
  const stop = (gate: FailGate) => opts.stopBefore === gate || firstFailure(reports) !== null;

  if (stop('accept')) return done();
  reports.push(...perRunGates(evaluated));

  if (stop('chain')) return done();
  reports.push(await gateChain(entry, benchmark, honest, {
    threads: opts.threads, sandbox: opts.sandbox,
    ...(opts.fullRuns !== undefined ? { fullRuns: opts.fullRuns } : {}),
    ...(opts.onProgress ? { onProgress: (d, t) => opts.onProgress!('chain', d, t) } : {}),
  }));

  if (stop('reject')) return done();
  reports.push(await gateReject(entry, benchmark, honest, {
    threads: opts.threads, sandbox: opts.sandbox, statement: first.statement, format: first.format,
    sections: vectors.map((v) => v.sections),
    foreign: [
      ...(opts.foreign ?? []).map(({ vector, kind }): ForeignProof => ({ name: `${vector.set}#${vector.index}`, kind, request: requestOf(vector) })),
      ...(opts.defects ?? []).flatMap(({ name, file }) => defectProofs(name, file)),
    ],
    ...(opts.reference ? { reference: opts.reference } : {}),
    ...(opts.field !== undefined ? { field: opts.field } : {}),
    ...(opts.digestBytes !== undefined ? { digestBytes: opts.digestBytes } : {}),
    ...(opts.fullRuns !== undefined ? { fullRuns: opts.fullRuns } : {}),
    ...(opts.pushStride !== undefined ? { pushStride: opts.pushStride } : {}),
    ...(opts.onProgress ? { onProgress: (d, t) => opts.onProgress!('reject', d, t) } : {}),
  }));
  return done();
}
