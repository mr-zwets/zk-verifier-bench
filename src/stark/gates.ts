// Gates G-accept, G-standard, G-opcost and G-chain (HARNESS-CHANGES task 7, RULES §6).
// G-reject is in tamper.ts. G-security (the calculator) is task 10.
//
// Order. RULES §6 lists the gates without an order of evaluation. The harness uses
//   accept, standard, opcost   per run, from the measurements of the plan runner
//   chain, reject              per entry, by tampering with accepted runs
//   security
// and reports the first gate in that order that has a finding (`firstFailure`).
//
// One cause, one gate. The regime's VMs reject an input that is too long or over its op-cost budget,
// so by the text of G-accept every such run would fail there and the other two gates could never be
// the first to fail. The harness names the cause instead:
//   G-standard  owns size, locking type, push-only, dust and fee: checked from the bytes, no VM
//   G-opcost    owns the op-cost budget and the hash-iteration limit: from the VM's counters
//   G-accept    owns everything else. An input that a regime VM rejects is evaluated once more on the
//               limit-free VM. If it fails there too, the script says no: G-accept. If it passes there
//               and G-standard or G-opcost has a finding for that input about a rule the VM enforces
//               (unlocking size, push-only, op-cost, hash iterations), the rejection is theirs. If
//               neither has one, it is G-accept again, with the VM's error. The same for a failed
//               whole-transaction check and the rules that check enforces (sizes, bare-script
//               length, dust). The fee and the P2SH20 rule are enforced by G-standard alone and
//               explain nothing.
// A run passes only when all three have no finding, so naming the cause never lets a run through:
// every input rejected by a regime VM leaves a finding in one of the three.
import { isDustOutput, getDustThreshold, isPushOnly } from '@bitauth/libauth';
import type { LoadedEntry } from './entry.js';
import { buildRun, FREE_VM_FACTOR, freeVm, isResourceLimitError, verdict, type BuiltRun, type RunResult } from './run.js';
import type { SandboxOptions } from './sandbox.js';
import {
  countFamilies, partialChecks, runCases, stoppedDetail,
  type CaseResult, type FamilyCount, type HonestRun, type PartialCheck, type PoolOptions, type PoolResult, type ProcessorContext, type TamperCase,
} from './tamper.js';
import { bytesToHex, infrastructure, type Benchmark, type FailGate, type Finding } from './types.js';
import { lockingEnvelope } from '../harness/vm.js';

export const GATE_ORDER: readonly FailGate[] = ['accept', 'standard', 'opcost', 'chain', 'reject', 'security'];

export interface GateReport {
  gate: FailGate;
  passed: boolean;
  findings: Finding[];
}
/** One honest run as the plan runner built and measured it. */
export interface EvaluatedRun {
  name: string;
  built: BuiltRun;
  result: RunResult;
}

/** The first failed gate in `GATE_ORDER`, or null when every given gate passed. */
export function firstFailure(reports: GateReport[]): GateReport | null {
  for (const gate of GATE_ORDER) {
    const r = reports.find((x) => x.gate === gate && !x.passed);
    if (r) return r;
  }
  return null;
}

// ---------------------------------------------------------------------------------------------
// G-standard
// ---------------------------------------------------------------------------------------------

/**
 * Default relay policy, from the bytes of the transactions (RULES §6): transaction size, unlocking
 * size, push-only unlockings, the type of every spent locking and of every output the entry creates
 * (P2SH32, or bare script up to the regime's limit; P2SH20 is refused, RULES §3), dust, and the fee.
 * The verdict transaction's outputs are the statement's and are not the entry's to choose: their type
 * is not checked here (libauth's whole-transaction check still sees them).
 */
export function gateStandard(run: EvaluatedRun): Finding[] {
  const { regime } = run.built;
  const findings: Finding[] = [];
  const add = (tx: number, detail: string, enforcedBy?: Finding['enforcedBy'], input?: number) =>
    findings.push({ gate: 'standard', run: run.name, tx, ...(input !== undefined ? { input } : {}), detail, ...(enforcedBy ? { enforcedBy } : {}) });
  const locking = (what: string, bytecode: Uint8Array, tx: number, input?: number) => {
    const envelope = lockingEnvelope(bytecode);
    // P2SH20 is valid and relayed on BCH: refusing it is this benchmark's rule, nobody else enforces it
    if (envelope === 'p2sh20') add(tx, `${what} is a P2SH20 locking; lockings are P2SH32 or bare script (RULES §3)`, undefined, input);
    else if (envelope === 'p2s' && bytecode.length > regime.maxP2sLockingBytes) add(tx, `${what} is a bare script of ${bytecode.length} B; relay policy allows ${regime.maxP2sLockingBytes} B`, 'verify', input);
  };
  run.built.txs.forEach((tx, k) => {
    const res = run.result.txs[k]!;
    if (res.bytes > regime.maxTransactionBytes) add(k, `transaction ${k} is ${res.bytes} B; the limit is ${regime.maxTransactionBytes} B`, 'verify');
    tx.transaction.inputs.forEach((input, i) => {
      const n = input.unlockingBytecode.length;
      if (n > regime.maxUnlockingBytes) add(k, `transaction ${k} input ${i}: unlocking of ${n} B; the limit is ${regime.maxUnlockingBytes} B`, 'vm', i);
      if (!isPushOnly(input.unlockingBytecode)) add(k, `transaction ${k} input ${i}: the unlocking is not push-only`, 'vm', i);
      locking(`transaction ${k} input ${i} spends ${tx.sources[i]!.from}, which`, tx.sourceOutputs[i]!.lockingBytecode, k, i);
      // the funding transaction is the harness's and is not verified: its outputs are checked for dust here
      if (tx.sources[i]!.from.startsWith('funding:') && isDustOutput(tx.sourceOutputs[i]!)) add(k, `transaction ${k} input ${i} spends ${tx.sources[i]!.from}: ${tx.sourceOutputs[i]!.valueSatoshis} sat is dust; the threshold is ${getDustThreshold(tx.sourceOutputs[i]!)} sat`, undefined, i);
    });
    if (!tx.verdict) {
      tx.transaction.outputs.forEach((o, j) => {
        locking(`transaction ${k} output ${j}`, o.lockingBytecode, k);
        if (isDustOutput(o)) add(k, `transaction ${k} output ${j}: ${o.valueSatoshis} sat is dust; the threshold is ${getDustThreshold(o)} sat`, 'verify');
      });
    }
    // libauth checks no fee: only this gate does
    const fee = BigInt(res.feeSats), need = BigInt(res.bytes) * BigInt(regime.minFeeSatsPerByte);
    if (fee < need) add(k, `transaction ${k}: fee ${fee} sat for ${res.bytes} B; at least ${regime.minFeeSatsPerByte} sat/B (${need} sat) is needed`);
  });
  return findings;
}

// ---------------------------------------------------------------------------------------------
// G-opcost
// ---------------------------------------------------------------------------------------------

/** Per input: op-cost within the budget and hash iterations within the limit, each the larger of the
 * standard and the consensus figure (RULES §6). The VM stops counting when a limit is passed, so a
 * figure above its limit is a lower bound. No headroom is required. */
export function gateOpcost(run: EvaluatedRun): Finding[] {
  const findings: Finding[] = [];
  for (const tx of run.result.txs) {
    for (const x of tx.inputs) {
      const where = `transaction ${x.tx} input ${x.index}`;
      if (x.opCost > x.budget) findings.push({ gate: 'opcost', run: run.name, tx: x.tx, input: x.index, enforcedBy: 'vm', detail: `${where}: op-cost ${x.opCost} is over the budget ${x.budget} ((${run.built.regime.opCost.baseBytes} + ${x.unlockingBytes}) x ${run.built.regime.opCost.perByte})` });
      if (x.hashIterations > x.hashIterationLimit) findings.push({ gate: 'opcost', run: run.name, tx: x.tx, input: x.index, enforcedBy: 'vm', detail: `${where}: ${x.hashIterations} hash iterations are over the limit ${x.hashIterationLimit}` });
    }
  }
  return findings;
}

// ---------------------------------------------------------------------------------------------
// G-accept
// ---------------------------------------------------------------------------------------------

/**
 * Every input true on the regime's standard and consensus VM, and whole-transaction verification on
 * both (RULES §6). `explained` are the findings of G-standard and G-opcost for the same run: see the
 * head of this file for how a rejection is given to one gate.
 */
export function gateAccept(run: EvaluatedRun, explained: Finding[]): Finding[] {
  const findings: Finding[] = [];
  // an input's rejection is another gate's only if that gate found a rule the VM enforces, on that input
  const inputExplained = (tx: number, input: number) => explained.some((f) => f.tx === tx && f.input === input && f.enforcedBy === 'vm');
  // a failed whole-transaction check is another gate's if that gate found a rule the check enforces
  const txExplained = (tx: number) => explained.some((f) => f.tx === tx && f.enforcedBy !== undefined);
  run.result.txs.forEach((tx, k) => {
    const built = run.built.txs[k]!;
    let own = 0;
    for (const x of tx.inputs) {
      if (x.standard.accepted && x.consensus.accepted) continue;
      const where = `transaction ${k} input ${x.index}`;
      const free = verdict(freeVm(), { inputIndex: x.index, sourceOutputs: built.sourceOutputs, transaction: built.transaction });
      // push-only is a rule of the unlocking bytes that every VM enforces, the limit-free one too: when
      // G-standard found it on this input, the rejection is G-standard's and says nothing about the script
      const pushOnlyBroken = !isPushOnly(built.transaction.inputs[x.index]!.unlockingBytecode) && inputExplained(k, x.index);
      if (!free.accepted && pushOnlyBroken) continue;
      // the limit-free VM has limits of its own, far above the regime's (run.ts FREE_VM_LIMITS). An input
      // that reaches one of them was not rejected by a check: like an input that passes there, it is
      // G-standard's or G-opcost's when one of them has a finding for it.
      const beyond = !free.accepted && free.error !== undefined && isResourceLimitError(free.error);
      if (!free.accepted && !beyond) {
        findings.push({ gate: 'accept', run: run.name, tx: k, input: x.index, detail: `${where}: the script rejects (${free.error})` });
        own += 1;
      } else if (!inputExplained(k, x.index)) {
        findings.push({ gate: 'accept', run: run.name, tx: k, input: x.index, detail: beyond
          ? `${where}: rejected by the regime's VM, and stopped at ${FREE_VM_FACTOR} times the regime's limits on the limit-free VM (${free.error}); no G-standard or G-opcost rule explains it`
          : `${where}: rejected by the regime's VM though the script passes without limits, and no G-standard or G-opcost rule explains it (standard: ${x.standard.error ?? 'accepted'}; consensus: ${x.consensus.error ?? 'accepted'})` });
        own += 1;
      }
    }
    if ((tx.wholeStandard !== true || tx.wholeConsensus !== true) && own === 0 && !txExplained(k)) {
      findings.push({ gate: 'accept', run: run.name, tx: k, detail: `transaction ${k}: whole-transaction verification failed (standard: ${tx.wholeStandard === true ? 'passed' : tx.wholeStandard}; consensus: ${tx.wholeConsensus === true ? 'passed' : tx.wholeConsensus})` });
    }
  });
  return findings;
}

/** G-accept, G-standard and G-opcost over all runs of an entry. */
export function perRunGates(runs: EvaluatedRun[]): GateReport[] {
  const accept: Finding[] = [], standard: Finding[] = [], opcost: Finding[] = [];
  for (const run of runs) {
    const s = gateStandard(run), o = gateOpcost(run);
    standard.push(...s);
    opcost.push(...o);
    accept.push(...gateAccept(run, [...s, ...o]));
    // the three together must say exactly what the runner measured
    const clean = s.length === 0 && o.length === 0 && accept.every((f) => f.run !== run.name);
    if (clean && !run.result.accepted) throw infrastructure('accept', `run ${run.name}: the runner did not accept the run but no gate has a finding`);
  }
  return [
    { gate: 'accept', passed: accept.length === 0, findings: accept },
    { gate: 'standard', passed: standard.length === 0, findings: standard },
    { gate: 'opcost', passed: opcost.length === 0, findings: opcost },
  ];
}

// ---------------------------------------------------------------------------------------------
// G-chain
// ---------------------------------------------------------------------------------------------

const sameBytes = (a: Uint8Array, b: Uint8Array) => a.length === b.length && Buffer.compare(a, b) === 0;
const tokenKey = (t: BuiltRun['txs'][number]['sourceOutputs'][number]['token']) =>
  (t ? `${bytesToHex(t.category)}/${t.nft?.capability ?? '-'}/${t.nft ? bytesToHex(t.nft.commitment) : '-'}/${t.amount}` : '');

/**
 * The chain tampers of RULES §6 for honest runs of one entry.
 *
 *   drop-input        every input of every transaction with at least two inputs
 *   add-input         one more input at the end or at the front, locked by OP_1 (a coin of the harness);
 *                     and at the end, a second coin like an input's own with that input's unlocking
 *   swap-inputs       two inputs change places. Skipped when both have the same unlocking and the same
 *                     locking and token: that swap moves nothing a script could be asked to check
 *                     except which coin carries which value.
 *   swap-unlockings   only the unlockings change places (when the coins differ, else it is swap-inputs)
 *   foreign-coin      one input spends a coin of the harness instead of its own: same value and token,
 *                     the same unlocking, a locking that accepts anything (tamper.ts `ANY_UNLOCKING`).
 *                     Only for a transaction with at least two inputs: the others must notice that the
 *                     coin beside them is not the plan's (RULES §6: "every input spends a declared
 *                     funding output or an output of an earlier plan transaction").
 *   mix-unlocking     one input's unlocking taken from the next run
 *   mix-transaction   one whole non-verdict transaction (unlockings and outputs) taken from the next run
 *
 * The first `fullRuns` runs try every pair of inputs, a copy of every input and a foreign coin at every
 * input. The others try neighbouring pairs, and copies of and foreign coins at the first and the last input.
 */
export function chainCases(honest: BuiltRun[], fullRuns: number): TamperCase[] {
  const cases: TamperCase[] = [];
  honest.forEach((run, r) => {
    const full = r < fullRuns;
    const other = honest.length > 1 ? (r + 1) % honest.length : null;
    run.txs.forEach((tx, k) => {
      const n = tx.transaction.inputs.length;
      const unlocking = (i: number) => tx.transaction.inputs[i]!.unlockingBytecode;
      const edit = (kind: string, what: string, e: Extract<TamperCase, { kind: 'edit' }>['edits'][number]) =>
        cases.push({ kind: 'edit', id: `r${r}/chain/${kind}/t${k}.${what}`, family: `chain:${kind}`, run: r, edits: [e] });

      if (n >= 2) for (let i = 0; i < n; i++) edit('drop-input', `i${i}`, { op: 'drop', tx: k, input: i });

      edit('add-input', 'harness-coin-last', { op: 'add', tx: k, at: 'last' });
      edit('add-input', 'harness-coin-first', { op: 'add', tx: k, at: 'first' });
      for (const i of full ? Array.from({ length: n }, (_, x) => x) : [...new Set([0, n - 1])]) edit('add-input', `copy-of-i${i}`, { op: 'add', tx: k, at: 'last', copyOf: i });

      if (n >= 2) for (const i of full ? Array.from({ length: n }, (_, x) => x) : [...new Set([0, n - 1])]) edit('foreign-coin', `i${i}`, { op: 'foreignCoin', tx: k, input: i });

      for (let a = 0; a < n; a++) {
        for (let b = a + 1; b < (full ? n : Math.min(n, a + 2)); b++) {
          const sa = tx.sourceOutputs[a]!, sb = tx.sourceOutputs[b]!;
          const sameUnlocking = sameBytes(unlocking(a), unlocking(b));
          const sameCoinKind = sameBytes(sa.lockingBytecode, sb.lockingBytecode) && tokenKey(sa.token) === tokenKey(sb.token);
          if (sameUnlocking && sameCoinKind) continue;
          edit('swap-inputs', `i${a}.i${b}`, { op: 'swap', tx: k, a, b, what: 'inputs' });
          if (!sameUnlocking && !(sameCoinKind && sa.valueSatoshis === sb.valueSatoshis)) edit('swap-unlockings', `i${a}.i${b}`, { op: 'swap', tx: k, a, b, what: 'unlockings' });
        }
      }

      if (other !== null) {
        const o = honest[other]!.txs[k];
        for (let i = 0; i < n; i++) {
          const theirs = o?.transaction.inputs[i]?.unlockingBytecode;
          if (theirs && !sameBytes(theirs, unlocking(i))) edit('mix-unlocking', `i${i}.from-r${other}`, { op: 'unlockingFrom', tx: k, input: i, run: other });
        }
        if (!tx.verdict) edit('mix-transaction', `from-r${other}`, { op: 'txFrom', tx: k, run: other });
      }
    });
  });
  return cases;
}

/**
 * RULES §3: every locking of the plan wraps a declared code item, and "only token commitments and
 * values may differ between runs". The first half is checked when a run is built. This is the second:
 * the outputs of a non-verdict transaction must have the same count, lockings, token categories and
 * capabilities in every run.
 */
export function outputShapeFindings(runs: { name: string; built: BuiltRun }[]): Finding[] {
  const findings: Finding[] = [];
  const first = runs[0];
  if (!first) return findings;
  const shape = (b: BuiltRun, k: number) => b.txs[k]!.transaction.outputs.map((o) => `${bytesToHex(o.lockingBytecode)}/${o.token ? `${bytesToHex(o.token.category)}/${o.token.nft?.capability ?? '-'}` : ''}`);
  first.built.txs.forEach((tx, k) => {
    if (tx.verdict) return;
    const want = shape(first.built, k);
    for (const r of runs.slice(1)) {
      const got = shape(r.built, k);
      if (got.length !== want.length) findings.push({ gate: 'chain', run: r.name, tx: k, detail: `transaction ${k} has ${got.length} output(s) in this run and ${want.length} in run ${first.name}; only token commitments and values may differ between runs (RULES §3)` });
      else got.forEach((g, j) => { if (g !== want[j]) findings.push({ gate: 'chain', run: r.name, tx: k, detail: `transaction ${k} output ${j} has another locking or token category than in run ${first.name}; only token commitments and values may differ between runs (RULES §3)` }); });
    }
  });
  return findings;
}

export interface ChainOptions {
  threads: number;
  sandbox: SandboxOptions;
  /** runs that try every pair of inputs. Default 2. */
  fullRuns?: number;
  onProgress?: PoolOptions['onProgress'];
}
export interface ChainReport extends GateReport {
  gate: 'chain';
  findingsOmitted: number;
  cases: number;
  byFamily: Record<string, FamilyCount>;
  /** transactions that accepted a tamper which a later transaction rejected: listed for review, not a failure */
  partialCheckTransactions: PartialCheck[];
  /** mixing needs two runs */
  mixing: 'done' | 'not done: one run only';
  timing: PoolResult['timing'];
}

const MAX_FINDINGS = 50;

/**
 * G-chain (RULES §6). The transactions are real: every input spends the funding transaction or an
 * earlier transaction of the run by its id (plan runner). This gate tampers with that graph. Every
 * tamper must be rejected, on the limit-free VM, at or before the verdict transaction.
 */
export async function gateChain(entry: LoadedEntry, benchmark: Benchmark, runs: HonestRun[], opts: ChainOptions): Promise<ChainReport> {
  if (runs.length === 0) throw infrastructure('chain', 'G-chain needs at least one run');
  const honest = runs.map((r) => buildRun(entry, benchmark, r.request.outputs, r.encoded));
  const findings: Finding[] = outputShapeFindings(runs.map((r, i) => ({ name: r.name, built: honest[i]! })));

  const cases: TamperCase[] = runs.map((_, i): TamperCase => ({ kind: 'honest', id: `r${i}/honest`, family: 'honest', run: i }));
  cases.push(...chainCases(honest, Math.min(opts.fullRuns ?? 2, runs.length)));
  const ctx: ProcessorContext = { entry, benchmark, runs, foreign: [], sandbox: opts.sandbox };
  const pool = await runCases(ctx, cases, { threads: opts.threads, ...(opts.onProgress ? { onProgress: opts.onProgress } : {}) });
  const results: CaseResult[] = cases.map((c) => pool.results.get(c.id)!);

  for (const r of results) {
    const m = /^r(\d+)\//.exec(r.id);
    const run = m ? runs[Number(m[1])]!.name : undefined;
    const where = { ...(run ? { run } : {}), ...(r.tx !== undefined ? { tx: r.tx } : {}), ...(r.input !== undefined ? { input: r.input } : {}) };
    if (r.outcome === 'stopped') {
      findings.push({ gate: 'chain', ...where, detail: stoppedDetail(r) });
    } else if (r.family === 'honest') {
      if (r.outcome !== 'accepted') findings.push({ gate: 'chain', ...where, detail: `the unchanged run is rejected on the limit-free VM (${r.error})` });
    } else if (r.outcome === 'accepted') {
      findings.push({ gate: 'chain', ...where, detail: `${r.family.slice(6)} is not rejected: ${r.id} is accepted by every transaction up to the verdict` });
    }
  }
  return {
    gate: 'chain',
    passed: findings.length === 0,
    findings: findings.slice(0, MAX_FINDINGS),
    findingsOmitted: Math.max(0, findings.length - MAX_FINDINGS),
    cases: results.length,
    byFamily: countFamilies(results),
    partialCheckTransactions: partialChecks(results),
    mixing: runs.length > 1 ? 'done' : 'not done: one run only',
    timing: pool.timing,
  };
}
