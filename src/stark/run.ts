// Plan runner (HARNESS-CHANGES task 6). One run = one statement, one proof and the transactions an
// entry builds for it (RULES, "Words used below").
//
//   buildRun     funding outputs -> a funding transaction -> the plan's transactions, each spending real
//                outpoints (the id of the funding transaction or of an earlier plan transaction)
//   evaluateRun  every input on the regime's standard and consensus VM, whole-transaction verification
//                on both, bytes, op-cost, hash iterations
//
// Op-cost is what the VM reports. The bench's libauth is patched to charge OP_DEFINE bodies as BCHN
// does (patches/, src/harness/define-cost.test.ts), so nothing is added here. The verifier repo's own
// graders use an unpatched libauth and add those bytes by hand; their "BCHN-adjusted" figure is the
// one to compare with.
//
// The runner measures and reports. It refuses a run only when the plan and the encoder's answer do
// not fit together (gate `plan`). Limits and verdicts are left to the gates (task 7).
import {
  authenticationInstructionIsMalformed, decodeAuthenticationInstructions, encodeAuthenticationInstruction, encodeTransaction,
  encodeTransactionOutput, hash256, hashTransactionUiOrder, sha256,
  type Output, type TransactionCommon,
} from '@bitauth/libauth';
import { createRealVm, createRealVmTxv5, createStandardVm, createStandardVmTxv5, lockingEnvelope, type LockingEnvelope } from '../harness/vm.js';
import type { LoadedEntry } from './entry.js';
import {
  bytesToHex, candidate, hashIterationLimit, hexToBytes, opCostBudget,
  type Benchmark, type EncodeResponse, type OutputJson, type PlanSource, type Regime, type TokenJson, type VmProfile, type Wrap,
} from './types.js';

// ---------------------------------------------------------------------------------------------
// lockings
// ---------------------------------------------------------------------------------------------

/** OP_HASH256 <hash256(redeem)> OP_EQUAL */
export const p2sh32 = (redeem: Uint8Array): Uint8Array => Uint8Array.from([0xaa, 0x20, ...hash256(redeem), 0x87]);
/** The locking bytecode of a code item under a wrap: the code itself (P2S) or its P2SH32 envelope. */
export const wrapCode = (code: Uint8Array, wrap: Wrap): Uint8Array => (wrap === 'p2s' ? code : p2sh32(code));

export function tokenFromJson(t: TokenJson): NonNullable<Output['token']> {
  return {
    amount: BigInt(t.amount ?? '0'),
    category: hexToBytes(t.category),
    ...(t.capability !== undefined ? { nft: { capability: t.capability, commitment: hexToBytes(t.commitment ?? '') } } : {}),
  };
}
export const outputFromJson = (o: OutputJson): Output => ({
  lockingBytecode: hexToBytes(o.lockingBytecode),
  valueSatoshis: BigInt(o.valueSatoshis),
  ...(o.token ? { token: tokenFromJson(o.token) } : {}),
});

/** Every locking the entry may create or spend: each declared code item under each wrap. */
export function declaredLockings(entry: LoadedEntry): Map<string, { code: string; wrap: Wrap }> {
  const m = new Map<string, { code: string; wrap: Wrap }>();
  for (const [name, bytes] of entry.code) {
    for (const wrap of ['p2s', 'p2sh32'] as const) {
      const key = bytesToHex(wrapCode(bytes, wrap));
      if (!m.has(key)) m.set(key, { code: name, wrap });
    }
  }
  return m;
}

// ---------------------------------------------------------------------------------------------
// build
// ---------------------------------------------------------------------------------------------

/** The outpoint the funding transaction spends when the plan has no token: a fixed, harness-chosen id.
 * Index 1, so that it is not a token genesis input. */
export const FUNDING_BASE_OUTPOINT = { hash: sha256.hash(new TextEncoder().encode('verifier.cash stark harness: funding source v1')), index: 1 };

export interface BuiltSource {
  /** `funding:<i>` or `tx:<k>:<vout>` */
  from: string;
  output: Output;
  /** the declared code item the spent locking wraps */
  code: string;
  wrap: Wrap;
  envelope: LockingEnvelope;
}
export interface BuiltTx {
  index: number;
  verdict: boolean;
  transaction: TransactionCommon;
  sourceOutputs: Output[];
  sources: BuiltSource[];
  encoded: Uint8Array;
  /** transaction id as it is written (the order libauth uses for outpoints) */
  txid: Uint8Array;
}
export interface BuiltRun {
  regimeName: string;
  regime: Regime;
  funding: { transaction: TransactionCommon; encoded: Uint8Array; txid: Uint8Array; outputs: Output[]; outputBytes: number[] };
  txs: BuiltTx[];
}

const sourceName = (s: PlanSource) => (s.kind === 'funding' ? `funding:${s.index}` : `tx:${s.tx}:${s.vout}`);

/**
 * Build the funding transaction and the plan's transactions for one statement.
 * `statementOutputs` become the outputs of the verdict transaction, unchanged (RULES §2.1).
 * `encoded` is the encoder's answer: the unlocking of every input and the outputs of the other
 * transactions.
 */
export function buildRun(entry: LoadedEntry, benchmark: Benchmark, statementOutputs: OutputJson[], encoded: EncodeResponse): BuiltRun {
  const { plan } = entry;
  const regime = benchmark.regimes[plan.board.regime]!;
  const fixed = benchmark.transaction;
  const lockings = declaredLockings(entry);
  if (encoded.txs.length !== plan.txs.length) throw candidate('plan', `encode() returned ${encoded.txs.length} transaction(s), the plan has ${plan.txs.length}`);

  // funding outputs, and one transaction that creates them. A token category is minted there by
  // spending an outpoint whose transaction id is the category and whose index is 0 (a token genesis).
  const fundingOutputs: Output[] = plan.funding.map((f) => ({
    lockingBytecode: wrapCode(entry.code.get(f.code)!, f.wrap),
    valueSatoshis: f.valueSats,
    ...(f.token ? { token: tokenFromJson(f.token) } : {}),
  }));
  const categories = [...new Set(plan.funding.flatMap((f) => (f.token ? [f.token.category] : [])))];
  const fundingTx: TransactionCommon = {
    version: fixed.version,
    locktime: fixed.locktime,
    inputs: [
      { outpointTransactionHash: FUNDING_BASE_OUTPOINT.hash, outpointIndex: FUNDING_BASE_OUTPOINT.index, sequenceNumber: fixed.sequenceNumber, unlockingBytecode: new Uint8Array(0) },
      ...categories.map((c) => ({ outpointTransactionHash: hexToBytes(c), outpointIndex: 0, sequenceNumber: fixed.sequenceNumber, unlockingBytecode: new Uint8Array(0) })),
    ],
    outputs: fundingOutputs,
  };
  const fundingEncoded = encodeTransaction(fundingTx);
  const fundingTxid = hashTransactionUiOrder(fundingEncoded);

  const txs: BuiltTx[] = [];
  plan.txs.forEach((ptx, k) => {
    const enc = encoded.txs[k]!;
    if (enc.unlockings.length !== ptx.inputs.length) throw candidate('plan', `transaction ${k}: encode() returned ${enc.unlockings.length} unlocking(s), the plan has ${ptx.inputs.length} input(s)`);

    let outputs: Output[];
    if (ptx.verdict) {
      if (enc.outputs !== undefined) throw candidate('plan', `transaction ${k} is the verdict: its outputs are the statement's, encode() must not return any (RULES §2.1)`);
      outputs = statementOutputs.map(outputFromJson);
    } else {
      if (!enc.outputs || enc.outputs.length === 0) throw candidate('plan', `transaction ${k}: encode() returned no outputs for a transaction that is not the verdict`);
      enc.outputs.forEach((o, j) => {
        if (!lockings.has(o.lockingBytecode)) throw candidate('plan', `transaction ${k} output ${j}: the locking does not wrap a declared code item (RULES §3)`);
      });
      outputs = enc.outputs.map(outputFromJson);
    }

    const sources: BuiltSource[] = [];
    const inputs = ptx.inputs.map((src, i) => {
      let output: Output, outpointTransactionHash: Uint8Array, outpointIndex: number;
      if (src.kind === 'funding') {
        output = fundingOutputs[src.index]!;
        outpointTransactionHash = fundingTxid;
        outpointIndex = src.index;
      } else {
        const prev = txs[src.tx]!;
        const o = prev.transaction.outputs[src.vout];
        if (!o) throw candidate('plan', `transaction ${k} input ${i}: transaction ${src.tx} has no output ${src.vout} (it has ${prev.transaction.outputs.length})`);
        output = o;
        outpointTransactionHash = prev.txid;
        outpointIndex = src.vout;
      }
      // funding lockings wrap a declared item by construction, outputs of earlier transactions were checked above
      const declared = lockings.get(bytesToHex(output.lockingBytecode))!;
      const fundingWrap = src.kind === 'funding' ? { code: plan.funding[src.index]!.code, wrap: plan.funding[src.index]!.wrap } : declared;
      sources.push({ from: sourceName(src), output, code: fundingWrap.code, wrap: fundingWrap.wrap, envelope: lockingEnvelope(output.lockingBytecode) });
      return { outpointTransactionHash, outpointIndex, sequenceNumber: fixed.sequenceNumber, unlockingBytecode: hexToBytes(enc.unlockings[i]!) };
    });
    const transaction: TransactionCommon = { version: fixed.version, locktime: fixed.locktime, inputs, outputs };
    const bytes = encodeTransaction(transaction);
    txs.push({ index: k, verdict: ptx.verdict, transaction, sourceOutputs: sources.map((s) => s.output), sources, encoded: bytes, txid: hashTransactionUiOrder(bytes) });
  });

  return {
    regimeName: plan.board.regime,
    regime,
    funding: { transaction: fundingTx, encoded: fundingEncoded, txid: fundingTxid, outputs: fundingOutputs, outputBytes: fundingOutputs.map((o) => encodeTransactionOutput(o).length) },
    txs,
  };
}

// ---------------------------------------------------------------------------------------------
// evaluate
// ---------------------------------------------------------------------------------------------

type Vm = ReturnType<typeof createRealVm>;
const vmCache = new Map<VmProfile, { standard: Vm; consensus: Vm }>();
/** The standard (relay) and consensus VM of a regime: the existing profiles of src/harness/vm.ts. */
export function regimeVms(profile: VmProfile): { standard: Vm; consensus: Vm } {
  let v = vmCache.get(profile);
  if (!v) {
    v = profile === 'bch-2026' ? { standard: createStandardVm(), consensus: createRealVm() } : { standard: createStandardVmTxv5(), consensus: createRealVmTxv5() };
    vmCache.set(profile, v);
  }
  return v;
}

/** Bytes of all-zero data pushes of an unlocking, push opcodes included: the harness's existing
 * dead-weight convention (src/harness/benchmark.ts zeroPadBytes). */
export function zeroPushBytes(unlocking: Uint8Array): number {
  let total = 0;
  for (const ins of decodeAuthenticationInstructions(unlocking)) {
    if (authenticationInstructionIsMalformed(ins) || !('data' in ins)) continue;
    const data = ins.data as Uint8Array;
    if (data.length === 0 || data.some((b) => b !== 0)) continue;
    total += encodeAuthenticationInstruction(ins).length;
  }
  return total;
}

export interface VmVerdict {
  accepted: boolean;
  /** the VM's error or the reason the final state is not a success */
  error?: string;
  opCost: number;
  hashIterations: number;
}
export interface InputResult {
  tx: number;
  index: number;
  from: string;
  code: string;
  wrap: Wrap;
  envelope: LockingEnvelope;
  lockingBytes: number;
  unlockingBytes: number;
  standard: VmVerdict;
  consensus: VmVerdict;
  /** the larger of the standard and the consensus figure (RULES §6 G-opcost) */
  opCost: number;
  hashIterations: number;
  budget: number;
  hashIterationLimit: number;
  opCostPct: number;
  deadWeightBytes: number;
}
export interface TxResult {
  index: number;
  verdict: boolean;
  txid: string;
  bytes: number;
  inputs: InputResult[];
  outputs: number;
  /** input value minus output value, in satoshis (negative if the outputs are larger) */
  feeSats: string;
  /** libauth's whole-transaction verification: `true` or its error */
  wholeStandard: true | string;
  wholeConsensus: true | string;
}
export interface RunResult {
  regime: string;
  txs: TxResult[];
  /** serialized bytes of each funding output (value, token prefix, locking with its length) */
  fundingOutputBytes: number[];
  fundingBytes: number;
  txBytes: number[];
  /** RULES §4: bytes of every plan transaction plus bytes of every funding output the plan spends */
  totalBytes: number;
  inputs: number;
  worstInputOpCostPct: number;
  maxHashIterations: number;
  deadWeightBytes: number;
  /** every input accepted on both VMs and every transaction verified on both */
  accepted: boolean;
}

function verdict(vm: Vm, program: { inputIndex: number; sourceOutputs: Output[]; transaction: TransactionCommon }): VmVerdict {
  const state = vm.evaluate(program);
  const ok = vm.stateSuccess(state);
  return { accepted: ok === true, ...(ok === true ? {} : { error: ok }), opCost: state.metrics.operationCost, hashIterations: state.metrics.hashDigestIterations };
}

export function evaluateRun(run: BuiltRun): RunResult {
  const vms = regimeVms(run.regime.vm);
  const txs: TxResult[] = run.txs.map((tx) => {
    const inputs: InputResult[] = tx.transaction.inputs.map((input, i) => {
      const program = { inputIndex: i, sourceOutputs: tx.sourceOutputs, transaction: tx.transaction };
      const standard = verdict(vms.standard, program);
      const consensus = verdict(vms.consensus, program);
      const src = tx.sources[i]!;
      const unlockingBytes = input.unlockingBytecode.length;
      const opCost = Math.max(standard.opCost, consensus.opCost);
      const budget = opCostBudget(run.regime, unlockingBytes);
      return {
        tx: tx.index, index: i, from: src.from, code: src.code, wrap: src.wrap, envelope: src.envelope,
        lockingBytes: src.output.lockingBytecode.length, unlockingBytes, standard, consensus,
        opCost, hashIterations: Math.max(standard.hashIterations, consensus.hashIterations),
        budget, hashIterationLimit: hashIterationLimit(run.regime, unlockingBytes),
        opCostPct: Math.round((10000 * opCost) / budget) / 100,
        deadWeightBytes: zeroPushBytes(input.unlockingBytecode),
      };
    });
    const whole = { sourceOutputs: tx.sourceOutputs, transaction: tx.transaction };
    const inValue = tx.sourceOutputs.reduce((a, o) => a + o.valueSatoshis, 0n);
    const outValue = tx.transaction.outputs.reduce((a, o) => a + o.valueSatoshis, 0n);
    return {
      index: tx.index, verdict: tx.verdict, txid: bytesToHex(tx.txid), bytes: tx.encoded.length, inputs, outputs: tx.transaction.outputs.length,
      feeSats: (inValue - outValue).toString(),
      wholeStandard: vms.standard.verify(whole), wholeConsensus: vms.consensus.verify(whole),
    };
  });
  const all = txs.flatMap((t) => t.inputs);
  const txBytes = txs.map((t) => t.bytes);
  const fundingBytes = run.funding.outputBytes.reduce((a, b) => a + b, 0);
  return {
    regime: run.regimeName, txs, fundingOutputBytes: run.funding.outputBytes, fundingBytes, txBytes,
    totalBytes: txBytes.reduce((a, b) => a + b, 0) + fundingBytes,
    inputs: all.length,
    worstInputOpCostPct: Math.max(...all.map((x) => x.opCostPct)),
    maxHashIterations: Math.max(...all.map((x) => x.hashIterations)),
    deadWeightBytes: all.reduce((a, x) => a + x.deadWeightBytes, 0),
    accepted: all.every((x) => x.standard.accepted && x.consensus.accepted) && txs.every((t) => t.wholeStandard === true && t.wholeConsensus === true),
  };
}

/** Build and evaluate one run. */
export function runPlan(entry: LoadedEntry, benchmark: Benchmark, statementOutputs: OutputJson[], encoded: EncodeResponse): { built: BuiltRun; result: RunResult } {
  const built = buildRun(entry, benchmark, statementOutputs, encoded);
  return { built, result: evaluateRun(built) };
}
