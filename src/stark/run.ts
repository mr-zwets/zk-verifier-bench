// Plan runner (HARNESS-CHANGES task 6). One run = one statement, one proof and the transactions an
// entry builds for it (RULES, "Words used below").
//
//   planSpec     the plan and the encoder's answer -> a run spec (what fixes every transaction)
//   assembleRun  funding outputs -> a funding transaction -> the spec's transactions, each spending real
//                outpoints (the id of the funding transaction or of an earlier plan transaction)
//   buildRun     both steps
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
  authenticationInstructionIsMalformed, createInstructionSetBch2026, createVirtualMachine, decodeAuthenticationInstructions, encodeAuthenticationInstruction, encodeTransaction,
  encodeTransactionOutput, hash256, hashTransactionUiOrder, ripemd160, secp256k1, sha1, sha256,
  type Output, type TransactionCommon,
} from '@bitauth/libauth';
import { createRealVm, createRealVmTxv5, createStandardVm, createStandardVmTxv5, lockingEnvelope, loosenedConsensusBch2026, type LockingEnvelope } from '../harness/vm.js';
import type { LoadedEntry } from './entry.js';
import {
  bytesToHex, candidate, hashIterationLimit, hexToBytes, infrastructure, opCostBudget,
  type Benchmark, type EncodeResponse, type OutputJson, type PlanFunding, type PlanSource, type Regime, type TokenJson, type VmProfile, type Wrap,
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

/** The outpoint base of inputs the harness adds in a tamper (G-chain, "adding an input"). Not part of
 * any honest run. Index 1 and up, so that it is not a token genesis input. */
export const EXTRA_INPUT_TXID = sha256.hash(new TextEncoder().encode('verifier.cash stark harness: extra input v1'));

/** Where an input's coin comes from: funding output `index`, output `vout` of plan transaction `tx`,
 * or (tampers only) an output the harness makes up at its own outpoint. */
export type SpecSource =
  | { kind: 'funding'; index: number }
  | { kind: 'tx'; tx: number; vout: number }
  | { kind: 'extra'; outpointIndex: number; output: Output };
export interface SpecInput {
  source: SpecSource;
  unlocking: Uint8Array;
}
export interface SpecTx {
  verdict: boolean;
  inputs: SpecInput[];
  outputs: Output[];
}
/**
 * Everything that fixes the transactions of one run, before any transaction id exists. An honest run's
 * spec comes from the plan and the encoder's answer (`planSpec`). The gates edit a copy of it (drop an
 * input, change an output, ...) and assemble it again, so a tampered run is built by the same code as
 * an honest one.
 */
export interface RunSpec {
  regimeName: string;
  regime: Regime;
  fixed: Benchmark['transaction'];
  fundingOutputs: Output[];
  /** the declared code item and wrap of each funding output */
  fundingCode: { code: string; wrap: Wrap }[];
  /** token categories the funding transaction creates */
  fundingCategories: string[];
  /** the funding output the plan marks to carry the statement's token (DEVIATIONS §14), or null */
  statementTokenCarrier: number | null;
  /** every locking the entry may create or spend (hex) -> the code item it wraps */
  declared: Map<string, { code: string; wrap: Wrap }>;
  txs: SpecTx[];
}

export interface BuiltSource {
  /** `funding:<i>`, `tx:<k>:<vout>` or `extra:<n>` */
  from: string;
  output: Output;
  /** the declared code item the spent locking wraps (`(harness)` for an input a tamper added) */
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
  spec: RunSpec;
  funding: { transaction: TransactionCommon; encoded: Uint8Array; txid: Uint8Array; outputs: Output[]; outputBytes: number[] };
  txs: BuiltTx[];
}

const sourceName = (s: SpecSource) => (s.kind === 'funding' ? `funding:${s.index}` : s.kind === 'tx' ? `tx:${s.tx}:${s.vout}` : `extra:${s.outpointIndex}`);

/**
 * The spec of an honest run: the plan's graph, the encoder's unlockings and outputs.
 * `statementOutputs` become the outputs of the verdict transaction, unchanged (RULES §2.1).
 * Refuses (gate `plan`) an answer that does not fit the plan.
 */
export function planSpec(entry: LoadedEntry, benchmark: Benchmark, statementOutputs: OutputJson[], encoded: EncodeResponse): RunSpec {
  const { plan } = entry;
  const declared = declaredLockings(entry);
  if (encoded.txs.length !== plan.txs.length) throw candidate('plan', `encode() returned ${encoded.txs.length} transaction(s), the plan has ${plan.txs.length}`);
  const txs: SpecTx[] = plan.txs.map((ptx, k) => {
    const enc = encoded.txs[k]!;
    if (enc.unlockings.length !== ptx.inputs.length) throw candidate('plan', `transaction ${k}: encode() returned ${enc.unlockings.length} unlocking(s), the plan has ${ptx.inputs.length} input(s)`);
    let outputs: Output[];
    if (ptx.verdict) {
      if (enc.outputs !== undefined) throw candidate('plan', `transaction ${k} is the verdict: its outputs are the statement's, encode() must not return any (RULES §2.1)`);
      outputs = statementOutputs.map(outputFromJson);
    } else {
      if (!enc.outputs || enc.outputs.length === 0) throw candidate('plan', `transaction ${k}: encode() returned no outputs for a transaction that is not the verdict`);
      enc.outputs.forEach((o, j) => {
        if (!declared.has(o.lockingBytecode)) throw candidate('plan', `transaction ${k} output ${j}: the locking does not wrap a declared code item (RULES §3)`);
      });
      outputs = enc.outputs.map(outputFromJson);
    }
    return { verdict: ptx.verdict, outputs, inputs: ptx.inputs.map((src: PlanSource, i) => ({ source: src, unlocking: hexToBytes(enc.unlockings[i]!) })) };
  });
  // a token the statement pays out enters through the funding output the plan marks (DEVIATIONS §14)
  const carrier = plan.funding.findIndex((f) => f.statementTokens);
  const statementToken = carrier >= 0 ? statementTokenOf(statementOutputs) : undefined;
  const fundingToken = (f: PlanFunding, i: number): TokenJson | undefined => (i === carrier && statementToken ? statementToken : f.token);
  return {
    regimeName: plan.board.regime,
    regime: benchmark.regimes[plan.board.regime]!,
    fixed: benchmark.transaction,
    // a token category is minted by the funding transaction (assembleRun)
    fundingOutputs: plan.funding.map((f, i) => {
      const token = fundingToken(f, i);
      return { lockingBytecode: wrapCode(entry.code.get(f.code)!, f.wrap), valueSatoshis: f.valueSats, ...(token ? { token: tokenFromJson(token) } : {}) };
    }),
    fundingCode: plan.funding.map((f) => ({ code: f.code, wrap: f.wrap })),
    fundingCategories: [...new Set(plan.funding.flatMap((f, i) => { const token = fundingToken(f, i); return token ? [token.category] : []; }))],
    statementTokenCarrier: carrier >= 0 ? carrier : null,
    declared,
    txs,
  };
}

/**
 * For a tamper that changes the verdict transaction's outputs: the funding output the plan marks for
 * the statement's token now carries the token of the changed outputs (none, or another category,
 * capability, commitment or amount), as whoever funds the transaction would arrange. Without this a
 * script could reject every token tamper by comparing the output's token with the coin's, which binds
 * nothing to the statement; with it only the script's binding of the outputs (CTX) can reject them.
 * Outputs with more than one token are left with the honest funding: one coin holds one token.
 * Changes `spec` in place (a copy made by the caller).
 */
export function carryStatementToken(spec: RunSpec, outputs: Output[]): void {
  const c = spec.statementTokenCarrier;
  if (c === null) return;
  const tokens = outputs.flatMap((o) => (o.token ? [o.token] : []));
  if (tokens.length > 1) return;
  const { token: _honest, ...bare } = spec.fundingOutputs[c]!;
  spec.fundingOutputs = spec.fundingOutputs.map((o, i) => (i !== c ? o : tokens[0] ? { ...bare, token: tokens[0] } : bare));
  spec.fundingCategories = [...new Set(spec.fundingOutputs.flatMap((o) => (o.token ? [bytesToHex(o.token.category)] : [])))];
}

/**
 * The token a statement pays out, or undefined. One coin holds one token, so the funding rule of
 * DEVIATIONS §14 covers statements with at most one token output. The registered statements have at
 * most one (output profile 3). More is the registry's fault, not the entry's.
 */
export function statementTokenOf(statementOutputs: OutputJson[]): TokenJson | undefined {
  const tokens = statementOutputs.flatMap((o) => (o.token ? [o.token] : []));
  if (tokens.length > 1) throw infrastructure('benchmark', `a statement with ${tokens.length} token outputs: the funding rule for statement tokens covers one`);
  return tokens[0];
}

/**
 * Build the funding transaction and the transactions of a spec, each spending real outpoints (the id
 * of the funding transaction or of an earlier transaction of the run).
 */
export function assembleRun(spec: RunSpec): BuiltRun {
  const { fixed, fundingOutputs } = spec;
  // one transaction creates the funding outputs. A token category is minted there by spending an
  // outpoint whose transaction id is the category and whose index is 0 (a token genesis).
  const fundingTx: TransactionCommon = {
    version: fixed.version,
    locktime: fixed.locktime,
    inputs: [
      { outpointTransactionHash: FUNDING_BASE_OUTPOINT.hash, outpointIndex: FUNDING_BASE_OUTPOINT.index, sequenceNumber: fixed.sequenceNumber, unlockingBytecode: new Uint8Array(0) },
      ...spec.fundingCategories.map((c) => ({ outpointTransactionHash: hexToBytes(c), outpointIndex: 0, sequenceNumber: fixed.sequenceNumber, unlockingBytecode: new Uint8Array(0) })),
    ],
    outputs: fundingOutputs,
  };
  const fundingEncoded = encodeTransaction(fundingTx);
  const fundingTxid = hashTransactionUiOrder(fundingEncoded);

  const txs: BuiltTx[] = [];
  spec.txs.forEach((stx, k) => {
    const sources: BuiltSource[] = [];
    const inputs = stx.inputs.map((input, i) => {
      const src = input.source;
      let output: Output, outpointTransactionHash: Uint8Array, outpointIndex: number, wrapped: { code: string; wrap: Wrap };
      if (src.kind === 'funding') {
        const o = fundingOutputs[src.index];
        if (!o) throw candidate('plan', `transaction ${k} input ${i}: funding output ${src.index} does not exist`);
        output = o;
        outpointTransactionHash = fundingTxid;
        outpointIndex = src.index;
        wrapped = spec.fundingCode[src.index]!;
      } else if (src.kind === 'tx') {
        const prev = txs[src.tx];
        if (!prev) throw candidate('plan', `transaction ${k} input ${i}: transaction ${src.tx} is not an earlier transaction`);
        const o = prev.transaction.outputs[src.vout];
        if (!o) throw candidate('plan', `transaction ${k} input ${i}: transaction ${src.tx} has no output ${src.vout} (it has ${prev.transaction.outputs.length})`);
        output = o;
        outpointTransactionHash = prev.txid;
        outpointIndex = src.vout;
        // outputs of an honest run wrap a declared item (planSpec); a tampered output may not
        wrapped = spec.declared.get(bytesToHex(output.lockingBytecode)) ?? { code: '(undeclared)', wrap: 'p2s' };
      } else {
        output = src.output;
        outpointTransactionHash = EXTRA_INPUT_TXID;
        outpointIndex = src.outpointIndex;
        wrapped = { code: '(harness)', wrap: 'p2s' };
      }
      sources.push({ from: sourceName(src), output, code: wrapped.code, wrap: wrapped.wrap, envelope: lockingEnvelope(output.lockingBytecode) });
      return { outpointTransactionHash, outpointIndex, sequenceNumber: fixed.sequenceNumber, unlockingBytecode: input.unlocking };
    });
    const transaction: TransactionCommon = { version: fixed.version, locktime: fixed.locktime, inputs, outputs: stx.outputs };
    const bytes = encodeTransaction(transaction);
    txs.push({ index: k, verdict: stx.verdict, transaction, sourceOutputs: sources.map((s) => s.output), sources, encoded: bytes, txid: hashTransactionUiOrder(bytes) });
  });

  return {
    regimeName: spec.regimeName,
    regime: spec.regime,
    spec,
    funding: { transaction: fundingTx, encoded: fundingEncoded, txid: fundingTxid, outputs: fundingOutputs, outputBytes: fundingOutputs.map((o) => encodeTransactionOutput(o).length) },
    txs,
  };
}

/**
 * Build the funding transaction and the plan's transactions for one statement.
 * `encoded` is the encoder's answer: the unlocking of every input and the outputs of the other
 * transactions.
 */
export const buildRun = (entry: LoadedEntry, benchmark: Benchmark, statementOutputs: OutputJson[], encoded: EncodeResponse): BuiltRun =>
  assembleRun(planSpec(entry, benchmark, statementOutputs, encoded));

// ---------------------------------------------------------------------------------------------
// evaluate
// ---------------------------------------------------------------------------------------------

export type Vm = ReturnType<typeof createRealVm>;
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

/** How far above the limits of BCH 2026 the limit-free VM lets one evaluation go before the harness stops it. */
export const FREE_VM_FACTOR = 100;
/**
 * The limits of the limit-free VM: `FREE_VM_FACTOR` times those of BCH 2026 relay policy. Bytecode
 * length and operation count stay lifted (the bytecode is the transaction's own).
 *
 * Why there are any. The scripts are the entry's, and this VM runs them inside the scorer, outside the
 * encoder sandbox, on tampered inputs. With every ceiling lifted, a script whose loop count or item
 * size comes from a pushed value could run without end, or double a stack item until the machine is
 * out of memory (measured on a coin of the harness: a 64 MB item in 79 ms, and nothing to stop the
 * next doubling). The op-cost counts every instruction and every pushed byte, so this budget bounds
 * the time and the memory of one evaluation.
 */
export const FREE_VM_LIMITS = {
  operationCostBudgetPerByte: 800 * FREE_VM_FACTOR,
  hashDigestIterationsPerByteNonstandard: 0.5 * FREE_VM_FACTOR,
  maximumStackItemLength: 10_000 * FREE_VM_FACTOR,
  maximumVmNumberByteLength: 10_000 * FREE_VM_FACTOR,
  maximumStackDepth: 1000 * FREE_VM_FACTOR,
  maximumControlStackDepth: 100 * FREE_VM_FACTOR,
  maximumMemorySlots: 1000 * FREE_VM_FACTOR,
} as const;
// the messages libauth gives when one of the limits above (or its loop limit) stops an evaluation
const LIMIT_ERRORS = [
  'Program attempted an operation that would exceed the operation cost density limit.',
  'Program attempted a hashing operation that would exceed the hashing density limit.',
  'Program attempted to push a stack item that exceeded the maximum stack item length.',
  'Program attempted an OP_BIN2NUM operation on a byte sequence that cannot be encoded within the maximum VM Number length.',
  'Program exceeded the maximum stack depth.',
  'Program exceeded the maximum control stack depth.',
  'Program attempted to use an excessive number of memory slots',
  'Program attempted an OP_UNTIL operation that would exceed the limit of repeated bytes.',
];
/**
 * Did the limit-free VM stop this evaluation at one of its own limits? Then no check of the script
 * rejected the input: by RULES §6 that is not a rejection, and the gates report it as a finding.
 */
export const isResourceLimitError = (error: string): boolean => LIMIT_ERRORS.some((m) => error.startsWith(m));

let free: Vm | undefined;
/**
 * The limit-free consensus VM: the BCH 2026 instruction set in consensus mode, with the resource
 * limits at `FREE_VM_FACTOR` times the regime's (`FREE_VM_LIMITS`), far above anything an accepted
 * run uses. A script that fails here fails a check, not a limit: RULES §6 counts a rejection only on
 * this VM, and an evaluation that reaches one of these limits is not counted as one
 * (`isResourceLimitError`). Both regimes run the same instruction set, so one VM serves both.
 */
export function freeVm(): Vm {
  return (free ??= createVirtualMachine(createInstructionSetBch2026(false, { consensus: { ...loosenedConsensusBch2026, ...FREE_VM_LIMITS }, ripemd160, secp256k1, sha1, sha256 })) as Vm);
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

export function verdict(vm: Vm, program: { inputIndex: number; sourceOutputs: Output[]; transaction: TransactionCommon }): VmVerdict {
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
