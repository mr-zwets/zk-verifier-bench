// The security calculator as the harness calls it (HARNESS-CHANGES task 10, RULES §7).
// `stark/calc/stark_bits.py` handles fixed-proof and `fri-deep` open-system entries;
// `stark/calc/whir_bits.py` handles `whir-crs` open-system entries (currently "experimental, unreviewed").
// Every figure is calculated, not proved.
import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { infrastructure, isObj, STARK_DIR, type Benchmark, type Json, type OpenSystemDecl } from './types.js';

/** FRI parameters emitted by stark_bits.py. */
export interface FriCalcParams {
  logBlowup: number;
  queries: number;
  capHeight: number;
  foldLogArities: number[];
  logFinalPolyLen: number;
  digestBytes: number;
}
/** The columns of `score.json` `calc` (HARNESS-CHANGES §C), taken from the calculator's output. */
export interface CalcColumns {
  version: string;
  /** open-system calculator module name when not fixed-proof FRI (e.g. "whir-crs") */
  module?: string;
  /** non-default calculator status label (e.g. "experimental, unreviewed" for whir_bits.py, RULES §7) */
  calculatorStatus?: string;
  lambdaIop: number;
  lambda: number;
  strictDigest: number;
  bindingRound: string;
  restsOn: string;
  /** λ_IOP under the preprint line count: a sensitivity figure, never ranked */
  preprint: number;
  /** generic quantum collision search on the digest, bits */
  quantum: number;
  zk: string;
  /** RULES §2.3 and §7: every round term, bits (calculated, not proved), with the theorem it uses */
  rounds: Record<string, { bits: number; theorem: string }>;
  /** decoding regime of the rounds (Johnson or unique decoding) and the list-size parameter */
  regime: string;
  m: number;
  /** PoW bits per grinding site */
  powBitsPerSite: Record<string, number>;
  /** the system parameters the figures were computed for (from the vk or open-system claims) */
  params: FriCalcParams | Record<string, Json>;
}
export type CalcResult =
  /** the calculator computed a row. `failures` is empty when the floor is met and the ZK checks hold. */
  | { kind: 'computed'; meetsFloor: boolean; failures: string[]; columns: CalcColumns; report: { [k: string]: Json } }
  /** the input is outside what the calculator covers (digest below the floor, PoW above the cap, another system) */
  | { kind: 'refused'; reason: string; version: string };

export interface CalcInput {
  /** `stark-vk-v1` file of a registered set */
  vkPath?: string;
  /** `stark-calc-input-v1` file of an open-system entry */
  systemPath?: string;
  /** validated open-system declaration from claims.json */
  openSystem?: OpenSystemDecl;
  floor: number;
  /** zero-knowledge declaration of the entry (`claims.json`), for the vk or open-system path */
  zk?: 'yes' | 'no' | 'not at this pin';
}

/**
 * RULES §2.3: a set is rankable only when the calculator shows every round term. A round without a
 * finite figure or without a named theorem, or no rounds at all, is listed here.
 */
export function missingRoundTerms(report: { [k: string]: Json }): string[] {
  const rounds = isObj(report.rounds) ? report.rounds : null, theorems = isObj(report.theorems) ? report.theorems : {};
  if (!rounds || Object.keys(rounds).length === 0) return ['no round terms in the report'];
  const out: string[] = [];
  for (const [k, v] of Object.entries(rounds)) {
    if (typeof v !== 'number' || !Number.isFinite(v)) out.push(`round ${k} has no figure`);
    if (typeof theorems[k] !== 'string' || theorems[k] === '' || theorems[k] === 'unknown') out.push(`round ${k} names no theorem`);
  }
  return out;
}

export const calcScript = (benchmark: Benchmark, starkDir: string = STARK_DIR): string => join(starkDir, benchmark.calc.script);

function runWhirCalculator(benchmark: Benchmark, open: OpenSystemDecl, floor: number, zkClaim: CalcInput['zk'], starkDir: string): CalcResult {
  const modInfo = benchmark.calculators['whir-crs'];
  if (!modInfo) return { kind: 'refused', reason: 'no calculator: "whir-crs" is not configured in benchmark.json (RULES §7)', version: 'no calculator' };
  const script = join(starkDir, modInfo.script);
  const dir = mkdtempSync(join(tmpdir(), 'stark-whir-calc-'));
  try {
    const p = open.params;
    const zkIn = isObj(p.zk) ? { ...p.zk } : {};
    if (zkIn.declared === undefined && zkClaim !== undefined) zkIn.declared = zkClaim;
    const payload = {
      schema: 'whir-calc-input-v1',
      module: 'whir-crs',
      ...p,
      ...(open.field !== undefined && p.field === undefined ? { field: open.field } : {}),
      ...(open.digestBytes !== undefined && p.digestBytes === undefined ? { digestBytes: open.digestBytes } : {}),
      zk: zkIn,
    };
    const file = join(dir, 'system.json');
    writeFileSync(file, JSON.stringify(payload, null, 2));
    const r = spawnSync(process.env.STARK_PYTHON || 'python3', [script, '--system', file, '--floor', String(floor), '--pow-cap', String(benchmark.powCapBitsPerSite)], { encoding: 'utf8', timeout: 60_000, maxBuffer: 16 << 20 });
    if (r.error) throw infrastructure('security', `whir calculator: ${r.error.message}`);
    if (r.status === 2) {
      return { kind: 'refused', reason: `whir-crs parameters rejected: ${r.stderr.trim() || 'bad input'}`, version: `whir_bits ${modInfo.version}` };
    }
    if (r.status !== 0 && r.status !== 1 && r.status !== 3) throw infrastructure('security', `whir calculator: exit ${r.status}: ${r.stderr.trim()}`);
    let out: unknown;
    try { out = JSON.parse(r.stdout); } catch { throw infrastructure('security', 'whir calculator: the output is not JSON'); }
    if (!isObj(out) || out.schema !== 'whir-calc-v1') throw infrastructure('security', 'whir calculator: the output is not whir-calc-v1');
    if (out.version !== modInfo.version) throw infrastructure('security', `whir calculator: version ${String(out.version)}, stark/benchmark.json pins ${modInfo.version}`);
    const version = `${String(out.calculator)} ${String(out.version)}`;
    if (r.status === 3) {
      if (typeof out.refused !== 'string') throw infrastructure('security', 'whir calculator: exit 3 without a reason');
      return { kind: 'refused', reason: out.refused, version };
    }
    const num = (k: string, v: unknown): number => { if (typeof v !== 'number' || !Number.isFinite(v)) throw infrastructure('security', `whir calculator: "${k}" is not a number`); return v; };
    const text = (k: string, v: unknown): string => { if (typeof v !== 'string') throw infrastructure('security', `whir calculator: "${k}" is not a string`); return v; };
    const pre = isObj(out.preprintDKT26) ? out.preprintDKT26 : {}, q = isObj(out.quantum) ? out.quantum : {}, zk = isObj(out.zk) ? out.zk : {};
    const rounds = isObj(out.rounds) ? out.rounds : {}, theorems = isObj(out.theorems) ? out.theorems : {}, inputs = isObj(out.inputs) ? out.inputs : {};
    const pow = isObj(out.pow) && isObj(out.pow.bitsPerSite) ? out.pow.bitsPerSite : {};
    const failures = Array.isArray(out.failures) ? out.failures.map(String) : [];
    if ((r.status === 0) !== (failures.length === 0)) throw infrastructure('security', 'whir calculator: exit code and failures disagree');
    const calcStatus = text('status', out.status);
    return {
      kind: 'computed',
      meetsFloor: out.meetsFloor === true,
      failures,
      columns: {
        version,
        module: 'whir-crs',
        calculatorStatus: calcStatus,
        lambdaIop: num('lambdaIop', out.lambdaIop),
        lambda: num('lambda', out.lambda),
        strictDigest: num('strictDigest', out.strictDigest),
        bindingRound: text('bindingRound', out.bindingRound),
        restsOn: text('restsOn', out.restsOn),
        preprint: num('preprintDKT26.lambdaIop', pre.lambdaIop),
        quantum: num('quantum.bits', q.bits),
        zk: `${text('zk.declared', zk.declared)}; ${text('zk.label', zk.label)}`,
        rounds: Object.fromEntries(Object.entries(rounds).map(([k, v]) => [k, { bits: num(`rounds.${k}`, v), theorem: typeof theorems[k] === 'string' ? theorems[k] : '' }])),
        regime: text('regime', out.regime),
        m: num('m', out.m),
        powBitsPerSite: Object.fromEntries(Object.entries(pow).map(([k, v]) => [k, num(`pow.bitsPerSite.${k}`, v)])),
        params: inputs as Record<string, Json>,
      },
      report: out as { [k: string]: Json },
    };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/**
 * Run the calculator. Exit code 0 or 1 gives a computed row, 3 a refusal. Anything else, an answer
 * that is not the expected JSON, or a calculator of another version than benchmark.json pins is an
 * `infrastructure` failure.
 */
export function runCalculator(benchmark: Benchmark, input: CalcInput, starkDir: string = STARK_DIR): CalcResult {
  const modeCount = Number(input.vkPath !== undefined) + Number(input.systemPath !== undefined) + Number(input.openSystem !== undefined);
  if (modeCount !== 1) throw infrastructure('security', 'the calculator takes exactly one of vkPath, systemPath, or openSystem');

  if (input.openSystem !== undefined) {
    const mod = input.openSystem.calculator;
    if (mod === 'whir-crs') return runWhirCalculator(benchmark, input.openSystem, input.floor, input.zk, starkDir);
    if (mod === 'fri-deep') {
      const dir = mkdtempSync(join(tmpdir(), 'stark-fri-calc-'));
      try {
        const file = join(dir, 'system.json');
        writeFileSync(file, JSON.stringify({
          schema: 'stark-calc-input-v1',
          module: 'fri-deep',
          ...input.openSystem.params,
          theorems: input.openSystem.theorems,
          transcriptOrder: input.openSystem.transcriptOrder,
        }, null, 2));
        return runCalculator(benchmark, { systemPath: file, floor: input.floor, ...(input.zk !== undefined ? { zk: input.zk } : {}) }, starkDir);
      } finally {
        rmSync(dir, { recursive: true, force: true });
      }
    }
    return { kind: 'refused', reason: `no calculator: module "${mod}" has no calculator (RULES §7)`, version: 'no calculator' };
  }

  const script = calcScript(benchmark, starkDir);
  const args = [script, ...(input.vkPath !== undefined ? ['--vk', input.vkPath] : ['--system', input.systemPath!]), '--floor', String(input.floor), '--pow-cap', String(benchmark.powCapBitsPerSite)];
  if (input.zk !== undefined && input.vkPath !== undefined) args.push('--zk', input.zk.replaceAll(' ', '-'));
  const r = spawnSync(process.env.STARK_PYTHON || 'python3', args, { encoding: 'utf8', timeout: 60_000, maxBuffer: 16 << 20 });
  if (r.error) throw infrastructure('security', `calculator: ${r.error.message}`);
  if (r.status !== 0 && r.status !== 1 && r.status !== 3) throw infrastructure('security', `calculator: exit ${r.status}: ${r.stderr.trim()}`);
  let out: unknown;
  try { out = JSON.parse(r.stdout); } catch { throw infrastructure('security', 'calculator: the output is not JSON'); }
  if (!isObj(out) || out.schema !== 'stark-calc-v1') throw infrastructure('security', 'calculator: the output is not stark-calc-v1');
  if (out.version !== benchmark.calc.version) throw infrastructure('security', `calculator: version ${String(out.version)}, stark/benchmark.json pins ${benchmark.calc.version}`);
  const version = `${String(out.calculator)} ${String(out.version)}`;
  if (r.status === 3) {
    if (typeof out.refused !== 'string') throw infrastructure('security', 'calculator: exit 3 without a reason');
    return { kind: 'refused', reason: out.refused, version };
  }
  const num = (k: string, v: unknown): number => { if (typeof v !== 'number' || !Number.isFinite(v)) throw infrastructure('security', `calculator: "${k}" is not a number`); return v; };
  const text = (k: string, v: unknown): string => { if (typeof v !== 'string') throw infrastructure('security', `calculator: "${k}" is not a string`); return v; };
  const pre = isObj(out.preprint) ? out.preprint : {}, q = isObj(out.quantum) ? out.quantum : {}, zk = isObj(out.zk) ? out.zk : {};
  const rounds = isObj(out.rounds) ? out.rounds : {}, theorems = isObj(out.theorems) ? out.theorems : {}, inputs = isObj(out.inputs) ? out.inputs : {};
  const pow = isObj(out.pow) && isObj(out.pow.bitsPerSite) ? out.pow.bitsPerSite : {}, digest = isObj(out.digest) ? out.digest : {};
  const failures = Array.isArray(out.failures) ? out.failures.map(String) : [];
  if ((r.status === 0) !== (failures.length === 0)) throw infrastructure('security', 'calculator: exit code and failures disagree');
  return {
    kind: 'computed', meetsFloor: out.meetsFloor === true, failures,
    columns: {
      version, lambdaIop: num('lambdaIop', out.lambdaIop), lambda: num('lambda', out.lambda), strictDigest: num('strictDigest', out.strictDigest),
      bindingRound: text('bindingRound', out.bindingRound), restsOn: text('restsOn', out.restsOn),
      preprint: num('preprint.lambdaIop', pre.lambdaIop), quantum: num('quantum.bits', q.bits),
      zk: `${text('zk.declared', zk.declared)}; ${text('zk.label', zk.label)}`,
      rounds: Object.fromEntries(Object.entries(rounds).map(([k, v]) => [k, { bits: num(`rounds.${k}`, v), theorem: typeof theorems[k] === 'string' ? theorems[k] : '' }])),
      regime: text('regime', out.regime), m: num('m', out.m),
      powBitsPerSite: Object.fromEntries(Object.entries(pow).map(([k, v]) => [k, num(`pow.bitsPerSite.${k}`, v)])),
      params: {
        logBlowup: num('inputs.logBlowup', inputs.logBlowup), queries: num('inputs.queries', inputs.queries), capHeight: num('inputs.capHeight', inputs.capHeight),
        foldLogArities: Array.isArray(inputs.foldLogArities) ? inputs.foldLogArities.map((x, i) => num(`inputs.foldLogArities[${i}]`, x)) : [],
        logFinalPolyLen: num('inputs.logFinalPolyLen', inputs.logFinalPolyLen), digestBytes: num('digest.bytes', digest.bytes),
      },
    },
    report: out as { [k: string]: Json },
  };
}
