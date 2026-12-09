// pnpm stark:sweep: run one entry through the gates built so far and print what each gate found and
// how long the tamper sweeps took. A measuring tool for tasks 7 and 8. The scorer is `stark:score`
// (score.ts). This command takes its statements from the command line, has no fresh statements and
// no calculator, and writes no score.json.
//
//   pnpm stark:sweep <entry-dir> --vectors a.json,b.json [--other-tree c.json] [--other-set d.json]
//        [--defects e.json] [--vk vk.json] [--full-runs 2] [--stride 7] [--threads 6] [--fixture] [--json out.json]
//
//   --vectors     statements with proofs for this entry's code (stark-vector-v1), in order
//   --other-tree  valid proofs for another tree; --other-set: under another parameter set
//   --defects     defective proofs of true statements (stark-defects-v1 files of the pinned prover)
//   --vk          verifying-key data: every proof-level tamper is checked against the reference verifier
//   --full-runs   runs that get the full sweeps (default 2; 0 is the light sweep on every run)
//   --fixture     the entry is not under stark/submission/<board>/
// Exit code: 0 all gates passed, 1 a gate failed or the entry is at fault, 2 the harness is.
import { readFileSync, writeFileSync } from 'node:fs';
import { availableParallelism } from 'node:os';
import { resolve } from 'node:path';
import { loadEntry } from './entry.js';
import { evaluateEntry } from './pipeline.js';
import { loadBenchmark, StarkFailure } from './types.js';
import { loadVector, validateDefects } from './vectors.js';

const args = process.argv.slice(2);
const flag = (name: string) => args.includes(name);
const opt = (name: string): string | undefined => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : undefined; };
const list = (name: string) => (opt(name) ?? '').split(',').filter(Boolean).map((f) => loadVector(resolve(f)));
const VALUE_FLAGS = ['--vectors', '--other-tree', '--other-set', '--defects', '--vk', '--full-runs', '--stride', '--threads', '--json'];
const entryDir = args.find((a, i) => !a.startsWith('--') && !VALUE_FLAGS.includes(args[i - 1] ?? ''));

async function main(): Promise<number> {
  if (!entryDir || !opt('--vectors')) {
    console.error('usage: pnpm stark:sweep <entry-dir> --vectors a.json,b.json [--other-tree c.json] [--other-set d.json] [--vk vk.json] [--full-runs 2] [--stride 7] [--threads 6] [--fixture] [--json out.json]');
    return 2;
  }
  const benchmark = loadBenchmark();
  const entry = loadEntry(resolve(entryDir), benchmark, { requireBoardDir: !flag('--fixture') });
  const vectors = list('--vectors');
  const threads = Math.min(Number(opt('--threads') ?? 6), benchmark.limits.scorerThreads, availableParallelism());
  const vk = opt('--vk');
  let last = 0;
  const started = Date.now();
  const r = await evaluateEntry(entry, benchmark, vectors, {
    sandbox: { limits: benchmark.limits.encoder }, threads,
    foreign: [...list('--other-tree').map((vector) => ({ vector, kind: 'other-tree' as const })), ...list('--other-set').map((vector) => ({ vector, kind: 'other-set' as const }))],
    defects: (opt('--defects') ?? '').split(',').filter(Boolean).map((f) => ({ name: f.split('/').pop()!, file: validateDefects(JSON.parse(readFileSync(resolve(f), 'utf8')), f) })),
    ...(vk ? { reference: { format: vectors[0]!.format, vkPath: resolve(vk) } } : {}),
    ...(opt('--full-runs') !== undefined ? { fullRuns: Number(opt('--full-runs')) } : {}),
    ...(opt('--stride') !== undefined ? { pushStride: Number(opt('--stride')) } : {}),
    onProgress: (gate, done, total) => { if (Date.now() - last > 10_000) { last = Date.now(); console.error(`  ${gate}: ${done} / ${total} cases`); } },
  });

  console.log(`entry ${entry.plan.id}: ${entry.plan.txs.length} transaction(s), ${entry.plan.funding.length} funding output(s), sandbox ${r.isolation}, ${threads} thread(s)`);
  for (const run of r.runs) console.log(`  run ${run.name}: ${run.result.txBytes.join(' + ')} B of transaction, total ${run.result.totalBytes} B, worst input ${run.result.worstInputOpCostPct}% of its op-cost budget, ${run.result.maxHashIterations} hash iterations at most`);
  for (const rep of r.reports) {
    const n = 'cases' in rep ? `, ${rep.cases} cases` : '';
    const t = 'timing' in rep ? `, ${(rep.timing.wallMs / 1000).toFixed(1)} s on ${rep.timing.threads} thread(s) (encoder ${(rep.timing.encodeMs / 1000).toFixed(0)} s, reference ${(rep.timing.referenceMs / 1000).toFixed(0)} s, VM ${(rep.timing.vmMs / 1000).toFixed(0)} s summed over threads)` : '';
    console.log(`G-${rep.gate}: ${rep.passed ? 'passed' : 'FAILED'}${n}${t}`);
    if ('byFamily' in rep) for (const [f, c] of Object.entries(rep.byFamily)) console.log(`    ${f.padEnd(34)} ${String(c.cases).padStart(6)} cases, ${c.rejected} rejected${c.accepted && f !== 'honest' ? `, ${c.accepted} ACCEPTED` : ''}${c.refused ? `, ${c.refused} refused` : ''}${c.sameBytes ? `, ${c.sameBytes} same bytes` : ''}${c.skipped ? `, ${c.skipped} not a tamper` : ''}`);
    if ('malleablePushes' in rep && rep.malleablePushes.length) console.log(`    malleable pushes: ${JSON.stringify(rep.malleablePushes)}`);
    if ('referenceChecked' in rep) console.log(`    reference verifier: ${rep.referenceChecked} tampers checked, none accepted`);
    if ('partialCheckTransactions' in rep && rep.partialCheckTransactions.length) console.log(`    partial-check transactions: ${JSON.stringify(rep.partialCheckTransactions)}`);
    for (const f of rep.findings.slice(0, 10)) console.log(`    finding: ${f.run ? `[${f.run}] ` : ''}${f.detail}`);
    const more = rep.findings.length - 10 + ('findingsOmitted' in rep ? rep.findingsOmitted : 0);
    if (more > 0) console.log(`    ... and ${more} more finding(s)`);
  }
  console.log(r.failure ? `first failed gate: ${r.failure.gate}` : `no gate failed. Largest run total: ${r.score} B (not a score: no fresh statements, no calculator)`);
  console.log(`wall time ${((Date.now() - started) / 1000).toFixed(1)} s`);
  const out = opt('--json');
  if (out) writeFileSync(resolve(out), JSON.stringify({ entry: entry.plan.id, threads, isolation: r.isolation, failure: r.failure?.gate ?? null, largestRunTotal: r.score, runs: r.runs, reports: r.reports }, null, 1) + '\n');
  return r.failure ? 1 : 0;
}

main().then((code) => process.exit(code), (e) => {
  if (e instanceof StarkFailure) {
    console.error(`${e.failClass} failure at ${e.gate}: ${e.message}`);
    process.exit(e.failClass === 'candidate' ? 1 : 2);
  }
  console.error(e);
  process.exit(2);
});
