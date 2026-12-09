// pnpm stark:fresh: show, and with a prover prove, the fresh statements of an entry (HARNESS-CHANGES
// task 9). The scorer (`stark:score`) calls `freshStatements` itself; this command is
// for looking at the seed and for filling the cache.
//
//   pnpm stark:fresh <entry-dir> [--list] [--count 16] [--salt <hex>] [--threads 6] [--cache <dir>]
//        [--prover <binary>] [--fixture]
//
//   --list     print the seed and the statements, prove nothing (needs no prover)
//   --salt     promotion run: bytes appended to the seed input (RULES §2.1)
//   --fixture  the entry is not under stark/submission/<board>/
// Exit code: 0 done, 1 the entry is at fault, 2 the harness or the prover is.
import { resolve } from 'node:path';
import { loadEntry } from './entry.js';
import { freshPlan, freshStatements } from './fresh.js';
import { openProver } from './prover.js';
import { loadReference } from './reference.js';
import { loadPublicSet } from './statements.js';
import { loadBenchmark, setInfo, StarkFailure } from './types.js';
import { ensureDeclaredSet } from './declared.js';

async function main(): Promise<number> {
  const args = process.argv.slice(2);
  const opt = (name: string): string | undefined => { const i = args.indexOf(name); return i >= 0 ? args[i + 1] : undefined; };
  const VALUE_FLAGS = ['--count', '--salt', '--threads', '--cache', '--prover'];
  const entryDir = args.find((a, i) => !a.startsWith('--') && !VALUE_FLAGS.includes(args[i - 1] ?? ''));
  if (!entryDir) { console.error('usage: pnpm stark:fresh <entry-dir> [--list] [--count 16] [--salt <hex>] [--threads 6] [--cache <dir>] [--prover <binary>] [--fixture]'); return 2; }
  const benchmark = loadBenchmark();
  const entry = loadEntry(resolve(entryDir), benchmark, { requireBoardDir: !args.includes('--fixture') });
  const base = { ...(opt('--count') !== undefined ? { count: Number(opt('--count')) } : {}), ...(opt('--salt') !== undefined ? { saltHex: opt('--salt')! } : {}) };
  const plan = freshPlan(entry, benchmark, base);
  console.log(`entry ${entry.plan.id}, set ${plan.set}, rules ${benchmark.rulesVersion}`);
  console.log(`fresh seed ${plan.seedHex}${base.saltHex ? ` (salt ${base.saltHex})` : ''}`);
  for (const s of plan.specs) console.log(`  ${String(s.index).padStart(3)}: note ${String(s.note).padStart(4)}, profile ${s.profile}, zk seed ${s.zkSeed}, ${s.outputs.length} output(s), ${s.outputs.reduce((n, o) => n + Number(o.valueSatoshis), 0)} sats`);
  if (args.includes('--list')) return 0;
  const prover = openProver(benchmark, { ...(opt('--prover') ? { bin: opt('--prover')! } : {}), threads: Number(opt('--threads') ?? 6) });
  const reg = setInfo(benchmark, plan.set);
  const cacheRoot = opt('--cache') ? { cacheRoot: resolve(opt('--cache')!) } : {};
  if (reg.declared) await ensureDeclaredSet(benchmark, plan.set, { prover: () => prover, log: console.log, ...cacheRoot });
  const reference = await loadReference({ format: reg.format, vkPath: loadPublicSet(benchmark, plan.set, undefined, cacheRoot).vkPath });
  const started = Date.now();
  const r = freshStatements(entry, benchmark, prover, { ...base, reference, ...(opt('--cache') ? { cache: resolve(opt('--cache')!) } : {}) });
  const sizes = r.vectors.map((v) => v.proofHex.length / 2);
  console.log(`${r.vectors.length} statements: ${r.proved} proved, ${r.cached} from the cache, ${((Date.now() - started) / 1000).toFixed(1)} s on ${prover.threads} thread(s); proofs ${Math.min(...sizes)} to ${Math.max(...sizes)} B; all accepted by the reference verifier`);
  console.log(`cache: ${r.files[0]?.replace(/\/[^/]+$/, '')}`);
  return 0;
}

main().then((code) => process.exit(code), (e) => {
  if (e instanceof StarkFailure) { console.error(`${e.failClass} failure at ${e.gate}: ${e.message}`); process.exit(e.failClass === 'candidate' ? 1 : 2); }
  console.error(e);
  process.exit(2);
});
