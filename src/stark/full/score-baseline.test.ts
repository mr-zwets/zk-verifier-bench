// The full scoring run on the baseline entry (HARNESS-CHANGES tasks 11 and 12): 24 public and 16
// fresh statements, the full tamper sweep on two runs. About 5 minutes on 6 threads, so it is not part
// of `pnpm test:stark`:
//
//   STARK_PROVER=/abs/pq-stark-batch-prover pnpm test:stark:full
//
// It needs the pinned prover (skipped without it). It writes into a scratch directory and compares
// with the committed score.json: the file holds nothing that changes from run to run, so only the
// harness commit may differ.
import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { after, test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { defaultProverPath } from '../prover.js';
import { scoreEntry, type ScoreJson } from '../score.js';
import { loadBenchmark } from '../types.js';

const b = loadBenchmark();
const BASELINE = fileURLToPath(new URL('../../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const proverBin = process.env.STARK_PROVER ?? defaultProverPath();
const skip = existsSync(proverBin) ? false : `no prover at ${proverBin} (set STARK_PROVER)`;
const tmp = mkdtempSync(join(tmpdir(), 'stark-score-full-'));
after(() => rmSync(tmp, { recursive: true, force: true }));

test('pnpm stark:score on the baseline entry: every gate passes, score.json is the committed one', { skip, timeout: b.limits.scorerMinutes * 60_000 }, async () => {
  const threads = Math.min(Number(process.env.STARK_TEST_THREADS ?? 6), b.limits.scorerThreads);
  const o = await scoreEntry({ entryDir: BASELINE, threads, outDir: tmp, log: (line) => console.error(line) });
  assert.equal(o.exitCode, 0, o.fail?.detail);
  assert.deepEqual(readdirSync(tmp), ['score.json']);
  const s = JSON.parse(readFileSync(join(tmp, 'score.json'), 'utf8')) as ScoreJson;
  assert.deepEqual(s, o.score);

  assert.equal(s.score, 100_340);
  assert.deepEqual([s.transactions, s.inputs, s.sizeConstant, s.malleableBytes], [1, 12, true, 0]);
  assert.deepEqual(s.statements, { public: 24, fresh: 16, promotion: 0 });
  assert.equal(s.runs.length, 40);
  // the full sweep goes to one public and one fresh statement
  assert.deepEqual(s.gates.reject.fullRuns, ['public/00', 'fresh/000']);
  for (const [family, c] of Object.entries({ ...s.gates.chain.byFamily, ...s.gates.reject.byFamily })) {
    if (family === 'honest') assert.equal(c.accepted, c.cases);
    else assert.equal(c.rejected + c.skipped, c.cases, `${family}: ${JSON.stringify(c)}`);
  }
  assert.ok(s.worstInputOpCostPct < 100);
  // eight defective proofs of public statement 0 and eight of the first fresh statement (RULES §6)
  assert.equal(s.gates.reject.defectiveProofs, 16);
  assert.deepEqual(Object.entries(s.gates.reject.byFamily).filter(([f]) => f.startsWith('proof:defect-')).map(([f, c]) => [f, c.cases, c.rejected]),
    [['proof:defect-deep', 2, 2], ['proof:defect-fold', 2, 2], ['proof:defect-pow-batch', 2, 2], ['proof:defect-pow-commit', 2, 2], ['proof:defect-pow-query', 2, 2], ['proof:defect-witness', 6, 6]]);

  const committed = JSON.parse(readFileSync(join(BASELINE, 'score.json'), 'utf8')) as ScoreJson;
  const sameButCommit = (x: ScoreJson) => ({ ...x, versions: { ...x.versions, harnessCommit: '' } });
  assert.deepEqual(sameButCommit(s), sameButCommit(committed));
});
