// The node check on the baseline entry against a real BCHN node (HARNESS-CHANGES task 15): one public
// run and one tamper case per family. About 20 seconds. It needs the stock BCHN binary (BCHN_BIN, or
// the default directory of bchn.ts) and is skipped without it, so it is not part of `pnpm test:stark`:
//
//   pnpm test:stark:full
//
// The token twin (output profile 3) needs the pinned prover as well and is tested only when the prover
// is there. The node is started fresh and stopped by the run itself.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { DEFAULT_BCHN_BIN } from '../bchn.js';
import { nodeCheck } from '../node-check.js';
import { cacheDir, defaultProverPath } from '../prover.js';

const BASELINE = fileURLToPath(new URL('../../../stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5', import.meta.url));
const bitcoind = join(process.env.BCHN_BIN || DEFAULT_BCHN_BIN, 'bitcoind');
const skip = existsSync(bitcoind) ? false : `no BCHN binary at ${bitcoind} (set BCHN_BIN)`;
const proverBin = process.env.STARK_PROVER ?? defaultProverPath();
const nodesLeft = () => { const d = join(cacheDir(), 'node-check', 'nodes'); return existsSync(d) ? readdirSync(d) : []; };
const running = () => spawnSync('pgrep', ['-f', join(cacheDir(), 'node-check', 'nodes')], { encoding: 'utf8' }).stdout.trim();

test('pnpm stark:node-check on the baseline: one exact run and a tamper per family, the node agrees and is stopped', { skip, timeout: 300_000 }, async () => {
  const before = nodesLeft();
  const o = await nodeCheck({ entryDir: BASELINE, runs: ['public/00'], perFamily: 1, reps: 1, log: (line) => console.error(line) });
  assert.equal(o.exitCode, 0, o.failure ?? o.result?.disagreements.join('; '));
  const r = o.result!;
  assert.equal(o.written, null, 'a filtered run writes no result file');
  assert.equal(r.agreement, 'agrees on what was replayed');
  assert.deepEqual(r.disagreements, []);
  assert.match(r.node.version, /^Bitcoin Cash Node/);
  // the node applies the standardness rules, with the limit G-standard uses
  assert.deepEqual(r.node.bareLockingProbe.map((p) => [p.bytes, p.allowed]), [[201, true], [202, false]]);
  assert.equal(r.node.minRelayFeeSatsPerKb, 1000);

  assert.equal(r.honest.replayed, 1);
  const h = r.honest.runs[0]!;
  assert.deepEqual([h.vector, h.kind, h.txBytes, h.bytesEqualScore, h.figuresEqualScore], ['public/00', 'exact', 98_690, true, true]);
  assert.deepEqual(h.libauth.standard && h.libauth.consensus, true);
  assert.deepEqual(h.node, { fundingAllowed: true, testmempoolaccept: true, broadcast: true, mempoolBytes: 98_690, minedByNode: true, blockConnect: true, reasons: [] });
  assert.equal(o.verifyMs.length, 1);

  // every case that was sent is refused both ways; most by a failed script
  const j = r.rejections;
  assert.ok(j.cases >= 30, `${j.cases} cases`);
  assert.equal(j.policyRefused, j.cases);
  assert.equal(j.blockRefused, j.cases);
  assert.ok(j.blockByScript >= j.cases - 2, `${j.blockByScript} of ${j.cases} by script`);
  for (const family of ['proof:final_poly', 'proof:pow.query', 'statement:nf-changed', 'statement:other-tree', 'tx:verdict-outputs', 'tx:push-bit-flip', 'chain:drop-input', 'chain:foreign-coin']) assert.ok(j.byFamily[family], family);

  // the node is gone and its directory with it
  assert.deepEqual(nodesLeft(), before);
  assert.equal(running(), '');
});

test('pnpm stark:node-check on the baseline: a token statement runs as its twin with the rig\'s category', { skip: skip || (existsSync(proverBin) ? false : `no prover at ${proverBin} (set STARK_PROVER)`), timeout: 300_000 }, async () => {
  const o = await nodeCheck({ entryDir: BASELINE, runs: ['public/03'], perFamily: 0, reps: 1, proverBin });
  assert.equal(o.exitCode, 0, o.failure ?? o.result?.disagreements.join('; '));
  const h = o.result!.honest.runs[0]!;
  // the size of the score run, 98,770 B, on another proof: op-cost is not compared with score.json
  assert.deepEqual([h.vector, h.kind, h.txBytes, h.bytesEqualScore, h.figuresEqualScore], ['public/03', 'token-twin', 98_770, true, null]);
  assert.deepEqual(h.node, { fundingAllowed: true, testmempoolaccept: true, broadcast: true, mempoolBytes: 98_770, minedByNode: true, blockConnect: true, reasons: [] });
  assert.equal(running(), '');
});
