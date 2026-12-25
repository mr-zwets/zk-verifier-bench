// RULES §6, DEVIATIONS §26: which inputs reject each defective proof, for the three entries.
//
// A defective proof is a proof of a true statement that the pinned prover made with one deviation, so
// one check rejects it. The scorer records every input that evaluates false (`score.json`
// `gates.reject.defectiveProofInputs`). This test pins that record to the owner tables of the
// entries (bch-zk-verifiers SOUNDNESS-T8 §7 and addendum 1 §9): each case is rejected by the inputs
// that hold its check and by no other input. An encoder that judges the proof and writes another
// witness shows up here as inputs that reject without holding the check (DEVIATIONS §25.2).
//
// The baseline's defective proofs are in the statement package. The candidates' sets are declared ones:
// their vectors are in this machine's cache after `pnpm stark:vectors --declared` or one scoring run, and
// a test is skipped without them.
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { loadEntry } from './entry.js';
import { evaluateEntry } from './pipeline.js';
import { cacheDir } from './prover.js';
import { declaredSetDir, loadPublicSet } from './statements.js';
import type { ScoreJson } from './score.js';
import type { RejectReport } from './tamper.js';
import { loadBenchmark } from './types.js';

const b = loadBenchmark();
const sandbox = { limits: b.limits.encoder };
const ENTRY = (id: string) => fileURLToPath(new URL(`../../stark/submission/private-spend.fixed-proof.bch-2026.128/${id}`, import.meta.url));

/** The inputs of a one-transaction plan: layout a′ (HEAD, 2 CODE, FIN, QRY...) or mfin nc=1 (HEAD+FIN, CODE, QRY...). */
const roles = (inputs: number, mfin = false) =>
  mfin
    ? { head: [0], transcript: [0, 1], query: Array.from({ length: inputs - 2 }, (_, i) => 2 + i) }
    : { head: [0], transcript: [0, 1, 2, 3], query: Array.from({ length: inputs - 4 }, (_, i) => 4 + i) };
/** kind -> the inputs that hold the check (the owner table) */
const owners = (inputs: number, mfin = false): Record<string, number[]> => {
  const r = roles(inputs, mfin);
  return {
    'witness#0': r.head, 'witness#1': r.head, 'witness#2': r.head,   // the constraint check at ζ: HEAD combines the partial sums
    'pow-batch': r.transcript, 'pow-commit': r.transcript, 'pow-query': r.transcript,   // inputs that replay the transcript
    fold: r.query, deep: r.query,   // every query input folds its own queries down to the final polynomial
  };
};

async function rejecting(id: string): Promise<Record<string, number[]>> {
  const entry = loadEntry(ENTRY(id), b);
  const set = entry.plan.set!;
  const pub = loadPublicSet(b, set);
  assert.ok(pub.defects, 'the set has defective proofs of public statement 0');
  const r = await evaluateEntry(entry, b, [pub.vectors[0]!], {
    sandbox, threads: 4, fullRuns: 0, reference: { format: 'p3b-v1', vkPath: pub.vkPath },
    foreign: [], defects: [{ name: 'public/00', file: pub.defects }],
  });
  assert.equal(r.failure, null, JSON.stringify(r.failure?.findings.slice(0, 2)));
  const rep = r.reports.find((x) => x.gate === 'reject') as RejectReport;
  assert.equal(rep.defectiveProofInputs.length, rep.defectiveProofs);
  for (const d of rep.defectiveProofInputs) assert.deepEqual([d.statement, d.rejectingInputs.every((i) => i.tx === 0)], ['public/00', true]);
  return Object.fromEntries(rep.defectiveProofInputs.map((d) => [d.kind, d.rejectingInputs.map((i) => i.input)]));
}

test('the baseline: each defective proof is rejected by the inputs that hold its check, and by no other', async () => {
  assert.deepEqual(await rejecting('layout-a-1tx-cap5'), owners(12));
});

const CANDIDATES = [['b28-p1-1tx-cap5', 10, false], ['d28-p2-1tx-cap5', 8, true]] as const;
for (const [id, inputs, mfin] of CANDIDATES) {
  const set = loadEntry(ENTRY(id), b).plan.set!;
  const skip = existsSync(join(declaredSetDir(cacheDir(), b.prover.srcSha256, set), 'MANIFEST.sha256')) ? false : `the declared set ${set} is not in the cache (pnpm stark:vectors --declared)`;
  test(`${id}: each defective proof is rejected by the inputs that hold its check, and by no other`, { skip }, async () => {
    assert.deepEqual(await rejecting(id), owners(inputs, mfin));
  });
}

// The committed result files: the same table for public statement 0 and for the first fresh statement,
// whose defective proofs are made in a full scoring run only.
for (const [id, inputs, mfin] of [['layout-a-1tx-cap5', 12, false], ...CANDIDATES] as const) {
  test(`${id}: score.json names, for each of its 16 defective proofs, the owner's inputs and no other`, () => {
    const score = JSON.parse(readFileSync(join(ENTRY(id), 'score.json'), 'utf8')) as ScoreJson;
    const rows = score.gates.reject.defectiveProofInputs;
    assert.equal(rows.length, score.gates.reject.defectiveProofs);
    assert.deepEqual(rows.map((d) => d.statement + ' ' + d.kind), ['public/00', 'fresh/000'].flatMap((s) => Object.keys(owners(inputs, mfin)).map((k) => s + ' ' + k)));
    for (const d of rows) assert.deepEqual(d.rejectingInputs, owners(inputs, mfin)[d.kind]!.map((input) => ({ tx: 0, input })), `${d.statement} ${d.kind}`);
  });
}
