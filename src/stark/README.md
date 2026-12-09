# src/stark: the STARK leaderboard harness

Rules: `stark/RULES.md`. Task list: `stark/HARNESS-CHANGES.md`. Gaps and deviations:
`stark/DEVIATIONS.md`. Tests: `pnpm test:stark`. The Groth16 harness (`src/harness`) is separate;
this module only imports its VM constructors (`src/harness/vm.ts`).

| file | task | content |
|---|---|---|
| `types.ts` | 4 | types, `stark/benchmark.json` loader and schema checks, boards and sets, failure classes |
| `entry.ts` | 5 | `loadEntry`: reads and checks an entry directory, runs none of its code |
| `sandbox.ts`, `sandbox-child.mjs` | 5 | `runEncoder`, `encodeChecked`: run `encode.mjs` in a sandbox process |
| `vectors.ts` | (3) | `stark-vector-v1` reader, CTX serialization of the statement outputs |
| `run.ts` | 6 | `buildRun`, `evaluateRun`: funding outputs, chained transactions, both VMs, bytes and op-cost |
| `gates.ts` | 7 | G-accept, G-standard, G-opcost (per run) and G-chain (dropped, added, swapped inputs, mixing) |
| `tamper.ts`, `tamper-worker.ts` | 8 | the tamper generator, the worker pool, G-reject |
| `reference.ts`, `reference/p3b-v1/` | 8 | the pinned JS reference verifier: every proof-level tamper must be rejected by it |
| `pipeline.ts` | 7, 8 | `evaluateEntry`: one entry through all gates built so far, stops at the first that fails |
| `sweep.ts` | 8 | `pnpm stark:sweep`: runs `evaluateEntry` on named vectors and prints counts and times |
| `fixtures/sandbox/` | 5 | encoders that break one sandbox rule each |
| `fixtures/layout-a/` | 6 | temporary port of layout a′: three S7 vectors, five more statements for the tree of vector 0, the set's verifying-key data |
| `fixtures/gates/` | 7, 8 | sixteen small entries, each failing at one gate (`EXPECTED.json`) |

One run, as the tests do it:

```ts
const benchmark = loadBenchmark();
const entry = loadEntry(dir, benchmark);
const vector = loadVector(file);
const run = await encodeChecked(entry.dir, [{ proofHex: vector.proofHex, publicValues: vector.publicValues, outputs: vector.outputs }], { limits: benchmark.limits.encoder });
const [encoded] = expectEncodings(run.outcomes);
const { built, result } = runPlan(entry, benchmark, vector.outputs, encoded);
// result.accepted, result.totalBytes, result.txs[k].inputs[i].opCost, ...
```

All gates built so far, as the tests and `pnpm stark:sweep` do it:

```ts
const r = await evaluateEntry(entry, benchmark, vectors, {
  sandbox: { limits: benchmark.limits.encoder }, threads: 6,
  foreign: [{ vector: otherTree, kind: 'other-tree' }, { vector: otherSet, kind: 'other-set' }],
  reference: { format: 'p3b-v1', vkPath },
});
// r.failure: the first failed gate (accept, standard, opcost, chain, reject) or null
// r.reports: per gate, findings; for chain and reject also cases per family, partial-check
//            transactions, malleable pushes, time
```

```sh
V=src/stark/fixtures/layout-a/vectors
pnpm stark:sweep src/stark/fixtures/layout-a/entries/layout-a-s7-0-1tx --fixture \
  --vectors $V/m1-s7-0-Z128_cap5.json,$V/m1-x0-seed2-Z128_cap5.json,$V/m1-x0-p1-Z128_cap5.json,$V/m1-x0-p2-Z128_cap5.json \
  --other-tree $V/m1-s7-1-Z128_cap5.json,$V/m1-s7-2-Z128_cap5.json --other-set $V/m1-x0-cap0-Z128_cap0.json \
  --vk 'src/stark/fixtures/layout-a/vk/Z128+cap=5.json' --threads 6
```

That is the full sweep on the baseline fixture: about 3 minutes on 6 threads (figures in
`stark/DEVIATIONS.md` §8). `--full-runs 0` is the light sweep: a few seconds.

How a tamper is judged: on the limit-free consensus VM, input by input, transaction by transaction.
One false input rejects it. A tamper is accepted only after every input of every changed transaction
evaluated true. No case is built to be accepted: each is a fixed, blind edit of an honest run.

Not built yet: fresh statements (task 9), the calculator (10) and the `stark:score` command (11).
`pipeline.ts` is what the scorer wraps. Until the fresh statements exist, an entry with baked proofs
passes every gate here (`fixtures/gates/baked-ok`).
