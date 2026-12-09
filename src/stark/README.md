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
| `fixtures/sandbox/` | 5 | encoders that break one sandbox rule each |
| `fixtures/layout-a/` | 6 | temporary port of layout a′ with the three S7 vectors |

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

Not built yet: the gates (task 7), the tamper generator (8), fresh statements (9), the calculator
(10) and the `stark:score` command (11).
