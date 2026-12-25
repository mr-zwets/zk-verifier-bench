# Harness work implied by RULES.md (2026-12-09)

Nothing here is built. Sizes of the work are estimates. Paths are relative to
`/home/mrzwets/BCH-projects/verifier.cash`. Code goes on `wip/` branches in worktrees under `work/`.

## A. How it fits the existing harness

Checked against `zk-verifier-bench/src/harness/types.ts`, `gates.ts`, `vm.ts`, `tamper.ts`,
`benchmark.ts`, `review-status.ts`, `export-json.ts` and `CONTRIBUTING.md`.

| existing piece | use |
|---|---|
| `ReviewStatus`, `REVIEW_STATUS`, `isRanked` | Reused as is. New: a board's record needs `reviewed`. |
| `vm.ts`: `createRealVm`, `createStandardVm`, `createLoosenedVm`, `consensusTxv5` and its VMs | Reused. They are the `bch-2026` and `txv5` regimes and the limit-free VM for rejections. |
| libauth patch + `define-cost.test.ts` | Reused. The bench's libauth already charges OP_DEFINE bodies. The pq-stark-batch graders add those bytes by hand; a port must not add them twice. |
| `EvalOutcome.hashDigestIterations`, `zeroPadBytes`, the P2SH20 check (`lockingEnvelope`) | Reused for the columns and the packaging rule. |
| score = lockings + unlockings + tx overhead (`runScore`) | Same idea. The STARK score is measured from real serialization and adds each funding output's value and length prefix (9 B each). |
| `Implementation`, `Scenario`, `Step`, `evaluatePair`, `withUnlockings`, `publicInputGate`, `layoutGate` | **Not reused.** They model supplied unlockings in synthetic transaction contexts. A STARK entry is a plan plus an encoder, run on real chained transactions. It gets its own module, `src/stark/`. |
| `REGISTRY` in `benchmark.ts` | Not extended. STARK entries are discovered from `stark/submission/`. |
| `results.json` (`SCHEMA_VERSION` 1) | Gains an optional top-level `stark` section. Groth16 rows are unchanged. |
| `CONTRIBUTING.md` | Gains a pointer to `stark/RULES.md`. Its "no single schema" note stays true for Groth16 only. |

New trust boundary: today the harness executes no entry code. The scorer executes `encode.mjs` (and
an open-system prover). Task 5 covers this and needs real review.

## B. Vector-file schema (`stark-vector-v1`)

```
stark/statements/private-spend/
  SPEC.md                 AIR-SPEC §3 + FORMAT.md + T0 definition, with source commits
  tree.json               T0: seed, note count, ROOT lanes
  vk/<set>.json           per set: {schema, set, shape, dag, preprocessedCommitment, calc}
  vectors/<set>/<nn>.json one statement + proof (below)
  MANIFEST.sha256         SHA-256 of every file above
```

```
{ "schema": "stark-vector-v1",
  "statement": "private-spend/M1",
  "set": "Z128+cap=5",
  "index": 0,
  "format": "p3b-v1",
  "prover": { "crate": "pq-stark-batch-prover", "rev": "<git>", "plonky3": "0d803737…" },
  "gen": { "tree": 0, "note": 17, "zkSeed": 400, "profile": 0, "seedHex": "<32 B>" },
  "publicValues": ["<decimal>", … 12],            // ROOT[4], NF[4], CTX[4]
  "outputs": [ { "lockingBytecode": "<hex>", "valueSatoshis": "<decimal>",
                 "token"?: { "category", "capability", "commitment", "amount" } } ],
  "ctx": "<64 hex>",                               // SHA-256 of the outputs' serialization
  "proofHex": "<hex>",
  "proofSha256": "<hex>",
  "sections": [ { "name": "fri[0].siblings", "at": 68494, "len": 8866,
                  "unit": "lane" | "ext" | "digest" | "pow" | "count" | "bytes" } ] }
```

- It is the prover's vector JSON minus `dag`, `transcript_hash_inputs` and `tampered`, plus `outputs`,
  `ctx`, `gen` and a `unit` per section. `shape` and `dag` move to `vk/<set>.json`.
- `unit` tells the tamper generator how to change a value: a lane is replaced by another residue
  mod p, a digest gets one bit flipped, a PoW witness is incremented.
- Fresh and promotion statements use the same schema. They are written to a cache, not committed.

## C. Scorer command

```
pnpm stark:score <entry-dir> [--fast] [--fresh <n>] [--salt <hex>] [--threads <n ≤ 8>] [--out <dir>]
```

| flag | effect |
|---|---|
| none | 24 public + 16 fresh runs, all gates, writes `score.json` or `fail.json` into the entry directory |
| `--fast` | public set only, section-level tampers only, no prover, prints the result, writes nothing |
| `--fresh n --salt hex` | promotion run: n more statements, seed extended with the salt |

Exit codes: 0 all gates passed; 1 candidate failure; 2 infrastructure failure.

```
score.json
{ "schema": "stark-score-v1", "id", "board", "set",
  "score": <bytes>, "transactions", "inputs",
  "worstInputOpCostPct", "maxHashIterations", "deadWeightBytes", "malleableBytes",
  "sizeConstant": <bool>,
  "runs": [ { "vector", "totalBytes", "txBytes": [..], "fundingBytes",
              "inputs": [ { "tx", "index", "unlocking", "opCost", "budget", "hashIterations" } ] } ],
  "gates": { "accept": {..}, "chain": {..}, "reject": { "cases", "byFamily", "defectiveProofs",
                                                         "defectiveProofInputs": [ { "statement", "kind", "rejectedBy", "rejectingInputs": [ { "tx", "input" } ] } ] }, "standard": {..}, "opcost": {..}, "security": {..} },
  "partialCheckTransactions": [..],
  "calc": { "version", "lambdaIop", "lambda", "strictDigest", "bindingRound", "restsOn", "preprint", "quantum", "zk" },
  "fresh": { "seed", "count" },
  "versions": { "rules", "harnessCommit", "vectorManifest", "libauth", "node", "prover" } }

fail.json
{ "schema": "stark-fail-v1", "id", "class": "candidate" | "infrastructure", "gate", "detail", "versions" }
```

## D. Ordered tasks

Each task lists what must be true to call it done.

**1. Prover: benchmark tree T0** (`groth16_cashscript/research/pq-stark-batch/prover`, not verifier code)
- Add a witness source that builds one tree with 1,024 notes from a published seed, and a second
  tree T1 for the "proof for another tree" rejection.
- Done when: all notes of T0 give the same ROOT; `verify_batch` accepts proofs for at least 3 notes;
  the existing `m1@LEAF@WSEED` cases still give byte-identical vectors.

**2. Prover: determinism and packaging**
- Done when: the same inputs give byte-identical proofs with 1 and 8 threads (if not, document the
  cause and pin the thread count); the build works offline from vendored crates; the binary's SHA-256
  is recorded; prove time and peak memory are measured for every registered set.

**3. Statement package and vectors** (`zk-verifier-bench/stark/statements/private-spend/`)
- Write `SPEC.md`, `tree.json`, `vk/<set>.json`, the 24 public vectors per set and `MANIFEST.sha256`.
  Add `pnpm stark:vectors` to regenerate them.
- Done when: regeneration reproduces the manifest; every vector validates against section B; each of
  the four output profiles appears 6 times; sets Z128 cap 0, 3, 5 and 7 are present.

**4. `benchmark.json` and types** (`stark/benchmark.json`, `src/stark/types.ts`)
- Boards, regimes with limits, floors, the set registry, counts (24 / 16 / 100), limits (64 files,
  8 MB, 8 threads, 16 GB, 60 min), PoW cap 28, rules version.
- Done when: `pnpm typecheck` passes and a schema test rejects an unknown board or set.

**5. Entry loader and encoder sandbox** (`src/stark/entry.ts`, `src/stark/sandbox.ts`)
- Validate the directory (file count, size, no symlinks, hashes of `code/*.hex` against `plan.json`).
  Run `encode.mjs` in a separate process with no network, no child processes, read access to the
  entry directory only, and time and memory limits.
- Done when: fixtures that open a socket, read outside the directory, spawn a process, or return
  different output on a second call each fail as `candidate`; a crash of the sandbox itself is
  `infrastructure`.

**6. Plan runner** (`src/stark/run.ts`)
- Build funding outputs, then real transactions with real txids. Evaluate every input on the
  standard and consensus VM of the regime, verify each whole transaction, measure bytes, op-cost and
  hash iterations. Check that every output locking wraps a declared code item.
- Done when: a port of layout a′ (1 transaction) on the three committed S7 vectors gives 12 inputs,
  98,690 B of transaction, and per-input op-cost equal to the "BCHN-adj." figures in `grade-a.json`,
  with no hand-added OP_DEFINE bytes.

**7. Gates G-accept, G-chain, G-standard, G-opcost** (`src/stark/gates.ts`)
- Done when: each gate has at least one invalid fixture that fails at that gate and at no earlier
  one: an input over 10,000 B, a transaction over 100,000 B, a P2SH20 locking, a fee under 1 sat/B,
  an input over its op-cost budget, a plan with a removable input, a plan whose second transaction
  does not depend on the first.

**8. Tamper generator, G-reject** (`src/stark/tamper.ts`)
- Proof-level mutations from `sections` and `unit`; statement-level cases; transaction-level cases;
  the encoder rule; the malleable-push rule. Rejections are judged on the limit-free consensus VM.
  Work is spread over worker threads.
- Done when: every generated proof-level tamper is also rejected by the JS reference verifier
  (`pq-stark-batch/verifier/verify-batch.mjs`); fixtures fail for an encoder that refuses a
  shape-valid proof, an encoder that ignores a field, and an undeclared unchecked push; the run time
  of the full sweep on the baseline is measured (estimate: about 0.15 s per case on one core, from
  the S7 sweep).

**9. Fresh statements** (`src/stark/fresh.ts`)
- Seed derivation as in RULES §2.1, statement derivation from the seed, prover invocation, cache.
- Done when: the same entry gives the same 16 statements on two machines; changing one code byte
  changes all of them; `--salt` changes all of them.

**10. Calculator** (`stark/calc/stark_bits.py`)
- Package `params8.py --asbuilt` and its imports so that it reads `vk/<set>.json`. Add the
  open-system input path, the PoW cap, the digest floors and the three shown columns (strict digest,
  preprint sensitivity, quantum).
- Done when: it reproduces 128.06 / 128 / 127.21 for M1 Z128 cap 0 and cap 5; cap 3 and cap 7 are
  computed; a 160-bit digest and a 29-bit PoW site are refused; the output carries the calculator
  version and the "rests on" text.

**11. Scorer CLI** (`src/stark/score.ts`, `package.json` script `stark:score`)
- Section C.
- Done when: it writes `score.json` only on a full pass; `--fast` writes nothing; exit codes match;
  the run respects the thread and time limits; all task 5, 7 and 8 fixtures run in
  `pnpm test:stark` and fail at their intended gate.

**12. Baseline entry** (`groth16_cashscript` exporter, entry under `stark/submission/`)
- Export layout a′ (1 transaction, Z128 cap 5, ROOT of T0) as an entry with `encode.mjs`,
  `claims.json` and `ARGUMENT.md` pointing at SOUNDNESS-T8.
- Done when: `pnpm stark:score` passes, or every failing gate is reported with its cause. Expected
  score about 100,214 B plus the largest output profile (estimate). Open risks, not measured: the
  bit-flip sweep, the token-output profile, the 1,310 B margin.

**13. Export and statuses** (`src/harness/export-json.ts`, `review-status.ts`)
- Add the `stark` section: boards, entries from `score.json`, status, record per board (best
  `reviewed` row), unranked reference rows. Open-system rows are unranked until reviewed.
- Done when: a Groth16-only export is byte-identical to today's apart from the new key; an
  unreviewed row that is smaller than the reviewed one does not become the record.
- Added later: `candidate` per row (RULES §8), `nodeCheck` per row from `node-check.json`, and
  `stark/declared-sets.json` so that a row of a declared set can be exported without its vectors.

**14. Site** (`zk-verifier-competition/src/routes/stark-leaderboard.tsx`)
- Render boards from `results.json`; drop the five hard-coded rows; show the columns of RULES §9 and
  the scope note. Wait for the uncommitted work in that checkout to land first.
- Done when: the page builds from data alone and shows only boards with entries.

**15. BCHN agreement** (`zk-verifier-bench/research/node-check`, new `pnpm stark:node-check`)
- Replay an entry's public runs on stock BCHN in policy mode and by block connect. Compare verdicts,
  bytes and op-cost with `score.json`.
- Done when: the baseline agrees exactly. A plan that bakes a token category is run from a rebuild for
  the rig's category, supplied by the entrant with identical lengths.

**16. Triage and docs** (CI config, `stark/AGENTS.md`, `CONTRIBUTING.md`)
- CI: path check (own entry directory only), scorer in the sandbox, failure label and close, the
  per-account PR limit. `AGENTS.md`: the edit–score loop for an agent, in one page.
- Done when: a PR that edits a harness file or another entry is refused before any entry code runs.
- Built: `pnpm stark:triage` (`src/stark/triage.ts`) and the manual flow in `src/stark/README.md`.
  Triage is hosted since 2026-12-25
  (`DEVIATIONS.md` §27). Not built: hosted scoring, the failure label and close, the per-account PR limit
  (`DEVIATIONS.md` §23).

**17. Later: general-program** — only after the maintainer approves G1. Then repeat tasks 1–3, 10
and 12 for it.

**18. Defective proofs** (added 2026-12-09 after the review of `DEVIATIONS.md` §21; not in the first list)
- Prover: a `defects` command that makes, for a true statement, proofs with one deviation each (a
  changed trace cell, a PoW witness that is not ground, a wrong folding or batching challenge on the
  prover's side). Harness: such a file for public statement 0 of every set and for the first fresh
  statement of every scoring run; a G-reject family per kind; a fixture that accepts one.
- Done when: Plonky3's verifier and the reference verifier reject every such proof for the reason
  named; both entries reject them; a fixture that lists one as known fails G-reject on it and on
  nothing else. Built (`DEVIATIONS.md` §24). Not built: a case for a range check, for ζ in the trace
  domain, or for one constraint among many.

Order: 1–4 first (they fix the data), then 5–11 (the scorer), then 12 (the first real test of the
rules), then 13–16. Tasks 1–3 and 5–8 can run in parallel.
