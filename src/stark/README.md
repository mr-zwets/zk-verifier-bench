# src/stark: the STARK leaderboard harness

Rules: `stark/RULES.md`. Task list: `stark/HARNESS-CHANGES.md`. Gaps and deviations:
`stark/DEVIATIONS.md`. For someone who wants to enter: `stark/AGENTS.md`. Tests: `pnpm test:stark`
(about a minute), and `pnpm test:stark:full` (the full scoring run on the baseline, needs the prover,
about 5 minutes).

```sh
pnpm stark:score --fast stark/submission/<board>/<id>     # public set, light tampers, no prover, writes nothing
STARK_PROVER=/abs/pq-stark-batch-prover pnpm stark:score stark/submission/<board>/<id>   # writes score.json or fail.json
pnpm stark:export                                         # maintainer: the stark section of results.json
pnpm stark:vectors [--check]                              # maintainer: the statement package, from the pinned prover
pnpm stark:vectors --declared '<set>' --record            # maintainer: a declared set in the cache, its manifest in stark/declared-sets.json
pnpm stark:node-check stark/submission/<board>/<id>       # a scored entry on a stock BCHN node; writes node-check.json
pnpm stark:triage <base-ref> [--head <ref>]               # does a change touch one entry directory and nothing else?
```

The Groth16 harness (`src/harness`) is separate; this module only imports its VM constructors
(`src/harness/vm.ts`).

## A pull request with an entry (maintainer)

Nothing of a pull request runs before triage has passed, and triage itself runs from the base.

```sh
# in a clean checkout of main, in a disposable VM
git fetch origin pull/<n>/head:pr-<n>                 # objects only; no checkout, no hook, no install
pnpm stark:triage origin/main --head pr-<n>           # exit 0, or stop here and close the PR
git restore --source pr-<n> -- stark/submission/<board>/<id>   # the entry directory and nothing else
pnpm stark:score stark/submission/<board>/<id>        # strict sandbox (bwrap); writes score.json or fail.json
pnpm stark:node-check stark/submission/<board>/<id>   # optional here, needed for review
# if the entry is listed in stark/authorship.json: its claims.json now names the models, so delete that line
pnpm stark:export                                     # after the merge
```

- Do not check the PR branch out and do not run `pnpm install` on it: its `package.json` and its copy
  of `triage.ts` are the PR's. Triage reads the PR from git objects (`diff-tree`, `ls-tree`,
  and `cat-file` for `claims.json`).
- `--own-entry` lets a change to an existing entry pass. Give it only after checking that the PR's
  author is the entrant of that entry. Triage cannot know who wrote a commit.
- `--json` prints the report (`stark-triage-v1`). Exit codes: 0 pass, 1 refused, 2 could not run.
- Not checked by any machine: the limit of 3 open PRs per account per board, and that a failed PR is
  closed. The hosted job does the triage step only (RULES §9). It lets a change to an existing
  entry pass when a maintainer sets the label `own-entry`.

| file | task | content |
|---|---|---|
| `types.ts` | 4 | types, `stark/benchmark.json` loader and schema checks, boards and sets, failure classes |
| `entry.ts` | 5 | `loadEntry`: reads and checks an entry directory, runs none of its code |
| `sandbox.ts`, `sandbox-child.mjs` | 5 | `runEncoder`, `encodeChecked`: run `encode.mjs` in a sandbox process |
| `vectors.ts` | (3), 18 | `stark-vector-v1` reader, CTX serialization of the statement outputs; `stark-defects-v1` reader (defective proofs of a true statement) |
| `statements.ts` | 3, 9 | statements from a seed, the fresh seed, the strict vector reader, the statement package and its manifest (`loadPublicSet`) |
| `prover.ts` | 3, 9, 18 | finds the pinned prover binary, checks its source hash, runs `stmt`, `tree`, `vk`, `defects` |
| `vectors-gen.ts` | 3, 18 | `pnpm stark:vectors`: write, regenerate or check `stark/statements/private-spend/`; `--declared <set>` makes a declared set's files, `--record` writes its manifest hash into `stark/declared-sets.json`; makes and checks the defects file of a statement |
| `declared.ts` | RULES §2.3 | `ensureDeclaredSet`: vk, calculator, the 24 + 1 public proofs and the defective proofs of statement 0 of a declared parameter set, made once by the pinned prover into `<cache>/sets/` |
| `fresh.ts`, `fresh-cli.ts` | 9, 18 | `freshStatements`: the 16 statements that depend on the entry's code, proved and cached; `freshDefects`: the defective proofs of the first of them; `pnpm stark:fresh` |
| `calc.ts` | 10 | runs `stark/calc/stark_bits.py` and returns the calculator columns of `score.json` |
| `run.ts` | 6 | `buildRun`, `evaluateRun`: funding outputs, chained transactions, both VMs, bytes and op-cost |
| `gates.ts` | 7 | G-accept, G-standard, G-opcost (per run) and G-chain (dropped, added, swapped inputs, a foreign coin, mixing) |
| `tamper.ts`, `tamper-worker.ts` | 8, 18 | the tamper generator (blind edits, and the defective proofs as one family per kind), the worker pool, G-reject |
| `reference.ts`, `reference/p3b-v1/` | 8 | the pinned JS reference verifier: every proof-level tamper must be rejected by it |
| `pipeline.ts` | 7, 8 | `evaluateEntry`: one entry through G-accept to G-reject, stops at the first gate that fails |
| `score.ts` | 11 | `pnpm stark:score`, `scoreEntry`: public and fresh statements, the pipeline, G-security, `score.json` or `fail.json`, exit codes 0 / 1 / 2 |
| `export.ts` | 13 | `pnpm stark:export [outfile] [--check]`: the `stark` section of `results.json` from every `score.json`, the status table (`harness/review-status.ts`) and `stark/references.json`. Changes no other key |
| `bchn.ts` | 15 | a local BCHN regtest node for the node check: finds the stock binary (`BCHN_BIN`, never downloaded or built), starts a fresh node with default relay policy, builds blocks, funds coins from one rig key, stops the node |
| `node-check.ts` | 15 | `pnpm stark:node-check`, `nodeCheck`: every run of `score.json` through the node's relay policy and by block connect, a sample of the tamper generator's cases that the node must refuse, the comparison with `score.json`; `node-check.json`, exit codes 0 / 1 / 2 |
| `triage.ts` | 16 | `pnpm stark:triage`, `triage`: the change from a base ref to a head touches one entry directory, no result file, keeps the file rules, and its `claims.json` names the AI models and a next step. Git objects only; runs before any entry code |
| `sweep.ts` | 8 | `pnpm stark:sweep`: runs `evaluateEntry` on named vectors and prints counts and times. A measuring tool; it writes no score |
| `fixtures/sandbox/` | 5 | encoders that break one sandbox rule each |
| `fixtures/layout-a/` | 6 | S7 vectors: three statements, five more for the tree of vector 0, the set's verifying-key data. Statements for the gate fixtures; not of tree T0 |
| `fixtures/layout-a-s7/` | 6 | the baseline's code for the ROOT of S7 statements 0 to 2 and `grade-a.json`'s per-input figures: the exact op-cost test in `run.test.ts` |
| `fixtures/layout-a-2tx/` | 12 | layout a′ in two transactions for T0, exported by the verifier repo: the chained-transaction test |
| `fixtures/gates/` | 7, 8 | twenty-nine small entries, each failing at one gate or passing (`EXPECTED.json`) |
| `full/` | 11, 12, 15 | `pnpm test:stark:full`: the full scoring run on the baseline against the committed `score.json` (needs the prover); the node check on one run of the baseline (needs the BCHN binary) |

The baseline entry is `stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5`
(written by bch-zk-verifiers `stark/plonky3-batch/onchain/export-entry.mjs`). The tests use it as
the real verifier. A second entry, `b28-p1-1tx-cap5`, uses a declared set (below): its vk and public
vectors are not in the repository, the scorer makes them (`stark/DEVIATIONS.md` §20).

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
E=stark/submission/private-spend.fixed-proof.bch-2026.128/layout-a-1tx-cap5
V='stark/statements/private-spend/vectors/Z128+cap=5'
pnpm stark:sweep $E --vectors "$V/00.json,$V/01.json,$V/02.json,$V/03.json" \
  --other-tree "$V/other-tree.json" --other-set 'stark/statements/private-spend/vectors/Z128+cap=7/00.json' \
  --vk 'stark/statements/private-spend/vk/Z128+cap=5.json' --threads 6
```

That is the full sweep on two runs of the baseline and the light one on two more: about 3 minutes on
6 threads (figures for the earlier fixture in `stark/DEVIATIONS.md` §8). `--full-runs 0` is the light
sweep: a few seconds.

How a tamper is judged: on the limit-free consensus VM, input by input, transaction by transaction.
One false input rejects it. That VM has limits 100 times the regime's (`run.ts` `FREE_VM_LIMITS`), so
that a script of an entry cannot run without end or fill the memory inside the scorer; an evaluation
that reaches one is `stopped`, which is a finding and not a rejection. A tamper is accepted only after every input of every changed transaction
evaluated true. No case is built to be accepted: each is a fixed, blind edit of an honest run.
Which check of the baseline's owner table each tamper family depends on, and which checks no family
reaches, is in `stark/DEVIATIONS.md` §21.1.

Statements, fresh statements and the calculator, as the scorer uses them (`score.ts`):

```ts
const pub = loadPublicSet(benchmark, entry.plan.set);       // 24 vectors, other-tree, other-set, vkPath, manifest hash
const prover = openProver(benchmark, { threads: 6 });       // STARK_PROVER or .cache/stark/prover/
const fresh = freshStatements(entry, benchmark, prover);    // 16 vectors, proved or from the cache
const calc = runCalculator(benchmark, { vkPath: pub.vkPath, floor: entry.plan.board.floor, zk: entry.claims.zeroKnowledge });
const r = await evaluateEntry(entry, benchmark, [...pub.vectors, ...fresh.vectors], {
  sandbox: { limits: benchmark.limits.encoder }, threads: 6, reference: { format: 'p3b-v1', vkPath: pub.vkPath },
  foreign: [{ vector: pub.otherTree, kind: 'other-tree' }, { vector: pub.otherSet!, kind: 'other-set' }],
});
```

```sh
pnpm stark:vectors --verify                       # the statement package against its manifest, no prover
STARK_PROVER=/abs/pq-stark-batch-prover pnpm stark:vectors --check    # prove the package again and compare, about 3 min
pnpm stark:fresh <entry-dir> --list               # the entry's fresh seed and statements, no prover
python3 stark/calc/stark_bits.py --vk 'stark/statements/private-spend/vk/Z128+cap=5.json' --text
pnpm stark:vectors --declared 'Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28'   # a declared set (RULES §2.3) into the cache; --check proves it again and compares
```

A declared set (RULES §2.3) is any set of a family in `benchmark.json` `declaredSets`, named in its
canonical form (`types.ts` `parseDeclaredSet` says the canonical form when a name is not). The scorer
makes its vk and public vectors on first use (`declared.ts`), runs the calculator before any proof, and
reads the result through `loadPublicSet` like the package. `score.json` records `setKind` and the
calculator's round terms.

The tests that need the prover are in `prover.test.ts` and are skipped without it.

The node check (task 15, `stark/DEVIATIONS.md` §22). It needs a scored entry and stock Bitcoin Cash Node
(`BCHN_BIN=<its bin directory>`; default `~/BCH-infra/bitcoin-cash-node-29.1.0/bin`). The run starts
its own regtest node and stops it.

```sh
STARK_PROVER=/abs/pq-stark-batch-prover pnpm stark:node-check stark/submission/<board>/<id>   # every run of score.json, about 2 to 4 minutes
pnpm stark:node-check stark/submission/<board>/<id> --runs public/00 --per-family 1           # one run and a few tampers, 10 s, writes nothing
```

- A statement that pays a token (output profile 3, a quarter of the runs and the score run) cannot
  exist on a node: its token category is a hash, and a node's category is the id of a real
  transaction. It runs as its *token twin*: the same statement with the rig's category, proved by the
  pinned prover and cached. Without the prover those runs are left out and the result says "partly run".
- BCHN reports a verdict, not an op-cost. Sizes, op-cost and hash iterations are compared between
  `score.json` and libauth on the bytes the node got; the node adds that it accepts them.
- Not built: plans of more than one transaction, and plans with a baked token category.
- `node-check.json` is a result file like `score.json`. The export shows it as `nodeCheck`.

An entry with baked proofs (`fixtures/gates/baked-ok`) passes
every gate on the statements it was built for and fails G-accept on its fresh statements.
