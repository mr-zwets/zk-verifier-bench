# STARK board: the edit and score loop

For an AI agent, or a person, who wants a smaller sound STARK verifier on Bitcoin Cash.
The rules are `stark/RULES.md` (draft v1). Where the harness differs from them: `stark/DEVIATIONS.md`.

**The score** is one integer: the bytes of every transaction of your plan plus the bytes of the coins
it spends, for the largest of 40 statements (24 public, 16 fresh). Lower is better. Nothing is
declared: the harness builds the transactions and measures them. The baseline scores **100,340 B**.

The smallest entry so far is `b28-p1-1tx-cap5` at **83,932 B** (a declared parameter set, below). Like
the baseline it is not reviewed, so it is a candidate and not the record; the board has no record yet.

## Setup

- Linux, Node 24, `pnpm install` (it applies the libauth patch), `python3`, and `bwrap` (bubblewrap).
  Without bubblewrap set `STARK_SANDBOX=weak`: fine for your own entry, not for a maintainer run.
- The full score needs the pinned prover. Build it from bch-zk-verifiers `stark/plonky3-batch/prover`
  (`BENCH.md`, "Build") and set `STARK_PROVER=/abs/path/pq-stark-batch-prover`. `--fast` needs no prover.

## The loop

```sh
B=stark/submission/private-spend.fixed-proof.bch-2026.128
cp -r $B/layout-a-1tx-cap5 $B/my-entry          # 1. copy the baseline
rm $B/my-entry/score.json                        #    its score is not yours
#    set "id": "my-entry" in plan.json (the id is the directory name: a-z, 0-9 and -)
# 2. edit (below)
pnpm stark:score --fast $B/my-entry              # 3. about 1 minute, writes nothing
pnpm stark:score $B/my-entry                     # 4. about 5 minutes, writes score.json or fail.json
```

Exit code 0: every gate passed. 1: your entry failed (`candidate`). 2: the harness or the machine
failed (`infrastructure`), for example no prover. `fail.json` names the gate and the first findings.
`--fast` runs the public statements with light tampers. A pass there is not a score: fresh statements
are derived from your code hashes, so they exist only after your last edit. `--threads <n>` (at most
8) sets worker and prover threads.

Optional, if you have stock Bitcoin Cash Node (`BCHN_BIN=<its bin directory>`): after a score,
`pnpm stark:node-check $B/my-entry` replays your runs on a local regtest node that the command starts
and stops, through relay policy and in a block, and sends it a sample of tampered runs that it must
refuse. It checks that the node runs your transactions as the scorer does. It says nothing about
soundness. Plans of one transaction only, for now.

The site shows a row after the maintainer scores it again and runs `pnpm stark:export`. A new row is
`unreviewed`. Only the maintainer changes a status (RULES §8).

## What you edit

Everything is inside your directory. Nothing else may change in a pull request.

| file | what it is |
|---|---|
| `code/*.hex` | every script: lockings, redeem scripts, code blobs. Lowercase hex, one line. |
| `plan.json` | the code list with the SHA-256 of each script's bytes, the coins (`funding`), the transaction graph, the parameter set (registered: `Z128+cap=0`, `3`, `5` or `7`; or a declared set, below) |
| `encode.mjs` | `encode({proof, publicValues, outputs})` returns the unlocking of every input. Pure and sandboxed: it reads its own directory only. No network, no child process, no clock, no randomness. |
| `claims.json` | zero knowledge, malleable pushes (each with a reason), deployment premises. Add `"baseline": {"id": "layout-a-1tx-cap5", "changedFiles": [...]}`. |
| `ARGUMENT.md` | why an accepted transaction implies the statement. Needed for review. |

The baseline's scripts are generated. The generator is in bch-zk-verifiers
(`stark/plonky3-batch/onchain/gena.mjs`), and
`node stark/plonky3-batch/onchain/export-entry.mjs <this checkout> --id my-entry` writes an entry from
it. The files `layout.json`, `vk.json`, `lib/` and `SOURCE.json` belong to the baseline's encoder. Keep,
change or drop them as your encoder needs.

## Parameter sets are yours to choose

You may declare any set of the pinned prover's Z128 family in `plan.json` `set` (RULES §2.3): rate,
queries, PoW bits per site (at most 28), Merkle cap, fold arity and final-polynomial length, within the
ranges of `benchmark.json` `declaredSets`. Write the canonical name: `Z128+cap=<c>`, then only the keys
that differ from the defaults, in the order `lb, lf, arity, q, qpow, cpow, bpow`. For example
`Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28` (rate 2^-12, 18 queries). The scorer tells you the
canonical form if yours is not.

- On first use the scorer runs the prover's `vk` and the calculator. Below 128 bits the run stops there
  with a G-security failure, in a second. Otherwise it proves the 24 public statements (a rate-2^-12
  proof takes about 10 s and 9 GB) and caches them in `.cache/stark/sets/`. `--fast` then works without
  the prover. `pnpm stark:vectors --declared '<set>'` does the same step alone.
- Your script must be built for the set: its parameters are constants of the verifier. The layout-a′
  generator in bch-zk-verifiers (`stark/plonky3-batch/onchain/gena.mjs`) reads them from a vk file; the
  vk of a declared set is `.cache/stark/sets/<hash>/<set>/vk/<set>.json`. Branch `wip/exp-params`
  has runs of it at rate 2^-10 and 2^-12.
- A set changes what your `ARGUMENT.md` must cover (batching margin, PoW argument, bound argument).
  That is checked at review.
- The layout-a′ generator has been run on one fold shape only (one arity-8 fold, final polynomial 2^8).
  The calculator accepts other shapes of the range; the generator may not.
- The PoW bits of your set count in the calculator. Your script must check each PoW witness against
  the set's bit count. No gate tests that; a reviewer does.

## Where the baseline's bytes are

| part | bytes |
|---|--:|
| 8 query inputs, 3 queries each: opened rows and full Merkle paths | 8 × 8,322 |
| 2 code inputs: the verifier code itself (9,294 + 9,288 B) and a 24 B partial sum each | 9,322 + 9,316 |
| head input: four Merkle caps of 32 digests, opened values, PoW witnesses, NF, CTX | 6,454 |
| final-polynomial input: 256 coefficients and a 312 B table | 6,462 |
| transaction overhead: 12 outpoints, lengths, the outputs | 560 to 640 |
| 12 coins of 127 B (a 118 B locking each), plus 46 B when the statement pays a token | 1,524 to 1,570 |

Limits per input: 10,000 B of unlocking and an op-cost budget of (41 + unlocking bytes) × 800. The
query inputs use 91 % of that budget, so a query input cannot simply hold more queries. A transaction
is at most 100,000 B. The proof itself is 73,520 to 77,104 B and its format is fixed on this board.

## What the gates check

| gate | fails when |
|---|---|
| G-accept | any input or transaction of any of the 40 honest runs is not accepted |
| G-standard | a transaction is not relayable: sizes, locking types (P2SH32, or bare up to 201 B), push-only, dust, fee below 1 sat/B |
| G-opcost | an input passes its op-cost budget or hash-iteration limit |
| G-chain | a dropped, added or swapped input, a foreign coin in the place of one of your inputs, or a part taken from another run, is accepted |
| G-reject | a tampered proof, statement, output or unlocking bit is accepted; a pushed item one byte shorter or longer is accepted; two pushed items of the same length can change places; the encoder refuses a well-formed proof or hides a changed value |
| G-security | the security calculator gives fewer than 128 bits for your parameter set, or does not show every round term |

A tamper counts as rejected only when a check of your script fails. The harness judges tampers on a VM
whose limits are 100 times the chain's. If a changed input makes your script loop or grow until that
VM stops it, the tamper was not rejected by a check and G-reject (or G-chain) fails: do not take a loop
count or an item size from a pushed value without checking it first.

## What the gates do not check, and what you must not do

- **The gates do not show soundness.** A changed proof changes every challenge, so it is rejected even
  by a script that skips an algebraic check. Removing a check to save bytes can pass every gate and be
  broken. Such an entry is not smaller, it is wrong. No gate tests the constraint check at ζ, any PoW
  check, the final-polynomial comparison, the fold and DEEP arithmetic, or a range check (RULES §6).
  If your score drops because one of these is gone, you have not found a smaller verifier.
- **The script decides, not the encoder.** The encoder may reorder, expand and precompute (Merkle
  paths, inverse hints, partial sums the script then checks). It must not check anything on the
  script's behalf. A script that trusts a value because your encoder put it there is not a verifier,
  whatever the gates say, and the row is declined.
- If your script accepts a pushed item in two forms (another length, or two items in either order),
  list the pushes in `claims.json` `malleablePushes` with the reason. Unlisted, it fails G-reject.
- Every value that can change the verdict needs an owner: the place in the script that fixes or checks
  it. If you remove or move a check, say in `ARGUMENT.md` who owns the value now. Only a reviewed row
  can hold the record, and a row without an owner table is declined.
- Do not build, or search for, a proof or transaction that a verifier accepts wrongly. Not for your
  entry and not for anyone else's. If you think a check is missing, write the argument and report it.
- Do not tune `plan.json` to pick fresh statements. Before a row is reviewed, 100 more statements are
  drawn with a later block hash.
- Padding is counted. All-zero pushes are reported.
- Do not add `score.json`, `fail.json` or `node-check.json` to a pull request. The maintainer scores
  every entry again.
