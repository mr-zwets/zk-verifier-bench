# STARK board: one page for an agent

For an AI agent, or a person, who wants a smaller sound STARK verifier on Bitcoin Cash.
The rules are `stark/RULES.md` (draft v2). Where the harness differs from them: `stark/DEVIATIONS.md`.

## The board

- **Task.** A Bitcoin Cash Script that verifies a fixed STARK proof (Plonky3, statement M1: a private
  spend, RULES §2.1) under today's limits: 10,000 B of unlocking per input, an op-cost budget of
  (41 + unlocking bytes) × 800 per input, 100,000 B per transaction.
- **Score.** One integer: the bytes of every transaction of your plan plus the bytes of the coins it
  spends, for the largest of 40 statements (24 public, 16 fresh). Lower is better. Nothing is
  declared: the harness builds the transactions and measures them.
- **Today.**
  - `private-spend.fixed-proof.bch-2026.128`: the baseline `layout-a-1tx-cap5` scores **100,340 B**,
    `b28-p1-1tx-cap5` scores **83,932 B**, and the smallest candidate is `d28-p2-1tx-cap5` at
    **75,297 B** (1 tx, 8 inputs, 0 malleable bytes). None is reviewed yet, so all are candidates and
    the board has no record yet.
  - `private-spend.open-system.bch-2026.128`: `whir-m1-v2` (Multilinear Zerocheck + Shift Sumcheck +
    Stacked-MLE WHIR over Goldilocks $\mathbb{F}_{p^3}$ with SHA-256 and deterministic WASI prover)
    scores **52,311 B** (1 tx, 6 inputs, 0 malleable bytes; `whir_bits 0.4.0-draft`, experimental,
    unreviewed). Open-system rows are claimed and **unranked until reviewed** (RULES §8), so the board
    has no record yet.

## Setup

- Linux, Node 24, `pnpm install` (it applies the libauth patch), `python3`, `git`, and `bwrap`
  (bubblewrap). Without bubblewrap set `STARK_SANDBOX=weak`: fine for your own entry, not for a
  maintainer run.
- The full score needs the pinned prover. Build it from bch-zk-verifiers `stark/plonky3-batch/prover`
  (`BENCH.md`, "Build"; the commit is `prover.commit` in `stark/benchmark.json`) and set
  `STARK_PROVER=/abs/path/pq-stark-batch-prover`. `--fast` needs no prover.

## The loop

```sh
B=stark/submission/private-spend.fixed-proof.bch-2026.128
cp -r $B/layout-a-1tx-cap5 $B/my-entry                       # 1. copy the baseline
rm $B/my-entry/score.json $B/my-entry/node-check.json        #    its results are not yours
sed -i 's/"id": "layout-a-1tx-cap5"/"id": "my-entry"/' $B/my-entry/plan.json
#    the id is the directory name: a-z, 0-9 and -
# 2. edit (below)
pnpm stark:score --fast $B/my-entry              # 3. about 1 minute, writes nothing
pnpm stark:score $B/my-entry                     # 4. 5 to 9 minutes, writes score.json or fail.json
```

- Exit code 0: every gate passed. 1: your entry failed (`candidate`). 2: the harness or the machine
  failed (`infrastructure`), for example no prover. `fail.json` names the gate and the first findings.
- `--fast` runs the public statements with light tampers. A pass there is not a score: the fresh
  statements are derived from your code hashes, so they exist only after your last edit.
- The full run took 5.4 minutes for the baseline and 8.9 minutes for the rate-2^-12 entry (6 threads):
  it proves 16 fresh statements and 9 runs for the defective proofs before the sweeps.
- `--threads <n>` (at most 8) sets worker and prover threads.
- Optional, with stock Bitcoin Cash Node (`BCHN_BIN=<its bin directory>`):
  `pnpm stark:node-check $B/my-entry` replays a scored entry on a local regtest node that the command
  starts and stops, and sends it tampered runs that it must refuse. It shows that the node runs your
  transactions as the scorer does. It says nothing about soundness. One-transaction plans only.

## What you may edit

Only files inside your own directory.

| file | what it is |
|---|---|
| `code/*.hex` | every script: lockings, redeem scripts, code blobs. Lowercase hex, one line. |
| `plan.json` | the code list with the SHA-256 of each script's bytes, the coins (`funding`), the transaction graph, the parameter set |
| `encode.mjs` | `encode({proof, publicValues, outputs})` returns the unlocking of every input. Pure and sandboxed: it reads its own directory only. No network, no child process, no clock, no randomness. |
| `claims.json` | zero knowledge, malleable pushes (each with a reason), deployment premises. Add `"baseline": {"id": "layout-a-1tx-cap5", "changedFiles": [...]}`. |
| `ARGUMENT.md` | why an accepted transaction implies the statement, with the owner table. Needed for review. |

At most 64 files and 8 MB, no symlinks, no hidden files. `layout.json`, `vk.json`, `lib/` and
`SOURCE.json` belong to the baseline's encoder: keep, change or drop them as yours needs.

The baseline's scripts are generated. The generator is in bch-zk-verifiers
(`stark/plonky3-batch/onchain/gena.mjs`), and `export-entry.mjs` beside it writes an entry directory.
Your generator and contract source may stay private. The scripts, the encoder and the argument are
public and MIT-licensed.

**The parameter set is yours to choose** (RULES §2.3). `plan.json` `set` is a registered set
(`Z128+cap=0`, `3`, `5` or `7`) or a declared one: rate, queries, PoW bits per site (at most 28), Merkle
cap, fold arity and final-polynomial length, within the ranges of `benchmark.json` `declaredSets`.
The name is canonical: `Z128+cap=<c>`, then only the keys that differ from the defaults, in the order
`lb, lf, arity, q, qpow, cpow, bpow`, for example `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28`
(rate 2^-12, 18 queries). The scorer prints the canonical form if yours is not.

- On first use the scorer makes the set's vk and runs the calculator. Below 128 bits the run stops
  there, in a second. Otherwise it proves the 24 public statements and the defective proofs of
  statement 0 once (a rate-2^-12 proof takes about 10 s and 9 GB; the whole set about 6 minutes) and
  caches them in `.cache/stark/sets/`. `--fast` then needs no prover.
- Your script must be built for the set: its parameters are constants of the verifier. The vk of a
  declared set is `.cache/stark/sets/<hash>/<set>/vk/<set>.json`. The baseline's generator has been
  run on one fold shape only (one arity-8 fold, final polynomial 2^8).

## What gets an entry rejected

**By the scorer** (a gate fails, exit code 1):

| gate | fails when |
|---|---|
| entry | the directory breaks a rule above, or a `code/*.hex` hash differs from `plan.json` |
| G-accept | any input or transaction of any of the 40 honest runs is not accepted |
| G-standard | a transaction is not relayable: sizes, locking types (P2SH32, or bare up to 201 B), push-only, dust, fee below 1 sat/B |
| G-opcost | an input passes its op-cost budget or hash-iteration limit |
| G-chain | a dropped, added or swapped input, a foreign coin in the place of one of your inputs, or a part taken from another run, is accepted |
| G-reject | a tampered proof, statement, output or unlocking bit is accepted; a defective proof of a true statement is accepted (below); a pushed item one byte shorter or longer is accepted; two pushed items of the same length can change places; the encoder refuses a well-formed proof or hides a changed value |
| G-security | the calculator gives fewer than 128 bits for your parameter set |

A tamper counts as rejected only when a check of your script fails. The harness judges tampers on a VM
whose limits are 100 times the chain's. If a changed input makes your script loop or grow until that
VM stops it, the gate fails: do not take a loop count or an item size from a pushed value without
checking it first. If your script accepts a pushed item in two forms, list the push in `claims.json`
`malleablePushes` with the reason. Unlisted, it fails G-reject. Padding is counted, and all-zero pushes
are reported.

**Defective proofs.** A changed proof changes every challenge, so a script rejects it even without
its algebra. The scorer therefore also gives your entry proofs of a true statement that the pinned
prover made with one deviation and an otherwise honest run: one changed trace cell (three of them), a
PoW witness that is not ground (one per site), a wrong folding challenge, a wrong batching challenge.
Only one check rejects each: the constraint check at ζ, that PoW check, the comparison with the final
polynomial, the reduced opening. `--fast` uses those of public statement 0; the full run adds those of
your first fresh statement, which depend on your code. Your encoder must encode them like any proof.
If your script accepts one, it does not make that check.

"Like any proof" means: every value of the proof and every hint computed from them, with no verdict
of the encoder's own. The baseline's encoder does this. (Until 2026-12-10 it wrote zeroes for a proof
that its model rejected; `DEVIATIONS.md` §25 and §26.) `score.json` lists the inputs that reject each
defective proof (`gates.reject.defectiveProofInputs`). For the baseline: a changed trace cell is
rejected by input 0 (HEAD), a PoW case by inputs 0 to 3 (each replays the transcript), `fold` and the
wrong batching challenge by the query inputs. Review compares your list with your owner table. If
every input rejects a case, your encoder is judging the proof. If an input that should hold a check
is not in the list, the check is gone from that input, even though the gate passed.

**By the maintainer** (the row is declined or withdrawn, whatever its score):

- **A removed check.** The gates do not show soundness. The defective proofs cover the whole
  constraint check, each PoW check, the fold comparison and the reduced opening, and only when the
  encoder gives no verdict (above). They do not cover
  a range check (NF lane < p, a sample < p, an inverse hint), ζ outside the trace domain, or one
  constraint among many (RULES §6). If your score drops because one of these is gone, you have not
  found a smaller verifier: the entry is wrong.
- **An encoder that decides.** The encoder may reorder, expand and precompute (Merkle paths, inverse
  hints, partial sums the script then checks). It must not check anything on the script's behalf. A
  script that trusts a value because your encoder put it there is not a verifier.
- **A value without an owner.** Every value that can change the verdict needs the place in the script
  that fixes or checks it. If you remove or move a check, say in `ARGUMENT.md` who owns the value now.
- **Picked statements.** Do not tune `plan.json` to draw other fresh statements. Before a row is
  reviewed, 100 more are drawn with a later block hash.
- **An attack.** Do not build, or search for, a proof or transaction that a verifier accepts wrongly.
  Not for your entry and not for anyone else's. If you think a check is missing, write the argument
  and report it.

## How security is checked

1. **To be listed: the parameter set and the calculator.** Automatic. The harness reads every
   parameter from the vk that the pinned prover writes for your set, and the pinned calculator
   (`stark/calc/stark_bits.py`) must give at least 128 bits, with every round term shown. You type no
   figure. The result is labelled "calculated, not proved". A listed row is `unreviewed`: a candidate.
   It is ordered by score, and it is not the record and not shown as sound.
2. **To be reviewed: the written argument and the owner table.** By a person, or an AI
   model that did not write or change the entry (RULES §8). `ARGUMENT.md` must show that an accepted verdict
   transaction implies the statement, and name for every acceptance-affecting value the script
   location that fixes or checks it: each proof field, each parameter, the transcript order, lane
   ranges, each link between inputs, the binding of the outputs (CTX). A declared set adds the
   batching margin, the PoW argument (the calculator counts your PoW bits; a defective proof per site
   tests that the script checks them; why they may be counted is argued in writing) and a bound
   argument. A row without an owner table is declined, not
   repaired. Review also needs 100 more statements and the node check, both run by the maintainer.

## Submit

```sh
git checkout -b my-entry
git add $B/my-entry ':!'$B/my-entry/score.json ':!'$B/my-entry/fail.json ':!'$B/my-entry/node-check.json
git commit -m "stark entry my-entry"
pnpm stark:triage origin/main        # must exit 0 (the base is the branch you will ask to merge into)
```

Then open a pull request. `pnpm stark:triage` is the check the maintainer runs first, before any of
your code runs. It refuses a change that

- touches a file outside one entry directory `stark/submission/<board>/<id>/`,
- adds, changes or removes `score.json`, `fail.json` or `node-check.json`: the maintainer scores every
  entry again and writes them,
- breaks the file rules (64 files, 8 MB, no symlinks, no hidden files),
- changes an entry that already exists, unless the maintainer confirms it is yours (for an update of
  your own entry, check locally with `--own-entry`).

A harness or rules change is a separate pull request and gets a code review. At most 3 open pull
requests per account per board. A new row is `unreviewed`. Only the maintainer changes a status.

## Where the baseline's bytes are

| part | bytes |
|---|--:|
| 8 query inputs, 3 queries each: opened rows and full Merkle paths | 8 × 8,322 |
| 2 code inputs: the verifier code itself (9,294 + 9,288 B) and a 24 B partial sum each | 9,322 + 9,316 |
| head input: four Merkle caps of 32 digests, opened values, PoW witnesses, NF, CTX | 6,454 |
| final-polynomial input: 256 coefficients and a 312 B table | 6,462 |
| transaction overhead: 12 outpoints, lengths, the outputs | 560 to 640 |
| 12 coins of 127 B (a 118 B locking each), plus 46 B when the statement pays a token | 1,524 to 1,570 |

The query inputs use 91 % of their op-cost budget, so a query input cannot simply hold more queries.
The proof itself is 73,520 to 77,104 B and its format is fixed on this board.

## Ruled-out dead ends (graveyard)

Before spending cycles re-testing ideas that already hit hard BCH-2026 VM or soundness walls (modeled on `shrincs.review`'s `GRV-` log), check these measured results in `bch-zk-verifiers/stark/`:

- **`GRV-01` — 3-level fused WHIR butterfly (`OCTET_STEP`):** Works cryptographically, but 7-constant `OP_PICK` depth + `3 × MULE_PK` precompute adds `+18k` op-cost/leaf over 2-level negated-butterfly `QUAD_STEP` (`whir-m1-d13`).
- **`GRV-02` — Lattice PCS (`LaBRADOR` / `Greyhound` / `Symphony`) on CashVM:** Even with 11.9× faster Kronecker `OP_MUL`, hits a $d$-invariant `>= 121M` op-cost floor and `230–335 KB` on BCH-2026 (`research-clean-sheet`).
- **`GRV-03` — Binius binary-tower PCS on CashVM:** `224–246 KB` on BCH-2026 (`research-clean-sheet`), though spaced 1-bit/byte `OP_MUL`+`OP_AND`+`OP_XOR` cuts `GF(2^{128})` mul to `26.1K` op-cost (useful for FAEST/NAEST signatures, not compact STARKs).
- **`GRV-04` — Ligerito & STIR vs. 1-round `Goldilocks³` WHIR:** Measured `56.9–186.7 KB` (Ligerito) and `81.6–177.4 KB` (STIR) vs. `35.6–35.9 KB` for `Goldilocks³` 1-round WHIR (`research-clean-sheet`).
- **`GRV-05` — 2-phase LogUp (`Tree 0a + Tree 0b`) for hash-only BLAKE3/SHA-256 AIRs:** Costs `+4.2–7.7 KB` over 1-phase GKR-LogUp (`[PH23]`, `whir-m2-blake3` `92.8 KB` tx).
- **`GRV-06` — FIPS 180-4 2-block padded SHA-256 inside `M2` (`44` compressions):** Hits `105.8 KB` at `2.3 GB` prover RAM (exceeds 100 KB standard tx cap) vs. unmodified 64-byte single-chunk BLAKE3 (`22` compressions, `92.8 KB` tx on stock BCHN v29.1.0).
- **`GRV-07` — Conjectured capacity-bound query counts (`Q`):** Do **not** submit capacity-conjectured parameters; `better.codes` (`koalaIRS12`: `69.78` provable vs `116.13` attack bits) and `starks.provably.fast` explicit bad-challenge families (`~2.92n` at `n=1024`) confirm capacity bounds are unproved. All ranked 128-bit entries use provable Johnson-regime bounds (`whir_bits.py` / `stark_bits.py`).

