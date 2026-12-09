# STARK leaderboard rules (draft v1, 2026-12-09)

**Goal: the smallest sound STARK verifier on Bitcoin Cash.**

Status of this text. It merges two drafts and was checked against the existing harness
(`zk-verifier-bench/src/harness/types.ts`, `gates.ts`, `vm.ts`, `CONTRIBUTING.md`). Nothing was built
or run for it. Figures are quoted from `pq-stark-batch/onchain/results/grade-a.txt`, the on-chain
README, `REPORT.md` §T8 and `design-t8/asbuilt8-output.txt`. Figures marked *estimate* are arithmetic,
not measurements. The scorer, the schemas and every threshold are proposals until the harness work in
`HARNESS-CHANGES.md` exists.

Words used below. A **run** is one statement, one proof and the transactions an entry builds for it.
The **verdict transaction** is the one whose outputs the statement binds. **Rejected** always means
rejected by Script.

## 1. Boards

A board is (category, tier, regime, floor). Boards are never merged. Each has its own directory.

| part | values |
|---|---|
| category | `private-spend` (open), `general-program` (closed, §2.2) |
| tier | `fixed-proof`: pinned prover and wire format, the entry changes Script and layout only. `open-system`: the entry brings its own proof system and prover. |
| regime | `bch-2026`: today's rules, ranked. `txv5`: raised limits, separate board, not valid on BCH today and not node-checkable. |
| floor | `128` bits (ranked) and `100` bits (separate board) |

| regime | unlocking per input | op-cost per input | hash iterations per input | transaction |
|---|---|---|---|---|
| `bch-2026` | ≤ 10,000 B | ≤ (41 + unlocking) × 800 | ≤ ⌊(41 + unlocking) / 2⌋ | ≤ 100,000 B |
| `txv5` | ≤ 100,000 B (assumed) | same formula | same | ≤ 100,000 B |

`txv5` is the harness's existing `consensusTxv5` profile. `bch-spec` (base 10,000) is a sensitivity
column only. No limit raise is proposed or scheduled.

Only boards with at least one entry are shown. At opening that is
`private-spend / fixed-proof / bch-2026 / 128`.

## 2. Statements

### 2.1 `private-spend` = M1

- **Relation** (`design-t8/AIR-SPEC.md` §3, `REPORT.md` §T8.2): Poseidon2-Goldilocks width 8,
  membership at depth 30 plus a nullifier.
- **Public values:** ROOT[4], NF[4], CTX[4], each lane < p.
  - ROOT is a constant of the script.
  - NF is a witness item.
  - CTX is computed in Script from the outputs of the verdict transaction (`prover/FORMAT.md`,
    "CTX serialization").
- **Zero knowledge is required.**
- **One benchmark tree, T0.** It has 1,024 notes and is built from a published seed, so there is one
  ROOT and the code of an entry is byte-identical for every statement.
- **Outputs.** The verdict transaction's outputs are exactly the statement's outputs. Statements cycle
  through four output profiles (one payment; two payments; payment plus P2SH32; payment plus a token
  output), so the CTX code must handle the general serialization.
- **Public set:** 24 statements with proofs, committed with a SHA-256 manifest.
- **Fresh set:** 16 statements generated locally by the pinned prover from
  `seed = SHA-256("stark-fresh-v1" ‖ rules version ‖ SHA-256(plan.json) ‖ sorted code hashes)`.
  Changing the code changes the seed, so an entry cannot contain its own fresh proofs.
- **Promotion set:** before `reviewed`, the maintainer runs 100 more statements. Their seed also
  contains a BCH block hash mined after the entry was recorded.

The normative text (AIR-SPEC §3, FORMAT.md, the T0 definition) is copied into
`stark/statements/private-spend/` at a pinned commit.

### 2.2 `general-program` (closed)

No statement or vector exists. The proposal is G1: y = P^(2^16)(x) with the same Poseidon2, x and y
public, zero knowledge declared but not required. Its fixed-proof vectors would be a pinned Plonky3
batch-stark proof with at least two tables and one LogUp bus. The board opens when the maintainer has
approved the statement and vectors plus a calculator run exist. M2 stays a coverage vector, not a board.

### 2.3 Fixed-proof parameter sets

A fixed-proof entry names one set from `benchmark.json`. The harness reads every parameter from the
set's verifying-key data. The entrant types none.

- At opening: **Z128** (Plonky3 `0d80373`, p3b-v1, 24 queries, rate 2^-9, SHA-256, 32 B digests) with
  Merkle cap 0, 3, 5 or 7. λ_IOP is 128.06 (calculated; `asbuilt8-output.txt`).
- A new set is added by a rules PR that carries the calculator output and a measured prover time.
  Parameter-only ideas (one query traded for PoW, another rate) enter this way.
- The 100-bit boards have no M1 set yet.

## 3. Entry

One directory, `stark/submission/<category>.<tier>.<regime>.<floor>/<id>/`. At most 64 files and 8 MB.
No symlinks. A PR may touch only its own entry directory.

| file | content |
|---|---|
| `plan.json` | id, board, set, licence, code list with SHA-256, funding outputs, transaction graph |
| `code/*.hex` | every locking, redeem script and imported code blob. Public. |
| `encode.mjs` | pure function (proof bytes, public values, statement outputs) → the unlocking of every input, and the outputs of non-verdict transactions. Public source. The harness executes it in a sandbox. |
| `claims.json` | zero-knowledge flag, declared malleable pushes, deployment premises, optional reviewed baseline and diff. Open-system: system, parameters, theorem per round, transcript order. |
| `ARGUMENT.md` | the written argument. Needed for review, not for listing. |
| `prover/` | open-system only: a deterministic prover as WASM or JavaScript. No native code, no containers. |

```
plan.json
{ "schema": "stark-plan-v1", "id", "board", "set", "licence": "MIT",
  "code":    [ {"name", "file", "sha256"} ],
  "funding": [ {"code": <name>, "wrap": "p2s" | "p2sh32", "valueSats", "token"?} ],
  "txs":     [ {"inputs": [ {"from": "funding:<i>" | "tx:<k>:<vout>"} ], "verdict"?: true} ] }
```

- Exactly one transaction is the verdict.
- Every locking in the plan, including outputs of non-verdict transactions, wraps a declared code
  item. Only token commitments and values may differ between runs.
- Lockings are P2SH32 or P2S of at most 201 B. P2SH20 is not allowed (existing harness rule).
- The Script generator and contract source may stay private.

## 4. Score

`score` = the largest total over all accepted runs (public and fresh), as one integer.
The total of a run = serialized bytes of every plan transaction + serialized bytes of every funding
output the plan spends (value, token prefix, locking).

- Nothing is declared. Bytes come from serialization and op-cost from execution.
- Padding is allowed and counted. All-zero pushes are reported as dead weight.
- Tie-break: fewer inputs, then fewer transactions, then lower worst-input op-cost %, then earlier
  acceptance.
- Today's baseline (layout a′, 1 transaction, 12 inputs) is 98,690 B of transaction (measured,
  `grade-a.txt`). With its 12 funding outputs of 127 B it scores about 100,214 B (*estimate*). The
  100,000 B limit applies to each transaction, not to the score.

## 5. One command

```
pnpm stark:score stark/submission/<board>/<id>          # public + fresh, writes score.json
pnpm stark:score --fast stark/submission/<board>/<id>   # public set, light tampers, no prover, no score file
```

- Pinned toolchain: Node, libauth (with the harness's OP_DEFINE patch), the prover build, the
  calculator. Offline. `nice`, at most 8 threads, 16 GB, 60 minutes.
- `score.json` is written only if every gate passes. It holds the score, per-run bytes, per-input
  op-cost and hash iterations, dead weight, the calculator output, the fresh seed, and the rules,
  harness and vector-manifest versions.
- Otherwise `fail.json` is written, with class `candidate` or `infrastructure` and the failing gate.
- The harness CI holds deliberately invalid entries. Each must fail at its intended gate.

## 6. Gates

**G-accept.** Every public and fresh run is accepted: every input evaluates true under the regime's
standard VM and consensus VM, and whole-transaction verification passes.

**G-chain.** The harness builds real transactions with real txids.
- Every input spends a declared funding output or an output of an earlier plan transaction.
- Dropping, adding or swapping an input must be rejected.
- Mixing: replacing one input's unlocking, or one whole non-verdict transaction, with the same part
  of another run must be rejected at or before the verdict transaction.
- Tampers accepted by an earlier transaction are listed as "partial-check transactions" for review.

**G-reject.** The harness generates the tampers. The entry supplies none. A rejection counts only on
the limit-free consensus VM, so it is a failed check and not an exceeded limit.
- *Proof level:* one value-changing mutation per p3b-v1 field instance (every opened value, salt,
  sibling, cap digest, final-polynomial coefficient and PoW witness, for every query). Lane mutations
  change the residue mod p. Full sweep on two runs; first and last unit of every section on the rest.
- *Statement level:* NF changed; a valid proof for another tree; a valid proof for another set or cap;
  proof A with statement B.
- *Transaction level:* verdict outputs changed (value, recipient, extra output, token); bit flips in
  every unlocking push.
- **Encoder rule.** The encoder must encode every shape-valid proof. A refusal, or a tamper that
  encodes to the same bytes as the valid run, fails the gate. Containers that are malformed by length
  are not shape-valid and are not in the tamper set.
- **Accepted bit flips** fail the gate unless `claims.json` lists the push as malleable with a reason.
  Listed bytes are a public column.

**G-standard.** Every transaction passes default relay policy: size, standard output types, push-only
unlockings, dust, and a fee of at least 1 sat/B.

**G-opcost.** Per input, op-cost ≤ budget and hash iterations ≤ limit, taking the larger of the
standard and consensus figures. Accounting is BCHN's, which charges OP_DEFINE bodies. No headroom is
required.

**G-security.** §7.

**What the gates do not show.** A mutated proof changes the Fiat–Shamir challenges, so it is rejected
even by a script that skips an algebraic check. An encoder written to deceive can also defeat the
tamper tests. The gates catch mistakes and baked proofs. They do not establish soundness. That is why
§8 keeps the record for reviewed rows.

## 7. Security calculator

One pinned script, `stark/calc/stark_bits.py`, derived from `design-t8/params8.py --asbuilt`. Its
version is recorded in `score.json`. Every figure is labelled **"calculated, not proved"**.

- **Inputs,** read from verifying-key and shape data: field, extension degree, rate, every LDE height,
  fold arities, final-polynomial length, queries, PoW bits per site, constraint count and degree per
  table, batched openings per height, opening points, LogUp widths, digest bytes h, random codewords
  and salt.
- **Accepted theorems:** [BCIKS20] Thm 1.2, 7.2, 7.4, Lemma 8.2; [ADK] Thm 1–3; [BGKTTZ] Thm 7, 8,
  Cor. 5. Regime per row: Johnson or unique decoding.
- **In-repo lemma.** Rows that need `BATCHING-PROOF.md` are rankable. They carry a mandatory "rests
  on" column: "powers batching, internally reviewed only". Every current Plonky3 row is one.
- **Preprints** (DKT26, BCHKS25) are computed as a labelled sensitivity column and never ranked.
- **Bits.** λ = min(λ_IOP, 4h). λ_IOP is the minimum over rounds. The 128 board needs h ≥ 32 and the
  100 board h ≥ 25. Shorter digests are refused. Shown columns: the strict digest figure (127.21 for
  h = 32) and generic quantum collision search (about 85 bits for SHA-256).
- **Grinding.** Bits count only in the round whose challenge follows the PoW, at most 28 per site.
  The nonce must be hashed with the full transcript state and checked in Script. A written argument
  must say the PoW does not amortize across proofs or sites.
- **Prover ceiling.** 10 minutes, 16 GB and 8 threads per proof on the reference machine.
- **Zero knowledge.** Declared as `yes`, `no` or `not at this pin`. The calculator checks the hiding
  budget (random codewords against openings) and salt ≥ 128 bits. No bits are credited. Label: "by
  construction; FRI-layer hiding open".
- **Open-system.** `claims.json` names a calculator module (FRI/DEEP-FRI only today), every input
  above, the theorem per round and the transcript order. WHIR, STIR or another field needs a reviewed
  calculator module first. Until then the row shows "no calculator".

## 8. Review statuses

The values are the harness's existing `ReviewStatus`.

| status | meaning |
|---|---|
| `unreviewed` | All gates pass. Fixed-proof rows are listed in score order with this label. Open-system rows are listed as claimed and unranked, because nothing automatic ties declared parameters to the Script. |
| `reviewed` | The requirements below are met. Only a reviewed row can hold a board's record and enter its history. |
| `withdrawn` | By the entrant, or by the maintainer with a public reason (an open finding, or an honest proof that does not fit). Never ranked. The row stays. |

`reviewed` needs all of:
1. Code hashes pinned, and an annotated disassembly or a byte-identical rebuild given to the reviewer.
2. `ARGUMENT.md`: "an accepted verdict transaction implies M1 holds for (ROOT, NF, CTX), except with
   error 2^-λ". Open-system adds AIR ⇒ relation.
3. An owner table: the script location that fixes or checks every acceptance-affecting value. That
   covers each proof field, each parameter, transcript order and domain separators, lane ranges, each
   cross-input and cross-transaction link, and CTX.
4. A chain lemma for multi-transaction plans, naming deployment premises and what a partial-check
   transaction can do.
5. A bound argument: every honest proof fits every size and op-cost limit. Needed in particular when
   size or op-cost varies between runs.
6. One reviewer independent of the building pipeline. Constructive only: no exploits are built or
   searched for.
7. The promotion set passes, and a stock BCHN run (`testmempoolaccept` and block connect) agrees
   exactly with libauth on verdicts, bytes and op-cost. This runs on the maintainer's machine.

Any change to code, parameters or premises returns the row to `unreviewed`.

Bounding the work:
- Review is queued only for entries that would rank in a board's top 3.
- An entry may name a reviewed baseline and the changed files. Only the diff and the affected owners
  are re-checked.
- A missing owner table is declined, not repaired.

## 9. Publication and operations

- Entry by PR. CI runs the scorer in a sandbox before a human looks. Setup scripts from entries are
  never run. A candidate failure closes the PR. At most 3 open PRs per account per board.
- Only maintainer runs write `results.json`. The site renders it. The five hard-coded rows go: the
  M1 row becomes the baseline entry, and the four Track 5 test rows become unranked reference rows.
- Columns: board, bytes, transactions, inputs, worst-input op-cost %, hash iterations, dead weight,
  malleable bytes, bits, regime, rests-on, strict digest, preprint sensitivity, quantum figure, zero
  knowledge, status, set, vector manifest, rules version.
- Failed runs and history are public. Accepted code, encoders and arguments are MIT-licensed and
  become the next baseline.
- Layout: `stark/RULES.md`, `AGENTS.md`, `benchmark.json`, `statements/`, `calc/`, `submission/`.

## 10. Scope: what this board does not show

- No machine-checked soundness and no QROM bound.
- The powers-batching proof is internally reviewed only.
- Simulation extractability is assumed.
- M1 is not a pool. Replay is not prevented. Applications are out of scope.
- Groth16 rows remain size benchmarks, with curve strength as a separate column.

## 11. Open before opening

1. T0 does not exist. Today each statement has its own ROOT, so the baseline is one program per
   statement. One ROOT needs a prover change, new vectors and a rebuilt baseline.
2. Only 3 of the 24 transaction-bound statements are committed. The rest were kept in a cache.
3. The scorer, the encoder sandbox, the tamper generator and the packaged prover do not exist.
4. The baseline has not been run against the output profiles, the bit-flip sweep or the funding-output
   accounting.
5. G1 needs the maintainer's approval before any vector work.
6. Cap 3 and cap 7 have no proofs or calculator run yet. Prover determinism across thread counts is
   assumed, not checked.
