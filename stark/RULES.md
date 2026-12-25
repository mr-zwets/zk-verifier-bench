# STARK leaderboard rules (draft v2, 2026-12-09)

**Goal: the smallest sound STARK verifier on Bitcoin Cash.**

Status of this text. A draft. The scorer exists (`src/stark/`, `pnpm stark:score`) and the baseline
entry passes it. Where the code differs from this text or had to fill a gap: `DEVIATIONS.md`. Figures
marked *estimate* are arithmetic, not measurements. Every threshold is a proposal until the rules leave
draft.

**Who checks a rule.** Most rules are checked by the scorer. A rule marked *(review)* is checked by the
maintainer at review or when a PR comes in, because no machine check exists for it yet. A row that
breaks such a rule is declined or withdrawn (§8), whatever its score.

Words used below. A **run** is one statement, one proof and the transactions an entry builds for it.
The **verdict transaction** is the one whose outputs the statement binds. **Rejected** always means
rejected by Script.

## 1. Boards

A board is (category, tier, regime, floor). Boards are never merged. Each has its own directory.

| part | values |
|---|---|
| category | `private-spend`, `private-spend-blake3`, `general-program` (all open, §2) |
| tier | `fixed-proof`: pinned prover and wire format, the entry changes Script and layout only. `open-system`: the entry brings its own proof system and prover. |
| regime | `bch-2026`: today's rules, ranked. `txv5`: raised limits, separate board, not valid on BCH today and not node-checkable. |
| floor | `128` bits (ranked) and `100` bits (separate board) |

| regime | unlocking per input | op-cost per input | hash iterations per input | transaction |
|---|---|---|---|---|
| `bch-2026` | ≤ 10,000 B | ≤ (41 + unlocking) × 800 | ≤ ⌊(41 + unlocking) / 2⌋ | ≤ 100,000 B |
| `txv5` | ≤ 100,000 B (assumed) | same formula | same | ≤ 100,000 B |

`txv5` is the harness's existing `consensusTxv5` profile. `bch-spec` (base 10,000) is a sensitivity
column only. No limit raise is proposed or scheduled.

Only boards with at least one entry are shown. `AGENTS.md` lists them with their smallest entry.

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
- **Public set:** 24 statements with proofs, committed with a SHA-256 manifest (for a declared set, §2.3, made by the scorer with the pinned prover and cached with a manifest). With them: eight defective proofs of statement 0 (§6).
- **Fresh set:** 16 statements generated locally by the pinned prover from
  `seed = SHA-256("stark-fresh-v1" ‖ rules version ‖ SHA-256(plan.json) ‖ sorted code hashes)`.
  Changing the code changes the seed, so an entry cannot contain its own fresh proofs, nor a list of
  the defective proofs of its first fresh statement (§6).
  Any free change (a space in `plan.json`, one sat of fee, an equivalent opcode) also re-draws them, at
  the cost of 16 proofs. So an entrant can pick among draws. The fresh set stops baked proofs; it does
  not stop picking.
- **Promotion set:** before `reviewed`, the maintainer runs 100 more statements. Their seed also
  contains a BCH block hash mined after the entry was recorded, which the entrant cannot pick
  *(review: `--salt`; the block hash is chosen by hand)*.

The normative text (AIR-SPEC §3, FORMAT.md, the T0 definition) is copied into
`stark/statements/private-spend/` at a pinned commit.

### 2.2 `general-program` and `private-spend-blake3`

`general-program` = G1: one unchanged verifier checks runs of different programs for a small register VM.
Zero knowledge is declared but not required. Statement and vectors:
`stark/statements/general-program/SPEC.md`.

`private-spend-blake3` = M2: a private spend like the one of §2.1, with BLAKE3 instead of Poseidon2, a
tree of depth 20 and its own encoding of the public values. Zero knowledge is required. Statement and vectors: `stark/statements/private-spend-blake3/SPEC.md`.

Both have open-system entries only.

### 2.3 Fixed-proof parameter sets

A fixed-proof entry names one parameter set in `plan.json` `set`. The harness reads every parameter
from the set's verifying-key data, which the pinned prover writes. The entrant types no figure.

**Registered sets** have their vectors committed in the statement package: **Z128** (Plonky3
`0d80373`, p3b-v1, 24 queries, rate 2^-9, SHA-256, 32 B digests) with Merkle cap 0, 3, 5 or 7. λ_IOP is
128.06 (calculated).

**Declared sets are automatic.** An entry may declare any parameter set of the pinned prover's family
(`benchmark.json` `declaredSets`): rate, number of queries, PoW bits per site, Merkle cap and fold
schedule (fold arity, final-polynomial length), each within the family's range. The calculator covers
every shape of the range and agrees with the research calculator on it (checked on eleven sets,
`DEVIATIONS.md` §21.4). The layout-a′ generator has been run on one shape only: one arity-8 fold with
a final polynomial of 2^8, at rates 2^-9, 2^-10 and 2^-12 (one arity-16 run did not fit the op-cost
budget). For any other shape the entrant brings the script and its argument. The entry is listed, with
no rules change, when both hold:
1. the pinned calculator gives at least the board's floor (128 bits), with every round term shown
   (bits and theorem per round), and
2. the vectors regenerate with the pinned prover: the scorer makes the set's vk, its 24 public
   proofs and the defective proofs of statement 0 itself, once, and caches them (`<cache>/sets/`).
   Each proof must pass the reference verifier, and each defective proof must fail it.

For a declared set that a committed row uses, the maintainer records the hash of the set's manifest in
`stark/declared-sets.json` (`pnpm stark:vectors --declared <set> --record`). The export then checks a
row on a machine that has no prover and no cache.

- The name is canonical: `Z128+cap=<c>`, then only the keys that differ from Z128's defaults, in the
  order `lb, lf, arity, q, qpow, cpow, bpow`. Example: `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28`.
  The scorer refuses any other spelling and prints the canonical one.
- Ranges: PoW at most 28 bits per site (§7); rate at most 2^-12, because a 2^-12 proof needs about
  9 GB and the prover ceiling of §7 is 16 GB; cap 0 to 8; fold arity 2^1 to 2^4; final polynomial
  2^3 to 2^9; 1 to 64 queries. Zero knowledge, random codewords, salt, OOD and lookup PoW are fixed.
- A set below the floor fails G-security before any proof is made. A wider range, another prover or
  another hash is a rules PR.
- The calculator's figures are "calculated, not proved". A declared set changes what the written
  argument must cover (batching margin, PoW argument, bound argument). That is checked at review (§8),
  as for any entry.
- The calculator counts the PoW bits of the set. In a set such as the example above, 23 to 28 of the
  128 bits of the query and batch rounds are PoW. That the Script checks each site is tested by a
  defective proof per site (§6, a witness that is not ground); a site with 0 bits has no such case.
  The written PoW argument stays *(review)*.
- The 100-bit boards have no M1 set or family yet.

## 3. Entry

One directory, `stark/submission/<category>.<tier>.<regime>.<floor>/<id>/`. At most 64 files and 8 MB,
not counting the result files below. No symlinks and no hidden files (a name that starts with a dot):
the loader and triage both refuse them.

A PR may touch only its own entry directory. A PR must not add, change or remove `score.json`,
`fail.json` or `node-check.json` (the result files): only a maintainer run writes them, and the export
checks that a score describes the files, not who wrote it. Both rules, the limits above, and "no hidden
file" (a name that starts with a dot) are checked by `pnpm stark:triage <base-ref>` from git objects
alone, before any code of the entry runs (§9). A change to an entry that exists is accepted from its
entrant only; triage refuses it until the maintainer has checked that *(review)* and passes
`--own-entry`.

| file | content |
|---|---|
| `plan.json` | id, board, set, licence, code list with SHA-256, funding outputs, transaction graph |
| `code/*.hex` | every locking, redeem script and imported code blob. Public. |
| `encode.mjs` | pure function (proof bytes, public values, statement outputs) → the unlocking of every input, and the outputs of non-verdict transactions. Public source. The harness executes it in a sandbox. |
| `claims.json` | zero-knowledge flag, declared malleable pushes, deployment premises, optional reviewed baseline and diff, `models` and `nextStep` (below). Open-system: system, parameters, theorem per round, transcript order. |
| `ARGUMENT.md` | the written argument. Needed for review, not for listing. |
| `prover/` | open-system only: a deterministic prover as WASM or JavaScript. No native code, no containers. |

- `models`: every AI model that wrote or changed the entry or the entry it is based on, for example
  `["Claude Opus 5.6"]`; `[]` when none did. It decides who may review (§8). For entries scored before
  this field existed the maintainer's record is `stark/authorship.json`.
- `nextStep`: one concrete thing for someone else to try.

Triage refuses a new or changed entry without them. Whether `models` is complete is *(review)*. When an
entry of `authorship.json` changes, its own list takes over and the maintainer removes that line.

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
- Padding is allowed and counted. All-zero pushes are reported (column "all-zero pushes"; a PoW
  witness that happens to be 0 is counted there too).
- Tie-break: fewer inputs, then fewer transactions, then lower worst-input op-cost %, then earlier
  acceptance.
- Today's baseline (layout a′, 1 transaction, 12 inputs) is 98,690 B of transaction (measured,
  `grade-a.txt`). With its 12 funding outputs of 127 B it scores about 100,214 B (*estimate*). The
  100,000 B limit applies to each transaction, not to the score. Measured by the scorer: 100,340 B for
  the largest output profile (`DEVIATIONS.md` §16).

## 5. One command

```
pnpm stark:score stark/submission/<board>/<id>          # public + fresh, writes score.json
pnpm stark:score --fast stark/submission/<board>/<id>   # public set, light tampers, no prover, no score file
```

- Pinned toolchain: Node, libauth (with the harness's OP_DEFINE patch), the prover build, the
  calculator. Offline. `nice`, at most 8 threads, 16 GB, 60 minutes. The scorer enforces the prover's
  source hash, the calculator version, `nice`, the thread cap and the time limit. The Node version is
  recorded, not checked; the 16 GB limit and "offline" outside the encoder sandbox are *(review)*: the
  maintainer scores on the reference machine.
- Strangers' entries are scored in the strict sandbox (bubblewrap), in a disposable VM or CI runner
  *(review)*: the sandbox has no seccomp filter, and the JavaScript engine that runs the entry's code
  is the only barrier in front of the kernel (`DEVIATIONS.md` §21.3).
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
- In a transaction with two or more inputs, an input that spends a foreign coin (the same value, token
  and unlocking, a locking that is not the plan's) must be rejected by the other inputs.
- Mixing: replacing one input's unlocking, or one whole non-verdict transaction, with the same part
  of another run must be rejected at or before the verdict transaction.
- Tampers accepted by an earlier transaction are listed as "partial-check transactions" for review.

**G-reject.** The harness generates the tampers. The entry supplies none. A rejection counts only on
the limit-free consensus VM, so it is a failed check and not an exceeded limit. That VM stops an
evaluation at 100 times the regime's limits (op-cost, hash iterations, item length, stack depth); a
tamper that is only stopped there was not rejected by a check and fails the gate (G-chain too).
- *Proof level:* one value-changing mutation per p3b-v1 field instance (every opened value, salt,
  sibling, cap digest, final-polynomial coefficient and PoW witness, for every query). Lane mutations
  change the residue mod p. Full sweep on two runs; first and last unit of every section on the rest.
- *Statement level:* NF changed; an NF lane that is not below p; a valid proof for another tree; a
  valid proof for another set or cap; proof A with statement B.
- *Defective proofs:* proofs of a **true** statement that the pinned prover makes with one deviation
  and an otherwise honest run, so that the transcript is consistent and one check rejects each:

  | kind | the prover's deviation | the check that must reject it |
  |---|---|---|
  | `witness` (three trace cells) | one cell of the trace + 1; the public values stay | the constraint check at ζ |
  | `pow-batch`, `pow-commit`, `pow-query` | a PoW witness that does not meet the difficulty | the PoW check of that site |
  | `fold` | folds with β + 1 | the folded value against the final polynomial |
  | `deep` | batches the openings with α + 1 | the reduced opening against the committed codeword |

  They are made for public statement 0 (with the set) and, in a full run, for the first fresh
  statement. The prover writes them only if Plonky3's own verifier rejects each one; the harness uses
  them only if the reference verifier rejects each one for the reason named. An entry that accepts one
  fails the gate. No false statement is proved anywhere.

  A defective proof tests a check of the script only if the encoder encodes it as it encodes a valid
  proof: every value from the proof, every hint computed from them, no verdict of its own. An encoder
  that judges the proof and then writes another witness (zeroed hints, an empty table) makes inputs
  reject that do not hold the check, and the case no longer tells a script with the check from one
  without it. The gate cannot see this; it is *(review)*. For that review `score.json` names every
  input that rejects each defective proof (`gates.reject.defectiveProofInputs`); "every input" is the
  mark of an encoder that judges. See "What the gates do not show".
- *Transaction level:* verdict outputs changed (value, recipient, extra output, token); bit flips in
  every unlocking push; every pushed item one byte shorter and one byte longer; one more item under
  each input's stack; two pushed items of the same length exchanged (inside one input, and between two
  inputs at the same position).
- **Encoder rule.** The encoder must encode every shape-valid proof. A refusal, or a tamper that
  encodes to the same bytes as the valid run, fails the gate. Containers that are malformed by length
  are not shape-valid and are not in the tamper set.
- **Accepted bit flips and length changes** fail the gate unless `claims.json` lists the push as
  malleable with a reason. An accepted exchange of two items fails it unless both are listed. Listed
  bytes are a public column.

**G-standard.** Every transaction passes default relay policy: size, standard output types, push-only
unlockings, dust, and a fee of at least 1 sat/B. Dust is checked on the outputs of plan transactions
and on the plan's funding outputs.

**G-opcost.** Per input, op-cost ≤ budget and hash iterations ≤ limit, taking the larger of the
standard and consensus figures. Accounting is BCHN's, which charges OP_DEFINE bodies. No headroom is
required.

**G-security.** §7.

**What the gates do not show.** The gates catch mistakes, baked proofs and a removed check of the
kinds below. They do not establish soundness. Whether the script, not the encoder, checks every value
is *(review)*: that is why §8 keeps the record for reviewed rows.

A blind edit of a valid proof changes the Fiat–Shamir challenges. A script that keeps the transcript,
the Merkle paths, the binding of the outputs (CTX) and the pin of its inputs rejects every blind edit,
with or without its algebra. The defective proofs are there for that: their transcript is consistent.
What they cover and what they leave (the table per check is `DEVIATIONS.md` §24.3):

| check of a verifier | a case that only this check rejects |
|---|---|
| the constraint check at ζ | yes: `witness`, three cells per statement |
| each PoW check | yes: `pow-*`, one per site that has bits, if the encoder gives no verdict (below) |
| the folded value against the final polynomial | yes: `fold`, if the encoder gives no verdict (below) |
| the reduced opening (DEEP and batching arithmetic) | yes: `deep`, if the encoder gives no verdict (below) |
| one constraint among many (M1 has 53; a DAG that is not the whole AIR) | only if a changed cell violates nothing that is kept: each of the three cells gives 9 or 10 nonzero constraint values |
| a range check (NF lane < p, challenge sample < p, inverse hints), ζ outside the trace domain, unreduced-lane arithmetic | no |

So a script that drops the whole constraint check now fails G-reject. A script that drops a few
constraints or a range check can still pass every gate.

**The cases test a check only through an encoder that gives no verdict.** Until 2026-12-10 the encoder
of the two entries ran a model of the verifier and wrote another witness for a proof the model
rejected: zeroes for the partial sums, the table, the query indices and the hints, and Merkle paths
from empty digests. Every input then rejected a PoW case, also the query inputs, which hold no PoW
check, so those cases did not test the scripts (`DEVIATIONS.md` §25). That encoder now writes the
proof's values and the hints computed from them whatever its model says (bch-zk-verifiers
`modela.mjs` `encodeA`). No script byte changed, and every honest proof that was compared (77 and 73
proof files) encodes to the same bytes (`DEVIATIONS.md` §26). Measured in the scoring runs of both
entries, for public statement 0 and for the first fresh statement (`score.json`;
`src/stark/defect-owners.test.ts` pins it):

| defective proof | inputs that reject it |
|---|---|
| `witness` (three cells) | input 0, HEAD, which compares the constraint sum |
| `pow-batch`, `pow-commit`, `pow-query` | inputs 0 to 3: HEAD, CODE 1, CODE 2 and FIN, which each replay the transcript |
| `fold`, `deep` | every query input (baseline 4 to 11, candidate 4 to 9) |

These are the inputs that the owner tables name, and no other input rejects. What that gives
(*reasoned, not built*): a copy of one of these entries whose scripts check a PoW in none of the four
inputs accepts that case and fails G-reject; one that lost the check in some of the four still passes
the gate and shows a shorter list in `score.json`. The gate does not compare the list with the owner
table, and it cannot see whether another entry's encoder judges: both are *(review)*.

The encoder is the hole no gate closes. The encoder rule compares a tampered encoding with the honest
one and nothing more. An entry whose encoder checks the proof itself, and whose script checks the
outputs and one value that the encoder sets (a flag, or a tag over a constant of the script), rejects
every tamper and every defective proof and accepts every honest and fresh statement, at a few hundred
bytes (*estimate*; not built). No test that only sees the entry's own encodings can tell it from a
verifier. Such rows are candidates until they are reviewed, and a row without an owner table is
declined (§8).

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
- **Preprints** are a labelled sensitivity column and never ranked. DKT26 is computed. BCHKS25 is not
  computed yet; the column says so.
- **Every round term is shown**: bits and theorem per round, the decoding regime, the PoW bits per
  site and the FRI parameters go into `score.json` and the exported row. A report without them fails
  G-security.
- **Bits.** λ = min(λ_IOP, 4h). λ_IOP is the minimum over rounds. The 128 board needs h ≥ 32 and the
  100 board h ≥ 25. Shorter digests are refused. Shown columns: the strict digest figure (127.21 for
  h = 32) and generic quantum collision search (about 85 bits for SHA-256).
- **Grinding.** Bits count only in the round whose challenge follows the PoW, at most 28 per site
  (the calculator refuses more). The nonce must be hashed with the full transcript state and checked in
  Script, and a written argument must say the PoW does not amortize across proofs or sites *(review)*.
- **Prover ceiling.** 10 minutes, 16 GB and 8 threads per proof on the reference machine.
- **Zero knowledge.** Declared as `yes`, `no` or `not at this pin`. The calculator checks the hiding
  budget (random codewords against openings) and salt ≥ 128 bits. No bits are credited. Label: "by
  construction; FRI-layer hiding open".
- **Open-system.** `claims.json` names a calculator module, every input above, the theorem per round and
  the transcript order. Two calculator modules are currently wired: `fri-deep` (`stark/calc/stark_bits.py`)
  and `whir-crs` (`stark/calc/whir_bits.py 0.4.0-draft`, currently labelled `experimental, unreviewed` until
  independently audited under `REVIEW.md` `R1`). Other proof systems (STIR, another field, etc.) need a
  calculator module first; until then the row shows "no calculator". Open-system rows remain claimed and
  unranked until independently reviewed (§8).

## 8. Review statuses

The values are the harness's existing `ReviewStatus`.

| status | meaning |
|---|---|
| `unreviewed` | All gates pass. Fixed-proof rows are listed in score order with this label, as candidates (below). Open-system rows are listed as claimed and unranked, because nothing automatic ties declared parameters to the Script. |
| `reviewed` | The requirements below are met. Only a reviewed row can hold a board's record and enter its history. |
| `withdrawn` | By the entrant, or by the maintainer with a public reason (an open finding, or an honest proof that does not fit). Never ranked. The row stays. |
| `declined` | The maintainer declined to review the row, with a public reason (for example no owner table, or a removed check without an owner). Never ranked. The row stays. A changed entry starts again as `unreviewed`. |

A reviewed status pins the SHA-256 of the entry's files. When they change the row shows as
`unreviewed` again.

**Decided by the maintainer (2026-12-09):** unreviewed fixed-proof rows may be listed and ordered, as
**candidates**. Only a reviewed row can hold a board's record. No page and no export may present an
unreviewed row as the record or as sound. So the site's headline shows the board's record (the best
reviewed row) or says that there is none; it never shows the smallest unreviewed row in its place. In
the export a candidate has `candidate: true`; its `rank` is its place in the order of listed rows and
nothing more; the board's `record` is null or a reviewed row.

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
6. One reviewer independent of the building pipeline: a person, or an AI model that is not one of the
   models that wrote or changed the entry. An AI reviewer needs no supervising human. It works in its
   own session from the published files, without unpublished notes from the authors; `ARGUMENT.md`,
   the owner table and pre-audit reports are claims to check, not evidence. The report names the reviewing model and every model that worked on the entry; if the authoring models are not
   known, an AI review does not count. Constructive only: no exploits are built or searched for.
7. The promotion set passes, and a stock BCHN run (`testmempoolaccept` and block connect) agrees
   with libauth on verdicts and bytes. This runs on the maintainer's machine. *(review)*: the BCHN run
   is `pnpm stark:node-check` (`DEVIATIONS.md` §22); the export shows its result in the row
   (`nodeCheck`) only when it was made for the entry's files and score as they are. BCHN reports no
   per-input op-cost, so op-cost agrees by acceptance only. A statement that pays a token runs on the node with the rig's token
   category and a proof of its own, so its sizes are compared and its op-cost is not. The maintainer
   picks the block hash of the promotion salt by hand.

Any change to code, parameters or premises returns the row to `unreviewed`.

Bounding the work:
- Review is queued only for entries that would rank in a board's top 3.
- An entry may name a reviewed baseline and the changed files. Only the diff and the affected owners
  are re-checked.
- A missing owner table is declined, not repaired.

## 9. Publication and operations

- Entry by PR. The order is fixed: triage, then the scorer in the strict sandbox, then the maintainer.
  1. `pnpm stark:triage <base-ref> --head <pr-ref>`, run from a clean checkout of the base, on the
     fetched ref. It reads git objects only and never checks the PR out. Exit 1: the PR is refused and
     nothing of it is run.
  2. Only the entry directory is taken into the base checkout
     (`git restore --source <pr-ref> -- stark/submission/<board>/<id>`), so the harness that scores is
     the base's. Then `pnpm stark:score`, in the strict sandbox, in a disposable VM (§5).
  3. A candidate failure closes the PR.
- Setup scripts from entries are never run. At most 3 open PRs per account per board.
- A hosted check (`.github/workflows/stark-pr-gate.yml`) runs triage and a fast score on a pull request. It
  is advisory: it runs the pull request's own copy of the harness and may fall back to the weak sandbox,
  so it does not meet the conditions below and replaces none of these steps. The maintainer runs them by hand *(review)*: steps 2 and 3 and the
  PR limit have no machine check. A hosted job may replace a step only if it runs step 1 from the base
  branch's code and runs entry code only after step 1 passes and only in the strict sandbox.
- Only maintainer runs write `results.json`. The site renders it. The five hard-coded rows go: the
  M1 row becomes the baseline entry, and the four Track 5 test rows become unranked reference rows.
- Columns: board, bytes, transactions, inputs, worst-input op-cost %, hash iterations, all-zero pushes,
  malleable bytes, bits, round terms, regime, rests-on, strict digest, preprint sensitivity, quantum
  figure, zero knowledge, status, node check, set (registered or declared), vector manifest, rules version, and
  warnings (for example "the size depends on the proof": the score is then the largest of the sampled
  runs, not a bound).
- Failed runs and history are public *(not exported yet; the maintainer publishes them by hand)*.
  Accepted code, encoders and arguments are MIT-licensed and become the next baseline.
- Layout: `stark/RULES.md`, `AGENTS.md`, `benchmark.json`, `statements/`, `calc/`, `submission/`.

## 10. Scope: what this board does not show

- No machine-checked soundness and no QROM bound.
- The powers-batching proof is internally reviewed only.
- Simulation extractability is assumed.
- M1 is not a pool. Replay is not prevented. Applications are out of scope.
- Groth16 rows remain size benchmarks, with curve strength as a separate column.

## 11. Open

1. Triage (task 16) is a local command, `pnpm stark:triage`; the hosted check is advisory (§9), so closing a
   failed PR and the per-account PR limit are done by hand. The BCHN run (task 15) is built for plans
   of one transaction without a baked token category.
2. No row is reviewed. The baseline lacks an independent reviewer, the promotion set and a bound on
   per-input op-cost (measured: worst input 91.01 % of the budget). Its BCHN run agrees on the 40 runs of
   its score (`DEVIATIONS.md` §22); the promotion set, once it exists, needs the run again.
3. G1 was opened on 2026-12-14; its statement and vectors have no independent review.
4. Prover determinism is checked at 1, 3, 4 and 6 threads on one machine and one compiler, not across
   compilers.
5. No case exists for a range check, for ζ inside the trace domain, or for one constraint among many
   (§6). The encoder-side hole has no test at all: whether an entry's encoder gives no verdict is
   *(review)*, helped by the list of rejecting inputs in `score.json`.

**Decided by the maintainer (2026-12-10).** These were open here before:
- The prover's `defects` command and its defective proofs of true statements are accepted as
  rejection vectors (§6). No false statement is proved, and nothing is built to be accepted.
- The foreign-coin case of G-chain stands (§6).
- The rules version `draft-v2` stands.
- Unreviewed rows are listed as candidates, ordered by size, and only a reviewed row holds the record
  (§8).

**Done (2026-12-10).** The encoder of the baseline and of the candidate no longer judges a proof
before it encodes it, both entries were exported, scored and node-checked again, and `score.json`
names the inputs that reject each defective proof (§6, `DEVIATIONS.md` §26).
