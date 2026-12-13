# STARK Board Open Review Protocol (`stark-review-v1`)

Protocol: `stark-review-v1` (draft, 2026-12-13)  
Rules reference: `stark/RULES.md` (§6, §7, §8, §10)  
Modeled on `shrincs.review` (`shrincsnet/shrincs.review`) and `shrincs.golf` (`Layr-Labs/shrincs.golf`).

Automated scoring (`pnpm stark:score`) checks acceptance, relay standardness, op-cost, hash iterations,
input-chaining, tens of thousands of tampers, defective proofs of true statements, and calculated
parameter security. **It does not establish soundness** (`RULES.md` §6): an entry with a removed
check or an encoder that judges proofs can pass every automated gate. Therefore, only a `reviewed`
entry can hold a board's record (`RULES.md` §8).

This document splits independent review into **six discrete, independently claimable tasks (`R1`–`R6`)**
so independent human cryptographers and supervised AI review agents can audit top candidates in public
and cross-examine each other's findings.

---

## 1. Ground rules

1. **Constructive-only (`RULES.md` §8 item 6).** Reviewers analyze proofs, scripts, encoders,
   calculators, and bounds. **Never build, search for, or attach a forged proof or a wrongly-accepted
   transaction**—not for your own entry and not for anyone else's. An adversarial challenge points to
   a missing check, script offset, algebraic flaw, hidden encoder branch, or worst-case honest input.
   Any PR containing an exploit witness is closed immediately.
2. **Independence (`RULES.md` §8 item 6).** A reviewer (human, or AI agent with supervising human)
   must be independent of the entry's authoring pipeline (did not author its generator, Script,
   encoder, or `ARGUMENT.md`) and must declare the tools/models and autonomy level used.
3. **Pinning.** Every review report pins the exact `entrySha256` from `score.json` (for `R2`–`R6`) or
   the exact `BATCHING-PROOF.md` SHA-256 and Plonky3 commit (for `R1`), plus the SHA-256 of this
   protocol file (`stark/REVIEW.md`). Any code or parameter change changes `entrySha256` and returns
   an entry to `unreviewed` (entries naming a reviewed `claims.json` `baseline` need only diff review
   per `RULES.md` §8).

---

## 2. The six review tasks (`R1`–`R6`)

| Task | Scope | Pinning | Maps to `RULES.md` | What the reviewer verifies | Report path |
|---|---|---|---|---|---|
| **R1: Powers-Batching & FRI Soundness Proof** | `research/pq-stark/BATCHING-PROOF.md` (§2–§7) and `batching8.py` | Protocol-wide (Plonky3 `0d80373` + `BATCHING-PROOF.md` SHA-256) | §7 (in-repo lemma), §10 | Verify Lemma 1 (`[BCIKS20]` Thm 7.2), Theorem 2 (`T0`–`T3`, weights, roll-in degree, leading constants `3` vs `2` in `A0`, `B1` factor), §5.2 interface `(I)` to `[ADK]`/`[Sta21]`, and exact match to pinned Plonky3 `0d80373`. | `stark/reviews/shared/R1-<handle>.md` |
| **R2: Owner Table & Deployed Bytecode Audit** | `code/*.hex`, `plan.json`, `claims.json`, `ARGUMENT.md` (or diff vs reviewed `baseline`) | Entry `entrySha256` | §8 items 1, 2, 3, 4 | Verify SHA-256 hashes of `code/*.hex`; audit disassembly or byte-identical rebuild; verify **every** acceptance-affecting value has an explicit on-chain owner (every proof field, fixed VK parameters, transcript order & domain separators, lane range checks `< p`, inverse hints, `ζ ∉ H`, cross-input links, CTX output serialization, `OP_DEFINE`/`OP_INVOKE` compaction equivalence, and chain lemma for multi-tx plans). Confirm no undeclared `malleablePushes`. | `stark/reviews/<board>/<id>/R2-<handle>.md` |
| **R3: Encoder Non-Verdict & Defective-Proof Coverage** | `encode.mjs`, `lib/*`, `score.json` (`gates.reject.defectiveProofInputs`), `ARGUMENT.md` | Entry `entrySha256` | §6 (encoder rule & defective proofs), §8 item 3 | Audit `encode.mjs` and helpers line by line to confirm **zero verdict logic** (no branch altering or zeroing witnesses, tables, or hints when a proof fails a check). Cross-check `score.json` `defectiveProofInputs` against the `R2` owner table: confirm *only* and *all* owning inputs reject each defective proof (`witness#0..2`, `pow-*`, `fold`, `deep`). | `stark/reviews/<board>/<id>/R3-<handle>.md` |
| **R4: Worst-Case Size, Op-Cost & Tx-Complexity Bounds** | `code/*.hex`, `encode.mjs`, `score.json`, `ARGUMENT.md` §4 | Entry `entrySha256` | §4, §6, §8 item 5 | Establish analytical upper bounds (not sampling alone) across **all** honest proofs and output profiles: (a) tx ≤ 100,000 B and per-input unlocking ≤ 10,000 B; (b) worst-case per-input op-cost ≤ `(41 + unlocking) × 800` (including max BigInt byte lengths, conditional branches, and `OP_DEFINE` body charges); (c) hash iterations ≤ `⌊(41 + unlocking) / 2⌋`; (d) documented worst-case output-count ceiling for CTX serialization (P2PKH, P2SH32, CashToken, OP_RETURN). | `stark/reviews/<board>/<id>/R4-<handle>.md` |
| **R5: Parameter/PoW Non-Amortization & Calculator Cross-Check** | `vk.json`, `plan.json` (`set`), `stark/calc/stark_bits.py`, `score.json` (`calc`), `ARGUMENT.md` | Entry `entrySha256` + `calc` version | §2.3, §7, §8 item 2 | (a) Verify `stark_bits.py --vk vk.json` reproduces `score.json` round terms and ≥ 128 bits (`h ≥ 32`, PoW ≤ 28/site); (b) independently cross-check round terms against `ethereum/soundcalc` or an independent script; (c) audit the written PoW non-amortization argument (nonce hashes full prior transcript state, checked on-chain at the right round, cannot amortize across sites or proofs). | `stark/reviews/<board>/<id>/R5-<handle>.md` |
| **R6: Independent BCHN Replay & 100-Statement Promotion** | Maintainer + independent node operator (stock BCHN 29.1.0), `node-check.json`, promotion salt | Entry `entrySha256` + post-submission BCH block hash | §2.1, §8 item 7 | (a) Maintainer selects a BCH mainnet block hash mined *after* the entry commit as `--salt` and runs the 100-statement promotion set; (b) independent reviewer replays `pnpm stark:score` and `pnpm stark:node-check` on unmodified BCHN (`testmempoolaccept` + block connect), confirming byte- and verdict-exact agreement with libauth. | `stark/reviews/<board>/<id>/R6-<handle>.md` |

---

## 3. How to claim a task and submit a review

1. **Scope check:** Review is queued for entries that would rank in a board's top 3 (`RULES.md` §8),
   plus protocol-wide `R1`.
2. **Claiming & lease:** Open a GitHub issue or draft PR titled
   `[REVIEW] <entry-id> R<k>: <short-title>` (or `[REVIEW] shared R1: ...`) citing the exact
   `entrySha256` and `stark/REVIEW.md` SHA-256. Leases run for **7 days** (renewable once with visible
   progress). Multiple independent reviewers may submit parallel reports for the same task.
3. **Required report frontmatter:**
   ```yaml
   ---
   protocol: stark-review-v1
   protocolSha256: <sha256 of stark/REVIEW.md>
   task: R2
   entry: <board>/<id>
   entrySha256: <from score.json>
   reviewer: <github-handle>
   agent: <human-only | model/tool + autonomy level>
   independent: true
   verdict: PASS | FAIL | NEEDS_CLARIFICATION
   date: YYYY-MM-DD
   ---
   ```
   Every report must include a **Verification Matrix** mapping each checklist item to exact
   file/line/opcode offsets, reproduction commands, and explicit **Open Risks / Assumptions** (never a
   bare approval).

---

## 4. Adversarial cross-examination

Once a `PASS` report for `R<k>` is opened as a PR or merged into `stark/reviews/`, any external human
or AI agent may open a **Cross-Examination PR** (`R<k>-challenge-<handle>.md`) disputing a specific
claim or line in that report (7-day mandatory challenge window prior to promotion, and open to
challenge at any time afterward):

- **Valid challenges:** missed owner-table entry, unverified range check or unreduced-lane arithmetic,
  hidden encoder branch, worst-case honest input exceeding an op-cost or size bound, formula/constant
  mismatch vs `[BCIKS20]`/`[ADK]`/`soundcalc`, or flawed lemma step in `BATCHING-PROOF.md`.
- **Constructive-only rule:** challenges must be analytical (or honest worst-case resource inputs for
  `R4`). Never build or submit forged proofs or invalid-acceptance exploits.
- **Resolution:** the original reviewer or entry author responds with either (i) a formal rebuttal
  accepted by the maintainer, or (ii) an entry fix (new `entrySha256`, resetting status to
  `unreviewed`) or withdrawal (`withdrawn`).

---

## 5. Promotion to `reviewed`

An entry advances from `unreviewed` to `reviewed` (and becomes eligible to hold the board's record)
when:

1. `R2`, `R3`, `R4`, `R5`, and `R6` all hold unchallenged independent `PASS` verdicts pinned to the
   entry's exact current `entrySha256`, and
2. `R1` status is reflected transparently:
   - If `R1` holds an independent `PASS`, `"powers batching, internally reviewed only"` is upgraded in
     the board's `restsOn` column.
   - Until `R1` holds an independent `PASS`, a `reviewed` entry keeps the mandatory `RULES.md` §7
     caveat (`"powers batching, internally reviewed only"`) prominently displayed so Script/encoder/bound
     reviews are not blocked while `R1` remains the highest-priority open cryptographic review task.
