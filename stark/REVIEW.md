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
so independent cryptographers and AI review agents can audit top candidates in public
and cross-examine each other's findings.

---

## 1. Ground rules

1. **Constructive-only (`RULES.md` §8 item 6).** Reviewers analyze proofs, scripts, encoders,
   calculators, and bounds. **Never build, search for, or attach a forged proof or a wrongly-accepted
   transaction**—not for your own entry and not for anyone else's. An adversarial challenge points to
   a missing check, script offset, algebraic flaw, hidden encoder branch, or worst-case honest input.
   Any PR containing an exploit witness is closed immediately.
2. **Independence (`RULES.md` §8 item 6).** A reviewer (a person or an AI agent) must be independent
   of the entry's authoring pipeline (did not author its generator, Script, encoder, or
   `ARGUMENT.md`) and must declare the tools/models and autonomy level used. An AI reviewer needs no
   supervising human, but its model must not be one that wrote or changed the entry, and it must work
   in its own session from the published files, without unpublished notes from the authors;
   `ARGUMENT.md`, the owner table and pre-audit reports are claims to check, not evidence. If the
   authoring models are not known, an AI review does not count.
3. **Pinning.** Every review report pins the exact `entrySha256` from `score.json` (for `R2`–`R6`), or
   the exact `BATCHING-PROOF.md` SHA-256 and Plonky3 commit (for fixed-proof `R1`) / `stark/calc/whir_bits.py`
   SHA-256 (for open-system WHIR `R1`), plus the SHA-256 of this protocol file (`stark/REVIEW.md`). Any code
   or parameter change changes `entrySha256` and returns an entry to `unreviewed` (entries naming a reviewed
   `claims.json` `baseline` need only diff review per `RULES.md` §8).

---

## 2. The six review tasks (`R1`–`R6`)

| Task | Scope | Pinning | Maps to `RULES.md` | What the reviewer verifies | Report path |
|---|---|---|---|---|---|
| **R1: Protocol Soundness & Calculator Foundations** | *Fixed-proof FRI:* `research/pq-stark/BATCHING-PROOF.md` (§2–§7) & `batching8.py`. *Open-system WHIR:* `stark/calc/whir_bits.py` (`0.4.0-draft`, experimental/unreviewed) vs `[BCIKS20]` Thm 7.4 & `[ACFY25]` Thm 4.8/5.1/5.6/Lem 5.3/5.5 (no `BATCHING-PROOF.md` dependency). | Protocol-wide (Plonky3 `0d80373` + `BATCHING-PROOF.md` SHA-256; or `whir_bits.py` SHA-256) | §7 (in-repo lemma / open-system calculator), §10 | *Fixed-proof:* verify Lemma 1 (`[BCIKS20]` Thm 7.2), Theorem 2 (`T0`–`T3`, weights, roll-in degree, leading constants `3` vs `2` in `A0`, `B1` factor), §5.2 interface `(I)` to `[ADK]`/`[Sta21]`, and exact match to pinned Plonky3 `0d80373`. *Open-system WHIR:* audit `whir_bits.py` Johnson list-size union bounds, binary-fold induction vs `multifoldConservative`, OOD/combine lemmas, and ZK hiding check. | `stark/reviews/shared/R1-<handle>.md` |
| **R2: Owner Table, Deployed Bytecode & Open-System AIR⇒M1 Audit** | `code/*.hex`, `plan.json`, `claims.json`, `ARGUMENT.md` (or diff vs reviewed `baseline`); *open-system adds* `prover/` source/WASM | Entry `entrySha256` | §8 items 1, 2, 3, 4 | Verify SHA-256 hashes of `code/*.hex`; audit disassembly or byte-identical rebuild; verify **every** acceptance-affecting value has an explicit on-chain owner (every proof field, fixed VK/domain parameters, transcript order & domain separators, lane range checks `< p`, inverse hints, `ζ ∉ H`, cross-input links, CTX output serialization, `OP_DEFINE`/`OP_INVOKE` compaction equivalence, and chain lemma for multi-tx plans). Confirm no undeclared `malleablePushes`. *Open-system additionally verifies:* AIR ⇒ M1 relation equivalence (Poseidon2 constants, 30-level Merkle + nullifier), zero-knowledge blinding/simulator claims, and deterministic WASI/JS prover equivalence. | `stark/reviews/<board>/<id>/R2-<handle>.md` |
| **R3: Encoder Non-Verdict & Defective-Proof Coverage** | `encode.mjs`, `lib/*`, `score.json` (`gates.reject.defectiveProofInputs`), `ARGUMENT.md` | Entry `entrySha256` | §6 (encoder rule & defective proofs), §8 item 3 | Audit `encode.mjs` and helpers line by line to confirm **zero verdict logic** (no branch altering or zeroing witnesses, tables, or hints when a proof fails a check). Cross-check `score.json` `defectiveProofInputs` against the `R2` owner table: confirm *only* and *all* owning inputs reject each defective proof (*fixed-proof:* `witness#0..2`, `pow-*`, `fold`, `deep`; *open-system WHIR:* `witness`, `pow`, `tree1-final`, plus verify whether additional protocol checks such as R1/query PoWs or Tree 0 fold have sufficient owner/defect coverage). | `stark/reviews/<board>/<id>/R3-<handle>.md` |
| **R4: Worst-Case Size, Op-Cost & Tx-Complexity Bounds** | `code/*.hex`, `encode.mjs`, `score.json`, `ARGUMENT.md` §4, `tools/stark-opcost-bounds.mjs` | Entry `entrySha256` | §4, §6, §8 item 5 | Establish analytical upper bounds (not sampling alone) across **all** honest proofs and output profiles: (a) tx ≤ 100,000 B and per-input unlocking ≤ 10,000 B; (b) worst-case per-input op-cost ≤ `(41 + unlocking) × 800` (including max BigInt byte lengths, conditional branches, `OP_DEFINE` body charges, and for open-system WHIR: worst-case `MERKLE_PRUNED` sibling counts, active `PAD_2..PAD_5` budget padding, and `SQZ_EF` rejection-sampling retry headroom); (c) hash iterations ≤ `⌊(41 + unlocking) / 2⌋`; (d) documented worst-case output-count ceiling for CTX serialization (P2PKH, P2SH32, CashToken, OP_RETURN). | `stark/reviews/<board>/<id>/R4-<handle>.md` |
| **R5: Parameter/PoW Non-Amortization & Calculator Cross-Check** | *Fixed-proof:* `vk.json`, `plan.json` (`set`), `stark/calc/stark_bits.py`; *Open-system:* `claims.json` (`openSystem`), `stark/calc/whir_bits.py`; plus `score.json` (`calc`), `ARGUMENT.md` | Entry `entrySha256` + `calc` version | §2.3, §7, §8 item 2 | (a) Verify `stark_bits.py --vk vk.json` (or `whir_bits.py` for open-system WHIR) reproduces `score.json` round terms and ≥ 128 bits (`h ≥ 32`, PoW ≤ 28/site), and confirm every declared parameter matches the deployed CashVM bytecode; (b) independently cross-check round terms against `ethereum/soundcalc` or an independent script; (c) audit the written PoW non-amortization argument (nonce hashes full prior transcript state, checked on-chain at the right round, cannot amortize across sites or proofs). | `stark/reviews/<board>/<id>/R5-<handle>.md` |
| **R6: Independent BCHN Replay & 100-Statement Promotion** | Maintainer + independent node operator (stock BCHN 29.1.0), `node-check.json`, promotion salt | Entry `entrySha256` + post-submission BCH block hash | §2.1, §8 item 7 | (a) Maintainer selects a BCH mainnet block hash mined *after* the entry commit as `--salt` and runs the 100-statement promotion set (including WASI prover determinism verification for open-system entries); (b) independent reviewer replays `pnpm stark:score` and `pnpm stark:node-check` on unmodified BCHN (`testmempoolaccept` + block connect), confirming byte- and verdict-exact agreement with libauth. | `stark/reviews/<board>/<id>/R6-<handle>.md` |

### Active review candidates & internal pre-audit dossiers (not independent)

> **Scope of the Lean results (2026-12-24), overrides stronger wording below:** "Certified" means the deployed bytes are hash-locked and run in the Lean VM model. Only `whir-m1-d13-v2` is checked against a separate specification throughout. For `minivm-v3` (50 of 90 functions), `d28-p2-1tx-cap5` (constraint evaluation missing) and `whir-m2-blake3` (42 of 132 functions; constraint evaluation, folds and input roles missing) this holds in part. Role theorems show that valid data is accepted; the reverse is proved for some checks only. Lean does not replace reading the role, Merkle, folding and transcript code.

> **1-Command Lean 4 Machine-Checked Baseline (All 4 Active Candidates + Withdrawn `minivm-v2` Certified + End-to-End `minivm-v3` AIR-to-Bytecode Bridge):** Before starting an independent review, run **`./formal/gate/verify-lean-gate.sh`** from the `zk-verifier-bench/` root. It runs a zero-tolerance banned-token scan (`0 sorry`, `0 native_decide`, `0 custom axioms` across `119` `.lean` files), builds `formal/{soundness,cashvm,air,gate}`, audits **`#print axioms` across 1,417 gate checks** (`61` soundness + `710` CashVM + `114` Layer 3 `AIR ⇒ G1/M1` + `12` `CheckWhirD13V2` + `103` `CheckMiniVmV2` + `134` `CheckMiniVmV3` + `123` `CheckPlonky3D28` + `160` `CheckWhirM2Blake3`), and verifies **`235/235` bit-exact parity** between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`. **All 4 active STARK board leaders** (`41,605 / 41,605 B` total deployed bytecode, `440 / 440` `OP_DEFINE` functions + `blob2`, plus withdrawn `minivm-v2` at `8,904 B` / `83/83` kept as a regression fixture) are directly certified at **`100.0%` deployed bytecode**: `whir-m1-d13-v2` (`116/116`, `9,598 B`), `minivm-v3` (`90/90`, `9,037 B`, including bidirectional 512-bit SWAR `progCtlCheck` and the end-to-end deployed-bytecode → `Air.MiniVmG1V3` → `G1Run` bridge), `d28-p2-1tx-cap5` (`102/102`, `8,172 B`), and `whir-m2-blake3` (`132/132` + `blob2`, `14,798 B`).
>
> **Layer 3 `AIR ⇒ Statement` Formal Soundness Findings (`formal/air/`, 114 theorems + `gate/MiniVmV3AirBridge.lean`):**
> - **`whir-m1-d13-v2` (`Air/PrivateSpendM1.lean`):** **100% sound, 100% complete, zero under-constrained active cells** (`whir_m1_trace_uniquely_determined` proves all `96 × 32 = 3,072` active trace entries are uniquely determined by the M1 witness; `poseidon2_plonky3_test_vector` checks Plonky3's normative vector bit-for-bit in the kernel).
> - **`minivm-v2` (`Air/MiniVmG1.lean`):** **Genuine under-constrained edge case found and proved in `SHR2` (`op = 11`)!** Constraints C5/C6 (`valSrc - 4*res ∈ {0,1,2,3} mod P`) omit a range check on `res`, allowing mod-$P$ wrap-around (`4*res + 3 ≥ P`, i.e., `res ≥ (P-1)/4 = 4611686017353646080`) on arbitrary programs (`shr2_wraparound_counterexample` constructs an explicit 64×32 trace satisfying all 62 constraints for `SHR2 r0, r1; HALT`). **All 4 shipped `G1` benchmark programs remain provably sound:** `fibonacci_loop` and `hash_preimage_chain` have no `SHR2` (`air_satisfies_implies_g1_valid_of_no_shr2`), and `rollup_transfer` / `escrow_settle` only use `SHR2` in `k ≤ 31` shift chains ending in `ASSERT_Z` (`shr2_chain_to_zero_no_wraparound` proves zero wrap-around and exact floor division at every step). All other 12 opcodes and control flow are 100% sound and complete. See `MINIVM-V2-DOSSIER.md` §3 for full details.
> - **`minivm-v3` (`Air/MiniVmG1V3.lean` + `CashVM/MiniVmV3CertAir*.lean` + `gate/MiniVmV3AirBridge.lean` + `gate/CheckMiniVmV3.lean`):** replaces `minivm-v2` and **closes the AIR-to-bytecode gap end-to-end in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, `0 custom axioms`)**. `CashVM/MiniVmV3Cert.lean` + `formal/gate/CheckMiniVmV3.lean` directly certify **100.0% of the deployed `minivm-v3` bytecode** (`9,037/9,037 B`, `70 B` `R.hex` + `8,967 B` `blob1.hex`, `90/90` `OP_DEFINE` functions, 4-input covenant pinning & dispatch, all 5 bidirectional `iff`s including the 40-byte 512-bit SWAR `progCtlCheck` enforcing `w_k < 1024 ∧ w_k % 16 ≤ 12` for all 32 program control words, and `ROLE_HEAD` `CTX` loop). `CashVM/MiniVmV3CertAir*.lean` + `formal/gate/MiniVmV3AirBridge.lean` directly prove that executing deployed `mv3FnBody_83` (`EVAL_AIR`, `1,288 B`, 985 ops, constraints `0..61`) followed by deployed `mv3FnBody_87.extract 361 431` (`ROLE_HEAD` 22-digit-check loop, `70 B`, 47 ops, constraints `62..83`) computes the exact `EF3` Horner fold of all 84 `Air.MiniVmG1V3.minivmV3AirConstraints` (`minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3`), and compose this with deployed `progCtlCheck` and `Air.MiniVmG1V3.v3_air_implies_g1_run` into a single end-to-end theorem (`miniVmV3_e2e_air_bridge` / `minivmV3_deployed_bytecode_implies_g1_run`) establishing `G1ProgValid` and exact floor-division `G1Run` for every valid `G1` program. See `MINIVM-V3-DOSSIER.md` §3.
>
> Independent `R1`–`R6` review (spec equivalence, calculator audit, encoder non-verdict, and promotion replay) is still required for promotion (`RULES.md` §8).

#### Active top candidates awaiting independent `R1`–`R6` review

| Candidate | Board | Score | Shape | Stock BCHN v29.1.0 | `entrySha256` (prefix) | Pre-Audit Dossier |
|---|---|--:|---|---|---|--|
| **`whir-m1-d13-v2`** | `private-spend.open-system.bch-2026.128` | **`35,925 B`** | 1 tx, 4 inputs, ZK (`B1`–`B3`), 1-rd WHIR (`Q0=17`), **100% Lean 4 (`116/116`)** | `40/40` ok, `80/80` tampers refused, **`9.12 ms`** median | `48f408be...` | [`WHIR-D13-V2-DOSSIER.md`](reviews/pre-audit/WHIR-D13-V2-DOSSIER.md) |
| **`minivm-v3`** | `general-program.open-system.bch-2026.128` | **`36,256 B`** | 1 tx, 4 inputs, 4-prog G1 zkVM (exact `SHR2` + SWAR `progCtlCheck`), **100% Lean 4 (`90/90` + AIR bridge)** | `40/40` ok, `87/87` tampers refused, **`9.52 ms`** median | `b5bb3cbe...` | [`MINIVM-V3-DOSSIER.md`](reviews/pre-audit/MINIVM-V3-DOSSIER.md) |
| **`d28-p2-1tx-cap5`** | `private-spend.fixed-proof.bch-2026.128` | **`75,297 B`** | 1 tx, 8 inputs, Plonky3 FRI (`cap=5`, `q=17`), **100% Lean 4 (`102/102`)** | `40/40` ok, `98/98` tampers refused, **`27.52 ms`** median | `5c5a2aef...` | [`d28-p2-1tx-cap5-addendum.md`](reviews/pre-audit/d28-p2-1tx-cap5-addendum.md), [`R4-d28-p2-bounds.md`](reviews/pre-audit/R4-d28-p2-bounds.md) |
| **`whir-m2-blake3`** | `private-spend-blake3.open-system.bch-2026.128` | **`89,161 B`** | 1 tx, 11 inputs, **Zero-Poseidon** (unmodified BLAKE3 + SHA-256), ZK, **100% Lean 4 (`132/132` + `blob2`)** | `40/40` ok, `149/149` tampers refused, **`20.23 ms`** median | `faa30bb4...` | [`ARGUMENT.md`](submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3/ARGUMENT.md) |

*Superseded / reference entries on disk (not primary review targets): `whir-m1-d13` (`38,586 B`, 5 inputs) and `whir-m1-v2` (`52,311 B`, 6 inputs) are superseded by `whir-m1-d13-v2`; `minivm-v2` (`35,595 B`, 4 inputs) is withdrawn because its `SHR2` is not exact floor division for every program, and `minivm-v1` (`38,631 B`, 5 inputs) is withdrawn for the same reason; both are replaced by the unreviewed prototype `minivm-v3`; `b28-p1-1tx-cap5` and `layout-a-1tx-cap5` are superseded by `d28-p2-1tx-cap5`.*

#### Internal pre-audit reference reports (not independent)

The following internal pre-audit reports live under `stark/reviews/pre-audit/` as starting points for independent reviewers (they do **not** satisfy `RULES.md` §8 independence):

- **Active open-system `whir-m1-d13-v2`:** [`WHIR-D13-V2-DOSSIER.md`](reviews/pre-audit/WHIR-D13-V2-DOSSIER.md) (complete `R1`–`R6` dossier, 100.0% `116/116` Lean 4 bytecode certification + locked-spec gate, worst-case odd-sibling Merkle & CTX bounds)
- **Active universal zkVM `minivm-v3`:** [`MINIVM-V3-DOSSIER.md`](reviews/pre-audit/MINIVM-V3-DOSSIER.md) (complete `R1`–`R6` dossier, 100.0% `90/90` Lean 4 bytecode certification + closed end-to-end deployed-bytecode → `Air.MiniVmG1V3` → `G1Run` bridge, `G1` zero-hardcoded-program check across all 4 programs, `16/16` defect coverage including `digit-range` & `shr2-link`)
- **Withdrawn universal zkVM `minivm-v2`:** [`MINIVM-V2-DOSSIER.md`](reviews/pre-audit/MINIVM-V2-DOSSIER.md) (complete `R1`–`R6` dossier, 100.0% `83/83` Lean 4 bytecode certification + locked-spec gate, `G1` zero-hardcoded-program check across all 4 programs, worst-case Merkle & CTX bounds)
- **Active fixed-proof `d28-p2-1tx-cap5`:** [`d28-p2-1tx-cap5-addendum.md`](reviews/pre-audit/d28-p2-1tx-cap5-addendum.md), [`R4-d28-p2-bounds.md`](reviews/pre-audit/R4-d28-p2-bounds.md)
- **Shared fixed-proof `R1`:** [`R1-batching-preaudit.md`](reviews/pre-audit/R1-batching-preaudit.md)
- **Superseded / reference pre-audits:** [`WHIR-M1-SOUNDNESS-AUDIT.md`](reviews/pre-audit/WHIR-M1-SOUNDNESS-AUDIT.md) (prototype WHIR soundness & ZK audit whose `B1`–`B3`, `M1`–`M4`, `m3` findings motivated `whir-m1-v2` and the `d13` family), [`R4-whir-m1-v2-bounds.md`](reviews/pre-audit/R4-whir-m1-v2-bounds.md), [`R4-b28-p1-bounds.md`](reviews/pre-audit/R4-b28-p1-bounds.md)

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
   agent: <human-only | exact model/tool + autonomy level>
   authorModels: <every model that worked on the entry, or none>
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
   - *Fixed-proof FRI rows:* if `R1` (`BATCHING-PROOF.md`) holds an independent `PASS`, `"powers batching, internally reviewed only"` is upgraded in the board's `restsOn` column. Until then, a `reviewed` fixed-proof entry keeps the mandatory `RULES.md` §7 caveat prominently displayed so Script/encoder/bound reviews are not blocked while `R1` remains open.
   - *Open-system WHIR rows:* `whir-m1-d13-v2` and `minivm-v3` (and earlier `whir-m1-d13` / `whir-m1-v2`) rest on published theorems (`[BCIKS20]` Thm 7.4 + `[ACFY25]`) rather than `BATCHING-PROOF.md`, but require an independent `PASS` on `stark/calc/whir_bits.py` (`R1`) before their calculator leaves `experimental, unreviewed` status and before an open-system WHIR entry can be promoted to `reviewed` and ranked (`RULES.md` §7–§8).
