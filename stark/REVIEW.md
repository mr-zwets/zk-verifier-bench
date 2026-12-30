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

> **Scope of the Lean 4 verification suite (`formal/README.md`, Lean `v4.37.1`):** All **4 active STARK board leaders** (`whir-m1-d13-v2`, `minivm-v3`, `d28-p2-1tx-cap5`, and `whir-m2-blake3-v2`) are 100% hash-locked on disk and certified against separate specifications across all **`498 / 498` `OP_DEFINE` functions** (`45,649 B` of deployed CashVM scripts + `178 B` prefix), with **reverse-implication soundness** (`*Sound.lean`, proving acceptance implies the underlying cryptographic/algebraic/covenant checks), **machine-checked BCH-2026 worst-case op-cost & hash-iteration bounds** (`*CostBound.lean`) across every input role, and **4/4 closed end-to-end deployed-bytecode → Layer-3 AIR → statement bridges** (`WhirD13V2AirBridge.lean`, `MiniVmV3AirBridge.lean`, `Plonky3D28AirBridge.lean`, `WhirM2Blake3V2AirBridge.lean`) proving that executing the shipped bytecode directly implies `M1Valid`, `G1Run`, or `Air.Blake3.M2Valid`. Lean does not replace independent `R1`–`R6` review (`RULES.md` §8): independent verification of encoder non-verdict (`R3`), calculator foundations (`R1`/`R5`), and stock BCHN promotion replay (`R6`) remains required.

> **1-Command Lean 4 Machine-Checked Baseline (All 4 Active Leaders Certified + 4/4 End-to-End Deployed-Bytecode AIR Bridges):** Before starting an independent review, run **`LAKE_JOBS=2 bash formal/gate/verify-lean-gate.sh`** from the `zk-verifier-bench/` root (see [`formal/README.md`](../formal/README.md)). It runs a zero-tolerance banned-token scan (`0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, `0 partial def`, `0 csimp` across **`177`** `.lean` files), verifies disk SHA-256 locks on all shipped bytecode artifacts, builds `formal/{soundness,cashvm,air,gate}`, audits **`#print axioms` across `890` theorems** (`61` soundness + `143` core CashVM + `190` Layer 3 `AIR ⇒ G1/M1/M2` + `60` `CheckWhirD13V2` + `150` `CheckMiniVmV3` + `168` `CheckPlonky3D28` + `118` `CheckWhirM2Blake3V2`), and verifies **`276/276` bit-exact parity** (`192` full 6-metric checks, `0` mismatches) between Lean 4 `cashvm-eval` and patched `@bitauth/libauth` across all 4 leaders' real transaction inputs and adversarial tampers.
>
> **Layer 3 `AIR ⇒ Statement` Formal Soundness & Bridges (`formal/air/`, 190 theorems + 4/4 `gate/*AirBridge.lean`):**
> - **`whir-m1-d13-v2` (`Air/PrivateSpendM1.lean` + `gate/WhirD13V2AirBridge.lean` + `gate/CheckWhirD13V2.lean`):** **100% sound, 100% complete, zero under-constrained active cells** (`whir_m1_trace_uniquely_determined` proves all `96 × 32 = 3,072` active trace entries are uniquely determined by the M1 witness; `poseidon2_plonky3_test_vector` checks Plonky3's normative vector bit-for-bit in the kernel), with **`WhirD13V2AirBridge.lean`** bridging shipped `blob1.hex` (`fn113`, `RunsTo 31844`, all 109 constraints) end-to-end into `whirD13v2_deployed_bytecode_implies_m1_valid` and `m1_witness_implies_deployed_evalAir_zero`.
> - **`minivm-v3` (`Air/MiniVmG1V3.lean` + `CashVM/MiniVmV3{Cert,Sound,CostBound}.lean` + `gate/MiniVmV3AirBridge.lean` + `gate/CheckMiniVmV3.lean`):** replaces withdrawn `minivm-v2` (whose `SHR2` wrap-around edge case is proved in `Air/MiniVmG1.lean`) and **closes the AIR-to-bytecode gap end-to-end in pure-kernel Lean 4**. Certifies **100.0% of deployed `minivm-v3` bytecode** (`9,037/9,037 B`, `90/90` `OP_DEFINE`s, bidirectional 512-bit SWAR `progCtlCheck`, reverse soundness, and BCH-2026 op-cost bounds on all 4 inputs) and composes deployed `EVAL_AIR` + `ROLE_HEAD` 22-digit loop + `progCtlCheck` + `Air.MiniVmG1V3.v3_air_implies_g1_run` into `minivmV3_deployed_bytecode_implies_g1_run` establishing `G1ProgValid` and exact floor-division `G1Run`. See `MINIVM-V3-DOSSIER.md` §3.
> - **`d28-p2-1tx-cap5` (`Air/PrivateSpendPlonky3D28.lean` + `CashVM/Plonky3D28{Cert,Sound,CostBound}.lean` + `gate/Plonky3D28AirBridge.lean` + `gate/CheckPlonky3D28.lean`):** **100.0% separate-spec certified** (`8,172 B` deployed scripts + `178 B` prefix, `102/102` `OP_DEFINE`s, reverse soundness, and BCH-2026 op-cost bounds on all 8 inputs). `Air/PrivateSpendPlonky3D28.lean` proves `p3d28_air_sound_t0`, `p3d28_air_complete`, and `p3d28_trace_uniquely_determined` across all `1,024 × 17 = 17,408` cells (zero unconstrained cells), and **`Plonky3D28AirBridge.lean`** bridges shipped `fn[0]` (16 DAG chunks, 24 constraints + Kronecker periodic columns) and `fn[1]` (5 DAG chunks, 29 constraints) end-to-end into `plonky3D28_deployed_bytecode_implies_m1_valid`.
> - **`whir-m2-blake3-v2` (`Air/Blake3.lean` + `Air/PrivateSpendM2V2.lean` + `CashVM/WhirM2Blake3V2{Cert,Sound,CostBound}.lean` + `gate/WhirM2Blake3V2AirBridge.lean` + `gate/CheckWhirM2Blake3V2.lean`):** replaces superseded `whir-m2-blake3` and **closes the zero-Poseidon BLAKE3 AIR-to-bytecode gap end-to-end in pure-kernel Lean 4**. `Air/Blake3.lean` formalizes unmodified RFC 7693 / BLAKE3 compression (`blake3Compress`) with kernel-verified test vectors (`blake3_compress_test_vector`); `Air/PrivateSpendM2V2.lean` proves `m2_v2_air_sound` / `m2_v2_air_sound_t0` (29 algebraic constraints + 32-slot LogUp multiset conservation ⇒ exact BLAKE3 note commitment, nullifier binding, and 20-level Merkle membership in `ROOT_T0`). `CashVM/WhirM2Blake3V2*` directly certify **100.0% of all 5 shipped scripts** (`18,842/18,842 B`: `70 B` `R.hex` + `8,904 B` `blob1` + `5,428 B` `blob2` + `1,096 B` `blob3` + `3,344 B` `blob4`, `190/190` `OP_DEFINE`s, reverse soundness, and BCH-2026 worst-case op-cost & hash-iteration bounds across all 8 inputs), and `WhirM2Blake3V2AirBridge.lean` proves `whirM2Blake3V2_deployed_bytecode_implies_m2_valid` directly from deployed `blob2.hex` (`fn71`, `RunsTo 28358`).
>
> Independent `R1`–`R6` review (spec equivalence, calculator audit, encoder non-verdict, and promotion replay) is still required for promotion (`RULES.md` §8).

#### Active top candidates awaiting independent `R1`–`R6` review

| Candidate | Board | Score | Shape | Stock BCHN | `entrySha256` (prefix) | Pre-Audit Dossier / Formal Entry |
|---|---|--:|---|---|---|---|
| **`whir-m1-d13-v2`** | `private-spend.open-system.bch-2026.128` | **`35,925 B`** | 1 tx, 4 inputs, ZK (`B1`–`B3`), 1-rd WHIR (`Q0=17`), **100% Lean 4 (`116/116` + sound + bounds + AIR bridge)** | v29.1.0: `40/40` ok, `80/80` tampers refused, **`9.12 ms`** median | `48f408be...` | [`WHIR-D13-V2-DOSSIER.md`](reviews/pre-audit/WHIR-D13-V2-DOSSIER.md), [`CheckWhirD13V2.lean`](../formal/gate/CheckWhirD13V2.lean) |
| **`minivm-v3`** | `general-program.open-system.bch-2026.128` | **`36,256 B`** | 1 tx, 4 inputs, 4-prog G1 zkVM (exact `SHR2` + SWAR `progCtlCheck`), **100% Lean 4 (`90/90` + sound + bounds + AIR bridge)** | v29.1.0: `40/40` ok, `87/87` tampers refused, **`9.52 ms`** median | `b5bb3cbe...` | [`MINIVM-V3-DOSSIER.md`](reviews/pre-audit/MINIVM-V3-DOSSIER.md), [`CheckMiniVmV3.lean`](../formal/gate/CheckMiniVmV3.lean) |
| **`d28-p2-1tx-cap5`** | `private-spend.fixed-proof.bch-2026.128` | **`75,297 B`** | 1 tx, 8 inputs, Plonky3 FRI (`cap=5`, `q=17`), **100% Lean 4 (`102/102` + sound + bounds + AIR bridge)** | v29.1.0: `40/40` ok, `98/98` tampers refused, **`27.52 ms`** median | `5c5a2aef...` | [`d28-p2-1tx-cap5-addendum.md`](reviews/pre-audit/d28-p2-1tx-cap5-addendum.md), [`R4-d28-p2-bounds.md`](reviews/pre-audit/R4-d28-p2-bounds.md), [`CheckPlonky3D28.lean`](../formal/gate/CheckPlonky3D28.lean) |
| **`whir-m2-blake3-v2`** | `private-spend-blake3.open-system.bch-2026.128` | **`77,484 B`** | 1 tx, 8 inputs, **Zero-Poseidon** (unmodified BLAKE3 + SHA-256 + GKR-LogUp), ZK, **100% Lean 4 (`190/190` + sound + bounds + AIR bridge)** | v29.2.0: `40/40` ok, `123/123` tampers refused | `c5fcdb70...` | [`ARGUMENT.md`](submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3-v2/ARGUMENT.md), [`CheckWhirM2Blake3V2.lean`](../formal/gate/CheckWhirM2Blake3V2.lean) |

*Superseded / reference entries on disk (not primary review targets): `whir-m1-d13` (`38,586 B`, 5 inputs) and `whir-m1-v2` (`52,311 B`, 6 inputs) are superseded by `whir-m1-d13-v2`; `minivm-v2` (`35,595 B`, 4 inputs) and `minivm-v1` (`38,631 B`, 5 inputs) are withdrawn due to `SHR2` mod-$P$ wrap-around on arbitrary programs and replaced by `minivm-v3`; `b28-p1-1tx-cap5` and `layout-a-1tx-cap5` are superseded by `d28-p2-1tx-cap5`; `whir-m2-blake3` (`89,161 B`, 11 inputs) is superseded by `whir-m2-blake3-v2`.*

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
