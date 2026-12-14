# Lean 4 Kernel-Checked Cryptographic Soundness & Zero-Knowledge Proofs (`VerifierSoundness`)

Zero-dependency Lean 4 (`v4.20.0`, Lake `5.0.0`) formalization of the exact round-by-round soundness bounds, total union bounds, assumption footprints, and `B1`–`B3` zero-knowledge structural proofs for:

- **`whir-m1-v2`** (`private-spend.open-system.bch-2026.128`, WHIR + Multilinear Zerocheck over Goldilocks $\mathbb{F}_{p^3}$, SHA-256), and
- **`d28-p2-1tx-cap5`** (`private-spend.fixed-proof.bch-2026.128`, Plonky3 `batch-stark` DEEP-ALI + batched FRI, `Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28`).

**Guarantees:**
- **Zero external dependencies** (pure Lean 4 `Init` only — builds offline in ~2 seconds).
- **Zero floating-point arithmetic (`Float`):** every error probability is an exact positive rational (`PosRat`), every square root ($\sqrt{\rho}$, $1/\sqrt{\rho}$) carries a kernel-verified certificate (`SqrtUpper`: $x \le u^2$), and every fractional-bit bound ($-\log_2 \varepsilon \ge p/q$) is proved as an exact integer inequality ($\varepsilon^q \le 2^{-p}$).
- **Zero `sorry`, zero custom axioms, zero `native_decide` / `Lean.trustCompiler`:** every theorem reduces purely inside the Lean 4 kernel (verified by `VerifyAxioms.lean`).
- **Bit-exact agreement with calculators:** `crosscheck.py` verifies every Lean exact rational matches `stark/calc/whir_bits.py`, `stark/calc/stark_bits.py`, and both `score.json` files to $\le 2.84 \times 10^{-14}$ bits (1 IEEE-754 double ULP).

---

## Reproducing Verification

```bash
# 1. Build all Lean 4 proof modules (0 errors, 0 warnings, 0 sorry)
lake build

# 2. Audit axioms on all 33 main theorems (only core Lean axioms, no trustCompiler/sorryAx)
lake env lean VerifyAxioms.lean

# 3. Cross-check Lean exact rationals against whir_bits.py, stark_bits.py, and score.json
python3 crosscheck.py
```

---

## Module Architecture & Proved Theorems

| Module | Contents | Key Kernel-Checked Theorems |
|---|---|---|
| `VerifierSoundness/ExactRat.lean` | Exact `PosRat`, gcd reduction, monotonicity, `SqrtUpper`, `BitsAtLeast`, `FractionalBitsAtLeast`, algebraic scaling lemma `fractionalBits_of_scaled` | `reduce_equiv`, `sumList_equiv_raw`, `add_le_add`, `mul_le_mul`, `pow_le_pow`, `sqrtUpperInvPow2Even`, `sqrtUpperPow2Even`, `fractionalBits_of_scaled`, `bits_of_fractionalBits_int` |
| `VerifierSoundness/CodingTheory.lean` | Goldilocks $p = 2^{64} - 2^{32} + 1$, $q = p^3$, `[BCIKS20]` Johnson list size $L$, $A_0$, $B_1$, query soundness $\theta^t / 2^{\text{qpow}}$, SHA-256 standard & strict `[BGKTTZ]` Cor. 5 digest bounds | `johnsonListSize_equiv`, `sha256_digest_standard_128`, `sha256_digest_strict_ge_127_2` ($\ge 127.2$ bits) |
| `VerifierSoundness/WhirM1V2.lean` | Exact `whir-m1-v2` 17-term model (16 IOP rounds + digest), `PublishedWhirHypotheses` (published peer-reviewed theorems ONLY), standard & conservative multifold regimes, union-bound analysis, `whir-m1-v3` PoW-only upgrade | `whir_m1_v2_every_round_ge_128`, `whir_m1_v2_every_iop_round_ge_128_9`, `whir_m1_v2_conservative_every_round_ge_128`, `whir_m1_v2_conservative_every_iop_round_ge_128_1`, `whir_m1_v2_union16_ge_127_25`, `whir_m1_v2_union16_gt_invPow2_128`, `whir_m1_v2_multistep_union_ge_125_8`, `whir_m1_v2_conservative_union_ge_126_3`, `whir_m1_v3a_union16_ge_128_25`, `whir_m1_v3b_full_multistep_union_ge_128`, `whir_m1_v3b_conservative_union_ge_128`, `whir_m1_v2_rbr_soundness` |
| `VerifierSoundness/WhirZK.lean` | Abstract field affine one-time-pad bijection + exact `M0 = 16` cell partition (`65,536 = 16,384 + 16,384 + 237 + 32,531`) + `B1`–`B3` structural counting & verifier linear query rank theorems | `FieldOps.affineMask_bijective`, `v2_cell_partition_exact`, `v2_block_fresh_sum_exact`, `whir_zk_b1_afinal_blinded`, `whir_zk_b2_outer_evals_blinded`, `whir_zk_b3_fold_masks_and_rank`, `whir_m1_v2_zk_b1_b2_b3_closed` |
| `VerifierSoundness/FixedProofD28.lean` | Exact `d28-p2-1tx-cap5` 6-term model (`ali`, `deep`, `batch`, `fold1`, `query`, `digest`) with `PowersBatchingHypothesis` (`BATCHING-PROOF.md`) isolated as an explicit separate hypothesis | `d28_geometry_exact`, `d28_p2_every_round_ge_128`, `d28_p2_query_is_binding` ($\ge 128.033$ bits), `d28_p2_union5_exact_band`, `d28_p2_rbr_soundness` |
| `VerifierSoundness.lean` | Top-level re-export + direct assumption-footprint contrast | `whir_vs_d28_soundness_contrast` |

---

## Assumption Footprint Contrast: `whir-m1-v2` vs `d28-p2-1tx-cap5`

The Lean type signatures make the exact cryptographic assumption difference mechanically visible:

- **`WhirM1V2.whir_m1_v2_rbr_soundness`** depends **exclusively** on `PublishedWhirHypotheses`:
  - `[BCIKS20]` Thm 7.4 (Johnson proximity gap for binary fold lines),
  - `[ACFY25]` Thm 4.8 (Johnson MCA), Thm 5.1 / 5.6 (WHIR RBR soundness), Lem 5.3 (OOD), Lem 5.5 (combine),
  - Schwartz-Zippel & Lund et al. Sumcheck, and `[BGKTTZ]` Cor. 5 (SHA-256 digest).
  - **Zero `BATCHING-PROOF.md` / powers-batching dependency.**
- **`FixedProofD28.d28_p2_rbr_soundness`** requires **both** `PublishedFriHypotheses` (`[ADK24]` Thm 2 items 1/2/5 + `[BGKTTZ]` Cor. 5) **and** the explicitly isolated `PowersBatchingHypothesis` (`research/pq-stark/BATCHING-PROOF.md`, internally reviewed only).

---

## Exact Union-Bound Finding & Zero-Byte Upgrade for `whir-m1-v3`

Per `stark/RULES.md §7`, the leaderboard floor is per-round RBR soundness $\lambda_{\text{IOP}} = \min_r (-\log_2 \varepsilon_r) \ge 128$. Both `whir-m1-v2` (`128.94` bits standard, `128.11` bits conservative multifold) and `d28-p2-1tx-cap5` (`128.04` bits) satisfy this with kernel-checked exact proofs.

Evaluating the **summed total IOP error** $\sum_r \varepsilon_r$ in exact rational arithmetic reveals a concrete, actionable finding:

| Configuration | Queries | Fold / Query PoW | Min Round $\lambda_{\text{IOP}}$ | 16-Round Union Sum | Full Per-Step Sum | Conservative Multifold Sum | Extra Proof Bytes |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`whir-m1-v2`** (current) | `[21, 15]` | `[22, 23]` / `[26, 26]` | **128.94** (`128.11` cons) | `127.2586` (`> 2^{-128}`) | `125.8988` | `126.3587` | — |
| **`d28-p2-1tx-cap5`** (baseline) | `17` | `c=14, b=28, q=28` | **128.04** | `127.3078` (5 rds, `> 2^{-128}`) | — | — | — |
| **`whir-m1-v3a`** (+1 PoW) | `[21, 15]` | `[23, 24]` / `[27, 27]` | **129.94** | **128.2586** ($\le 2^{-128}$) | `126.8988` | `127.3587` | **0 B** |
| **`whir-m1-v3b`** (full union) | `[21, 15]` | `[25, 25]` / `[28, 28]` | **130.94** (`130.11` cons) | **129.4969** ($\le 2^{-128}$) | **128.4070** ($\le 2^{-128}$) | **128.5436** ($\le 2^{-128}$) | **0 B** |

**Key takeaway for `whir-m1-v3`:** Because the binding rounds are all PoW-protected (`r1_query`, `r0_fold_pg`, `r0_query`, `r1_fold_pg`) and currently sit 2–6 bits below the `RULES.md §7` 28-bit PoW cap, bumping PoW to `fold_pow = [25, 25], query_pow = [28, 28]` makes **even the strict full per-step multiplicity union bound AND conservative multifold union bound strictly $\le 2^{-128}$** at **zero extra proof bytes and zero extra CashVM op-cost** (proved in `whir_m1_v3b_full_multistep_union_ge_128` and `whir_m1_v3b_conservative_union_ge_128`).

---

## Zero-Knowledge Structural Counting Summary (`WhirZK.lean`)

- **Exact Cell Partition (`2^16 = 65,536`):** `16,384` witness (`X_0 = 0, x_10 = 0`) + `16,384` row-blinding (`X_0 = 0, x_10 = 1`) + `237` block-spread Libra masks (`168` Zerocheck + `69` Shift SC) + `32,531` fresh uniform WHIR base randomizers (`X_0 = 1`).
- **`B1` (`a_final[0..128]`):** Every coefficient aggregates 16 disjoint R0 fold blocks $\times \ge 15$ fresh randomizers = **$\ge 240$ pairwise-disjoint base randomizers per `a_final` coefficient** ($80 \times D$ per $\mathbb{F}_{p^3}$ element), bijectively blinded via `FieldOps.affineMask_bijective` at R0 step 0.
- **`B2` (Outer Evaluations):** `1,024` row-blinding randomizers per column vs $\le 6$ base-field linear queries per column (`> 170×` margin); `16,384` total row-blinding randomizers vs `75` total outer evaluation base constraints (`> 218×` margin).
- **`B3` (WHIR Fold Masks & Query Rank):** `32,531` fresh WHIR randomizers vs `1,875` maximum WHIR verifier base-field linear query rank (`672` Tree 0 + `720` Tree 1 + `3` OOD + `384` `a_final` + `96` WHIR sumchecks — **`> 17×` margin**), `48,915` combined independent randomizers vs `2,181` combined outer + WHIR linear rank (**`> 22×` margin**), and `128`-bit Merkle leaf salts.
