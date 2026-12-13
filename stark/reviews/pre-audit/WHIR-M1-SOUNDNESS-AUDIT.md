---
protocol: stark-review-v1
protocolSha256: c3912c9ce2eee9575fbeb065a433fe6271f9398441ca9f890123510578aa8421
scope: bch-zk-verifiers/stark/whir-m1/prover/src/*.rs vs stark/calc/whir_bits.py & stark/RULES.md
whirBitsSha256: 1f94facb97010d6cd24ccbe65ed377e90b3a5063420f155f584146e4a3430d38
status: INTERNAL PRE-AUDIT (NOT INDEPENDENT)
independent: false
verdict: FAIL (3 ZK BLOCKERS; SOUNDNESS PASSES WITH MODERATE CAVEATS)
date: 2026-12-13
---

# `whir-m1` Soundness & Zero-Knowledge Pre-Audit

> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §7–§8 and `stark/REVIEW.md`.
> This report audits the `whir-m1` pure-Rust prover & independent verifier prototype (`bch-zk-verifiers/stark/whir-m1/prover/src/*.rs`) against `stark/calc/whir_bits.py` (`0.3.0-draft`), `stark/statements/private-spend/spec/`, and `stark/RULES.md`. It identifies concrete `BLOCKER`, `MODERATE`, and `MINOR` findings that **must** be addressed before `whir-m1` can ever become a candidate on `private-spend.open-system.bch-2026.128`.

---

## 1. Executive Verdict

1. **Knowledge Soundness (Algebraic Core): PASSES (`130.64` bits nominal; `130.34` bits worst-case sensitivity), no soundness `BLOCKER`.**
   - Every protocol round in `whir.rs` (`Outer Zerocheck`, `Outer Shift Sumcheck`, `WHIR R0`, `WHIR R1`, `Final 7-rd Sumcheck`) faithfully implements Stacked-MLE WHIR (`[BCIKS20]` Thm 7.4 + `[ACFY25]` Thm 4.8 / 5.1 / 5.6 / Lemma 5.3 / 5.5) over $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ ($p = 2^{64} - 2^{32} + 1$) and native SHA-256.
   - Even under **simultaneous** worst-case penalties — the `3.00`-bit `u64 % P` challenge bias (`M1`) **and** `[BCIKS20]` rev. 3 constant `2` vs `3` (`-0.585` bits) — re-optimizing $\mu = [14, 7]$ yields **`130.34` bits** (`+2.34` bits above the 128-bit floor).
   - **M1 AIR equivalence:** Analytic `z` elimination ($z(x) = \prod_{i=5}^9 (1 - x_i)$) and all 51 multilinear constraints in `m1.rs` are **100% mathematically equivalent** to the 53-constraint `AIR-SPEC.md` §3.4 relation, with exact Plonky3 `0d803737` Poseidon2 constants (`poseidon2.rs` verified integer-for-integer against `poseidon2-gl8-constants.json`) and exact `T0`/`T1` tree definitions.
   - **PoW non-amortization & determinism:** All 10 PoW sites (`fold_pow = [27, 28]` across $5 + 3 = 8$ binary folds, `query_pow = [28, 28]` at 2 query sites) hash the full 32-byte chained Fiat-Shamir state (`ROOT`, `NF`, `CTX`, `rt0`, prior round messages, `rt1`, `y_ood`, `a_final`) into a single 64-byte SHA-256 block (`sha256_40`, zero midstate-skip discount). Furthermore, `grind_pow`'s parallel chunk loop is confirmed **thread-count deterministic** (always returns the globally smallest valid nonce).

2. **Zero Knowledge (`RULES.md` §2.1 mandatory for `private-spend`): FAIL — THREE `BLOCKER` FINDINGS (`B1`, `B2`, `B3`).**
   - **`B1` (Practical De-Anonymization Attack):** The witness/randomizer selector bit $X_{14}$ is placed at the **MSB** (variable 14) of `f0_evals`. Because WHIR R0 folds bits `0..4` and WHIR R1 folds bits `5..7`, $X_{14}$ is **never folded** before the prover emits `a_final[0..128]` in the clear! Consequently, `a_final[0..64]` is **100% unblinded Half-0 witness data** (zero randomizer mixed in). An observer with the public Merkle tree `T0` can invert the 6-bit Mobius transform on `a_final[0..64]` and match slots `24..31` against all 1,024 leaves to **deterministically identify the exact spent note (`note_idx`) with probability $1 - 2^{-192}$**.
   - **`B2` (Unblinded Outer Evaluations):** The 16 trace columns in Half 0 have zero blinding rows/polynomials, so `s_eval[0..8]`, `u_eval[0..8]`, `sn_eval[0..8]`, and `sigma_shift` emitted at the end of Zerocheck and Shift Sumcheck are deterministic, unmasked evaluations of the secret witness trace, immediately violating formal zero-knowledge and witness indistinguishability.
   - **`B3` (Unmasked WHIR Folding Sumchecks & Exhausted Libra DOF):** The WHIR R0/R1/Final sumcheck rounds carry no independent ZK blinding mask; Half-1 weights are nonzero *only* on the 72 embedded Libra mask slots (`a_zc[0..51]`, `b_sh[0..21]`), whose degrees of freedom were already consumed by Outer Zerocheck (51 linear equations) and Outer Shift Sumcheck (21 linear equations).
   - **Calculator gap:** `whir_bits.py:756–758` only checks `mask_dof >= 2 * (opened_f0 + 2^{m_final} + 64)` and `salt_bytes >= 16`, so it reports `zk.ok = true` despite `B1`–`B3`.

3. **Summary of Findings by Severity:**
   - **`BLOCKER` (3):** `B1` (unblinded `a_final[0..64]` de-anonymization), `B2` (unblinded outer evaluations), `B3` (unmasked WHIR folding sumchecks / exhausted Libra DOF).
   - **`MODERATE` (4):** `M1` (`u64 % P` 3-bit challenge bias in `squeeze_ef`), `M2` (`whir_bits.py` byte model omits `+376 B`, omits 4 non-binding round terms, and has insufficient ZK check + unreviewed status), `M3` (parameter vector not bound in `Transcript::new()`, no explicit observe/PoW framing tags), `M4` (unconditional `std::thread::scope` breaks single-threaded `wasm32-wasip1`).
   - **`MINOR` (4):** `m1` (no `0x00`/`0x01` Merkle leaf/node tag), `m2` (64-bit `zk_seed` entropy + `u64 % P` in `fill_randomizer`), `m3` (`verify_m1` checks `CTX < P` instead of `< 2^56`), `m4` (Zerocheck rounds 5..9 use degree 5 where AIR degree is 4).

---

## 2. Pinned Audited Artifacts

| File | SHA-256 |
|---|---|
| `zk-verifier-bench/stark/REVIEW.md` | `c3912c9ce2eee9575fbeb065a433fe6271f9398441ca9f890123510578aa8421` |
| `zk-verifier-bench/stark/calc/whir_bits.py` | `1f94facb97010d6cd24ccbe65ed377e90b3a5063420f155f584146e4a3430d38` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/whir.rs` | `132ad03ef52d2c870eb32ccce35af1b33c289de73313357ea451b69ac5076397` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/m1.rs` | `a041317e4f30d9983154a17db76852c6738f749a3821f0555438daa358c02914` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/poseidon2.rs` | `cdcc74840ffc0a3f8ea9d086df773f676185715043145c4e7d7aa88c1837c821` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/merkle.rs` | `e459016671fe4564c547663ffdeecdc4b935f199d3c5d791aaa430ff534fc066` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/field.rs` | `cd09002e844dd178d79a0d5a66a32ac269a52bc3454ef734c4da9ec3b8161107` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/sha256.rs` | `f70ed9232445e7c31075774ff0eae37ce60caf62efcf4a5cfcf1e8ea6dbffda9` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/fft.rs` | `812e366d0385e74a626d58a0881386a9044564cf12b1f5bfef1f44974a932e64` |
| `bch-zk-verifiers/stark/whir-m1/prover/src/main.rs` | `5208653803c69b73fed975bc34b3f18d38f6066b1a2eafa7ba63fc2e898809ed` |

---

## 3. Protocol-to-Calculator Audit (`whir.rs` vs `whir_bits.py`)

### 3.1 Field, Extension, and Domain Geometry

Verified algebraically and via independent Python cross-check:

- **Goldilocks $\mathbb{F}_p$ (`field.rs:4–122`):** $p = 2^{64} - 2^{32} + 1$, $\epsilon = 2^{32} - 1$. `add`, `sub`, and `mul` (128-bit split `x_lo - x_hi_hi + x_hi_lo * EPSILON`) never overflow `u64` on carry paths (`max(t0 + t1) = 2^{65} - 2^{33}`, so wrapped sum `+ EPSILON <= 2^{64} - 2^{32} - 1 < P`) and always return canonical `< P`. `INV_2 = (P + 1)/2` and `PRIMITIVE_ROOT_32 = 7^{(P-1)/2^{32}} \bmod P = \text{0x1856\_29dc\_da58\_878c}` are exact.
- **Cubic Extension $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ (`field.rs:125–219`):** $3 \mid (p - 1)$ and $7^{(p-1)/3} \equiv 18446744065119617025 \not\equiv 1 \pmod p$, confirming $X^3 - 7$ is irreducible over $\mathbb{F}_p$. `EF::mul` and `EF::inv` (explicit norm cofactor formula) are algebraically exact. All deserializers (`F::from_le_bytes_checked`, `EF::from_le_bytes_checked`) reject non-canonical lanes $\ge P$.
- **Tree 0 Domain $L_0 = H_{24} = \langle \omega_{24} \rangle$ (`whir.rs:9–14, 420–489`):** $m_0 = 15$, $\ell_0 = 9$, $N_0 = 2^{24}$, $k_0 = 5$, `tree0_h = 19`, 32 base-field elements per leaf. Coset layout `leaf_idx = (q << 9) | k` with `j = bitrev(pos, 5)` evaluates $f_0$ at $x_{j} = \omega_{24}^{\text{leaf\_idx}} \cdot \omega_5^{j}$, so $(x_j)^{32} = \omega_{19}^{\text{leaf\_idx}} = z_r \in L_0^{(32)}$. `fold_leaf_base` (`whir.rs:250–284`) performs exact 5-step binary folding $U_{\text{even}}(Y) + \alpha_s U_{\text{odd}}(Y)$, matching the hypercube folding of `f_cur` via the Mobius bijection (`fft.rs:17–39`).
- **Tree 1 Domain $L_1 = 7 \cdot H_{23}$ (`whir.rs:16–21, 29, 491–560`):** $m_1 = 10$, $\ell_1 = 13$, $N_1 = 2^{23}$, $k_1 = 3$, `tree1_h = 20`, 8 $\mathbb{F}_{p^3}$ elements per leaf. Because $7^{(p-1)/2} \equiv p - 1 \pmod p$, $7 \notin H_{32}$, so $L_1 = 7 \cdot H_{23}$ is strictly disjoint from $L_0^{(32)} = H_{19}$. Raising leaf points to the 8th power maps into $7^8 \cdot H_{20}$, matching `g1_8 * w20^idx` in `verify_m1` (`whir.rs:1562, 1573`).
- **Final Polynomial (`whir.rs:23–24, 1168–1209, 1510–1546`):** $m_{\text{final}} = 7$, `FINAL_LEN = 128` monomial $\mathbb{F}_{p^3}$ coefficients (`3,072 B`). `eval_mono_mle(&a_final, &alpha_fin)` and `eval_poly_at_base(&a_final, z_p)` are algebraically consistent with `evals_to_monomials_ef`.

### 3.2 Round-by-Round Soundness Cross-Check (`PROD_128`: `fold_pow = [27, 28]`, `query_pow = [28, 28]`)

All values below are independently verified with `whir_bits.py` (`m0=15, lb0=9, k=(5,3), q=(23,16), s_ood=(1,), D=3, h=32 B, constraints=51`) at optimal Johnson slack $\mu = [19, 9]$ (with list sizes $L_0 = 9{,}750.33$, $L_1 = 73{,}734.48$):

| Protocol Stage (`whir.rs`) | `whir_bits.py` Term | Theorem Cited | Nominal Bits | With `M1` (`-3` b) + Const `2` (Re-opt $\mu=[14,7]$) | Status |
|---|---|---|---:|---:|---|
| Outer AIR fold (`alpha_air`, 51 constraints) | `outer_ali_batch` | `[ACFY25]` Thm 5.1 + SZ | `173.11` | `170.55` | Match (`53` in `--demo` gives `173.05`) |
| Outer Zerocheck `tau` (10 vars) | *(omitted in `whir_bits.py`)* | `[ACFY25]` Thm 5.1 + SZ | `175.43` | `172.87` | **Missing term (`M2`)**, non-binding |
| Outer Zerocheck 10-rd sumcheck (deg 5) | `outer_zerocheck_sc` | `[ACFY25]` Thm 5.1 + Sumcheck | `176.43` | `173.87` | Match (`(max_deg+1) = 5`) |
| Outer Shift batch (`beta_sh`, deg 7) | *(omitted in `whir_bits.py`)* | `[ACFY25]` Thm 5.1 + SZ | `175.94` | `173.38` | **Missing term (`M2`)**, non-binding |
| Outer Shift 10-rd sumcheck (deg 2) | `outer_shift_sc` | `[ACFY25]` Thm 5.1 + Sumcheck | `177.75` | `175.19` | Match |
| Outer `gamma_col` (deg 15) & `eta` (deg 5) | `outer_eval_batch` (deg 23) | `[ACFY25]` Thm 5.1 + SZ | `174.23` | `171.67` | Conservative (`23 > max(15, 5)`) |
| WHIR R0 5 binary folds (`fold_pow = 27`) | `r0_fold_pg` | `[BCIKS20]` Thm 7.4 + `[ACFY25]` Thm 4.8/5.1 | `131.09` | `130.49` | Match (RBR worst fold $N_0/2$) |
| WHIR R0 5-rd degree-2 sumcheck | `r0_sumcheck` | `[ACFY25]` Thm 5.1 | `177.75` | `175.19` | Match |
| **WHIR R0 Tree-0 queries (`q0=23, qpow=28`)** | **`r0_query` (binding)** | `[ACFY25]` Thm 5.1 / 5.6 | **`130.64`** | **`130.34`** | **Match (binding round)** |
| WHIR R0 OOD (`s0 = 1`) | `r0_ood` | `[ACFY25]` Lemma 5.3 | `150.61` | `148.33` | Match ($\binom{L_1}{2} 2^{10} / q$) |
| WHIR R0 constraint combine (`gamma1`, deg 24) | `r0_combine` | `[ACFY25]` Lemma 5.5 | `171.22` | `168.59` | Match (`s0 + q0 = 24`) |
| WHIR R1 3 binary folds (`fold_pow = 28`) | `r1_fold_pg` | `[BCIKS20]` Thm 7.4 + `[ACFY25]` Thm 4.8/5.1 | `135.35` | `134.15` | Match (RBR worst fold $N_1/2$) |
| WHIR R1 3-rd degree-2 sumcheck | `r1_sumcheck` | `[ACFY25]` Thm 5.1 | `174.80` | `172.16` | Match |
| Final 7-rd degree-2 sumcheck (`a_final` explicit) | *(omitted in `whir_bits.py`)* | Sumcheck (Lund et al., $L = 1$) | `191.00` | `188.00` | **Missing term (`M2`)**, non-binding |
| WHIR R1 Tree-1 queries (`q1=16, qpow=28`) | `r1_query` | `[ACFY25]` Thm 5.1 / 5.6 | `130.75` | `130.41` | Match |
| SHA-256 Digest (`h = 32 B`) | `digest` | `[BGKTTZ]` Cor. 5 | `128.00` (`127.21` strict) | `128.00` | Match |
| **Overall $\lambda_{\text{IOP}}$ / $\lambda$** | — | — | **`130.64` / `128.00`** | **`130.34` / `128.00`** | **$> 128$ bits** |

**Additional Soundness Verification Notes:**
1. **Sequential binary folds without intermediate commitments:** Because `whir.rs` samples $\alpha_{i,0}, \dots, \alpha_{i,k_i-1}$ sequentially (each gated by its own PoW and sumcheck round) and the verifier evaluates the exact $2^{k_i}$-to-1 folded leaf on $L_i^{(2^{k_i})}$, unweighted `[BCIKS20]` Thm 7.4 applies inductively step-by-step on $L_i/2, L_i/4, \dots, L_i/2^{k_i}$. In RBR soundness, the per-round error is maximized at step $j = 0$ ($N_i/2$). Even a full union bound over all $k_0 = 5$ folds adds only $\log_2(\sum_{j=0}^4 4^{-j}) < \log_2(4/3) = 0.415$ bits, leaving `r0_fold_pg` $> 130$ bits. Even under `multifold_conservative = true` (`(2^{k_i}-1)` single-shot curve factor), `fold_pow = [27, 28]` gives `130.15` bits (`> 128`).
2. **Duplicate query deduplication (`q0_unique.dedup()`, `q1_unique.dedup()`):** Sound. Drawing $t_i$ uniform indices *with replacement* and checking each distinct index checks the exact same event ($\forall r \in [t_i],\; idx_r \in A$), which still has error $\le (1 - \delta_i)^{t_i}$.
3. **Tree-0 leaves not observed before `gamma1` (`whir.rs:1090–1110`):** Sound in the IOP/Merkle model. `rt0`, `alphas0`, `rt1`, `y_ood`, and `q0` are already fixed in `tr` before `gamma1` is squeezed, so the Tree-0 folded values $v_r$ are cryptographically committed by SHA-256 collision resistance of `rt0`. Furthermore, because `query_pow[0]` precedes both `q0` and `gamma1` with no intervening prover message, `query_pow[0]` gates both simultaneously (`whir_bits.py` conservatively credits `0` PoW bits to `r0_combine`).

### 3.3 Exact Wire Byte Model Discrepancy (`whir_bits.py` vs `whir.rs`)

| Section | `whir_bits.py` (`33,331 B`) | `whir.rs` (`public/00`, `33,460 B`) | Delta | Cause |
|---|---:|---:|---:|---|
| Outer Zerocheck + Shift SC + 24 Evals | `2,256 B` | `2,256 B` | `0 B` | Exact match (`1200 + 480 + 576`) |
| Outer ZK/shift scalars | `80 B` | `120 B` | **`+40 B`** | `whir.rs` emits 5 EFs (`h_zc, v_g_zc, h_sh, v_g_sh, sigma_shift`); `whir_bits.py` models `32 + 48` |
| Roots (`rt0, rt1`) + OOD + 10 PoWs | `168 B` | `168 B` | `0 B` | Exact match (`64 + 24 + 80`) |
| WHIR R0 + R1 Sumchecks | `384 B` | `384 B` | `0 B` | Exact match (`(5 + 3) * 48`) |
| **Final 7-round Sumcheck** | **`0 B`** | **`336 B`** | **`+336 B`** | **Omitted from `whir_bits.py:400` (`M2`)** |
| Final Poly (`128` EFs) + Counts | `3,076 B` | `3,076 B` | `0 B` | Exact match (`3072 + 4`) |
| Leaves + Salts (`q0=23, q1=16`) | `9,584 B` | `9,584 B` | `0 B` | Exact match (`5888 + 368 + 3072 + 256`) |
| Pruned Merkle Siblings | `17,783 B` (`555.7` exp) | `17,536 B` (`548` draw) | `-247 B` | Random query variance (`310 + 238` vs `313.2 + 242.5`) |
| **Total** | **`33,331 B`** | **`33,460 B`** | **`+129 B`** | True expected size of `whir-m1-v1` is **`33,707 B`** (`33,331 + 376`) |

---

## 4. M1 Relation & Analytic `z` Elimination Audit (`m1.rs`, `poseidon2.rs`)

Checked line-by-line against `stark/statements/private-spend/spec/{AIR-SPEC.md,TREE.md,poseidon2-gl8-constants.json}`:

1. **Poseidon2-Gl-8 (`poseidon2.rs`):**
   - `RC_INIT` (4×8), `RC_FINAL` (4×8), `RC_INT` (22), `MATRIX_DIAG_8` (8), `M4`, `me_entry`, `apply_mi`, S-box $x^7$, `TAG_NF = 0x76632E6E66763031`, and round order (`ME -> 4 full -> 22 partial -> 4 full`) match `poseidon2-gl8-constants.json` and `AIR-SPEC.md` §2 **with zero discrepancies**.
2. **Benchmark Trees `T0` / `T1` (`m1.rs:15–27, 78–166`):**
   - Seed derivation `"verifier.cash/stark/private-spend/tree/v1" || u32le(t)`, `"nk"`, `"r"`, `"pos"`, empty subtree tower $E_0..E_{20}$, leaf construction $H(\text{NF}, r)$, and `T0_ROOT` / `T1_ROOT` match `spec/TREE.md` identically.
3. **Analytic `z` Elimination (`m1.rs:330–342`, `whir.rs:654–656`):**
   - Row index `row in 0..1024` decomposes into `r = row & 31` ($x_0..x_4$) and `slot = row >> 5` ($x_5..x_9$).
   - `z_sel(x) = \prod_{i=5}^9 (1 - x_i)` equals `1` on $\{0,1\}^{10}$ iff `slot == 0` (rows `0..31`), which is **identically equal** to the unique solution of `AIR-SPEC.md` §3.4 constraints `F0` (`is_first_row * (z - 1)`) and `F1` (`is_transition * (z' - (1 - C) * z)`).
   - `last_slot(x) = \prod_{i=5}^9 x_i` equals `1` iff `slot == 31`. Hence `is_first = eq5[0] * z_sel` ($\iff \text{row} = 0$), `is_last = eq5[31] * last_slot` ($\iff \text{row} = 1023$), `c_not_last = eq5[31] * (1 - last_slot)` ($\iff \text{is\_transition} \cdot C$), and `c_z = eq5[31] * z_sel` ($\iff \text{row} = 31$).
   - Because `eq5` depends only on $x_0..x_4$ and `z_sel, last_slot` depend only on $x_5..x_9$, all four composite selectors remain multilinear in $x_0..x_9$.
4. **All 51 Multilinear Constraints (`m1.rs:371–442` & `whir.rs:716–774`):**
   - Verified 1-to-1 match with `AIR-SPEC.md` §3.4: `A_0..7` (8), `B_0..7` (8), `C_0..7` (8), `D_0..7` (8), `E` (1), `F2` (1), `G_0..3` (4), `H_0..3` (4), `I_0..3` (4), `J_0..4` (5) — total `51` constraints in identical emission order in both prover (`whir.rs`) and verifier (`m1.rs`).
   - Exact individual degree of `eq_tau(x) * AIR(x)` is **5** in $x_0..x_4$ (from `eq_tau * f_sel * x^3` and `eq_tau * f_sel * u^2 * x`) and **4** in $x_5..x_9$ (periodic selectors are constant in $x_5..x_9$). Thus degree-5 interpolation (`interp_deg5`) is exact in all 10 rounds.
5. **Exact Multilinear Shift Indicator (`m1.rs:447–465`):**
   - `eval_next_mle(x, y)` computes the exact unique MLE of $\mathbf{1}[y = (x + 1) \bmod 1024]$ via the 11 mutually exclusive carry-stop/wrap terms, matching `next_tbl[y] = eq_r[(y + 1023) & 1023]` in `whir.rs:870`.
   - **Verdict on AIR ⇒ M1 Relation:** **EXACT EQUIVALENCE.**

---

## 5. Zero-Knowledge Audit — Critical Blockers (`B1`, `B2`, `B3`)

`RULES.md` §2.1 requires zero knowledge for `private-spend`. Auditing the full transcript of `whir-m1` reveals **three independent `BLOCKER` breaks** of zero-knowledge:

### `B1` (`BLOCKER` — Practical De-Anonymization via Unblinded `a_final[0..64]`)
- **Where:** `whir.rs:586–588` (layout of `f0_evals`), `whir.rs:1063–1068` (R0 fold), `whir.rs:1158–1163` (R1 fold), `whir.rs:1168–1174` (emission of `a_final`).
- **Root Cause:** `f0_evals` places the witness trace in Half 0 (`X_14 = 0`, indices `0..16384`) and the PRG randomizer in Half 1 (`X_14 = 1`, indices `16384..32768`). Each WHIR folding step folds the **least-significant** remaining bit (`f_cur[2*b]` with `f_cur[2*b+1]`):
  - WHIR R0 ($k_0 = 5$) folds $X_0..X_4$ (`row & 31`).
  - WHIR R1 ($k_1 = 3$) folds $X_5..X_7$ (low 3 bits of `slot`).
  - After R1, `f_cur` has length $2^7 = 128$ over the remaining 7 variables $(X_8, X_9, X_{10}, X_{11}, X_{12}, X_{13}, X_{14})$. **Variable $X_{14}$ was never folded!**
  - Therefore, `f_cur[0..64]` depends **exclusively** on `f0_evals[0..16384]` (the pure witness trace), with **zero** randomizer contribution.
  - Finally, `evals_to_monomials_ef(&mut a_final, 7)` (`fft.rs:29–39`) only subtracts `v[j]` from `v[j + 64]` at `bit = 6`; it **never** modifies `v[0..64]`. Hence `a_final[0..64]`, serialized verbatim in the proof, is a 100% unblinded Mobius encoding of `f_cur[0..64]`.
- **Concrete Privacy Break (Note De-Anonymization in `T0`):**
  Inverting the 6-bit Mobius transform on `a_final[0..64]` recovers for every column $c \in \{0..15\}$ and 8-slot block $B \in \{0, 1, 2, 3\}$:
  $$f_{\text{cur}}[4c + B] = \sum_{\text{row} = 256 B}^{256 B + 255} \mathrm{eq}\bigl((\alpha_{0,0..4}, \alpha_{1,0..2}),\; \text{row} \bmod 256\bigr) \cdot \text{trace}[c][\text{row}].$$
  In a private-spend pool (including benchmark tree `T0`), all leaves and Merkle paths are public, so slots `2..31` (and in particular blocks $B = 1, 2, 3$, i.e. slots `8..31`) depend **only** on the spent note's public Merkle path and not on `(nk, r)`. An adversary observing a single proof computes $f_{\text{cur}}[4c + 3]$ for each of the 1,024 notes in `T0` and compares against `a_final[0..64]` — **deterministically identifying the exact spent note with probability $1 - 2^{-192}$**.

### `B2` (`BLOCKER` — Unblinded Outer Evaluations `s_eval`, `u_eval`, `sn_eval`, `sigma_shift`)
- **Where:** `whir.rs:824–845` (emits 24 EFs), `whir.rs:939–945` (emits `sigma_shift`).
- **Root Cause:** Half 0 of `f0_evals` contains all 1,024 active M1 rows with **zero blinding rows** and **zero additive column-blinding polynomials**. While Libra polynomials $g_{\text{zc}}, g_{\text{sh}}$ blind the intermediate Zerocheck and Shift Sumcheck round polynomials, the verifier checks `eval_m1_air_folded` directly on the **unmasked** trace evaluations `s_eval[0..8]`, `u_eval[0..8]`, `sn_eval[0..8]` at `r_zc` and `sigma_shift` at `r_prime`.
- **Impact:** Any distinguisher knowing `(x, w)` trivially distinguishes a real proof from any simulator (probability $1$ vs $\le 2^{-192}$) by checking `s_eval[0] == \hat{s}_0(r_zc)`. This violates formal ZK and witness indistinguishability.

### `B3` (`BLOCKER` — Unmasked WHIR Folding Sumchecks & Exhausted Embedded Libra DOF)
- **Where:** `whir.rs:974–1069` (R0 sumcheck), `whir.rs:1126–1209` (R1 + Final sumchecks).
- **Root Cause:**
  1. `w_cur` is nonzero on Half 1 (`16384..32768`) **only** at the 72 embedded Libra slots (`51` for `a_zc`, `21` for `b_sh`); all remaining `16,168` Half-1 randomizer entries have weight `0` in `w_cur`.
  2. Outer Zerocheck reveals `h_zc` (1 EF) + 10 rounds × 5 coefficients (50 EFs) = **51 linear equations** on the 51-EF vector `a_zc` (exhausting all 51 DOF of `a_zc`; `v_g_zc` is determined by the terminal equation). Similarly, Outer Shift Sumcheck reveals `h_sh` (1 EF) + 10 × 2 (20 EFs) = **21 linear equations** on the 21-EF vector `b_sh` (exhausting all 21 DOF).
  3. Consequently, WHIR R0 folding sumcheck (10 EFs), WHIR R1 folding sumcheck (6 EFs), and Final 7-round sumcheck (14 EFs) have **zero fresh blinding randomness** and leak additional deterministic linear functions of the witness trace.

### Hiding Budget Analysis & Constructive Fix for ZK-WHIR-M1

Even if `B1`–`B3` are fixed, the hiding budget for Tree-0 / Tree-1 / OOD openings must count **all** linear combinations revealed:
- Tree-0 openings: $23 \times 32 = 736$ base-field evaluations of $U_0(Y)$.
- Tree-1 openings: $16 \times 8 = 128$ $\mathbb{F}_{p^3}$ evaluations (linearly constrained by `a_final`, already folded).
- OOD opening: `1` $\mathbb{F}_{p^3}$ evaluation.
- Leaf salts: `16` bytes (`128` bits) per leaf in Tree 0 and Tree 1 — hides unopened Merkle leaves under SHA-256 RO.

**Recommended Constructive Fix (True Zero-Knowledge WHIR for M1):**
1. **Fix `B2` (Outer Evaluations):** Extend the trace row domain from $2^{10}$ to $2^{11}$ by adding a row-blinding variable $x_{10}$ (rows $x_{10} = 0$: the 1,024 M1 witness rows; rows $x_{10} = 1$: 1,024 uniform random base elements per column). Gate the AIR in Zerocheck with $(1 - x_{10}) \cdot \mathrm{eq}_{10}(\tau, x_{0..9}) \cdot \mathrm{AIR}(x)$:
   - Degree in $x_{10}$ is $1 + 3 = 4 \le 5$ (because periodic selectors do not depend on $x_{10}$ and AIR is degree 3 in `s, u, s'`), so **no degree blowup**!
   - At the random challenge $r_{10} \in \mathbb{F}_{p^3}$, every evaluation $\hat{s}_c(r_{0..9}, r_{10}) = (1 - r_{10})\hat{s}_{c,\text{wit}}(r_{0..9}) + r_{10}\hat{s}_{c,\text{rand}}(r_{0..9})$ is **uniformly blinded** by 1,024 fresh random base elements per column!
   - Shift Sumcheck uses $\mathrm{next}_{10}(r_{0..9}, y_{0..9}) \cdot \mathrm{eq}_1(r_{10}, y_{10})$ (shifting each half independently), so `sigma_shift` is equally blinded.
2. **Fix `B1` & `B3` (WHIR Folding, `a_final`, and WHIR Sumchecks):**
   - Adopt standard ZK-WHIR (`whir_bits.py` `zk_blinding_poly = True`): commit a full **additive companion blinding MLE** $g(X)$ (uniformly random, independent of `a_zc`/`b_sh`) alongside $f_0(X)$ in Tree 0 (or in a stacked commitment folded with a post-commit random challenge $\rho_{\text{zk}}$: $\tilde{f}_0 = f_0 + \rho_{\text{zk}} g$, where $g$ has its own linear claim $\langle w_0, g \rangle = \sigma_g$ emitted before $\rho_{\text{zk}}$).
   - Because $\tilde{f}_0 = f_0 + \rho_{\text{zk}} g$ is additively masked at *every* coordinate (not segregated into an unfolded half!), `f_1`, all Tree-1 leaves, `y_ood`, and **all 128 coefficients of `a_final`** are masked by $\rho_{\text{zk}} g_{\text{final}}$.
   - Mask the WHIR R0/R1/Final sumcheck rounds with a dedicated fresh Libra polynomial $g_{\text{whir}}$ (committed in $g$ or Half 1 with fresh DOF $\ge 2 \cdot (k_0 + k_1 + m_{\text{final}}) + 1 = 31$ EFs).
   - **Transparency note (mirroring `RULES.md` §7 for FRI):** Even with `B1`–`B3` fixed, declare the exact hiding-regime status honestly (e.g., `"by construction; formal simulator proof for folded-WHIR query transcript pending external review"` until a complete simulator proof over all $736$ Tree-0 + $128$ Tree-1 + $128$ `a_final` + sumcheck linear forms is audited).

---

## 6. Fiat-Shamir Transcript & 10-Site PoW Audit (`sha256.rs`, `whir.rs`, `merkle.rs`)

### 6.1 Complete Transcript & PoW Binding Trace

Every challenge and every PoW site in `whir.rs` was traced in exact execution order:

1. `st_0 = SHA256("whir-m1-v1")`
2. `observe_base_slice(ROOT[0..4] || NF[0..4] || CTX[0..4])` (96 B) -> binds all 12 public values.
3. `observe_bytes(rt0)` (32 B) -> binds Tree-0 Merkle root.
4. `observe_ef(h_zc)` -> squeeze `alpha_air`, `tau[0..10]`, `rho_zc`.
5. 10× Zerocheck: `observe_efs([c0, c2, c3, c4, c5])` (120 B) -> squeeze `r_zc[round]`.
6. `observe_efs(s_eval[8] || u_eval[8] || sn_eval[8] || v_g_zc)` (600 B).
7. `observe_ef(h_sh)` -> squeeze `beta_sh`, `rho_sh`.
8. 10× Shift SC: `observe_efs([c0, c2])` (48 B) -> squeeze `r_prime[round]`.
9. `observe_efs([sigma_shift, v_g_sh])` (48 B) -> squeeze `gamma_col`, `eta`.
10. **PoW Sites 1–5 (`WHIR R0 fold_pow[0] = 27`, `j = 0..4`):** `observe_efs([c0, c2])` -> **`verify_pow(27, nonce)`** -> squeeze `alphas0[j]`.
11. `observe_bytes(rt1)` (32 B) -> squeeze `z_ood` -> `observe_ef(y_ood)` (24 B).
12. **PoW Site 6 (`WHIR R0 query_pow[0] = 28`):** **`verify_pow(28, nonce)`** -> `squeeze_queries(23, 2^{19}-1)` -> squeeze `gamma1`.
13. **PoW Sites 7–9 (`WHIR R1 fold_pow[1] = 28`, `j = 0..2`):** `observe_efs([c0, c2])` -> **`verify_pow(28, nonce)`** -> squeeze `alphas1[j]`.
14. `observe_efs(a_final[128])` (3,072 B).
15. 7× Final SC: `observe_efs([c0, c2])` (48 B) -> squeeze `alpha_fin[j]`.
16. **PoW Site 10 (`WHIR R1 query_pow[1] = 28`):** **`verify_pow(28, nonce)`** -> `squeeze_queries(16, 2^{20}-1)`.

**Non-Amortization Verdict:** **PASS.** Every PoW site hashes the full 32-byte chained state `st` (which transitively commits `ROOT, NF, CTX, rt0`, and every preceding prover message and PoW output) together with `nonce_u64le` in a **single 64-byte SHA-256 block** (`sha256_40`, 40-byte payload -> 1 compression, zero midstate-skip discount) and updates `st = h`. No PoW site can skip prior state or amortize across proofs or sites.

### 6.2 Moderate & Minor Findings

- **`M1` (`MODERATE`, `sha256.rs:184–186`): `u64 % P` Modulo Bias in `squeeze_ef()`.**
  - Goldilocks $P = 2^{64} - 2^{32} + 1$ causes residues in $[0, 2^{32} - 2]$ to occur with probability $2 \cdot 2^{-64}$ per lane. In $\mathbb{F}_{p^3}$, $\max_x \Pr[X = x] = (2 / 2^{64})^3 = 8 \cdot 2^{-192}$ (`3.00` bits min-entropy loss).
  - Because the Johnson proximity-gap bad set has size $\approx 2^{88} \ll 2^{96} = |[0, 2^{32}-2]^3|$, worst-case soundness loses `3.00` bits on every $\mathbb{F}_{p^3}$ challenge round. While `PROD_128` (`fold_pow = [27, 28]`) still clears 128 bits after re-optimizing $\mu = [15, 7]$ (`130.41` bits; `130.34` bits even with `[BCIKS20]` constant `2`), `whir_bits.py`'s `--demo` default (`fold_pow = [26, 28]`) drops to `127.09 < 128` at fixed $\mu = [18, 8]$.
  - **Fix:** Use rejection sampling (`v < P`, matching Plonky3 `0d80373`) or 128-bit wide reduction (`u128 % P`, bias $< 2^{-64}$).
- **`M2` (`MODERATE`, `stark/calc/whir_bits.py`): Calculator Model Gaps & Unreviewed Status.**
  - (a) Byte model omits `336 B` for Final 7-round Sumcheck and `40 B` of outer ZK/shift scalars (`+376 B` total; true expected size `33,707 B`, not `33,331 B`);
  - (b) Soundness report omits 4 non-binding round terms (`outer_zerocheck_tau`, `outer_shift_beta`, `outer_eta_batch`, `final_sumcheck`), whereas `RULES.md` §7 requires every round term to be shown;
  - (c) `--demo` defaults (`fold_pow = (26, 28)`, `constraints = 53`) drift from `whir-m1` `PROD_128` (`fold_pow = [27, 28]`, `constraints = 51`);
  - (d) ZK check (`lines 756–758`) does not verify folded-variable ordering or outer-evaluation blinding (missed `B1`–`B3`);
  - (e) Module remains `experimental, unreviewed` until an independent external reviewer audits `whir_bits.py` against `[BCIKS20]` + `[ACFY25]`.
- **`M3` (`MODERATE`, `sha256.rs:145–228`, `whir.rs:615, 1311`): Unbound Parameters & Missing Framing Tags in Transcript.**
  - `Transcript::new()` hashes only `b"whir-m1-v1"`, omitting `WhirConfig` (`fold_pow`, `query_pow`) and domain/query geometry (`M0, LB0, K0, Q0, M1, LB1, K1, Q1, G1_SHIFT`). `observe_bytes` and `verify_pow` lack explicit tag bytes (relying on static message lengths $\ge 24$ B vs `8` B vs `1`/`2` B). Fix by binding the canonical parameter header in `Transcript::new()` and prefixing `observe` (`0x00 || u32le(len)`) and `pow` (`0x03`).
- **`M4` (`MODERATE`, `whir.rs:427, 499`, `merkle.rs:19`, `sha256.rs:253`): Unconditional `std::thread::scope` Breaks `wasm32-wasip1`.**
  - All 4 parallel loops call `std::thread::scope` unconditionally, which panics on single-threaded `wasm32-wasip1` targets required by `RULES.md` §3 (`prover/` must be deterministic WASM or JS). Gate parallelism behind `#[cfg(not(target_arch = "wasm32"))]` (or compile for `wasm32-wasip1-threads` if the harness runtime supports WASI threads).
- **`m1` (`MINOR`, `merkle.rs:131–133`):** Merkle leaf (`272 B` / `208 B`) and internal node (`64 B`) hashes lack `0x00`/`0x01` domain tags. Safe under fixed tree heights (`19`, `20`) and distinct preimage lengths, but worth documenting in `ARGUMENT.md` or tagging explicitly.
- **`m2` (`MINOR`, `whir.rs:59–90`):** `zk_seed` is `u64` (64 bits; fine for deterministic benchmark vectors, insufficient for production deployment where $\ge 128$-bit CSPRNG entropy is required) and `fill_randomizer` uses `u64 % P`.
- **`m3` (`MINOR`, `whir.rs:1305–1309`):** `verify_m1` checks `CTX` lanes `< P` rather than `< 2^{56}` (`AIR-SPEC.md` §3.1). Enforce `ctx[k].0 < (1u64 << 56)`.
- **`m4` (`MINOR`, `whir.rs:662–822`):** Zerocheck rounds `5..9` have max AIR degree `4`, not `5`. Keeping degree `5` is sound and exact; lowering rounds `5..9` to degree `4` saves `120 B`.

---

## 7. Pre-Submission Remediation Checklist for `whir-m1`

Before `whir-m1` can target `private-spend.open-system.bch-2026.128`:

1. **[MUST — `B1`, `B2`, `B3`]** Implement full zero-knowledge: row-blinding variable $x_{10}$ for outer Zerocheck/Shift evaluations, additive companion blinding MLE $\tilde{f}_0 = f_0 + \rho_{\text{zk}} g$ for Tree-0/Tree-1/`a_final` hiding, and dedicated fresh Libra masks for WHIR R0/R1/Final sumchecks. Re-audit hiding DOF and simulator construction.
2. **[SHOULD — `M1`]** Replace `u64 % P` in `Transcript::squeeze_ef()` with rejection sampling (`v < P`) or `u128 % P` wide reduction (and mirror in CashVM Script).
3. **[MUST — `M2`]** Update `stark/calc/whir_bits.py` to (i) include the Final 7-round Sumcheck (`+336 B` and `final_sumcheck` round term), (ii) include `outer_zerocheck_tau`, `outer_shift_beta`, `outer_eta_batch`, (iii) enforce ZK structural flags (blinded outer evals + companion blinding poly), and (iv) obtain an independent external calculator review (`RULES.md` §7).
4. **[SHOULD — `M3`, `m3`]** Bind full geometry + PoW parameters in `Transcript::new()`, add explicit observe/PoW tags, and enforce `CTX_k < 2^{56}` in `verify_m1`.
5. **[MUST — `M4`]** Gate `std::thread::scope` for `wasm32-wasip1` and compile a deterministic `prover/prover.wasm` conforming to the contract in `stark/OPEN-SYSTEM-WHIR.md`.
