# WHIR-M1 v2 (`whir-m1-v2`) — Open-System BCH-2026 Verifier

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`whir-m1-v2` is a single-transaction, 6-input BCH-2026 CashVM verifier for the `private-spend/M1`
statement (30-level Poseidon2-Goldilocks Merkle membership + nullifier derivation + transaction output
binding `CTX`), using **Multilinear Zerocheck + Shift Sumcheck + Stacked-MLE WHIR** over
Goldilocks cubic extension $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ ($p = 2^{64} - 2^{32} + 1$)
with FIPS 180-4 SHA-256.

- **Committed MLE:** $M_0 = 16$ variables ($2^{16} = 65{,}536$ base-field evaluations), starting blowup
  $\ell_0 = 10$ ($N_0 = 2^{26}$, $\rho_0 = 2^{-10}$), two folding rounds $k = (5, 4)$ to
  $M_{\text{final}} = 7$ ($128$ explicit extension-field monomials), domain shrink $s_{\text{dom}} = 1$
  ($M_1 = 11$, $\ell_1 = 14$, $N_1 = 2^{25}$, $\rho_1 = 2^{-14}$), $1$ OOD sample, pruned SHA-256
  Merkle trees of height $21$ (cap $0$) with $q = (21, 15)$ queries.
- **Proof-of-Work:** `foldPow = [22, 23]` (5 rounds $\times$ 22-bit in R0, 4 rounds $\times$ 23-bit
  in R1) and `queryPow = [26, 26]` before Tree 0 and Tree 1 query sampling (all $\le 28$-bit cap).
- **Soundness (`whir_bits.py 0.4.0-draft`, experimental/unreviewed):**
  - Standard Johnson regime (`multifoldConservative: false`): $\lambda_{\text{IOP}} = 128.94$ bits
    (binding round `r1_query`, $\mu = [8, 5]$), $\lambda = 128.00$ bits, strict digest $127.21$ bits.
  - Conservative multifold check (`multifoldConservative: true`): $\lambda_{\text{IOP}} = 128.11$ bits
    (binding round `r0_query`, $\mu = [5, 4]$) — still $\ge 128$ bits even under the conservative bound.
- **Outer AIR:** Exact 16-column $\times$ 1024-row M1 Poseidon2 witness trace (analytic `z` elimination
  gives 51 constraints of max degree 4), extended to 2048 rows ($\text{logRows} = 11$) by row-blinding
  variable $x_{10}$.

## 2. Zero-Knowledge & Transcript Hardening (`B1`–`B3`, `M1`, `M3`, `m3`)

- **B1 (Final-polynomial & OOD blinding via LSB selector `X_0`):** The witness/randomizer selector
  $X_0$ is placed at bit 0 (LSB) and folded in WHIR Round 0 step 0. Block-spread Libra masks occupy only
  $X_1 \dots X_4 = 0$, leaving 15 fresh independent base-field randomizers per 16-element R0 fold block
  (240 disjoint base randomizers per coefficient of `a_final[0..128]`).
- **B2 (Outer evaluation blinding via row-blinding variable `x_10`):** Half 0 ($x_{10} = 0$) holds the
  real 1024-row M1 trace; Half 1 ($x_{10} = 1$) holds 1024 uniform random Goldilocks rows per column.
  Zerocheck gates the AIR by $(1 - x_{10}) \cdot \text{eq}_{10}(\tau, x_{0..9}) \cdot \text{AIR}(x)$
  (degree $\le 5$) and Shift Sumcheck uses $\text{next}_{10}(r_{0..9}, y_{0..9}) \cdot \text{eq}_1(r_{10}, y_{10})$
  (degree 2), uniformly blinding all 24 outer column evaluations and `sigma_shift`.
- **B3 (WHIR sumcheck & Merkle hiding):** Dedicated Libra masks blind both outer sumchecks; folding
  $X_0$ at R0 step 0 supplies 32,531 fresh uniform base randomizers masking WHIR R0/R1/Final sumchecks;
  every Tree 0 and Tree 1 leaf carries a 128-bit (16 B) deterministic leaf salt derived from `zkSeedHex`.
- **M1 (Bias-free rejection sampling):** `SQZ_EF` in both Rust and CashVM performs exact rejection
  sampling over $\mathbb{F}_{p^3}$ (rejecting any 64-bit lane $\ge p$).
- **M3 (Domain-separated transcript):** Initial state `SHA256(domainHeader)` pins protocol version
  `whir-m1-v2`, full geometry, ZK flags, and PoW parameters; every step uses explicit 1-byte tags
  (`0x00` observe, `0x01` squeeze EF, `0x02` squeeze queries, `0x03` PoW).
- **m3 (CTX lane range & canonical residues):** CashVM introspection derives `CTX` directly from the
  verdict transaction's outputs as four 56-bit LE lanes ($< 2^{56}$). Every field lane in `NF`, outer
  sumchecks, outer evaluations, `a_final`, Tree 0 leaves, and Tree 1 leaves is verified strictly $< p$.

## 3. Six-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends an identical **70 B bare P2S** locking script (`code/R.hex`) that
enforces `TXINPUTCOUNT == 6`, checks `UTXOBYTECODE == ACTIVEBYTECODE` across all 6 inputs,
pins `SHA256(blob1)` on Input 1's first push, defines `blob1` (9911 B), and dispatches
by `INPUTINDEX`:

| Input | Role | Unlocking Stack (`DEPTH` checked) | Checks Owned |
|---|---|---|---|
| **0** | `HEAD` | `[NF(32), PHEAD, PTAIL, SHARED]` (depth 4) | `NF < p`; `CTX` output introspection; full domain-separated FS transcript; all 11 PoWs; 11-rd deg-5 Zerocheck & 11-rd deg-2 Shift SC; WHIR R0/R1/Final sumchecks; `SHARED[0..1160]` prefix + `SQZ_Q_VERIFY(Q0=21, Q1=15)`; terminal equation combining `AUX72` + `PVPW0/1` |
| **1** | `CODE` | `[blob1(9911 B), AUX72(72)]` (depth 2) | Carries single compacted code blob; verifies `AUX72 = F_FIN_V || AIR_V || W0_V` via `EVAL_FINAL_MLE` (checking all 384 `a_final` lanes $< p$), `EVAL_AIR` (all 51 M1 Poseidon2 constraints against `ROOT_T0` and `NF`), and `EVAL_W0` ($M_0=16$ weight + spread Libra masks) |
| **2** | `TREE-0p0` | `[PVPW0(48), L0a(2992), S0a, PAD2]` (depth 4) | Checked zero-pad `PAD2 == 0 (6400 - |S0a|) NUM2BIN`; pruned SHA-256 Merkle ($h=21$) vs `rt0`; base-field iFFT32 fold ($< p$ checked) + `EQ_POW11` partial sums `PV0 || PW0` for queries `0..11` |
| **3** | `TREE-0p1` | `[PVPW1(48), L0b, S0b, PAD3]` (depth 4) | Checked zero-pad `PAD3 == 0 (5888 - |S0b|) NUM2BIN`; pruned SHA-256 Merkle ($h=21$) vs `rt0`; base-field iFFT32 fold ($< p$ checked) + `EQ_POW11` partial sums `PV1 || PW1` for queries `11..u0` |
| **4** | `TREE-1p0` | `[L1a(3200), S1a, PAD4]` (depth 3) | Checked zero-pad `PAD4 == 0 (4864 - |S1a|) NUM2BIN`; pruned SHA-256 Merkle ($h=21$) vs `rt1`; $k_1=4$ EF fold ($< p$ checked) checked against `FINAL_EVAL(a_final, u)` for queries `0..8` |
| **5** | `TREE-1p1` | `[L1b, S1b, PAD5]` (depth 3) | Checked zero-pad `PAD5 == 0 (4480 - |S1b|) NUM2BIN`; pruned SHA-256 Merkle ($h=21$) vs `rt1`; $k_1=4$ EF fold ($< p$ checked) checked against `FINAL_EVAL(a_final, u)` for queries `8..u1` |

## 4. Zero Malleable Pushes (`malleablePushes: []`)

Inputs 2–5 use a constant-total-size checked zero-pad `PAD_i` satisfying
`PAD_i == OP_0 (TARGET_i - |SIBS_i|) OP_NUM2BIN` (`TARGET = {2: 6400, 3: 5888, 4: 4864, 5: 4480}`).
Every target strictly exceeds the mathematical maximum pruned sibling bytes at height 21 by $\ge 256$ B,
so every honest proof has constant unlocking sizes (for `u0=21, u1=15`), comfortable op-cost headroom
($\le 97.1\%$ worst input under patched BCHN `OP_DEFINE` accounting), and **0 malleable bytes**: any bit
flip, length change, or extra stack item on `PAD_i` is rejected by Script.

## 5. Deterministic WASI Prover

`prover/prover.wasm` (652,637 B, zero-dependency pure Rust compiled for
`wasm32-wasip1`) implements `prove`, `verify`, and `defects` (3 consistent-transcript defects:
`witness`, `pow`, `tree1-final`) with 100% deterministic execution from
`(treeId, noteIndex, ctxHex, zkSeedHex)` and zero reliance on OS time or randomness.
