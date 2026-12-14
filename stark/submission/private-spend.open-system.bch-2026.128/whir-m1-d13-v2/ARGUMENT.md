# WHIR-M1-D13-v2 (`whir-m1-d13-v2`) — 4-Input Sub-36 KB Open-System BCH-2026 Verifier

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`whir-m1-d13-v2` is a single-transaction, **4-input** BCH-2026 CashVM verifier for the
`private-spend/M1` statement (30-level Poseidon2-Goldilocks Merkle membership + nullifier derivation
+ transaction output binding `CTX`), combining three structural improvements over `whir-m1-d13`:

1. **`PROD_LB12_Q17` Geometry ($q_0 = 17$, `foldPow = [27]`, `queryPow = [28]`):** Cuts one Tree-0
   query ($18 \to 17$) while staying strictly within `powCapBitsPerSite = 28` and clearing $\ge 128$
   bits in standard Johnson, conservative multifold, and Lean 4 multi-step union-sum bounds
   (`VerifierSoundness.WhirM1D13.prodQ17StdConfig`).
2. **32-S-box Compact 3-Phase M1 AIR ($M_E \cdot s_{\text{in}}$ in Phase 0):** Storing
   $s_0 = M_E \cdot s_{\text{in}}$ directly in Phase-0 columns `0..7` cuts total `EVAL_AIR` S-boxes
   from $40 \to 32$ ($-20\%$), eliminates `RC_INIT0_BLOB`, shares `HORNER_ME(y[0..8])` between
   Phase 0 and Phase 2, and recovers $s_{\text{in}} = M_E^{-1} \cdot \text{col}[0..7]$ linearly via
   `CashIR`-compiled `M4_INV35_ROW` / `M4_INV35_P` / `ME_INV_SPLIT`.
3. **4-Input `9q + 8q` Single-Blob Layout + Negated-Butterfly `QUAD_STEP` + Unrolled `GH=16`
   `FINAL_EVAL`:** Eliminates an entire funding & spending input ($5 \to 4$ inputs), shrinks `blob1`
   to **9528 B** (using 13 `CashIR`-compiled kernels including Lean-4-certified
   `UNP_EF` & `MULE_PK`), and reduces total score by **~2,700 B (-7.0%)** below `whir-m1-d13`
   (sub-36 KB even on the largest-output statement `public/03`).

- **Compact 3-Phase M1 AIR:** Compresses all 31 Poseidon2-Goldilocks permutations (1 nullifier + 30
  Merkle levels) into $32$ slots $\times$ $3$ active phases ($96$ active rows) + $32$ row-blinding
  randomizer rows ($128 = 2^7$ rows $\times$ $32$ columns = $4{,}096$ cells), with $109$ constraints of
  max degree $7$ (degree-$8$ zerocheck with $\text{eq}_5(\tau, x_{0..4})$ and phase selectors).
- **1-Round Committed MLE (Tree 0 only):** $M_0 = 13$ variables ($2^{13} = 8{,}192$ base-field
  evaluations: $4{,}096$ trace cells at $X_0 = 0$ + $4{,}096$ randomizer cells at $X_0 = 1$), starting
  blowup $\ell_0 = 12$ ($N_0 = 2^{25}$, $\rho_0 = 2^{-12}$), single folding round $k_0 = 6$ directly to
  $M_{\text{final}} = 7$ ($128$ explicit extension-field monomials), and a single pruned SHA-256 Merkle
  tree of height $19$ (cap $0$) with $q_0 = 17$ queries (no Tree 1, no OOD round).
- **Proof-of-Work:** `foldPow = [27]` (6 rounds $\times$ 27-bit in R0) and `queryPow = [28]` before
  Tree 0 query sampling (all $\le 28$-bit cap).
- **Soundness (`whir_bits.py 0.4.0-draft`, published theorems only):**
  - Standard Johnson regime (`multifoldConservative: false`): $\lambda_{\text{IOP}} = 129.00$ bits
    (binding round `r0_query`, $\mu = [12]$), $\lambda = 128.00$ bits, strict digest $127.21$ bits;
    at union-optimal slack $\mu = [7]$ the full multi-step union sum clears $128.17$ bits (formally
    checked in Lean 4 `WhirM1D13.lean`).
  - Conservative multifold check (`multifoldConservative: true`): $\lambda_{\text{IOP}} = 128.26$ bits
    (binding round `r0_fold_pg`, $\mu = [7]$) — clearing $\ge 128$ bits even under the conservative
    $63\times$ multifold curve bound.

## 2. Zero-Knowledge & Transcript Hardening (`B1`–`B3`, `M1`, `M3`, `m3`)

- **B1 (Final-polynomial blinding via LSB selector `X_0`):** The witness/randomizer selector $X_0$ sits
  at bit 0 (LSB) and is folded in WHIR Round 0 step 0. Block-spread Libra masks occupy only $X_3..X_5 = 0$,
  leaving 4,096 fresh base randomizers ($> 3.7\times$ the 1,088 opened Tree 0 cells) masking `a_final`.
- **B2 (Outer evaluation blinding via phase 3):** Rows $96..127$ (phase $3$, $(x_5, x_6) = (1, 1)$) hold
  32 uniform random Goldilocks rows per column. Zerocheck selects phases $0, 1, 2$ exclusively, and
  Shift Sumcheck couples phase $3$ to itself via $\text{next}_5$, uniformly blinding all 44 outer column
  evaluations and `sigma_shift`.
- **B3 (WHIR sumcheck & Merkle hiding):** Dedicated Libra masks blind both outer sumchecks; folding
  $X_0$ at R0 step 0 masks the WHIR R0 and Final sumchecks; every 512 B Tree 0 leaf carries a 128-bit
  (16 B) deterministic leaf salt derived from `zkSeedHex`.
- **M1 (Bias-free rejection sampling):** `SQZ_EF` in both Rust and CashVM performs exact rejection
  sampling over $\mathbb{F}_{p^3}$ (rejecting any 64-bit lane $\ge p$).
- **M3 (Domain-separated transcript):** Initial state `SHA256(domainHeader)` pins protocol tag
  `whir-m1-d13-v2`, full geometry, ZK flags, and PoW bits; every step uses explicit 1-byte tags
  (`0x00` observe, `0x01` squeeze EF, `0x02` squeeze queries, `0x03` PoW).
- **m3 (CTX lane range & canonical residues):** CashVM introspection derives `CTX` directly from the
  verdict transaction's outputs as four 56-bit LE lanes ($< 2^{56}$). Every field lane in `NF`, outer
  sumchecks, outer evaluations, `a_final`, and Tree 0 leaves is verified strictly $< p$.

## 3. Four-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends an identical **70 B bare P2S** locking script (`code/R.hex`) that
enforces `TXINPUTCOUNT == 4`, checks `UTXOBYTECODE == ACTIVEBYTECODE` across all 4 inputs,
pins `SHA256(blob1)` on Input 1's first push, defines `blob1` (9528 B), and dispatches
by `INPUTINDEX`:

| Input | Role | Unlocking Stack (`DEPTH` checked) | Checks Owned |
|---|---|---|---|
| **0** | `HEAD` | `[NF(32), PHEAD, SHARED]` (depth 3) | `NF < p`; `CTX` output introspection; full domain-separated FS transcript; all 7 PoWs (6×27b + 28b); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)` (all 384 `a_final` lanes $< p$); `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=17)`; terminal equation combining `AUX48` |
| **1** | `CODE` | `[blob1(9528 B), AUX48(48)]` (depth 2) | Carries single compacted code blob; verifies `AUX48 = AIR_V || W0_V` via 32-S-box `EVAL_AIR` (109 constraints against `ROOT_T0` and `NF`) and `EVAL_W0` ($M_0 = 13$ weight + spread Libra masks) |
| **2** | `TREE-0p0` | `[L0(4752), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (4800 - |S0|) NUM2BIN`; Post-Order DFS pruned SHA-256 Merkle ($h=19$) vs `rt0`; negated-butterfly base-field `k0=6` `LSHIFTNUM` fold ($< p$ checked) verified against unrolled `GH=16` `FINAL_EVAL(a_final, u)` for queries `0..9` |
| **3** | `TREE-0p1` | `[L1(4224), S1, PAD1]` (depth 3) | Checked zero-pad `PAD1 == 0 (4352 - |S1|) NUM2BIN`; same checks for queries `9..u0` (8 queries) |

## 4. Zero Malleable Pushes & Guaranteed Constant Size (`malleablePushes: []`)

Inputs 2 and 3 use constant-total-size checked zero-pads `PAD_0` and `PAD_1` satisfying
`PAD_i == OP_0 (TARGET_i - |SIBS_i|) OP_NUM2BIN` with `TARGET = [4800, 4352]`:
- **Input 2 ($q = 9, h = 19$):** Mathematical maximum pruned siblings is $142 \times 32 = 4{,}544$ B,
  so `PAD_0` always lies in $[256, 4800]$ B (strictly 3-byte `OP_PUSHDATA2` header).
- **Input 3 ($q = 8, h = 19$):** Mathematical maximum pruned siblings is $128 \times 32 = 4{,}096$ B,
  so `PAD_1` always lies in $[256, 4352]$ B (strictly 3-byte `OP_PUSHDATA2` header).
- Both inputs therefore have **mathematically guaranteed constant unlocking sizes** across all
  possible sibling counts, **0 malleable bytes**, and worst-case all-odd-sibling op-cost $< 98.7\%$.

## 5. Deterministic WASI Prover (4-Way SIMD128 PoW)

`prover/prover.wasm` (766,728 B, zero-dependency pure Rust compiled for
`wasm32-wasip1` with `+simd128`) implements `version`, `info`, `prove`, `verify`, and `defects`
(6 consistent-transcript defects: `witness`, `pow-fold`, `pow-query`, `air`, `zc`, `sh`) with
100% deterministic lowest-nonce PoW execution from `(treeId, noteIndex, ctxHex, zkSeedHex)` and
zero reliance on OS time or randomness.
