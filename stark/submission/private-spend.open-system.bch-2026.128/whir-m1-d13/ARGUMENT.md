# WHIR-M1-D13 (`whir-m1-d13`) — 1-Round Open-System BCH-2026 Verifier

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`whir-m1-d13` is a single-transaction, 5-input BCH-2026 CashVM verifier for the `private-spend/M1`
statement (30-level Poseidon2-Goldilocks Merkle membership + nullifier derivation + transaction output
binding `CTX`), using a **3-phase compact M1 AIR ($32 \times 128$ trace, $M_0 = 13$)** with
**Multilinear Zerocheck + Shift Sumcheck + 1-Round Stacked-MLE WHIR (Tree 0 only)** over the
Goldilocks cubic extension $\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ ($p = 2^{64} - 2^{32} + 1$)
and FIPS 180-4 SHA-256.

- **Compact 3-Phase M1 AIR:** Compresses all 31 Poseidon2-Goldilocks permutations (1 nullifier + 30
  Merkle levels) into $32$ slots $\times$ $3$ active phases ($96$ active rows) + $32$ row-blinding
  randomizer rows ($128 = 2^7$ rows $\times$ $32$ columns = $4{,}096$ cells), with $109$ constraints of
  max degree $7$ (degree-$8$ zerocheck with $\text{eq}_5(\tau, x_{0..4})$ and phase selectors).
- **1-Round Committed MLE (Tree 0 only):** $M_0 = 13$ variables ($2^{13} = 8{,}192$ base-field
  evaluations: $4{,}096$ trace cells at $X_0 = 0$ + $4{,}096$ randomizer cells at $X_0 = 1$), starting
  blowup $\ell_0 = 12$ ($N_0 = 2^{25}$, $\rho_0 = 2^{-12}$), single folding round $k_0 = 6$ directly to
  $M_{\text{final}} = 7$ ($128$ explicit extension-field monomials), and a single pruned SHA-256 Merkle
  tree of height $19$ (cap $0$) with $q_0 = 18$ queries (no Tree 1, no OOD round).
- **Proof-of-Work:** `foldPow = [25]` (6 rounds $\times$ 25-bit in R0) and `queryPow = [25]` before
  Tree 0 query sampling (all $\le 28$-bit cap).
- **Soundness (`whir_bits.py 0.4.0-draft`, published theorems only):**
  - Standard Johnson regime (`multifoldConservative: false`): $\lambda_{\text{IOP}} = 131.21$ bits
    (binding round `r0_query`, $\mu = [7]$), multi-step union sum $> 129.2$ bits, $\lambda = 128.00$
    bits, strict digest $127.21$ bits.
  - Conservative multifold check (`multifoldConservative: true`): $\lambda_{\text{IOP}} = 129.94$ bits
    (binding round `r0_query`), multi-step union sum $> 129.5$ bits — clearing $\ge 128$ bits even under
    the conservative multifold union bound.

## 2. Zero-Knowledge & Transcript Hardening (`B1`–`B3`, `M1`, `M3`, `m3`)

- **B1 (Final-polynomial blinding via LSB selector `X_0`):** The witness/randomizer selector $X_0$ sits
  at bit 0 (LSB) and is folded in WHIR Round 0 step 0. Block-spread Libra masks occupy only $X_3..X_5 = 0$,
  leaving 4,096 fresh base randomizers ($> 3.5\times$ the 1,152 opened Tree 0 cells) masking `a_final`.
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
  `whir-m1-d13-v1`, full geometry, ZK flags, and PoW bits; every step uses explicit 1-byte tags
  (`0x00` observe, `0x01` squeeze EF, `0x02` squeeze queries, `0x03` PoW).
- **m3 (CTX lane range & canonical residues):** CashVM introspection derives `CTX` directly from the
  verdict transaction's outputs as four 56-bit LE lanes ($< 2^{56}$). Every field lane in `NF`, outer
  sumchecks, outer evaluations, `a_final`, and Tree 0 leaves is verified strictly $< p$.

## 3. Five-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends an identical **70 B bare P2S** locking script (`code/R.hex`) that
enforces `TXINPUTCOUNT == 5`, checks `UTXOBYTECODE == ACTIVEBYTECODE` across all 5 inputs,
pins `SHA256(blob1)` on Input 1's first push, defines `blob1` (9877 B), and dispatches
by `INPUTINDEX`:

| Input | Role | Unlocking Stack (`DEPTH` checked) | Checks Owned |
|---|---|---|---|
| **0** | `HEAD` | `[NF(32), PHEAD, SHARED]` (depth 3) | `NF < p`; `CTX` output introspection; full domain-separated FS transcript; all 7 PoWs; 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)` (all 384 `a_final` lanes $< p$); `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=18)`; terminal equation combining `AUX48` |
| **1** | `CODE` | `[blob1(9877 B), AUX48(48)]` (depth 2) | Carries single compacted code blob; verifies `AUX48 = AIR_V || W0_V` via `EVAL_AIR` (109 constraints, 40 S-boxes against `ROOT_T0` and `NF`) and `EVAL_W0` ($M_0 = 13$ weight + spread Libra masks) |
| **2** | `TREE-0p0` | `[L0(3168), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (3600 - |S0|) NUM2BIN`; Post-Order DFS pruned SHA-256 Merkle ($h=19$) vs `rt0`; fused base-field `k0=6` `LSHIFTNUM` fold ($< p$ checked) verified against `FINAL_EVAL(a_final, u)` for queries `0..6` |
| **3** | `TREE-0p1` | `[L1(3168), S1, PAD1]` (depth 3) | Same checks for queries `6..12` |
| **4** | `TREE-0p2` | `[L2, S2, PAD2]` (depth 3) | Same checks for queries `12..u0` |

## 4. Zero Malleable Pushes (`malleablePushes: []`)

Inputs 2–4 use a constant-total-size checked zero-pad `PAD_i` satisfying
`PAD_i == OP_0 (3600 - |SIBS_i|) OP_NUM2BIN`. The mathematical maximum pruned sibling bytes for
$q = 6$ leaves at height $19$ (cap $0$) is $98 \times 32 = 3{,}136$ B, so `PAD_i` always lies in
$[464, 3600]$ B (constant 3-byte `OP_PUSHDATA2` push header $\Rightarrow$ strictly constant tx
size, worst-case 98-odd-sib op-cost $\le 96.5\%$, and **0 malleable bytes**).

## 5. Deterministic WASI Prover

`prover/prover.wasm` (729,491 B, zero-dependency pure Rust compiled for
`wasm32-wasip1`) implements `version`, `prove`, `verify`, and `defects` (6 consistent-transcript
defects: `witness`, `pow-fold`, `pow-query`, `air`, `zc`, `sh`) with 100% deterministic
execution from `(treeId, noteIndex, ctxHex, zkSeedHex)` and zero reliance on OS time or randomness.
