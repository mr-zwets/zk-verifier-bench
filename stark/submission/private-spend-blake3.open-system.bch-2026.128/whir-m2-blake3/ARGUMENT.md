# WHIR-M2-BLAKE3 (`whir-m2-blake3`) — 11-Input 100% Hash-Only Private Spend BCH-2026 Verifier

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`whir-m2-blake3` is a single-transaction, **11-input** BCH-2026 CashVM verifier for the
`private-spend-blake3/M2` statement (**zero algebraic hashes anywhere** — depth-20 unmodified
single-chunk **BLAKE3** Merkle membership + note commitment `BLAKE3(sk || value_tag)` + nullifier
`BLAKE3(sk || domain_nf)` + transaction output context `CTX = SHA-256(outputs)`):

1. **Quarter-G + 4-Bit XOR Decomposition (`32` columns $\times$ `8,192 = 2^{13}` rows):**
   Compresses all 22 unmodified BLAKE3 single-chunk compressions (1 commitment + 1 nullifier +
   20 Merkle levels, 7 rounds $\times$ 8 G-functions $\times$ 4 quarter-G steps + finalization +
   IV/state/message-schedule wiring) plus a `256`-row `XOR4` lookup table and `2,048` B2
   row-blinding randomizer rows into $32 \times 8{,}192 = 262{,}144$ Goldilocks cells, enforced
   by $38$ AIR constraints of max degree $5$ (degree-6 zerocheck) and a single **1-phase
   GKR-LogUp** ($d = 15$, $32{,}768$ fraction leaves = $9{,}000$ B proof).
2. **3-Round Goldilocks$^3$ WHIR ($M_0 = 19, \ell_0 = 8, K = [5, 4, 3], Q = [26, 17, 14]$):**
   Commits to $2^{19} = 524{,}288$ base-field evaluations ($2^{18}$ trace cells at $X_0 = 0$ +
   $2^{18}$ randomizer cells at $X_0 = 1$) at starting blowup $\ell_0 = 8$ ($N_0 = 2^{27}$),
   folding $k = [5, 4, 3]$ across 3 pruned SHA-256 Merkle trees of height $h = 22$ (cap $0$) with
   1 OOD sample per intermediate round to $M_{\text{final}} = 7$ ($128$ explicit extension-field
   monomials).
3. **Per-Round Tightened Proof-of-Work (`foldPow = [21, 27, 21]`, `queryPow = [28, 28, 27]`):**
   All PoW sites are strictly $\le 28$-bit cap and clear $\ge 128$ bits under **both**
   conservative multifold (`multifoldConservative: true`) and standard Johnson bounds:
   - Conservative Johnson (`multifoldConservative: true`, declared in `claims.json`):
     $\lambda_{\text{IOP}} = 128.31$ bits (binding round `r1_query`, $\mu = [5, 7, 3]$),
     $\lambda = 128.00$ bits, DKT26 preprint $= 129.00$ bits, strict digest $= 127.21$ bits.
   - Standard Johnson (`multifoldConservative: false`):
     $\lambda_{\text{IOP}} = 128.42$ bits (binding round `r0_query`, $\mu = [5, 8, 3]$),
     $\lambda = 128.00$ bits, DKT26 preprint $= 129.00$ bits.
   - The 15-layer degree-3 GKR-LogUp sumcheck over $\mathbb{F}_{p^3}$ adds soundness error
     $\le 15 \cdot 3 \cdot 15 / p^3 < 2^{-182.6}$ (non-binding by $> 54$ bits).

## 2. Zero-Knowledge & Transcript Hardening (`B1`–`B3`, `M1`, `M3`, `m3`)

- **B1 (Final-polynomial blinding via LSB selector $X_0$):** The witness/randomizer selector
  $X_0$ sits at bit 0 (LSB) and is folded at WHIR Round 0 step 0. Block-spread Libra masks
  occupy $106 \times 3 = 318$ entries in $X_0 = 1$, leaving $> 261{,}800$ fresh base randomizers
  ($> 314\times$ the $26 \times 32 = 832$ opened Tree 0 cells) masking `a_final`.
- **B2 (Outer evaluation & GKR blinding):** Rows `5,888..8,191` hold 2,048 uniform randomizer
  rows per column (`256` active-complement rows for `XOR4` + `2,048` blinding rows, with
  cancelling $\pm$ pairs in GKR-LogUp), uniformly blinding all 36 outer column/shift
  evaluations, `sigma_shift`, and GKR boundary values.
- **B3 (WHIR sumcheck & Merkle hiding):** Dedicated Libra masks blind both outer sumchecks;
  folding $X_0$ at R0 step 0 masks WHIR sumchecks; every Tree 0/1/2 leaf carries a 128-bit
  (16 B) deterministic leaf salt derived from `zkSeedHex`.
- **M1 / M3 / m3:** Exact bias-free rejection sampling over $\mathbb{F}_{p^3}$; domain-separated
  SHA-256 Fiat-Shamir transcript (`whir-m2-b3` + full geometry/ZK/PoW header + 1-byte tags
  `0x00..0x03`); CashVM introspection derives `CTX` directly from the verdict transaction's
  outputs as four 56-bit LE lanes; all Goldilocks limbs are checked strictly $< p$.

## 3. Eleven-Input 2-Blob CashVM Architecture & Check Ownership

Every input spends an identical **70 B bare P2S** locking script (`code/R.hex`) that enforces
`TXINPUTCOUNT == 11`, checks `UTXOBYTECODE == ACTIVEBYTECODE` across all 11 inputs, pins
`SHA256(blob1)` on Input 1's first push, defines `blob1` (`9,399 B`), and dispatches by
`INPUTINDEX`:

| Input | Role | Checks Owned |
|---|---|---|
| **0** | `HEAD` | `CTX` output introspection; full domain-separated FS transcript; all 15 PoWs (`5×21b`, `4×27b`, `3×21b`, `28b`, `28b`, `27b`); 13-rd deg-6 Zerocheck & 13-rd deg-2 Shift SC; WHIR R0/R1/R2 + Final SC; `SHARED` binding + `SQZ_Q_VERIFY(Q0=26, Q1=17, Q2=14)`; terminal equations combining `AUX24_W`, `AUX48_AL`, `HANDOFF_1`, and `TREE-0/1` `OUT48` sums |
| **1** | `CODE_CORE + W0` | Carries `blob1` (`9,399 B`); verifies `AUX24_W = EVAL_FINAL_MLE(128) * (EVAL_W0_M2 + OOD_0/1 + TREE-0/1 eq sums)` |
| **2** | `CODE_AIR` | Carries `blob2` (`5,329 B`, pinned by SHA-256 in `blob1`) + 60 B checked zero-pad; verifies `AUX48_AL = AIR_V || LEAF_V` (38 M2-BLAKE3 AIR constraints against `ROOT_T0` & `NF` + 16-entry 4-group GKR-LogUp leaf numerator/denominator) |
| **3** | `GKR-p0` | GKR-LogUp layers `0..11` (layer 0 sum `== 0` + 66 degree-3 sumcheck rounds) + 1,750 B checked zero-pad -> `HANDOFF_0` (`368 B`) |
| **4, 5, 6** | `TREE-0p0/1/2` | `9, 9, 8` Tree 0 leaves; checked zero-pad (`5408 / 5408 / 4864 B` fixed sibling buffer + `sibCount2B`); Post-Order DFS pruned SHA-256 Merkle ($h=22$) vs `rt0`; base-field $k_0=5$ fold + hoisted `z1` `EVAL_EQ_POW_BASE` -> `OUT48` `(sumS, sumW)` |
| **7, 8** | `TREE-1p0/1` | `9, 8` Tree 1 leaves; checked zero-pad (`5408 / 4864 B`); pruned Merkle ($h=22$) vs `rt1`; EF $k_1=4$ fold + hoisted `z2` `EVAL_EQ_POW_BASE` -> `OUT48` `(sumS, sumW)` |
| **9** | `TREE-2p0` | `7` Tree 2 leaves; checked zero-pad (`4288 B`); pruned Merkle ($h=22$) vs `rt2`; EF $k_2=3$ fold verified directly against `EVAL_FINAL_POLY(a_final, u)` |
| **10** | `TREE-2p1 + GKR-p1` | Remaining `7` Tree 2 leaves (`4288 B` checked zero-pad) + GKR-LogUp layers `12..14` from `HANDOFF_0` -> `HANDOFF_1` (`440 B`, verified by `IN 0`) |

## 4. Zero Malleable Pushes & Constant Unlocking Sizes (`malleablePushes: []`)

- `IN 2` (`AIR_PAD = 60 B`) and `IN 3` (`GKR_PAD = 1,750 B`) verify every pad byte `== 0x00`
  via `OP_0 <N> OP_NUM2BIN OP_EQUALVERIFY`.
- `IN 4..10` concatenate `sibs || zero_pad` into a single constant-length push
  (`5408 B` for 9 leaves, `4864 B` for 8 leaves, `4288 B` for 7 leaves — the exact mathematical
  worst-case pruned sibling counts $169, 152, 134 \times 32$ B in a height-22 binary tree)
  paired with a 2-byte `sibCount2B` and verify `tail == OP_0 (TARGET - sibCount2B) OP_NUM2BIN`.
- Every unlocking script has **0 malleable bytes**, constant size across all sibling
  configurations, and worst-case op-cost $< 99\%$ under BCHN v29.1.0 `OP_DEFINE` billing.

## 5. Deterministic WASI Prover (4-Way SIMD128 PoW & Merkle SHA-256)

`prover/prover.wasm` (zero-dependency pure Rust compiled for `wasm32-wasip1` with `+simd128`)
implements `version`, `info`, `prove`, `verify`, and `defects` (5 consistent-transcript defects:
`witness`, `ood`, `pow-fold`, `final-sc`, `pow-query`) with 100% deterministic lowest-nonce PoW
and zero reliance on OS time or randomness.
