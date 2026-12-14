# MiniVM-v2 (`minivm-v2`) — 4-Input Sub-36 KB Universal Post-Quantum zkVM Verifier on BCH-2026

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`minivm-v2` is a single-transaction, **4-input (< 36 KB)** **universal** BCH-2026 CashVM verifier
for the `general-program/G1` statement (8-register Goldilocks VM, 13 opcodes, 32-instruction ROM,
64 active cycles, bound to verdict transaction outputs via `CTX`), combining four structural
upgrades over `minivm-v1` (5 inputs, 38,631 B):

1. **`PROD_LB12_Q17` Geometry ($q_0 = 17$, `foldPow = [27]`, `queryPow = [28]`):** Cuts one
   Tree-0 query ($18 \to 17$) while staying strictly within `powCapBitsPerSite = 28` and clearing
   $\ge 128$ bits under both standard Johnson (`129.00` bits) and conservative multifold (`128.26` bits).
2. **4-Input `9q + 8q` Single-Blob Layout + Guaranteed Constant Size (`PAD_TARGETS = [4800, 4352]`):**
   Eliminates an entire funding & spending input ($5 \to 4$ inputs), shrinks average dead-weight
   padding by $> 60\%$, and mathematically guarantees `sizeConstant: true` & `0 B` malleability even
   at worst-case all-odd pruned sibling counts (142 sibs for `9q`, 128 sibs for `8q`).
3. **Packed 17B-Slot `ACC_STEP` + Factored Horner Gates in `EVAL_AIR`:** Hoists `COLSK(alpha)`
   once for 2-byte packed Horner accumulation across all 62 constraints, factors `notLast` (11
   constraints), `isFirst` (11 constraints), and `isLast` (5 constraints) out of consecutive
   Horner blocks (saving 24 extension-field multiplications), and loops Groups A/D/E + `DOT_EF_8`,
   shrinking `blob1` to **8,834 B** (down from 9,558 B) while
   keeping worst-case Input 1 op-cost $< 98\%$.
4. **`CashIR`-Compiled Kernels + Negated-Butterfly `QUAD_STEP` + Unrolled `GH=16` `FINAL_EVAL`:**
   Uses 7 `CashIR`-compiled primitives (`UNP_F`, `UNP_EF`, `PK_EF`, `OBS`, `CANON17`, `UNPK_SK`,
   `MULE_PK` — including Lean-4-certified `UNP_EF` & `MULE_PK`), negated-butterfly `QUAD_STEP`,
   and unrolled `GH=16` `FINAL_EVAL`.

- **100% Universal On-Chain Verifier (Zero Hardcoded Program Constants):** `code/R.hex` (70 B
  bare P2S) and `code/blob1.hex` (8,834 B compacted CashVM code blob)
  contain **no program bytecode or `PROG_HASH` constants**. Every statement supplies `PROG320`
  (`320 B` = `PROG_CTL[64] || PROG_IMM[256]`) in Input 0, verified on-chain against
  `PROG_HASH = SHA-256(PROG320)` and evaluated dynamically inside `EVAL_AIR` via 5-bit ROM lookup
  `eq5(pc0..pc4)`. The exact same bytecode verifies all 4 `G1` benchmark programs (`rollup_transfer`,
  `fibonacci_loop`, `hash_preimage_chain`, `escrow_settle`) and any other valid 32-instruction `G1` program.
- **Soundness (`whir_bits.py 0.4.0-draft`, published theorems only):**
  - Standard Johnson regime (`multifoldConservative: false`): $\lambda_{\text{IOP}} = 129.00$ bits
    (binding round `r0_query`, $\mu = [12]$), $\lambda = 128.00$ bits, strict digest $127.21$ bits.
  - Conservative multifold check (`multifoldConservative: true`): $\lambda_{\text{IOP}} = 128.26$ bits
    (binding round `r0_fold_pg`, $\mu = [7]$), clearing $\ge 128$ bits even under the conservative
    $63\times$ multifold curve bound.

## 2. Zero-Knowledge & Transcript Hardening (`B1`–`B3`, `M1`, `M3`, `m3`)

Although `general-program/G1` does not require zero-knowledge (`zeroKnowledgeRequired: false`),
`minivm-v2` implements full `B1`–`B3` zero-knowledge hiding of all private `WIT` witness values:
- **B1 (`foldedSelectorLsb`):** Selector $X_0$ sits at bit 0 (LSB) and is folded at WHIR R0 step 0;
  72 Libra masks leave 3,880 untouched base randomizers ($> 3.5\times$ the 1,088 opened Tree 0 cells).
- **B2 (`rowBlindingVar`):** Rows `64..127` ($x_6 = 1$) carry 64 uniform random Goldilocks rows per
  column, gated out by $(1 - x_6)$ in Zerocheck and shifted independently on `64..127`, uniformly
  blinding all 43 outer column evaluations and `sigma_shift`.
- **B3 (`whirFoldLibraMask`, `zkMaskSumcheck`, `saltBytes: 16`):** Dedicated Libra masks blind both
  outer sumchecks; every 512 B Tree 0 leaf carries a 128-bit (16 B) deterministic leaf salt.
- **M1 / M3 / m3:** Exact bias-free rejection sampling over $\mathbb{F}_{p^3}$; domain-separated
  SHA-256 transcript pinning `minivm-d13-v02` + geometry + ZK/PoW flags + `PROG_HASH || STATE_IN || STATE_OUT || CTX`;
  strict $< p$ canonical checks on `STATE_IN`, `STATE_OUT`, `PROG_IMM`, all outer sumcheck/eval lanes,
  `a_final`, and Tree 0 leaves; strict $< 2^{56}$ `CTX` lanes computed directly via CashVM introspection.

## 3. Four-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends the identical **70 B bare P2S** locking script (`code/R.hex`) that enforces
`TXINPUTCOUNT == 4`, checks `UTXOBYTECODE == ACTIVEBYTECODE` on all 4 inputs, pins `SHA256(blob1)`
on Input 1's first push, defines `blob1` (8,834 B), and dispatches by `INPUTINDEX`:

| Input | Role | Unlocking Stack (`DEPTH` checked) | Checks Owned |
|---|---|---|---|
| **0** | `HEAD` | `[PUB96(96), PROG320(320), PHEAD(6616), SHARED]` (depth 4) | `PUB96`/`PROG320`/`PHEAD` exact sizes; `SHA256(PROG320) == PROG_HASH`; `PROG_IMM[0..32] < p`, `STATE_IN[0..4] < p`, `STATE_OUT[0..4] < p`; `CTX` output introspection; full domain-separated FS transcript; all 7 PoWs (6×27b + 28b); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)` (all 384 `a_final` lanes $< p$); `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=17)`; terminal WHIR equation combining `AUX48` |
| **1** | `CODE` | `[blob1(8834 B), AUX48(48)]` (depth 2) | Carries single compacted code blob; verifies `AUX48 = AIR_V || W0_V` via packed-`ACC_STEP` `EVAL_AIR` (all 62 MiniVM AIR constraints over dynamic `PROG320`, `STATE_IN`, `STATE_OUT`) and `EVAL_W0` ($M_0 = 13$ weight + spread Libra masks for `NEXT_COLS = 0..10`) |
| **2** | `TREE-0p0` | `[L0(4752), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (4800 - |S0|) NUM2BIN`; Post-Order DFS pruned SHA-256 Merkle ($h=19$) vs `rt0`; negated-butterfly base-field `k0=6` fold ($< p$ checked) verified against unrolled `GH=16` `FINAL_EVAL(a_final, u)` for queries `0..9` |
| **3** | `TREE-0p1` | `[L1(4224), S1, PAD1]` (depth 3) | Checked zero-pad `PAD1 == 0 (4352 - |S1|) NUM2BIN`; same checks for queries `9..u0` (8 queries) |

## 4. Zero Malleable Pushes & Guaranteed Constant Size (`malleablePushes: []`)

Inputs 2 and 3 enforce `PAD_i == OP_0 (TARGET_i - |SIBS_i|) OP_NUM2BIN` with
`TARGET = [4800, 4352]`:
- **Input 2 ($q = 9, h = 19$):** Max pruned siblings is $142 \times 32 = 4{,}544$ B, so `PAD_0`
  always lies in $[256, 4800]$ B (strictly 3-byte `OP_PUSHDATA2` header); worst-case
  all-odd-sibling op-cost is $< 98.0\%$.
- **Input 3 ($q = 8, h = 19$):** Max pruned siblings is $128 \times 32 = 4{,}096$ B, so `PAD_1`
  always lies in $[256, 4352]$ B (strictly 3-byte `OP_PUSHDATA2` header); worst-case
  all-odd-sibling op-cost is $< 98.0\%$.

## 5. Deterministic WASI Prover (4-Way SIMD128 PoW)

`prover/prover.wasm` (704,717 B, zero-dependency pure Rust compiled for
`wasm32-wasip1` with `+simd128`) implements `version`, `info`, `prove`, `verify`, and `defects`
(6 consistent-transcript defects: `witness`, `pow-fold`, `pow-query`, `air`, `zc`, `sh`) with
100% deterministic lowest-nonce PoW execution from `(progBytesHex, stateIn, witnesses, ctxHex, zkSeedHex)`
and zero reliance on OS time or randomness.
