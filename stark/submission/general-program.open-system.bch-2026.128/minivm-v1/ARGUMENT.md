# MiniVM-v1 (`minivm-v1`) — Universal 1-Tx Post-Quantum zkVM Verifier on BCH-2026

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`minivm-v1` is a single-transaction, 5-input **universal** BCH-2026 CashVM verifier for the
`general-program/G1` statement (8-register Goldilocks VM, 13 opcodes, 32-instruction ROM, 64 active
cycles, bound to verdict transaction outputs via `CTX`), using a **62-constraint MiniVM AIR
($32 \times 128$ trace, $M_0 = 13$)** with **Multilinear Zerocheck + Shift Sumcheck + 1-Round
Stacked-MLE WHIR (Tree 0 only)** over the Goldilocks cubic extension
$\mathbb{F}_{p^3} = \mathbb{F}_p[X]/(X^3 - 7)$ ($p = 2^{64} - 2^{32} + 1$) and FIPS 180-4 SHA-256.

- **Universal On-Chain Verifier (Zero Hardcoded Program Constants):** `code/R.hex` (`70 B` bare P2S)
  and `code/blob1.hex` (`9,558 B` compacted CashVM code blob) contain **no program bytecode or
  `PROG_HASH` constants**. Every statement supplies `PROG320` (`320 B` = `PROG_CTL[64] || PROG_IMM[256]`)
  in Input 0, verified on-chain against `PROG_HASH = SHA-256(PROG320)` and evaluated dynamically inside
  `EVAL_AIR` via 5-bit ROM lookup `eq5(pc0..pc4)`. The exact same bytecode verifies all 4 `G1` benchmark
  programs (`rollup_transfer`, `fibonacci_loop`, `hash_preimage_chain`, `escrow_settle`) and any other
  valid 32-instruction `G1` program.
- **Execution Trace & 62-Constraint AIR:** $128 = 2^7$ rows ($64$ active VM cycles `0..63` + $64$
  uniform random `B2` blinding rows `64..127`) $\times$ $32$ columns = $4{,}096$ cells; $11$ shifted
  columns (`r0..r7`, `pc`, `clk`, `halted`); shift bijection $T(\text{row}) = (\text{row} \& 64) \mid ((\text{row} + 1) \& 63)$
  with carry-chain MLE `EVAL_SHIFT_T`; $62$ constraints gated by $(1 - r_6)$, max Zerocheck degree
  `DEG_ZC = 8`. Single-cell mutation sweeps reject 100% of non-`WIT` trace cell perturbations.
- **1-Round Committed MLE (Tree 0 only):** $M_0 = 13$ variables ($2^{13} = 8{,}192$ base-field
  evaluations: $4{,}096$ trace cells at $X_0 = 0$ + $4{,}096$ randomizer cells at $X_0 = 1$), starting
  blowup $\ell_0 = 12$ ($N_0 = 2^{25}$, $\rho_0 = 2^{-12}$), single folding round $k_0 = 6$ directly to
  $M_{\text{final}} = 7$ ($128$ explicit extension-field monomials), and a single pruned SHA-256 Merkle
  tree of height $19$ (cap $0$) with $q_0 = 18$ queries.
- **Proof-of-Work:** `foldPow = [25]` (6 rounds $\times$ 25-bit in R0) and `queryPow = [25]` before
  Tree 0 query sampling (all $\le 28$-bit cap).
- **Soundness (`whir_bits.py 0.4.0-draft`, published theorems only):**
  - Standard Johnson regime (`multifoldConservative: false`): $\lambda_{\text{IOP}} = 131.21$ bits
    (binding round `r0_query`, $\mu = [7]$), $\lambda = 128.00$ bits, strict digest $127.21$ bits.
  - Conservative multifold check (`multifoldConservative: true`): $\lambda_{\text{IOP}} = 129.94$ bits
    (binding round `r0_query`), clearing $\ge 128$ bits even under the conservative union bound.

## 2. Zero-Knowledge & Transcript Hardening (`B1`–`B3`, `M1`, `M3`, `m3`)

Although `general-program/G1` does not require zero-knowledge (`zeroKnowledgeRequired: false`),
`minivm-v1` implements full `B1`–`B3` zero-knowledge hiding of all private `WIT` witness values:
- **B1 (`foldedSelectorLsb`):** Selector $X_0$ sits at bit 0 (LSB) and is folded at WHIR R0 step 0;
  72 Libra masks leave 3,880 untouched base randomizers ($> 3.3\times$ the 1,152 opened Tree 0 cells).
- **B2 (`rowBlindingVar`):** Rows `64..127` ($x_6 = 1$) carry 64 uniform random Goldilocks rows per
  column, gated out by $(1 - x_6)$ in Zerocheck and shifted independently on `64..127`, uniformly
  blinding all 43 outer column evaluations and `sigma_shift`.
- **B3 (`whirFoldLibraMask`, `zkMaskSumcheck`, `saltBytes: 16`):** Dedicated Libra masks blind both
  outer sumchecks; every 512 B Tree 0 leaf carries a 128-bit (16 B) deterministic leaf salt.
- **M1 / M3 / m3:** Exact bias-free rejection sampling over $\mathbb{F}_{p^3}$; domain-separated
  SHA-256 transcript pinning `minivm-d13-v01` + geometry + ZK/PoW flags + `PROG_HASH || STATE_IN || STATE_OUT || CTX`;
  strict `< p` canonical checks on `STATE_IN`, `STATE_OUT`, `PROG_IMM`, all outer sumcheck/eval lanes,
  `a_final`, and Tree 0 leaves; strict `< 2^56` `CTX` lanes computed directly via CashVM introspection.

## 3. Five-Input Single-Blob CashVM Architecture & Check Ownership

Every input spends the identical **70 B bare P2S** locking script (`code/R.hex`) that enforces
`TXINPUTCOUNT == 5`, checks `UTXOBYTECODE == ACTIVEBYTECODE` on all 5 inputs, pins `SHA256(blob1)`
on Input 1's first push, defines `blob1` (`9,558 B`), and dispatches by `INPUTINDEX`:

| Input | Role | Unlocking Stack (`DEPTH` checked) | Checks Owned |
|---|---|---|---|
| **0** | `HEAD` | `[PUB96(96), PROG320(320), PHEAD(6616), SHARED]` (depth 4) | `PUB96`/`PROG320`/`PHEAD` exact sizes; `SHA256(PROG320) == PROG_HASH`; `PROG_IMM[0..32] < p`, `STATE_IN[0..4] < p`, `STATE_OUT[0..4] < p`; `CTX` output introspection; full domain-separated FS transcript; all 7 PoWs; 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)` (all 384 `a_final` lanes $< p$); `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=18)`; terminal WHIR equation combining `AUX48` |
| **1** | `CODE` | `[blob1(9558 B), AUX48(48)]` (depth 2) | Carries single compacted code blob; verifies `AUX48 = AIR_V || W0_V` via `EVAL_AIR` (all 62 MiniVM AIR constraints over dynamic `PROG320`, `STATE_IN`, `STATE_OUT`) and `EVAL_W0` ($M_0 = 13$ weight + spread Libra masks for `NEXT_COLS = 0..10`) |
| **2** | `TREE-0p0` | `[L0(3168), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (3600 - |S0|) NUM2BIN`; Post-Order DFS pruned SHA-256 Merkle ($h=19$) vs `rt0`; fused base-field `k0=6` fold ($< p$ checked) verified against `FINAL_EVAL(a_final, u)` for queries `0..6` |
| **3** | `TREE-0p1` | `[L1(3168), S1, PAD1]` (depth 3) | Same checks for queries `6..12` |
| **4** | `TREE-0p2` | `[L2, S2, PAD2]` (depth 3) | Same checks for queries `12..u0` |

## 4. Zero Malleable Pushes (`malleablePushes: []`)

Inputs 2–4 enforce `PAD_i == OP_0 (3600 - |SIBS_i|) OP_NUM2BIN`, bounding pruned sibling bytes for
$q \le 6$ leaves at height $19$ ($\le 98 \times 32 = 3{,}136$ B), giving strictly constant transaction
size per output profile, worst-case op-cost $\le 96.8\%$, and **0 malleable bytes**.

## 5. Deterministic WASI Prover

`prover/prover.wasm` (zero-dependency pure Rust compiled for `wasm32-wasip1`) implements `version`,
`info`, `prove`, `verify`, and `defects` (6 consistent-transcript defects: `witness`, `pow-fold`,
`pow-query`, `air`, `zc`, `sh`) with 100% deterministic execution from `(progBytesHex, stateIn,
witnesses, ctxHex, zkSeedHex)` and zero reliance on OS time or randomness.
