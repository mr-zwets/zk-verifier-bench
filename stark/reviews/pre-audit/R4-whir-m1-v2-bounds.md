# R4 Pre-Audit: Analytical Op-Cost & Transaction-Complexity Bounds — `whir-m1-v2`

> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> Generated deterministically by `tools/stark-opcost-bounds.mjs` (`pnpm stark:bounds`).

- **Submission:** `whir-m1-v2`
- **Set:** `open-system (whir-m1-v2)`
- **Vectors profiled:** 40 cached runs (24 public, 16 fresh; 240 input evaluations)
- **Concrete-mode libauth parity max diff:** `0` op-cost units
- **Soundness self-check violations:** `0`
- **HEAD CTX additivity check:** `n=1: diff=0`, `n=2: diff=0`, `n=5: diff=0`, `n=10: diff=0`
- **Base tx size (without outputs):** `51,677` B

## Per-Input Measured vs Analytical Worst-Case Upper Bound (BCH 2026 Standard, incl. `OP_DEFINE`)

| In | Role | Unlock B | Budget | Meas Min | Meas Max | Spread | Meas % | Worst-Case Bound | Worst % | Headroom | +Above Max | Hash Iters |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 0 | HEAD | 7,944 | 6,388,000 | 6,173,183 | 6,174,831 | 1,648 | 96.76% | **6,205,295** | **97.14%** | 182,705 | +30,464 | 391 |
| 1 | CODE | 9,987 | 8,022,400 | 7,778,442 | 7,790,122 | 11,680 | 97.10% | **7,845,965** | **97.80%** | 176,435 | +55,843 | 155 |
| 2 | TREE-0p0 (11q) | 9,450 | 7,592,800 | 7,105,201 | 7,307,873 | 202,672 | 96.25% | **7,389,870** | **97.33%** | 202,930 | +81,997 | 614 |
| 3 | TREE-0p1 (10q) | 8,666 | 6,965,600 | 6,602,705 | 6,779,838 | 177,133 | 97.33% | **6,861,904** | **98.51%** | 103,696 | +82,066 | 575 |
| 4 | TREE-1p0 (8q) | 8,073 | 6,491,200 | 6,073,966 | 6,235,515 | 161,549 | 96.06% | **6,269,794** | **96.59%** | 221,406 | +34,279 | 513 |
| 5 | TREE-1p1 (7q) | 7,289 | 5,864,000 | 5,421,112 | 5,570,875 | 149,763 | 95.00% | **5,612,209** | **95.71%** | 251,791 | +41,334 | 470 |

*Note: For input 0, Meas Max and Spread report 1-output profile 0 vectors (matching the 1-P2PKH worst-case bound row); Meas % reflects the maximum across all profiled runs (including 2-output profiles).*

## Exact Worst-Case `MERKLE_PRUNED` Sibling Bounds & Active `PAD_2..PAD_5` Budget Padding

| In | Role | Queries | Max Siblings ($s_{\max}$) | Max Sib B | Min `PAD_i` B | Unlock B | Concrete Worst-Merkle Op-Cost | Concrete Worst % | Analytical Worst-Case Bound | Analytical Worst % | Max Hash Iters |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 2 | TREE-0p0 (11q) | 11 | 192 | 6,144 | 256 | 9,450 | 7,356,084 | 96.88% | **7,389,870** | **97.33%** | 614 |
| 3 | TREE-0p1 (10q) | 10 | 176 | 5,632 | 256 | 8,666 | 6,830,821 | 98.07% | **6,861,904** | **98.51%** | 575 |
| 4 | TREE-1p0 (8q) | 8 | 144 | 4,608 | 256 | 8,073 | 6,249,711 | 96.28% | **6,269,794** | **96.59%** | 513 |
| 5 | TREE-1p1 (7q) | 7 | 127 | 4,064 | 416 | 7,289 | 5,594,569 | 95.41% | **5,612,209** | **95.71%** | 470 |

## Five-Component Analytical Worst-Case Decomposition

| In | Role | `base (100*N)` | `hash (192*H)` | `arithCost` | `stackPushedBytes` | `OP_DEFINE` B | **Worst-Case Total** |
|--:|---|--:|--:|--:|--:|--:|--:|
| 0 | HEAD | 4,509,000 | 75,072 (391) | 615,894 | 1,005,329 | 19,336 | **6,205,295** |
| 1 | CODE | 5,505,200 | 29,760 (155) | 1,160,464 | 1,150,541 | 19,336 | **7,845,965** |
| 2 | TREE-0p0 (11q) | 4,959,800 | 117,888 (614) | 1,085,020 | 1,227,162 | 19,336 | **7,389,870** |
| 3 | TREE-0p1 (10q) | 4,614,700 | 110,400 (575) | 1,002,659 | 1,134,145 | 19,336 | **6,861,904** |
| 4 | TREE-1p0 (8q) | 4,091,400 | 98,496 (513) | 1,001,772 | 1,078,126 | 19,336 | **6,269,794** |
| 5 | TREE-1p1 (7q) | 3,675,000 | 90,240 (470) | 880,364 | 966,605 | 19,336 | **5,612,209** |

## HEAD CTX Transaction-Complexity Trade-Off (Worst-Case Proof Witnesses & Max 8 B Amounts)

| Output Type | Tx Out B | CTX Rec B | n=1 Op-Cost | d(1->2) | Accel (2*rec) | Max (Worst Op) | Max (Meas Op) | Max (10 KB Stack) | Max (100 KB Tx) | Binding Limit |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|
| P2PKH (25 B lock) | 34 | 48 | 8,575 | +4,838 | +96 | **30** | 34 | 208 | 1421 | HEAD op-cost (worst-case) |
| P2SH32 (35 B lock) | 44 | 58 | 8,807 | +4,898 | +116 | **29** | 32 | 172 | 1098 | HEAD op-cost (worst-case) |
| CashToken FT-only (P2PKH + 32B cat + max amt) | 77 | 80 | 9,000 | +5,135 | +160 | **26** | 29 | 124 | 627 | HEAD op-cost (worst-case) |
| CashToken NFT(8B)+FT (bench profile 3) | 86 | 88 | 9,049 | +5,200 | +176 | **25** | 28 | 113 | 561 | HEAD op-cost (worst-case) |
| CashToken NFT(40B, mut)+FT | 118 | 121 | 9,440 | +5,465 | +242 | **23** | 25 | 82 | 409 | HEAD op-cost (worst-case) |
| CashToken NFT(128B max, mut)+FT | 206 | 209 | 10,161 | +6,554 | +418 | **18** | 21 | 47 | 234 | HEAD op-cost (worst-case) |
| OP_RETURN (34 B / 32 B payload) | 43 | 57 | 8,795 | +4,692 | +114 | **29** | 33 | 175 | 1123 | HEAD op-cost (worst-case) |
| OP_RETURN (80 B / 77 B payload) | 89 | 103 | 8,979 | +5,352 | +206 | **24** | 27 | 97 | 542 | HEAD op-cost (worst-case) |
| OP_RETURN (223 B max standard) | 232 | 246 | 10,128 | +6,403 | +492 | **18** | 20 | 40 | 208 | HEAD op-cost (worst-case) |

## Technical Notes for Independent `R4` Reviewers

1. **Exact worst-case `MERKLE_PRUNED` sibling ceiling ($s_{\max}$) on `IN 2..5`:**
   For $k$ distinct queried leaves in a height-$H$ binary Merkle tree ($H = 21$), let $n_\ell \le \min(k, 2^\ell)$ be the active node count at depth $\ell$ from the root ($n_0 = 1$, $n_H = k$). The exact pruned sibling count is $s = 2 - k + \sum_{\ell=1}^{H-1} n_\ell$, maximized when $n_\ell = \min(k, 2^\ell)$ for every $1 \le \ell < H$:
   - `IN 2` ($k = 11$): $s_{\max} = 192$ siblings (`6,144 B`), reaching **96.88%** concrete / **97.33%** analytical worst-case op-cost (`202,930` headroom).
   - `IN 3` ($k = 10$): $s_{\max} = 176$ siblings (`5,632 B`), the tightest input at **98.07%** concrete / **98.51%** analytical worst-case op-cost (`103,696` headroom).
   - `IN 4` ($k = 8$): $s_{\max} = 144$ siblings (`4,608 B`), reaching **96.28%** concrete / **96.59%** analytical worst-case op-cost (`221,406` headroom).
   - `IN 5` ($k = 7$): $s_{\max} = 127$ siblings (`4,064 B`), reaching **95.41%** concrete / **95.71%** analytical worst-case op-cost (`251,791` headroom).

   All four worst-case geometries are constructed with all-1 low index bits (forcing the more expensive `idx & 1 == 1` `OP_SWAP` branch in `MERKLE_PRUNED` and non-zero 4-bit nibbles in `POW6`), verified with libauth `stateSuccess === true` (`Concrete Worst-Merkle Op-Cost`), and then bounded symbolically over all canonical Goldilocks field lanes `< P` and arbitrary 32 B digests (`Analytical Worst-Case Bound`).

2. **Why `PAD_2..PAD_5` is active op-cost budget padding (not idle dead weight):**
   `score.json` reports `2,572–3,596 B` of all-zero pushes (`deadWeightBytes`) across the 40 scored runs. Those bytes are the four checked zero-pads `PAD_2..PAD_5`, enforced in Script by `0 (TARGET_i - |SIBS_i|) NUM2BIN EQUALVERIFY` with `TARGET = {2: 6400, 3: 5888, 4: 4864, 5: 4480}`:
   - **Budget stability:** Under CashVM, each byte removed from an unlocking script reduces the input's op-cost budget by `800` units, whereas each deduplicated 32 B Merkle sibling saves only `~1,800` op-cost (`~56` op-cost/byte). Without `PAD_i`, proofs with more Merkle merges (shorter `SIBS_i`) would lose op-cost budget ~14× faster than they save work and exceed `100%` of their budget.
   - **Constant size & zero malleability:** Every target exceeds $32 \cdot s_{\max}$ by $\ge 256$ B, so both `|SIBS_i|` and `|PAD_i|` stay $\ge 256$ B (constant 3-byte `OP_PUSHDATA2` headers, constant unlocking sizes on all 40 runs, `sizeConstant: true`), and `EQUALVERIFY` pins every pad byte to `0x00` (`malleableBytes: 0`).

3. **`SQZ_EF` rejection-sampling retries on `IN 0` (`HEAD`):**
   `SQZ_EF` draws 3 × 64-bit lanes from SHA-256 and retries iff $\max(v_0, v_1, v_2) \ge p$, which occurs with probability $1 - (p / 2^{64})^3 \approx 3 \cdot 2^{-32} \approx 6.98 \times 10^{-10}$ per squeeze ($\approx 3.84 \times 10^{-8}$ across all 55 squeezes in `HEAD`). Each retry adds `~3,550` op-cost (32 opcodes + 1 SHA-256 compression); `IN 0`'s `182,705` analytical headroom (1-P2PKH) absorbs over 50 retries (probability $< 10^{-450}$).

4. **Duplicate query draws ($u_0 < 21$ or $u_1 < 15$) & hash-iteration ceilings:**
   - If a random query draw collides ($\Pr \approx 1.0 \times 10^{-4}$ for Tree 0, $5.0 \times 10^{-5}$ for Tree 1), `IN 3` (or `IN 5`) drops one leaf (`-272 B` / `-217,600` budget on `IN 3`; `-400 B` / `-320,000` budget on `IN 5`) while skipping an entire leaf fold, `EQ_POW11_EVAL`/`FINAL_EVAL`, `POW6`, leaf hash, and Merkle path (`~650,000`–`720,000` op-cost saved), strictly *increasing* net op-cost headroom.
   - Every input's worst-case hash iterations sit far below the BCH-2026 limit $\lfloor(41 + \text{unlocking})/2\rfloor$: max **13.2%** (`575 / 4,353` on `IN 3`; `614 / 4,745` = `12.9%` on `IN 2`).

