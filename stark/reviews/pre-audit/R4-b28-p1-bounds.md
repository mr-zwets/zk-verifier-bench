# R4 Pre-Audit: Analytical Op-Cost & Transaction-Complexity Bounds — `b28-p1-1tx-cap5`

> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> Generated deterministically by `tools/stark-opcost-bounds.mjs` (`pnpm stark:bounds`).

- **Submission:** `b28-p1-1tx-cap5`
- **Set:** `Z128+cap=5+lb=12+q=18+qpow=23+cpow=13+bpow=28`
- **Vectors profiled:** 24 public vectors (240 input evaluations)
- **Concrete-mode libauth parity max diff:** `0` op-cost units
- **Soundness self-check violations:** `0`
- **HEAD CTX additivity check:** `n=1: diff=0`, `n=2: diff=0`, `n=5: diff=0`, `n=10: diff=0`
- **Base tx size (without outputs):** `82,502` B

## Per-Input Measured vs Analytical Worst-Case Upper Bound (BCH 2026 Standard, incl. `OP_DEFINE`)

| In | Role | Unlock B | Budget | Meas Min | Meas Max | Spread | Meas % | Worst-Case Bound | Worst % | Headroom | +Above Max | Hash Iters |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 0 | HEAD | 6,454 | 5,196,000 | 4,162,255 | 4,166,735 | 4,480 | 80.28% | **4,189,436** | **80.63%** | 1,006,564 | +22,701 | 408 |
| 1 | CODE 1 | 6,291 | 5,065,600 | 4,055,647 | 4,065,573 | 9,926 | 80.26% | **4,090,970** | **80.76%** | 974,630 | +25,397 | 407 |
| 2 | CODE 2 | 6,029 | 4,856,000 | 4,391,861 | 4,397,602 | 5,741 | 90.56% | **4,417,570** | **90.97%** | 438,430 | +19,968 | 407 |
| 3 | FIN | 6,444 | 5,188,000 | 3,935,696 | 3,954,786 | 19,090 | 76.23% | **3,976,632** | **76.65%** | 1,211,368 | +21,846 | 407 |
| 4 | QRY 0 [0..3) | 9,474 | 7,612,000 | 6,131,923 | 6,153,712 | 21,789 | 80.84% | **6,226,742** | **81.80%** | 1,385,258 | +73,030 | 656 |
| 5 | QRY 1 [3..6) | 9,474 | 7,612,000 | 6,129,050 | 6,149,884 | 20,834 | 80.79% | **6,226,746** | **81.80%** | 1,385,254 | +76,862 | 656 |
| 6 | QRY 2 [6..9) | 9,474 | 7,612,000 | 6,132,778 | 6,152,629 | 19,851 | 80.83% | **6,226,746** | **81.80%** | 1,385,254 | +74,117 | 656 |
| 7 | QRY 3 [9..12) | 9,474 | 7,612,000 | 6,132,266 | 6,156,387 | 24,121 | 80.88% | **6,226,746** | **81.80%** | 1,385,254 | +70,359 | 656 |
| 8 | QRY 4 [12..15) | 9,474 | 7,612,000 | 6,130,728 | 6,152,678 | 21,950 | 80.83% | **6,226,746** | **81.80%** | 1,385,254 | +74,068 | 656 |
| 9 | QRY 5 [15..18) | 9,474 | 7,612,000 | 6,129,503 | 6,154,677 | 25,174 | 80.85% | **6,226,746** | **81.80%** | 1,385,254 | +72,069 | 656 |

*Note: For input 0, Meas Max and Spread report 1-output profile 0 vectors (matching the 1-P2PKH worst-case bound row); Meas % reflects the maximum across all 24 public vectors (including 2-output profiles). All inputs have `distinctTraces = 1` per output count.*

## Five-Component Analytical Worst-Case Decomposition

| In | Role | `base (100*N)` | `hash (192*H)` | `arithCost` | `stackPushedBytes` | `OP_DEFINE` B | **Worst-Case Total** |
|--:|---|--:|--:|--:|--:|--:|--:|
| 0 | HEAD | 3,081,500 | 78,336 (408) | 412,557 | 617,043 | 23,383 | **4,189,436** |
| 1 | CODE 1 | 2,916,100 | 78,144 (407) | 474,601 | 622,125 | 23,383 | **4,090,970** |
| 2 | CODE 2 | 3,425,800 | 78,144 (407) | 354,750 | 558,876 | 23,383 | **4,417,570** |
| 3 | FIN | 2,737,600 | 78,144 (407) | 416,225 | 744,663 | 23,383 | **3,976,632** |
| 4 | QRY 0 [0..3) | 3,806,100 | 125,952 (656) | 979,740 | 1,314,950 | 23,383 | **6,226,742** |
| 5 | QRY 1 [3..6) | 3,806,100 | 125,952 (656) | 979,740 | 1,314,954 | 23,383 | **6,226,746** |
| 6 | QRY 2 [6..9) | 3,806,100 | 125,952 (656) | 979,740 | 1,314,954 | 23,383 | **6,226,746** |
| 7 | QRY 3 [9..12) | 3,806,100 | 125,952 (656) | 979,740 | 1,314,954 | 23,383 | **6,226,746** |
| 8 | QRY 4 [12..15) | 3,806,100 | 125,952 (656) | 979,740 | 1,314,954 | 23,383 | **6,226,746** |
| 9 | QRY 5 [15..18) | 3,806,100 | 125,952 (656) | 979,740 | 1,314,954 | 23,383 | **6,226,746** |

## HEAD CTX Transaction-Complexity Trade-Off (Worst-Case Proof Witnesses & Max 8 B Amounts)

| Output Type | Tx Out B | CTX Rec B | n=1 Op-Cost | d(1->2) | Accel (2*rec) | Max (Worst Op) | Max (Meas Op) | Max (10 KB Stack) | Max (100 KB Tx) | Binding Limit |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|
| P2PKH (25 B lock) | 34 | 48 | 8,575 | +4,838 | +96 | **104** | 106 | 208 | 514 | HEAD op-cost (worst-case) |
| P2SH32 (35 B lock) | 44 | 58 | 8,807 | +4,898 | +116 | **97** | 98 | 172 | 397 | HEAD op-cost (worst-case) |
| CashToken FT-only (P2PKH + 32B cat + max amt) | 77 | 80 | 9,000 | +5,135 | +160 | **85** | 86 | 124 | 227 | HEAD op-cost (worst-case) |
| CashToken NFT(8B)+FT (bench profile 3) | 86 | 88 | 9,049 | +5,200 | +176 | **82** | 83 | 113 | 203 | HEAD op-cost (worst-case) |
| CashToken NFT(40B, mut)+FT | 118 | 121 | 9,440 | +5,465 | +242 | **72** | 73 | 82 | 148 | HEAD op-cost (worst-case) |
| CashToken NFT(128B max, mut)+FT | 206 | 209 | 10,161 | +6,554 | +418 | **47** | 47 | 47 | 84 | 10,000 B stack item |
| OP_RETURN (34 B / 32 B payload) | 43 | 57 | 8,795 | +4,692 | +114 | **98** | 99 | 175 | 406 | HEAD op-cost (worst-case) |
| OP_RETURN (80 B / 77 B payload) | 89 | 103 | 8,979 | +5,352 | +206 | **77** | 78 | 97 | 196 | HEAD op-cost (worst-case) |
| OP_RETURN (223 B max standard) | 232 | 246 | 10,128 | +6,403 | +492 | **40** | 40 | 40 | 75 | 10,000 B stack item |
