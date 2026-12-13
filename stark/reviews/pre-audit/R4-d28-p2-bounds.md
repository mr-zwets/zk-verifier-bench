# R4 Pre-Audit: Analytical Op-Cost & Transaction-Complexity Bounds — `d28-p2-1tx-cap5`

> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> Generated deterministically by `tools/stark-opcost-bounds.mjs` (`pnpm stark:bounds`).

- **Submission:** `d28-p2-1tx-cap5`
- **Set:** `Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28`
- **Vectors profiled:** 24 public vectors (192 input evaluations)
- **Concrete-mode libauth parity max diff:** `0` op-cost units
- **Soundness self-check violations:** `0`
- **HEAD CTX additivity check:** `n=1: diff=0`, `n=2: diff=0`, `n=5: diff=0`, `n=10: diff=0`
- **Base tx size (without outputs):** `74,665` B

## Per-Input Measured vs Analytical Worst-Case Upper Bound (BCH 2026 Standard, incl. `OP_DEFINE`)

| In | Role | Unlock B | Budget | Meas Min | Meas Max | Spread | Meas % | Worst-Case Bound | Worst % | Headroom | +Above Max | Hash Iters |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 0 | HEAD+FIN | 9,806 | 7,877,600 | 6,409,811 | 6,427,300 | 17,489 | 81.66% | **6,471,138** | **82.15%** | 1,406,462 | +43,838 | 300 |
| 1 | CODE 1 | 8,150 | 6,552,800 | 6,120,489 | 6,127,557 | 7,068 | 93.51% | **6,163,526** | **94.06%** | 389,274 | +35,969 | 299 |
| 2 | QRY 0 [0..3) | 9,945 | 7,988,800 | 6,197,064 | 6,220,194 | 23,130 | 77.86% | **6,299,516** | **78.85%** | 1,689,284 | +79,322 | 599 |
| 3 | QRY 1 [3..6) | 9,945 | 7,988,800 | 6,198,970 | 6,221,860 | 22,890 | 77.88% | **6,299,520** | **78.85%** | 1,689,280 | +77,660 | 599 |
| 4 | QRY 2 [6..9) | 9,945 | 7,988,800 | 6,200,748 | 6,221,017 | 20,269 | 77.87% | **6,299,520** | **78.85%** | 1,689,280 | +78,503 | 599 |
| 5 | QRY 3 [9..12) | 9,945 | 7,988,800 | 6,195,831 | 6,221,407 | 25,576 | 77.88% | **6,299,520** | **78.85%** | 1,689,280 | +78,113 | 599 |
| 6 | QRY 4 [12..15) | 9,945 | 7,988,800 | 6,200,399 | 6,226,290 | 25,891 | 77.94% | **6,299,520** | **78.85%** | 1,689,280 | +73,230 | 599 |
| 7 | QRY 5 [15..17) | 6,630 | 5,336,800 | 4,975,936 | 4,997,631 | 21,695 | 93.64% | **5,051,474** | **94.65%** | 285,326 | +53,843 | 442 |

*Note: For input 0, Meas Max and Spread report 1-output profile 0 vectors (matching the 1-P2PKH worst-case bound row); Meas % reflects the maximum across all 24 public vectors (including 2-output profiles). All inputs have `distinctTraces = 1` per output count.*

## Five-Component Analytical Worst-Case Decomposition

| In | Role | `base (100*N)` | `hash (192*H)` | `arithCost` | `stackPushedBytes` | `OP_DEFINE` B | **Worst-Case Total** |
|--:|---|--:|--:|--:|--:|--:|--:|
| 0 | HEAD+FIN | 4,632,300 | 57,600 (300) | 754,387 | 1,026,851 | 15,801 | **6,471,138** |
| 1 | CODE 1 | 4,617,800 | 57,408 (299) | 668,586 | 819,732 | 15,801 | **6,163,526** |
| 2 | QRY 0 [0..3) | 4,066,800 | 115,008 (599) | 873,912 | 1,243,796 | 15,801 | **6,299,516** |
| 3 | QRY 1 [3..6) | 4,066,800 | 115,008 (599) | 873,912 | 1,243,800 | 15,801 | **6,299,520** |
| 4 | QRY 2 [6..9) | 4,066,800 | 115,008 (599) | 873,912 | 1,243,800 | 15,801 | **6,299,520** |
| 5 | QRY 3 [9..12) | 4,066,800 | 115,008 (599) | 873,912 | 1,243,800 | 15,801 | **6,299,520** |
| 6 | QRY 4 [12..15) | 4,066,800 | 115,008 (599) | 873,912 | 1,243,800 | 15,801 | **6,299,520** |
| 7 | QRY 5 [15..17) | 3,330,600 | 84,864 (442) | 662,309 | 973,701 | 15,801 | **5,051,474** |

## HEAD CTX Transaction-Complexity Trade-Off (Worst-Case Proof Witnesses & Max 8 B Amounts)

| Output Type | Tx Out B | CTX Rec B | n=1 Op-Cost | d(1->2) | Accel (2*rec) | Max (Worst Op) | Max (Meas Op) | Max (10 KB Stack) | Max (100 KB Tx) | Binding Limit |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|
| P2PKH (25 B lock) | 34 | 48 | 8,575 | +4,838 | +96 | **129** | 132 | 208 | 745 | HEAD op-cost (worst-case) |
| P2SH32 (35 B lock) | 44 | 58 | 8,807 | +4,898 | +116 | **120** | 122 | 172 | 575 | HEAD op-cost (worst-case) |
| CashToken FT-only (P2PKH + 32B cat + max amt) | 77 | 80 | 9,000 | +5,135 | +160 | **105** | 107 | 124 | 329 | HEAD op-cost (worst-case) |
| CashToken NFT(8B)+FT (bench profile 3) | 86 | 88 | 9,049 | +5,200 | +176 | **101** | 103 | 113 | 294 | HEAD op-cost (worst-case) |
| CashToken NFT(40B, mut)+FT | 118 | 121 | 9,440 | +5,465 | +242 | **82** | 82 | 82 | 214 | 10,000 B stack item |
| CashToken NFT(128B max, mut)+FT | 206 | 209 | 10,161 | +6,554 | +418 | **47** | 47 | 47 | 122 | 10,000 B stack item |
| OP_RETURN (34 B / 32 B payload) | 43 | 57 | 8,795 | +4,692 | +114 | **121** | 123 | 175 | 589 | HEAD op-cost (worst-case) |
| OP_RETURN (80 B / 77 B payload) | 89 | 103 | 8,979 | +5,352 | +206 | **95** | 97 | 97 | 284 | HEAD op-cost (worst-case) |
| OP_RETURN (223 B max standard) | 232 | 246 | 10,128 | +6,403 | +492 | **40** | 40 | 40 | 109 | 10,000 B stack item |
