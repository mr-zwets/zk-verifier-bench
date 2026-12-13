---
protocol: stark-review-v1
protocolSha256: c3912c9ce2eee9575fbeb065a433fe6271f9398441ca9f890123510578aa8421
task: R1
scope: research/pq-stark/BATCHING-PROOF.md (Z128, B28, D28)
batchingProofSha256: d9bef212faf3dbd3669b6a16a3b83f4c62adcaf7f73fc40c92a77e3b7a11418a
plonky3Commit: 0d80373
status: INTERNAL PRE-AUDIT (NOT INDEPENDENT)
independent: false
date: 2026-12-13
---

# R1 Pre-Audit: Deep Mathematical Audit of `BATCHING-PROOF.md` (Z128, B28, and D28)

> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> This document prepares the verification matrix, exact B28/D28 numerical cross-checks, and open-risk catalog for an independent external `R1` reviewer (`stark/reviews/shared/R1-<handle>.md`). It does **not** satisfy the independence requirement of `RULES.md` §8 item 6 and does **not** remove the mandatory `"powers batching, internally reviewed only"` caveat.

**Scope Audited:**
- `research/pq-stark/BATCHING-PROOF.md` (SHA-256 `d9bef212faf3dbd3669b6a16a3b83f4c62adcaf7f73fc40c92a77e3b7a11418a`)
- `research/pq-stark/design-t8/batching8.py`
- `stark/calc/stark_bits.py` (`1.0.0`)
- Pinned Plonky3 `0d80373` (`fri/src/{verifier.rs,two_adic_pcs.rs,hiding_pcs.rs}`)
- Single-table M1 parameter sets: **Z128** (`layout-a-1tx-cap5`), **B28** (`b28-p1-1tx-cap5`), and **D28** (`d28-p2-1tx-cap5`)

---

## 1. Executive Verdict

1. **Lemma 1 and Theorem 2 (`T0`–`T3`) are mathematically sound** given `[BCIKS20]` (ECCC TR20-083 rev. 3) Theorem 7.2 as stated. Every step of the proof—threshold minimization $\alpha^*$ in Lemma 1, weight denominators $M_j N_{H_j} = N_{h_0}$, coset-interpolation invertibility on $D_{H_j}$, Claim A, and the round-by-round state function `pre` / $S_j$—was checked line by line and matches Plonky3 `0d80373` (`verifier.rs`, `two_adic_pcs.rs`, `hiding_pcs.rs`) exactly.
2. **Exact agreement between `batching8.py`, `stark_bits.py` 1.0.0, and Theorem 2** across all three M1 sets (**Z128**, **B28**, **D28**). All `stark_bits.py` charges are conservatively $\ge$ Theorem 2's exact bounds; because $A_0$ dominates $B_1$ by $> 40$ bits on every set, `max(A0, B1)` vs `A0 + B1` and `(a-1)B1` vs `a·B1` agree to $< 10^{-11}$ bits.
3. **Key B28 vs D28 findings:**
   - Moving from **B28** (`lb=12, arity=3, lf=8, q=18, pow=23/13/28`) to **D28** (`lb=12, arity=4, lf=7, q=17, pow=28/14/28`) shifts the unique optimal Johnson parameter from **$m = 5$ to $m = 6$**, because $Q = 17$ requires $m \ge 6$ to push `query` above 128 (`128.04` at $m=6$, vs `127.66` at $m=5$), while $m = 7$ drops `fold1` to `127.33`.
   - This $m = 5 \to 6$ shift costs $7 \log_2(6.5/5.5) = 1.6871$ bits on every $A_0$-dominated round, explaining the exact drop in `batch` slack from **`+5.83` bits on B28** (`133.83`) to **`+4.14` bits on D28** (`132.14`) despite identical $(N_0, \rho, t, \text{bpow})$.
   - **Leading constant `3` vs `2` in $A_0$ (Finding `M2`, `[BCIKS20]` rev. 3 discrepancy):** Under the `2` constant printed in `[BCIKS20]` Lemma 8.2 / Thm 8.3 (`−0.585` bits on $A_0$ rounds), **B28 `fold1` dips below 128 to `127.98` (`−0.023` bits)** (like Z128's `127.48`), whereas **D28 `fold1` stays strictly above 128 at `128.19` (`+0.19` bits)** — and even stays above 128 (`128.10`) under *both* constant `2` and ethSTARK's factor-$a$ fold formula simultaneously.
   - **Razor-thin query margin on D28 (Finding `M3`):** D28 binds at `query = 128.0369` (`+0.037` bits) with **`qpow = 28` and `bpow = 28` both already at the `RULES.md` §7 28-bit cap**. In SHA-256 compression work (~`0.27` bits midstate-skip advantage per grinding site), D28 `query` dips to `~127.77` (still compliant under official oracle-query accounting, whereas B28 stays `~128.25 > 128` even in work).
4. **No `BLOCKER` mathematical flaw** was found in `BATCHING-PROOF.md`. The highest-severity open items for external `R1` review are **MODERATE** (`M1`–`M4` below).

---

## 2. Step-by-Step Verification Matrix

### 2.1 Plonky3 `0d80373` Protocol-to-Model Match (including `arity=4` for D28)

Verified directly against pinned Plonky3 `0d80373` (`fri/src/{verifier.rs,two_adic_pcs.rs,hiding_pcs.rs}`):

| Model Element (`BATCHING-PROOF.md` §2) | Plonky3 `0d80373` Source | Verification |
|---|---|---|
| Coset-to-subgroup reinterpretation $G(y) = F(g \cdot y)$ | `two_adic_pcs.rs:1–14`, `verifier.rs:1299–1300` | **Exact.** `x = Val::GENERATOR * omega_h^{rev(idx)}`. Degree preserved; $y \mapsto y^a$ maps $H_h \to H_{h-\log a}$. |
| Per-height contiguous $\alpha'$ ladder starting at $\alpha'^0$ | `verifier.rs:1320–1374, 1448–1452` | **Exact.** `ladder_offsets` keyed by `log_height`, initialized to `0`, incremented by `ps_at_z.len()`. |
| Sign of DEEP quotient $(p(x) - p(z))/(x - z)$ | `verifier.rs:1305, 1452` | **Exact:** `(sum_at_z - sum_at_x) * (z - x)^{-1} = (p(x) - p(z))/(x - z)`. |
| Hiding PCS random codewords counted in $t_h$ | `hiding_pcs.rs:270–276` | **Exact.** Adds `rc = 3` columns per committed matrix; opened and included in ladder. For M1: `6 (rand) + 2*20 (trace) + 8*6 (quot) = 94`. |
| Commit phase: $f^{(0)}$ committed as $a_0$-coset rows | `verifier.rs:848–872, 1050–1061` | **Exact.** `evals[index_in_group] = folded_eval`, siblings fill rest, authenticated against `commit_phase_commits[r]` of width `arity`, height `2^{h - log_arity}`. |
| Fold map `fold_row` for `arity=8` (B28) and `arity=16` (D28) | `two_adic_pcs.rs:163–228` | **Exact.** `log_arity = 3` uses `ifft8` fast path (lines 208–214); `log_arity = 4` (D28) falls through to `lagrange_interpolate_at(&xs, &evals, beta)` (lines 216–228). Both compute the unique degree $< a$ coset interpolant at $\beta$, i.e. $\sum_{i=0}^{a-1} \beta^i u_i(y)$ (curve of degree $a - 1 = 15$ for D28). |
| Roll-in factor $\beta^{a_r}$ | `verifier.rs:1095–1098` | **Exact** (`beta.exp_power_of_2(log_arity)`). Not triggered for single-table M1 (Z128/B28/D28). |
| Final polynomial degree bound $f^{(R)} \in V_{H_R}$ | `verifier.rs:737–742, 830–841` | **Exact.** `proof.final_poly.len() == 2^{log_final_poly_len}` enforced: `< 256` on B28 ($K_{20} = 2^8$), `< 128` on D28 ($K_{19} = 2^7$). |
| Height-1 matrix special check (`log_height == log_blowup`) | `verifier.rs:1460–1464` | Unreachable for M1 ($23 > 12$); prevented for all sets by `strict_height` check in `stark_bits.py` and `shape.rs:129–131`. |

### 2.2 Lemma 1 (Curve Batching) & Theorem 2 (`T0`–`T3`) Line-by-Line Check

- **Lemma 1:** Given $u_0, \dots, u_l : D \to \mathbb{F}_q$ ($l \ge 1$), $\mu : D \to [0,1]$ with common denominator $M$, $m \ge 3$, $\alpha \ge \alpha_0(\rho, m) = \sqrt{\rho}(1 + 1/(2m))$. If $\mathrm{corr\text{-}agree}_\mu(u_0,\dots,u_l; V) \le \alpha$, then $\Pr_{z \leftarrow \mathbb{F}_q}[\mathrm{agree}_\mu(\sum_{j=0}^l z^j u_j, V) > \alpha] \le l \cdot \varepsilon_J(n, Mn)$.
  - Finite field $\implies \alpha^* := \min_{z \in S} \mathrm{agree}_\mu(u_z, V)$ is attained when $S \neq \emptyset$, with $\alpha_0 \le \alpha < \alpha^* \le 1$, giving strict-to-weak equivalence $S = \{z : \mathrm{agree}_\mu(u_z, V) \ge \alpha^*\}$.
  - $\alpha$-independence of `[BCIKS20]` eq. (7.1): $\max\!\left(\frac{(m+1/2)^7}{3\rho^{3/2}} n^2 l,\; \frac{2m+1}{\sqrt{\rho}}(Mn+1)l\right)$ depends only on $(m, \rho, n, M, l)$, with $(1 + 1/(2m))^7 m^7 = (m + 1/2)^7$ exact.
  - Edge case $l = 0$ ($t_h = 1$): $ro_h = u_{h,0}$ is independent of $\alpha'$, so escape probability is $0 = (t_h - 1)\varepsilon_J$; `(T0)` holds vacuously.
  - Non-monic / linearly dependent $u_j$: `[BCIKS20]` Thm 7.2 applies to arbitrary tuples $u \subset \mathbb{F}_q^D$.
- **Theorem 2 (`T0`–`T3`):**
  - **Weights & denominators:** $M_0 = 1$, $M_{j+1} = a_j M_j = N_{h_0}/N_{H_{j+1}} \implies M_{j+1} N_{H_{j+1}} = N_{h_0}$ for all $j$.
  - **Coset map in bit-reversed order:** $i = (i_{\text{next}} \ll \log a_j) + \text{pos} \implies (x(i))^{a_j} = x_{\text{next}}(i_{\text{next}})$, so Plonky3's sibling group is the exact algebraic coset $C_g = \{g' : (g')^{a_j} = g\}$.
  - **Claim A & Folding Sub-claim:** $\mathbb{E}_{g \in D_{H_R}}[\mu^{(R)}(g)] = \varepsilon_Q$, and $P(x) = \sum_{i=0}^{a_j-1} x^i v_i(x^{a_j}) \in V_{H_j}$ has $\deg(P) < K_{H_j}$ and matches $f^{(j)}$ on every coset $C_g$ ($g \in D'$), preserving farness.
  - **(T0) Batching:** Tracks one fixed doomed height $h^*$ (no union bound over $h$), giving $(t_{h^*} - 1)\varepsilon_J(N_{h^*}, N_{h^*})$.
  - **(T1) Plain fold ($H_{j+1} \notin H$):** Curve degree $l = a_j - 1$ in $\beta_j$ ($l = 7$ on B28, $l = 15$ on D28); gives $(a_j - 1)\varepsilon_J(N_{H_{j+1}}, N_{h_0})$.
  - **(T2) Roll-in fold ($H_{j+1} \in H$):** Degree $l = a_j$ via $\beta_j^{a_j}$; unused by single-table M1 sets Z128/B28/D28.
  - **(T3) Query:** `Pending_R = ∅` $\implies \Psi_R \le \alpha_0$, $f^{(R)} \in V_{H_R} \implies \varepsilon_Q \le \alpha_0$, $s$ independent queries $\implies \le \alpha_0^s$.

---

## 3. Numerical Audit: Z128 vs B28 vs D28 (`batching8.py` vs `stark_bits.py` 1.0.0)

All values computed for M1 (`log_n=10`, ZK-doubled $k = 2^{11}$, 53 constraints, max degree 4, 8 quotient chunks, $t = 94$, $D = 3$, $\log_2 q = 192.00$, $h = 32$ B).

### 3.1 Parameters, Geometry, and Shape Checks

| Parameter / Check | Z128 (`layout-a`) | B28 (`b28-p1`) | D28 (`d28-p2`) |
|---|--:|--:|--:|
| Blowup `lb` / rate $\rho$ | $9$ ($2^{-9}$) | $12$ ($2^{-12}$) | $12$ ($2^{-12}$) |
| Top LDE height $N_0$ | $2^{20}$ | $2^{23}$ | $2^{23}$ |
| Fold arity $a = 2^{\text{arity}}$ | $8$ (`arity=3`) | $8$ (`arity=3`) | **$16$ (`arity=4`)** |
| Final poly length `lf` / $K_{H_1}$ | $2^8 = 256$ (`lf=8`) | $2^8 = 256$ (`lf=8`) | **$2^7 = 128$ (`lf=7`)** |
| Fold output height $N_{\text{out}} = 2^{\text{lb}+\text{lf}}$ | $2^{17}$ | $2^{20}$ | **$2^{19}$** |
| Queries $Q$ | $24$ | $18$ | **$17$** |
| PoW bits (`query / commit / batch`) | `24 / 2 / 20` | `23 / 13 / 28` | **`28 / 14 / 28`** |
| Batched openings $t_h$ | $\{20: 94\}$ | $\{23: 94\}$ | $\{23: 94\}$ |
| Unique passing Johnson parameter $m$ | **$5$** | **$5$** | **$6$** |
| Proximity $\alpha_0 = \sqrt{\rho}(1 + 1/(2m))$ | $0.048614$ | $0.017188$ | $0.016927$ |
| `[ADK]` gap $\eta = \alpha_0 - \sqrt{(k+2)/N_0}$ | $0.004398 > 0$ | $0.001555 > 0$ | $0.001294 > 0$ |
| `[ADK]` list size $L = m/(\rho - 2m/N_0)$ | $2{,}572.56$ | $20{,}580.49$ | $24{,}720.85$ |
| Shape checks (`strict_height`, `arity_grid`, `rc>=D`) | PASS | PASS | PASS |
| Hiding budget (`mask=1024 >= 2(Q + D·pts)`) | $1024 \ge 60$ | $1024 \ge 48$ | $1024 \ge 46$ |

### 3.2 Per-Round Soundness Breakdown (Exact Bits, Raw + PoW = Total)

| Round | Z128 ($m=5$) | B28 ($m=5$) | D28 ($m=6$) | B28 $\to$ D28 Delta |
|---|--:|--:|--:|---|
| **ALI** (no PoW) | `174.9431` | `171.9431` | `171.6786` | `−0.2645` ($m$: $5 \to 6$) |
| **DEEP** (`ood_pow=0`) | `155.1720` | `149.1720` | `148.6431` | `−0.5289` ($L^2$ from $m$: $5 \to 6$) |
| **batch** (raw) | `116.3298` | `105.8298` | `104.1427` | **`−1.6871`** ($7\log_2(6.5/5.5)$) |
| **batch** (+ PoW) | `136.3298` (`+8.33`) | **`133.8298` (`+5.83`)** | **`132.1427` (`+4.14`)** | **`−1.6871`** (`bpow=28` both) |
| **batch** (Thm 2 exact `max(A0,B1)`) | `136.3298` | `133.8298` | `132.1427` | Identical ($A_0 - B_1 > 47$ bits) |
| **batch** (indep. Thm 7.4) | `142.8689` | `140.3689` | `138.6819` | Powers cost $\log_2 93 = 6.5392$ bits |
| **fold1** (raw) | `126.0616` | `115.5616` | `114.7750` | `+2.0000` ($N_{\text{out}}/2$) `−1.0995` ($\frac{15}{7}$) `−1.6871` ($m$) = `−0.7866` |
| **fold1** (+ PoW) | **`128.0616` (`+0.06`)** | `128.5616` (`+0.56`) | `128.7750` (`+0.77`) | `+0.2134` (`cpow` $13 \to 14$) |
| **fold1** (Thm 2 exact `max`) | `128.0616` | `128.5616` | `128.7750` | Identical ($A_0(N_{\text{out}}) - B_1(N_0) > 40$ bits) |
| **query** (raw) | `104.6999` | `105.5249` | `100.0369` | `−5.4880` ($Q$: $18 \to 17$, $m$: $5 \to 6$) |
| **query** (+ PoW) | `128.6999` (`+0.70`) | **`128.5249` (`+0.52`)** | **`128.0369` (`+0.04`)** | `−0.4880` (`qpow` $23 \to 28$) |
| **$\lambda_{\text{IOP}}$ (binding)** | **128.06 (`fold1`)** | **128.52 (`query`)** | **128.04 (`query`)** | Unique passing integer $m$ on all three |
| **$\lambda$ / strict digest** | `128 / 127.21` | `128 / 127.21` | `128 / 127.21` | $4h = 128$, $4h - \frac{1}{2}\log_2 3 = 127.21$ |

### 3.3 Sensitivity Matrix (Constant `2` vs `3`, ethSTARK Factor $a$, Grinding, Preprints)

| Sensitivity Test | Z128 ($m=5$) | B28 ($m=5$) | D28 ($m=6$) | Impact |
|---|--:|--:|--:|---|
| **$A_0$ constant `2` (Lemma 8.2 $\varepsilon_C$):** `fold1` | **127.48** (`−0.52`) | **127.98** (`−0.02`) | **128.19** (`+0.19`) | **B28 dips below 128; D28 stays $> 128$** |
| **$A_0$ constant `2`:** `batch` | 135.74 (`+7.74`) | 133.24 (`+5.24`) | 131.56 (`+3.56`) | All safely $> 128$ |
| **ethSTARK Thm 5 item 4 (factor $a$ vs $a-1$):** `fold1` | **127.87** (`−0.13`) | 128.37 (`+0.37`) | 128.68 (`+0.68`) | B28 & D28 both $> 128$ |
| **BOTH const-`2` AND factor $a$:** `fold1` | **127.28** | **127.78** | **128.10** (`+0.10`) | **Only D28 survives both simultaneously** |
| **SHA-256 midstate work (`−0.27` bits/PoW):** binding | 127.79 | 128.25 (`+0.25`) | **127.77** (`−0.23`) | Official rule is oracle queries (all $>128$) |
| **PoW credited at query site only** | 120.89 ($m=3$) | 110.39 ($m=3$) | 110.39 ($m=3$) | Shows 18.1 / 17.6 bits from batch+commit PoW |
| **No PoW credit at all** | 106.69 ($m=13$) | 105.52 ($m=5$) | 100.51 ($m=8$) | D28 relies on 27.5 bits of grinding |
| **Preprint DKT26 (ePrint 2026/2056)** | 131.29 ($m=24$) | 130.46 ($m=24$) | 129.49 ($m=24$) | Sensitivity only, never ranked |
| **Preprint BCHKS25 Thm 4.2 (`batch`, printed $m$)** | 155.58 ($m=10$) | 156.08 ($m=10$) | 154.83 ($m=12$) | Sensitivity only, never ranked |
| **$m$-uniqueness:** neighboring $m$ $\lambda_{\text{IOP}}$ | $m=4$: `127.92`; $m=6$: `126.37` | $m=4$: `127.94`; $m=6$: `126.87` | $m=5$: `127.66`; $m=7$: `127.33` | Unique passing integer $m$ in all three |

### 3.4 Hypothesis Check for `arity=4, lf=7` (D28)

No soundness hypothesis breaks when moving from `arity=3, lf=8` (B28) to `arity=4, lf=7` (D28):
1. **Strict height & fold grid:** $23 > 12 + 7 = 19$, and $23 - 19 = 4 = \text{max\_log\_arity}$ (single full-arity fold, zero roll-ins, zero partial-arity steps).
2. **`fold_row` code path in Plonky3 `0d80373`:** Switches from `ifft8` (`log_arity=3`) to generic `lagrange_interpolate_at` (`log_arity=4`). Both compute the exact same unique degree-$< a$ coset interpolant at $\beta$; Theorem 2 `(T1)` applies verbatim with $l = a - 1 = 15$.
3. **Final polynomial degree bound:** `final_poly.len() == 2^7 = 128 = K_{19}` enforced by `verifier.rs:737` (and on-chain `SIZE` in `HEAD+FIN`), so $f^{(1)} \in V_{19}$ holds identically.
4. **Hiding budget & `[ADK]` condition:** Hiding tightens favorably ($1024 \ge 46$ vs $48$); $3 \le m = 6 < k/2 = 1024$ and $\eta = 0.001294 > 0$; $A_0(N_{\text{out}}) - B_1(N_0) = 40.62$ bits.

---

## 4. Open Risks, Assumptions & Checklist for External `R1` Reviewer

### BLOCKER
*(None found. Lemma 1 and Theorem 2 have no algebraic or logical errors.)*

### MODERATE

| ID | Issue | Details & Impact on B28 / D28 | Recommended Action for External `R1` |
|---|---|---|---|
| **M1** | **Inherited DEEP-ALI front-end interface `(I)` (§5.2)** | `BATCHING-PROOF.md` assumes `[ADK]` Thm 2 / App. B.1 $\to$ `[Sta21]` Thm 5 for multi-opening DEEP-ALI, knowledge extraction, and Fiat–Shamir composition. For single-table M1 (Z128/B28/D28), multi-table splitting and LogUp are unused, reducing `(I)` directly to single-table `[ADK]` Thm 2. | Verify `[ADK]` App. B.1 and `[Sta21]` Thm 5 against Plonky3's hiding PCS (`rc=3` random columns + doubled trace domain). |
| **M2** | **`[BCIKS20]` Thm 7.2 proof & `3` vs `2` constant unchecked** | `BATCHING-PROOF.md` uses ECCC TR20-083 rev. 3 Thm 7.2 as a black box without re-verifying §7.1 or mapping to the J. ACM 2023 version. Under the `2` constant printed in Lemma 8.2 / Thm 8.3 ($\varepsilon_C$), **B28 `fold1` drops to `127.98 < 128`**, while **D28 `fold1` stays `128.19 > 128`**. | Verify J. ACM 2023 Thm 7.2 constant (`3` vs `2`). D28 is already immune; on B28, raising `cpow 13 -> 14` (0 byte cost) would immunize `fold1`. |
| **M3** | **Heavy PoW grinding reliance & `ePrint 2026/2326` full text unread** | B28 and D28 rely on `23/13/28` and `28/14/28` PoW bits (without PoW: `105.52` / `100.51` bits). Per-round `+g` rests on ethSTARK 1.2 Thms 6 & 8 (ROM, oracle-query count, not venue-reviewed). **D28 has only `+0.037` bits of query margin with `qpow=28` at the cap** (dipping to `~127.77` in SHA-256 compression work if 11/64 midstate rounds are skipped). | Read Bünz–Chen–Guan (`ePrint 2026/2326`) in full during external `R1` review; confirm plain-ROM non-amortization for Poseidon2 statements and oracle-query accounting (`RULES.md` §7). |
| **M4** | **No independent external peer review yet** | Both `BATCHING-PROOF.md` and `SOUNDNESS-T8-ADDENDUM-1.md` have internal reviews only. | Mandatory `"powers batching, internally reviewed only"` caveat remains active until independent external `R1` `PASS` (`stark/REVIEW.md` §5). |

### MINOR

| ID | Issue | Details |
|---|---|---|
| **m1** | **`BATCHING-PROOF.md` and `batching8.py` tabulate Z128/Z128-g only** | This pre-audit supplies the full B28 (`m=5`) and D28 (`m=6`) numerical tables for `R1` reviewers. |
| **m2** | **$\zeta = 0$ edge case (duplicate opening point $\zeta = g\zeta = 0$)** | Neither Plonky3 nor Script rejects $\zeta = 0$ ($Z_H(0) = -1 \neq 0$). Harmless for Lemma 1/Theorem 2; adds $\le 1/q \approx 2^{-192}$ to $\varepsilon_{\text{DEEP}}$ (negligible vs `148.64` bits). |
| **m3** | **DEEP denominator $q$ vs $q - (\|D\| + \|H\|)$ in `stark_bits.py`** | Difference is $\approx 2^{-169}$ ($\sim 10^{-50}$ bits), zero in IEEE-754 float64. |
| **m4** | **Lemma 1 $l \ge 1$ precondition vs $t_h = 1$** | Trivially $0 = (t_h - 1)\varepsilon_J$ when $t_h = 1$. |
| **m5** | **`BATCHING-PROOF.md` §7 stale note on `[Sta21]`** | §7 notes HTTP 403; `SOUNDNESS-T8-ADDENDUM-1.md` §14 later read ethSTARK 1.2 Thms 6 & 8 from an archive (Thm 5's full proof for `(I)` remains on the external `R1` checklist). |

---

## 5. Reproduction Commands

```sh
python3 stark/calc/stark_bits.py --vk stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5/vk.json --text
python3 stark/calc/stark_bits.py --vk stark/submission/private-spend.fixed-proof.bch-2026.128/b28-p1-1tx-cap5/vk.json --text
python3 stark/calc/stark_bits.py --vk stark/statements/private-spend/vk/Z128+cap=5.json --text
python3 research/pq-stark/design-t8/batching8.py
```
