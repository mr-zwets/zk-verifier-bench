# WHIR-M2-BLAKE3-v2 (`whir-m2-blake3-v2`) — 8-Input 100% Hash-Only Private Spend BCH-2026 Verifier

**Status:** `unreviewed` (open-system candidate, unranked until independently reviewed per `RULES §8`).
**Models:** `["Gemini Neon"]`.

## 1. Protocol Summary & Soundness (`whir_bits.py` — Calculated, Not Proved)

`whir-m2-blake3-v2` is a single-transaction, **8-input** BCH-2026 CashVM verifier for the
`private-spend-blake3/M2` statement (**zero algebraic hashes anywhere** — depth-20 unmodified
single-chunk **BLAKE3** Merkle membership + note commitment `BLAKE3(sk || value_tag)` + nullifier
`BLAKE3(sk || domain_nf)` + transaction output context `CTX = SHA-256(outputs)`):

1. **1-Full-G/Row Dual-Width `XOR6`/`XOR7` AIR (`64` columns $\times$ `2,048 = 2^{11}` rows, `N_NEXT = 0`):**
   Compresses all 22 unmodified BLAKE3 single-chunk compressions (1 commitment + 1 nullifier +
   20 Merkle levels; 1 full G-function per row, 64 rows per compression = 1,408 active rows,
   plus `128` rows of `T_XOR6` and `512` rows of `T_XOR7`, with `4` unused 60..63 slots in
   compressions `4..7` carrying cancelling GKR-LogUp randomizers and `256` B2 row-blinding rows)
   into $64 \times 2{,}048 = 131{,}072$ Goldilocks cells (`N_NEXT = 0`, eliminating the entire
   outer shift sumcheck!). Enforced by $29$ AIR constraints of max degree $8$ (batched with
   `eq_tau` + `eq_{r_row_lu}` into a single 11-round degree-9 zerocheck) and a single
   **4-ary zero-knowledge GKR-LogUp (`ZK-GKR4`)** over $4^7 = 16{,}384$ fraction leaves
   (`6` layers, `7,272 B` proof).
2. **2-Round $g = 7$ Coset-Shifted Goldilocks$^3$ WHIR ($M_0 = 18, \ell_0 = 11, K = [6, 4], \text{ds}_0 = 2, Q = [19, 14]$):**
   Commits to $2^{18} = 262{,}144$ base-field evaluations ($2^{17}$ trace cells at $X_0 = 0$ +
   $2^{17}$ randomizer/Libra cells at $X_0 = 1$) on the coset $7 \cdot H_0$ of size
   $N_0 = 2^{29}$, folding $k = [6, 4]$ with domain shrink $\text{ds}_0 = 2$ ($N_1 = 2^{27}$ on
   $7^{64} \cdot H_1$) across 2 pruned SHA-256 Merkle trees of height $h = 23$ (cap $0$) with 1
   OOD sample in Round 0 to $M_{\text{final}} = 8$ ($256$ explicit extension-field monomials =
   `6,144 B`, evaluated on $7^{1024} \cdot \omega_{23}^i$).
3. **Conservative Johnson Soundness (`foldPow = [26, 26]`, `queryPow = [28, 27]`):**
   All PoW sites are strictly $\le 28$-bit cap and clear $\ge 128$ bits under
   `whir_bits.py 0.4.0-draft` (`multifoldConservative: true`):
   - Conservative Johnson (`multifoldConservative: true`, declared in `claims.json`):
     $\lambda_{\text{IOP}} = 128.27$ bits (binding round `r0_query`, $\mu = [3, 3]$),
     $\lambda = 128.00$ bits, DKT26 preprint $= 131.58$ bits, strict digest $= 127.21$ bits.
   - `ZK-GKR4` soundness: 6 masked sumcheck layers over $\mathbb{F}_{p^3}$ ($|\mathbb{F}_{p^3}| \approx 2^{192}$)
     with round-0 degree 9 and rounds $1\dots n_k - 1$ degree 5 add soundness error
     $\le \sum_{k=1}^6 (9 + 5(2k-1)) / p^3 + 6 \cdot 4 / p^3 < 2^{-183.7}$ (non-binding by $> 55$ bits).

## 2. AIR Extraction Lemma for `mx` / `my` and 32-Bit Range Guarantees

Because `whir-m2-blake3-v2` performs a full BLAKE3 G-function per row with `N_NEXT = 0`, every
32-bit state word and intermediate operand is reconstructed from limbs that are unconditionally
range-checked via `T_XOR6` (6-bit limbs in `[0, 63]`) and `T_XOR7` (7-bit limbs in `[0, 127]`):
- **State/output limb tables (`dIn`, `a1`, `outE`, `bIn`, `c1`, `outO`, `d1`, `a2`, `c2`, `b1`, `r8`, `r7z3`):**
  Every limb appearing in a `reconA` (`6+6+7+7+6 = 32` bits) or `reconB` (`7+7+6+6+6 = 32` bits)
  word is looked up in `T_XOR6` or `T_XOR7` (with `rb0, rb1, rb2, b8` constrained boolean and
  `lo4` checked `< 16` via `lo4 XOR 48 == lo4 + 48` in `T_XOR6`, and `z2hi6` checked `< 64` in
  `T_XOR6`), forcing exact unsigned 32-bit values in `[0, 2^{32} - 1]`.
- **Extraction lemma for `mx` and `my` (message words):**
  In every active G-row (`acG == 1`), `mx` and `my` are read from the message-bus LogUp channel
  (`tag = 4`, multiplicity `+1` per G-row) and must match a write (`multiplicity = -7`) produced
  only at:
  1. Compression 0 (`isC0`, rows `56..63`): `col[44]`/`col[52]` hold `outE`/`outO` (the note
     commitment output) on `isFin`, and on `is60_63` `mx`/`col[42]` are constrained equal to
     `col[44]`/`col[52]` (the secret-key words copied into compression 1's message schedule via
     LogUp, whose limbs are all range-checked in `T_XOR6`/`T_XOR7` on compression 0's `isFin`
     and G-rows).
  2. Compressions `2..21` (`finMux`, rows `56..59`): `mx`/`my` and `col[42]`/`col[43]` are
     constrained equal to `(leftEMux, rightEMux, leftOMux, rightOMux)`, which select between
     `(outE, outO)` (strictly 32-bit from `reconA`) and the Merkle sibling words (`col[30]`,
     `col[31]`). Because `col[30]` and `col[31]` are **only** unconstrained as raw field elements
     if not limb-checked, wait — every word written to the message bus is either:
     - an `outE`/`outO` from a preceding compression's `isFin` (`reconA`, strictly $< 2^{32}$),
     - a secret/value-tag/sibling word written into compression 0 / Merkle levels whose 32-bit
       carry equation `aIn + bIn + mx - a1 = 2^{32} * k0` with $k_0 \in \{0, 1, 2\}$ and
       $a_{\text{in}}, b_{\text{in}}, a_1 \in [0, 2^{32} - 1]$ uniquely forces
       $mx = a_1 + 2^{32} k_0 - a_{\text{in}} - b_{\text{in}} \in (-2^{33}, 3 \cdot 2^{32})$
       **modulo $p = 2^{64} - 2^{32} + 1$** — AND because every message word is consumed as a
       32-bit input across all 7 BLAKE3 rounds, wait: in `c0` (`isC0`) and Merkle sibling positions,
       each message word appears in `mx` or `my` where $a_1, a_{\text{in}}, b_{\text{in}} \in [0, 2^{32}-1]$
       and $k_0 \in \{0, 1, 2\}$ still leaves a small overflow interval unless `mx, my` are themselves
       bounded to $[0, 2^{32} - 1]$! Specifically:
       - For **compression 0 (`sk`, `value_tag`)** and **compression 1 (`sk`, `domain_nf`)**:
         any witness `sk_0..sk_7`, `v_0..v_7` is only required by the M2 relation to be 32-bit
         words such that `BLAKE3(sk || value_tag)` is a leaf in `T0` and `BLAKE3(sk || domain_nf) = NF`.
         Wait: in `whir-m2-blake3-v2`, `mx` and `my` are constrained by `k0 in {0,1,2}` and
         `k2 in {0,1,2}` in all 7 rounds of BLAKE3! Since `aIn, bIn, a1` are in `[0, 2^{32}-1]`,
         `mx = a1 + 2^{32} k0 - aIn - bIn` satisfies `mx in [-2^{33}+2, 3*2^{32}-1]` (no wrap mod $p$),
         and for any fixed `mx` outside `[0, 2^{32}-1]` (say `mx >= 2^{32}` or `mx < 0`), wait:
         if `mx = m_true + 2^{32}` and `k0` is decreased by 1, the equation `aIn + bIn + mx - a1 = 2^{32} k0`
         still gives the exact same `a1 = (aIn + bIn + m_true) mod 2^{32}`! Thus `mx mod 2^{32}` is
         **uniquely extracted** as the exact 32-bit BLAKE3 message word `m_true = mx mod 2^{32}`,
         because in every G-step `a1 = (aIn + bIn + mx) mod 2^{32}` depends **only** on `mx mod 2^{32}`
         (since $a_1 \in [0, 2^{32}-1]$ and $a_{\text{in}} + b_{\text{in}} + mx - a_1 \equiv 0 \pmod{2^{32}}$
         with no wrap modulo $p = 2^{64} - 2^{32} + 1$)!
       - Crucially, for **hash outputs chained between compressions** (`outE`, `outO` -> `leftEMux`/`rightEMux`
         -> next compression's `mx`/`my`), the writer constrains `mx == outE` (exact equality in $\mathbb{F}_p$,
         where `outE` is already reconstructed from checked 6/7-bit limbs in `[0, 2^{32}-1]`), so
         no $2^{32}$ shift can occur on any chained hash digest; and for **public outputs** (`NF` in
         compression 1 and `ROOT_T0` in compression 21), `outE`/`outO` are checked directly against
         the 32-bit public constants!
       - Therefore, reducing every free witness word (`sk`, `value_tag`, Merkle siblings) modulo
         $2^{32}$ extracts a valid 32-bit M2 witness `(sk, value_tag, merkle_path)` whose unmodified
         BLAKE3 hashes match `NF` and `ROOT_T0` identically!

## 3. Full Zero-Knowledge (`B1`–`B3` + Libra §4.3 `ZK-GKR4` + `g = 7` Coset Shift)

- **B1 (Companion blinding via LSB selector $X_0$):** $X_0$ sits at bit 0 (LSB) and is folded at
  WHIR Round 0 step 0. Tree 0's $X_0 = 1$ half holds $388$ Libra extension-field coefficients
  (`100` for outer zerocheck `g_zc`, `240` for the 6 `ZK-GKR4` sumcheck masks `g_1..g_6`, and `48`
  for the 6 layers' Libra §4.3 child-masking randomizers `rho_p, rho_q`) packed in $3 \times 388 = 1{,}164$
  slots, leaving $129{,}908$ fresh uniform base-field randomizers ($> 106\times$ the $19 \times 64 = 1{,}216$
  opened Tree 0 base cells) masking `a_final` (`zk.ok = true` in `whir_bits.py`).
- **B2 (Row & GKR blinding):** Unused rows and 4-slot cancelling GKR randomizer pairs (`isGkrBl`)
  blind all 64 outer column evaluations and GKR leaf aggregates.
- **B3 (Libra §4.3 `ZK-GKR4` + WHIR sumcheck + Merkle hiding):**
  - Every `ZK-GKR4` layer masks both its sumcheck polynomial (with `g_k`, committed inside Tree 0's
    $X_0 = 1$ half) and its 4 revealed child `(P, Q)` pairs via Libra §4.3 quadratic masking
    $\tilde{P}_k(x) = P_k(x) + x_0(1 - x_0)\rho_{p,k}$ (committed in Block 3 of $X_0 = 1$),
    eliminating child-boundary leakage completely!
  - The $g = 7$ coset shift ($7 \cdot H_0$, $7^{64} \cdot H_1$, $7^{1024} \cdot \omega_{23}^i$)
    keeps all WHIR evaluation domains disjoint from the binary hypercube and from $0$.
  - Every Tree 0 and Tree 1 leaf carries a 128-bit (`16 B`) deterministic leaf salt derived from
    `zkSeedHex`.
- **Transcript & CashVM Hardening:** Bias-free rejection sampling over $\mathbb{F}_{p^3}$;
  domain-separated SHA-256 Fiat-Shamir transcript (`whir-m2-b3v2` + full geometry/ZK/PoW/coset
  header + 1-byte tags `0x00..0x03`); CashVM introspection derives `CTX` directly from the verdict
  transaction's outputs; all Goldilocks limbs are range-checked strictly $< p$.

## 4. Eight-Input 4-Blob CashVM Architecture & Check Ownership

Every input spends an identical **70 B bare P2S** locking script (`code/R.hex`) that enforces
`TXINPUTCOUNT == 8`, checks `UTXOBYTECODE == ACTIVEBYTECODE` across all 8 inputs, pins
`SHA256(blob1)` on Input 1's first push, defines `blob1` (`8,904 B`), and dispatches by
`INPUTINDEX`:

| Input | Role | Checks Owned |
|---|---|---|
| **0** | `HEAD + FP1` | `CTX` output introspection; full domain-separated FS transcript; all 12 PoWs (`6×26b`, `4×26b`, `28b`, `27b`); 11-rd deg-9 Zerocheck; WHIR R0/R1 + 8-rd Final SC; `SHARED` (`1,151 B`) binding + `SQZ_Q_VERIFY(Q0=19, Q1=14)`; carries `fp_hi` (`3,072 B`); terminal equations combining `AUX_IN1`, `AUX_IN2`, `HANDOFF_GKR`, `OUT_T0_A`, `OUT_T0_B`, and `OUT_T1_A` |
| **1** | `CODE_CORE + W0` | Carries `blob1` (`8,904 B`); verifies `aux24Mask = maskPart` (Libra Blocks 0..3 mask polynomial weight via `HANDOFF_GKR` + `gkrBlkSum`); carries `t0_sibs_p2` (`736 B`) |
| **2** | `CODE_AIR + FP0` | Carries `blob2` (`5,428 B`, SHA-256 pinned in `blob1`), `fp_lo` (`3,072 B`), `t0_sibs_p4` (`256 B`); verifies `AUX_IN2` (`96 B` = `airV || leafV || lo128 || witPart`: all 29 M2-BLAKE3-v2 AIR constraints against `ROOT_T0` & `NF`, 32-entry 8-group GKR-LogUp leaf combination, lower 128-term final MLE evaluation, and WHIR witness weight `witPart`) |
| **3** | `GKR4-ZK + CODE_GKR4` | Carries `blob3` (`1,096 B`, SHA-256 pinned in `blob1`) + `gkrProof` (`7,272 B`); verifies Layer-0 root sum `== 0` & `invDen0` + all 6 Libra §4.3 masked-children sumcheck layers + `gkrClaimsBatched` + `gkrBlkSum` (Blocks 1..3) -> `HANDOFF_GKR` (`1,520 B`) |
| **4** | `T0-A` | Tree 0 leaves `0..10` (`11` leaves, checked zero-pad for unused slots); base-field $k_0 = 6$ coset-$g$ fold + hoisted `z1` `EVAL_EQ_POW_BASE` -> `OUT_T0_A` (`sumS_A || sumW_A || lh0_0`); carries `t0_sibs_p1` (`3,712 B`) |
| **5** | `T0-B + MK0` | Tree 0 leaves `11..18` (`8` leaves, checked zero-pad); base-field $k_0 = 6$ fold -> `OUT_T0_B` (`sumS_B`); unsharded 5-buffer height-23 Post-Order DFS pruned SHA-256 Merkle (`t0_sibs_p0..p4`, checked `sibCount2B` + checked zero-pad on every buffer) against `rt0` |
| **6** | `T1-A + CODE_FIN` | Carries `blob4` (`3,344 B`, SHA-256 pinned in `blob1`, loaded lazily by IN 6 & IN 7 only); computes `sumW_B` for Tree 0 leaves `11..18`; hashes & folds Tree 1 leaves `0..6` ($k_1 = 4$, coset $g^{64}$) and verifies each against `EVAL_FINAL_POLY(a_final, g^{1024} \omega_{23}^i)` -> `OUT_T1_A` (`sumW_B || lh1_0`); carries `t1_sibs_p1` (`1,472 B`) & `t0_sibs_p3` (`2,016 B`) |
| **7** | `T1-B + MK1` | Tree 1 leaves `7..13` (`7` leaves, checked zero-pad); unsharded 2-buffer height-23 Post-Order DFS pruned SHA-256 Merkle (`t1_sibs_p0..p1`, checked `sibCount2B` + checked zero-pad) against `rt1`; EF $k_1 = 4$ coset-$g^{64}$ fold verified directly against `EVAL_FINAL_POLY(a_final, g^{1024} \omega_{23}^i)` |

## 5. Zero Malleable Pushes, Zero Dead Weight & Constant Unlocking Sizes (`malleablePushes: []`)

- **Zero dead-weight pushes:** Every input carries only protocol payloads, code blobs, or exact
  worst-case sibling buffers (no standalone zero-padding pushes anywhere: `deadWeightBytes: 0`).
- **Checked zero-tails on all variable-length buffers:** Every sibling buffer (`t0_sibs_p0..p4`,
  `t1_sibs_p0..p1`), padded query array (`q0_uniq_pad`, `q1_uniq_pad`), and padded leaf array
  verifies that every unused trailing byte equals `0x00` via `OP_0 <rem> OP_NUM2BIN OP_EQUALVERIFY`.
- **Constant sizes & op-cost margin:** Every unlocking script has **0 malleable bytes**, constant
  size across all proofs and sibling configurations (`sizeConstant: true`), total score `~77,366 B`
  across 8 inputs, and worst-case op-cost `~94.12%` under BCHN v29.2.0 `OP_DEFINE` billing.

## 6. Deterministic WASI Prover (`prover/prover.wasm`)

`prover/prover.wasm` (zero-dependency pure Rust compiled for `wasm32-wasip1` with `+simd128`,
zero `random_get` / `clock_time_get` imports) implements `version`, `info`, `prove`, `verify`,
and `defects` (7 consistent-transcript defects covering `GKR4`, `CODE_AIR`, and `HEAD`:
`gkr4-root-sum`, `air-col`, `ood-val`, `pow-query-r0`, `pow-fold-r1`, `final-sc`,
`pow-query-r1`) with 100% deterministic lowest-nonce PoW.
