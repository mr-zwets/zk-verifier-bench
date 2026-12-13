---
protocol: stark-review-v1
protocolSha256: c3912c9ce2eee9575fbeb065a433fe6271f9398441ca9f890123510578aa8421
tasks: [R2, R3, R4, R5, R6]
entry: private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5
entrySha256: 5c5a2aefa4b698168a54737967814a2481ed8113e73e37e2726ec197bb98c72e
set: Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28
status: INTERNAL PRE-AUDIT (NOT INDEPENDENT)
independent: false
date: 2026-12-13
---

# Soundness Addendum & Full 8-Input Owner Table: `d28-p2-1tx-cap5`

> **STATUS: INTERNAL PRE-AUDIT (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> This addendum extends `SOUNDNESS-T8.md` (baseline `layout-a-1tx-cap5`) and `SOUNDNESS-T8-ADDENDUM-1.md` (`b28-p1-1tx-cap5`) to the 8-input candidate `d28-p2-1tx-cap5` (`75,297 B`, strict-sandbox `score.json` + 40/40 stock BCHN `node-check.json`).
> Note: `d28-p2-1tx-cap5/ARGUMENT.md` inside the scored entry directory retains the inherited `b28-p1` template text and is frozen to preserve `entrySha256`. This pre-audit dossier supplies the exact `d28-p2-1tx-cap5` option-by-option soundness addendum, complete 8-input owner table, `16/16` defective-proof mapping, and links to `R1`–`R6` review artifacts for independent external reviewers.

---

## 1. Entry Identity & Verified Pinning

| Field | Value |
|---|---|
| **Entry directory** | `stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5` |
| **`entrySha256`** (`score.json`) | `5c5a2aefa4b698168a54737967814a2481ed8113e73e37e2726ec197bb98c72e` |
| **Parameter set** ("D28", declared) | `Z128+cap=5+lb=12+lf=7+arity=4+q=17+qpow=28+cpow=14+bpow=28` |
| **Vector manifest SHA-256** | `18ac3545dcc3fe37e0e6526c33960d04250567aa255d371eb534380b69e306a9` |
| **Score / Transactions / Inputs** | **`75,297 B`** (`public/03`: `74,779 B` tx + `518 B` funding; base tx without outputs `74,665 B`), **1 tx**, **8 inputs** |
| **Code `R`** (`code/R.hex`, `50 B`) | Raw bytes SHA-256 `d03fa09034acd2c7bc0e15d594de619910e2e021c6afd3a1c6e7b4c8369d7168` |
| **Code `blob1`** (`code/blob1.hex`, `8,122 B`) | Raw bytes SHA-256 `ac1e42d3e1ddf76e532823ae5100a702f0a16988124cd1ac9d002400d624bb0d` (`102` functions, `defineBytes = 15,801 B`) |
| **Security (`stark_bits.py` 1.0.0)** | $\lambda_{\text{IOP}} = \mathbf{128.04}$ (`query` binding, $m = 6$), $\lambda = \mathbf{128}$, strict digest `127.21` (**calculated, not proved**) |
| **Worst op-cost (meas / worst bound)** | Measured `93.64%` (`QRY 5`, 40 runs) / **Analytical worst-case bound `94.65%`** (`QRY 5`, 0 soundness violations) |
| **Max hash iterations** | `599` (`QRY 0..4`, limit `4,993`), `442` (`QRY 5`, limit `3,335`), `300–302` (`HEAD+FIN`), `299` (`CODE 1`) |
| **Dead weight / malleable / constant size** | `0 B` dead weight, `0 B` malleable pushes, `sizeConstant: true` |
| **BCHN `node-check.json`** | `agrees`: stock BCHN `v29.1.0-b31ed10b4`, `40/40` honest runs accepted by relay policy & block connect (30 exact + 10 token twins), `98/98` tampers refused |
| **Generator options (`layout.json`)** | `ptree,nc=1,mfin,hpart=24:,dagChunk=75,per,hper,ddf,r50,dag1b,dagfast,perb,pertree,soz,qloop,qch,floop,pert,foldloop,qdeep,qmerkle,dp1,pack18,qtrim,flat,compact=prof,lq=25,lc=250,lh=0,c2p,maxN=24` |

---

## 2. Delta Summary: Every Option Beyond `b28-p1-1tx-cap5`

`b28-p1-1tx-cap5` (`83,932 B`, 10 inputs) used options `ptree,hpart=16:23,dagChunk=75,per,pub,compact=prof,lq=50` on set `B28` (`lb=12, arity=3, lf=8, q=18, pow=23/13/28`). `d28-p2-1tx-cap5` reduces total score by **`8,635 B`** (`−10.3%`) and eliminates 2 inputs (from 10 to 8) via the following exact changes (all verified against `bch-zk-verifiers` `genx.mjs` `8c1d2d82…`, `genn.mjs` `bff1bfae…`, `compact.mjs` `5f2a3730…`):

### 2.1 Parameter Set `D28` (`lb=12, arity=4, lf=7, q=17, qpow=28, cpow=14, bpow=28`)
- **Shape change:** Single **arity-16** fold (`logArities = [4]`, FRI tree depth `19` vs `20`, cap `5` → `14` FRI Merkle levels instead of `15`), final polynomial length `2^7 = 128` (`3,072 B` instead of `6,144 B`), `Q = 17` queries (instead of `18`), `TBL = 291 B`, `blobTotal = 1,136 B` (15 FRI siblings × 24 B + 16 B salt instead of 7 × 24 B), `pathB = 2,176 B` (`(18 + 18 + 18 + 14) × 32 B = 68` digests).
- **Soundness (`R1` & `R5`):** At $m = 6$ (unique passing integer), `stark_bits.py` 1.0.0 gives: `ali = 171.68`, `deep = 148.64`, `batch = 132.14` (`bpow=28`), `fold1 = 128.77` (`cpow=14`), `query = 128.04` (`qpow=28`). As shown in [`R1-batching-preaudit.md`](./R1-batching-preaudit.md), **D28's `fold1` stays `> 128` (`128.19`) even under `[BCIKS20]`'s constant-`2` reading** (and `128.10` under both constant-`2` and ethSTARK's factor-$a$ formula), whereas B28 dips to `127.98`. Trade-off: D28's query margin is `+0.037` bits with `qpow=28` at the `RULES.md` §7 cap.
- **PAIRK slot bound (`genn.mjs:116`):** `la = 4 <= 4` holds (`SK = 26` B packed slots, 4 fold levels per round).

### 2.2 Transaction Topology & Locking (`mfin`, `nc=1`, `r50`, `flat`)
- **`mfin` (Merged HEAD+FIN):** Eliminates the dedicated `FIN` input. Input 0 (`HEAD+FIN`) carries `FIN` (`3,072 B`) and `TBL` (`291 B`) alongside `ROOTS`, `OOD`, `FROOTS`, `NF`, `CTXW`, `BPOW`, `CPOW`, `QPOW`, and executes `finChecks` inline immediately after `TRN` (keeping `zeta` alive for its own constraint partition). Consequently, only **2 inputs** (`0` and `1`) replay `TRN`, and `QRY 0..5` read `ROOTS`, `FROOTS`, `FIN`, and `TBL` from input 0 (`PARSE_H`) alone (no `PARSE_F`).
- **`nc=1` (Single CODE Input & Single Blob):** All `102` compacted functions plus the 8-input dispatch fit inside ONE code blob `blob1` (`8,122 B ≤ 9,972 B` limit), eliminating `CODE 2` and `blob2`.
- **`r50` (50 B `OP_1NEGATE` Bare Locking Script `R`):** Replaces the 118 B two-blob `R` with an exact 50 B single-blob `R` (saving `68 × 8 = 544 B` of funding output bytes):
  ```text
  OP_1 OP_INPUTBYTECODE 8125 OP_SPLIT OP_DROP
  OP_DUP OP_SHA256 <df991079a7dcb67652d3a3039a9e322414a610a72f4d8c5b43f36358ce8546f8> OP_EQUALVERIFY
  OP_3 OP_SPLIT OP_NIP OP_1NEGATE OP_DEFINE OP_1NEGATE OP_INVOKE
  ```
  - **Soundness check (`R2`):** `8125 = 3 + 8122`, and the pinned SHA-256 digest is `SHA256(4d ba 1f || blob1)` (prefix + body jointly authenticated!). Under BCH consensus push-only minimal-push rules, any input 1 unlocking whose first 8,125 bytes hash to this digest MUST begin with `PUSHDATA2(8122) || blob1`. Stripping the 3-byte header (`OP_3 OP_SPLIT OP_NIP`) yields exact `blob1`, which is defined and invoked at function ID `-1` (`0x81`, `OP_1NEGATE`). No table function uses ID `-1` (table IDs are non-negative `0..1007`), and `blob1` defines all 102 functions before executing the dispatch (`TXINPUTCOUNT == 8`, every `UTXOBYTECODE == R`, `INVOKE(1000 + INPUTINDEX)`).
- **`flat` (Flattened Witness Pushes):**
  - On input 0 (`HEAD+FIN`): all 10 items are concatenated in descending-size order (`hItems`: `ROOTS(3072) || FIN(3072) || OOD(2256) || FROOTS(1024) || TBL(291) || NF(32) || CTXW(32) || BPOW(8) || CPOW(8) || QPOW(8)`) into **one push `HB` of `9,803 B`** (unlocking `3 + 9,803 = 9,806 B`). `HEAD+FIN` checks `DEPTH == 1` and `SIZE(HB) == 9803`, then invokes `SPLIT_H` (fixed-length `SPLIT`s). Readers (`CODE 1`, `QRY 0..5`) invoke `PARSE_H`, which verifies `0 INPUTBYTECODE` begins with `4d 4b 26` (`PUSHDATA2(9803)`), extracts `9,803 B`, checks empty remainder `0x == ""`, and calls `SPLIT_H`.
  - On inputs `2..7` (`QRY 0..5`): each query's `(L_q, PTH_q)` is concatenated into **one push of `3,312 B`** (`1,136 + 2,176`; unlocking `3,315 B` per query → `9,945 B` for 3 queries on `QRY 0..4`, `6,630 B` for 2 queries on `QRY 5`). `QROLE` checks `DEPTH == (hi - lo) + 3`, verifies `SIZE == 3312`, splits at `1136`, and stashes `PTH` on the altstack during `emitQuery`.

### 2.3 AIR Constraint Partition & Periodic Columns (`hpart=24:`, `hper`, `ddf`, `perb`, `pertree`, `pert`, `dag1b`, `dagfast`, `qch`)
- **`hpart=24:` (2-Way Partition `[0, 24)` / `[24, 53)`):**
  - `CODE 1` evaluates constraints `[0, 24)` (`460` DAG nodes) → publishes `ACC_1 = A_[0,24)` (24 B canonical push; `DEPTH == 2`, `SIZE(ACC_1) == 24`).
  - `HEAD+FIN` evaluates `[24, 53)` (`115` DAG nodes) inline → `acc_H = A_[24,53)` (never leaves input 0), reads `ACC_1` from the last 25 bytes of input 1 (`18 || 24 B`), and checks `ACC_1 · α^29 + acc_H == q(ζ) · Z_H(ζ) · Dd` (exact Horner fold of all 53 constraints; `53 - 24 = 29`).
- **`hper` (Closed-Form Indicator `pa10`; Eliminates `PUB`/`PER`):**
  - Exact DAG reachability on M1 shows `[24, 53)` references **only one** periodic column: `periodic[10]` (`pa10`), which is a single-row indicator (`1` at one subgroup point $\omega^{r_0}$, `0` elsewhere on the order-32 subgroup).
  - `HEAD+FIN` computes `pa10(y)` directly via the exact polynomial identity $g_{10}(y) = 32^{-1} \prod_{j=0}^{4} (1 + (\omega^{-r_0} y)^{2^j})$ (`HPER_STEP`, 5 iterations, checked at 64 points at build time).
  - Consequently, `pub` is disabled (`pub: false`): **no `PER` cross-input handover exists**, removing 264 B from `CODE 1` and removing `PARSE_P`. Meanwhile, `[0, 24)` uses zero selectors (`is_first_row`/`is_last_row`/`is_transition`) and zero public inputs (`NF`), so `CODE 1` skips computing selectors and `NF` parsing in `airPreBody`.
- **`ddf` (Deferred `Dd` Multiplication):**
  - Every constraint in `[0, 24)` has `scale = 0` (`maxSc = 0, maxNodeSc = 0 < maxScale = 1`). `CODE 1` therefore evaluates its DAG unscaled (`noDd: true`) and multiplies the final accumulator by `Dd` once (`ACC_1 := acc_unscaled · Dd`) before `ENC` and `EQUALVERIFY`. Exact algebraic equivalence by distributivity over $\mathbb{F}_{p^3}$.
- **`perb` + `pertree` + `pert` (30-MULE Binary-Tree Lagrange Basis in `CODE 1`):**
  - **`pertree`:** Computes the 32 Lagrange basis polynomials $L_r(y) = 32^{-1} \prod_{j=0}^{4} (1 + \omega^{-2^j r} y^{2^j})$ via a 5-level binary butterfly tree (`PT_STEP` for levels 1..3, `PT_LEAF` + `ACC_ROW` at level 4), verified against the coefficient form at 64 points at build time.
  - **`perb`:** Strips mutually-exclusive `{0, 1}` boolean periodic columns from stored constant rows and synthesizes their contributions via 2-bit-per-row bitmasks `bm0`, `bm1`.
  - **`SP = 17` B packed slots:** Max slot value is $32 (p - 1)^2 < 2^{133} < 2^{135}$ (signed 17-byte `BIN2NUM` ceiling, asserted at build time).
  - **`pert`:** Unpacks `pk0..pk2` via `UPK3_5_11` into contiguous triples `(pa_k_0, pa_k_1, pa_k_2)` reduced mod $p$.
- **`dag1b` + `dagfast`:** Uses 1-byte triple stack indices (`0..127 -> 3*q`, with build-time assertion `S.st.length % 3 == 2` before DAG execution and `0 <= q < 128`) and 1-byte `LDB`/`CK1`/`MK1` operands, with `SPLIT TOALTSTACK` operand fetch in `D_RUN`. Same 14 DAG opcodes (`100..113`) and identical arithmetic.
- **`qch` (Looped Quotient-Chunk Recombination in `HEAD+FIN`):** Exploits the geometric progression of `I.kc[j]` (`rkc = kc[1]/kc[0]`) and constant `I.zpConst[0]` (both asserted at build time) to replace the unrolled 8-chunk quotient sum with `QSUF` (suffix products to altstack) + `QLAG` (prefix × suffix × chunk sum), sharing `zN`, `zh`, `Dd` (and the `Z_H(ζ) != 0`, `ζ^n != -1` checks) with `hper`.

### 2.4 Query, Transcript & Compaction Optimizations (`soz`, `floop`, `dp1`, `qloop`, `qdeep`, `foldloop`, `qmerkle`, `pack18`, `qtrim`, `compact=prof,c2p,maxN=24`)
- **`soz`:** Straight-line `0 <n> OP_NUM2BIN` zero-run compression of `vk.SO` transcript separators, zero slot padding, and `PAIRK`'s `BIAS` constant; every compressed expression is VM-checked for exact byte/numeric equality against the literal constant at build time (`genn.mjs:56, 204`).
- **`floop` + `dp1`:** Loops repeated squaring (`POW2`), factors `DEEP_PT` with 2×2 determinant helper `DET2`, loops `TBL` serialization (17 3-byte indices + canonical u64 values), and loops `CTXW`'s 4-lane high-zero-byte check (`SIZE == 32` + 4 × `7 SPLIT NIP 1 SPLIT SWAP 0x00 EQUALVERIFY`).
- **`qloop` + `qdeep` + `pack18`:** Loops row unpacking (`RDV`), `K` key popping/summing, DEEP dot product (`loopDot`), final-poly power table (`PW`), Horner fold, and slot unpacking; factors `DEEP_N` and `DEEP_T`; tightens packed-slot widths from `SB = 19` B to `SD = 18` B (DEEP dot product: `rowList.length * (2^64-1) * (p-1) < 2^143`, asserted at build time) and `SP_FIN = 17` B (final poly `GG = 32`: `32 * (2^64-1) * (p-1) < 2^135`, asserted at build time).
- **`foldloop` + `qtrim`:** Factors arity-16 `FOLD4` into 5 calls to 4-to-1 `FOLD2_4` (4 looped calls over `mults = [ω^-3, ω^-1, ω^-2, ω^0]` + 1 outer `FOLD2_4` call on the 4 intermediate outputs with `X^4`), executing the exact same 15 `PAIRK` operations as the unrolled arity-16 tree.
- **`qmerkle`:** Concatenates `ROOTS || FROOTS` into `ALLROOTS` (`4,096 B`) and loops `MCLIMB` across all 4 trees (3 input trees of 18 levels = `9 × F2` and 1 FRI tree of 14 levels = `7 × F2`, using `2 × F2` per iteration + 1 trailing `F2` since `(depth - capH) % 4 == 2`), verifying each slice `pt == ""`, each final digest equals its cap entry in `ALLROOTS`, and remaining `pth == ""` and `dgs == ""`.
- **`compact=prof,lq=25,lc=250,lh=0,c2p,maxN=24`:** Same mechanical outlining + renumbering as `b28-p1` (Addendum 1 Lemma C), extended to n-grams up to length 24 and 17 1-byte IDs (`0..16`, `c2p`). Computed targets (`D_RUN` ops `100..113` and roles `1000..1007`) keep fixed IDs; `compactTable` asserts `expandTable(T') == T` byte-for-byte on every build; `blob1` holds `102` functions (`defineBytes = 15,801 B`).

---

## 3. Complete 8-Input Owner Table (`d28-p2-1tx-cap5`)

Every acceptance-affecting value has an explicit on-chain script owner below. No value crosses inputs without an owner check and a header-checked `OP_INPUTBYTECODE` reader.

### 3.1 Input Roles & Unlocking Layout (All 8 Inputs Locked by 50 B P2S `R`)

| In | Role | Role ID | Unlocking Pushes (bottom → top) | Unlock B | Budget |
|--:|---|--:|---|--:|--:|
| **0** | **`HEAD+FIN`** | `1000` | `HB` (1 flat push of `9,803 B`: `ROOTS(3072) \|\| FIN(3072) \|\| OOD(2256) \|\| FROOTS(1024) \|\| TBL(291) \|\| NF(32) \|\| CTXW(32) \|\| BPOW(8) \|\| CPOW(8) \|\| QPOW(8)`) | 9,806 | 7,877,600 |
| **1** | **`CODE 1`** | `1001` | `blob1` (`8,122 B`), `ACC_1` (`24 B`) | 8,150 | 6,552,800 |
| **2** | **`QRY 0`** `[0..3)` | `1002` | `Q_0`, `Q_1`, `Q_2` (3 flat pushes × `3,312 B` = `L_q(1136) \|\| PTH_q(2176)`) | 9,945 | 7,988,800 |
| **3** | **`QRY 1`** `[3..6)` | `1003` | `Q_3`, `Q_4`, `Q_5` (3 flat pushes × `3,312 B`) | 9,945 | 7,988,800 |
| **4** | **`QRY 2`** `[6..9)` | `1004` | `Q_6`, `Q_7`, `Q_8` (3 flat pushes × `3,312 B`) | 9,945 | 7,988,800 |
| **5** | **`QRY 3`** `[9..12)` | `1005` | `Q_9`, `Q_10`, `Q_11` (3 flat pushes × `3,312 B`) | 9,945 | 7,988,800 |
| **6** | **`QRY 4`** `[12..15)` | `1006` | `Q_12`, `Q_13`, `Q_14` (3 flat pushes × `3,312 B`) | 9,945 | 7,988,800 |
| **7** | **`QRY 5`** `[15..17)` | `1007` | `Q_15`, `Q_16` (2 flat pushes × `3,312 B`) | 6,630 | 5,336,800 |

### 3.2 Complete Ownership Matrix

| Category | Acceptance-Affecting Value | Size | On-Chain Owner (Input, Step) | Cross-Input Readers & Header Checks |
|---|---|--:|---|---|
| **G. Graph & Code** | Locking script `R` (`50 B`) on all 8 inputs | 50 B | Dispatch at end of `blob1`: `TXINPUTCOUNT == 8`, loop `i = 7..0`: `UTXOBYTECODE(i) == UTXOBYTECODE(INPUTINDEX)` | Every input executes `R` |
| **G. Graph & Code** | `blob1` (`8,122 B`, `102` functions + dispatch) | 8,122 B | `R`: reads first `8,125 B` of `INPUTBYTECODE(1)`, checks `SHA256 == df991079…` (`4d ba 1f \|\| blob1`), strips 3 B prefix, `OP_1NEGATE OP_DEFINE`, `OP_1NEGATE OP_INVOKE` | Every input defines & runs identical `blob1` |
| **G. Graph & Code** | Role dispatch `1000..1007` | — | Dispatch: `INPUTINDEX 1000 ADD INVOKE` | Fixed IDs `1000..1007` untouched by `compact` |
| **V. VK Constants** | Shape (`lb=12, arity=4, lf=7, L=128, Q=17, cap=5`, `hTotal=9803, tblB=291, blob=1136, path=2176`) | const | Compiled constants in `blob1` (`SPLIT_H`, `PARSE_H`, `TRN`, `QROLE`, `MCLIMB`, `FOLD4`, `unpack`) | Authenticated by `R` via `blob1` hash |
| **V. VK Constants** | PoW difficulties `bpow=28, cpow=14, qpow=28` | const | `TRN` (`powCheck`: `2^28`, `2^14`, `2^28` `MOD 0 NUMEQUALVERIFY`) | Run by **both** `HEAD+FIN` (0) and `CODE 1` (1) |
| **V. VK Constants** | Constraint DAG (`53` constraints, `14` ops `100..113`) & partition `[0,24)` / `[24,53)` | const | `CODE 1` (`[0,24)`), `HEAD+FIN` (`[24,53)`), 75 B chunks (`dagChunk=75`), `dag1b` 1-byte indices | Partition `[0,53)` asserted by `buildA` |
| **V. VK Constants** | Periodic columns (`pertree` weights/masks for `0..10`; closed-form `rot` for `pa10`) | const | `CODE 1` (`AIRPRE` / `PT_STEP` / `PT_LEAF` / `ACC_ROW`), `HEAD+FIN` (`HPER_STEP`) | Verified at 64 points at build time |
| **S. Statement** | `ROOT[0..3]` (benchmark tree `T0`) | 32 B | Hard-coded canonical `< p` constant in `TRN` and DAG | Authenticated by `R` |
| **S. Statement** | `NF[0..3]` (nullifier lanes `< p`) | 32 B | `HEAD+FIN` (in `HB`) + `TRN`: 4 × `8 SPLIT` + `DUP P LESSTHAN VERIFY` | Observed in `TRN` (inputs 0, 1); used by DAG in `HEAD+FIN` |
| **S. Statement** | `CTXW[0..3]` (tx outputs commitment, lanes `< 2^56`) | 32 B | `HEAD+FIN`: `ctxCode()` over all `TXOUTPUTCOUNT` outputs `EQUALVERIFY` `CTXW`; `TRN` checks `SIZE == 32` & high byte `0x00` on all 4 lanes (`dp1`) | Observed in `TRN` (inputs 0, 1) |
| **P. Pre-Query Proof** | `HB` (`ROOTS`, `FIN`, `OOD`, `FROOTS`, `TBL`, `NF`, `CTXW`, `BPOW`, `CPOW`, `QPOW`) | 9,803 B | `HEAD+FIN`: `DEPTH == 1`, `SIZE(HB) == 9803`, `SPLIT_H` | `CODE 1` & `QRY 0..5` via `PARSE_H` (`4d 4b 26` + `9,803 B` + empty tail) |
| **P. PoW Witnesses** | `BPOW` (8 B), `CPOW` (8 B), `QPOW` (8 B) | 24 B | `HEAD+FIN` (size via `HB`) + `TRN` (`powCheck` on inputs 0 and 1, hashing full chained state `d \|\| w`) | Both `HEAD+FIN` (0) and `CODE 1` (1) reject bad PoW |
| **C. Challenges** | `α`, `ζ`, `α′`, `β_0` (each lane `< p`), 17 query indices (low 23 bits) | — | `TRN` (`POPB` checks `< p` on every field challenge; `POP8` extracts 64-bit word mod `2^23` for indices) | Recomputed identically by inputs 0 and 1; `TBL` carries `α′, β_0, idx[0..16]` to `QRY` |
| **C. Derived** | `Z_H(ζ) != 0`, `ζ^n != -1`, `Dd`, `sf`, `sl`, `st`, `pa10` | — | `HEAD+FIN` (nonzero checks + selectors + `HPER_STEP`); `CODE 1` (`Dd` + `pertree` for `pa0..10`) | Local to each role |
| **L. Hand-over 1** | `ACC_1 = A_[0,24) · Dd` | 24 B | **`CODE 1` (input 1):** `DEPTH == 2`, `SIZE(ACC_1) == 24`, DAG `[0,24)` × `Dd` → `ENC` `EQUALVERIFY` `ACC_1` | **`HEAD+FIN` (input 0):** reads last 25 B of `INPUTBYTECODE(1)`, checks header `0x18`, parses via `RDV` |
| **L. Hand-over 2** | `acc_H = A_[24,53)` | — | **`HEAD+FIN` (input 0):** computed inline on copies; combined as `ACC_1·α^29 + acc_H == q(ζ)·Z_H(ζ)·Dd` | None (never leaves input 0) |
| **L. Hand-over 3** | `TBL` (`17 × 3 B` indices + `α′, β_0`, DEEP point constants, `A` sums) | 291 B | **`HEAD+FIN` (input 0):** `finChecks` recomputes every field from `TRN` + `OOD` (`DEEP_PT`, `AS2_*`), serializes canonically, `EQUALVERIFY` `TBL` | **`QRY 0..5` (inputs 2..7):** read via `PARSE_H` |
| **Q. Per-Query** | `Q_q = L_q(1136 B) \|\| PTH_q(2176 B)` for `q ∈ [0, 17)` | 3,312 B × 17 | **`QRY 0..5` (inputs 2..7):** `QROLE` checks `DEPTH == (hi - lo) + 3`, `SIZE == 3312`, `1136 SPLIT`; inverse hint `tq0 < p` & `tq0·N0·N1·s0 == 1`; DEEP reduced opening (`DEEP_N`, `DEEP_T`, `loopDot`); arity-16 fold (`FOLD4` / `FOLD2_4`); final-poly check against `FIN`; `MCLIMB` across all 4 trees (68 siblings) to `ALLROOTS` cap entries + `pth == ""` & `dgs == ""` | Ranges `[0..3)..[15..17)` partition `[0, 17)` (asserted by `buildA`) |

*(Unowned by design, unchanged from `SOUNDNESS-T8.md` §7: random-codeword opening values and non-canonical proof lane encoding mod `p`, which enter only congruent arithmetic or SHA-256 commitments.)*

---

## 4. `R3` Pre-Audit: Encoder Non-Verdict & Exact `16/16` `defectiveProofInputs` Verification

Audited line-by-line in `d28-p2-1tx-cap5/encode.mjs` (74 lines):
- `encode()` parses `proof` via `encodeA(vk, Buffer.from(proof), pis, layout.allParts)` and constructs:
  - Input 0 (`HEAD+FIN`): `[Buffer.concat(hRaw)]` (`flat: true`, `mfin: true`)
  - Input 1 (`CODE 1`): `[blob1, enc.ACC[0]]` (`pub: false`, no `PER`)
  - Inputs 2..7 (`QRY 0..5`): `[Buffer.concat([enc.L[q], enc.PTH[q]]) ...]` for `q ∈ [lo, hi)`
- **Zero verdict logic:** `encode.mjs` contains no conditional branching on proof validity, never zeroes hints, tables, or paths, and passes every proof value and deterministically derived hint (`TBL`, `ACC_1`, Merkle paths) straight to Script.
- **Exact `16/16` `score.json` `defectiveProofInputs` match (`public/00` and `fresh/000`, verified by `src/stark/defect-owners.test.ts`):**

| Defective Proof Kind | Expected Owners (from §3.2) | Actual Rejecting Inputs (`score.json`, `public/00` & `fresh/000`) | Match |
|---|---|---|---|
| `witness#0`, `witness#1`, `witness#2` | `[0]` (`HEAD+FIN` checks combined constraint sum) | `[0]` (both statements) | **EXACT** |
| `pow-batch`, `pow-commit`, `pow-query` | `[0, 1]` (`HEAD+FIN` & `CODE 1` replay `TRN`) | `[0, 1]` (both statements) | **EXACT** |
| `fold`, `deep` | `[2, 3, 4, 5, 6, 7]` (`QRY 0..5` fold & verify DEEP) | `[2, 3, 4, 5, 6, 7]` (both statements) | **EXACT** |

---

## 5. `R1`–`R6` Pre-Audit Status & Links

| Task | Pre-Audit Artifact / Evidence | Status (Internal Pre-Audit) | Remaining for External `reviewed` Promotion (`REVIEW.md` §5) |
|---|---|---|---|
| **R1** | [`R1-batching-preaudit.md`](./R1-batching-preaudit.md) | Complete internal audit (Z128, B28, D28) | Independent external `R1` report (`stark/reviews/shared/R1-<handle>.md`) |
| **R2** | This document (§2–§3) + `SOURCE.json` + `code/*.hex` | Complete owner table & option-by-option audit | Independent external `R2` disassembly / rebuild verification |
| **R3** | This document (§4) + `src/stark/defect-owners.test.ts` | `16/16` exact owner match, 0 encoder verdict logic | Independent external `R3` audit of `encode.mjs` + `lib/` |
| **R4** | [`R4-d28-p2-bounds.md`](./R4-d28-p2-bounds.md) (`pnpm stark:bounds`) | **Proved `≤ 94.65%` worst-case op-cost** (`0` libauth diff, `0` violations); `129` P2PKH / `101` NFT(8B) outputs | Independent external `R4` review of abstract interpreter & bounds |
| **R5** | `score.json` (`calc`) + `stark/calc/stark_bits.py` 1.0.0 + `R1` §3 | `128.04 / 128 / 127.21` reproduced; PoW non-amortization argued (`SOUNDNESS-T8-ADDENDUM-1.md` §3) | Independent external `R5` cross-check (`soundcalc` / independent script) |
| **R6** | `d28-p2-1tx-cap5/node-check.json` | Stock BCHN `v29.1.0` `40/40` honest + `98/98` tamper agreement | Post-submission BCH mainnet block-hash `--salt` 100-statement promotion run + independent node replay |
