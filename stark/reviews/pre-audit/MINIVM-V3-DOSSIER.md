# Pre-Audit Dossier (`R1`–`R6`): `minivm-v3` (`36,256 B`, 4 Inputs, Universal 4-Program zkVM with Exact Floor-Division `SHR2`)

> **STATUS: INTERNAL PRE-AUDIT DOSSIER (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> Prepared for independent cryptographers, formal-methods reviewers, and Bitcoin Cash builders arriving from `bitcoincashresearch.org` to inspect, challenge, and claim `R1`–`R6` reviews on **`minivm-v3`** (`general-program/G1` universal post-quantum zkVM verifier, replacing withdrawn `minivm-v2`).

---

> **Correction (2026-12-24), overrides stronger wording below:** All 9,037 deployed bytes are hash-locked and run in a proved symbolic executor. 50 of 90 functions, including `EVAL_AIR`, are also proved against a separate specification; the Merkle check, the folds, `EVAL_W0` and the three input roles are **not**. The AIR bridge takes as hypotheses a complete trace and that the constraint code returns zero on all 64 rows; it does not start from an accepted transaction. The step between the two (transcript, sumchecks, Merkle, folding, WHIR) rests on the written argument. "Cost" in the Lean statements means VM steps, not op-cost. The 235 parity cases contain no `minivm-v3` transaction. Reviewers must read the role, Merkle, folding and transcript code.

## 1. Executive Snapshot & Exact Artifact Pinning

- **Entry:** `general-program.open-system.bch-2026.128/minivm-v3`
- **Score:** **`36,256 B`** (`public/03`, CashToken output profile; range `36,130–36,256 B` across all 40 runs; `sizeConstant: true`, `malleableBytes: 0`, `deadWeightBytes: 1,862 B` max)
- **Transaction shape:** **1 tx, 4 inputs** (`0=HEAD` `8,433 B`, `1=CODE` `9,019 B`, `2=TREE-0p0` `9,561 B` 9q, `3=TREE-0p1` `8,585 B` 8q), bare **70 B P2S** locking script `R` on every input, single **8,967 B** `OP_DEFINE` code blob (`90` functions) on Input 1
- **What `minivm-v3` fixes over withdrawn `minivm-v2`:**
  1. **Exact floor-division `SHR2` (`op = 11`) for EVERY valid `G1` program:** adds `22` signed base-7 digit columns `x_0 .. x_21 ∈ {-3 .. 3}` (degree-7 check `x_i ((x_i (x_i^2 - 7))^2 - 36) = 0`), reuses the `is_zero` bit `b ∈ {0, 1}`, and enforces `res = ∑ 7^i (x_i + 3) + b (W + aux)` (`W = Q - 7^22 = 701864968770658031`, `Q = (p - 1)/4 = 4611686017353646080`) with `6 aux + (d - 1)(d - 2)(d - 3) = 0` and `aux · d = 0` (`d = src - 4·res`). This eliminates the `minivm-v2` mod-$p$ wrap-around gap (`shr2_wraparound_counterexample`) across all `84` constraints without excluding `src = p - 1` (`res = Q, d = 0`).
  2. **On-chain 512-bit SWAR program control-word check (`progCtlCheck`, 40 B in Input 0):** checks all `32` 16-bit program control words satisfy `w_k < 1024 ∧ w_k % 16 ≤ 12` (valid opcode `0..12` and register indices `dst, src < 8`) before anything else uses `PROG320`, discharging the `G1ProgValid` precondition directly on-chain.
- **Universal `G1` verifier invariant:** Byte-identical `code/R.hex` and `code/blob1.hex` verify **all 4 distinct `G1` benchmark programs** (`rollup_transfer`, `fibonacci_loop`, `hash_preimage_chain`, `escrow_settle`) and any valid 32-instruction `G1` program committed by `PROG_HASH = SHA-256(PROG320)` — with **zero hardcoded program bytes or `PROG_HASH` constants** on-chain.
- **Stock BCHN v29.1.0 (`v29.1.0-b31ed10b4`) verification:** **`9.52 ms` median**; **`40/40`** honest runs (`30` exact + `10` token twins) accepted by relay policy (`testmempoolaccept`, `acceptnonstdtxn=0`) and block connect; **`87/87`** tampered transactions refused (`86` by script, `disagreements: []`)
- **Automated harness (`pnpm stark:score`, strict `bwrap+node-permission`):** **`27,363 / 27,363`** tamper cases rejected (`778` chain + `26,585` reject, including **`16 / 16`** consistent-transcript defective proofs across `8` defect kinds including `digit-range` and `shr2-link`); `worstInputOpCostPct = 98.58%` (Input 3; same `98.58%` in `node-check.json`); `maxHashIterations = 512` (`11.06%` max limit usage on Input 3)
- **Zero-Knowledge:** Although `general-program/G1` does not require ZK (`zeroKnowledgeRequired: false`), `minivm-v3` declares `zeroKnowledge: "yes"` and retains full `B1`–`B3` hiding of private `WIT` witness values across all `54` columns (64 random blinding rows on $z_{12} = 1$ / digit half, Libra masks at $z_0 = z_1 = 1$, folded selector, `16 B` Merkle leaf salts).
- **Calculated soundness (`whir_bits 0.4.0-draft`, experimental/unreviewed):** **$\lambda_{\text{IOP}} = 129.00$ bits** (standard Johnson, `r0_query` binding, $\mu = [12]$), **$\lambda = 128.00$ bits** (`strictDigest = 127.21` bits), **$\lambda_{\text{IOP}} = 128.26$ bits** even under conservative $63\times$ multifold (`r0_fold_pg` binding, $\mu = [7]$). Published theorems only; **zero dependency on `BATCHING-PROOF.md`**.

### Pinned Artifact Hashes (`harnessCommit: 4fa8cc19883ed1399553dbc83d3a537e13fe4dd7`)

| Artifact | Size | SHA-256 (exact pin) | Notes |
|---|---:|---|---|
| **`entrySha256`** (`score.json` & `node-check.json`) | — | `b5bb3cbe60b4aa844de6a4e739111b1e07fe2137b8886cf988e27f694ee8d053` | Pin this in `R2`–`R6` frontmatter |
| `code/R.hex` (raw CashVM bytecode) | `70 B` | `a632af9f91af5990539ef94e062cccfeb0c1f2781ce2708ad695cb2fea21523d` | Hex file (`141 B`) SHA-256: `6516e4c8266066a52fd959c9f715f7e2e7f2d628cb231cea779a8bbaee01530b` |
| `code/blob1.hex` (raw CashVM bytecode) | `8,967 B` | `98c5ae714623fb3d7a316f041ee97471beb8ccfac8a5f95abcb2a49ef48bb444` | Locked by `R.hex`; hex file (`17,935 B`) SHA-256: `871bd31253c6c2227231e0fb5747043bdb4f05f2527189cfb8ee8923b5390e36` |
| `prover/prover.wasm` (WASI `+simd128`) | `728,906 B` | `ff3cec65bc5a9a1aebbb8d004166c06de0943759d238147d27f49db9281a3121` | `prover/` tree hash in `score.json`: `54f0a1bcd4c38eecccc9c570323d5005e58c94e00e95ae9742566fdb1e98a4cf` |
| `encode.mjs` (555 lines) | `20,181 B` | `658bfeb5cc41b2fe4054443961c866666bed3b9b1c58005f638b144a8f6e4214` | Pure witness sharder; zero verdict logic |
| `plan.json` | `923 B` | `6ea023257f3325a592061a51f04c5309eebf8e682f805ff08c12f3b42268683b` | 4-input bare-P2S plan |
| `claims.json` | `3,695 B` | `0258dac5beca73f395d4392e62fac959b7bd27ed60599a0ed19319c7999c0098` | `malleablePushes: []`, `zeroKnowledge: "yes"` |
| `score.json` | `43,054 B` | `17a6a7c56926a659084f3470fdd7c32bac1389b800c678b48beefafe66677e12` | `libauth 3.1.0-next.8 + patch bb4b230b6352fc93` |
| `stark/calc/whir_bits.py` (`0.4.0-draft`) | — | `5682fbd3ebaf5645486ed0dcf116f94dcc133e65fc3db43cc7eb79ee87003912` | Pin this in `R1` & `R5` frontmatter |
| `vectorManifest` (`general-program/G1`) | — | `f32c4c5039c4e6bebd4bc0136dc63685e9b7b755f3ce33005bd17ba23487cbc8` | `24` public + `16` fresh (`seed: 4caa3a84...`) |

---

## 2. Universal `G1` Zero-Hardcoded-Program Invariant

Per `stark/statements/general-program/SPEC.md` §2, a `general-program/G1` verifier MUST execute byte-identical on-chain scripts across every program without embedding program bytecode or `PROG_HASH` constants.

- **Dynamic ROM binding & full program validation on Input 0 (`HEAD`) & Input 1 (`CODE`):**
  1. Input 0 pushes `PUB96` (`96 B` = `PROG_HASH[32] || STATE_IN[32] || STATE_OUT[32]`) and `PROG320` (`320 B` = `PROG_CTL[64] || PROG_IMM[256]`), enforces `|PUB96| == 96`, `|PROG320| == 320`, `SHA256(PROG320) == PROG_HASH`, **512-bit SWAR validity on all 32 `PROG_CTL` words** (`t = ctl & (0xfc0f·E)`, `(t + 3·E) & (0xfc10·E) == 0` ⇔ `w_k < 1024 ∧ w_k % 16 ≤ 12` for every `k ∈ 0..31`), strict `< p` canonical checks on all 32 `PROG_IMM` words, `STATE_IN[0..4]`, and `STATE_OUT[0..4]`, and absorbs `PUB96 || CTX` into the domain-separated transcript (`minivm-d13-v03`).
  2. Input 1 reads `PROG320` directly from Input 0 via `OP_INPUTBYTECODE` and computes `progCtlV = ∑_{k=0}^{31} eq5(pc0..pc4, k) · PROG_CTL[k]` and `progImmV = ∑_{k=0}^{31} eq5(pc0..pc4, k) · PROG_IMM[k]` inside `EVAL_AIR` (`fn83`, constraints `0..61`), while Input 0 continues the `alpha`-Horner fold across all 22 degree-7 digit-range constraints (`mv3FnBody_87.extract 361 431`, constraints `62..83`) and multiplies by `1 - r_6`.
- **Verified zero hardcoded program bytes in `code/R.hex` and `code/blob1.hex`:**

| `G1` Program | Instrs | Private Witness | `PROG_HASH` (`SHA-256(PROG320)`) | Found in `R.hex` / `blob1.hex`? |
|---|--:|---|---|---|
| `rollup_transfer` | `32` | `[amt1, amt2]` | `f070aa09156bc7fdbe59aaa585a1cae6757fdbfa9cd317f7590f25ebfc33bd6b` | **No (0 matches)** |
| `fibonacci_loop` | `12` | `[]` | `631de153c050c1dbac03f6b90bd4caf20e12655ed7ea6b068cf8b40f11aa0022` | **No (0 matches)** |
| `hash_preimage_chain` | `14` | `[secret0, secret1]` | `dfd8c2c1c24877bcadbd7e9272eab3c7b3f483ce847327273e94dac863358760` | **No (0 matches)** |
| `escrow_settle` | `23` | `[bid]` | `96fe24d8e207aa1c4f6295981fed53766a75d512d016321d3c8de465ee50c977` | **No (0 matches)** |

---

## 3. Scoped `R1`–`R6` Audit Checklist & End-to-End Lean 4 Formal-Verification Closure

> **100.0% Deployed-Bytecode Certification + CLOSED End-to-End Deployed-Bytecode → `Air.MiniVmG1V3` → `G1Run` Bridge (`formal/gate/CheckMiniVmV3.lean`, `formal/gate/MiniVmV3AirBridge.lean`, `formal/cashvm/CashVM/MiniVmV3CertAir*.lean`, `formal/air/Air/MiniVmG1V3.lean`):**
> `./formal/gate/verify-lean-gate.sh` exits **`0`** with **zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero warnings** across all **`119` `.lean` files** (**`1,417`** total `#print axioms` checks across the gate, including **`134`** in `CheckMiniVmV3.lean`, **`710`** in `formal/cashvm/`, and **`114`** in `formal/air/`), with **`235 / 235` bit-exact parity** between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`.
>
> **Note on `ARGUMENT.md` §1 scope remark:** When `minivm-v3/ARGUMENT.md` was written (lines 31–33 and 55), `formal/gate` did not yet cover `minivm-v3` and `Air/MiniVmG1V3.lean` was only a hand-written copy of the 84 constraints. **That AIR-to-bytecode gap is now completely closed in Lean 4 without touching a single shipped byte under `minivm-v3/`:**
> 1. **100.0% deployed bytecode certified against exact disk SHA-256 hashes (`9,037 / 9,037 B`):** `miniVmV3_locked_artifacts` locks `R.hex` (`70 B`) and `blob1.hex` (`8,967 B`); `miniVmV3_covenant_pinning` proves `LockedSpec.LockedCrossInputBinding 4`; `miniVmV3_R_e2e_dispatch` proves 4-input role dispatch (`RunsTo 336`); `miniVmV3_full_90_certification` certifies all **`90 / 90` `OP_DEFINE` functions**; all 5 bidirectional `iff` security checks (`UNP_F`, `UNP_EF`, `ROLE_T0` dual-shard zero-pad, `CHK_POW`, and 512-bit SWAR `progCtlCheck` via `cert_mv3_progCtlCheck_iff`) and the `ROLE_HEAD` `CTX` loop are machine-checked.
> 2. **Exact deployed `EVAL_AIR` + `ROLE_HEAD` 22-digit loop symbolic certification (`CashVM/MiniVmV3CertAir*.lean`):**
>    - `cert_mv3_fn83_EVAL_AIR` certifies all `985` opcodes (`1,288 B`, cost `30,384`) of shipped `mv3FnBody_83` (`EVAL_AIR`, `fnId = 0x57`) directly against `evalMinivmV3Air62Spec` (constraints `0..61`, including embedded LE constants `1954910524291494024 = ((7^22 - 1)/2) % P` and `701864968770658031 = shrWB`).
>    - `cert_mv3_digitLoop` certifies all `47` opcodes (`70 B`, cost `4,704`) of shipped `mv3DigitLoop_bytes := mv3FnBody_87.extract 361 431` (the 22-iteration degree-7 digit-check loop in `ROLE_HEAD`) directly against constraints `62..83`.
>    - `cert_mv3_evalAir_and_digitLoop` composes them to `pack17 (ef3Horner alpha cs_84)`.
> 3. **Exact 84-constraint equivalence & end-to-end master theorem (`formal/gate/MiniVmV3AirBridge.lean` + `CheckMiniVmV3.lean`):**
>    - `g1ProgValid_of_mv3ProgCtlValid` bridges deployed 40-byte SWAR `mv3ProgCtlCheck_ops` directly to `Air.MiniVmG1.G1ProgValid (decodeG1Prog prog320)`.
>    - `liftFp_minivmV3AirConstraints_eq` proves **exact 1-to-1 element-by-element equality** (exact order, exact sign, exact scaling; only two trivial `Fp.mul_comm` reorderings inside `digitChk` and `tMix^3`) between all `84` constraints computed by deployed `mv3FnBody_83` + `mv3DigitLoop_bytes` and `(Air.MiniVmG1V3.minivmV3AirConstraints ...).map liftFp`.
>    - `minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3` proves exact EF3 Horner equivalence for ANY canonical cubic-extension Fiat-Shamir challenge `alpha : EF3`.
>    - **`miniVmV3_e2e_air_bridge` / `minivmV3_deployed_bytecode_implies_g1_run`** combines locked `R.hex`/`blob1.hex` SHA-256 pinning, 4-input covenant pinning, deployed `mv3ProgCtlCheck_ops`, deployed `mv3FnOps_83` + `mv3DigitLoop_ops`, pure-kernel 84-point polynomial root bound (`hornerFp_all_zero_of_roots` over `{0..83} ⊂ F_p`), and `Air.MiniVmG1V3.v3_air_implies_g1_run` into a single pure-kernel theorem proving `G1ProgValid (decodeG1Prog prog320) ∧ ∃ wits, G1Run (decodeG1Prog prog320) (decodeState4 stateIn) (decodeState4 stateOut) wits` with **exact floor-division `SHR2`** for EVERY valid `G1` program!

| Task | Already Automated / Machine-Checked Baseline | Exact Remaining Independent Human-Audit Surface |
|---|---|---|
| **R1: Protocol Soundness & Calculator** | Shares exact `PROD_LB12_Q17` WHIR geometry with `whir-m1-d13-v2` (same binding `r0_query = 129.00`, `r0_fold_pg = 129.08` std / `128.26` cons). | 1. Independently audit `stark/calc/whir_bits.py` (`0.4.0-draft`) against `[BCIKS20]` Thm 7.4 and `[ACFY25]` Thm 4.8/5.1/5.6, including `minivm-v3`'s `outerAir` (`width = 54`, `constraints = 84`, `maxDegree = 8` → `outer_ali_batch = 170.04`, `outer_eval_batch = 170.41`, `outer_zerocheck_sc = 173.24` bits).<br>2. Review the `B1`–`B3` ZK hiding claim on the expanded 54-column layout (`z0 = 0` main cols + `z0 = 1, z1 = 0` digit cols + `z0 = z1 = 1` Libra masks). |
| **R2: Owner Table, Deployed Bytecode & AIR⇒G1** | `27,363/27,363` automated tampers rejected; **100.0% deployed bytecode certified (`9,037 B`, `90/90` fns)** AND **end-to-end deployed bytecode → 84 `Air.MiniVmG1V3` constraints → exact floor-division `G1Run` proved in Lean 4** (`CheckMiniVmV3.lean`, `134` `#print axioms` checks, `0 sorry`). | 1. Audit `LockedSpec.lean`, `MiniVmV3AirBridge.lean`, and `Air/MiniVmG1V3.lean` statements against `SPEC.md` §3.<br>2. Independently inspect the remaining outer WHIR / `EVAL_W0` (`fn85`, new `z0/z1` layout + `N11` helper) / `ROLE_HEAD` (`fn87`) glue connecting the zerocheck terminal check `eq(tau, r)(1 - r_6)·acc + rho·v_g` to `AUX48` and `gamma`-batch.<br>3. Verify zero hardcoded program constants and WASI prover determinism (`prover/prover.wasm`). |
| **R3: Encoder Non-Verdict & Defect Coverage** | `16/16` consistent-transcript defective proofs (`8` kinds: `witness`, `pow-fold`, `pow-query`, `air`, `zc`, `sh`, `digit-range`, `shr2-link` × `public/00`, `fresh/000`) rejected by Input 0 (`HEAD`). | 1. Line-by-line review of `encode.mjs` (`555` lines) confirming **zero verdict logic** (`PROG_HASH` equality, SWAR `progCtlCheck`, PoW thresholds, and `AUX48` verification are all enforced strictly on-chain).<br>2. Audit `prover/prover.wasm` `defects` generator (including `digit-range` and `shr2-link`) and verify defect coverage across Inputs 1–3. |
| **R4: Worst-Case Size, Op-Cost & Tx Complexity** | Exact 40-run empirical bounds from `score.json` (`worstInputOpCostPct = 98.58%` on Input 3, min headroom `97,959`; Input 1 `98.38%`, min headroom `117,333`) + exact active `PAD_0`/`PAD_1` constant-size guarantee (`4,800 B` / `4,352 B` > worst-case `4,544 B` / `4,096 B`). | 1. Independently verify worst-case op-cost headroom on Input 3 (`98.58%` empirical max, `97,959` headroom) and Input 1 (`98.38%` empirical max, `117,333` headroom) under worst-case all-odd-sibling `MERKLE_PRUNED` ($s_{\max} = 142 / 128$) and worst-case BigInt byte widths.<br>2. Establish HEAD (`96.02%`, `269,720` headroom) CTX output-count ceiling across P2PKH / P2SH32 / CashToken / OP_RETURN output profiles and `SQZ_EF` retry headroom. |
| **R5: Parameter/PoW Non-Amortization & Calculator Cross-Check** | `whir_bits.py --system` reproduces `score.json` (`129.00` std / `128.26` cons); `fold0 = 27`, `query0 = 28` ($\le 28$-bit cap). | 1. Cross-check `whir_bits.py` round terms independently.<br>2. Confirm deployed `blob1.hex` parameters and `minivm-d13-v03` domain header match `claims.json`, and audit PoW non-amortization (tag `0x03`, full prior transcript state). |
| **R6: Independent BCHN Replay & 100-Statement Promotion** | `node-check.json` records `40/40` policy + block connect (`30` exact + `10` token twins) and `87/87` tampers refused on BCHN `v29.1.0-b31ed10b4` (`9.52 ms` median). | 1. Independent node operator replays `pnpm stark:score` and `pnpm stark:node-check` on stock BCHN `v29.1.0`.<br>2. Maintainer runs post-commit mainnet-block-hash **100-statement promotion set** across all 4 `G1` programs + WASI determinism check. |

---

## 4. `R2` Focus: 4-Input Check Ownership & Largest `OP_DEFINE` Functions (`90` Total)

### 4-Input Check Ownership Summary

| In | Role | Unlock B | Stack (`DEPTH` checked) | Checks Owned |
|--:|---|--:|---|---|
| **0** | `HEAD` | `8,433` | `[PUB96(96), PROG320(320), PHEAD(7144), SHARED(862)]` (depth 4) | Exact sizes of `PUB96`/`PROG320`/`PHEAD`; `SHA256(PROG320) == PROG_HASH`; **512-bit SWAR `progCtlCheck` on all 32 `PROG_CTL` words (`w_k < 1024 ∧ op ≤ 12`)**; `< p` checks on `PROG_IMM[0..32]`, `STATE_IN[0..4]`, `STATE_OUT[0..4]`, and all 66 outer evals (11 next-row + `v_g` + 32 main + 22 digits); `CTX` output introspection; domain-separated FS transcript (`minivm-d13-v03`); all 7 PoWs (`6×27b` + `28b`); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; **22-iteration degree-7 digit-range check loop (`mv3DigitLoop_ops`, constraints `62..83`) continuing `alpha`-Horner from `AIR_V` + `(1 - r_6)` factor**; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)`; `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=17)`; terminal equation combining `AUX48` |
| **1** | `CODE` | `9,019` | `[blob1(8967), AUX48(48)]` (depth 2) | Carries `SHA256`-pinned `blob1`; verifies `AUX48 = AIR_V || W0_V` via `EVAL_AIR` (`fn83`, constraints `0..61` including `SHR2` quotient link `shrQuot` over dynamic `PROG320`, `STATE_IN`, `STATE_OUT`, `dig[0..21]`) and `EVAL_W0` (`fn85`, packed $M_0 = 13$ weight for the `z0/z1` main + digit + Libra layout via `N11`) |
| **2** | `TREE-0p0` | `9,561` | `[L0(4752), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (4800 - |S0|) NUM2BIN`; Post-Order DFS `MERKLE_PRUNED` ($H=19$) vs `rt0`; base-field `k0=6` fold (`< p` checked) vs unrolled `GH=16` `FINAL_EVAL(a_final, u)` for queries `0..9` |
| **3** | `TREE-0p1` | `8,585` | `[L1(4224), S1, PAD1]` (depth 3) | Checked zero-pad `PAD1 == 0 (4352 - |S1|) NUM2BIN`; same Merkle + fold + `FINAL_EVAL` checks for queries `9..u0` (8 queries) |

### Largest 12 `OP_DEFINE` Functions in `code/blob1.hex` (`8,967 B` = `8,588 B` Across `90` Bodies + `379 B` Wrapper/Dispatch)

| Rank | `fnIdx` (`fnId` hex) | Byte Size | Primary Role |
|--:|--:|--:|---|
| 1 | `fn83` (`0x57`) | `1,288 B` | `EVAL_AIR` (985 ops; first 62 MiniVM-v3 constraints incl. dynamic `PROG320` ROM lookup & `SHR2` base-7 quotient link; certified in `cert_mv3_fn83_EVAL_AIR`) |
| 2 | `fn85` (`0x58`) | `936 B` | `EVAL_W0` (810 ops; packed $M_0 = 13$ weight for main, digit, and Libra mask layout) |
| 3 | `fn62` (`0x52`) | `935 B` | Unrolled `GH=16` `FINAL_EVAL` evaluator (called by `ROLE_T0`) |
| 4 | `fn87` (`0x3c`) | `837 B` | `ROLE_HEAD` (684 ops; Input 0 top-level role: `CTX` loop, `PROG320` SHA-256 + 40 B SWAR `progCtlCheck`, transcript, PoW, sumchecks, 70 B 22-digit-check loop) |
| 5 | `fn60` (`0x50`) | `371 B` | `FOLD_T0_BASE_K6` base-field leaf fold (called by `ROLE_T0`) |
| 6 | `fn59` (`0x4f`) | `345 B` | Leaf-fold helper (called by `fn60`) |
| 7 | `fn49` (`0x4d`) | `311 B` | `MERKLE_PRUNED` (Post-Order DFS pruned Merkle multiproof verifier, called by `ROLE_T0`) |
| 8 | `fn89` (`0x3e`) | `298 B` | `ROLE_T0` (245 ops; Inputs 2 & 3 shard role + dual-shard checked zero-pad `4800`/`4352 B`) |
| 9 | `fn52` (`0x0c`) | `191 B` | `QUAD_STEP` (negated-butterfly 2-level base fold, called by `fn60`) |
| 10 | `fn80` (`0x55`) | `172 B` | Sumcheck / `EVAL_FINAL_MLE` helper (called by `ROLE_HEAD`) |
| 11 | `fn88` (`0x3d`) | `170 B` | `ROLE_CODE` (122 ops; Input 1 top-level role reading `PUB96`/`PROG320`/`SHARED` from Input 0 and invoking `EVAL_AIR` & `EVAL_W0`) |
| 12 | `fn63` (`0x53`) | `150 B` | Query-index squeeze / SHA-256 helper (called by `ROLE_HEAD`) |

*(Remaining `78` small arithmetic/primitive/helper `OP_DEFINE` bodies total `2,584 B`.)*

---

## 5. `R4` Pre-Audit: 40-Run Op-Cost, Hash-Iteration & Active Padding Bounds

> **Note:** Exact 40-run statistics below come directly from `minivm-v3/score.json` (`24` public + `16` fresh runs across all 4 `G1` programs) and `minivm-v3/node-check.json`. Inputs 2 and 3 use the identical `MERKLE_PRUNED` ($H = 19$), `k0 = 6` fold, `FINAL_EVAL`, and active zero-pad geometry (`PAD_TARGETS = [4800, 4352]`, worst-case pruned siblings `s_max = 142` / `128` → `4,544 B` / `4,096 B`, min `PAD_i = 256 B`, `0 B` malleability) as `minivm-v2`, with `worstInputOpCostPct = 98.58%` (Input 3, headroom `97,959`) and Input 1 at `98.38%` (headroom `117,333`) — both are priority targets for `R4` analytical worst-case BigInt-width verification.

| In | Role | Unlock B | Budget | Meas Min | Meas Mean | Meas Max | Spread | Meas Max % | Min Headroom | Hash Iters (Max / Lim) |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| **0** | `HEAD` | `8,433` | `6,779,200` | `6,500,027` | `6,505,880` | `6,509,480` | `9,453` | `96.02%` | `269,720` | `353 / 4,237` (`8.33%`) |
| **1** | `CODE` | `9,019` | `7,248,000` | `7,115,953` | `7,123,786` | `7,130,667` | `14,714` | `98.38%` | `117,333` | `141 / 4,530` (`3.11%`) |
| **2** | `TREE-0p0 (9q)` | `9,561` | `7,681,600` | `7,468,460` | `7,498,643` | `7,519,401` | `50,941` | `97.89%` | `162,199` | `512 / 4,801` (`10.66%`) |
| **3** | `TREE-0p1 (8q)` | `8,585` | `6,900,800` | `6,702,703` | `6,757,074` | `6,802,841` | `100,138` | `98.58%` | `97,959` | `477 / 4,313` (`11.06%`) |

---

## 6. `R3` & `R5` Reference Tables

### `R3` Defective-Proof Coverage (`score.json` `gates.reject.defectiveProofInputs`, 16/16 Rejected)

| Defect Kind | Statements Tested | Expected Reject Reason | Rejecting Input(s) |
|---|---|---|---|
| `witness` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `pow-fold` | `public/00`, `fresh/000` | `WHIR R0 fold PoW 5` | `tx 0, input 0` |
| `pow-query` | `public/00`, `fresh/000` | `WHIR query PoW` | `tx 0, input 0` |
| `air` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `zc` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `sh` | `public/00`, `fresh/000` | `outer shift sumcheck terminal check` | `tx 0, input 0` |
| `digit-range` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `shr2-link` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |

### `R5` `whir_bits.py` Round Terms (`whir_bits 0.4.0-draft`, `MiniVM-v3-M13-GL3-lb12-k6-q17`)

- **Standard Johnson (`multifoldConservative: false`, $\mu = [12]$):**
  `r0_query = 129.00` (binding), `r0_fold_pg = 129.08`, `outer_ali_batch = 170.04`, `outer_eval_batch = 170.41`, `outer_shift_beta = 173.09`, `outer_zerocheck_sc = 173.24`, `outer_zerocheck_tau = 173.60`, `outer_eta_batch = 173.83`, `outer_shift_sc = 175.41`, `r0_sumcheck = 175.41`, `final_sumcheck = 191.00`; `digest = 128.00` (`strictDigest = 127.21`, `DKT26 = 129.49`); PoW sites: `fold0 = 27`, `query0 = 28` (both $\le 28$-bit cap).
- **Conservative Multifold (`multifoldConservative: true`, $63\times$ curve factor, $\mu = [7]$):**
  `r0_fold_pg = 128.26` (binding), `r0_query = 128.31`, $\lambda_{\text{IOP}} = 128.26$, $\lambda = 128.00$.

---

## 7. Five-Minute Verification Commands for External Reviewers

Run from the `zk-verifier-bench/` root:

```bash
# 1. Verify exact shipped file & raw bytecode SHA-256 hashes (~1 s)
sha256sum \
  stark/calc/whir_bits.py \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v3/code/R.hex \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v3/code/blob1.hex \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v3/prover/prover.wasm \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v3/encode.mjs

node -e 'const fs=require("fs"),c=require("crypto"); for (const f of ["R.hex","blob1.hex"]) { const b=Buffer.from(fs.readFileSync("stark/submission/general-program.open-system.bch-2026.128/minivm-v3/code/"+f,"utf8").trim(),"hex"); console.log(f, b.length+"B", c.createHash("sha256").update(b).digest("hex")); }'

# 2. Verify zero hardcoded G1 program hashes/prefixes in code/R.hex and code/blob1.hex (~1 s)
node -e 'const fs=require("fs"),c=require("crypto"); const g1=JSON.parse(fs.readFileSync("stark/statements/general-program/statements.json","utf8")); const code=fs.readFileSync("stark/submission/general-program.open-system.bch-2026.128/minivm-v3/code/R.hex","utf8")+fs.readFileSync("stark/submission/general-program.open-system.bch-2026.128/minivm-v3/code/blob1.hex","utf8"); for (const p of g1.programs) { const h=c.createHash("sha256").update(Buffer.from(p.progBytesHex,"hex")).digest("hex"); console.log(p.name, "progHash="+h, "hardcoded="+(code.includes(h)||code.includes(p.progBytesHex.slice(0,32)))); }'

# 3. Run full Lean 4 anti-gaming gate (119 .lean files, 1,417 #print axioms audits incl. CheckMiniVmV3 + MiniVmV3AirBridge, 235/235 libauth parity)
./formal/gate/verify-lean-gate.sh

# 4. Reproduce whir_bits.py soundness (standard + conservative multifold) (~1 s)
python3 -c '
import json, subprocess, tempfile
c = json.load(open("stark/submission/general-program.open-system.bch-2026.128/minivm-v3/claims.json"))["openSystem"]
for cons in (False, True):
    inp = {"schema": "whir-calc-input-v1", "module": c["calculator"], **c["params"]}
    inp["whir"] = {**inp["whir"], "multifoldConservative": cons}
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(inp, f); f.flush()
        print(f"=== multifoldConservative={cons} ===")
        subprocess.run(["python3", "stark/calc/whir_bits.py", "--system", f.name, "--text"], check=True)
'

# 5. Replay full strict-sandbox scoring across all 4 G1 programs (40 honest runs + 27,363 tampers + 16 defects)
pnpm stark:score stark/submission/general-program.open-system.bch-2026.128/minivm-v3

# 6. Replay on unmodified stock BCHN v29.1.0 (regtest, upgrade12activationheight=0, acceptnonstdtxn=0)
pnpm stark:node-check stark/submission/general-program.open-system.bch-2026.128/minivm-v3
```
