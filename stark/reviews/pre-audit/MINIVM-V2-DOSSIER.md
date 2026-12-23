# Pre-Audit Dossier (`R1`–`R6`): `minivm-v2` (`35,595 B`, 4 Inputs, Universal 4-Program zkVM)

> **STATUS: INTERNAL PRE-AUDIT DOSSIER (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> Prepared for independent cryptographers, formal-methods reviewers, and Bitcoin Cash builders arriving from `bitcoincashresearch.org` to inspect, challenge, and claim `R1`–`R6` reviews on **`minivm-v2`** (`general-program/G1` universal post-quantum zkVM verifier).
>
> **`minivm-v2` is withdrawn.** Its `SHR2` constraints do not enforce exact floor division for every program (section 3). `minivm-v3` replaces it; this dossier does not cover `minivm-v3`.

---

## 1. Executive Snapshot & Exact Artifact Pinning

- **Entry:** `general-program.open-system.bch-2026.128/minivm-v2`
- **Score:** **`35,595 B`** (`public/03`, CashToken output profile; range `35,469–35,595 B` across all 40 runs; `sizeConstant: true`, `malleableBytes: 0`)
- **Transaction shape:** **1 tx, 4 inputs** (`0=HEAD`, `1=CODE`, `2=TREE-0p0` 9q, `3=TREE-0p1` 8q), bare **70 B P2S** locking script `R` on every input, single **8,834 B** `OP_DEFINE` code blob (`83` functions) on Input 1
- **Universal `G1` verifier invariant:** Byte-identical `code/R.hex` and `code/blob1.hex` verify **all 4 distinct `G1` benchmark programs** (`rollup_transfer`, `fibonacci_loop`, `hash_preimage_chain`, `escrow_settle`) and any valid 32-instruction `G1` program committed by `PROG_HASH = SHA-256(PROG320)` — with **zero hardcoded program bytes or `PROG_HASH` constants** on-chain.
- **Stock BCHN v29.1.0 (`v29.1.0-b31ed10b4`) verification:** **`9.61 ms` median**; **`40/40`** honest runs (`24` public + `16` fresh; `10` as token twins) accepted by relay policy (`testmempoolaccept`, `acceptnonstdtxn=0`) and block connect; **`85/85`** tampered transactions refused (`disagreements: []`)
- **Automated harness (`pnpm stark:score`, strict `bwrap+node-permission`):** **`27,001 / 27,001`** tamper cases rejected (`778` chain + `26,303` reject, including **`12 / 12`** consistent-transcript defective proofs); `worstInputOpCostPct = 97.80%` (`98.04%` on `node-check` token-twin run); `maxHashIterations = 510` (`11.06%` of BCH-2026 limit)
- **Zero-Knowledge:** Although `general-program/G1` does not require ZK (`zeroKnowledgeRequired: false`), `minivm-v2` declares `zeroKnowledge: "yes"` and implements full `B1`–`B3` hiding of private `WIT` witness values (`rowBlindingVar`, `foldedSelectorLsb`, `whirFoldLibraMask`, `zkMaskSumcheck`, `16 B` Merkle leaf salts).
- **Calculated soundness (`whir_bits 0.4.0-draft`, experimental/unreviewed):** **$\lambda_{\text{IOP}} = 129.00$ bits** (standard Johnson, `r0_query` binding, $\mu = [12]$), **$\lambda = 128.00$ bits** (`strictDigest = 127.21` bits), **$\lambda_{\text{IOP}} = 128.26$ bits** even under conservative $63\times$ multifold (`r0_fold_pg` binding, $\mu = [7]$). Published theorems only; **zero dependency on `BATCHING-PROOF.md`**.

### Pinned Artifact Hashes (`harnessCommit: a4cf7689e2e8cdc2d7590f17aa7b313175b0bfc9`)

| Artifact | Size | SHA-256 (exact pin) | Notes |
|---|---:|---|---|
| **`entrySha256`** (`score.json` & `node-check.json`) | — | `9e08a55cddc68430e0bb1d76caa1d9547572ee539a6f8d8601ab94e74c3f93fc` | Pin this in `R2`–`R6` frontmatter |
| `code/R.hex` (raw CashVM bytecode) | `70 B` | `8e12fe428d9a36c032fe2fa38f635b98f75193046a6427ef3456412f0cb9a5db` | Hex file SHA-256: `29a556907ba8cb906bc87f200b4f5875d6df03d0ebecbb047214a31877c9e4c2` |
| `code/blob1.hex` (raw CashVM bytecode) | `8,834 B` | `bf8e07e768543236ac6f0b5be3c0c7700c3896e081de63a87f9e1e9f11bdb58f` | Locked by `R.hex`; hex file SHA-256: `5071d1372ecd5b925dce599c737f25a3e1456b7e7ca5c7e4c9016df14563b97d` |
| `prover/prover.wasm` (WASI `+simd128`) | `704,717 B` | `5997036728439fa38dce425453c1b6809091b65ad06981b5f6e231b3b7c9b80d` | `prover/` tree hash in `score.json`: `f2bd405e0e5556c0a68713270c338c0b95e8e7807c37111ce3789609854a8fe4` |
| `encode.mjs` (546 lines) | `19,475 B` | `a658950daee339c8e28216925b45e3e90e6a22d547d018aeae9a16ba6973bbf1` | Pure witness sharder; zero verdict logic |
| `plan.json` | `923 B` | `e83656e48f8e739ebfffa8f59cec95d8cd2d38810128ebcc42865c9b1699cd32` | 4-input bare-P2S plan |
| `claims.json` | `3,695 B` | `e87bb1e869228f9fc87ac7b5e3f239d1d7250a50aa4fdf0f2b5eeed8ccea23e3` | `malleablePushes: []`, `zeroKnowledge: "yes"` |
| `score.json` | `41,915 B` | `51219acf5ef7fe48b0892a8b6826b2eebc38e708991cff080ca1b98a5972a165` | `libauth 3.1.0-next.8 + patch bb4b230b6352fc93` |
| `stark/calc/whir_bits.py` (`0.4.0-draft`) | — | `5682fbd3ebaf5645486ed0dcf116f94dcc133e65fc3db43cc7eb79ee87003912` | Pin this in `R1` & `R5` frontmatter |
| `vectorManifest` (`general-program/G1`) | — | `f32c4c5039c4e6bebd4bc0136dc63685e9b7b755f3ce33005bd17ba23487cbc8` | `24` public + `16` fresh (`seed: 2675e443...`) |

---

## 2. Universal `G1` Zero-Hardcoded-Program Invariant

Per `stark/statements/general-program/SPEC.md` §2, a `general-program/G1` verifier MUST execute byte-identical on-chain scripts across every program without embedding program bytecode or `PROG_HASH` constants.

- **Dynamic ROM binding on Input 0 (`HEAD`) & Input 1 (`CODE`):**
  1. Input 0 pushes `PUB96` (`96 B` = `PROG_HASH[32] || STATE_IN[32] || STATE_OUT[32]`) and `PROG320` (`320 B` = `PROG_CTL[64] || PROG_IMM[256]`), enforces `|PUB96| == 96`, `|PROG320| == 320`, `SHA256(PROG320) == PROG_HASH`, strict `< p` canonical checks on all 32 `PROG_IMM` words, `STATE_IN[0..4]`, and `STATE_OUT[0..4]`, and absorbs `PUB96 || CTX` into the domain-separated transcript (`minivm-d13-v02`).
  2. Input 1 reads `PROG320` directly from Input 0 via `OP_INPUTBYTECODE` and computes `progCtlV = ∑_{k=0}^{31} eq5(pc0..pc4, k) · PROG_CTL[k]` and `progImmV = ∑_{k=0}^{31} eq5(pc0..pc4, k) · PROG_IMM[k]` inside `EVAL_AIR`, enforcing all 62 MiniVM constraints (13 valid opcodes `0..12`, forbidden opcodes `13..15`, register muxing, `SHR2` 2-bit range decomposition, `MIX` $x^7$ sponge round, `HALT` freezing, initial/final boundary states).
- **Verified zero hardcoded program bytes in `code/R.hex` and `code/blob1.hex`:**

| `G1` Program | Instrs | Private Witness | `PROG_HASH` (`SHA-256(PROG320)`) | Found in `R.hex` / `blob1.hex`? |
|---|--:|---|---|---|
| `rollup_transfer` | `32` | `[amt1, amt2]` | `f070aa09156bc7fdbe59aaa585a1cae6757fdbfa9cd317f7590f25ebfc33bd6b` | **No (0 matches)** |
| `fibonacci_loop` | `12` | `[]` | `631de153c050c1dbac03f6b90bd4caf20e12655ed7ea6b068cf8b40f11aa0022` | **No (0 matches)** |
| `hash_preimage_chain` | `14` | `[secret0, secret1]` | `dfd8c2c1c24877bcadbd7e9272eab3c7b3f483ce847327273e94dac863358760` | **No (0 matches)** |
| `escrow_settle` | `23` | `[bid]` | `96fe24d8e207aa1c4f6295981fed53766a75d512d016321d3c8de465ee50c977` | **No (0 matches)** |

---

## 3. Scoped `R1`–`R6` Audit Checklist & Formal-Verification Boundary

> **100.0% Lean 4 Deployed-Bytecode Certification (`formal/gate/CheckMiniVmV2.lean`) + Layer 3 `AIR ⇒ G1` Formal Bridge (`formal/air/Air/MiniVmG1.lean`):** `./formal/gate/verify-lean-gate.sh` exits **`0`** with **zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero warnings** across all `105` `.lean` files (`1,154` total `#print axioms` checks across the gate, including **`103`** in `CheckMiniVmV2.lean`, **`596`** in `formal/cashvm/`, and **`99`** in `formal/air/`). On shipped `minivm-v2`, **`100.0%` of deployed bytecode (`8,904 / 8,904 B`: `70 B` `R.hex` 4-input covenant pinning + `8,834 B` `blob1.hex` installer, dispatch, and all `83 / 83` `OP_DEFINE` functions including `EVAL_AIR`, `EVAL_W0`, `ROLE_HEAD`, `ROLE_CODE`, `ROLE_T0`)** is directly certified against exact disk SHA-256 hashes, with **`235 / 235` bit-exact parity** between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`.
>
> **CONSTRUCTIVE LAYER 3 SOUNDNESS FINDING (`formal/air/Air/MiniVmG1.lean`):** Formalizing `AIR ⇒ G1` in Lean 4 **proved a real under-constrained edge case in `SHR2` (`op = 11`)**:
> 1. **Exact gap:** Constraints C5/C6 enforce only `valSrc - 4*res ∈ {0, 1, 2, 3} (mod P)` without range-checking `res`. Even `4*res < P` is insufficient because `P = 4*Q + 1` (`Q = (P - 1)/4 = 2^62 - 2^30 = 4611686017353646080`) wraps at `4*Q + 1 = P ≡ 0 (mod P)`. The exact necessary-and-sufficient bound is `4*res + 3 < P` (`res < Q`, theorem `shr2_exact_of_no_wrap`).
> 2. **Constructive counterexample (`shr2_wraparound_counterexample`):** On a valid `G1` program (`0: SHR2 r0, r1; 1..31: HALT`), Lean 4 constructs an explicit `64×32` trace satisfying **all 62 constraints on all 64 rows** with `stateIn = [0,0,0,0]` and forged `stateOut = [4611686017353646080, 0, 0, 0]`, proving `¬ ∃ wits, G1Run ...` under normative `SPEC.md` §3.
> 3. **All 4 shipped `G1` benchmark programs remain 100% provably safe:** `fibonacci_loop` and `hash_preimage_chain` contain no `SHR2` (`air_satisfies_implies_g1_valid_of_no_shr2`); `rollup_transfer` (`k = 5, 4`) and `escrow_settle` (`k = 5`) only use `SHR2` inside `k`-step chains ending in `ASSERT_Z` (`x_k = 0`), where `shr2_chain_to_zero_no_wraparound` proves that for ANY `k ≤ 31` (`4^31 = 2^62 < P`), backwards induction from `x_k = 0` rules out wrap-around at every step and enforces exact floor division `x_{i+1} = ⌊x_i / 4⌋` and `x_0 < 4^k`.
> 4. **All other 12 opcodes & control flow** (`HALT, ADD, SUB, MUL, ADDI, MOV, MOVI, EQZ, JNZ, WIT, ASSERT_Z, MIX`, `JNZ` target bounds, `HALT` freezing, `clk`, `STATE_IN`/`STATE_OUT`, `EVAL_SHIFT_T`) are **100% sound and complete** (`air_satisfies_implies_g1_air_run`, `g1_exec_satisfies_air`). For unrestricted universal `G1` promotion, a follow-up `minivm-v3` should either add a `res < Q` range check on `SHR2` or document/constrain `SHR2` to `ASSERT_Z`-terminated range-check chains.

| Task | Already Automated / Shared Baseline | Exact Remaining Independent Human-Audit Surface |
|---|---|---|
| **R1: Protocol Soundness & Calculator** | Shares exact `PROD_LB12_Q17` WHIR geometry with `whir-m1-d13-v2` (same binding `r0_query = 129.00`, `r0_fold_pg = 129.08` std / `128.26` cons). | 1. Independently audit `stark/calc/whir_bits.py` (`0.4.0-draft`) against `[BCIKS20]` Thm 7.4 and `[ACFY25]` Thm 4.8/5.1/5.6, including `minivm-v2`'s `outerAir` (`constraints = 62`, `maxDegree = 8` → deg-9 zerocheck `outer_zerocheck_sc = 173.24` bits, `nextCols = 11`, `publicValues = 16`).<br>2. Review the `B1`–`B3` ZK simulator claim for hiding private `WIT` witness streams (`64` blinding rows on $x_6 = 1$, `3,880` fresh WHIR randomizers vs `1,088` opened Tree-0 cells). |
| **R2: Owner Table, Deployed Bytecode & AIR⇒G1** | `27,001/27,001` automated tampers rejected; **100.0% bytecode certified (`8,904 B`, `83/83` fns)** in `formal/cashvm/`; **Layer 3 `AIR ⇒ G1` formalized (`Air/MiniVmG1.lean`)**, confirming 12/13 opcodes unconditionally sound, proving a constructive `SHR2` mod-$p$ wrap-around gap on arbitrary non-`ASSERT_Z`-terminated programs (`shr2_wraparound_counterexample`), and proving all 4 shipped `G1` benchmark programs immune (`shr2_chain_to_zero_no_wraparound`). | 1. Audit `LockedSpec.lean` and `MiniVmV2Spec.lean` against the intended WHIR + `G1` protocol.<br>2. Review the constructive `SHR2` finding in `formal/air/Air/MiniVmG1.lean` (decide whether `general-program/G1` promotion requires a `minivm-v3` range check on `SHR2` or narrowing `SPEC.md` §3 `SHR2` semantics).<br>3. Verify zero hardcoded program constants and WASI prover determinism (`prover/prover.wasm`). |
| **R3: Encoder Non-Verdict & Defect Coverage** | `12/12` consistent-transcript defective proofs (`6` kinds × `public/00`, `fresh/000`) rejected by Input 0 (`HEAD`). | 1. Line-by-line review of `encode.mjs` (`546` lines) confirming **zero verdict logic** (`PROG_HASH` equality, PoW thresholds, and `AUX48` verification are all enforced strictly on-chain).<br>2. Audit `prover/prover.wasm` `defects` generator and check defect coverage across Inputs 1–3. |
| **R4: Worst-Case Size, Op-Cost & Tx Complexity** | Exact 40-run empirical bounds from `score.json` + concrete `libauth`-verified all-odd-sibling $s_{\max}$ Merkle proof + HEAD CTX output curve (§5 below). | 1. Independently verify `MERKLE_PRUNED` $s_{\max}$ (`142` / `128`), active `PAD_0`/`PAD_1` constant-size guarantee, and `SQZ_EF` retry headroom.<br>2. Add `general-program/statements.json` + 4-input `minivm-v2` support to `tools/stark-opcost-bounds.mjs` (or run an independent symbolic interval bound) to confirm worst-case BigInt byte widths across all 4 inputs. |
| **R5: Parameter/PoW Non-Amortization & Calculator Cross-Check** | `whir_bits.py --system` reproduces `score.json` (`129.00` std / `128.26` cons); `fold0 = 27`, `query0 = 28` ($\le 28$-bit cap). | 1. Cross-check `whir_bits.py` round terms independently.<br>2. Confirm deployed `blob1.hex` parameters and `minivm-d13-v02` domain header match `claims.json`, and audit PoW non-amortization (tag `0x03`, full prior transcript state). |
| **R6: Independent BCHN Replay & 100-Statement Promotion** | `node-check.json` records `40/40` policy + block connect and `85/85` tampers refused on BCHN `v29.1.0-b31ed10b4` (`9.61 ms` median). | 1. Independent node operator replays `pnpm stark:score` and `pnpm stark:node-check` on stock BCHN `v29.1.0`.<br>2. Maintainer runs post-commit mainnet-block-hash **100-statement promotion set** across all 4 `G1` programs + WASI determinism check. |

---

## 4. `R2` Focus: 4-Input Check Ownership & Largest `OP_DEFINE` Functions (`83` Total)

### 4-Input Check Ownership Summary

| In | Role | Unlock B | Stack (`DEPTH` checked) | Checks Owned |
|--:|---|--:|---|---|
| **0** | `HEAD` | `7,905` | `[PUB96(96), PROG320(320), PHEAD(6616), SHARED(862)]` (depth 4) | Exact sizes of `PUB96`/`PROG320`/`PHEAD`; `SHA256(PROG320) == PROG_HASH`; `< p` checks on `PROG_IMM[0..32]`, `STATE_IN[0..4]`, `STATE_OUT[0..4]`; `CTX` output introspection; domain-separated FS transcript (`minivm-d13-v02`); all 7 PoWs (`6×27b` + `28b`); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)` (384 `a_final` lanes `< p`); `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=17)`; terminal equation combining `AUX48` |
| **1** | `CODE` | `8,886` | `[blob1(8834), AUX48(48)]` (depth 2) | Carries `SHA256`-pinned `blob1`; verifies `AUX48 = AIR_V || W0_V` via packed-`ACC_STEP` `EVAL_AIR` (all 62 MiniVM constraints over dynamic `PROG320`, `STATE_IN`, `STATE_OUT`) and `EVAL_W0` ($M_0 = 13$ weight + spread Libra masks for `NEXT_COLS = 0..10`) |
| **2** | `TREE-0p0` | `9,561` | `[L0(4752), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (4800 - |S0|) NUM2BIN`; Post-Order DFS `MERKLE_PRUNED` ($H=19$) vs `rt0`; base-field `k0=6` fold (`< p` checked) vs unrolled `GH=16` `FINAL_EVAL(a_final, u)` for queries `0..9` |
| **3** | `TREE-0p1` | `8,585` | `[L1(4224), S1, PAD1]` (depth 3) | Checked zero-pad `PAD1 == 0 (4352 - |S1|) NUM2BIN`; same Merkle + fold + `FINAL_EVAL` checks for queries `9..u0` (8 queries) |

### Largest 12 `OP_DEFINE` Functions in `code/blob1.hex` (`8,834 B` = `8,483 B` Across `83` Bodies + `351 B` Wrapper/Dispatch)

| Rank | `fnId` (`hex`) | Byte Size | Primary Role |
|--:|--:|--:|---|
| 1 | `80` (`0x50`) | `1,376 B` | `EVAL_AIR` (62 MiniVM constraints, dynamic `PROG320` ROM lookup, factored Horner blocks) |
| 2 | `75` (`0x4b`) | `981 B` | WHIR outer transcript & sumcheck orchestrator |
| 3 | `81` (`0x51`) | `906 B` | WHIR round / final orchestrator |
| 4 | `60` (`0x3c`) | `597 B` | `ROLE_HEAD` (Input 0 top-level role + `CTX` loop + `PROG320` hash check) |
| 5 | `73` (`0x49`) | `372 B` | `EVAL_W0` / Libra mask weight evaluator |
| 6 | `72` (`0x48`) | `345 B` | `EVAL_W0` / weight helper |
| 7 | `70` (`0x46`) | `311 B` | `MERKLE_PRUNED` (Post-Order DFS pruned verifier) |
| 8 | `62` (`0x3e`) | `298 B` | `ROLE_T0` (Inputs 2 & 3 shard role + dual-shard checked zero-pad) |
| 9 | `10` (`0x0a`) | `191 B` | `QUAD_STEP` (negated-butterfly 2-level base fold) |
| 10 | `79` (`0x4f`) | `175 B` | Unrolled `GH=16` `FINAL_EVAL` / query helper |
| 11 | `78` (`0x4e`) | `171 B` | Query / fold helper |
| 12 | `61` (`0x3d`) | `162 B` | `ROLE_CODE` (Input 1 top-level role reading `PUB96`/`PROG320` from Input 0) |

*(Remaining `71` small arithmetic/primitive/helper `OP_DEFINE` bodies total `2,599 B`.)*

---

## 5. `R4` Pre-Audit: Op-Cost, Worst-Case Odd-Sibling Merkle & HEAD CTX Bounds

> **Tooling note on `tools/stark-opcost-bounds.mjs`:** `tools/stark-opcost-bounds.mjs` currently hardcodes `stark/statements/private-spend/statements.json` in `loadVectors()` and does not yet support `general-program/G1` submissions (`No cached open-system proofs matched statements`). The exact measured 40-run statistics below come directly from `minivm-v2/score.json` and `node-check.json`, supplemented by direct patched `@bitauth/libauth` (`3.1.0-next.8 + patch bb4b230b6352fc93`) evaluations of `public/00` (5-component decomposition), concrete worst-case all-odd-sibling $s_{\max}$ Merkle transactions, and HEAD CTX output-complexity ceilings.

### 5.1 Per-Input 40-Run Measured Bounds & `public/00` 5-Component Decomposition (`OP_DEFINE = 17,317 B`)

| In | Role | Unlock B | Budget | Meas Min | Meas Mean | Meas Max | Spread | Meas Max % | Min Headroom | Hash Iters (Max / Lim) | `public/00` (`base + hash + arith + push`) |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|
| **0** | `HEAD` | `7,905` | `6,356,800` | `5,990,837` | `5,997,265` | `6,001,993` | `11,156` | `94.42%` | `354,807` | `343 / 3,973` (`8.63%`) | `4,109,300 + 65,472 + 719,121 + 1,099,073` |
| **1** | `CODE` | `8,886` | `7,141,600` | `6,961,451` | `6,968,058` | `6,974,004` | `12,553` | `97.65%` | `167,596` | `139 / 4,463` (`3.11%`) | `4,865,400 + 26,688 + 1,035,334 + 1,044,981` |
| **2** | `TREE-0p0 (9q)` | `9,561` | `7,681,600` | `7,405,238` | `7,458,059` | `7,485,923` | `80,685` | `97.45%` | `195,677` | `510 / 4,801` (`10.62%`) | `4,886,500 + 94,464 + 1,414,095 + 1,053,189` |
| **3** | `TREE-0p1 (8q)` | `8,585` | `6,900,800` | `6,689,992` | `6,727,469` | `6,748,673` | `58,681` | `97.80%` | `152,127` | `477 / 4,313` (`11.06%`) | `4,427,200 + 87,744 + 1,256,596 + 943,792` |

*Note: On `node-check.json`, one token-twin run reaches `98.04%` on Input 3. `OP_DEFINE` body-byte charges (`17,317 B`) are included inside `stackPushedBytes` (`push`).*

### 5.2 Exact Worst-Case All-Odd-Sibling `MERKLE_PRUNED` Proof ($H = 19$) & Active `PAD_0`/`PAD_1`

Using the exact pruned sibling ceiling $s_{\max}(k, 19) = 2 - k + \sum_{\ell=1}^{18} \min(k, 2^\ell)$ (`142` for `k=9`, `128` for `k=8`) and `PAD_TARGETS = [4800, 4352]` (`|PAD_0| ∈ [256, 4800]` B, `|PAD_1| ∈ [256, 4352]` B, constant 3-byte `OP_PUSHDATA2` headers, `0 B` malleability), concrete all-odd-sibling maximally spread worst-case Merkle transactions verified with patched `libauth` (`stateSuccess === true`) yield:

| In | Role | $k$ | $s_{\max}$ | Max Sib B | Min `PAD_i` B | Unlock B | Concrete Worst-Merkle Op-Cost | Worst % | Headroom | Max Hash Iters |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| **2** | `TREE-0p0 (9q)` | `9` | `142` | `4,544` | `256` | `9,561` | **`7,499,755`** | **`97.63%`** | `181,845` | `520 / 4,801` (`10.83%`) |
| **3** | `TREE-0p1 (8q)` | `8` | `128` | `4,096` | `256` | `8,585` | **`6,761,463`** | **`97.98%`** | `139,337` | `481 / 4,313` (`11.15%`) |

- **`SQZ_EF` retries on `IN 0` (`HEAD`):** `IN 0` has **`358,433`** headroom (profile 0) because `PUB96 + PROG320` expands its unlocking budget to `6,356,800`, absorbing `> 100` retries ($\Pr < 10^{-900}$).

### 5.3 HEAD CTX Output-Complexity Trade-Off (`baseTxNoOutputs = 35,119 B`, `headBudget = 6,356,800`)

Measured against `HEAD` profile-0 max (`5,998,367`, headroom `358,433`) and with a conservative `+25,000` BigInt/retry slack margin (`headroom = 333,433`), worst-case 8-byte satoshi/token amounts:

| Output Type | Tx Out B | CTX Rec B | `n=1` CTX Op-Cost | `d(1→2)` | Max Outputs (Meas Op) | Max Outputs (`+25k` Margin) | Max (10 KB Stack) | Max (100 KB Tx) | Binding Limit |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| P2PKH (25 B lock) | `34` | `48` | `8,575` | `+4,838` | **`51`** | **`48`** | `208` | `1,908` | HEAD op-cost |
| P2SH32 (35 B lock) | `44` | `58` | `8,807` | `+4,898` | **`48`** | **`45`** | `172` | `1,474` | HEAD op-cost |
| CashToken FT-only (32 B cat + max amt) | `77` | `80` | `9,000` | `+5,135` | **`43`** | **`41`** | `124` | `842` | HEAD op-cost |
| CashToken NFT(8 B)+FT (bench profile 3) | `86` | `88` | `9,049` | `+5,200` | **`41`** | **`39`** | `113` | `754` | HEAD op-cost |
| CashToken NFT(40 B, mut)+FT | `118` | `121` | `9,440` | `+5,465` | **`37`** | **`35`** | `82` | `549` | HEAD op-cost |
| CashToken NFT(128 B max, mut)+FT | `206` | `209` | `10,161` | `+6,554` | **`29`** | **`28`** | `47` | `314` | HEAD op-cost |
| OP_RETURN (34 B / 32 B payload) | `43` | `57` | `8,795` | `+4,692` | **`48`** | **`46`** | `175` | `1,508` | HEAD op-cost |
| OP_RETURN (80 B / 77 B payload) | `89` | `103` | `8,979` | `+5,352` | **`39`** | **`38`** | `97` | `728` | HEAD op-cost |
| OP_RETURN (223 B max standard) | `232` | `246` | `10,128` | `+6,403` | **`28`** | **`27`** | `40` | `279` | HEAD op-cost |

---

## 6. `R3` & `R5` Reference Tables

### `R3` Defective-Proof Coverage (`score.json` `gates.reject.defectiveProofInputs`, 12/12 Rejected)

| Defect Kind | Statements Tested | Expected Reject Reason | Rejecting Input(s) |
|---|---|---|---|
| `witness` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `pow-fold` | `public/00`, `fresh/000` | `WHIR R0 fold PoW 5` | `tx 0, input 0` |
| `pow-query` | `public/00`, `fresh/000` | `WHIR query PoW` | `tx 0, input 0` |
| `air` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `zc` | `public/00`, `fresh/000` | `outer zerocheck terminal check` | `tx 0, input 0` |
| `sh` | `public/00`, `fresh/000` | `outer shift sumcheck terminal check` | `tx 0, input 0` |

### `R5` `whir_bits.py` Round Terms (`whir_bits 0.4.0-draft`, `MiniVM-v2-M13-GL3-lb12-k6-q17`)

- **Standard Johnson (`multifoldConservative: false`, $\mu = [12]$):**
  `r0_query = 129.00` (binding), `r0_fold_pg = 129.08`, `outer_ali_batch = 170.48`, `outer_eval_batch = 171.02`, `outer_shift_beta = 173.09`, `outer_zerocheck_sc = 173.24`, `outer_zerocheck_tau = 173.60`, `outer_eta_batch = 173.83`, `outer_shift_sc = 175.41`, `r0_sumcheck = 175.41`, `final_sumcheck = 191.00`; `digest = 128.00` (`strictDigest = 127.21`); PoW sites: `fold0 = 27`, `query0 = 28` (both $\le 28$-bit cap).
- **Conservative Multifold (`multifoldConservative: true`, $63\times$ curve factor, $\mu = [7]$):**
  `r0_fold_pg = 128.26` (binding), `r0_query = 128.31`, $\lambda_{\text{IOP}} = 128.26$, $\lambda = 128.00$.

---

## 7. Five-Minute Verification Commands for External Reviewers

Run from the `zk-verifier-bench/` root:

```bash
# 1. Verify exact shipped file & raw bytecode SHA-256 hashes (~1 s)
sha256sum \
  stark/calc/whir_bits.py \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code/R.hex \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code/blob1.hex \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v2/prover/prover.wasm \
  stark/submission/general-program.open-system.bch-2026.128/minivm-v2/encode.mjs

node -e 'const fs=require("fs"),c=require("crypto"); for (const f of ["R.hex","blob1.hex"]) { const b=Buffer.from(fs.readFileSync("stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code/"+f,"utf8").trim(),"hex"); console.log(f, b.length+"B", c.createHash("sha256").update(b).digest("hex")); }'

# 2. Verify zero hardcoded G1 program hashes/prefixes in code/R.hex and code/blob1.hex (~1 s)
node -e 'const fs=require("fs"),c=require("crypto"); const g1=JSON.parse(fs.readFileSync("stark/statements/general-program/statements.json","utf8")); const code=fs.readFileSync("stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code/R.hex","utf8")+fs.readFileSync("stark/submission/general-program.open-system.bch-2026.128/minivm-v2/code/blob1.hex","utf8"); for (const p of g1.programs) { const h=c.createHash("sha256").update(Buffer.from(p.progBytesHex,"hex")).digest("hex"); console.log(p.name, "progHash="+h, "hardcoded="+(code.includes(h)||code.includes(p.progBytesHex.slice(0,32)))); }'

# 3. Reproduce whir_bits.py soundness (standard + conservative multifold) (~1 s)
python3 -c '
import json, subprocess, tempfile
c = json.load(open("stark/submission/general-program.open-system.bch-2026.128/minivm-v2/claims.json"))["openSystem"]
for cons in (False, True):
    inp = {"schema": "whir-calc-input-v1", "module": c["calculator"], **c["params"]}
    inp["whir"] = {**inp["whir"], "multifoldConservative": cons}
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(inp, f); f.flush()
        print(f"=== multifoldConservative={cons} ===")
        subprocess.run(["python3", "stark/calc/whir_bits.py", "--system", f.name, "--text"], check=True)
'

# 4. Replay full strict-sandbox scoring across all 4 G1 programs (40 honest runs + 27,001 tampers + 12 defects)
pnpm stark:score stark/submission/general-program.open-system.bch-2026.128/minivm-v2

# 5. Replay on unmodified stock BCHN v29.1.0 (regtest, upgrade12activationheight=0, acceptnonstdtxn=0)
pnpm stark:node-check stark/submission/general-program.open-system.bch-2026.128/minivm-v2
```
