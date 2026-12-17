# Pre-Audit Dossier (`R1`–`R6`): `whir-m1-d13-v2` (`35,925 B`, 4 Inputs)

> **STATUS: INTERNAL PRE-AUDIT DOSSIER (NOT INDEPENDENT)** per `stark/RULES.md` §8 and `stark/REVIEW.md`.
> Prepared for independent cryptographers, formal-methods reviewers, and Bitcoin Cash builders arriving from `bitcoincashresearch.org` to inspect, challenge, and claim `R1`–`R6` reviews on **`whir-m1-d13-v2`**.

---

## 1. Executive Snapshot & Exact Artifact Pinning

- **Entry:** `private-spend.open-system.bch-2026.128/whir-m1-d13-v2`
- **Score:** **`35,925 B`** (`public/03`, CashToken output profile; range `35,799–35,925 B` across all 40 runs; `sizeConstant: true`, `malleableBytes: 0`)
- **Transaction shape:** **1 tx, 4 inputs** (`0=HEAD`, `1=CODE`, `2=TREE-0p0` 9q, `3=TREE-0p1` 8q), bare **70 B P2S** locking script `R` on every input, single **9,528 B** `OP_DEFINE` code blob (`116` functions) on Input 1
- **Stock BCHN v29.1.0 (`v29.1.0-b31ed10b4`) verification:** **`9.12 ms` median**; **`40/40`** honest runs (`24` public + `16` fresh; `10` as token twins) accepted by relay policy (`testmempoolaccept`, `acceptnonstdtxn=0`) and block connect; **`80/80`** tampered transactions refused (`disagreements: []`)
- **Automated harness (`pnpm stark:score`, strict `bwrap+node-permission`):** **`25,758 / 25,758`** tamper cases rejected (`778` chain + `25,060` reject, including **`12 / 12`** consistent-transcript defective proofs); `worstInputOpCostPct = 98.25%` (`98.29%` on `node-check` token-twin run); `maxHashIterations = 515` (`11.13%` of BCH-2026 limit)
- **Calculated soundness (`whir_bits 0.4.0-draft`, experimental/unreviewed):** **$\lambda_{\text{IOP}} = 129.00$ bits** (standard Johnson, `r0_query` binding, $\mu = [12]$), **$\lambda = 128.00$ bits** (`strictDigest = 127.21` bits), **$\lambda_{\text{IOP}} = 128.26$ bits** even under conservative $63\times$ multifold (`r0_fold_pg` binding, $\mu = [7]$). Published theorems only (`[BCIKS20]` Thm 7.4 + `[ACFY25]` Thm 4.8/5.1/5.6); **zero dependency on `BATCHING-PROOF.md`**.
- **Lean 4 machine-checked baseline (`./formal/gate/verify-lean-gate.sh`):** **1,154 `#print axioms`-audited checks across 105 Lean files** (`61` soundness + `596` CashVM + `99` Layer 3 `AIR ⇒ G1/M1` + `398` immutable locked-spec gate checks), **0 `sorry`**, **0 `native_decide`**, **0 custom axioms**, **`235 / 235` bit-exact `libauth` parity**, **`116 / 116` functions (`100.0%`) and `9,598 / 9,598 B` (`100.0%` of shipped `R.hex` + `blob1.hex`) directly certified on shipped bytes (`0 B` uncertified)**, plus **100% sound & complete Layer 3 `AIR ⇒ M1` proof (`Air/PrivateSpendM1.lean`, zero under-constrained active cells across all `96 × 32 = 3,072` trace entries)**.

### Pinned Artifact Hashes (`harnessCommit: b51619d008afca4be0c211e2fca0a51e564cda82`)

| Artifact | Size | SHA-256 (exact pin) | Notes |
|---|---:|---|---|
| **`entrySha256`** (`score.json` & `node-check.json`) | — | `48f408be63a5e58b9b3727dfb2c9ebbe12385c3817be19d466ec49d0435f79c2` | Pin this in `R2`–`R6` frontmatter |
| `code/R.hex` (raw CashVM bytecode) | `70 B` | `0e96350e27e54fedb755847b0cb45d6b4d930266e57e52393eadaf20784a9119` | Hex file SHA-256: `2d39d90af373abdec7e029ca1a41c879b1f031a9710728a17977fcf1e09b9c7b` |
| `code/blob1.hex` (raw CashVM bytecode) | `9,528 B` | `157cdeae7401ce0dc93b9042dfa730b70b2dbeb06f2e19a780a847331f0e6f26` | Locked in `R.hex` & `CheckWhirD13V2.lean`; hex file SHA-256: `81d6c1176a043f8697632794c94992ee2bf34cbfe84bfda50df3cf118c1e9ef1` |
| `prover/prover.wasm` (WASI `+simd128`) | `766,728 B` | `c46c599b135283c16f72b30a094af1ec3358c43baec01c7bcc2ca8a9f2545bd4` | `prover/` tree hash in `score.json`: `f9d73d444f257fd760715733efb1a5a00da2d579938146953558ca7ebb92a003` |
| `encode.mjs` (529 lines) | `21,145 B` | `57c5c93ea984db5b8fab498e252c19873608986518232fda86c6d360dc881919` | Pure witness sharder; zero verdict logic |
| `plan.json` | `926 B` | `f7c4c2af9d41a66354ff8086620a4a66d142001364882ae0dcef73dcc9bc4e9b` | 4-input bare-P2S plan |
| `claims.json` | `3,452 B` | `b0544d6a852797fbc07bd77c55a2a79ac57adf243fc84b79fa835d23eaf89b9a` | `malleablePushes: []`, `zeroKnowledge: "yes"` |
| `score.json` | `41,587 B` | `65aec6a92bd98368ba6d764f3e59ae26f890236212c5690b1867b628d4fadd95` | `libauth 3.1.0-next.8 + patch bb4b230b6352fc93` |
| `stark/calc/whir_bits.py` (`0.4.0-draft`) | — | `5682fbd3ebaf5645486ed0dcf116f94dcc133e65fc3db43cc7eb79ee87003912` | Pin this in `R1` & `R5` frontmatter |
| `vectorManifest` (`private-spend/M1`) | — | `dc6a5d8046928a638126d6456f1a698bb65cf3750f7d46fac659dc2c01f7f05f` | `24` public + `16` fresh (`seed: 28e634d5...`) |

---

## 2. Already Machine-Checked Baseline (`./formal/gate/verify-lean-gate.sh`)

Before auditing bytecode line by line, run the single-command Lean 4 (`v4.20.0`) anti-gaming gate from the `zk-verifier-bench/` root:

```bash
bash formal/gate/verify-lean-gate.sh
```

The gate enforces four zero-tolerance checks:
1. **Banned-token & disk-byte integrity check:** Scans every `.lean` file in `formal/{soundness,cashvm,gate}` (after comment stripping) for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`, and `@[extern]`, and checks that `whir-m1-d13-v2/code/R.hex` (`70 B`) and `code/blob1.hex` (`9,528 B`, SHA-256 `157cdeae...`) match the locked constants on disk.
2. **Clean kernel build:** `lake build` across `formal/soundness`, `formal/cashvm`, and `formal/gate`.
3. **Strict `#print axioms` audit across 293 theorems** (asserting ONLY subsets of `{propext, Classical.choice, Quot.sound}`):
   - **`formal/soundness` (61 theorems):** Exact rational (`PosRat`, zero `Float`) soundness and `B1`–`B3` ZK proofs in `VerifierSoundness/WhirM1D13.lean` for `PROD_LB12_Q17` (`prod_q17_every_round_ge_128`, `prod_q17_std_union11_clears_128`, `prod_q17_std_union_opt_clears_128` at $\mu = 7$ clearing `128.17` bits across full per-step multiplicities, `prod_q17_cons_every_round_ge_128` at `128.25+` bits under $63\times$ multifold, `whir_m1_d13_v2_claims_exact`, `whir_m1_d13_v2_soundness_and_zk`, `whir_m1_d13_v2_published_rbr_full_multistep`).
   - **`formal/cashvm` (220 theorems):** Direct bytecode certification on **100.0% of the exact shipped bytes** of `whir-m1-d13-v2`:
     - `code/R.hex` (`70 B`, **100%**): `whirD13v2_R_e2e_pinning` (4-input covenant & `SHA256(blob1)` lock), `whirD13v2_R_e2e_dispatch`.
     - `code/blob1.hex` table wrapper + 4-input dispatch tail (`484 B`, **100%**): `whirD13v2_blob1_install_table`, `whirD13v2_blob1_dispatch`.
     - **All `116 / 116` complete `OP_DEFINE` functions (`9,044 / 9,044 B`, 100%):** Base/transcript/PoW (`WhirD13V2CertBase.lean`), Goldilocks/$\mathbb{F}_{p^3}$ arithmetic (`WhirD13V2CertArith.lean`), Kronecker/Poseidon2/Lagrange/cross-input (`WhirD13V2CertKron.lean`), Poseidon2/POW5/SQZ/Horner/PK24 (`WhirD13V2CertKernels.lean`), and all 20 top-level orchestrators (`WhirD13V2Cert{Small,EqMle,FinalEval,Fold,MleSqz,W0,WhirCore,Air,RoleT0,RoleCode,RoleHead}.lean`, including `EVAL_AIR_3PH`, `MERKLE_PRUNED`, `FOLD_T0_BASE_K6`, `ROLE_HEAD`, `ROLE_CODE`, and `ROLE_T0`), bundled by `whirD13v2_full_116_certification`.
     - **Honest total:** **`9,598 / 9,598 B` (`100.0%` of combined shipped bytecode)** directly kernel-certified (`0 B` uncertified), plus `235/235` bit-exact `libauth` differential testing.
   - **`formal/gate` (12 immutable locked-spec comparator theorems):** `CheckWhirD13V2.lean` instantiates `LockedSpec.VerifierCertificate` (requiring all 4 transaction input roles `ROLE_HEAD`, `ROLE_CODE`, `ROLE_T0` plus `EVAL_AIR`, `MERKLE_PRUNED`, `FOLD_T0_BASE_K6`) + `LockedSpec.SoundnessCertificate` without `LockedSpec.lean` importing any `WhirD13V2*` module.
4. **Differential execution (`node formal/cashvm/test/diff-libauth.mjs`):** **`235 / 235` bit-exact matches** between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`, including all 4 production inputs of `whir-m1-d13-v2` (`public/00`) plus 7 adversarial rejection cases (tampered `R`, tampered `blob1`, 3-input count forgery, bad zero-pad malleability on both shards, non-canonical `EF3` limb, wrong output hash).

---

## 3. Scoped `R1`–`R6` Audit Checklist (Machine-Checked vs. Remaining Human-Audit Surface)

| Task | Already Machine-Checked / Automated | Exact Remaining Independent Human-Audit Surface |
|---|---|---|
| **R1: Protocol Soundness & Calculator** | Exact rational arithmetic for `PROD_LB12_Q17` (`WhirM1D13.lean`: per-round $\ge 129.00$, 11-round union $\ge 128.03$, full multi-step $\mu=7$ union $\ge 128.17$, conservative $63\times$ per-round $\ge 128.25$, `B1`–`B3` rank/budget arithmetic). | 1. Independently verify `stark/calc/whir_bits.py` (`0.4.0-draft`) Johnson list-size union bounds, binary-fold induction vs `multifoldConservative`, and `PublishedWhir1RoundHypotheses` in `formal/soundness/VerifierSoundness/WhirM1D13.lean` (lines 250–279) against `[BCIKS20]` Thm 7.4, `[ACFY25]` Thm 4.8/5.1/5.6, Schwartz-Zippel, Lund et al., and `[BGKTTZ]` Cor. 5.<br>2. Formally review the `B1`–`B3` zero-knowledge simulator argument (currently marked `"formal simulator review pending"`). |
| **R2: Owner Table, Deployed Bytecode & AIR⇒M1** | **100.0% of shipped bytecode (`9,598 / 9,598 B`)**: `R.hex` (`70 B`), `blob1.hex` table/dispatch (`484 B`), and all `116/116` `OP_DEFINE` bodies (`9,044 B`) directly certified in Lean 4; **`235/235` `libauth` parity**; **Layer 3 `AIR ⇒ M1` formally proved (`formal/air/Air/PrivateSpendM1.lean`)**: 100% sound (`air_satisfies_implies_m1_valid`), 100% complete (`m1_witness_satisfies_air`), Plonky3 `P(0..7)` kernel-verified (`poseidon2_plonky3_test_vector`), and **zero under-constrained active cells** (`whir_m1_trace_uniquely_determined`, all `96 × 32 = 3,072` entries uniquely determined). | 1. Audit the **Lean 4 semantic specifications** (`WhirD13V2Spec.lean`, `LockedSpec.lean`, and `Air/PrivateSpendM1.lean`) to confirm the proved specs match the intended WHIR + M1 protocol (30-level Merkle path + nullifier derivation, no missing checks in the spec itself).<br>2. Verify cross-input offset alignment (`SHARED[0..776]`, `AUX48`, `PHEAD[3224..6296)` `a_final`) and WASI prover determinism (`prover/prover.wasm`). |
| **R3: Encoder Non-Verdict & Defect Coverage** | `score.json` runs `12` consistent-transcript defective proofs (`6` kinds × `public/00`, `fresh/000`), all rejected by Input 0 (`HEAD`); `25,758/25,758` tampers rejected. | 1. Line-by-line review of `encode.mjs` (`529` lines) confirming **zero verdict logic** (notice `Transcript.advancePow` never checks PoW thresholds, `shardPrunedMultiproofSafe` never throws, and `evalAirCompactJS`/`evalW0CompactJS` compute deterministic `AUX48` hints verified on-chain by Input 1).<br>2. Audit `prover/prover.wasm` `defects` generator and check whether an independent defect targeting Input 1 (`CODE`) or Inputs 2–3 (`TREE-0p0`/`TREE-0p1` leaf/fold/Merkle) should also be verified against the owner table. |
| **R4: Worst-Case Size, Op-Cost & Tx Complexity** | Exact 40-run empirical bounds + concrete `libauth`-verified all-odd-sibling Merkle proof ($s_{\max} = 142$ on `IN 2`, $s_{\max} = 128$ on `IN 3`, both `< 98.3%`) + HEAD CTX output curve (§5 below). | 1. Independently verify the `MERKLE_PRUNED` $s_{\max}$ derivation, active `PAD_0`/`PAD_1` constant-size guarantee (`[256, 4800]` B / `[256, 4352]` B), and `SQZ_EF` rejection-sampling retry headroom.<br>2. Extend symbolic interval/max-byte-width abstract interpretation in `tools/stark-opcost-bounds.mjs` from 6-input `whir-m1-v2` to 4-input `whir-m1-d13-v2` (see §5 tool status note) to add analytical BigInt-width slack above concrete worst-case runs. |
| **R5: Parameter/PoW Non-Amortization & Calculator Cross-Check** | `whir_bits.py --system` reproduces `score.json` (`129.00` std / `128.26` cons); `CHK_POW` (`fn 92`) bidirectional `iff` certified in Lean 4. | 1. Independently cross-check `whir_bits.py` round terms against a standalone script or `ethereum/soundcalc`.<br>2. Verify every parameter in `claims.json` matches `code/blob1.hex` (`M0=13, LB0=12, K0=6, Q0=17, foldPow=27, queryPow=28, domainHeader="whir-m1-d13-v2..."`) and audit the PoW non-amortization argument (tag `0x03`, full prior transcript state, checked at R0 folds `0..5` and pre-query). |
| **R6: Independent BCHN Replay & 100-Statement Promotion** | `node-check.json` records `40/40` policy + block connect and `80/80` tampers refused on BCHN `v29.1.0-b31ed10b4` (`9.12 ms` median). | 1. Independent node operator replays `pnpm stark:score` and `pnpm stark:node-check` on unmodified BCHN `v29.1.0`.<br>2. Maintainer selects a post-commit BCH mainnet block hash as `--salt` and runs the **100-statement promotion set** (including WASI prover determinism check). |

---

## 4. `R2` Focus: 4-Input Ownership & Top-Level Orchestrators (All 116 / 116 Certified in Lean 4)

### 4-Input Check Ownership Summary

| In | Role | Unlock B | Stack (`DEPTH` checked) | Checks Owned |
|--:|---|--:|---|---|
| **0** | `HEAD` | `7,541` | `[NF(32), PHEAD(6640), SHARED(862)]` (depth 3) | `NF < p`; `CTX` output introspection (Lean-certified loop); domain-separated FS transcript (`whir-m1-d13-v2`); all 7 PoWs (`6×27b` + `28b`, Lean-certified `CHK_POW`); 7-rd deg-8 Zerocheck & 7-rd deg-2 Shift SC; 6-rd R0 SC & 7-rd Final SC; `EVAL_FINAL_MLE(128)` (384 `a_final` lanes `< p`); `SHARED[0..776]` prefix + `SQZ_Q_VERIFY(Q0=17)`; terminal equation reading `AUX48` from Input 1 |
| **1** | `CODE` | `9,580` | `[blob1(9528), AUX48(48)]` (depth 2) | Carries `SHA256`-pinned `blob1`; verifies `AUX48 = AIR_V || W0_V` via 32-S-box `EVAL_AIR_3PH` (`109` constraints against `ROOT_T0` & `NF`) and `EVAL_W0` ($M_0 = 13$ weight + spread Libra masks) |
| **2** | `TREE-0p0` | `9,561` | `[L0(4752), S0, PAD0]` (depth 3) | Checked zero-pad `PAD0 == 0 (4800 - |S0|) NUM2BIN` (Lean-certified `iff`); Post-Order DFS `MERKLE_PRUNED` ($H=19$) vs `rt0` (climb loop Lean-certified); base-field `k0=6` fold (`< p` checked) vs `FINAL_EVAL(a_final, u)` for queries `0..9` |
| **3** | `TREE-0p1` | `8,585` | `[L1(4224), S1, PAD1]` (depth 3) | Checked zero-pad `PAD1 == 0 (4352 - |S1|) NUM2BIN` (Lean-certified `iff`); same Merkle + fold + `FINAL_EVAL` checks for queries `9..u0` (8 queries) |

### Top 20 Orchestrator Bodies in `code/blob1.hex` (Now 100.0% Certified in Lean 4)

All `116 / 116` `OP_DEFINE` bodies (`9,044 B`), the `484 B` table/dispatch wrapper, and `70 B` `R.hex` (**`9,598 / 9,598 B` = `100.0%`**) are now directly certified in Lean 4 (`formal/cashvm/README.md`). An independent `R2` reviewer should inspect the Lean semantic specifications in `WhirD13V2Spec.lean` & `LockedSpec.lean` against the protocol for these **20 top-level orchestrators (`6,719 B`)**:

| # | `fnId` | Name / Role | Gross B | Certified Sub-Slice (Lean 4) | Net Uncertified B |
|--:|--:|---|--:|---|--:|
| 1 | `113` | `EVAL_AIR_3PH` (32-S-box 3-phase M1 AIR, 109 constraints) | `1,750` | — | `1,750` |
| 2 | `104` | WHIR outer transcript / sumcheck orchestrator | `974` | — | `974` |
| 3 | `60` | `ROLE_HEAD` (Input 0 top-level role) | `600` | `[29..82)` (`53 B`, `CTX` loop) | `547` |
| 4 | `114` | WHIR round / final orchestrator | `570` | — | `570` |
| 5 | `102` | Full Poseidon2 permutation + round constants | `370` | — | `370` |
| 6 | `101` | `EVAL_W0` / Libra mask weight orchestrator | `345` | — | `345` |
| 7 | `99` | `MERKLE_PRUNED` (Post-Order DFS pruned verifier) | `311` | `[204..228)` (`24 B`, climb loop) | `287` |
| 8 | `62` | `ROLE_T0` (Inputs 2 & 3 top-level shard role) | `300` | `[0..23)` (`23 B`, dual-shard zero-pad `iff`) | `277` |
| 9 | `112` | Unrolled `GH=16` `FINAL_EVAL` / poly orchestrator | `251` | — | `251` |
| 10 | `9` | `QUAD_STEP` (negated-butterfly 2-level base fold) | `191` | — | `191` |
| 11 | `111` | Query / fold orchestrator helper | `175` | — | `175` |
| 12 | `105` | Sumcheck / eval helper orchestrator | `150` | — | `150` |
| 13 | `95` | `SC_DEG2` (degree-2 sumcheck step) | `143` | `[49..118)` (`69 B`, round algebra) | `74` |
| 14 | `61` | `ROLE_CODE` (Input 1 top-level role) | `135` | — | `135` |
| 15 | `10` | `FOLD_T0` (EF3 pairwise fold step) | `125` | — | `125` |
| 16 | `115` | Final MLE / transcript helper | `119` | — | `119` |
| 17 | `51` | AIR / linear helper | `88` | — | `88` |
| 18 | `103` | Query / table helper | `64` | — | `64` |
| 19 | `97` | `POW_TABLE_BUILD` (5-nibble exponent table builder) | `43` | — | `43` |
| 20 | `76` | `SC_DEG2` caller wrapper | `15` | — | `15` |
| | **Total** | **20 remaining orchestrators** | **`6,719`** | **`169 B` (4 sub-kernels)** | **`6,550`** |

---

## 5. `R4` Pre-Audit: Op-Cost, Worst-Case Odd-Sibling Merkle & HEAD CTX Bounds

> **Tooling note on `tools/stark-opcost-bounds.mjs`:** Running `pnpm stark:bounds stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2` completes Step 1 (empirical profiling across all 40 cached runs) and Step 2 concrete-mode `libauth` parity (**`0` op-cost diff across all 4 inputs**), then halts in the symbolic abstract interpreter (`Branch join stack depth mismatch: main 7 vs 10`) because `stark-opcost-bounds.mjs` currently gates `whirKeepRanges` and `allowSinglePassSymbolicUntil` strictly on `proofFormat === 'whir-m1-v2' && numInputs === 6`. The exact measured 40-run bounds, `public/00` 5-component decomposition, concrete `libauth`-verified all-odd-sibling $s_{\max}$ Merkle bounds, and HEAD CTX output-complexity ceilings below were evaluated directly against patched `@bitauth/libauth` (`3.1.0-next.8 + patch bb4b230b6352fc93`).

### 5.1 Per-Input 40-Run Measured Bounds & `public/00` 5-Component Decomposition (`OP_DEFINE = 18,572 B`)

| In | Role | Unlock B | Budget | Meas Min | Meas Mean | Meas Max | Spread | Meas Max % | Min Headroom | Hash Iters (Max / Lim) | `public/00` (`base + hash + arith + push`) |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|
| **0** | `HEAD` | `7,541` | `6,065,600` | `5,942,519` | `5,949,288` | `5,954,069` | `11,550` | `98.16%` | `111,531` | `347 / 3,791` (`9.15%`) | `4,051,600 + 66,240 + 723,871 + 1,104,310` |
| **1** | `CODE` | `9,580` | `7,696,800` | `7,515,876` | `7,520,520` | `7,524,981` | `9,105` | `97.77%` | `171,819` | `150 / 4,810` (`3.12%`) | `5,108,400 + 28,800 + 1,288,283 + 1,095,831` |
| **2** | `TREE-0p0 (9q)` | `9,561` | `7,681,600` | `7,427,594` | `7,474,096` | `7,500,401` | `72,807` | `97.64%` | `181,199` | `515 / 4,801` (`10.73%`) | `4,909,800 + 96,576 + 1,417,123 + 1,053,050` |
| **3** | `TREE-0p1 (8q)` | `8,585` | `6,900,800` | `6,704,613` | `6,744,275` | `6,780,309` | `75,696` | `98.25%` | `120,491` | `480 / 4,313` (`11.13%`) | `4,434,300 + 89,472 + 1,260,706 + 944,962` |

*Note: On `node-check.json`, `public/23` (token twin) reaches `98.29%` on Input 3. `OP_DEFINE` body-byte charges (`18,572 B` total across `blob1` + inner definitions) are included inside `stackPushedBytes` (`push`).*

### 5.2 Exact Worst-Case All-Odd-Sibling `MERKLE_PRUNED` Proof ($H = 19$) & Active `PAD_0`/`PAD_1`

For $k$ distinct leaves in a height-$H$ binary Merkle tree ($H = 19$), let $n_\ell \le \min(k, 2^\ell)$ be the number of active nodes at depth $\ell$ from the root ($n_0 = 1, n_H = k$). The exact pruned sibling count is:
$$s = 2 - k + \sum_{\ell=1}^{H-1} n_\ell \le 2 - k + \sum_{\ell=1}^{18} \min(k, 2^\ell) = s_{\max}(k, 19).$$
- **Input 2 ($k = 9, H = 19$):** $n_\ell = (2, 4, 8, 9, \dots, 9)$ ($15$ levels at $9$) $\implies s_{\max} = 2 - 9 + (2 + 4 + 8 + 15 \cdot 9) = \mathbf{142}$ siblings (`4,544 B`). With `PAD_TARGET_0 = 4,800 B`, `|PAD_0| ∈ [256, 4800]` B (strictly 3-byte `OP_PUSHDATA2` header).
- **Input 3 ($k = 8, H = 19$):** $n_\ell = (2, 4, 8, \dots, 8)$ ($16$ levels at $8$) $\implies s_{\max} = 2 - 8 + (2 + 4 + 16 \cdot 8) = \mathbf{128}$ siblings (`4,096 B`). With `PAD_TARGET_1 = 4,352 B`, `|PAD_1| ∈ [256, 4352]` B (strictly 3-byte `OP_PUSHDATA2` header).

Constructing maximally spread bit-reversed top prefixes with **all-1 low index bits** (forcing the `idx & 1 == 1` `OP_SWAP` climb branch on every step and non-zero nibbles in `POW5`) and solving each 64-element base leaf linearly to match `FINAL_EVAL(a_final, u)` yields concrete `libauth`-verified (`stateSuccess === true`) worst-case Merkle transactions:

| In | Role | $k$ | $s_{\max}$ | Max Sib B | Min `PAD_i` B | Unlock B | Concrete Worst-Merkle Op-Cost | Worst % | Headroom | Max Hash Iters |
|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| **2** | `TREE-0p0 (9q)` | `9` | `142` | `4,544` | `256` | `9,561` | **`7,516,037`** | **`97.84%`** | `165,563` | `531 / 4,801` (`11.06%`) |
| **3** | `TREE-0p1 (8q)` | `8` | `128` | `4,096` | `256` | `8,585` | **`6,777,414`** | **`98.21%`** | `123,386` | `492 / 4,313` (`11.41%`) |

- **Duplicate query draws ($u_0 < 17$):** Occurs with $\Pr \approx \binom{17}{2} / 2^{19} \approx 2.59 \times 10^{-4}$; drops a 528 B leaf from `IN 3` (`-422,400` budget) while saving an entire leaf fold, `FINAL_EVAL`, `POW5`, leaf hash, and Merkle climb (`~740,000+` op-cost), strictly *increasing* headroom.
- **`SQZ_EF` retries on `IN 0` (`HEAD`):** Per-squeeze retry probability is $1 - (p/2^{64})^3 \approx 6.98 \times 10^{-10}$; each retry costs `~3,550` op-cost, so `IN 0`'s `118,319` headroom (profile 0) absorbs `> 30` retries ($\Pr < 10^{-270}$).

### 5.3 HEAD CTX Output-Complexity Trade-Off (`baseTxNoOutputs = 35,449 B`, `headBudget = 6,065,600`)

Measured against `HEAD` profile-0 max (`5,947,281`, headroom `118,319`) and with a conservative `+25,000` BigInt/retry slack margin (`headroom = 93,319`), worst-case 8-byte satoshi/token amounts:

| Output Type | Tx Out B | CTX Rec B | `n=1` CTX Op-Cost | `d(1→2)` | Max Outputs (Meas Op) | Max Outputs (`+25k` Margin) | Max (10 KB Stack) | Max (100 KB Tx) | Binding Limit |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| P2PKH (25 B lock) | `34` | `48` | `8,575` | `+4,838` | **`21`** | **`17`** | `208` | `1,898` | HEAD op-cost |
| P2SH32 (35 B lock) | `44` | `58` | `8,807` | `+4,898` | **`20`** | **`17`** | `172` | `1,467` | HEAD op-cost |
| CashToken FT-only (32 B cat + max amt) | `77` | `80` | `9,000` | `+5,135` | **`19`** | **`15`** | `124` | `838` | HEAD op-cost |
| CashToken NFT(8 B)+FT (bench profile 3) | `86` | `88` | `9,049` | `+5,200` | **`18`** | **`15`** | `113` | `750` | HEAD op-cost |
| CashToken NFT(40 B, mut)+FT | `118` | `121` | `9,440` | `+5,465` | **`16`** | **`14`** | `82` | `547` | HEAD op-cost |
| CashToken NFT(128 B max, mut)+FT | `206` | `209` | `10,161` | `+6,554` | **`13`** | **`11`** | `47` | `313` | HEAD op-cost |
| OP_RETURN (34 B / 32 B payload) | `43` | `57` | `8,795` | `+4,692` | **`20`** | **`17`** | `175` | `1,501` | HEAD op-cost |
| OP_RETURN (80 B / 77 B payload) | `89` | `103` | `8,979` | `+5,352` | **`18`** | **`15`** | `97` | `725` | HEAD op-cost |
| OP_RETURN (223 B max standard) | `232` | `246` | `10,128` | `+6,403` | **`13`** | **`11`** | `40` | `278` | HEAD op-cost |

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

### `R5` `whir_bits.py` Round Terms (`whir_bits 0.4.0-draft`, `PROD_LB12_Q17`)

- **Standard Johnson (`multifoldConservative: false`, $\mu = [12]$):**
  `r0_query = 129.00` (binding), `r0_fold_pg = 129.08`, `outer_ali_batch = 169.66`, `outer_eval_batch = 170.98`, `outer_shift_beta = 172.95`, `outer_zerocheck_sc = 173.41`, `outer_zerocheck_tau = 173.60`, `outer_eta_batch = 173.83`, `outer_shift_sc = 175.41`, `r0_sumcheck = 175.41`, `final_sumcheck = 191.00`; `digest = 128.00` (`strictDigest = 127.21`); PoW sites: `fold0 = 27`, `query0 = 28` (both $\le 28$-bit cap).
- **Conservative Multifold (`multifoldConservative: true`, $63\times$ curve factor, $\mu = [7]$):**
  `r0_fold_pg = 128.26` (binding), `r0_query = 128.31`, $\lambda_{\text{IOP}} = 128.26$, $\lambda = 128.00$.

---

## 7. Five-Minute Verification Commands for External Reviewers

Run from the `zk-verifier-bench/` root:

```bash
# 1. Verify exact shipped file & raw bytecode SHA-256 hashes (~1 s)
sha256sum \
  stark/calc/whir_bits.py \
  stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/code/R.hex \
  stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/code/blob1.hex \
  stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/prover/prover.wasm \
  stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/encode.mjs

node -e 'const fs=require("fs"),c=require("crypto"); for (const f of ["R.hex","blob1.hex"]) { const b=Buffer.from(fs.readFileSync("stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/code/"+f,"utf8").trim(),"hex"); console.log(f, b.length+"B", c.createHash("sha256").update(b).digest("hex")); }'

# 2. Reproduce whir_bits.py soundness (standard + conservative multifold) (~1 s)
python3 -c '
import json, subprocess, tempfile
c = json.load(open("stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2/claims.json"))["openSystem"]
for cons in (False, True):
    inp = {"schema": "whir-calc-input-v1", "module": c["calculator"], **c["params"]}
    inp["whir"] = {**inp["whir"], "multifoldConservative": cons}
    with tempfile.NamedTemporaryFile("w", suffix=".json") as f:
        json.dump(inp, f); f.flush()
        print(f"=== multifoldConservative={cons} ===")
        subprocess.run(["python3", "stark/calc/whir_bits.py", "--system", f.name, "--text"], check=True)
'

# 3. Run the 1-command 293-theorem Lean 4 anti-gaming gate + 235/235 libauth parity (~1-2 min cached)
bash formal/gate/verify-lean-gate.sh

# 4. Replay full strict-sandbox scoring (40 honest runs + 25,758 tampers + 12 defective proofs)
pnpm stark:score stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2

# 5. Replay on unmodified stock BCHN v29.1.0 (regtest, upgrade12activationheight=0, acceptnonstdtxn=0)
pnpm stark:node-check stark/submission/private-spend.open-system.bch-2026.128/whir-m1-d13-v2
```
