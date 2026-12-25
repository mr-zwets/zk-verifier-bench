# `CashVM.lean` — Formal BCH 2026 Semantics & `whir-m1-d13` / `whir-m1-d13-v2` Bytecode Certification

Zero-external-dependency Lean 4 (`v4.20.0`) formalization of Bitcoin Cash 2026 (`BCH_2026_05`) CashVM semantics, differentially verified bit-for-bit against patched `@bitauth/libauth` (including all 5 full production inputs of `whir-m1-d13` and all 4 full production inputs of `whir-m1-d13-v2`), together with machine-checked soundness calibration theorems and **direct bytecode certification on the exact shipped bytes of both `whir-m1-d13` and `whir-m1-d13-v2`** (**0 `sorry`**, **0 custom axioms**, **0 `native_decide`**).

## Project Structure

| File | Description |
| :--- | :--- |
| `CashVM/ScriptNum.lean` | Exact BCH 2026 minimally-encoded signed-magnitude BigInt representation (`ByteArray` ↔ `Int`), `isMinimal`, `decodeScriptNum`, `encodeScriptNum`, `toBool`, `padScriptNum`, plus kernel-checked round-trip and minimality theorems. |
| `CashVM/Sha256.lean` | Pure-Lean FIPS 180-4 SHA-256 and double-SHA256 (`OP_SHA256`, `OP_HASH256`), verified against official NIST vectors via pure kernel reduction (`decide`). |
| `CashVM/Types.lean` | BCH transaction model (`Tx`, `TxInput`, `TxOutput`, CashTokens `TokenData`/`NftData`), `VmError`, `VmConfig`, and `LawfulBEq`/`DecidableEq ByteArray`. |
| `CashVM/Opcodes.lean` | Full BCH 2026 verifier opcode AST (pushes, stack/altstack, arithmetic, splice, bitwise, BCH 2026 shifts, control flow, `OP_BEGIN`/`OP_UNTIL`, `OP_DEFINE`/`OP_INVOKE`, crypto, native & token introspection) + lossless bytecode decoder/encoder. |
| `CashVM/Eval.lean` | Fuel-bounded BCH 2026 CashVM evaluator (`stepOne`, `stepActive`, `runLoop`, `evalOps`, `evalScript`, `evalInput` supporting P2S and P2SH32) and transaction-level acceptance predicate `AcceptsTx`. |
| `CashVM/Groth16Calibration.lean` | Machine-checked Groth16 & covenant soundness calibration theorems and historical bug counterexamples. |
| `CashVM/WhirLayer2.lean` | Reusable WHIR Layer 2 primitives (Goldilocks base/cubic arithmetic, signed-shift rotations, checked zero-pad malleability theorem, general N-input covenant pinning, Merkle & Fiat-Shamir canonicality). |
| `CashVM/Hoare.lean` | Compositional Hoare-logic / symbolic-execution engine over `CashVM.evalOps`: `RunsTo`, `FnSpec`, sequencing, stack framing, `OP_DEFINE` installation, compositional `OP_INVOKE` (`invoke_spec_fn`), `OP_BEGIN..OP_UNTIL` loop rules, and single-step lemmas for the full verifier ISA. |
| `CashVM/HoareStep.lean` | Continuation-passing `RunsTo` combinators (`rt_*`), additional single-step lemmas (`DIV`, `GT`, `LE`, `OR`, `XOR`), pure-kernel chunked bytecode decoding (`decode_of_chunks_eq`), and O(1)-depth chunk lookup helpers. |
| `CashVM/WhirD13Bytes.lean` .. `WhirD13Cert.lean` | Direct bytecode certification of shipped `whir-m1-d13` (70 B `R.hex` 100%, 9,877 B `blob1.hex` 41/90 full `OP_DEFINE`s + 4 sub-kernels + 100% install/dispatch). |
| `CashVM/WhirD13V2Bytes.lean` | Exact shipped bytes of `whir-m1-d13-v2/code/R.hex` (70 B) and `whir-m1-d13-v2/code/blob1.hex` (9,528 B), all 116 extracted `v2FnBody_0..115`, and pure-kernel proofs of `SHA256(whirD13v2_blob1) = whirD13v2_codeHash`, `decodeBytecode whirD13v2_R`, and `decodeBytecode whirD13v2_blob1`. |
| `CashVM/WhirD13V2Spec.lean` | Pure mathematical specifications for all `whir-m1-d13-v2` orchestrators (`mkPowTableSpec`, `expandEqSpec`, `evalMleEF3`, `scDeg2Run`, `scDeg8Spec`, `evalShiftTSpec`, `sqzQVerifySpec`, `merklePrunedSpec`, `evalW0Spec`). |
| `CashVM/WhirD13V2CertBase.lean` | Shipped `whir-m1-d13-v2` `R.hex` 4-input covenant pinning (`whirD13v2_R_e2e_pinning`), 116-function table installer (`whirD13v2_blob1_install_table`), 4-input dispatch (`whirD13v2_R_e2e_dispatch`), and 21 certified base `OP_DEFINE` functions (including `UNP_F` & `CHK_POW` bidirectional `iff`s). |
| `CashVM/WhirD13V2CertArith.lean` | 30 certified Goldilocks/Goldilocks³ arithmetic, unpacking/packing (`UNP_EF` bidirectional `iff`), and Kronecker-core `OP_DEFINE` functions of `whir-m1-d13-v2`. |
| `CashVM/WhirD13V2CertKron.lean` | 24 certified Kronecker, Poseidon2 S-box / `M4` / `M_E`, equality/column-weight, Lagrange linear, and cross-input `OP_DEFINE` functions of `whir-m1-d13-v2`. |
| `CashVM/WhirD13V2CertKernels.lean` | 21 certified high-level cryptographic, Poseidon2 internal matrix `M_I` (raw & canonical) + `M8`, degree-4 Lagrange block, `POW5`, Fiat-Shamir `SQZ_EF`, streaming `PK24` head/tail loops, Horner polynomial evaluation (`ACCUM_COL17_LOOP`), `EQ_FOLD_LOOP`, and sentinel altstack drain `OP_DEFINE` functions of `whir-m1-d13-v2`. |
| `CashVM/WhirD13V2CertSmall.lean` | 4 certified orchestrators: `fn 97` (`MK_POW`), `fn 103` (`PACK_FP`), `fn 95` (`SC_DEG2`), and `fn 76` (`SC_DEG2_WRAP`). |
| `CashVM/WhirD13V2CertEqMle.lean` | Certified `fn 51` (`EXPAND_EQ`, 4-bit equality table expansion). |
| `CashVM/WhirD13V2CertFinalEval.lean` | Certified `fn 104` (`FINAL_EVAL`, 128-point univariate polynomial evaluation with Kronecker batching). |
| `CashVM/WhirD13V2CertFold.lean` | 4 certified WHIR leaf folding orchestrators: `fn 10` (`PAIRK`), `fn 9` (`QUAD_STEP`), `fn 101` (`T0_FOLD4`), and `fn 102` (`FOLD_T0_BASE_K6`). |
| `CashVM/WhirD13V2CertMleSqz.lean` | 2 certified orchestrators: `fn 115` (`EVAL_FINAL_MLE`) and `fn 105` (`SQZ_Q_VERIFY`, deduplicated Fiat-Shamir query index verification). |
| `CashVM/WhirD13V2CertW0.lean` | Certified `fn 114` (`EVAL_W0`, WHIR `W0` combination weight evaluator). |
| `CashVM/WhirD13V2CertWhirCore.lean` | 3 certified WHIR core orchestrators: `fn 99` (`MERKLE_PRUNED`), `fn 111` (`SC_DEG8`), and `fn 112` (`EVAL_SHIFT_T`). |
| `CashVM/WhirD13V2CertAir.lean` | Certified `fn 113` (`EVAL_AIR`, full 109-constraint degree-7 3-phase Poseidon2 AIR evaluator, 1,750 B). |
| `CashVM/WhirD13V2CertRoleT0.lean` | Certified top-level `fn 62` (`ROLE_T0`, Inputs 2 & 3 dual-shard Merkle + WHIR fold verifier, 300 B). |
| `CashVM/WhirD13V2CertRoleCode.lean` | Certified top-level `fn 61` (`ROLE_CODE`, Input 1 AIR + W0 cross-input `AUX48` verifier, 135 B). |
| `CashVM/WhirD13V2CertRoleHead.lean` | Certified top-level `fn 60` (`ROLE_HEAD`, Input 0 full Fiat-Shamir / sumcheck / PoW / query / final-MLE verifier, 600 B). |
| `CashVM/WhirD13V2Cert.lean` | Master **100.0% (`116 / 116`)** `whir-m1-d13-v2` certification module: imports all 116 function certifications, retains the 4 extracted sub-kernels, and exposes `whirD13v2_shipped_certification_summary` and `whirD13v2_full_116_certification`. |
| `VerifyAxioms.lean` | `#print axioms` audit across every Layer 2, `whir-m1-d13`, and `whir-m1-d13-v2` theorem. |
| `Main.lean` | Native CLI `cashvm-eval` for batched differential testing against `@bitauth/libauth`. |
| `test/diff-libauth.mjs` | Differential test suite comparing `cashvm-eval` against `zk-verifier-bench/node_modules/@bitauth/libauth` (235/235 cases including all 5 full production inputs of `whir-m1-d13` and all 4 full production inputs of `whir-m1-d13-v2`). |
| `../gate/` | `zk.golf`/`sig.golf`-style immutable locked-spec Lean 4 anti-gaming gate (`LockedSpec.lean`, `CheckWhirD13V2.lean`, `verify-lean-gate.sh`). |

## Quickstart & Verification

```bash
# One-command full anti-gaming gate, run locally; CI runs only `--quick` (banned-token scan + build + axiom audit + locked-spec check + 235/235 libauth parity)
bash ../gate/verify-lean-gate.sh
```

### Observed Verification Results

- **`lake build`**: `Build completed successfully.` (**exit 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**).
- **`lake env lean VerifyAxioms.lean`**: Every audited theorem uses **only** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — or zero axioms for pure kernel-reduced theorems like `whirD13v2_sha256_blob1`, `whirD13v2_decode_R`, `whirD13v2_decode_blob1`).
- **`node test/diff-libauth.mjs`**: **`235/235` bit-exact matches, `0` mismatches**, including:
  - Full BCH-2026 opcode / ScriptNum / BigInt / shift / control-flow / loop / `OP_DEFINE`+`OP_INVOKE` / introspection corpus
  - Real Groth16 (`bn-native-sound`): all 3 production inputs + 24 redteam tampered transactions
  - Real WHIR (`whir-m1-v2`): `R.hex` 6-input covenant pinning + `blob1.hex` kernel tests
  - **Full 5-Input Production `whir-m1-d13` (`public/00`, 38.6 KB transaction)**: all 5 production inputs + 5 adversarial rejection cases
  - **Full 4-Input Production `whir-m1-d13-v2` (`public/00`, 35,925 B transaction)**: all 4 production inputs (`0=HEAD`, `1=CODE`, `2=TREE-0p0`, `3=TREE-0p1`) + 7 adversarial rejection cases (tampered `R`, tampered `blob1` code hash, 3-input count forgery, bad zero-pad malleability on both shards, non-canonical `EF3` limb, wrong output hash) — **100% bit-exact parity between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`**.

## Honest Shipped Bytecode Coverage: `whir-m1-d13-v2` (`35,925 B`, 4 Inputs, 116 `OP_DEFINE`s)

Every item marked **Certified** below has a **zero-`sorry`, zero-`native_decide`, `#print axioms`-audited Lean 4 proof directly on the exact shipped bytes** of `whir-m1-d13-v2/code/R.hex` (`70 B`) and `whir-m1-d13-v2/code/blob1.hex` (`9,528 B`). No unverified function or byte is claimed certified.

### Top-Level Summary (`whir-m1-d13-v2`)

| Artifact / Component | Total Size | Directly Certified in Lean 4 | Remaining Uncertified |
| :--- | ---: | ---: | ---: |
| `code/R.hex` (4-input covenant pin + SHA-256 hash pin + invoke) | 70 B | **70 B (100.0%)** (`whirD13v2_R_e2e_pinning`, `whirD13v2_R_e2e_dispatch`) | **0 B** |
| `code/blob1.hex` — `OP_DEFINE` table wrapper (116 defs) + 4-input dispatch tail | 484 B | **484 B (100.0%)** (`whirD13v2_blob1_install_table`, `whirD13v2_blob1_dispatch`) | **0 B** |
| `code/blob1.hex` — Complete `OP_DEFINE` function bodies | 9,044 B (116 fns) | **9,044 B — 116 / 116 functions (100.0%)** | **0 B** |
| **Total `code/blob1.hex`** | **9,528 B** | **9,528 B (100.0% — 116/116 full fns + 100% install/dispatch)** | **0 B** |
| **Combined `R.hex` + `blob1.hex`** | **9,598 B** | **9,598 B (100.0%)** | **0 B** |

### All 116 Fully Certified `OP_DEFINE` Functions (`whirD13v2_blob1`, 100.0%)

| Module | Count | Certified Function IDs |
| :--- | ---: | :--- |
| `WhirD13V2CertBase` | 21 | `7, 14, 17, 18, 22, 26, 28, 33, 35, 43, 44, 58, 63, 66, 70, 72, 75, 85, 86, 92 (+iff), 96 (+iff)` |
| `WhirD13V2CertArith` | 30 | `0, 1, 2, 3, 4, 5 (+iff), 6, 8, 11, 12, 15, 16, 19, 20, 21, 24, 25, 30, 31, 34, 37, 38, 39, 40, 47, 49, 50, 65, 89, 100` |
| `WhirD13V2CertKron` | 24 | `23, 27, 29, 36, 46, 52, 54, 55, 56, 57, 64, 67, 69, 71, 73, 77, 78, 80, 82, 83, 87, 93, 107, 108` |
| `WhirD13V2CertKernels` | 21 | `13, 32, 41, 42, 45, 48, 53, 59, 68, 74, 79, 81, 84, 88, 90, 91, 94, 98, 106, 109, 110` |
| `WhirD13V2CertSmall` | 4 | `76` (`SC_DEG2_WRAP`), `95` (`SC_DEG2`), `97` (`MK_POW`), `103` (`PACK_FP`) |
| `WhirD13V2CertEqMle` | 1 | `51` (`EXPAND_EQ`) |
| `WhirD13V2CertFinalEval` | 1 | `104` (`FINAL_EVAL`) |
| `WhirD13V2CertFold` | 4 | `9` (`QUAD_STEP`), `10` (`PAIRK`), `101` (`T0_FOLD4`), `102` (`FOLD_T0_BASE_K6`) |
| `WhirD13V2CertMleSqz` | 2 | `105` (`SQZ_Q_VERIFY`), `115` (`EVAL_FINAL_MLE`) |
| `WhirD13V2CertW0` | 1 | `114` (`EVAL_W0`) |
| `WhirD13V2CertWhirCore` | 3 | `99` (`MERKLE_PRUNED`), `111` (`SC_DEG8`), `112` (`EVAL_SHIFT_T`) |
| `WhirD13V2CertAir` | 1 | `113` (`EVAL_AIR`) |
| `WhirD13V2CertRoleT0` | 1 | `62` (`ROLE_T0` — Inputs 2 & 3) |
| `WhirD13V2CertRoleCode` | 1 | `61` (`ROLE_CODE` — Input 1) |
| `WhirD13V2CertRoleHead` | 1 | `60` (`ROLE_HEAD` — Input 0) |
| **Total** | **116** | **116 / 116 functions (100.0%), 9,598 / 9,598 B (100.0%), 0 B uncertified** |

### 4 Additional Extracted Bidirectional / Sub-Kernel Theorems (`WhirD13V2Cert`)

| Exact Shipped Slice | Size / Ops | Theorem & Property Proved |
| :--- | :---: | :--- |
| `v2FnBody_62.extract 0 23` (`ROLE_T0` dual-shard checked zero-pad) | 23 B / 19 ops | **`cert_v2_roleT0_checked_zero_pad_iff`** — bidirectional `iff` over `evalOps`: succeeds iff `checkedZeroPadSpec (if idx = 2 then 4800 else 4352) sibs pad` (0 B witness malleability across both T0 shards). |
| `v2FnBody_60.extract 29 82` (`ROLE_HEAD` `CTX` output loop) | 53 B / 53 ops | **`cert_v2_roleHead_CTX_loop`** — exact byte match (`v2RoleHead_ctx_bytes_eq_d13`) inheriting full `OP_BEGIN..OP_UNTIL` loop induction proving `SHA256(serializeOutputsVm tx.outputs)`. |
| `v2FnBody_99.extract 204 228` (`MERKLE_PRUNED` climb loop) | 24 B / 23 ops | **`cert_v2_merklePruned_climb_loop`** — exact byte match (`v2MerklePruned_climb_bytes_eq_d13`) inheriting full `OP_BEGIN..OP_UNTIL` loop induction proving `merkleHeapClimb`. |
| `v2FnBody_95.extract 49 118` (`SC_DEG2` round algebra) | 69 B / 68 ops | **`cert_v2_scDeg2_round_kernel`** — composes v2 `5` (`UNP_EF`, ×2), `1` (`ADDE`, ×3), `8` (`SUBE`, ×2), `0` (`MULE`, ×2) proving `scDeg2RoundSpec claim p0 p2 r`. |

---

## Frontier 1: Honest Shipped Bytecode Coverage (`whir-m1-d13`)

Every item marked **Certified** below has a **zero-`sorry`, zero-`native_decide`, `#print axioms`-audited Lean 4 proof directly on the exact shipped bytes** of `whir-m1-d13/code/R.hex` (70 B) and `whir-m1-d13/code/blob1.hex` (9,877 B). No unverified function is claimed certified.

### Top-Level Summary

| Artifact / Component | Total Size | Directly Certified in Lean 4 | Remaining Uncertified (Diff-Tested 100%) |
| :--- | ---: | ---: | ---: |
| `code/R.hex` (lockscript covenant + hash pin + invoke) | 70 B | **70 B (100.0%)** (`whirD13_R_e2e_pinning`, `whirD13_R_e2e_dispatch`) | 0 B |
| `code/blob1.hex` — `OP_DEFINE` table wrapper (90 defs) + 5-input dispatch tail | 383 B | **383 B (100.0%)** (`whirD13_blob1_install_table`, `whirD13_blob1_dispatch`) | 0 B |
| `code/blob1.hex` — Complete `OP_DEFINE` function bodies | 9,494 B (90 fns, 6,533 ops) | **1,459 B — 41 / 90 functions (45.6% of fns, 905 ops)** | — |
| `code/blob1.hex` — Extracted loop/round sub-kernels inside 4 orchestrators (`60, 62, 70, 74`) | — | **160 B — 4 sub-kernels (156 ops)** | — |
| **Total `code/blob1.hex`** | **9,877 B** | **2,002 B (20.3% of bytes; 41/90 full fns + 4 sub-kernels + 100% install/dispatch)** | **7,875 B (49 remaining fns, minus 4 sub-slices)** |

### 41 Fully Certified `OP_DEFINE` Functions (`whirD13_blob1`)

| Module | Function IDs & Names | Theorems |
| :--- | :--- | :--- |
| `WhirD13CertBase` (7) | `17` (`P_CONST`), `15` (`P_PK`), `32` (`DUP3_TOP`), `23` (`SLICE_24`), `25` (`SLICE_168`), `44` (`OBS`), `68` (`CHK_POW`) | `cert_fn17_P_CONST`, `cert_fn15_P_PK`, `cert_fn32_DUP3_TOP`, `cert_fn23_SLICE_24`, `cert_fn25_SLICE_168`, `cert_fn44_OBS`, `cert_fn68_CHK_POW`, **`cert_fn68_CHK_POW_iff`** |
| `WhirD13CertArith` (14) | `24` (`MUL7_MOD_P`), `71` (`UNP_F`), `11` (`UNPF_FAST`), `6` (`UNP_EF`), `1` (`GET_EF`), `7` (`PICK_GET_EF0`), `3` (`PK_EF`), `4` (`UNPK_SK`), `8` (`CANON17`), `40` (`SWAP_UNP_EF_PACK17`), `2` (`ADDE`), `5` (`SUBE`), `29` (`MULF`), `16` (`ONE_M`) | `cert_fn24_MUL7_MOD_P`, `cert_fn71_UNP_F`, **`cert_fn71_UNP_F_iff`**, `cert_fn11_UNPF_FAST`, `cert_fn6_UNP_EF`, **`cert_fn6_UNP_EF_iff`**, `cert_fn1_GET_EF`, `cert_fn7_PICK_GET_EF0`, `cert_fn3_PK_EF`, `cert_fn4_UNPK_SK`, `cert_fn8_CANON17`, `cert_fn40_SWAP_UNP_EF_PACK17`, `cert_fn2_ADDE`, `cert_fn5_SUBE`, `cert_fn29_MULF`, `cert_fn16_ONE_M` |
| `WhirD13CertKron` (11) | `28` (`MULE_PK`), `0` (`MULE`), `22` (`SQE`), `82` (`SBOX7_PK`), `18` (`COLSK`), `14` (`MUL_COL17_PK`), `75` (`MUL_COL17_CANON`), `26` (`MULE_DUP3`), `19` (`GET_ONE_M_MULE`), `63` (`READ_IN1_AUX48`), `66` (`READ_HEAD_SHARED`) | `cert_fn28_MULE_PK`, `cert_fn0_MULE`, `cert_fn22_SQE`, `cert_fn82_SBOX7_PK`, `cert_fn18_COLSK`, `cert_fn14_MUL_COL17_PK`, `cert_fn75_MUL_COL17_CANON`, `cert_fn26_MULE_DUP3`, `cert_fn19_GET_ONE_M_MULE`, `cert_fn63_READ_IN1_AUX48`, `cert_fn66_READ_HEAD_SHARED` |
| `WhirD13CertKernels` (8) | `69` (`M4_PK`), `45` (`ME_PK`), `81` (`EQ_STEP`), `46` (`COLW_STEP`), `27` (`MK_POW_ENTRY`), `73` (`POW5`), `30` (`SQZ_EF`), `33` (`SQZ_EF_PK_ALT`) | `cert_fn69_M4_PK`, `cert_fn45_ME_PK`, `cert_fn81_EQ_STEP`, `cert_fn46_COLW_STEP`, `cert_fn27_MK_POW_ENTRY`, `cert_fn73_POW5` (+ `pow5_nibbles_eq_pow5Spec`), `cert_fn30_SQZ_EF` (+ `sqzEfIter_canonical`), `cert_fn33_SQZ_EF_PK_ALT` |
| `WhirD13Cert` (1) | `35` (`PK24_TO_17_ALT`) | `cert_fn35_PK24_TO_17_ALT` |

### 4 Certified Extracted Loop & Round Sub-Kernels (`WhirD13Cert`)

| Exact Shipped Slice | Size / Ops | Theorem & Property Proved |
| :--- | :---: | :--- |
| `fnBody_62.extract 0 14` (`ROLE_T0` checked zero-pad) | 14 B / 12 ops | **`cert_roleT0_checked_zero_pad_iff`** — bidirectional `iff` over `evalOps`: succeeds iff `checkedZeroPadSpec 3600 sibs pad` (0 B witness malleability). |
| `fnBody_60.extract 29 82` (`ROLE_HEAD` `CTX` output loop) | 53 B / 53 ops | **`cert_roleHead_CTX_loop`** — full `OP_BEGIN..OP_UNTIL` loop induction over arbitrary `tx.outputs.size ≥ 1` proving `SHA256(serializeOutputsVm tx.outputs)` (and `serializeOutputVm_eq_spec_noToken`). |
| `fnBody_74.extract 204 228` (`MERKLE_PRUNED` climb loop) | 24 B / 23 ops | **`cert_merklePruned_climb_loop`** — full `OP_BEGIN..OP_UNTIL` loop induction over arbitrary 1-based heap depth `1 ≤ d < 30` proving exact `merkleHeapClimb d sibs nodeIdx cur`. |
| `fnBody_70.extract 49 118` (`SC_DEG2` round algebra) | 69 B / 68 ops | **`cert_scDeg2_round_kernel`** — composes 2× `UNP_EF`, 3× `ADDE`, 2× `SUBE`, 2× `MULE` proving exact `scDeg2RoundSpec claim p0 p2 r` (with `scDeg2_eval0_plus_eval1`). |

### Remaining 49 Uncertified `OP_DEFINE` Functions (7,875 B net)

Explicitly uncertified at the bytecode-proof level (all validated 100% bit-for-bit on real `public/00` via differential execution against `@bitauth/libauth`):
- **Top-level role orchestrators (minus the 4 certified sub-slices):** `60` (`ROLE_HEAD`, 614 B), `61` (`ROLE_CODE`, 135 B), `62` (`ROLE_T0`, 290 B), `70` (`SC_DEG2`, 143 B), `74` (`MERKLE_PRUNED`, 311 B).
- **Large cryptographic / AIR / WHIR orchestrators:** `87` (`EVAL_AIR_3PH`, 1,940 B), `79` (WHIR outer orchestrator, 1,177 B), `88` (WHIR round/final orchestrator, 576 B), `77` (full Poseidon2 permutation, 382 B), `76` (345 B), `86` (251 B), `9` (`QUAD_STEP`, 193 B), `78` (192 B), `85` (172 B), `80` (150 B), `84` (137 B), `36` (`FINAL_EVAL`, 135 B), `10` (`FOLD_T0`, 125 B), `83` (122 B), `89` (119 B).
- **Small glue / AIR-column helper wrappers (29 functions, 8–46 B each):** `12` (33 B), `13` (15 B), `20` (8 B), `21` (13 B), `31` (46 B), `34` (12 B), `37` (15 B), `38` (17 B), `39` (8 B), `41` (11 B), `42` (12 B), `43` (18 B), `47` (12 B), `48` (12 B), `49` (13 B), `50` (14 B), `51` (14 B), `52` (15 B), `53` (15 B), `54` (13 B), `55` (18 B), `56` (18 B), `57` (18 B), `58` (20 B), `59` (19 B), `64` (18 B), `65` (24 B), `67` (32 B), `72` (43 B).
