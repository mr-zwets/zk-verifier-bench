# `CashVM.lean` — Formal BCH 2026 Semantics & `whir-m1-d13` Bytecode Certification

Zero-external-dependency Lean 4 (`v4.20.0`) formalization of Bitcoin Cash 2026 (`BCH_2026_05`) CashVM semantics, differentially verified bit-for-bit against patched `@bitauth/libauth` (including all 5 full production inputs of `whir-m1-d13`), together with machine-checked soundness calibration theorems and **Frontier 1 bytecode certification directly on the exact shipped bytes of `whir-m1-d13`** (**0 `sorry`**, **0 custom axioms**, **0 `native_decide`**).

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
| `CashVM/WhirD13Bytes.lean` | Exact shipped bytes of `whir-m1-d13/code/R.hex` (70 B) and `whir-m1-d13/code/blob1.hex` (9,877 B), all 90 extracted `fnBody_0..89`, and pure-kernel proofs of `SHA256(whirD13_blob1) = whirD13_codeHash`, `decodeBytecode whirD13_R`, and `decodeBytecode whirD13_blob1`. |
| `CashVM/WhirD13Spec.lean` | Pure mathematical specification of WHIR-D13 on BCH-2026: Goldilocks / Goldilocks³, 17B-lane Kronecker packing, `MULE_PK`/`SBOX7_PK`/`M4_PK`/`ME_PK`, `CTX` output serialization, `SC_DEG2`/`SC_DEG8` sumcheck equations, `POW5`, `MERKLE_PRUNED`, `checkedZeroPadSpec`, and 5-input cross-input binding. |
| `CashVM/WhirD13CertBase.lean` | Shipped `R.hex` end-to-end pinning (`whirD13_R_e2e_pinning`), 90-function table installer (`whirD13_blob1_install_table`), 5-input dispatch (`whirD13_R_e2e_dispatch`), and 7 certified base `OP_DEFINE` functions (`P_CONST`, `P_PK`, `DUP3_TOP`, `SLICE_24`, `SLICE_168`, `OBS`, `CHK_POW` + `iff`). |
| `CashVM/WhirD13CertArith.lean` | 14 certified Goldilocks/Goldilocks³ arithmetic, unpacking, and packing `OP_DEFINE` functions (`MUL7_MOD_P`, `UNP_F` + `iff`, `UNPF_FAST`, `UNP_EF` + `iff`, `GET_EF`, `PICK_GET_EF0`, `PK_EF`, `UNPK_SK`, `CANON17`, `SWAP_UNP_EF_PACK17`, `ADDE`, `SUBE`, `MULF`, `ONE_M`). |
| `CashVM/WhirD13CertKron.lean` | 11 certified Kronecker, Poseidon2 S-box, and cross-input introspection `OP_DEFINE` functions (`MULE_PK`, `MULE`, `SQE`, `SBOX7_PK`, `COLSK`, `MUL_COL17_PK`, `MUL_COL17_CANON`, `MULE_DUP3`, `GET_ONE_M_MULE`, `READ_IN1_AUX48`, `READ_HEAD_SHARED`). |
| `CashVM/WhirD13CertKernels.lean` | 8 certified MDS, sumcheck-factor, 5-nibble exponentiation, and Fiat-Shamir rejection-loop `OP_DEFINE` functions (`M4_PK`, `ME_PK`, `EQ_STEP`, `COLW_STEP`, `MK_POW_ENTRY`, `POW5` + `pow5_nibbles_eq_pow5Spec`, `SQZ_EF` + `sqzEfIter_canonical`, `SQZ_EF_PK_ALT`). |
| `CashVM/WhirD13Cert.lean` | Master Frontier 1 module: 41st certified `OP_DEFINE` function (`PK24_TO_17_ALT`), 4 extracted shipped loop/round sub-kernels (`ROLE_T0` checked zero-pad `iff`, `ROLE_HEAD` `CTX` output loop, `MERKLE_PRUNED` climb loop, `SC_DEG2` round algebra), and `whirD13_shipped_certification_summary`. |
| `VerifyAxioms.lean` | `#print axioms` audit across every Layer 2 and Frontier 1 theorem. |
| `Main.lean` | Native CLI `cashvm-eval` for batched differential testing against `@bitauth/libauth`. |
| `test/diff-libauth.mjs` | Differential test suite comparing `cashvm-eval` against `zk-verifier-bench/node_modules/@bitauth/libauth` (224/224 cases including all 5 full production inputs of `whir-m1-d13`). |

## Quickstart & Verification

```bash
# 1. Build the CashVM Lean 4 library and native cashvm-eval binary (zero external deps)
lake build

# 2. Verify every theorem depends ONLY on standard Lean axioms (zero sorryAx, zero Lean.ofReduceBool)
lake env lean VerifyAxioms.lean

# 3. Run bit-exact differential test suite vs patched @bitauth/libauth
node test/diff-libauth.mjs
```

### Observed Verification Results

- **`lake build`**: `Build completed successfully.` (**exit 0, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**).
- **`lake env lean VerifyAxioms.lean`**: Every audited theorem uses **only** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — or zero axioms for pure kernel-reduced theorems like `whirD13_sha256_blob1`, `whirD13_decode_R`, `whirD13_decode_blob1`).
- **`node test/diff-libauth.mjs`**: **`224/224` bit-exact matches, `0` mismatches** (`~1.7 s` total batch time), including:
  - Full BCH-2026 opcode / ScriptNum / BigInt / shift / control-flow / loop / `OP_DEFINE`+`OP_INVOKE` / introspection corpus
  - Real Groth16 (`bn-native-sound`): all 3 production inputs + 24 redteam tampered transactions
  - Real WHIR (`whir-m1-v2`): `R.hex` 6-input covenant pinning + `blob1.hex` kernel tests
  - **Full 5-Input Production `whir-m1-d13` (`public/00`, 38.6 KB transaction)**: all 5 production inputs (`0=HEAD`, `1=CODE`, `2=TREE-0p0`, `3=TREE-0p1`, `4=TREE-0p2`) + 5 adversarial rejection cases (tampered `R`, tampered `blob1` code hash, 4-input count forgery, bad zero-pad malleability, non-canonical `EF3` limb) — **100% bit-exact parity between Lean 4 `cashvm-eval` and patched `@bitauth/libauth`**.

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
