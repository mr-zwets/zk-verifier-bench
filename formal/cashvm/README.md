# `CashVM.lean` — Formal BCH 2026 Semantics & Groth16 Soundness Calibration

Zero-external-dependency Lean 4 (`v4.20.0`) formalization of Bitcoin Cash 2026 (`BCH_2026_05`) CashVM semantics, differentially verified bit-for-bit against patched `@bitauth/libauth`, together with machine-checked soundness calibration theorems (**0 `sorry`**, **0 custom axioms**, **0 `native_decide`**).

## Project Structure

| File | Description |
| :--- | :--- |
| `CashVM/ScriptNum.lean` | Exact BCH 2026 minimally-encoded signed-magnitude BigInt representation (`ByteArray` ↔ `Int`), `isMinimal`, `decodeScriptNum`, `encodeScriptNum`, `toBool`, `padScriptNum`, plus kernel-checked round-trip and minimality theorems (`decode_encode_id`, `encode_isMinimal`, `decodeChecked_encode_id`, `toBool_encode_iff`). |
| `CashVM/Sha256.lean` | Pure-Lean FIPS 180-4 SHA-256 and double-SHA256 (`OP_SHA256`, `OP_HASH256`), verified against official NIST vectors via pure kernel reduction (`decide`, zero `Lean.ofReduceBool`). |
| `CashVM/Types.lean` | BCH transaction model (`Tx`, `TxInput`, `TxOutput`, CashTokens `TokenData`/`NftData`), `VmError`, `VmConfig`, and `LawfulBEq`/`DecidableEq ByteArray`. |
| `CashVM/Opcodes.lean` | Full BCH 2026 verifier opcode AST (pushes, stack/altstack, arithmetic, byte/splice, bitwise, BCH 2026 shifts `OP_INVERT`/`OP_LSHIFTNUM`/`OP_RSHIFTNUM`/`OP_LSHIFTBIN`/`OP_RSHIFTBIN`, control flow, loops `OP_BEGIN`/`OP_UNTIL`, functions `OP_DEFINE`/`OP_INVOKE`, crypto, native & token introspection) + lossless bytecode decoder/encoder. |
| `CashVM/Eval.lean` | Fuel-bounded BCH 2026 CashVM evaluator (`stepOne`, `stepActive`, `runLoop`, `evalOps`, `evalScript`, `evalInput` supporting P2S and P2SH32) and transaction-level acceptance predicate `AcceptsTx`. |
| `CashVM/Groth16Calibration.lean` | Machine-checked soundness calibration theorems and historical bug counterexamples directly over `CashVM.evalOps`, `CashVM.evalInput`, and `CashVM.AcceptsTx`. |
| `Main.lean` | Native CLI `cashvm-eval` for batched differential testing against `@bitauth/libauth`. |
| `test/diff-libauth.mjs` | Differential test suite comparing `cashvm-eval` against `zk-verifier-bench/node_modules/@bitauth/libauth`. |

## Quickstart & Verification

```bash
# 1. Build the CashVM Lean 4 library and native cashvm-eval binary (zero external deps)
lake build

# 2. Run bit-exact differential test suite vs patched @bitauth/libauth
node test/diff-libauth.mjs
```

### Observed Results

- **`lake build`**: `Build completed successfully.` (exit 0, 0 warnings, 0 `sorry`).
- **`node test/diff-libauth.mjs`**: **`155/155` bit-exact matches, `0` mismatches** (`895 ms` total batch time), covering:
  - ScriptNum & BigInt edge cases (`0`, `-0`, `±127`, `±128`, `±255`, `±256`, `±2^63`, BN254 `p`, `-p`, `p²`, non-minimal rejection, `OP_BIN2NUM` normalization)
  - All 4 sign combinations of `OP_DIV` / `OP_MOD` (truncated division), comparisons, `OP_WITHIN`
  - `OP_NUM2BIN`, `OP_SPLIT`, `OP_CAT`, `OP_SIZE`, `OP_REVERSEBYTES`, `OP_INVERT`, `OP_AND`/`OP_OR`/`OP_XOR`, BCH 2026 `OP_LSHIFTNUM`/`OP_RSHIFTNUM` (positive & negative) and `OP_LSHIFTBIN`/`OP_RSHIFTBIN`
  - Full stack & altstack ops, nested `OP_IF`/`OP_NOTIF`/`OP_ELSE`/`OP_ENDIF`, active & inactive `OP_BEGIN`..`OP_UNTIL` loops, nested `OP_DEFINE`/`OP_INVOKE` and error cases
  - `OP_SHA256`, `OP_HASH256`, P2SH32 redeem-script validation, and full multi-input/output CashTokens introspection
  - **Real Groth16 (`bn-native-sound`)**: all 3 full production BN254 P2SH32 verifier inputs (`vectors.json` steps 0–2) + all 24 redteam tampered transactions + `groth16.cash` `fpRange` and BN254 G1 on-curve checks
  - **Real WHIR (`whir-m1-v2`)**: `code/R.hex` 6-input `OP_BEGIN..OP_UNTIL` self-pinning covenant + `OP_SHA256(blob1)` authentication (valid + filler-input & 5-input rejections) + real `code/blob1.hex` `OP_DEFINE`/`OP_INVOKE` kernel execution

## Machine-Checked Theorems (`#print axioms` Verified)

All theorems depend **solely** on Lean 4's standard axioms (`propext`, `Quot.sound`, and `Classical.choice` where classical logic/omega is used) — **zero `sorryAx`**, **zero `Lean.ofReduceBool`**, **zero custom axioms**:

### Core Semantics (`CashVM.ScriptNum`, `CashVM.Sha256`)
- `CashVM.decode_encode_id`: `∀ z : Int, decodeScriptNum (encodeScriptNum z) = z`
- `CashVM.encode_isMinimal`: `∀ z : Int, isMinimal (encodeScriptNum z) = true`
- `CashVM.decodeChecked_encode_id`: minimal checked decode succeeds for every `encodeScriptNum z` within `maxLen`
- `CashVM.toBool_encode_iff`: `∀ z : Int, toBool (encodeScriptNum z) = true ↔ z ≠ 0`
- `CashVM.Sha256.{sha256_empty_nist, sha256_abc_nist, sha256_448bit_nist, hash256_abc_nist}`: pure kernel-reduced FIPS 180-4 NIST vectors

### Groth16 & Covenant Soundness Calibration (`CashVM.Groth16Calibration`)
1. **Canonical Range Guard (Theorem 1):**
   - `rangeGuardWithin_iff`: `OP_DUP OP_0 <p> OP_WITHIN OP_VERIFY` (`groth16.cash` `fpRange`) accepts a minimal stack item `u` iff `0 ≤ decodeScriptNum u < p`.
   - `rangeGuardGeLt_iff`: `OP_DUP OP_0 OP_GREATERTHANOREQUAL OP_VERIFY OP_DUP <p> OP_LESSTHAN OP_VERIFY` accepts `u` iff `0 ≤ decodeScriptNum u < p`.
   - `unguarded_mod_malleability_counterexample`: exhibits `(1 + bn254P, 2)` accepted by the unguarded Oct 2026 G1 check (`bch-groth16-singleton` coordinate-aliasing bug) and rejected by `guardedG1OnCurve` (which accepts canonical `(1, 2)`).
2. **Multi-Input Covenant Pinning (Theorem 2):**
   - `covenantPin_forces_all_inputs`: universally quantified over **all** adversarial `tx : Tx` and unlocking scripts — if Input 0 runs `covenantPinPrefix targets ++ suffix` and `AcceptsTx tx` holds, then `tx.inputs.size = targets.length`, every input `k` has exact locking bytecode `targets[k]`, and every `InputAccepts tx k` holds.
   - `whir_R_loop_pinning`: proven directly on the **exact 15-opcode `OP_BEGIN..OP_UNTIL` 6-input self-pinning loop** extracted verbatim from `whir-m1-v2/code/R.hex` — `AcceptsTx tx` forces `tx.inputs.size = 6` and every input `k < 6` to execute and accept the exact same covenant bytecode `L`.
   - `unpinned_filler_forgery_counterexample`: constructs an explicit forged 2-input transaction with an `OP_1` filler input that satisfies `AcceptsTx` against an unpinned coordinator (reproducing the historical `BCH-FRI-STARK-Verifier` Issue #2 bug).
3. **Real BN254 Groth16 Field-Arithmetic & G1 On-Curve Kernels (Theorem 3):**
   - `fpMul_correct`, `fpAdd_correct`, `fpSub_correct`: universal proofs over all canonical BN254 `Fp` inputs for the `genpow-reconstructed` `fp_mul`, `fp_add`, and `fp_sub` bytecodes.
   - `groth16_g1OnCurve_iff`: for all `x, y : Int`, `guardedG1OnCurve` cleanly accepts `[encodeScriptNum y, encodeScriptNum x]` **iff** `0 ≤ x < bn254P ∧ 0 ≤ y < bn254P ∧ (y * y) % bn254P = (x * x * x + 3) % bn254P`.

## Roadmap to Layer 2 (`whir-m1-v2` Bytecode → `WhirSpec`)

With `CashVM.lean` differentially anchored against `@bitauth/libauth` and `whir_R_loop_pinning` already proved on `R.hex`'s covenant loop, Layer 2 builds directly on top without changing `CashVM`:
1. **Bootstrap & Function-Table Soundness (`R.hex` + `blob1.hex`):** Extend `whir_R_loop_pinning` across the remaining 18 opcodes of `R.hex` (`OP_1 OP_INPUTBYTECODE ... OP_SHA256 <K_blob1> OP_EQUALVERIFY OP_1NEGATE OP_DEFINE OP_1NEGATE OP_INVOKE`) to prove that `AcceptsTx tx` forces all 6 inputs to invoke the exact `SHA-256`-authenticated `blob1` bytecode with distinct `OP_INPUTINDEX ∈ {0..5}` roles.
2. **M31 / Ext4 / Poseidon2 / SHA-256 Merkle Kernel Lifting:** Prove per-function relational specs for `blob1`'s `OP_DEFINE` kernels (`M31` arithmetic, degree-4 extension field `QM31`, sponge absorption/squeeze, Merkle path verification, and sumcheck/WHIR folding rounds) using the exact same symbolic-execution lemmas proven in `Groth16Calibration.lean`.
3. **End-to-End `AcceptsTx tx → WhirSpec.Verify stmt proof`:** Compose the 6 role specs + cross-input handoff checks (via `OP_INPUTBYTECODE` and CashTokens commitment pinning) into a single machine-checked theorem linking `CashVM.AcceptsTx` to the abstract WHIR soundness specification (`WhirSpec`).
