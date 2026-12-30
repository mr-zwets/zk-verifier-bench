# Lean 4 Formal Verification Suite (`formal/`)

Zero-dependency Lean 4 (`v4.37.1`, no Mathlib) verification suite covering all four active STARK board leaders in `zk-verifier-bench`:

- **`whir-m1-d13-v2`** — `private-spend.open-system.bch-2026.128` (`35,925 B`, 1 tx, 4 inputs)
- **`minivm-v3`** — `general-program.open-system.bch-2026.128` (`36,256 B`, 1 tx, 4 inputs)
- **`d28-p2-1tx-cap5`** — `private-spend.fixed-proof.bch-2026.128` (`75,297 B`, 1 tx, 8 inputs)
- **`whir-m2-blake3-v2`** — `private-spend-blake3.open-system.bch-2026.128` (`77,484 B`, 1 tx, 8 inputs)

**Hard invariants enforced automatically by CI:** `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, `0 unsafe`, `0 implemented_by`, `0 extern`, `0 partial def`, `0 csimp` across all `177` `.lean` files.

---

## Single-Command Reproduction

From `zk-verifier-bench/`:

```bash
LAKE_JOBS=2 bash formal/gate/verify-lean-gate.sh
```

The anti-gaming gate executes 4 sequential checks and exits `0` only if every check passes:

1. **Banned-token scan & disk SHA-256 lock:** Scans all `177` `.lean` files for banned tokens and verifies every shipped `stark/submission/*/code/*.hex` file on disk matches its locked SHA-256 digest in `formal/gate/Check*.lean`.
2. **Full 4-package Lake build:** Builds `formal/soundness`, `formal/cashvm`, `formal/air`, and `formal/gate` (including the compiled `cashvm-eval` binary).
3. **Strict `#print axioms` audit (`890` audited theorems):** Runs `lake env lean` on every verification entry point and rejects anything outside standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`):
   - `formal/soundness`: **61** theorems
   - `formal/cashvm` (`VerifyAxioms.lean`, core VM + HoareSound + AbsCost): **143** theorems
   - `formal/air` (`VerifyAxioms.lean`, Layer 3 `AIR ⇒ G1/M1/M2`): **190** theorems
   - `formal/gate`: **496** theorems (`CheckWhirD13V2`: **60**, `CheckMiniVmV3`: **150**, `CheckPlonky3D28`: **168**, `CheckWhirM2Blake3V2`: **118**)
4. **Differential VM parity (`276/276`):** Runs `node formal/cashvm/test/diff-libauth.mjs`, comparing Lean 4 `cashvm-eval` against patched `@bitauth/libauth` across all 4 board leaders' real transaction inputs plus adversarial tampers (`276/276` bit-exact stack + 6-metric matches, `192` full 6-metric checks, `0` mismatches).

---

## Package Architecture

| Package | Role | Key Entry Points |
|---|---|---|
| **`formal/cashvm/`** | Complete BCH-2026 (Upgrade 12 / May 2026) CashVM operational semantics (`Vm.lean`), exact 6-metric resource accounting (`Cost.lean`, `AbsCost.lean`), Hoare + reverse-implication soundness framework (`Hoare.lean`, `HoareSound.lean`), pure-kernel SHA-256, and separate-spec bytecode certification, reverse soundness, and BCH-2026 worst-case op-cost bounds for all 4 board leaders. | `CashVM.lean`, `VerifyAxioms.lean`, `test/diff-libauth.mjs` |
| **`formal/air/`** | Pure-kernel Goldilocks field `F_p` (`p = 2^64 - 2^32 + 1` with Pocklington primality proof) and Layer-3 `AIR ⇒ Statement` soundness & completeness proofs for M1 Poseidon2 private-spend (WHIR & Plonky3), G1 universal zkVM (`minivm-v3`), and M2-v2 unmodified BLAKE3 + LogUp private-spend. | `Air/Goldilocks.lean`, `Air/PrivateSpendM1.lean`, `Air/PrivateSpendPlonky3D28.lean`, `Air/MiniVmG1V3.lean`, `Air/Blake3.lean`, `Air/PrivateSpendM2V2.lean`, `VerifyAxioms.lean` |
| **`formal/gate/`** | Immutable harness-import comparators (`LockedSpec.lean`, `Check*.lean`) pinning shipped bytecode sizes & SHA-256 digests, plus closed end-to-end deployed-bytecode → Layer-3 AIR → statement bridges for all 4 board leaders (`WhirD13V2AirBridge`, `MiniVmV3AirBridge`, `Plonky3D28AirBridge`, `WhirM2Blake3V2AirBridge`). | `LockedSpec.lean`, `Check*.lean`, `*AirBridge.lean`, `verify-lean-gate.sh` |
| **`formal/soundness/`** | Exact rational (`ExactRat.lean`) coding-theory and protocol round-by-round soundness bounds matching `stark/calc/{whir_bits.py,stark_bits.py}` (`[BCIKS20]` / `[ACFY25]` / Plonky3 FRI + WHIR ZK hiding). | `VerifierSoundness/{CodingTheory,WhirM1D13,FixedProofD28,WhirZK}.lean`, `VerifyAxioms.lean` |

---

## Certified Board Leaders & `R1`–`R6` Coverage Map

All 4 active STARK board leaders (**`45,649 B`** of deployed CashVM scripts + `178 B` prefix, **`498 / 498` `OP_DEFINE` functions**) are 100% separate-spec certified with reverse-implication soundness and machine-checked BCH-2026 worst-case op-cost bounds:

| Board Leader | Deployed Bytecode & Functions | Gate & Bridge (`formal/gate/`) | CashVM Cert / Sound / Bounds (`formal/cashvm/CashVM/`) | Layer-3 AIR (`formal/air/Air/`) | `R1`–`R6` Machine-Checked Coverage |
|---|---|---|---|---|---|
| **`whir-m1-d13-v2`** (`35,925 B`, 4 in) | `9,598 B` (`70 B` R + `9,528 B` blob1), `116/116` fns | `CheckWhirD13V2.lean` (`60` checks), `WhirD13V2AirBridge.lean` (`whirD13v2_deployed_bytecode_implies_m1_valid`) | `WhirD13V2Cert.lean`, `WhirD13V2Sound.lean`, `WhirD13V2CostBound.lean` | `PrivateSpendM1.lean` (`whir_m1_trace_uniquely_determined`) | **R1** (`WhirM1D13.lean`, `WhirZK.lean`), **R2** (100% cert + reverse soundness + **closed bytecode→AIR→M1 bridge**), **R4** (all 4 inputs op-cost & hash bounds) |
| **`minivm-v3`** (`36,256 B`, 4 in) | `9,037 B` (`70 B` R + `8,967 B` blob1), `90/90` fns | `CheckMiniVmV3.lean` (`150` checks), `MiniVmV3AirBridge.lean` (`minivmV3_deployed_bytecode_implies_g1_run`) | `MiniVmV3Cert.lean`, `MiniVmV3Sound.lean`, `MiniVmV3CostBound.lean` | `MiniVmG1V3.lean` (`v3_air_implies_g1_run`, exact `SHR2` floor div) | **R1** (`WhirM1D13.lean`, `WhirZK.lean`), **R2** (100% cert + reverse soundness + **closed bytecode→AIR→G1 bridge**), **R4** (all 4 inputs op-cost & hash bounds) |
| **`d28-p2-1tx-cap5`** (`75,297 B`, 8 in) | `8,172 B` (`50 B` R + `8,122 B` blob1) + `178 B` prefix, `102/102` fns | `CheckPlonky3D28.lean` (`168` checks), `Plonky3D28AirBridge.lean` (`plonky3D28_deployed_bytecode_implies_m1_valid`) | `Plonky3D28Cert.lean`, `Plonky3D28Sound.lean`, `Plonky3D28CostBound.lean` | `PrivateSpendPlonky3D28.lean` (`p3d28_trace_uniquely_determined`, `p3d28_air_sound_t0`) | **R1** (`FixedProofD28.lean`), **R2** (100% cert + reverse soundness + **closed bytecode→AIR→M1 bridge**), **R4** (all 8 inputs op-cost & hash bounds) |
| **`whir-m2-blake3-v2`** (`77,484 B`, 8 in) | `18,842 B` (`70 B` R + `8,904 B` b1 + `5,428 B` b2 + `1,096 B` b3 + `3,344 B` b4), `190/190` fns | `CheckWhirM2Blake3V2.lean` (`118` checks), `WhirM2Blake3V2AirBridge.lean` (`whirM2Blake3V2_deployed_bytecode_implies_m2_valid`) | `WhirM2Blake3V2Cert.lean`, `WhirM2Blake3V2Sound.lean`, `WhirM2Blake3V2CostBound.lean` | `Blake3.lean`, `PrivateSpendM2V2.lean` (`m2_v2_air_sound_t0`) | **R2** (100% cert + reverse soundness + **closed bytecode→AIR→M2 BLAKE3 bridge**), **R4** (all 8 inputs op-cost & hash bounds) |

> **Scope note for independent reviewers (`stark/REVIEW.md`):** Lean 4 machine-checks the CashVM operational semantics, deployed bytecode execution & reverse soundness, BCH-2026 worst-case op-cost bounds, and Layer-3 AIR soundness/bridges. Independent `R1`–`R6` review — including encoder non-verdict (`R3`), calculator cross-check (`R5`), and independent BCHN replay + 100-statement promotion (`R6`) — remains required before any candidate promotes from `unreviewed` to `reviewed` (`stark/RULES.md` §8).
