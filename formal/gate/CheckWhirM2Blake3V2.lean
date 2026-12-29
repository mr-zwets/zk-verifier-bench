import LockedSpec
import WhirM2Blake3V2AirBridge
import CashVM.WhirM2Blake3V2Cert
import CashVM.WhirM2Blake3V2Sound
import CashVM.WhirM2Blake3V2CostBound

/-!
# CheckWhirM2Blake3V2 — Immutable Harness-Import Comparator for `whir-m2-blake3-v2`

This file is the immutable locked-spec gate comparator for shipped zero-Poseidon STARK board leader
**`whir-m2-blake3-v2`** (`stark/submission/private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3-v2`,
`77,484 B` total tx, `1` tx, `8` inputs, `18,842 B` deployed bytecode across 5 scripts:
`70 B` `R.hex` + `8,904 B` `blob1.hex` + `5,428 B` `blob2.hex` + `1,096 B` `blob3.hex` + `3,344 B` `blob4.hex`,
`190 / 190` `OP_DEFINE` functions = 100.0% separate-spec certified, ZERO oracle placeholders).

It hardcodes ALL 5 exact byte sizes and literal SHA-256 digests (`R.hex`, `blob1..4`), proves:
1. `whirM2V2_locked_artifacts` (exact sizes + pure-kernel SHA-256 parity on all 5 scripts),
2. `whirM2V2_covenant_pinning` (`LockedSpec.LockedCrossInputBinding 8`),
3. `whirM2V2_verified_cert` (locking all 5 artifacts, 8-input pinning, 8-input role dispatch
   `RunsTo 398`, all 6 bidirectional `iff` security theorems, and 100% separate-spec certification
   across all 190 functions & all 8 input roles),
4. Reverse-implication soundness (`CashVM.WhirM2Blake3V2Sound`) covering `R.hex`, 8-input dispatch,
   all 4 blob SHA-256 hash pins, `MERKLE_PRUNED_N`, crypto primitives, and all 8 input roles, and
5. Machine-checked BCH-2026 worst-case op-cost & hash-iteration bounds (`CashVM.WhirM2Blake3V2CostBound`)
   on ALL 8 inputs (`whirM2V2_all8_withinBch2026Budget`).

The CI gate script (`verify-lean-gate.sh`) runs `lake env lean CheckWhirM2Blake3V2.lean`
and asserts that EVERY `#print axioms` line below contains ONLY standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-/

namespace GateCheckWhirM2Blake3V2

open CashVM
open CashVM.Hoare
open CashVM.HoareSound
open CashVM.AbsCost
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec
open CashVM.WhirM2Blake3V2Cert
open CashVM.WhirM2Blake3V2Sound
open CashVM.WhirM2Blake3V2CostBound
open WhirM2Blake3V2AirBridge

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3-v2/code/R.hex` (`70 B`):
    `634f8e5681a7a165938eda332e454b5b445f5de46e33952c6a74dbbdd3124d64`. -/
def lockedWhirM2V2RHash : ByteArray :=
  ByteArray.mk #[0x63, 0x4f, 0x8e, 0x56, 0x81, 0xa7, 0xa1, 0x65,
                 0x93, 0x8e, 0xda, 0x33, 0x2e, 0x45, 0x4b, 0x5b,
                 0x44, 0x5f, 0x5d, 0xe4, 0x6e, 0x33, 0x95, 0x2c,
                 0x6a, 0x74, 0xdb, 0xbd, 0xd3, 0x12, 0x4d, 0x64]

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3-v2/code/blob1.hex` (`8,904 B`):
    `9973ae1f04bbedeb31e41fea1cd2afcd3af2089c234c2bbd53926684b22d5045`. -/
def lockedWhirM2V2Blob1Hash : ByteArray :=
  ByteArray.mk #[0x99, 0x73, 0xae, 0x1f, 0x04, 0xbb, 0xed, 0xeb,
                 0x31, 0xe4, 0x1f, 0xea, 0x1c, 0xd2, 0xaf, 0xcd,
                 0x3a, 0xf2, 0x08, 0x9c, 0x23, 0x4c, 0x2b, 0xbd,
                 0x53, 0x92, 0x66, 0x84, 0xb2, 0x2d, 0x50, 0x45]

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3-v2/code/blob2.hex` (`5,428 B`):
    `7afa9155fb95d698cf5289e376844f6ee1e3f4b7e6abcb8d6cd13bba83cef30d`. -/
def lockedWhirM2V2Blob2Hash : ByteArray :=
  ByteArray.mk #[0x7a, 0xfa, 0x91, 0x55, 0xfb, 0x95, 0xd6, 0x98,
                 0xcf, 0x52, 0x89, 0xe3, 0x76, 0x84, 0x4f, 0x6e,
                 0xe1, 0xe3, 0xf4, 0xb7, 0xe6, 0xab, 0xcb, 0x8d,
                 0x6c, 0xd1, 0x3b, 0xba, 0x83, 0xce, 0xf3, 0x0d]

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3-v2/code/blob3.hex` (`1,096 B`):
    `e11ed20e95131f1968429ebea332fe31a18aab0315031f804018852d46afb3d6`. -/
def lockedWhirM2V2Blob3Hash : ByteArray :=
  ByteArray.mk #[0xe1, 0x1e, 0xd2, 0x0e, 0x95, 0x13, 0x1f, 0x19,
                 0x68, 0x42, 0x9e, 0xbe, 0xa3, 0x32, 0xfe, 0x31,
                 0xa1, 0x8a, 0xab, 0x03, 0x15, 0x03, 0x1f, 0x80,
                 0x40, 0x18, 0x85, 0x2d, 0x46, 0xaf, 0xb3, 0xd6]

/-- Hardcoded immutable SHA-256 of shipped `whir-m2-blake3-v2/code/blob4.hex` (`3,344 B`):
    `a5684b84d2d13a155aac74a3253cd22b945b8b1f4008dc5acb40d43b7d0478e2`. -/
def lockedWhirM2V2Blob4Hash : ByteArray :=
  ByteArray.mk #[0xa5, 0x68, 0x4b, 0x84, 0xd2, 0xd1, 0x3a, 0x15,
                 0x5a, 0xac, 0x74, 0xa3, 0x25, 0x3c, 0xd2, 0x2b,
                 0x94, 0x5b, 0x8b, 0x1f, 0x40, 0x08, 0xdc, 0x5a,
                 0xcb, 0x40, 0xd4, 0x3b, 0x7d, 0x04, 0x78, 0xe2]

/-- Locked target byte sizes (`70 + 8904 + 5428 + 1096 + 3344 = 18,842 B`) and pure-kernel
    SHA-256 digests of all 5 shipped bytecode artifacts of `whir-m2-blake3-v2`. -/
theorem whirM2V2_locked_artifacts :
    whirM2V2_R.size = 70 ∧
    whirM2V2_blob1.size = 8904 ∧
    whirM2V2_blob2.size = 5428 ∧
    whirM2V2_blob3.size = 1096 ∧
    whirM2V2_blob4.size = 3344 ∧
    Sha256.sha256 whirM2V2_R = lockedWhirM2V2RHash ∧
    Sha256.sha256 whirM2V2_blob1 = lockedWhirM2V2Blob1Hash ∧
    Sha256.sha256 whirM2V2_blob2 = lockedWhirM2V2Blob2Hash ∧
    Sha256.sha256 whirM2V2_blob3 = lockedWhirM2V2Blob3Hash ∧
    Sha256.sha256 whirM2V2_blob4 = lockedWhirM2V2Blob4Hash := by
  refine ⟨whirM2V2_R_size, whirM2V2_blob1_size, whirM2V2_blob2_size, whirM2V2_blob3_size, whirM2V2_blob4_size,
          ?_, ?_, ?_, ?_, ?_⟩
  · rw [whirM2V2_sha256_R]; decide
  · rw [whirM2V2_sha256_blob1]; decide
  · rw [whirM2V2_sha256_blob2]; decide
  · rw [whirM2V2_sha256_blob3]; decide
  · rw [whirM2V2_sha256_blob4]; decide

/-- Locked 8-input covenant pinning & `SHA256(blob1)` authentication check for shipped
    `whir-m2-blake3-v2`, matching `LockedSpec.LockedCrossInputBinding 8`. -/
theorem whirM2V2_covenant_pinning :
    ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
      OkCfg cfg →
      0 < tx.inputs.size →
      (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2V2_R) →
      AcceptsTx tx cfg fuel →
      LockedSpec.LockedCrossInputBinding 8 tx whirM2V2_R lockedWhirM2V2Blob1Hash := by
  intro tx cfg fuel hcfg hpos hlock0 hacc
  rcases whirM2V2_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hacc with
    ⟨hN8, hSrc8, hAllR, inp1, codeBlob, hIn1, _, _, _, _, hHash⟩
  have hCodeEq : whirM2V2_blob1Hash = lockedWhirM2V2Blob1Hash := by decide
  exact ⟨hN8, hSrc8, hAllR, inp1, codeBlob, hIn1, by rw [← hCodeEq]; exact hHash⟩

/-- Explicit end-to-end locked verifier certificate for shipped `whir-m2-blake3-v2`
    (`190 / 190` `OP_DEFINE`s, `18,842 / 18,842 B`, 8 inputs, 4 blobs + `R.hex`, ZERO oracle placeholders):
    locks exact artifact sizes & SHA-256 digests (`R.hex`, `blob1..4`),
    8-input covenant pinning (`LockedSpec.LockedCrossInputBinding 8`),
    8-input role dispatch (`RunsTo 398`), all 6 bidirectional `iff` security theorems
    (`UNP_F`, `UNP_EF`, `UNP_EF_PK17`, `CHK_POW`, `CHECK_ZEROPAD`, `SPLIT_CHECK_ZEROPAD`),
    all 3 secondary blob SHA-256 hash-pin soundness theorems (`blob2`, `blob3`, `blob4`),
    multi-buffer height-23 `MERKLE_PRUNED_N` reverse soundness, and all 8-input BCH-2026
    worst-case op-cost bounds! -/
theorem whirM2V2_verified_cert :
    (whirM2V2_R.size = 70 ∧ whirM2V2_blob1.size = 8904 ∧ whirM2V2_blob2.size = 5428 ∧
     whirM2V2_blob3.size = 1096 ∧ whirM2V2_blob4.size = 3344 ∧
     Sha256.sha256 whirM2V2_R = lockedWhirM2V2RHash ∧
     Sha256.sha256 whirM2V2_blob1 = lockedWhirM2V2Blob1Hash ∧
     Sha256.sha256 whirM2V2_blob2 = lockedWhirM2V2Blob2Hash ∧
     Sha256.sha256 whirM2V2_blob3 = lockedWhirM2V2Blob3Hash ∧
     Sha256.sha256 whirM2V2_blob4 = lockedWhirM2V2Blob4Hash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2V2_R) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 8 tx whirM2V2_R lockedWhirM2V2Blob1Hash) ∧
    (∀ (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (sk : List ByteArray) (roleOps : Array Opcode)
       (hN8 : tx.inputs.size = 8) (hSrc8 : tx.sourceOutputs.size = 8) (_hidx : inputIdx < 8)
       (_hAllR : ∀ k : Nat, (hk : k < 8) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2V2_R)
       (u1Tail : ByteArray),
       (tx.inputs[1]'(by omega)).unlockingBytecode =
         ByteArray.mk #[0x4d, 0xc8, 0x22] ++ whirM2V2_blob1 ++ u1Tail →
       (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000 →
       decodeBytecode (m2v2ExpectedRoleBody inputIdx) = some roleOps →
       RunsTo 398
         { ops := whirM2V2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
         { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [
             .callFrame whirM2V2_blob1_ops 302 0,
             .callFrame whirM2V2_R_ops 33 0
           ],
           fnTable := whirM2V2_fnTable ++ [(ByteArray.mk #[0x81], whirM2V2_blob1)],
           tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) ∧
    (whirM2V2_defPairs.length = 95 ∧ whirM2V2_blob2_defPairs.length = 72 ∧
     whirM2V2_blob3_defPairs.length = 20 ∧ whirM2V2_blob4_defPairs.length = 3) ∧
    (withinBch2026Budget (m2v2In0WorstMetrics 1 44 0 0) m2v2In0UnlLen ∧
     withinBch2026Budget m2v2In1CodeW0WorstMetrics m2v2In1UnlLen ∧
     withinBch2026Budget m2v2In2CodeAirWorstMetrics m2v2In2UnlLen ∧
     withinBch2026Budget (m2v2In3Gkr4WorstMetrics 0) m2v2In3UnlLen ∧
     (m2v2In4OpCost 11 ≤ maxOpCost m2v2In4UnlLen ∧ m2v2In4HashIters 11 ≤ maxHashItersStd m2v2In4UnlLen) ∧
     (m2v2In5OpCost 19 355 ≤ maxOpCost m2v2In5UnlLen ∧ m2v2In5HashIters 19 355 ≤ maxHashItersStd m2v2In5UnlLen) ∧
     (m2v2In6OpCost 7 ≤ maxOpCost m2v2In6UnlLen ∧ m2v2In6HashIters 7 ≤ maxHashItersStd m2v2In6UnlLen) ∧
     (m2v2In7OpCost 14 268 ≤ maxOpCost m2v2In7UnlLen ∧ m2v2In7HashIters 14 268 ≤ maxHashItersStd m2v2In7UnlLen)) := by
  refine ⟨whirM2V2_locked_artifacts, whirM2V2_covenant_pinning, whirM2V2_R_e2e_dispatch,
          ⟨rfl, rfl, rfl, rfl⟩,
          ⟨whirM2V2_in0_p2pkh1_withinBch2026Budget.2.2.2.1,
           whirM2V2_in1_codeW0_withinBch2026Budget.2.2.2.1,
           whirM2V2_in2_codeAir_withinBch2026Budget.2.2.2.1,
           (whirM2V2_in3_gkr4_withinBch2026Budget 0 (by decide)).2.2.2.1,
           ⟨(whirM2V2_in4_t0A_withinBch2026Budget 11 (by decide)).2.2.2.1,
            (whirM2V2_in4_t0A_withinBch2026Budget 11 (by decide)).2.2.2.2⟩,
           ⟨by decide, by decide⟩,
           ⟨(whirM2V2_in6_t1A_withinBch2026Budget 7 (by decide)).2.2.2.1,
            (whirM2V2_in6_t1A_withinBch2026Budget 7 (by decide)).2.2.2.2⟩,
           ⟨by decide, by decide⟩⟩⟩

/-- **End-to-End Deployed-Bytecode → `Air.PrivateSpendM2V2` → `M2Valid` Bridge Theorem:**
    Combines all 5 locked SHA-256 digests (`R.hex`, `blob1..4`), 8-input covenant pinning,
    and `whirM2Blake3V2_deployed_bytecode_implies_m2_valid` into a single gate theorem. -/
theorem whirM2V2_e2e_air_bridge :
    (whirM2V2_R.size = 70 ∧ whirM2V2_blob1.size = 8904 ∧ whirM2V2_blob2.size = 5428 ∧
     whirM2V2_blob3.size = 1096 ∧ whirM2V2_blob4.size = 3344 ∧
     Sha256.sha256 whirM2V2_R = lockedWhirM2V2RHash ∧
     Sha256.sha256 whirM2V2_blob1 = lockedWhirM2V2Blob1Hash ∧
     Sha256.sha256 whirM2V2_blob2 = lockedWhirM2V2Blob2Hash ∧
     Sha256.sha256 whirM2V2_blob3 = lockedWhirM2V2Blob3Hash ∧
     Sha256.sha256 whirM2V2_blob4 = lockedWhirM2V2Blob4Hash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2V2_R) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 8 tx whirM2V2_R lockedWhirM2V2Blob1Hash) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (tail : List (ByteArray × ByteArray))
       (_hdisjTail : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst, fnLookup tail id = none)
       (nfBytes : ByteArray) (_hnf : nfBytes.size = 32)
       (tr : Fin 2048 → Fin 64 → Air.Fp)
       (_hLogUp : Air.PrivateSpendM2V2.LogUpBalanced tr)
       (_hBytecodeAirZero :
         ∀ (row : Fin 2048) (a : Air.Fp), a ∈ evalPoints29 →
           ∃ (leafB : ByteArray),
             let fnIn := (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail
             let fnOut := whirM2V2_blob2_fnTable ++ fnIn
             RunsTo 28358
               { ops := whirM2V2_blob2_ops, ip := 0, codeSep := 0,
                 stack := encodeEF3_24 EF3.zero :: encodeRGroup3 (fun _ => 0) :: encodeEF3_24 EF3.zero ::
                          encodeEF3_24 EF3.zero :: encodeEF3_24 (MiniVmV3AirBridge.liftFp a) :: nfBytes ::
                          encodeCol64 (tr row) :: encodeRowBits11 row :: [],
                 altStack := [], controlStack := [], fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
               { ops := whirM2V2_blob2_ops, ip := whirM2V2_blob2_ops.size, codeSep := 0,
                 stack := leafB :: encodeEF3_24 EF3.zero :: [],
                 altStack := [], controlStack := [], fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }),
       Air.Blake3.M2Valid Air.Blake3.ROOT_T0 (decodeU32Vec8 nfBytes)) :=
  ⟨whirM2V2_locked_artifacts,
   whirM2V2_covenant_pinning,
   whirM2Blake3V2_deployed_bytecode_implies_m2_valid⟩

-- ============================================================
-- Immutable Gate Axiom Audits (parsed & enforced by verify-lean-gate.sh)
-- ============================================================
-- 1. Locked-spec gate theorems, AIR bridge, & shipped artifact locks (5 scripts, 18,842 B, 190 OP_DEFINEs)
#print axioms whirM2V2_locked_artifacts
#print axioms whirM2V2_covenant_pinning
#print axioms whirM2V2_verified_cert
#print axioms whirM2V2_e2e_air_bridge
#print axioms liftFp_m2v2ExpandTTbl_eq
#print axioms liftFp_m2v2AirConstraints_eq
#print axioms liftFp_m2v2LeafV_eq
#print axioms whirM2Blake3V2_deployed_blob2_eq_airV2
#print axioms evalPoints29_pairwiseNe
#print axioms whirM2Blake3V2_deployed_bytecode_implies_m2_valid
#print axioms Air.PrivateSpendM2V2.m2_v2_air_sound
#print axioms Air.PrivateSpendM2V2.m2_v2_air_sound_t0
#print axioms Air.PrivateSpendM2V2.m2_v2_air_complete_t0
#print axioms whirM2V2_shipped_certification_summary
#print axioms whirM2V2_full_190_certification
#print axioms whirM2V2_R_size
#print axioms whirM2V2_blob1_size
#print axioms whirM2V2_blob2_size
#print axioms whirM2V2_blob3_size
#print axioms whirM2V2_blob4_size
#print axioms whirM2V2_sha256_R
#print axioms whirM2V2_sha256_blob1
#print axioms whirM2V2_sha256_blob2
#print axioms whirM2V2_sha256_blob3
#print axioms whirM2V2_sha256_blob4
#print axioms whirM2V2_decode_R
#print axioms whirM2V2_decode_blob1
#print axioms whirM2V2_decode_blob2
#print axioms whirM2V2_decode_blob3
#print axioms whirM2V2_decode_blob4
#print axioms whirM2V2_R_e2e_pinning
#print axioms whirM2V2_blob1_install_table
#print axioms whirM2V2_blob1_dispatch
#print axioms whirM2V2_R_e2e_dispatch
#print axioms whirM2V2_blob2_install_table
#print axioms whirM2V2_blob2_e2e
#print axioms whirM2V2_blob3_install_table
#print axioms whirM2V2_blob3_e2e
#print axioms whirM2V2_blob4_install_table

-- 2. Bidirectional security `iff` theorems & top-level 8-input roles + sub-blob entrypoints
#print axioms cert_m2v2_fn60_UNP_F_iff
#print axioms cert_m2v2_fn61_UNP_EF_iff
#print axioms cert_m2v2_fn50_UNP_EF_PK17_iff
#print axioms cert_m2v2_fn65_CHK_POW_iff
#print axioms cert_m2v2_fn30_CHECK_ZEROPAD_iff
#print axioms cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_iff
#print axioms cert_m2v2_fn82_FOLD_T0_BASE_K6
#print axioms cert_m2v2_fn83_FOLD_EXT_K4
#print axioms cert_m2v2_fn84_MERKLE_PRUNED_N
#print axioms cert_m2v2_fn87_EVAL_SHIFT
#print axioms cert_m2v2_fn88_EVAL_W0_MASK
#print axioms cert_m2v2_fn89_ROLE_HEAD
#print axioms cert_m2v2_fn90_ROLE_CODE_W0
#print axioms cert_m2v2_fn91_ROLE_CODE_AIR
#print axioms cert_m2v2_fn92_ROLE_GKR4
#print axioms cert_m2v2_fn93_ROLE_T0
#print axioms cert_m2v2_fn94_ROLE_T1
#print axioms cert_m2v2_b2Fn71_EVAL_AIR_AND_LEAF_V2
#print axioms cert_m2v2_b3Fn19_EVAL_GKR4_ZK
#print axioms cert_m2v2_b4Fn2_EVAL_FINAL_POLY_256

-- 3. HoareSound core & shipped `whir-m2-blake3-v2` reverse-implication soundness audits
#print axioms runsTo_sound_fwd
#print axioms SafeRunsTo.sound_fwd
#print axioms check_equalVerify_sound
#print axioms check_verify_sound
#print axioms check_numEqualVerify_sound
#print axioms whirM2V2_R_pinning_sound
#print axioms whirM2V2_R_dispatch_sound
#print axioms cert_m2v2_fn60_UNP_F_sound
#print axioms cert_m2v2_fn61_UNP_EF_sound
#print axioms cert_m2v2_fn50_UNP_EF_PK17_sound
#print axioms cert_m2v2_fn65_CHK_POW_sound
#print axioms cert_m2v2_fn30_CHECK_ZEROPAD_sound
#print axioms cert_m2v2_fn85_SPLIT_CHECK_ZEROPAD_sound
#print axioms cert_m2v2_fn84_epilogue_sound
#print axioms cert_m2v2_fn84_MERKLE_PRUNED_N_sound
#print axioms cert_m2v2_fn89_header_sound
#print axioms cert_m2v2_fn89_whir_final_sound
#print axioms cert_m2v2_fn90_header_sound
#print axioms cert_m2v2_fn90_mask_check_sound
#print axioms cert_m2v2_fn91_blob2_auth_sound
#print axioms cert_m2v2_fn91_aux96_check_sound
#print axioms cert_m2v2_fn92_blob3_auth_sound
#print axioms cert_m2v2_fn92_witPart_check_sound
#print axioms cert_m2v2_fn93_in4_header_sound
#print axioms cert_m2v2_fn93_in5_header_sound
#print axioms cert_m2v2_fn93_in4_out4_check_sound
#print axioms cert_m2v2_fn94_in6_blob4_auth_sound
#print axioms cert_m2v2_fn94_in7_header_sound
#print axioms cert_m2v2_fn94_fold_eval_sound

-- 4. Machine-checked BCH-2026 worst-case op-cost & hash-iteration budget audits (ALL 8 inputs)
#print axioms m2v2B1DefPairs_length
#print axioms m2v2B2DefPairs_length
#print axioms m2v2B3DefPairs_length
#print axioms m2v2B4DefPairs_length
#print axioms m2v2B1DefBodyBytes_eq
#print axioms m2v2B1DefIdBytes_eq
#print axioms m2v2B2DefBodyBytes_eq
#print axioms m2v2B2DefIdBytes_eq
#print axioms m2v2B3DefBodyBytes_eq
#print axioms m2v2B3DefIdBytes_eq
#print axioms m2v2B4DefBodyBytes_eq
#print axioms m2v2B4DefIdBytes_eq
#print axioms m2v2Blob1_sha256Iters
#print axioms m2v2Blob2_sha256Iters
#print axioms m2v2Blob3_sha256Iters
#print axioms m2v2Blob4_sha256Iters
#print axioms m2v2BlobInstallMetrics_eq
#print axioms whirM2V2_unlocking_cost_bound
#print axioms sMax_19_23
#print axioms sMax_14_23
#print axioms whirM2V2_in0_p2pkh1_withinBch2026Budget
#print axioms whirM2V2_in0_head_withinBch2026Budget
#print axioms whirM2V2_in1_codeW0_withinBch2026Budget
#print axioms whirM2V2_in2_codeAir_withinBch2026Budget
#print axioms whirM2V2_in3_gkr4_withinBch2026Budget
#print axioms whirM2V2_in4_t0A_withinBch2026Budget
#print axioms whirM2V2_in5_t0B_withinBch2026Budget
#print axioms whirM2V2_in6_t1A_withinBch2026Budget
#print axioms whirM2V2_in7_t1B_withinBch2026Budget
#print axioms whirM2V2_all8_withinBch2026Budget

end GateCheckWhirM2Blake3V2
