import LockedSpec
import CashVM.MiniVmV2Cert

/-!
# CheckMiniVmV2 — Immutable Harness-Import Comparator for `minivm-v2`

This file is the immutable gate comparator for shipped **`minivm-v2`**
(`stark/submission/general-program.open-system.bch-2026.128/minivm-v2`,
`8,904 B` deployed bytecode: `70 B` `R.hex` + `8,834 B` `blob1.hex`,
`4` inputs, `83 / 83` `OP_DEFINE` functions = 100.0%).

It hardcodes the exact cryptographic target parameters of shipped `minivm-v2`
(exact byte sizes and literal SHA-256 digests of both `R.hex` and `blob1.hex`,
4 inputs, dual-shard pad targets `4800 B` / `4352 B`), proves the locked
covenant-pinning (`LockedSpec.LockedCrossInputBinding 4`), 4-input dispatch,
bidirectional `iff`s, and 83/83 certification theorems against
`CashVM.MiniVmV2Cert`, and runs `#print axioms` on EVERY exported theorem.

The CI gate script (`verify-lean-gate.sh`) runs `lake env lean CheckMiniVmV2.lean`
and asserts that EVERY `#print axioms` line below contains ONLY standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound` — or no axioms).
-/

namespace GateCheckMiniVmV2

open CashVM
open CashVM.Hoare
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes
open CashVM.MiniVmV2Spec
open CashVM.MiniVmV2Cert

/-- Hardcoded immutable SHA-256 of shipped `minivm-v2/code/R.hex` (`70 B`):
    `8e12fe428d9a36c032fe2fa38f635b98f75193046a6427ef3456412f0cb9a5db`. -/
def lockedMiniVmV2RHash : ByteArray :=
  ByteArray.mk #[0x8e, 0x12, 0xfe, 0x42, 0x8d, 0x9a, 0x36, 0xc0,
                 0x32, 0xfe, 0x2f, 0xa3, 0x8f, 0x63, 0x5b, 0x98,
                 0xf7, 0x51, 0x93, 0x04, 0x6a, 0x64, 0x27, 0xef,
                 0x34, 0x56, 0x41, 0x2f, 0x0c, 0xb9, 0xa5, 0xdb]

/-- Hardcoded immutable SHA-256 of shipped `minivm-v2/code/blob1.hex` (`8,834 B`):
    `bf8e07e768543236ac6f0b5be3c0c7700c3896e081de63a87f9e1e9f11bdb58f`. -/
def lockedMiniVmV2CodeHash : ByteArray :=
  ByteArray.mk #[0xbf, 0x8e, 0x07, 0xe7, 0x68, 0x54, 0x32, 0x36,
                 0xac, 0x6f, 0x0b, 0x5b, 0xe3, 0xc0, 0xc7, 0x70,
                 0x0c, 0x38, 0x96, 0xe0, 0x81, 0xde, 0x63, 0xa8,
                 0x7f, 0x9e, 0x1e, 0x9f, 0x11, 0xbd, 0xb5, 0x8f]

set_option maxRecDepth 40000 in
/-- Locked target sizes & SHA-256 digests of BOTH shipped `R.hex` (70 B) and `blob1.hex` (8,834 B). -/
theorem miniVmV2_locked_artifacts :
    miniVmV2_R.size = 70 ∧
    miniVmV2_blob1.size = 8834 ∧
    Sha256.sha256 miniVmV2_R = lockedMiniVmV2RHash ∧
    Sha256.sha256 miniVmV2_blob1 = lockedMiniVmV2CodeHash := by
  refine ⟨miniVmV2_R_size, miniVmV2_blob1_size, ?_, ?_⟩
  · decide
  · rw [miniVmV2_sha256_blob1]; decide

/-- Locked 4-input covenant pinning & SHA-256 code-blob authentication check for shipped `minivm-v2`,
    matching `LockedSpec.LockedCrossInputBinding 4`. -/
theorem miniVmV2_covenant_pinning :
    ∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
      OkCfg cfg →
      0 < tx.inputs.size →
      (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV2_R) →
      AcceptsTx tx cfg fuel →
      LockedSpec.LockedCrossInputBinding 4 tx miniVmV2_R lockedMiniVmV2CodeHash := by
  intro tx cfg fuel hcfg hpos hlock0 hacc
  have hb := miniVmV2_R_e2e_pinning tx cfg fuel hcfg hpos hlock0 hacc
  rcases hb with ⟨hN4, hSrc4, hAllR, inp1, codeBlob, hIn1, _, _, _, _, hHash⟩
  have hCodeEq : miniVmV2_codeHash = lockedMiniVmV2CodeHash := by decide
  exact ⟨hN4, hSrc4, hAllR, inp1, codeBlob, hIn1, by rw [← hCodeEq]; exact hHash⟩

/-- Explicit end-to-end locked verifier certificate for shipped `minivm-v2` (83 / 83 functions, 8,904 / 8,904 B):
    locks exact artifact sizes & SHA-256 digests, `R.hex` & `blob1.hex` decoding, 4-input covenant
    pinning, 4-input role dispatch, all 4 bidirectional `iff`s (`UNP_F`, `UNP_EF`, `CHK_POW`,
    `ROLE_T0` dual-shard zero-pad), `ROLE_HEAD` `CTX` loop, all 3 top-level roles (`ROLE_HEAD`,
    `ROLE_CODE`, `ROLE_T0`), and key orchestrators (`EVAL_AIR`, `EVAL_W0`, `EVAL_SHIFT_T`,
    `SC_DEG8`, `EVAL_FINAL_MLE`, `MERKLE_PRUNED`, `FOLD_T0_BASE_K6`, `SQZ_Q_VERIFY`). -/
theorem miniVmV2_verified_cert :
    (miniVmV2_R.size = 70 ∧ miniVmV2_blob1.size = 8834 ∧
     Sha256.sha256 miniVmV2_R = lockedMiniVmV2RHash ∧
     Sha256.sha256 miniVmV2_blob1 = lockedMiniVmV2CodeHash) ∧
    (∀ (tx : Tx) (cfg : VmConfig) (fuel : Nat),
       OkCfg cfg → 0 < tx.inputs.size →
       (∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV2_R) →
       AcceptsTx tx cfg fuel →
       LockedSpec.LockedCrossInputBinding 4 tx miniVmV2_R lockedMiniVmV2CodeHash) ∧
    (∀ (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (sk : List ByteArray) (roleOps : Array Opcode)
       (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (_hidx : inputIdx < 4)
       (_hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV2_R)
       (u1Tail : ByteArray),
       (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x82, 0x22] ++ miniVmV2_blob1 ++ u1Tail →
       (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000 →
       decodeBytecode (mv2ExpectedRoleBody inputIdx) = some roleOps →
       RunsTo 315
         { ops := miniVmV2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
         { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
           controlStack := [
             .callFrame miniVmV2_blob1_ops 255 0,
             .callFrame miniVmV2_R_ops 33 0
           ],
           fnTable := miniVmV2_fnTable ++ [(ByteArray.mk #[0x81], miniVmV2_blob1)], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV2Table fn)
       (bs : ByteArray) (_hbsSz : bs.size = 8) (rest : List ByteArray) (fuel : Nat) (_hfuel : fuel ≥ 11),
       let st0 : VmState := {
         ops := mv2FnOps_67, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
         controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       let fin := runLoop fuel st0
       (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
         FpCanon (Int.ofNat (decodeNatLE bs.data.toList))) ∧
    (∀ (bs : ByteArray) (rest : List ByteArray) (tx : Tx) (idx : Nat) (cfg : VmConfig)
       (_hcfg : OkCfg cfg) (_hsz : bs.size = 24) (fuel : Nat) (_hfuel : fuel ≥ 24),
       let e := decodeEF3_24 bs
       let fin := evalOps v2FnOps_5 (bs :: rest) tx idx cfg fuel
       (fin.error = none ∧
        fin.stack = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) ↔
         e.canonical) ∧
    (∀ (tx : Tx) (idx : Nat) (_hidx : idx ≤ 10000) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (pad sibs x : ByteArray) (_hsibsSz : sibs.size ≤ 10000) (fuel : Nat) (_hfuel : fuel ≥ 19),
       let fin := evalOps v2RoleT0_zeroPad_ops [pad, sibs, x] tx idx cfg fuel
       (fin.error = none ∧ fin.stack = [sibs, x]) ↔ checkedZeroPadSpec (miniVmRoleT0PadTarget idx) sibs pad) ∧
    (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
       (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV2Table fn)
       (nonce state : ByteArray) (_hstSz : state.size ≤ 64) (_hnoSz : nonce.size ≤ 64)
       (bound : Int) (_hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (_hfuel : fuel ≥ 18),
       let h := chkPowNext state nonce
       let st0 : VmState := {
         ops := mv2FnOps_58, ip := 0, codeSep := 0,
         stack := encodeScriptNum bound :: nonce :: state :: rest,
         altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
       let fin := runLoop fuel st0
       (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound) ∧
    (miniVmV2_R.size = 70 ∧ miniVmV2_blob1.size = 8834 ∧
     Sha256.sha256 miniVmV2_blob1 = miniVmV2_codeHash ∧
     decodeBytecode miniVmV2_R = some miniVmV2_R_ops ∧
     decodeBytecode miniVmV2_blob1 = some miniVmV2_blob1_ops ∧
     decodeBytecode mv2FnBody_60 = some mv2FnOps_60 ∧
     decodeBytecode mv2FnBody_61 = some mv2FnOps_61 ∧
     decodeBytecode mv2FnBody_62 = some mv2FnOps_62 ∧
     decodeBytecode mv2FnBody_80 = some mv2FnOps_80 ∧
     decodeBytecode mv2FnBody_81 = some mv2FnOps_81 ∧
     decodeBytecode mv2FnBody_79 = some mv2FnOps_79 ∧
     decodeBytecode mv2FnBody_78 = some mv2FnOps_78 ∧
     decodeBytecode mv2FnBody_82 = some mv2FnOps_82 ∧
     decodeBytecode mv2FnBody_70 = some v2FnOps_99 ∧
     decodeBytecode mv2FnBody_73 = some mv2FnOps_73 ∧
     decodeBytecode mv2FnBody_76 = some v2FnOps_105 ∧
     (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
        (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV2Table fn)
        (cs : Nat) (ctrl : List ControlEntry) (_hact : executionIsActive ctrl = true)
        (pub96 prog320 phead shared : ByteArray) (w : MiniVmRoleHeadWitness) (alt : List ByteArray),
        MiniVmRoleHeadValid tx pub96 prog320 phead shared w →
        ∃ cost, RunsTo cost
          { ops := mv2FnOps_60, ip := 0, codeSep := cs,
            stack := [shared, phead, prog320, pub96], altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_60, ip := mv2FnOps_60.size, codeSep := cs,
            stack := [encodeScriptNum 1], altStack := alt,
            controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }) ∧
     (FnSpec mv2FnOps_61 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
       OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 48337 ∧ altOut = alt ∧ fnOut = fn ∧
       ∃ (aux48 codeBlob : ByteArray),
         MiniVmRoleCodeValidV2 tx aux48 ∧
         sin = [aux48, codeBlob] ∧
         sout = [encodeScriptNum 1])) ∧
     (∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (_hcfg : OkCfg cfg)
        (fn : List (ByteArray × ByteArray)) (_htbl : HasMiniVmV2Table fn)
        (cs : Nat) (ctrl : List ControlEntry) (_hact : executionIsActive ctrl = true)
        (pad sibs leaves : ByteArray) (alt : List ByteArray),
        MiniVmRoleT0Valid tx idx pad sibs leaves →
        ∃ cost, RunsTo cost
          { ops := mv2FnOps_62, ip := 0, codeSep := cs, stack := [pad, sibs, leaves],
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_62, ip := mv2FnOps_62.size, codeSep := cs, stack := [encodeScriptNum 1],
            altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none })) :=
  ⟨miniVmV2_locked_artifacts,
   miniVmV2_covenant_pinning,
   fun tx inputIdx cfg hcfg sk roleOps hN4 hSrc4 hidx hAllR u1Tail hU1 hU1Sz hdecRole =>
     miniVmV2_R_e2e_dispatch tx inputIdx cfg hcfg sk roleOps hN4 hSrc4 hidx hAllR u1Tail hU1 hU1Sz hdecRole,
   cert_mv2_fn67_UNP_F_iff,
   cert_mv2_fn7_UNP_EF_iff,
   cert_mv2_roleT0_checked_zero_pad_iff,
   cert_mv2_fn58_CHK_POW_iff,
   miniVmV2_full_83_certification⟩

-- ============================================================
-- Immutable Gate Axiom Audits (parsed & enforced by verify-lean-gate.sh)
-- Every exported `minivm-v2` theorem (pinning, dispatch, iff, summary,
-- and ALL 83/83 `OP_DEFINE` functions `fn0`..`fn82`).
-- ============================================================
#print axioms miniVmV2_locked_artifacts
#print axioms miniVmV2_covenant_pinning
#print axioms miniVmV2_verified_cert
#print axioms miniVmV2_shipped_certification_summary
#print axioms miniVmV2_full_83_certification
#print axioms miniVmV2_R_size
#print axioms miniVmV2_blob1_size
#print axioms miniVmV2_sha256_blob1
#print axioms miniVmV2_decode_R
#print axioms miniVmV2_decode_blob1
#print axioms miniVmV2_R_e2e_pinning
#print axioms miniVmV2_blob1_install_table
#print axioms miniVmV2_blob1_dispatch
#print axioms miniVmV2_R_e2e_dispatch
#print axioms cert_mv2_roleT0_checked_zero_pad_iff
#print axioms cert_mv2_roleHead_CTX_loop
#print axioms cert_mv2_fn0_GET_EF
#print axioms cert_mv2_fn1_MULE
#print axioms cert_mv2_fn2_ADDE
#print axioms cert_mv2_fn3_PK_EF
#print axioms cert_mv2_fn4_UNPF_FAST
#print axioms cert_mv2_fn5_SUBE
#print axioms cert_mv2_fn6_ONE_M
#print axioms cert_mv2_fn7_UNP_EF
#print axioms cert_mv2_fn7_UNP_EF_iff
#print axioms cert_mv2_fn8_ACC_STEP
#print axioms cert_mv2_fn9_UNPK_SK
#print axioms cert_mv2_fn10_QUAD_STEP
#print axioms cert_mv2_fn11_MUL_COL17_PK
#print axioms cert_mv2_fn12_PAIRK
#print axioms cert_mv2_fn13_SQE
#print axioms cert_mv2_fn14_UNP_U64_RAW
#print axioms cert_mv2_fn15_P_CONST
#print axioms cert_mv2_fn16_COLSK
#print axioms cert_mv2_fn17_CANON17
#print axioms cert_mv2_fn18_MULF
#print axioms cert_mv2_fn19_SQZ_EF
#print axioms cert_mv2_fn20_COLW_STEP
#print axioms cert_mv2_fn21_SHL_136
#print axioms cert_mv2_fn22_AIR_GET_RES_PICK
#print axioms cert_mv2_fn23_SLICE_24
#print axioms cert_mv2_fn24_MK_POW_ENTRY
#print axioms cert_mv2_fn25_MUL_MOD_P_STEP
#print axioms cert_mv2_fn26_PACK17_HORNER_PART
#print axioms cert_mv2_fn27_ADD_MOD_P_ROT2
#print axioms cert_mv2_fn28_AIR_ACC_ISZOP
#print axioms cert_mv2_fn29_SWAP_PK24_TO_17
#print axioms cert_mv2_fn30_SPLIT_ROLL6_OBS
#print axioms cert_mv2_fn31_UNP_ADD_DUP3_MUL
#print axioms cert_mv2_fn32_AIR_GET_RES_SUB_VALDST
#print axioms cert_mv2_fn33_MUL_MOD_P_5X
#print axioms cert_mv2_fn34_OBS
#print axioms cert_mv2_fn35_EXPAND_EQ
#print axioms cert_mv2_fn36_EQ_STEP
#print axioms cert_mv2_fn37_AIR_BOOL_CHK
#print axioms cert_mv2_fn38_EXPAND_EQ_BYTES
#print axioms cert_mv2_fn39_EQ_FOLD_LOOP
#print axioms cert_mv2_fn40_READ_HEAD_EVAL_SLICE
#print axioms cert_mv2_fn41_CHK_U64_LOOP
#print axioms cert_mv2_fn42_AIR_SUB_IMM_MUL_ADD
#print axioms cert_mv2_fn43_AIR_SUB_VALSRC_MUL_ADD
#print axioms cert_mv2_fn44_ALT_DRAIN_SENTINEL
#print axioms cert_mv2_fn45_SC_DEG2_WRAP
#print axioms cert_mv2_fn46_SWAP_SPLIT24_OBS_SQZ
#print axioms cert_mv2_fn47_UNP_3X_U64_ALT
#print axioms cert_mv2_fn48_SPLIT_PAIR_EQ_STEP
#print axioms cert_mv2_fn49_SPLIT_UNP_MUL_ADD_EQ
#print axioms cert_mv2_fn50_AIR_MUL_ACC_ISOP11_AUX
#print axioms cert_mv2_fn51_ALT2_UNP_COLSK_ACCUM
#print axioms cert_mv2_fn52_READ_IN1_AUX48
#print axioms cert_mv2_fn53_AIR_ACC_OP32
#print axioms cert_mv2_fn54_READ_HEAD_SHARED
#print axioms cert_mv2_fn55_MUL2_MOD_P
#print axioms cert_mv2_fn56_AIR_HORNER_BIT
#print axioms cert_mv2_fn57_AIR_STATE_LOOP
#print axioms cert_mv2_fn58_CHK_POW
#print axioms cert_mv2_fn58_CHK_POW_iff
#print axioms cert_mv2_fn59_P_PK
#print axioms cert_mv2_fn60_ROLE_HEAD
#print axioms cert_mv2_fn61_ROLE_CODE
#print axioms cert_mv2_fn62_ROLE_T0
#print axioms cert_mv2_fn63_PK24_HEAD_LOOP
#print axioms cert_mv2_fn64_DOT_EF_8
#print axioms cert_mv2_fn65_SC_DEG2
#print axioms cert_mv2_fn66_MULE_PK
#print axioms cert_mv2_fn67_UNP_F
#print axioms cert_mv2_fn67_UNP_F_iff
#print axioms cert_mv2_fn68_MK_POW
#print axioms cert_mv2_fn69_POW5
#print axioms cert_mv2_fn70_MERKLE_PRUNED
#print axioms cert_mv2_fn71_MUL_COL17_CANON
#print axioms cert_mv2_fn71_MUL_COL17_CANON_packed
#print axioms cert_mv2_fn72_T0_FOLD4
#print axioms cert_mv2_fn73_FOLD_T0_BASE_K6
#print axioms cert_mv2_fn74_PACK_FP
#print axioms cert_mv2_fn75_FINAL_EVAL
#print axioms cert_mv2_fn76_SQZ_Q_VERIFY
#print axioms cert_mv2_fn77_ACCUM_COL17_LOOP
#print axioms cert_mv2_fn78_SC_DEG8
#print axioms cert_mv2_fn79_EVAL_SHIFT_T
#print axioms cert_mv2_fn80_EVAL_AIR
#print axioms cert_mv2_fn81_EVAL_W0
#print axioms cert_mv2_fn82_EVAL_FINAL_MLE

end GateCheckMiniVmV2
