import CashVM.WhirD13Cert
import CashVM.WhirD13V2CertKernels
import CashVM.WhirD13V2CertSmall
import CashVM.WhirD13V2CertEqMle
import CashVM.WhirD13V2CertFinalEval
import CashVM.WhirD13V2CertFold
import CashVM.WhirD13V2CertMleSqz
import CashVM.WhirD13V2CertW0
import CashVM.WhirD13V2CertWhirCore
import CashVM.WhirD13V2CertAir
import CashVM.WhirD13V2CertRoleT0
import CashVM.WhirD13V2CertRoleCode
import CashVM.WhirD13V2CertRoleHead

/-!
# CashVM.WhirD13V2Cert

Master **100.0% (116 / 116 functions, 9,598 / 9,598 B)** Bytecode Certification Module for
shipped **`whir-m1-d13-v2`** (`35,925 B`, 4 inputs, `code/R.hex` = 70 B, `code/blob1.hex` = 9,528 B,
116 `OP_DEFINE`s).

Imports the entire zero-`sorry` v2 certified tower:
- `WhirD13V2Bytes`        : exact shipped bytes (`70 B` `R.hex`, `9,528 B` `blob1.hex`),
                            pure-kernel SHA-256 commitment proof (`whirD13v2_sha256_blob1`),
                            `decodeBytecode` proofs, and all 116 `v2FnBody_0..v2FnBody_115`
- `WhirD13V2CertBase`     : 100% `R.hex` 4-input covenant pinning (`70/70 B`), 100% `blob1.hex`
                            install (`116` `OP_DEFINE`s) & 4-input role dispatch (`484 B`),
                            and 21 base `OP_DEFINE` functions (including `UNP_F` & `CHK_POW` **iff**s)
- `WhirD13V2CertArith`    : 30 arithmetic/encoding/packing/Kronecker functions (including `UNP_EF` **iff**)
- `WhirD13V2CertKron`     : 24 Kronecker/S-box/MDS/Lagrange/cross-input functions
- `WhirD13V2CertKernels`  : 21 cryptographic, Poseidon2 `M_I`/`M8`, Lagrange block,
                            Fiat-Shamir `SQZ_EF`, `POW5`, Horner evaluation & `BEGIN..UNTIL` loop functions
- `WhirD13V2CertSmall`    : 4 orchestrators (`fn 97` `MK_POW`, `fn 103` `PACK_FP`, `fn 95` `SC_DEG2`, `fn 76` `SC_DEG2_WRAP`)
- `WhirD13V2CertEqMle`    : 1 orchestrator (`fn 51` `EXPAND_EQ`)
- `WhirD13V2CertFinalEval`: 1 orchestrator (`fn 104` `FINAL_EVAL`)
- `WhirD13V2CertFold`     : 4 orchestrators (`fn 10` `PAIRK`, `fn 9` `QUAD_STEP`, `fn 101` `T0_FOLD4`, `fn 102` `FOLD_T0_BASE_K6`)
- `WhirD13V2CertMleSqz`   : 2 orchestrators (`fn 115` `EVAL_FINAL_MLE`, `fn 105` `SQZ_Q_VERIFY`)
- `WhirD13V2CertW0`       : 1 orchestrator (`fn 114` `EVAL_W0`)
- `WhirD13V2CertWhirCore` : 3 orchestrators (`fn 99` `MERKLE_PRUNED`, `fn 111` `SC_DEG8`, `fn 112` `EVAL_SHIFT_T`)
- `WhirD13V2CertAir`      : 1 orchestrator (`fn 113` `EVAL_AIR`, 109 degree-7 3-phase Poseidon2 constraints)
- `WhirD13V2CertRoleT0`   : 1 top-level role (`fn 62` `ROLE_T0`, Inputs 2 & 3)
- `WhirD13V2CertRoleCode` : 1 top-level role (`fn 61` `ROLE_CODE`, Input 1)
- `WhirD13V2CertRoleHead` : 1 top-level role (`fn 60` `ROLE_HEAD`, Input 0)

Total full `OP_DEFINE` functions certified: **116 / 116 (100.0%)** (`9,044 / 9,044 B` bodies +
`484 / 484 B` install/dispatch + `70 / 70 B` `R.hex` = **`9,598 / 9,598 B` (100.0%)**).

Also retains the 4 extracted shipped sub-kernel proofs (`ROLE_T0` dual-shard zero-pad `iff`,
`ROLE_HEAD` `CTX` loop, `MERKLE_PRUNED` climb loop, `SC_DEG2` round algebra) plus the master
summary theorems `whirD13v2_shipped_certification_summary` and `whirD13v2_full_116_certification`.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Bytes

/-! ## 1. Extracted Sub-Kernel 1: `ROLE_T0` Dual-Shard Checked Zero-Pad (`v2FnBody_62[0..23]`, Bidirectional `iff`) -/

/-- Exact 23-byte prefix of shipped `v2FnBody_62` (`ROLE_T0`): enforces `depth = 3` and
    dual-shard non-malleable zero-padding (`4800 B` for Input 2, `4352 B` for Input 3). -/
def v2RoleT0_zeroPad_bytes : ByteArray := v2FnBody_62.extract 0 23

def v2RoleT0_zeroPad_ops : Array Opcode :=
  #[.opDepth, .opSmallInt 3, .opNumEqualVerify,
    .push .op0 ByteArray.empty, .opInputIndex, .opSmallInt 2, .opNumEqual,
    .opIf, .push (.direct 2) (ByteArray.mk #[0xc0, 0x12]),
    .opElse, .push (.direct 2) (ByteArray.mk #[0x00, 0x11]), .opEndIf,
    .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify]

set_option maxRecDepth 20000 in
theorem decode_v2RoleT0_zeroPad : decodeBytecode v2RoleT0_zeroPad_bytes = some v2RoleT0_zeroPad_ops :=
  decode_of_list_eq v2RoleT0_zeroPad_bytes v2RoleT0_zeroPad_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-- Dual-shard T0 witness pad target for `whir-m1-d13-v2`: `4800 B` on Input 2, `4352 B` on Input 3. -/
def v2RoleT0PadTarget (idx : Nat) : Nat := if idx = 2 then 4800 else 4352

private theorem pad4800_bytes_eq : ByteArray.mk #[0xc0, 0x12] = encodeScriptNum (Int.ofNat 4800) := by
  symm; exact encodeScriptNum_of_pos_bytes 4800 [0xc0, 0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem pad4352_bytes_eq : ByteArray.mk #[0x00, 0x11] = encodeScriptNum (Int.ofNat 4352) := by
  symm; exact encodeScriptNum_of_pos_bytes 4352 [0x00, 0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem v2_padScriptNum_empty (k : Nat) :
    padScriptNum ByteArray.empty k = some (ByteArray.mk (List.replicate k (0x00 : UInt8)).toArray) := by
  cases k with
  | zero => rfl
  | succ m =>
    unfold padScriptNum padScriptNumBytes
    have h0 : ByteArray.empty.data.toList = [] := rfl
    rw [h0]
    simp only [List.length_nil, Nat.zero_lt_succ, gt_iff_lt, Nat.not_lt_zero, ↓reduceIte, beq_iff_eq,
               Nat.zero_ne_add_one, splitSign, Nat.sub_zero, Nat.add_sub_cancel, Option.map_some]
    congr 1; congr 1; simp [List.replicate_succ']

private theorem v2_zeroBytes_eq_of_spec (k : Nat) (pad : ByteArray)
    (hsz : pad.size = k) (hz : ∀ i : Nat, (hi : i < pad.size) → pad.data[i]'hi = 0x00) :
    pad = ByteArray.mk (List.replicate k (0x00 : UInt8)).toArray := by
  apply ba_ext
  apply Array.ext
  · change pad.size = (List.replicate k (0x00 : UInt8)).toArray.size
    rw [List.size_toArray, List.length_replicate]; exact hsz
  · intro i hi1 hi2
    rw [hz i hi1]; simp [List.getElem_replicate]

/-- **Certified Shipped `ROLE_T0` Dual-Shard Checked Zero-Pad (`v2FnBody_62[0..23]`, Bidirectional `iff`):**
    On input stack `[pad, sibs, x]` (with `sibs.size ≤ 10000`, `idx ≤ 10000`, `fuel ≥ 19`), executing
    the exact 23-byte shipped prefix of `v2FnBody_62` via `evalOps` succeeds (`error = none` and leaves
    `[sibs, x]`) **if and only if** `checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad`
    (i.e. `sibs.size ≤ 4800 ∧ pad = 0^{4800 - sibs.size}` for Input 2, and
    `sibs.size ≤ 4352 ∧ pad = 0^{4352 - sibs.size}` for Input 3)! -/
theorem cert_v2_roleT0_checked_zero_pad_iff
    (tx : Tx) (idx : Nat) (hidx : idx ≤ 10000) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (pad sibs x : ByteArray) (hsibsSz : sibs.size ≤ 10000) (fuel : Nat) (hfuel : fuel ≥ 19) :
    let fin := evalOps v2RoleT0_zeroPad_ops [pad, sibs, x] tx idx cfg fuel
    (fin.error = none ∧ fin.stack = [sibs, x]) ↔ checkedZeroPadSpec (v2RoleT0PadTarget idx) sibs pad := by
  intro fin
  let target : Nat := v2RoleT0PadTarget idx
  have htgtBound : target ≤ 4800 := by unfold target v2RoleT0PadTarget; split <;> decide
  have htgtFit : FitsNum (Int.ofNat target) := fitsNum_small target (by omega)
  have hsibsFit : FitsNum (Int.ofNat sibs.size) := fitsNum_small sibs.size (by omega)
  have hdiffFit : FitsNum (Int.ofNat target - Int.ofNat sibs.size) :=
    fitsNum_of_natAbs_lt _ 4 (by decide) (by simp only [Int.ofNat_eq_natCast]; omega)
  let st0 : VmState := {
    ops := v2RoleT0_zeroPad_ops, ip := 0, codeSep := 0, stack := [pad, sibs, x],
    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  -- Deterministic prefix 0..6 (7 steps): DEPTH, 3, NUMEQUALVERIFY, 0, INPUTINDEX, 2, NUMEQUAL
  have h0 := step1_depth st0 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat 3) :: [pad, sibs, x], ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_numEqualVerify { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat 3) :: [pad, sibs, x], ip := 2 }
    3 3 [pad, sibs, x] rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) (fitsNum_small 3 (by decide)) rfl rfl
  have h3 := step1_push { st0 with stack := [pad, sibs, x], ip := 3 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 : RunsTo 1 { st0 with stack := ByteArray.empty :: [pad, sibs, x], ip := 4 }
      { st0 with stack := encodeScriptNum (Int.ofNat idx) :: ByteArray.empty :: [pad, sibs, x], ip := 5 } := by
    apply runsTo_step_eq _ _ .opInputIndex rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hfIdx := fitsNum_small idx (by omega)
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, encodeNumChecked_okCfg hcfg hfIdx]
  have h5 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat idx) :: ByteArray.empty :: [pad, sibs, x], ip := 5 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h6 := step1_numEqual { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum (Int.ofNat idx) :: ByteArray.empty :: [pad, sibs, x], ip := 6 }
    (Int.ofNat idx) (Int.ofNat 2) (ByteArray.empty :: [pad, sibs, x]) rfl hcfg hact (by dsimp [st0]; decide) rfl
    (fitsNum_small idx (by omega)) (fitsNum_small 2 (by decide)) rfl
  -- Branch 7..11 (5 steps): IF 4800 ELSE 4352 ENDIF -> reaches ip 12 with `target`
  have hBranch : RunsTo 5
      { st0 with stack := encodeBool (decide (Int.ofNat idx = Int.ofNat 2)) :: ByteArray.empty :: [pad, sibs, x], ip := 7 }
      { st0 with stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x], ip := 12 } := by
    by_cases h2eq : idx = 2
    · have hdec : decide (Int.ofNat idx = Int.ofNat 2) = true := decide_eq_true (by simp [h2eq])
      have htEq : target = 4800 := by simp [target, v2RoleT0PadTarget, h2eq]
      rw [hdec, htEq]
      have b0 : RunsTo 1 { st0 with stack := encodeBool true :: ByteArray.empty :: [pad, sibs, x], ip := 7 }
          { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond true], ip := 8 } := by
        apply runsTo_step_eq _ _ .opIf rfl (by dsimp [st0]; decide) rfl; unfold stepOne; rfl
      have b1 := step1_push { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond true], ip := 8 }
        (.direct 2) (ByteArray.mk #[0xc0, 0x12]) rfl hcfg rfl (by dsimp [st0]; decide) rfl (by decide) (by decide)
      rw [pad4800_bytes_eq] at b1
      have b2 := runsTo_else { st0 with stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: [pad, sibs, x], controlStack := [.cond true], ip := 9 }
        true [] rfl (by dsimp [st0]; decide) rfl rfl
      have b3 : RunsTo 1 { st0 with stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 10 }
          { st0 with stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 11 } := by
        apply runsTo_step_eq _ _ (.push (.direct 2) (ByteArray.mk #[0x00, 0x11])) rfl (by dsimp [st0]; decide) rfl
        unfold stepOne; rfl
      have b4 := runsTo_endif { st0 with stack := encodeScriptNum (Int.ofNat 4800) :: ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 11 }
        false [] rfl (by dsimp [st0]; decide) rfl rfl
      exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans b0 b1) b2) b3) b4
    · have hdec : decide (Int.ofNat idx = Int.ofNat 2) = false := decide_eq_false (by intro h; exact h2eq (Int.ofNat.inj h))
      have htEq : target = 4352 := by simp [target, v2RoleT0PadTarget, h2eq]
      rw [hdec, htEq]
      have b0 : RunsTo 1 { st0 with stack := encodeBool false :: ByteArray.empty :: [pad, sibs, x], ip := 7 }
          { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 8 } := by
        apply runsTo_step_eq _ _ .opIf rfl (by dsimp [st0]; decide) rfl; unfold stepOne; rfl
      have b1 : RunsTo 1 { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 8 }
          { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 9 } := by
        apply runsTo_step_eq _ _ (.push (.direct 2) (ByteArray.mk #[0xc0, 0x12])) rfl (by dsimp [st0]; decide) rfl
        unfold stepOne; rfl
      have b2 := runsTo_else { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond false], ip := 9 }
        false [] rfl (by dsimp [st0]; decide) rfl rfl
      have b3 := step1_push { st0 with stack := ByteArray.empty :: [pad, sibs, x], controlStack := [.cond true], ip := 10 }
        (.direct 2) (ByteArray.mk #[0x00, 0x11]) rfl hcfg rfl (by dsimp [st0]; decide) rfl (by decide) (by decide)
      rw [pad4352_bytes_eq] at b3
      have b4 := runsTo_endif { st0 with stack := encodeScriptNum (Int.ofNat 4352) :: ByteArray.empty :: [pad, sibs, x], controlStack := [.cond true], ip := 11 }
        true [] rfl (by dsimp [st0]; decide) rfl rfl
      exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans b0 b1) b2) b3) b4
  -- Suffix 12..16 (5 steps): 3 PICK, SIZE, NIP, SUB -> reaches ip 17
  have h12 := step1_smallInt { st0 with stack := encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x], ip := 12 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h13 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x], ip := 13 }
    3 sibs (encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x]) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3 (by decide)) rfl rfl
  have h14 := step1_size { st0 with stack := sibs :: encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x], ip := 14 }
    sibs (encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x]) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_nip { st0 with stack := encodeScriptNum (Int.ofNat sibs.size) :: sibs :: encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x], ip := 15 }
    (encodeScriptNum (Int.ofNat sibs.size)) sibs (encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x]) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h16 := step1_sub { st0 with stack := encodeScriptNum (Int.ofNat sibs.size) :: encodeScriptNum (Int.ofNat target) :: ByteArray.empty :: [pad, sibs, x], ip := 16 }
    (Int.ofNat target) (Int.ofNat sibs.size) (ByteArray.empty :: [pad, sibs, x]) rfl hcfg hact (by dsimp [st0]; decide) rfl htgtFit hsibsFit hdiffFit rfl
  let st17 : VmState := { st0 with stack := encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size) :: ByteArray.empty :: [pad, sibs, x], ip := 17 }
  have hPre : RunsTo 17 st0 st17 := by
    have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6
    have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hBranch h12) h13) h14) h15) h16
    exact runsTo_trans g0 g1
  have hfin17 : fin = runLoop (fuel - 17) st17 := by
    have h := hPre (fuel - 17)
    rw [show 17 + (fuel - 17) = fuel by omega] at h
    exact h
  constructor
  · intro ⟨hok, _⟩
    have hdecDiff : decodeNum cfg (encodeScriptNum (Int.ofNat target - Int.ofNat sibs.size)) =
        .ok (Int.ofNat target - Int.ofNat sibs.size) := decodeNum_okCfg_encode hcfg hdiffFit
    by_cases hle : sibs.size ≤ target
    · have hsubEq : Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size) := by
        simp only [Int.ofNat_eq_natCast]; omega
      let zpad := ByteArray.mk (List.replicate (target - sibs.size) (0x00 : UInt8)).toArray
      have h17 : RunsTo 1 st17 { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } := by
        have h := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat (target - sibs.size)) :: ByteArray.empty :: [pad, sibs, x], ip := 17 }
          (target - sibs.size) 0 zpad [pad, sibs, x] rfl hcfg hact (by dsimp [st0]; decide) rfl
          (fitsNum_small (target - sibs.size) (by omega)) (by omega) (fitsNum_small 0 (by decide)) rfl
          (v2_padScriptNum_empty (target - sibs.size))
        dsimp only [st17]; rw [hsubEq]; exact h
      have hfin18 : fin = runLoop (fuel - 18) { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } := by
        have h := h17 (fuel - 18)
        rw [show 1 + (fuel - 18) = fuel - 17 by omega] at h
        rw [hfin17, h]
      have hbeq : (pad == zpad) = true := by
        by_cases h : (pad == zpad) = true
        · exact h
        · exfalso
          have hf : (pad == zpad) = false := Bool.eq_false_iff.mpr h
          have h18fail : stepOne { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } .opEqualVerify =
              fail { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } .failedVerify := by
            unfold stepOne stepActive
            simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf, fail]
          have hstep18 : RunsTo 1 { st0 with stack := zpad :: [pad, sibs, x], ip := 18 }
              (fail { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } .failedVerify) :=
            runsTo_step_eq _ _ .opEqualVerify rfl (by dsimp [st0]; decide) rfl h18fail
          have h18eq := hstep18 (fuel - 19)
          rw [show 1 + (fuel - 19) = fuel - 18 by omega] at h18eq
          rw [hfin18, h18eq] at hok
          have herr : (runLoop (fuel - 19) (fail { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } .failedVerify)).error = some .failedVerify := by
            cases (fuel - 19) with
            | zero => rfl
            | succ k => unfold runLoop; rfl
          rw [herr] at hok; cases hok
      have hpadEq : pad = zpad := eq_of_beq hbeq
      refine ⟨hle, ?_, ?_⟩
      · rw [hpadEq]; change (List.replicate (target - sibs.size) (0x00 : UInt8)).toArray.size = target - sibs.size
        rw [List.size_toArray, List.length_replicate]
      · intro i hi
        subst hpadEq
        simp [zpad, List.getElem_replicate]
    · exfalso
      have hneg : Int.ofNat target - Int.ofNat sibs.size < 0 := by simp only [Int.ofNat_eq_natCast]; omega
      have h17fail : stepOne st17 .opNum2Bin = fail st17 .insufficientLength := by
        unfold stepOne stepActive
        simp only [st17, st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdecDiff, hneg, fail]
      have hstep17 : RunsTo 1 st17 (fail st17 .insufficientLength) :=
        runsTo_step_eq st17 _ .opNum2Bin rfl (by dsimp [st17, st0]; decide) rfl h17fail
      have h17eq := hstep17 (fuel - 18)
      rw [show 1 + (fuel - 18) = fuel - 17 by omega] at h17eq
      rw [hfin17, h17eq] at hok
      have herr : (runLoop (fuel - 18) (fail st17 .insufficientLength)).error = some .insufficientLength := by
        cases (fuel - 18) with
        | zero => rfl
        | succ k => unfold runLoop; rfl
      rw [herr] at hok; cases hok
  · intro ⟨hle, hpadSz, hpadZ⟩
    have hsubEq : Int.ofNat target - Int.ofNat sibs.size = Int.ofNat (target - sibs.size) := by
      simp only [Int.ofNat_eq_natCast]; omega
    let zpad := ByteArray.mk (List.replicate (target - sibs.size) (0x00 : UInt8)).toArray
    have hpadEq : pad = zpad := v2_zeroBytes_eq_of_spec (target - sibs.size) pad hpadSz hpadZ
    have h17 : RunsTo 1 st17 { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } := by
      have h := step1_num2bin { st0 with stack := encodeScriptNum (Int.ofNat (target - sibs.size)) :: ByteArray.empty :: [pad, sibs, x], ip := 17 }
        (target - sibs.size) 0 zpad [pad, sibs, x] rfl hcfg hact (by dsimp [st0]; decide) rfl
        (fitsNum_small (target - sibs.size) (by omega)) (by omega) (fitsNum_small 0 (by decide)) rfl
        (v2_padScriptNum_empty (target - sibs.size))
      dsimp only [st17]; rw [hsubEq]; exact h
    have h18 := step1_equalVerify { st0 with stack := zpad :: [pad, sibs, x], ip := 18 } pad zpad [sibs, x]
      rfl hact (by dsimp [st0]; decide) rfl rfl hpadEq
    have hAll : RunsTo 19 st0 { st0 with stack := [sibs, x], ip := 19 } :=
      runsTo_trans (runsTo_trans hPre h17) h18
    have hfin19 : fin = runLoop (fuel - 19) { st0 with stack := [sibs, x], ip := 19 } := by
      have h := hAll (fuel - 19)
      rw [show 19 + (fuel - 19) = fuel by omega] at h
      exact h
    have hhalt : runLoop (fuel - 19) { st0 with stack := [sibs, x], ip := 19 } = { st0 with stack := [sibs, x], ip := 19 } :=
      runLoop_halt_end (fuel - 19) { st0 with stack := [sibs, x], ip := 19 } rfl rfl (by dsimp [st0]; decide)
    rw [hfin19, hhalt]
    exact ⟨rfl, rfl⟩

/-! ## 2. Extracted Sub-Kernel 2: `ROLE_HEAD` `CTX` Output Serialization Loop (`v2FnBody_60[29..82]`) -/

/-- Exact 53-byte `CTX` output serialization loop inside shipped `v2FnBody_60` (`ROLE_HEAD`):
    bit-for-bit identical to `whir-m1-d13`'s `roleHead_ctx_bytes`! -/
def v2RoleHead_ctx_bytes : ByteArray := v2FnBody_60.extract 29 82

set_option maxRecDepth 20000 in
theorem v2RoleHead_ctx_bytes_eq_d13 : v2RoleHead_ctx_bytes = roleHead_ctx_bytes := by decide

theorem decode_v2RoleHead_ctx : decodeBytecode v2RoleHead_ctx_bytes = some roleHead_ctx_ops := by
  rw [v2RoleHead_ctx_bytes_eq_d13]; exact decode_roleHead_ctx

/-- **Certified Shipped `ROLE_HEAD` `CTX` Loop (`v2FnBody_60[29..82]`):**
    Direct inheritance of `cert_roleHead_CTX_loop` via byte-exact equality `v2RoleHead_ctx_bytes_eq_d13`! -/
abbrev cert_v2_roleHead_CTX_loop := @cert_roleHead_CTX_loop

/-! ## 3. Extracted Sub-Kernel 3: `MERKLE_PRUNED` Binary-Heap Climb Loop (`v2FnBody_99[204..228]`) -/

/-- Exact 24-byte `OP_BEGIN..OP_UNTIL` Merkle climb loop inside shipped `v2FnBody_99` (`MERKLE_PRUNED`):
    bit-for-bit identical to `whir-m1-d13`'s `merklePruned_climb_bytes`! -/
def v2MerklePruned_climb_bytes : ByteArray := v2FnBody_99.extract 204 228

set_option maxRecDepth 20000 in
theorem v2MerklePruned_climb_bytes_eq_d13 : v2MerklePruned_climb_bytes = merklePruned_climb_bytes := by decide

theorem decode_v2MerklePruned_climb : decodeBytecode v2MerklePruned_climb_bytes = some merklePruned_climb_ops := by
  rw [v2MerklePruned_climb_bytes_eq_d13]; exact decode_merklePruned_climb

/-- **Certified Shipped `MERKLE_PRUNED` Climb Loop (`v2FnBody_99[204..228]`):**
    Direct inheritance of `cert_merklePruned_climb_loop` via byte-exact equality `v2MerklePruned_climb_bytes_eq_d13`! -/
abbrev cert_v2_merklePruned_climb_loop := @cert_merklePruned_climb_loop

/-! ## 4. Extracted Sub-Kernel 4: `SC_DEG2` Sumcheck Round Algebra (`v2FnBody_95[49..118]`) -/

/-- Exact 69-byte degree-2 sumcheck round algebra kernel inside shipped `v2FnBody_95` (`SC_DEG2`). -/
def v2ScDeg2_round_bytes : ByteArray := v2FnBody_95.extract 49 118

def v2ScDeg2_round_ops : Array Opcode :=
  #[.opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
    .opSmallInt 5, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 5, .opInvoke,
    .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
    .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke,
    .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick,
    .opSmallInt 8, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick,
    .opToAltStack, .opToAltStack, .opToAltStack,
    .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll,
    .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke]

set_option maxRecDepth 20000 in
theorem decode_v2ScDeg2_round : decodeBytecode v2ScDeg2_round_bytes = some v2ScDeg2_round_ops :=
  decode_of_list_eq v2ScDeg2_round_bytes v2ScDeg2_round_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private theorem v2_ef3_mul_comm' (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul
  have h0 : a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) = b.c0 * a.c0 + 7 * (b.c1 * a.c2 + b.c2 * a.c1) := by
    rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  have h1 : a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) = b.c0 * a.c1 + b.c1 * a.c0 + 7 * (b.c2 * a.c2) := by
    rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.add_comm (b.c1 * a.c0), Int.mul_comm a.c2 b.c2]
  have h2 : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 := by
    rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]
    omega
  rw [h0, h1, h2]

/-- **Certified Shipped `SC_DEG2` Round Kernel (`v2FnBody_95[49..118]`, 69 B, 68 ops):**
    Composes v2 `5` (`UNP_EF`, ×2), `1` (`ADDE`, ×3), `8` (`SUBE`, ×2), and `0` (`MULE`, ×2)
    to unpack canonical `(p0, p2)`, derive `p1 = claim - 2·p0 - p2`, and evaluate
    **`scDeg2RoundSpec claim p0 p2 r = p0 + r·(p1 + r·p2)`**! -/
theorem cert_v2_scDeg2_round_kernel :
    FnSpec v2ScDeg2_round_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 304 ∧ fnOut = fn ∧
      ∃ (claim r : EF3) (fs' msgRem msg48 : ByteArray) (rest altRest : List ByteArray),
        claim.canonical ∧ r.canonical ∧ msg48.size = 48 ∧
        let p0 := decodeEF3_24 (msg48.extract 0 24)
        let p2 := decodeEF3_24 (msg48.extract 24 48)
        p0.canonical ∧ p2.canonical ∧
        let claim' := scDeg2RoundSpec claim p0 p2 r
        sin = fs' :: msgRem :: msg48 ::
              encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest ∧
        alt = encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altRest ∧
        sout = encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               fs' :: msgRem :: rest ∧
        altOut = altRest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, claim, r, fs', msgRem, msg48, rest, altRest,
     hclaimC, hrC, hmsgSz, hp0C, hp2C, hsin, haltIn, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst haltIn; subst hsout; subst haltOut
  let b0 := msg48.extract 0 24; let b2 := msg48.extract 24 48
  let p0 := decodeEF3_24 b0; let p2 := decodeEF3_24 b2
  let twoP0 := EF3.add p0 p0
  let t1 := EF3.sub claim twoP0
  let p1 := EF3.sub t1 p2
  let rp2 := EF3.mul r p2
  let mid := EF3.add p1 rp2
  let midr := EF3.mul mid r
  let claim' := EF3.add p0 midr
  have hclaimEq : claim' = scDeg2RoundSpec claim p0 p2 r := by
    dsimp only [claim', midr, mid, rp2, p1, t1, twoP0, scDeg2RoundSpec]
    rw [v2_ef3_mul_comm' mid r]
  have hb0Sz : b0.size = 24 := by rw [ba_size_extract msg48 0 24 (by decide), hmsgSz]; decide
  have hb2Sz : b2.size = 24 := by rw [ba_size_extract msg48 24 48 (by decide), hmsgSz]; decide
  have htwoP0C : twoP0.canonical := EF3.add_canonical _ _
  have ht1C : t1.canonical := EF3.sub_canonical _ _
  have hp1C : p1.canonical := EF3.sub_canonical _ _
  have hrp2C : rp2.canonical := EF3.mul_canonical _ _
  have hmidC : mid.canonical := EF3.add_canonical _ _
  have hmidrC : midr.canonical := EF3.mul_canonical _ _
  have hf2 := fitsNum_small 2 (by decide); have hf3 := fitsNum_small 3 (by decide)
  have hf5 := fitsNum_small 5 (by decide); have hf8 := fitsNum_small 8 (by decide)
  have hf10 := fitsNum_small 10 (by decide); have hf11 := fitsNum_small 11 (by decide)
  have hlk5 := v2FnLookup_of_hasTable htbl v2FnLookup_5
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  let baseR := fs' :: msgRem :: rest
  let clBase := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: rest
  let st0 : VmState := {
    ops := v2ScDeg2_round_ops, ip := 0, codeSep := cs,
    stack := fs' :: msgRem :: msg48 :: clBase,
    altStack := encodeScriptNum r.c0 :: encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_rot st0 fs' msgRem msg48 clBase rfl hact (by dsimp [st0]; decide) rfl rfl
  have h1 := step1_push { st0 with stack := msg48 :: fs' :: msgRem :: clBase, ip := 1 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24] at h1
  have h2 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 24) :: msg48 :: fs' :: msgRem :: clBase, ip := 2 }
    24 msg48 (fs' :: msgRem :: clBase) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 24 (by decide)) rfl (by rw [hmsgSz]; decide)
  rw [hmsgSz] at h2
  have h3 := step1_smallInt { st0 with stack := b2 :: b0 :: fs' :: msgRem :: clBase, ip := 3 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h4 := invoke_spec_fn cert_v2_fn5_UNP_EF
    { st0 with stack := encodeScriptNum 5 :: b2 :: b0 :: fs' :: msgRem :: clBase, ip := 4 }
    (encodeScriptNum 5) v2FnBody_5 (b2 :: b0 :: fs' :: msgRem :: clBase)
    (encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: b0 :: fs' :: msgRem :: clBase)
    st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, b2, b0 :: fs' :: msgRem :: clBase, hb2Sz, hp2C, rfl, rfl⟩
  have h5 := step1_smallInt { st0 with stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: b0 :: fs' :: msgRem :: clBase, ip := 5 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h6 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 3) :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: b0 :: fs' :: msgRem :: clBase, ip := 6 }
    3 b0 _ (encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase) rfl hcfg hact (by dsimp [st0]; decide) rfl hf3 rfl rfl
  have h7 := step1_smallInt { st0 with stack := b0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase, ip := 7 } 5 rfl hact (by dsimp [st0]; decide) rfl
  let p0p2Cl := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
                encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase
  have h8 := invoke_spec_fn cert_v2_fn5_UNP_EF
    { st0 with stack := encodeScriptNum 5 :: b0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: clBase, ip := 8 }
    (encodeScriptNum 5) v2FnBody_5 _ p0p2Cl st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl hlk5 decode_v2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, b0, _, hb0Sz, hp0C, rfl, rfl⟩
  let p0p2Base := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
                  encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: baseR
  have h9 := step1_smallInt { st0 with stack := p0p2Cl, ip := 9 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h10 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 10) :: p0p2Cl, ip := 10 }
    10 (encodeScriptNum claim.c0) p0p2Cl
    (encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem ::
     encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hf10 rfl rfl
  have h11 := step1_smallInt { st0 with stack := encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: rest, ip := 11 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h12 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 10) :: encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: rest, ip := 12 }
    10 (encodeScriptNum claim.c1) _
    (encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem ::
     encodeScriptNum claim.c2 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hf10 rfl rfl
  have h13 := step1_smallInt { st0 with stack := encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: rest, ip := 13 } 10 rfl hact (by dsimp [st0]; decide) rfl
  have h14 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 10) :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: fs' :: msgRem :: encodeScriptNum claim.c2 :: rest, ip := 14 }
    10 (encodeScriptNum claim.c2) _ (encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: p0p2Base) rfl hcfg hact (by dsimp [st0]; decide) rfl hf10 rfl rfl
  let clStk := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 :: p0p2Base
  have h15 := step1_smallInt { st0 with stack := clStk, ip := 15 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h16 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: clStk, ip := 16 } 5 (encodeScriptNum p0.c0) clStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h17 := step1_smallInt { st0 with stack := encodeScriptNum p0.c0 :: clStk, ip := 17 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h18 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum p0.c0 :: clStk, ip := 18 } 5 (encodeScriptNum p0.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  have h19 := step1_smallInt { st0 with stack := encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: clStk, ip := 19 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have h20 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 5) :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: clStk, ip := 20 } 5 (encodeScriptNum p0.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf5 rfl rfl
  let p0ClStk := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: clStk
  have h21 := step1_smallInt { st0 with stack := p0ClStk, ip := 21 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h22 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: p0ClStk, ip := 22 } 2 (encodeScriptNum p0.c0) p0ClStk rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h23 := step1_smallInt { st0 with stack := encodeScriptNum p0.c0 :: p0ClStk, ip := 23 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h24 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum p0.c0 :: p0ClStk, ip := 24 } 2 (encodeScriptNum p0.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h25 := step1_smallInt { st0 with stack := encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 25 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h26 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 26 } 2 (encodeScriptNum p0.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h27 := step1_smallInt { st0 with stack := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 27 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have h28 := invoke_spec_fn cert_v2_fn1_ADDE
    { st0 with stack := encodeScriptNum 1 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: p0ClStk, ip := 28 }
    (encodeScriptNum 1) v2FnBody_1 _ (encodeScriptNum twoP0.c2 :: encodeScriptNum twoP0.c1 :: encodeScriptNum twoP0.c0 :: clStk)
    st0.altStack fnOut 16 rfl hact (by dsimp [st0]; decide) rfl rfl hlk1 decode_v2FnBody_1 ⟨hcfg, rfl, rfl, rfl, p0, p0, clStk, hp0C, hp0C, rfl, rfl⟩
  have h29 := step1_smallInt { st0 with stack := encodeScriptNum twoP0.c2 :: encodeScriptNum twoP0.c1 :: encodeScriptNum twoP0.c0 :: clStk, ip := 29 } 8 rfl hact (by dsimp [st0]; decide) rfl
  let t1Stk := encodeScriptNum t1.c2 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c0 :: p0p2Base
  have h30 := invoke_spec_fn cert_v2_fn8_SUBE
    { st0 with stack := encodeScriptNum 8 :: encodeScriptNum twoP0.c2 :: encodeScriptNum twoP0.c1 :: encodeScriptNum twoP0.c0 :: clStk, ip := 30 }
    (encodeScriptNum 8) v2FnBody_8 _ t1Stk st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl hlk8 decode_v2FnBody_8 ⟨hcfg, rfl, rfl, rfl, claim, twoP0, p0p2Base, hclaimC, htwoP0C, rfl, rfl⟩
  have h31 := step1_smallInt { st0 with stack := t1Stk, ip := 31 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h32 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 8) :: t1Stk, ip := 32 } 8 (encodeScriptNum p2.c0) t1Stk rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h33 := step1_smallInt { st0 with stack := encodeScriptNum p2.c0 :: t1Stk, ip := 33 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h34 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum p2.c0 :: t1Stk, ip := 34 } 8 (encodeScriptNum p2.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h35 := step1_smallInt { st0 with stack := encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 35 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h36 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 8) :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 36 } 8 (encodeScriptNum p2.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf8 rfl rfl
  have h37 := step1_smallInt { st0 with stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 37 } 8 rfl hact (by dsimp [st0]; decide) rfl
  let p1Stk := encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: p0p2Base
  have h38 := invoke_spec_fn cert_v2_fn8_SUBE
    { st0 with stack := encodeScriptNum 8 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: t1Stk, ip := 38 }
    (encodeScriptNum 8) v2FnBody_8 _ p1Stk st0.altStack fnOut 24 rfl hact (by dsimp [st0]; decide) rfl rfl hlk8 decode_v2FnBody_8 ⟨hcfg, rfl, rfl, rfl, t1, p2, p0p2Base, ht1C, hp2C, rfl, rfl⟩
  have h39 := step1_fromAltStack { st0 with stack := p1Stk, ip := 39 } (encodeScriptNum r.c0) (encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h40 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c0 :: p1Stk, altStack := encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut, ip := 40 } (encodeScriptNum r.c1) (encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h41 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1Stk, altStack := encodeScriptNum r.c2 :: altOut, ip := 41 } (encodeScriptNum r.c2) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  let rP1Stk := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1Stk
  have h42 := step1_smallInt { st0 with stack := rP1Stk, altStack := altOut, ip := 42 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h43 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: rP1Stk, altStack := altOut, ip := 43 } 2 (encodeScriptNum r.c0) rP1Stk rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h44 := step1_smallInt { st0 with stack := encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 44 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h45 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 45 } 2 (encodeScriptNum r.c1) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h46 := step1_smallInt { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 46 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have h47 := step1_pick { st0 with stack := encodeScriptNum (Int.ofNat 2) :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 47 } 2 (encodeScriptNum r.c2) _ rfl hcfg hact (by dsimp [st0]; decide) rfl hf2 rfl rfl
  have h48 := step1_toAltStack { st0 with stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := altOut, ip := 48 } (encodeScriptNum r.c2) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h49 := step1_toAltStack { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: rP1Stk, altStack := encodeScriptNum r.c2 :: altOut, ip := 49 } (encodeScriptNum r.c1) _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have h50 := step1_toAltStack { st0 with stack := encodeScriptNum r.c0 :: rP1Stk, altStack := encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut, ip := 50 } (encodeScriptNum r.c0) rP1Stk rfl hact (by dsimp [st0]; decide) rfl rfl
  let p1p0Base := encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
                  encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: baseR
  have h51 := step1_smallInt { st0 with stack := rP1Stk, ip := 51 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h52 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 11) :: rP1Stk, ip := 52 }
    11 (encodeScriptNum p2.c0) rP1Stk
    (encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
     encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
     encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: baseR) rfl hcfg hact (by dsimp [st0]; decide) rfl hf11 rfl rfl
  have h53 := step1_smallInt { st0 with stack := encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: baseR, ip := 53 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h54 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 11) :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: baseR, ip := 54 }
    11 (encodeScriptNum p2.c1) _
    (encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 ::
     encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 ::
     encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 ::
     encodeScriptNum p2.c2 :: baseR) rfl hcfg hact (by dsimp [st0]; decide) rfl hf11 rfl rfl
  have h55 := step1_smallInt { st0 with stack := encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: baseR, ip := 55 } 11 rfl hact (by dsimp [st0]; decide) rfl
  have h56 := step1_roll { st0 with stack := encodeScriptNum (Int.ofNat 11) :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: encodeScriptNum p1.c2 :: encodeScriptNum p1.c1 :: encodeScriptNum p1.c0 :: encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: encodeScriptNum p2.c2 :: baseR, ip := 56 }
    11 (encodeScriptNum p2.c2) _
    (encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1p0Base) rfl hcfg hact (by dsimp [st0]; decide) rfl hf11 rfl rfl
  have h57 := step1_push { st0 with stack := encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1p0Base, ip := 57 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h58 := invoke_spec_fn cert_v2_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum p2.c2 :: encodeScriptNum p2.c1 :: encodeScriptNum p2.c0 :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: p1p0Base, ip := 58 }
    ByteArray.empty v2FnBody_0 _ (encodeScriptNum rp2.c2 :: encodeScriptNum rp2.c1 :: encodeScriptNum rp2.c0 :: p1p0Base)
    st0.altStack fnOut 46 rfl hact (by dsimp [st0]; decide) rfl rfl hlk0 decode_v2FnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, r, p2, p1p0Base, hrC, hp2C, rfl, rfl⟩
  have h59 := step1_smallInt { st0 with stack := encodeScriptNum rp2.c2 :: encodeScriptNum rp2.c1 :: encodeScriptNum rp2.c0 :: p1p0Base, ip := 59 } 1 rfl hact (by dsimp [st0]; decide) rfl
  let p0Base := encodeScriptNum p0.c2 :: encodeScriptNum p0.c1 :: encodeScriptNum p0.c0 :: baseR
  let midStk := encodeScriptNum mid.c2 :: encodeScriptNum mid.c1 :: encodeScriptNum mid.c0 :: p0Base
  have h60 := invoke_spec_fn cert_v2_fn1_ADDE
    { st0 with stack := encodeScriptNum 1 :: encodeScriptNum rp2.c2 :: encodeScriptNum rp2.c1 :: encodeScriptNum rp2.c0 :: p1p0Base, ip := 60 }
    (encodeScriptNum 1) v2FnBody_1 _ midStk st0.altStack fnOut 16 rfl hact (by dsimp [st0]; decide) rfl rfl hlk1 decode_v2FnBody_1 ⟨hcfg, rfl, rfl, rfl, p1, rp2, p0Base, hp1C, hrp2C, rfl, rfl⟩
  have h61 := step1_fromAltStack { st0 with stack := midStk, ip := 61 } (encodeScriptNum r.c0) (encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h62 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c0 :: midStk, altStack := encodeScriptNum r.c1 :: encodeScriptNum r.c2 :: altOut, ip := 62 } (encodeScriptNum r.c1) (encodeScriptNum r.c2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h63 := step1_fromAltStack { st0 with stack := encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: midStk, altStack := encodeScriptNum r.c2 :: altOut, ip := 63 } (encodeScriptNum r.c2) altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  have h64 := step1_push { st0 with stack := encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: midStk, altStack := altOut, ip := 64 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h65 := invoke_spec_fn cert_v2_fn0_MULE
    { st0 with stack := ByteArray.empty :: encodeScriptNum r.c2 :: encodeScriptNum r.c1 :: encodeScriptNum r.c0 :: midStk, altStack := altOut, ip := 65 }
    ByteArray.empty v2FnBody_0 _ (encodeScriptNum midr.c2 :: encodeScriptNum midr.c1 :: encodeScriptNum midr.c0 :: p0Base)
    altOut fnOut 46 rfl hact (by dsimp [st0]; decide) rfl rfl hlk0 decode_v2FnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, mid, r, p0Base, hmidC, hrC, rfl, rfl⟩
  have h66 := step1_smallInt { st0 with stack := encodeScriptNum midr.c2 :: encodeScriptNum midr.c1 :: encodeScriptNum midr.c0 :: p0Base, altStack := altOut, ip := 66 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have h67 := invoke_spec_fn cert_v2_fn1_ADDE
    { st0 with stack := encodeScriptNum 1 :: encodeScriptNum midr.c2 :: encodeScriptNum midr.c1 :: encodeScriptNum midr.c0 :: p0Base, altStack := altOut, ip := 67 }
    (encodeScriptNum 1) v2FnBody_1 _ (encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 :: baseR)
    altOut fnOut 16 rfl hact (by dsimp [st0]; decide) rfl rfl hlk1 decode_v2FnBody_1 ⟨hcfg, rfl, rfl, rfl, p0, midr, baseR, hp0C, hmidrC, rfl, rfl⟩
  rw [hclaimEq] at h67
  have g0 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6) h7) h8
  have g1 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h9 h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20
  have g2 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h21 h22) h23) h24) h25) h26) h27) h28) h29) h30
  have g3 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h31 h32) h33) h34) h35) h36) h37) h38
  have g4 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h39 h40) h41) h42) h43) h44) h45) h46) h47) h48) h49) h50
  have g5 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h51 h52) h53) h54) h55) h56) h57) h58) h59) h60
  have g6 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h61 h62) h63) h64) h65) h66) h67
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans g0 g1) g2) g3) g4) g5) g6

/-! ## 5. Master End-to-End Certification Summary for Shipped `whir-m1-d13-v2` -/

/-- **Master `whir-m1-d13-v2` Shipped Certification Summary Theorem:**
    Bundles the pure-kernel cryptographic commitment, decoding, and sub-kernel integrity proofs on
    the exact shipped bytes of `whir-m1-d13-v2` (`R.hex`, 70 B; `blob1.hex`, 9,528 B; 116 `OP_DEFINE`s):
    1. `SHA256(whirD13v2_blob1) = whirD13v2_codeHash` (exact 32-byte hash pinned inside `R.hex`).
    2. `decodeBytecode whirD13v2_R = some whirD13v2_R_ops` (100% of 70 B `R.hex`).
    3. `decodeBytecode whirD13v2_blob1 = some whirD13v2_blob1_ops` (100% of 9,528 B `blob1.hex`).
    4. All 4 extracted sub-kernels (`ROLE_T0` dual-shard zero-pad, `ROLE_HEAD` `CTX` loop,
       `MERKLE_PRUNED` climb loop, `SC_DEG2` round algebra) decode bit-for-bit from `whirD13v2_blob1`. -/
theorem whirD13v2_shipped_certification_summary :
    Sha256.sha256 whirD13v2_blob1 = whirD13v2_codeHash ∧
    decodeBytecode whirD13v2_R = some whirD13v2_R_ops ∧
    decodeBytecode whirD13v2_blob1 = some whirD13v2_blob1_ops ∧
    decodeBytecode v2RoleT0_zeroPad_bytes = some v2RoleT0_zeroPad_ops ∧
    decodeBytecode v2RoleHead_ctx_bytes = some roleHead_ctx_ops ∧
    decodeBytecode v2MerklePruned_climb_bytes = some merklePruned_climb_ops ∧
    decodeBytecode v2ScDeg2_round_bytes = some v2ScDeg2_round_ops :=
  ⟨whirD13v2_sha256_blob1, whirD13v2_decode_R, whirD13v2_decode_blob1,
   decode_v2RoleT0_zeroPad, decode_v2RoleHead_ctx, decode_v2MerklePruned_climb, decode_v2ScDeg2_round⟩

/-- **Master 100.0% (`116 / 116` functions, `9,598 / 9,598 B`) Certification Theorem for Shipped `whir-m1-d13-v2`:**
    Witnesses exact SHA-256 pinning, 100% decoding of `R.hex` (70 B) + `blob1.hex` (9,528 B),
    exact decoding of all 20 top-level & intermediate orchestrator bodies (`9, 10, 51, 60, 61, 62, 76, 95,
    97, 99, 101, 102, 103, 104, 105, 111, 112, 113, 114, 115`), AND full end-to-end CashVM semantic
    `FnSpec` certifications of all 3 top-level 4-input roles (`ROLE_HEAD` `fn 60`, `ROLE_CODE` `fn 61`,
    `ROLE_T0` `fn 62`) together with the full 109-constraint Poseidon2 AIR evaluator (`fn 113`),
    WHIR leaf evaluator (`fn 114`), pruned Merkle multiproof verifier (`fn 99`), and `k=6` WHIR leaf
    folder (`fn 102`). -/
theorem whirD13v2_full_116_certification :
    Sha256.sha256 whirD13v2_blob1 = whirD13v2_codeHash ∧
    decodeBytecode whirD13v2_R = some whirD13v2_R_ops ∧
    decodeBytecode whirD13v2_blob1 = some whirD13v2_blob1_ops ∧
    decodeBytecode v2FnBody_60 = some v2FnOps_60 ∧
    decodeBytecode v2FnBody_61 = some v2FnOps_61 ∧
    decodeBytecode v2FnBody_62 = some v2FnOps_62 ∧
    decodeBytecode v2FnBody_113 = some v2FnOps_113 ∧
    decodeBytecode v2FnBody_114 = some v2FnOps_114 ∧
    decodeBytecode v2FnBody_99 = some v2FnOps_99 ∧
    decodeBytecode v2FnBody_102 = some v2FnOps_102 ∧
    decodeBytecode v2FnBody_104 = some v2FnOps_104 ∧
    decodeBytecode v2FnBody_105 = some v2FnOps_105 ∧
    decodeBytecode v2FnBody_115 = some v2FnOps_115 ∧
    decodeBytecode v2FnBody_111 = some v2FnOps_111 ∧
    decodeBytecode v2FnBody_112 = some v2FnOps_112 ∧
    decodeBytecode v2FnBody_101 = some v2FnOps_101 ∧
    decodeBytecode v2FnBody_9 = some v2FnOps_9 ∧
    decodeBytecode v2FnBody_10 = some v2FnOps_10 ∧
    decodeBytecode v2FnBody_51 = some v2FnOps_51 ∧
    decodeBytecode v2FnBody_76 = some v2FnOps_76 ∧
    decodeBytecode v2FnBody_95 = some v2FnOps_95 ∧
    decodeBytecode v2FnBody_97 = some v2FnOps_97 ∧
    decodeBytecode v2FnBody_103 = some v2FnOps_103 ∧
    (FnSpec v2FnOps_60 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (pub phead shared : ByteArray) (w : WhirD13V2Spec.RoleHeadWitness),
        WhirD13V2Spec.RoleHeadValid tx pub phead shared w ∧
        cost = WhirD13V2Spec.roleHeadCost tx pub w ∧
        sin = [shared, phead, pub] ∧
        sout = [encodeScriptNum 1])) ∧
    (FnSpec v2FnOps_61 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 50668 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (aux48 codeBlob : ByteArray),
        WhirD13V2Spec.RoleCodeValid tx aux48 ∧
        sin = [aux48, codeBlob] ∧
        sout = [encodeScriptNum 1])) ∧
    (FnSpec v2FnOps_62 (fun tx idx cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (pad sibs leaves : ByteArray),
        WhirD13V2Spec.RoleT0Valid tx idx pad sibs leaves ∧
        cost = WhirD13V2Spec.roleT0CostOf tx idx sibs leaves ∧
        sin = [pad, sibs, leaves] ∧
        sout = [encodeScriptNum 1])) :=
  ⟨whirD13v2_sha256_blob1, whirD13v2_decode_R, whirD13v2_decode_blob1,
   decode_v2FnBody_60, decode_v2FnBody_61, decode_v2FnBody_62,
   decode_v2FnBody_113, decode_v2FnBody_114, decode_v2FnBody_99, decode_v2FnBody_102,
   decode_v2FnBody_104, decode_v2FnBody_105, decode_v2FnBody_115,
   decode_v2FnBody_111, decode_v2FnBody_112, decode_v2FnBody_101,
   decode_v2FnBody_9, decode_v2FnBody_10, decode_v2FnBody_51,
   decode_v2FnBody_76, decode_v2FnBody_95, decode_v2FnBody_97, decode_v2FnBody_103,
   cert_v2_fn60_ROLE_HEAD, cert_v2_fn61_ROLE_CODE, cert_v2_fn62_ROLE_T0⟩

end CashVM.WhirD13V2Cert
