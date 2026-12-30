import CashVM.Hoare
import CashVM.HoareStep
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec
import CashVM.WhirD13CertBase
import CashVM.WhirD13CertArith
import CashVM.WhirD13V2CertBase
import CashVM.WhirD13V2CertKernels
import CashVM.MiniVmV2Bytes

/-!
# CashVM.MiniVmV2CertBase

Direct zero-`sorry` Lean 4 bytecode certification (Part 1) on the **EXACT shipped bytes**
of `minivm-v2/code/R.hex` (`70 B`, 4-input covenant) and `minivm-v2/code/blob1.hex`
(`8,834 B`, 83 `OP_DEFINE`s + 4-input dispatch tail) —
**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.

Certifies:
- 100% of `code/R.hex` (`70/70 B`, 4-input covenant pinning & `SHA256(blob1)` lock)
- 100% of `code/blob1.hex` table install (`83` `OP_DEFINE`s) & 4-input role dispatch
- 16 base, witness-binding & cross-input introspection `OP_DEFINE` functions:
  - 7 byte-exact reuses (`15` `P_CONST`, `59` `P_PK`, `23` `SLICE_24`, `34` `OBS`,
    `14` `UNP_U64_RAW`, `21` `SHL_136`, `44` `ALT_DRAIN_SENTINEL`)
  - `67` (`UNP_F` + bidirectional `iff`), `58` (`CHK_POW` + bidirectional `iff`),
    `41` (`CHK_U64_LOOP`), `47` (`UNP_3X_U64_ALT`), `30` (`SPLIT_ROLL6_OBS`), `27` (`ADD_MOD_P_ROT2`)
  - 3 cross-input introspection readers (`40` `READ_HEAD_EVAL_SLICE`, `52` `READ_IN1_AUX48`,
    `54` `READ_HEAD_SHARED`)
-/

namespace CashVM.MiniVmV2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes

/-! ## Section 0: 83-Entry Table Predicate & Fast `fnLookup` Lemmas -/

/-- Exact 83-element `(id, body)` definition order of `miniVmV2_blob1_ops[0..249)`. -/
def miniVmV2_defPairs : List (ByteArray × ByteArray) := miniVmV2_fnTable.reverse

/-- A function table `tbl` contains the complete 83-function `miniVmV2_blob1` dictionary. -/
def HasMiniVmV2Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = miniVmV2_fnTable ++ tail

theorem hasMiniVmV2Table_self : HasMiniVmV2Table miniVmV2_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasMiniVmV2Table_after_R :
    HasMiniVmV2Table (miniVmV2_fnTable ++ [(ByteArray.mk #[0x81], miniVmV2_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], miniVmV2_blob1)], rfl⟩

theorem mv2FnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table tbl)
    {k v : ByteArray} (h : fnLookup miniVmV2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

/-- 4-input cross-input binding property enforced by shipped `minivm-v2/code/R.hex`. -/
def MiniVmV2CrossInputBinding (tx : Tx) (lockR codeHash : ByteArray) : Prop :=
  tx.inputs.size = 4 ∧
  tx.sourceOutputs.size = 4 ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode.size ≥ 8837 ∧
    inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x82, 0x22] ∧
    inp1.unlockingBytecode.extract 3 8837 = codeBlob ∧
    codeBlob.size = 8834 ∧
    Sha256.sha256 codeBlob = codeHash

/-! ## Section 1: 100% Certified Shipped `minivm-v2/code/R.hex` (70/70 B) -/

private theorem miniVmV2_R_loop_extract (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (initStack : List ByteArray) (i : Nat) (hi : i < 4)
    (hSrc4 : tx.sourceOutputs.size = 4)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := miniVmV2_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (∀ k : Nat, i ≤ k → (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV2_R) ∧
    ∃ fuel',
      (runLoop fuel'
        { ops := miniVmV2_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 4 :: initStack, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
  suffices hgen : ∀ (n : Nat) (i : Nat) (fuel : Nat),
      i < 4 → 4 - i = n →
      (runLoop fuel
        { ops := miniVmV2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none →
      (∀ k : Nat, i ≤ k → (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV2_R) ∧
      ∃ fuel',
        (runLoop fuel'
          { ops := miniVmV2_R_ops, ip := 14, codeSep := 0,
            stack := encodeScriptNum 4 :: initStack, altStack := [],
            controlStack := [], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }).error = none by
    exact hgen (4 - i) i fuel hi rfl hok
  intro n
  induction n with
  | zero => intro i fuel hi hsub _; omega
  | succ m ih =>
    intro i fuel hi hsub hok
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < miniVmV2_R_ops.size)
    rw [h1] at hok; clear h1
    have hs5 : stepOne
        { ops := miniVmV2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
        { ops := miniVmV2_R_ops, ip := 6, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [executionIsActive]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok
    rw [hs5] at hok
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < miniVmV2_R_ops.size)
    rw [h2] at hok; clear h2
    have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    have htoNatI : (Int.ofNat i).toNat = i := rfl
    have hnotNegI : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[i]'(by omega)).lockingBytecode with
    | some errU =>
      have hs6 : stepOne
          { ops := miniVmV2_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          fail
            { ops := miniVmV2_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } errU := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs6 : stepOne
          { ops := miniVmV2_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          { ops := miniVmV2_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6] at hok
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < miniVmV2_R_ops.size)
      rw [h3] at hok; clear h3
      have hs7 : stepOne
          { ops := miniVmV2_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opActiveBytecode =
          { ops := miniVmV2_R_ops, ip := 8, codeSep := 0,
            stack := miniVmV2_R :: (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        have hsub : miniVmV2_R_ops.extract 0 miniVmV2_R_ops.size = miniVmV2_R_ops :=
          Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, miniVmV2_encode_R]
        exact pushChecked_okCfg hcfg (by change miniVmV2_R.size ≤ 10000; rw [miniVmV2_R_size]; decide) _
      change (runLoop f3 (stepOne _ .opActiveBytecode)).error = none at hok
      rw [hs7] at hok
      obtain ⟨hEqI, f4, _, h4⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < miniVmV2_R_ops.size) rfl rfl
      rw [h4] at hok; clear h4
      obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 9 < miniVmV2_R_ops.size)
      rw [h5s] at hok; clear h5s
      have hs9 : stepOne
          { ops := miniVmV2_R_ops, ip := 9, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .op1Add =
          { ops := miniVmV2_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive unaryNumOp
        have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
      change (runLoop f5 (stepOne _ .op1Add)).error = none at hok
      rw [hs9] at hok
      obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 10 < miniVmV2_R_ops.size)
      rw [h6] at hok; clear h6
      have hs10 : stepOne
          { ops := miniVmV2_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
          { ops := miniVmV2_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f6 (stepOne _ .opDup)).error = none at hok
      rw [hs10] at hok
      obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 11 < miniVmV2_R_ops.size)
      rw [h7] at hok; clear h7
      have hs11 : stepOne
          { ops := miniVmV2_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } (.opSmallInt 4) =
          { ops := miniVmV2_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f7 (stepOne _ (.opSmallInt 4))).error = none at hok
      rw [hs11] at hok
      obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 12 < miniVmV2_R_ops.size)
      rw [h8] at hok; clear h8
      have hs12 : stepOne
          { ops := miniVmV2_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opNumEqual =
          { ops := miniVmV2_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive binaryCmpOp
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [decodeNum_okCfg_encode hcfg hfit4, decodeNum_okCfg_encode hcfg hfitI1]
      change (runLoop f8 (stepOne _ .opNumEqual)).error = none at hok
      rw [hs12] at hok
      obtain ⟨f9, _, h9⟩ := runLoop_step_of_ok hok rfl (by decide : 13 < miniVmV2_R_ops.size)
      rw [h9] at hok; clear h9
      cases m with
      | zero =>
        have hi3 : i = 3 := by omega
        subst hi3
        have hs13 : stepOne
            { ops := miniVmV2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool ((4 : Int) == 4) :: encodeScriptNum 4 :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := miniVmV2_R_ops, ip := 14, codeSep := 0,
              stack := encodeScriptNum 4 :: initStack, altStack := [],
              controlStack := [], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
        have h31 : Int.ofNat (3 + 1) = 4 := rfl
        change (runLoop f9 (stepOne _ .opUntil)).error = none at hok
        rw [show (Int.ofNat (3 + 1) == 4) = ((4 : Int) == 4) from rfl, h31] at hok
        rw [hs13] at hok
        refine ⟨fun k hk1 hk2 => ?_, f9, hok⟩
        have hk3 : k = 3 := by omega
        subst hk3; exact hEqI
      | succ m' =>
        have hne4 : (Int.ofNat (i + 1) == 4) = false := by simp; omega
        have hs13 : stepOne
            { ops := miniVmV2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := miniVmV2_R_ops, ip := 5, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
              controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; rw [hne4]; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
        have hok' : (runLoop f9 (stepOne
            { ops := miniVmV2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil)).error = none := hok
        rw [hs13] at hok'
        obtain ⟨hTail, fEnd, hEnd⟩ := ih (i + 1) f9 (by omega) (by omega) hok'
        refine ⟨fun k hk1 hk2 => ?_, fEnd, hEnd⟩
        by_cases hki : k = i
        · subst hki; exact hEqI
        · exact hTail k (by omega) hk2

/-- **100% Shipped `minivm-v2/code/R.hex` Covenant Pinning & Code-Hash Authentication Theorem:** -/
theorem miniVmV2_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (fuel : Nat)
    (hcfg : OkCfg cfg)
    (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = miniVmV2_R)
    (hacc : AcceptsTx tx cfg fuel) :
    MiniVmV2CrossInputBinding tx miniVmV2_R miniVmV2_codeHash := by
  obtain ⟨hEqSz, hAllAcc⟩ := hacc
  have hSrcPos : 0 < tx.sourceOutputs.size := by omega
  have h0acc := hAllAcc 0 hpos
  unfold InputAccepts evalInput at h0acc
  have hIn0 : tx.inputs[0]? = some (tx.inputs[0]'hpos) := Array.getElem?_eq_getElem hpos
  have hSrc0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hSrcPos) := Array.getElem?_eq_getElem hSrcPos
  have hR0 : (tx.sourceOutputs[0]'hSrcPos).lockingBytecode = miniVmV2_R := hlock0 hSrcPos
  simp only [hIn0, hSrc0, hR0] at h0acc
  cases hdecU : decodeBytecode (tx.inputs[0]'hpos).unlockingBytecode with
  | none => simp [hdecU] at h0acc
  | some uOps =>
    simp only [hdecU] at h0acc
    by_cases hpush : cfg.requirePushOnlyUnlocking && !allPushOnly uOps
    · simp [hpush] at h0acc
    · simp only [hpush, Bool.false_eq_true, ↓reduceIte] at h0acc
      cases hu : evalOps uOps [] tx 0 cfg fuel with | mk _ _ _ sk _ _ _ _ _ _ err =>
      simp only [hu] at h0acc
      cases err with
      | some e => simp at h0acc
      | none =>
        have hNotP2sh : isP2SH32 miniVmV2_R = none := by decide
        simp only [hNotP2sh, evalScript, miniVmV2_decode_R] at h0acc
        have hok : (evalOps miniVmV2_R_ops sk tx 0 cfg fuel).error = none := by
          cases hle : (evalOps miniVmV2_R_ops sk tx 0 cfg fuel).error with
          | none => rfl
          | some e => rw [hle] at h0acc; simp [hle] at h0acc
        unfold evalOps at hok
        by_cases hN4 : tx.inputs.size = 4
        · have hSrc4 : tx.sourceOutputs.size = 4 := by omega
          have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
          obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < miniVmV2_R_ops.size)
          rw [h1] at hok; clear h1
          have hs0 : stepOne
              { ops := miniVmV2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := miniVmV2_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN4]; rfl
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hs0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < miniVmV2_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := miniVmV2_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 4) =
              { ops := miniVmV2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 4))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < miniVmV2_R_ops.size)
          rw [h3] at hok; clear h3
          have hs2 : stepOne
              { ops := miniVmV2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opNumEqualVerify =
              { ops := miniVmV2_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_okCfg_encode hcfg hfit4]
            rfl
          change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
          rw [hs2] at hok
          obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < miniVmV2_R_ops.size)
          rw [h4] at hok; clear h4
          have hs3 : stepOne
              { ops := miniVmV2_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.push .op0 ByteArray.empty) =
              { ops := miniVmV2_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                       show cfg.requireMinimalEncoding = true from hcfg.1]
            exact pushChecked_okCfg hcfg (by decide) _
          change (runLoop f4 (stepOne _ (.push .op0 ByteArray.empty))).error = none at hok
          rw [hs3] at hok
          obtain ⟨f5, _, h5⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < miniVmV2_R_ops.size)
          rw [h5] at hok; clear h5
          have hs4 : stepOne
              { ops := miniVmV2_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opBegin =
              { ops := miniVmV2_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne; simp [executionIsActive]
          change (runLoop f5 (stepOne _ .opBegin)).error = none at hok
          rw [hs4] at hok
          obtain ⟨hAllPin, f14, hok14⟩ := miniVmV2_R_loop_extract tx 0 cfg hcfg sk 0 (by decide) hSrc4 f5 hok
          obtain ⟨f15, _, h15⟩ := runLoop_step_of_ok hok14 rfl (by decide : 14 < miniVmV2_R_ops.size)
          rw [h15] at hok14; clear h15
          have hs14 : stepOne
              { ops := miniVmV2_R_ops, ip := 14, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
              { ops := miniVmV2_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f15 (stepOne _ .opDrop)).error = none at hok14
          rw [hs14] at hok14
          obtain ⟨f16, _, h16⟩ := runLoop_step_of_ok hok14 rfl (by decide : 15 < miniVmV2_R_ops.size)
          rw [h16] at hok14; clear h16
          have hs15 : stepOne
              { ops := miniVmV2_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 1) =
              { ops := miniVmV2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f16 (stepOne _ (.opSmallInt 1))).error = none at hok14
          rw [hs15] at hok14
          obtain ⟨f17, _, h17⟩ := runLoop_step_of_ok hok14 rfl (by decide : 16 < miniVmV2_R_ops.size)
          rw [h17] at hok14; clear h17
          let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
          have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
          change (runLoop f17 (stepOne _ .opInputBytecode)).error = none at hok14
          cases hchkU1 : checkItemLen cfg u1 with
          | some errU1 =>
            have hs16 : stepOne
                { ops := miniVmV2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                fail { ops := miniVmV2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                       controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16, runLoop_error f17 _ errU1 rfl] at hok14; simp [fail] at hok14
          | none =>
            have hs16 : stepOne
                { ops := miniVmV2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                { ops := miniVmV2_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16] at hok14
            obtain ⟨f18, _, h18⟩ := runLoop_step_of_ok hok14 rfl (by decide : 17 < miniVmV2_R_ops.size)
            rw [h18] at hok14; clear h18
            have hs17 : stepOne
                { ops := miniVmV2_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 3) =
                { ops := miniVmV2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f18 (stepOne _ (.opSmallInt 3))).error = none at hok14
            rw [hs17] at hok14
            obtain ⟨f19, _, h19⟩ := runLoop_step_of_ok hok14 rfl (by decide : 18 < miniVmV2_R_ops.size)
            rw [h19] at hok14; clear h19
            change (runLoop f19 (stepOne _ .opSplit)).error = none at hok14
            by_cases h3gt : 3 > u1.size
            · have hs18 : stepOne
                  { ops := miniVmV2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  fail { ops := miniVmV2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                         controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide))
                rw [hd3]; simp [h3gt]
              rw [hs18, runLoop_error f19 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
            · have h3le : 3 ≤ u1.size := Nat.le_of_not_lt h3gt
              have hs18 : stepOne
                  { ops := miniVmV2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  { ops := miniVmV2_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide))
                rw [hd3]; simp [h3gt]
              rw [hs18] at hok14
              obtain ⟨f20, _, h20⟩ := runLoop_step_of_ok hok14 rfl (by decide : 19 < miniVmV2_R_ops.size)
              rw [h20] at hok14; clear h20
              have hs19 : stepOne
                  { ops := miniVmV2_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSwap =
                  { ops := miniVmV2_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f20 (stepOne _ .opSwap)).error = none at hok14
              rw [hs19] at hok14
              obtain ⟨f21, _, h21⟩ := runLoop_step_of_ok hok14 rfl (by decide : 20 < miniVmV2_R_ops.size)
              rw [h21] at hok14; clear h21
              have hs20 : stepOne
                  { ops := miniVmV2_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 3) (ByteArray.mk #[0x4d, 0x82, 0x22])) =
                  { ops := miniVmV2_R_ops, ip := 21, codeSep := 0,
                    stack := ByteArray.mk #[0x4d, 0x82, 0x22] :: u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1]
                exact pushChecked_okCfg hcfg (by decide) _
              change (runLoop f21 (stepOne _ (.push (.direct 3) (ByteArray.mk #[0x4d, 0x82, 0x22])))).error = none at hok14
              rw [hs20] at hok14
              obtain ⟨hHdrEq, f22, _, h22⟩ := equalVerify_extract hok14 rfl rfl (by decide : 21 < miniVmV2_R_ops.size) rfl rfl
              rw [h22] at hok14; clear h22
              obtain ⟨f23, _, h23⟩ := runLoop_step_of_ok hok14 rfl (by decide : 22 < miniVmV2_R_ops.size)
              rw [h23] at hok14; clear h23
              have h8834 : ByteArray.mk #[0x82, 0x22] = encodeScriptNum 8834 :=
                (encodeScriptNum_of_pos_bytes 8834 [0x82, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
              have hs22 : stepOne
                  { ops := miniVmV2_R_ops, ip := 22, codeSep := 0,
                    stack := u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 2) (ByteArray.mk #[0x82, 0x22])) =
                  { ops := miniVmV2_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 8834 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1, h8834]
                exact pushChecked_okCfg hcfg (encodeScriptNum_size_of_fits (fitsNum_small 8834 (by decide))) _
              change (runLoop f23 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0x82, 0x22])))).error = none at hok14
              rw [hs22] at hok14
              obtain ⟨f24, _, h24⟩ := runLoop_step_of_ok hok14 rfl (by decide : 23 < miniVmV2_R_ops.size)
              rw [h24] at hok14; clear h24
              change (runLoop f24 (stepOne _ .opSplit)).error = none at hok14
              let rem := u1.extract 3 u1.size
              have hremSz : rem.size = u1.size - 3 := by rw [ba_size_extract u1 3 u1.size h3le]; omega
              by_cases h8gt : 8834 > rem.size
              · have hs23 : stepOne
                    { ops := miniVmV2_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 8834 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    fail { ops := miniVmV2_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 8834 :: rem :: sk,
                           altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hd8 : decodeNum cfg (encodeScriptNum 8834) = .ok 8834 := decodeNum_okCfg_encode hcfg (fitsNum_small 8834 (by decide))
                  rw [hd8]; simp [h8gt]
                rw [hs23, runLoop_error f24 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
              · have h8le : 8834 ≤ rem.size := Nat.le_of_not_lt h8gt
                have hs23 : stepOne
                    { ops := miniVmV2_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 8834 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    { ops := miniVmV2_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 8834 rem.size :: rem.extract 0 8834 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hd8 : decodeNum cfg (encodeScriptNum 8834) = .ok 8834 := decodeNum_okCfg_encode hcfg (fitsNum_small 8834 (by decide))
                  rw [hd8]; simp [h8gt]
                rw [hs23] at hok14
                obtain ⟨f25, _, h25⟩ := runLoop_step_of_ok hok14 rfl (by decide : 24 < miniVmV2_R_ops.size)
                rw [h25] at hok14; clear h25
                have hs24 : stepOne
                    { ops := miniVmV2_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 8834 rem.size :: rem.extract 0 8834 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
                    { ops := miniVmV2_R_ops, ip := 25, codeSep := 0,
                      stack := rem.extract 0 8834 :: sk, altStack := [], controlStack := [], fnTable := [],
                      tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f25 (stepOne _ .opDrop)).error = none at hok14
                rw [hs24] at hok14
                obtain ⟨f26, _, h26⟩ := runLoop_step_of_ok hok14 rfl (by decide : 25 < miniVmV2_R_ops.size)
                rw [h26] at hok14; clear h26
                let cb := rem.extract 0 8834
                have hs25 : stepOne
                    { ops := miniVmV2_R_ops, ip := 25, codeSep := 0, stack := cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDup =
                    { ops := miniVmV2_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f26 (stepOne _ .opDup)).error = none at hok14
                rw [hs25] at hok14
                obtain ⟨f27, _, h27⟩ := runLoop_step_of_ok hok14 rfl (by decide : 26 < miniVmV2_R_ops.size)
                rw [h27] at hok14; clear h27
                have hs26 : stepOne
                    { ops := miniVmV2_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSha256 =
                    { ops := miniVmV2_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f27 (stepOne _ .opSha256)).error = none at hok14
                rw [hs26] at hok14
                obtain ⟨f28, _, h28⟩ := runLoop_step_of_ok hok14 rfl (by decide : 27 < miniVmV2_R_ops.size)
                rw [h28] at hok14; clear h28
                have hs27 : stepOne
                    { ops := miniVmV2_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 32) miniVmV2_codeHash) =
                    { ops := miniVmV2_R_ops, ip := 28, codeSep := 0,
                      stack := miniVmV2_codeHash :: Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1]
                  exact pushChecked_okCfg hcfg (by decide) _
                change (runLoop f28 (stepOne _ (.push (.direct 32) miniVmV2_codeHash))).error = none at hok14
                rw [hs27] at hok14
                obtain ⟨hHashEq, _, _, _⟩ := equalVerify_extract hok14 rfl rfl (by decide : 28 < miniVmV2_R_ops.size) rfl rfl
                have hcbEq : u1.extract 3 8837 = cb := by
                  symm; exact ba_extract_extract u1 3 u1.size 0 8834 (by omega) (by omega)
                have hcbSz : cb.size = 8834 := by rw [ba_size_extract rem 0 8834 (by decide)]; omega
                have hu1_ge : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≥ 8837 := by
                  change u1.size ≥ 8837; omega
                exact ⟨hN4, hSrc4, fun k hk => hAllPin k (Nat.zero_le k) (by omega),
                       tx.inputs[1]'(by omega), cb, hIn1, hu1_ge, hHdrEq, hcbEq, hcbSz, hHashEq⟩
        · obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < miniVmV2_R_ops.size)
          rw [h1] at hok; clear h1
          have hStep0 : stepOne
              { ops := miniVmV2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := miniVmV2_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hStep0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < miniVmV2_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := miniVmV2_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 4) =
              { ops := miniVmV2_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 4))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < miniVmV2_R_ops.size)
          rw [h3] at hok; clear h3
          have hne4 : (Int.ofNat tx.inputs.size == 4) = false := by simp; omega
          have hd4 : decodeNum cfg (encodeScriptNum 4) = .ok 4 := decodeNum_okCfg_encode hcfg (fitsNum_small 4 (by decide))
          cases hdec : decodeNum cfg (encodeScriptNum (Int.ofNat tx.inputs.size)) with
          | error e =>
            have hs2 : stepOne
                { ops := miniVmV2_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := miniVmV2_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } e := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ e rfl] at hok; simp [fail] at hok
          | ok av =>
            have hav : av = Int.ofNat tx.inputs.size := by
              unfold decodeNum at hdec
              split at hdec
              · cases hdec
              · split at hdec
                · cases hdec
                · rw [decode_encode_id] at hdec; exact (Except.ok.inj hdec).symm
            subst hav
            have hs2 : stepOne
                { ops := miniVmV2_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := miniVmV2_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .failedVerify := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, hd4, hne4]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ .failedVerify rfl] at hok; simp [fail] at hok

/-! ## Section 2: 100% Certified Shipped `blob1.hex` 83-Function Installer & 4-Input Dispatch -/

private theorem mv2_define_triple_spec (st : VmState) (pk1 pk2 : PushKind) (bodyBytes idBytes : ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip + 2 < st.ops.size)
    (hop0 : st.ops[st.ip]'(by omega) = .push pk1 bodyBytes)
    (hop1 : st.ops[st.ip + 1]'(by omega) = .push pk2 idBytes)
    (hop2 : st.ops[st.ip + 2]'hip = .opDefine)
    (hmin1 : isMinimalPush pk1 bodyBytes = true) (hmin2 : isMinimalPush pk2 idBytes = true)
    (hszB : bodyBytes.size ≤ 10000) (hszI : idBytes.size ≤ 7)
    (hfresh : fnLookup st.fnTable idBytes = none) :
    RunsTo 3 st { st with fnTable := (idBytes, bodyBytes) :: st.fnTable, ip := st.ip + 3 } := by
  have h1 := step1_push st pk1 bodyBytes he hcfg hact (by omega) hop0 hmin1 hszB
  have h2 := step1_push { st with stack := bodyBytes :: st.stack, ip := st.ip + 1 }
    pk2 idBytes he hcfg hact (by dsimp; omega) (by simpa using hop1) hmin2 (by change idBytes.size ≤ 10000; omega)
  have h3 := define_spec { st with stack := idBytes :: bodyBytes :: st.stack, ip := st.ip + 2 }
    idBytes bodyBytes st.stack he hact (by dsimp; omega) (by simpa using hop2) rfl
    (Nat.le_trans hszI hcfg.2.2.2) hfresh
  simpa [Nat.add_assoc] using runsTo_trans (runsTo_trans h1 h2) h3

private def mv2CheckDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match o0, o1, o2 with
  | .push pk1 b, .push pk2 id, .opDefine =>
    (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
  | .push pk1 b, .opSmallInt n, .opDefine =>
    (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
  | _, _, _ => false

private def mv2CheckDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => mv2CheckDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def mv2CheckDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => mv2CheckDefTriple ops ip idB bodyB && mv2CheckDefPairs ops (ip + 3) rest

private def mv2IdsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && mv2IdsDistinct ks

private theorem mv2_encodeScriptNum_small_1_16 (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
                n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact encodeScriptNum_of_pos_bytes 1 [1] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 2 [2] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 3 [3] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 6 [6] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 7 [7] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 8 [8] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 9 [9] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 10 [10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 12 [12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 13 [13] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 14 [14] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 15 [15] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact encodeScriptNum_of_pos_bytes 16 [16] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem mv2_runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : mv2CheckDefPairs ops ip pairs = true)
    (hdist : mv2IdsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil => subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [mv2CheckDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, mv2IdsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold mv2CheckDefTriple mv2CheckDefTripleOps at htriple
      cases h0 : ops[ip]? with
      | none => simp [h0] at htriple
      | some o0 =>
        cases h1 : ops[ip + 1]? with
        | none => simp [h0, h1] at htriple
        | some o1 =>
          cases h2 : ops[ip + 2]? with
          | none => simp [h0, h1, h2] at htriple
          | some o2 =>
            simp only [h0, h1, h2] at htriple
            have hlt2 : ip + 2 < ops.size := by
              apply Classical.byContradiction; intro hge
              have : ops[ip + 2]? = none := Array.getElem?_eq_none (by omega)
              rw [this] at h2; cases h2
            have hop0 : st.ops[st.ip]'(by rw [hops, hipEq]; omega) = o0 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h0]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop1 : st.ops[st.ip + 1]'(by rw [hops, hipEq]; omega) = o1 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h1]; exact Array.getElem?_eq_getElem (by omega))).symm
            have hop2 : st.ops[st.ip + 2]'(by rw [hops, hipEq]; omega) = o2 := by
              subst hops; subst hipEq; exact (Option.some.inj (by rw [← h2]; exact Array.getElem?_eq_getElem hlt2)).symm
            cases o0 with
            | push pk1 b =>
              cases o1 with
              | push pk2 id =>
                cases o2 with
                | opDefine =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hmin1⟩, hmin2⟩, hbSz⟩, hiSz⟩ := htriple
                  have hr := mv2_define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
                  simpa [hipEq] using hr
                | _ => simp at htriple
              | opSmallInt n =>
                cases o2 with
                | opDefine =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriple
                  obtain ⟨⟨⟨⟨⟨rfl, hn1, hn16⟩, hidEq⟩, hmin1⟩, hbSz⟩, hiSz⟩ := htriple
                  have h1s := step1_push st pk1 b he hcfg hact (by rw [hops, hipEq]; omega) hop0 hmin1 hbSz
                  have h2s := step1_smallInt { st with stack := b :: st.stack, ip := st.ip + 1 } n
                    he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop1)
                  rw [mv2_encodeScriptNum_small_1_16 n hn1 hn16, hidEq] at h2s
                  have h3s := define_spec { st with stack := idB :: b :: st.stack, ip := st.ip + 2 }
                    idB b st.stack he hact (by dsimp; rw [hops, hipEq]; omega) (by simpa using hop2) rfl
                    (Nat.le_trans hiSz hcfg.2.2.2) hfreshId
                  simpa [hipEq, Nat.add_assoc] using runsTo_trans (runsTo_trans h1s h2s) h3s
                | _ => simp at htriple
              | _ => simp at htriple
            | _ => simp at htriple
    have hdisjTl : ∀ id ∈ tl.map Prod.fst, fnLookup ((idB, bodyB) :: st.fnTable) id = none := by
      intro id hid
      have hne : idB ≠ id := by
        intro heq; subst heq
        have hany : (tl.map Prod.fst).any (fun x => x == idB) = true :=
          List.any_eq_true.mpr ⟨idB, hid, beq_self_eq_true _⟩
        rw [hany] at hnotInTl; cases hnotInTl
      rw [fnLookup_cons_ne (beq_false_of_ne hne)]
      exact hdisj id (List.mem_cons_of_mem _ hid)
    have hrec := ih (ip + 3) { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 }
      he hcfg hact hops rfl hrestChk htlDist hdisjTl
    have hcomb := runsTo_trans hstep3 hrec
    have hrev : tl.reverse ++ (idB, bodyB) :: st.fnTable = ((idB, bodyB) :: tl).reverse ++ st.fnTable := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen : 3 + 3 * tl.length = 3 * (tl.length + 1) := by omega
    rw [List.length_cons, ← hlen, ← Nat.add_assoc, ← hrev]; exact hcomb

private def mv2Blob1Keys : List ByteArray := miniVmV2_defPairs.map Prod.fst

set_option maxRecDepth 40000 in
private theorem mv2Blob1_ids_distinct : mv2IdsDistinct mv2Blob1Keys = true := by decide

set_option maxRecDepth 20000 in
private theorem mv2Blob1_no_neg1 : mv2Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = false := by decide

private def mv2CheckDefPairsList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: rest, (idB, bodyB) :: ps =>
    mv2CheckDefTripleOps o0 o1 o2 idB bodyB && mv2CheckDefPairsList rest ps
  | _, _ :: _ => false

private theorem mv2CheckDefPairs_of_list (ops : Array Opcode) :
    ∀ (ip : Nat) (ps : List (ByteArray × ByteArray)),
      mv2CheckDefPairsList (ops.toList.drop ip) ps = true →
      mv2CheckDefPairs ops ip ps = true
  | _, [], _ => rfl
  | ip, (idB, bodyB) :: ps, h => by
    cases hd : ops.toList.drop ip with
    | nil => rw [hd] at h; cases h
    | cons o0 r0 =>
      cases r0 with
      | nil => rw [hd] at h; cases h
      | cons o1 r1 =>
        cases r1 with
        | nil => rw [hd] at h; cases h
        | cons o2 r2 =>
          rw [hd] at h
          simp only [mv2CheckDefPairsList, Bool.and_eq_true] at h
          have hlen : ip + 2 < ops.size := by
            have hdl := congrArg List.length hd
            simp [List.length_drop] at hdl; omega
          have hget : ∀ k, (hk : ip + k < ops.size) →
              (ops.toList.drop ip)[k]'(by simp [List.length_drop]; omega) = ops[ip + k]'hk := by
            intro k hk; simp [List.getElem_drop]
          have ho0 : ops[ip]? = some o0 := by
            rw [Array.getElem?_eq_getElem (by omega)]; congr 1
            have := hget 0 (by omega); simp only [Nat.add_zero] at this; rw [← this]; simp [hd]
          have ho1 : ops[ip + 1]? = some o1 := by
            rw [Array.getElem?_eq_getElem (by omega)]; congr 1
            have := hget 1 (by omega); rw [← this]; simp [hd]
          have ho2 : ops[ip + 2]? = some o2 := by
            rw [Array.getElem?_eq_getElem hlen]; congr 1
            have := hget 2 hlen; rw [← this]; simp [hd]
          have hdrop3 : ops.toList.drop (ip + 3) = r2 := by rw [← List.drop_drop, hd]; rfl
          unfold mv2CheckDefPairs
          rw [Bool.and_eq_true]
          refine ⟨?_, mv2CheckDefPairs_of_list ops (ip + 3) ps (by rw [hdrop3]; exact h.2)⟩
          unfold mv2CheckDefTriple
          rw [ho0, ho1, ho2]; exact h.1

set_option maxRecDepth 80000 in
private theorem mv2Blob1_checkDefPairs : mv2CheckDefPairs miniVmV2_blob1_ops 0 miniVmV2_defPairs = true := by
  apply mv2CheckDefPairs_of_list
  unfold miniVmV2_blob1_ops miniVmV2_defPairs miniVmV2_fnTable
  simp only [List.toList_toArray, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
             List.cons_append, mv2CheckDefPairsList, mv2CheckDefTripleOps,
             beq_self_eq_true, Bool.true_and, Bool.and_true, isMinimalPush, ByteArray.size,
             mv2FnBody_66_size, mv2FnBody_5_size, mv2FnBody_69_size, mv2FnBody_70_size,
             mv2FnBody_12_size, mv2FnBody_10_size, mv2FnBody_71_size, mv2FnBody_35_size,
             mv2FnBody_72_size, mv2FnBody_73_size, mv2FnBody_75_size, mv2FnBody_76_size,
             mv2FnBody_36_size, mv2FnBody_65_size, mv2FnBody_78_size, mv2FnBody_79_size,
             mv2FnBody_80_size, mv2FnBody_81_size, mv2FnBody_82_size, mv2FnBody_60_size,
             mv2FnBody_61_size, mv2FnBody_62_size]
  decide

/-- **Shipped `minivm-v2/code/blob1.hex` 83-Function Table Installation Theorem:** -/
theorem miniVmV2_blob1_install_table (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = miniVmV2_blob1_ops) (hip : st.ip = 0)
    (hdisj : ∀ id ∈ miniVmV2_defPairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo 249 st { st with fnTable := miniVmV2_fnTable ++ st.fnTable, ip := 249 } := by
  have hlen : miniVmV2_defPairs.length = 83 := rfl
  have hrev : miniVmV2_defPairs.reverse = miniVmV2_fnTable := List.reverse_reverse _
  have h := mv2_runsTo_installDefPairs miniVmV2_blob1_ops miniVmV2_defPairs 0 st he hcfg hact hops hip
    mv2Blob1_checkDefPairs mv2Blob1_ids_distinct hdisj
  simpa [hlen, hrev] using h

theorem mv2FnLookup_role_head : fnLookup miniVmV2_fnTable (encodeScriptNum 60) = some mv2FnBody_60 := by
  rw [show encodeScriptNum 60 = ByteArray.mk #[0x3c] from encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem mv2FnLookup_role_code : fnLookup miniVmV2_fnTable (encodeScriptNum 61) = some mv2FnBody_61 := by
  rw [show encodeScriptNum 61 = ByteArray.mk #[0x3d] from encodeScriptNum_of_pos_bytes 61 [0x3d] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem mv2FnLookup_role_t0 : fnLookup miniVmV2_fnTable (encodeScriptNum 62) = some mv2FnBody_62 := by
  rw [show encodeScriptNum 62 = ByteArray.mk #[0x3e] from encodeScriptNum_of_pos_bytes 62 [0x3e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- Expected role body for `inputIndex` (`0 ↦ ROLE_HEAD`, `1 ↦ ROLE_CODE`, `2, 3 ↦ ROLE_T0`). -/
def mv2ExpectedRoleBody (inputIdx : Nat) : ByteArray :=
  match inputIdx with
  | 0 => mv2FnBody_60
  | 1 => mv2FnBody_61
  | _ => mv2FnBody_62

set_option maxRecDepth 20000 in
private theorem miniVmV2_blob1_ops_size : miniVmV2_blob1_ops.size = 255 := rfl
set_option maxRecDepth 20000 in
private theorem mv2Blob1_op_249 : miniVmV2_blob1_ops[249]'(by rw [miniVmV2_blob1_ops_size]; decide) = .opInputIndex := rfl
set_option maxRecDepth 20000 in
private theorem mv2Blob1_op_250 : miniVmV2_blob1_ops[250]'(by rw [miniVmV2_blob1_ops_size]; decide) = .opSmallInt 2 := rfl
set_option maxRecDepth 20000 in
private theorem mv2Blob1_op_251 : miniVmV2_blob1_ops[251]'(by rw [miniVmV2_blob1_ops_size]; decide) = .opMin := rfl
set_option maxRecDepth 20000 in
private theorem mv2Blob1_op_252 : miniVmV2_blob1_ops[252]'(by rw [miniVmV2_blob1_ops_size]; decide) = .push (.direct 1) (ByteArray.mk #[0x3c]) := rfl
set_option maxRecDepth 20000 in
private theorem mv2Blob1_op_253 : miniVmV2_blob1_ops[253]'(by rw [miniVmV2_blob1_ops_size]; decide) = .opAdd := rfl
set_option maxRecDepth 20000 in
private theorem mv2Blob1_op_254 : miniVmV2_blob1_ops[254]'(by rw [miniVmV2_blob1_ops_size]; decide) = .opInvoke := rfl

/-- **Shipped `minivm-v2/code/blob1.hex` 4-Input Role Dispatch Theorem:** -/
theorem miniVmV2_blob1_dispatch (st : VmState) (roleOps : Array Opcode)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = miniVmV2_blob1_ops) (hip : st.ip = 249)
    (htbl : HasMiniVmV2Table st.fnTable) (hidx : st.inputIndex < 4)
    (hdec : decodeBytecode (mv2ExpectedRoleBody st.inputIndex) = some roleOps) :
    RunsTo 6 st
      { st with
        ops := roleOps, ip := 0,
        controlStack := .callFrame miniVmV2_blob1_ops 255 st.codeSep :: st.controlStack } := by
  cases st with | mk ops ip cs stk alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip htbl hidx hdec ⊢
  subst hops; subst hip; subst he
  have hfitIdx : FitsNum (Int.ofNat idx) := fitsNum_small idx (by omega)
  have hfit2 : FitsNum 2 := fitsNum_small 2 (by decide)
  have hminEq : min (Int.ofNat idx) 2 = Int.ofNat (min idx 2) := by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide
  have hminLe2 : min idx 2 ≤ 2 := Nat.min_le_right _ _
  have hfitM : FitsNum (min (Int.ofNat idx) 2) := by rw [hminEq]; exact fitsNum_small _ (by omega)
  have hfit60 : FitsNum 60 := fitsNum_small 60 (by decide)
  have hfitId : FitsNum (min (Int.ofNat idx) 2 + 60) := by
    have hadd60 : Int.ofNat (min idx 2) + 60 = Int.ofNat (min idx 2 + 60) := rfl
    rw [hminEq, hadd60]; exact fitsNum_small _ (by omega)
  let s0 : VmState := {
    ops := miniVmV2_blob1_ops, ip := 249, codeSep := cs, stack := stk,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_inputIndex s0 rfl hact (by dsimp [s0]; rw [miniVmV2_blob1_ops_size]; decide) mv2Blob1_op_249
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stk, ip := 250 } 2
    rfl hact (by dsimp [s0]; rw [miniVmV2_blob1_ops_size]; decide) mv2Blob1_op_250
  have h2 := step1_min { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 251 }
    (Int.ofNat idx) 2 stk rfl hcfg hact (by dsimp [s0]; rw [miniVmV2_blob1_ops_size]; decide)
    mv2Blob1_op_251 hfitIdx hfit2 rfl
  rw [show (if Int.ofNat idx < 2 then Int.ofNat idx else 2) = min (Int.ofNat idx) 2 from by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide] at h2
  have h60bytes : ByteArray.mk #[0x3c] = encodeScriptNum 60 :=
    (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h3 := step1_push { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 252 }
    (.direct 1) (ByteArray.mk #[0x3c]) rfl hcfg hact (by dsimp [s0]; rw [miniVmV2_blob1_ops_size]; decide)
    mv2Blob1_op_252 (by decide) (by decide)
  rw [h60bytes] at h3
  have h4 := step1_add { s0 with stack := encodeScriptNum 60 :: encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 253 }
    (min (Int.ofNat idx) 2) 60 stk rfl hcfg hact (by dsimp [s0]; rw [miniVmV2_blob1_ops_size]; decide)
    mv2Blob1_op_253 hfitM hfit60 hfitId rfl
  have hlook : fnLookup fn (encodeScriptNum (min (Int.ofNat idx) 2 + 60)) =
      some (mv2ExpectedRoleBody idx) := by
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h]
    · exact mv2FnLookup_of_hasTable htbl mv2FnLookup_role_head
    · exact mv2FnLookup_of_hasTable htbl mv2FnLookup_role_code
    · exact mv2FnLookup_of_hasTable htbl mv2FnLookup_role_t0
    · exact mv2FnLookup_of_hasTable htbl mv2FnLookup_role_t0
  have h5 : RunsTo 1
      { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2 + 60) :: stk, ip := 254 }
      { s0 with
        ops := roleOps, ip := 0,
        controlStack := .callFrame miniVmV2_blob1_ops 255 cs :: ctrl } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [s0]; rw [miniVmV2_blob1_ops_size]; decide) mv2Blob1_op_254
    unfold stepOne stepActive
    simp only [s0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook, hdec]
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

private theorem miniVmV2_R_loop_forward (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (h4 : tx.sourceOutputs.size = 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV2_R) :
    RunsTo 36
      { ops := miniVmV2_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum 0 :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := miniVmV2_R_ops, ip := 14, codeSep := 0,
        stack := encodeScriptNum 4 :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none } := by
  have stepIter : ∀ (i : Nat) (hi : i < 4),
      RunsTo 9
        { ops := miniVmV2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV2_R_ops, ip := if i + 1 = 4 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 4 then [] else [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
    intro i hi
    have hact : executionIsActive [.loop 4 false] = true := rfl
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
    have hs5 := step1_dup
      { ops := miniVmV2_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat i)) sk rfl hact (by dsimp; decide) rfl rfl
    have hs6 : RunsTo 1
        { ops := miniVmV2_R_ops, ip := 6, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV2_R_ops, ip := 7, codeSep := 0, stack := miniVmV2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUtxoBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hU : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have hnotNeg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      have htoN : (Int.ofNat i).toNat = i := rfl
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hnotNeg, htoN, hU, hAllR i hi]
      exact pushChecked_okCfg (st := { ops := miniVmV2_R_ops, ip := 6, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) hcfg (by change miniVmV2_R.size ≤ 10000; rw [miniVmV2_R_size]; decide) _
    have hs7 : RunsTo 1
        { ops := miniVmV2_R_ops, ip := 7, codeSep := 0, stack := miniVmV2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV2_R_ops, ip := 8, codeSep := 0, stack := miniVmV2_R :: miniVmV2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opActiveBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hsub : miniVmV2_R_ops.extract 0 miniVmV2_R_ops.size = miniVmV2_R_ops :=
        Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, miniVmV2_encode_R]
      exact pushChecked_okCfg (st := { ops := miniVmV2_R_ops, ip := 7, codeSep := 0, stack := miniVmV2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) hcfg (by change miniVmV2_R.size ≤ 10000; rw [miniVmV2_R_size]; decide) _
    have hs8 := step1_equalVerify
      { ops := miniVmV2_R_ops, ip := 8, codeSep := 0, stack := miniVmV2_R :: miniVmV2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      miniVmV2_R miniVmV2_R (encodeScriptNum (Int.ofNat i) :: sk) rfl hact (by dsimp; decide) rfl rfl rfl
    have hs9 : RunsTo 1
        { ops := miniVmV2_R_ops, ip := 9, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV2_R_ops, ip := 10, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .op1Add rfl (by dsimp; decide) rfl
      unfold stepOne stepActive unaryNumOp
      have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
    have hs10 := step1_dup
      { ops := miniVmV2_R_ops, ip := 10, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat (i + 1))) sk rfl hact (by dsimp; decide) rfl rfl
    have hs11 := step1_smallInt
      { ops := miniVmV2_R_ops, ip := 11, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      4 rfl hact (by dsimp; decide) rfl
    have hs12 : RunsTo 1
        { ops := miniVmV2_R_ops, ip := 12, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV2_R_ops, ip := 13, codeSep := 0, stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opNumEqual rfl (by dsimp; decide) rfl
      unfold stepOne stepActive binaryCmpOp
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfit4, decodeNum_okCfg_encode hcfg hfitI1]
    have hs13 : RunsTo 1
        { ops := miniVmV2_R_ops, ip := 13, codeSep := 0, stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := miniVmV2_R_ops, ip := if i + 1 = 4 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 4 then [] else [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUntil rfl (by dsimp; decide) rfl
      unfold stepOne
      by_cases h4eq : i + 1 = 4
      · simp [h4eq, executionIsActive, encodeBool, toBool, toBoolBytes]
      · have hne : (Int.ofNat (i + 1) == 4) = false := by simp; omega
        rw [hne]; simp [h4eq, executionIsActive, encodeBool, toBool, toBoolBytes]
    exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hs5 hs6) hs7) hs8) hs9) hs10) hs11) hs12) hs13
  have r0 := stepIter 0 (by decide)
  have r1 := stepIter 1 (by decide)
  have r2 := stepIter 2 (by decide)
  have r3 := stepIter 3 (by decide)
  simp only [show (0 + 1 = 4) ↔ False by decide, show (1 + 1 = 4) ↔ False by decide,
             show (2 + 1 = 4) ↔ False by decide, show (3 + 1 = 4) ↔ True by decide, ↓reduceIte] at r0 r1 r2 r3
  exact runsTo_trans (runsTo_trans (runsTo_trans r0 r1) r2) r3

private theorem miniVmV2_R_e2e_dispatch_aux (blob : ByteArray)
    (hblobSz : blob.size = 8834) (hsha : Sha256.sha256 blob = miniVmV2_codeHash)
    (hdecBlob : decodeBytecode blob = some miniVmV2_blob1_ops)
    (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (u1Tail : ByteArray) (roleOps : Array Opcode)
    (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (hidx : inputIdx < 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV2_R)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x82, 0x22] ++ blob ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (mv2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 315
      { ops := miniVmV2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame miniVmV2_blob1_ops 255 0,
          .callFrame miniVmV2_R_ops 33 0],
        fnTable := miniVmV2_fnTable ++ [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  let st0 : VmState := {
    ops := miniVmV2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
    controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
  have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
  have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
  have hfit8834 : FitsNum 8834 := fitsNum_small 8834 (by decide)
  have h0 : RunsTo 1 st0 { st0 with stack := encodeScriptNum 4 :: sk, ip := 1 } := by
    apply runsTo_step_eq _ _ .opTxInputCount rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN4]; rfl
  have h1 := step1_smallInt { st0 with stack := encodeScriptNum 4 :: sk, ip := 1 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have h2 := step1_numEqualVerify { st0 with stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk, ip := 2 }
    4 4 sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit4 hfit4 rfl rfl
  have h3 := step1_push { st0 with stack := sk, ip := 3 } .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 : RunsTo 1 { st0 with stack := encodeScriptNum 0 :: sk, ip := 4 }
      { st0 with stack := encodeScriptNum 0 :: sk, controlStack := [.loop 4 false], ip := 5 } := by
    apply runsTo_step_eq _ _ .opBegin rfl (by dsimp [st0]; decide) rfl
    unfold stepOne; simp [st0, hact]
  have hLoop := miniVmV2_R_loop_forward tx inputIdx cfg hcfg sk hSrc4 hAllR
  have h14 := step1_drop { st0 with stack := encodeScriptNum 4 :: sk, ip := 14 } (encodeScriptNum 4) sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_smallInt { st0 with stack := sk, ip := 15 } 1 rfl hact (by dsimp [st0]; decide) rfl
  let u1 := ByteArray.mk #[0x4d, 0x82, 0x22] ++ blob ++ u1Tail
  have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
  have h16 : RunsTo 1 { st0 with stack := encodeScriptNum 1 :: sk, ip := 16 }
      { st0 with stack := u1 :: sk, ip := 17 } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg hfit1
    have hnn1 : ¬ ((1 : Int) < 0) := by decide
    have htn1 : (1 : Int).toNat = 1 := rfl
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1, hnn1, htn1, hIn1]
    have hSzU1 : u1.data.size ≤ 10000 := by change u1.size ≤ 10000; dsimp only [u1]; rw [← hU1]; exact hU1Sz
    change pushChecked _ (tx.inputs[1]'(by omega)).unlockingBytecode sk = _
    rw [hU1]
    exact pushChecked_okCfg (st := { st0 with stack := encodeScriptNum 1 :: sk, ip := 16 }) hcfg hSzU1 _
  have h17 := step1_smallInt { st0 with stack := u1 :: sk, ip := 17 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have hu1_ge3 : 3 ≤ u1.size := by
    change 3 ≤ u1.data.size; simp only [u1, ba_data_append, Array.size_append]; change 3 ≤ (3 + blob.data.size) + u1Tail.data.size; omega
  have h18 := step1_split { st0 with stack := encodeScriptNum 3 :: u1 :: sk, ip := 18 }
    3 u1 sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit3 rfl hu1_ge3
  have hSplit3L : u1.extract 0 3 = ByteArray.mk #[0x4d, 0x82, 0x22] := by
    apply ba_ext
    rw [ba_data_extract _ 0 3 (by decide)]
    apply Array.toList_inj.mp
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, u1, ba_data_append, Array.toList_append]
    rw [List.append_assoc, List.take_append_of_le_length (by decide)]; rfl
  have hSplit3R : u1.extract 3 u1.size = blob ++ u1Tail := by
    apply ba_ext
    rw [ba_data_extract _ 3 u1.size hu1_ge3]
    apply Array.toList_inj.mp
    have hu1Sz : u1.size = 3 + blob.data.size + u1Tail.data.size := by
      change u1.data.size = _; simp only [u1, ba_data_append, Array.size_append]; rfl
    rw [hu1Sz]
    simp only [Array.toList_extract, List.extract_eq_take_drop, u1, ba_data_append, Array.toList_append]
    rw [List.append_assoc, List.drop_append_of_le_length (by decide)]
    have hd3 : List.drop 3 ([77, 130, 34] : List UInt8) = [] := rfl
    change List.take (3 + blob.data.size + u1Tail.data.size - 3)
      (List.drop 3 ([77, 130, 34] : List UInt8) ++ (blob.data.toList ++ u1Tail.data.toList)) = _
    rw [hd3, List.nil_append]
    apply List.take_of_length_le
    rw [List.length_append, Array.length_toList, Array.length_toList]; omega
  rw [hSplit3L, hSplit3R] at h18
  have h19 := step1_swap { st0 with stack := (blob ++ u1Tail) :: ByteArray.mk #[0x4d, 0x82, 0x22] :: sk, ip := 19 }
    (blob ++ u1Tail) (ByteArray.mk #[0x4d, 0x82, 0x22]) sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h20 := step1_push { st0 with stack := ByteArray.mk #[0x4d, 0x82, 0x22] :: (blob ++ u1Tail) :: sk, ip := 20 }
    (.direct 3) (ByteArray.mk #[0x4d, 0x82, 0x22]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h21 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x4d, 0x82, 0x22] :: ByteArray.mk #[0x4d, 0x82, 0x22] :: (blob ++ u1Tail) :: sk, ip := 21 }
    (ByteArray.mk #[0x4d, 0x82, 0x22]) (ByteArray.mk #[0x4d, 0x82, 0x22]) ((blob ++ u1Tail) :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have h8834Eq : ByteArray.mk #[0x82, 0x22] = encodeScriptNum 8834 :=
    (encodeScriptNum_of_pos_bytes 8834 [0x82, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h22 := step1_push { st0 with stack := (blob ++ u1Tail) :: sk, ip := 22 }
    (.direct 2) (ByteArray.mk #[0x82, 0x22]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [h8834Eq] at h22
  have hrem_ge : 8834 ≤ (blob ++ u1Tail).size := by
    change 8834 ≤ (blob ++ u1Tail).data.size
    rw [ba_data_append, Array.size_append]
    have hb : blob.data.size = 8834 := hblobSz
    omega
  have h23 := step1_split { st0 with stack := encodeScriptNum 8834 :: (blob ++ u1Tail) :: sk, ip := 23 }
    8834 (blob ++ u1Tail) sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit8834 rfl hrem_ge
  have hSplitBL : (blob ++ u1Tail).extract 0 8834 = blob := by
    apply ba_ext
    rw [ba_data_extract _ 0 8834 (by decide)]
    apply Array.toList_inj.mp
    have hb : blob.data.toList.length = 8834 := hblobSz
    simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hSplitBL] at h23
  have h24 := step1_drop { st0 with stack := (blob ++ u1Tail).extract 8834 (blob ++ u1Tail).size :: blob :: sk, ip := 24 }
    _ (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h25 := step1_dup { st0 with stack := blob :: sk, ip := 25 } blob sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h26 := step1_sha256 { st0 with stack := blob :: blob :: sk, ip := 26 }
    blob (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl
  rw [hsha] at h26
  have h27 := step1_push { st0 with stack := miniVmV2_codeHash :: blob :: sk, ip := 27 }
    (.direct 32) miniVmV2_codeHash rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h28 := step1_equalVerify { st0 with stack := miniVmV2_codeHash :: miniVmV2_codeHash :: blob :: sk, ip := 28 }
    miniVmV2_codeHash miniVmV2_codeHash (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have h29 : RunsTo 1 { st0 with stack := blob :: sk, ip := 29 }
      { st0 with stack := ByteArray.mk #[0x81] :: blob :: sk, ip := 30 } := by
    apply runsTo_step_eq _ _ .op1Negate rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, hact, encodeScriptNum, encodeScriptNumBytes, encodeNatLE, attachSign]
  have h30 := define_spec { st0 with stack := ByteArray.mk #[0x81] :: blob :: sk, ip := 30 }
    (ByteArray.mk #[0x81]) blob sk rfl hact (by dsimp [st0]; decide) rfl rfl (Nat.le_trans (by decide) hcfg.2.2.2) rfl
  have h31 : RunsTo 1 { st0 with stack := sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 31 }
      { st0 with stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 32 } := by
    apply runsTo_step_eq _ _ .op1Negate rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, hact, encodeScriptNum, encodeScriptNumBytes, encodeNatLE, attachSign]
  have h32 : RunsTo 1 { st0 with stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], blob)], ip := 32 }
      { ops := miniVmV2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [.callFrame miniVmV2_R_ops 33 0],
        fnTable := [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hlu : fnLookup [(ByteArray.mk #[0x81], blob)] (ByteArray.mk #[0x81]) = some blob := by simp [fnLookup]
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlu, hdecBlob]
  have hDisj : ∀ id ∈ miniVmV2_defPairs.map Prod.fst,
      fnLookup [(ByteArray.mk #[0x81], blob)] id = none := by
    intro id hid
    have hne : (ByteArray.mk #[0x81] == id) = false := by
      cases hEq : (ByteArray.mk #[0x81] == id) with
      | false => rfl
      | true =>
        have hidEq : id = ByteArray.mk #[0x81] := (beq_iff_eq.mp hEq).symm
        subst hidEq
        have hany : mv2Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = true :=
          List.any_eq_true.mpr ⟨ByteArray.mk #[0x81], hid, beq_self_eq_true _⟩
        rw [mv2Blob1_no_neg1] at hany; cases hany
    simp [fnLookup, hne]
  have hInstall := miniVmV2_blob1_install_table
    { ops := miniVmV2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
      controlStack := [.callFrame miniVmV2_R_ops 33 0],
      fnTable := [(ByteArray.mk #[0x81], blob)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg rfl rfl rfl hDisj
  have hDisp := miniVmV2_blob1_dispatch
    { ops := miniVmV2_blob1_ops, ip := 249, codeSep := 0, stack := sk, altStack := [],
      controlStack := [.callFrame miniVmV2_R_ops 33 0],
      fnTable := miniVmV2_fnTable ++ [(ByteArray.mk #[0x81], blob)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    roleOps rfl hcfg rfl rfl rfl ⟨[(ByteArray.mk #[0x81], blob)], rfl⟩ hidx hdecRole
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hLoop h14) h15) h16) h17) h18) h19) h20) h21
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h22 h23) h24) h25) h26) h27) h28) h29) h30) h31) h32
  exact runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) (runsTo_trans hInstall hDisp)

/-- **Full End-to-End Shipped `minivm-v2/code/R.hex` + `code/blob1.hex` Dispatch Theorem:** -/
theorem miniVmV2_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (hidx : inputIdx < 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = miniVmV2_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x82, 0x22] ++ miniVmV2_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (mv2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 315
      { ops := miniVmV2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame miniVmV2_blob1_ops 255 0,
          .callFrame miniVmV2_R_ops 33 0],
        fnTable := miniVmV2_fnTable ++ [(ByteArray.mk #[0x81], miniVmV2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } :=
  miniVmV2_R_e2e_dispatch_aux miniVmV2_blob1 miniVmV2_blob1_size miniVmV2_sha256_blob1
    miniVmV2_decode_blob1 tx inputIdx cfg hcfg sk u1Tail roleOps hN4 hSrc4 hidx hAllR hU1 hU1Sz hdecRole

/-! ## Section 3: 7 Exact-Byte-Reuse Base `OP_DEFINE` Functions (`15, 59, 23, 34, 14, 21, 44`) -/

theorem mv2FnBody_15_eq : mv2FnBody_15 = v2FnBody_22 := by decide
theorem mv2FnBody_59_eq : mv2FnBody_59 = v2FnBody_17 := by decide
theorem mv2FnBody_23_eq : mv2FnBody_23 = v2FnBody_33 := by decide
theorem mv2FnBody_34_eq : mv2FnBody_34 = v2FnBody_66 := by decide
theorem mv2FnBody_14_eq : mv2FnBody_14 = v2FnBody_7 := by decide
theorem mv2FnBody_21_eq : mv2FnBody_21 = v2FnBody_28 := by decide
theorem mv2FnBody_44_eq : mv2FnBody_44 = v2FnBody_74 := by decide

theorem decode_mv2FnBody_15 : decodeBytecode mv2FnBody_15 = some fnOps_17 := by
  rw [mv2FnBody_15_eq]; exact decode_v2FnBody_22
abbrev cert_mv2_fn15_P_CONST := @cert_v2_fn22_P_CONST

theorem decode_mv2FnBody_59 : decodeBytecode mv2FnBody_59 = some fnOps_15 := by
  rw [mv2FnBody_59_eq]; exact decode_v2FnBody_17
abbrev cert_mv2_fn59_P_PK := @cert_v2_fn17_P_PK

theorem decode_mv2FnBody_23 : decodeBytecode mv2FnBody_23 = some fnOps_23 := by
  rw [mv2FnBody_23_eq]; exact decode_v2FnBody_33
abbrev cert_mv2_fn23_SLICE_24 := @cert_v2_fn33_SLICE_24

theorem decode_mv2FnBody_34 : decodeBytecode mv2FnBody_34 = some fnOps_44 := by
  rw [mv2FnBody_34_eq]; exact decode_v2FnBody_66
abbrev cert_mv2_fn34_OBS := @cert_v2_fn66_OBS

theorem decode_mv2FnBody_14 : decodeBytecode mv2FnBody_14 = some v2FnOps_7 := by
  rw [mv2FnBody_14_eq]; exact decode_v2FnBody_7
abbrev cert_mv2_fn14_UNP_U64_RAW := @cert_v2_fn7_UNP_U64_RAW

theorem decode_mv2FnBody_21 : decodeBytecode mv2FnBody_21 = some v2FnOps_28 := by
  rw [mv2FnBody_21_eq]; exact decode_v2FnBody_28
abbrev cert_mv2_fn21_SHL_136 := @cert_v2_fn28_SHL_136

theorem decode_mv2FnBody_44 : decodeBytecode mv2FnBody_44 = some v2FnOps_74 := by
  rw [mv2FnBody_44_eq]; exact decode_v2FnBody_74
abbrev cert_mv2_fn44_ALT_DRAIN_SENTINEL := @cert_v2_fn74_ALT_DRAIN_SENTINEL

/-! ## Section 4: `fn 67` (`UNP_F` + `iff`), `fn 58` (`CHK_POW` + `iff`), `fn 41` (`CHK_U64_LOOP`) -/

theorem mv2FnLookup_14_num : fnLookup miniVmV2_fnTable (encodeScriptNum 14) = some mv2FnBody_14 := by
  rw [show encodeScriptNum 14 = ByteArray.mk #[0x0e] from encodeScriptNum_of_pos_bytes 14 [0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem mv2FnLookup_15_num : fnLookup miniVmV2_fnTable (encodeScriptNum 15) = some mv2FnBody_15 := by
  rw [show encodeScriptNum 15 = ByteArray.mk #[0x0f] from encodeScriptNum_of_pos_bytes 15 [0x0f] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

def mv2FnOps_67 : Array Opcode :=
  #[.opSmallInt 14, .opInvoke, .opDup, .opSmallInt 15, .opInvoke, .opLessThan, .opVerify]

theorem decode_mv2FnBody_67 : decodeBytecode mv2FnBody_67 = some mv2FnOps_67 :=
  decode_of_list_eq mv2FnBody_67 mv2FnOps_67 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn67_UNP_F :
    FnSpec mv2FnOps_67 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 11 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 8 ∧
        FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, bs, rest, hbsSz, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let x := Int.ofNat (decodeNatLE bs.data.toList)
  have hxFit : FitsNum x := fitsNum_canon hcan
  let st0 : VmState := {
    ops := mv2FnOps_67, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt st0 14 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: bs :: rest, ip := 1 }
    (encodeScriptNum 14) mv2FnBody_14 (bs :: rest) (encodeScriptNum x :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, bs, rest, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum x :: rest, ip := 2 }
    (encodeScriptNum x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_smallInt { st0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 3 }
    15 rfl hact (by dsimp [st0]; decide) rfl
  have h4 := invoke_spec_fn cert_mv2_fn15_P_CONST
    { st0 with stack := encodeScriptNum 15 :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (encodeScriptNum 15) mv2FnBody_15 (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) altOut fnOut 1
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_15_num) decode_mv2FnBody_15
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
    x P (encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hxFit fitsNum_P rfl
  have hltTrue : (decide (x < P)) = true := decide_eq_true hcan.2
  rw [hltTrue] at h5
  have h6 := step1_verify { st0 with stack := encodeBool true :: encodeScriptNum x :: rest, ip := 6 }
    (encodeBool true) (encodeScriptNum x :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6

/-- **Bidirectional `iff` certification of shipped `mv2FnBody_67` (`UNP_F`, 7 B):** -/
theorem cert_mv2_fn67_UNP_F_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn)
    (bs : ByteArray) (hbsSz : bs.size = 8) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 11) :
    let st0 : VmState := {
      ops := mv2FnOps_67, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
      FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) := by
  intro st0 fin
  let x := Int.ofNat (decodeNatLE bs.data.toList)
  have hlt64 : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have := decodeNatLE_lt_256_pow bs.data.toList
    have hlen : bs.data.toList.length = 8 := hbsSz
    rw [hlen] at this; exact this
  have hxFit : FitsNum x := fitsNum_small _ (by omega)
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have h0 := step1_smallInt st0 14 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: bs :: rest, ip := 1 }
    (encodeScriptNum 14) mv2FnBody_14 (bs :: rest) (encodeScriptNum x :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, bs, rest, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum x :: rest, ip := 2 }
    (encodeScriptNum x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_smallInt { st0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 3 }
    15 rfl hact (by dsimp [st0]; decide) rfl
  have h4 := invoke_spec_fn cert_mv2_fn15_P_CONST
    { st0 with stack := encodeScriptNum 15 :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (encodeScriptNum 15) mv2FnBody_15 (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) [] fn 1
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_15_num) decode_mv2FnBody_15
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
    x P (encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hxFit fitsNum_P rfl
  have hPre : RunsTo 10 st0 { st0 with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 6 } :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5
  have hfin6 : fin = runLoop (fuel - 10) { st0 with stack := encodeBool (decide (x < P)) :: encodeScriptNum x :: rest, ip := 6 } := by
    have h := hPre (fuel - 10)
    rw [show 10 + (fuel - 10) = fuel by omega] at h; exact h
  constructor
  · intro ⟨hok, _⟩
    rw [hfin6] at hok
    by_cases hlt : x < P
    · exact ⟨Int.natCast_nonneg _, hlt⟩
    · have hfalse : decide (x < P) = false := decide_eq_false hlt
      rw [hfalse] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < mv2FnOps_67.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: encodeScriptNum x :: rest, ip := 6 } .opVerify =
          fail { st0 with stack := encodeBool false :: encodeScriptNum x :: rest, ip := 6 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok; simp [fail] at hok
  · intro hcan
    have hfull := cert_mv2_fn67_UNP_F tx idx cfg fn (bs :: rest) [] 11 (encodeScriptNum x :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, bs, rest, hbsSz, hcan, rfl, rfl⟩ 0 [] hact (fuel - 11)
    rw [show 11 + (fuel - 11) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 11) { st0 with stack := encodeScriptNum x :: rest, ip := 7 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

def mv2FnOps_58 : Array Opcode :=
  #[.opRot, .opSmallInt 3, .opCat, .opRot, .opCat, .opSha256, .opDup,
    .opSmallInt 4, .opSplit, .opDrop, .opSmallInt 14, .opInvoke, .opRot, .opLessThan, .opVerify]

theorem decode_mv2FnBody_58 : decodeBytecode mv2FnBody_58 = some mv2FnOps_58 :=
  decode_of_list_eq mv2FnBody_58 mv2FnOps_58 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn58_CHK_POW :
    FnSpec mv2FnOps_58 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 18 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (nonce state : ByteArray) (bound : Int) (rest : List ByteArray),
        state.size ≤ 64 ∧ nonce.size ≤ 64 ∧ FitsNum bound ∧
        chkPowValid state nonce bound ∧
        sin = encodeScriptNum bound :: nonce :: state :: rest ∧
        sout = chkPowNext state nonce :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, nonce, state, bound, rest, hstSz, hnoSz, hbdFit, hpow, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let h := chkPowNext state nonce
  have hhSz : h.size = 32 := sha256_size _
  have h1Sz : (state ++ ByteArray.mk #[0x03]).data.size ≤ 65 := by
    rw [ba_data_append, Array.size_append]; change state.size + 1 ≤ 65; omega
  have h2Sz : ((state ++ ByteArray.mk #[0x03]) ++ nonce).data.size ≤ 129 := by
    rw [ba_data_append, Array.size_append]; change (state ++ ByteArray.mk #[0x03]).data.size + nonce.size ≤ 129; omega
  have h4Sz : (h.extract 0 4).size = 4 := by rw [ba_size_extract h 0 4 (by decide), hhSz]; decide
  have hvalEq : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) = decodeScriptNum (h.extract 0 4 ++ ByteArray.mk #[0x00]) :=
    (decodeScriptNum_append_zeroByte (h.extract 0 4)).symm
  have hvalLt : decodeNatLE (h.extract 0 4).data.toList < 256 ^ 4 := by
    have := decodeNatLE_lt_256_pow (h.extract 0 4).data.toList
    have hl : (h.extract 0 4).data.toList.length = 4 := h4Sz
    rw [hl] at this; exact this
  have hvalFit : FitsNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) := fitsNum_small _ (by omega)
  let st0 : VmState := {
    ops := mv2FnOps_58, ip := 0, codeSep := cs, stack := encodeScriptNum bound :: nonce :: state :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_rot st0 (encodeScriptNum bound) nonce state rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_smallInt { st0 with stack := state :: encodeScriptNum bound :: nonce :: rest, ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h3bytes : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h3bytes] at s1
  have s2 := step1_cat { st0 with stack := ByteArray.mk #[0x03] :: state :: encodeScriptNum bound :: nonce :: rest, ip := 2 }
    state (ByteArray.mk #[0x03]) (encodeScriptNum bound :: nonce :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s3 := step1_rot { st0 with stack := (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: nonce :: rest, ip := 3 }
    (state ++ ByteArray.mk #[0x03]) (encodeScriptNum bound) nonce rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_cat { st0 with stack := nonce :: (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: rest, ip := 4 }
    (state ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s5 := step1_sha256 { st0 with stack := ((state ++ ByteArray.mk #[0x03]) ++ nonce) :: encodeScriptNum bound :: rest, ip := 5 }
    ((state ++ ByteArray.mk #[0x03]) ++ nonce) (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_dup { st0 with stack := h :: encodeScriptNum bound :: rest, ip := 6 }
    h (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_smallInt { st0 with stack := h :: h :: encodeScriptNum bound :: rest, ip := 7 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have s8 := step1_split { st0 with stack := encodeScriptNum 4 :: h :: h :: encodeScriptNum bound :: rest, ip := 8 }
    4 h (h :: encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by rw [hhSz]; decide)
  have s9 := step1_drop { st0 with stack := h.extract 4 h.size :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 9 }
    _ (h.extract 0 4 :: h :: encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 14 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (encodeScriptNum 14) mv2FnBody_14 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, h.extract 0 4, h :: encodeScriptNum bound :: rest, by omega, rfl, rfl⟩
  have s12 := step1_rot { st0 with stack := encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest, ip := 12 }
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList))) h (encodeScriptNum bound) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_lt { st0 with stack := encodeScriptNum bound :: encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: rest, ip := 13 }
    (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) bound (h :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvalFit hbdFit rfl
  have hltTrue : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = true := by
    rw [hvalEq]; exact decide_eq_true hpow
  rw [hltTrue] at s13
  have s14 := step1_verify { st0 with stack := encodeBool true :: h :: rest, ip := 14 }
    (encodeBool true) (h :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s8 s9) s10) s11) s12) s13) s14
  exact runsTo_trans hA hB

/-- **Bidirectional `iff` certification of shipped `mv2FnBody_58` (`CHK_POW`, 15 B):** -/
theorem cert_mv2_fn58_CHK_POW_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn)
    (nonce state : ByteArray) (hstSz : state.size ≤ 64) (hnoSz : nonce.size ≤ 64)
    (bound : Int) (hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 18) :
    let h := chkPowNext state nonce
    let st0 : VmState := {
      ops := mv2FnOps_58, ip := 0, codeSep := 0,
      stack := encodeScriptNum bound :: nonce :: state :: rest,
      altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound := by
  intro h st0 fin
  have hhSz : h.size = 32 := sha256_size _
  have h1Sz : (state ++ ByteArray.mk #[0x03]).data.size ≤ 65 := by
    rw [ba_data_append, Array.size_append]; change state.size + 1 ≤ 65; omega
  have h2Sz : ((state ++ ByteArray.mk #[0x03]) ++ nonce).data.size ≤ 129 := by
    rw [ba_data_append, Array.size_append]; change (state ++ ByteArray.mk #[0x03]).data.size + nonce.size ≤ 129; omega
  have h4Sz : (h.extract 0 4).size = 4 := by rw [ba_size_extract h 0 4 (by decide), hhSz]; decide
  have hvalEq : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) = decodeScriptNum (h.extract 0 4 ++ ByteArray.mk #[0x00]) :=
    (decodeScriptNum_append_zeroByte (h.extract 0 4)).symm
  have hvalLt : decodeNatLE (h.extract 0 4).data.toList < 256 ^ 4 := by
    have := decodeNatLE_lt_256_pow (h.extract 0 4).data.toList
    have hl : (h.extract 0 4).data.toList.length = 4 := h4Sz
    rw [hl] at this; exact this
  have hvalFit : FitsNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) := fitsNum_small _ (by omega)
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have s0 := step1_rot st0 (encodeScriptNum bound) nonce state rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_smallInt { st0 with stack := state :: encodeScriptNum bound :: nonce :: rest, ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h3bytes : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h3bytes] at s1
  have s2 := step1_cat { st0 with stack := ByteArray.mk #[0x03] :: state :: encodeScriptNum bound :: nonce :: rest, ip := 2 }
    state (ByteArray.mk #[0x03]) (encodeScriptNum bound :: nonce :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s3 := step1_rot { st0 with stack := (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: nonce :: rest, ip := 3 }
    (state ++ ByteArray.mk #[0x03]) (encodeScriptNum bound) nonce rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_cat { st0 with stack := nonce :: (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: rest, ip := 4 }
    (state ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s5 := step1_sha256 { st0 with stack := ((state ++ ByteArray.mk #[0x03]) ++ nonce) :: encodeScriptNum bound :: rest, ip := 5 }
    ((state ++ ByteArray.mk #[0x03]) ++ nonce) (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_dup { st0 with stack := h :: encodeScriptNum bound :: rest, ip := 6 }
    h (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_smallInt { st0 with stack := h :: h :: encodeScriptNum bound :: rest, ip := 7 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have s8 := step1_split { st0 with stack := encodeScriptNum 4 :: h :: h :: encodeScriptNum bound :: rest, ip := 8 }
    4 h (h :: encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by rw [hhSz]; decide)
  have s9 := step1_drop { st0 with stack := h.extract 4 h.size :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 9 }
    _ (h.extract 0 4 :: h :: encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 14 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (encodeScriptNum 14) mv2FnBody_14 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, h.extract 0 4, h :: encodeScriptNum bound :: rest, by omega, rfl, rfl⟩
  have s12 := step1_rot { st0 with stack := encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest, ip := 12 }
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList))) h (encodeScriptNum bound) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_lt { st0 with stack := encodeScriptNum bound :: encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: rest, ip := 13 }
    (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) bound (h :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvalFit hbdFit rfl
  have hPre : RunsTo 17 st0
      { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } :=
    runsTo_trans
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s7 s8) s9) s10) s11) s12) s13)
  have hfin14 : fin = runLoop (fuel - 17)
      { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } := by
    have hp := hPre (fuel - 17)
    rw [show 17 + (fuel - 17) = fuel by omega] at hp; exact hp
  constructor
  · intro ⟨hok, _⟩
    rw [hfin14] at hok
    by_cases hlt : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound
    · unfold chkPowValid; rw [← hvalEq]; exact hlt
    · have hfalse : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = false := decide_eq_false hlt
      rw [hfalse] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 14 < mv2FnOps_58.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .opVerify =
          fail { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok; simp [fail] at hok
  · intro hpow
    have hfull := cert_mv2_fn58_CHK_POW tx idx cfg fn (encodeScriptNum bound :: nonce :: state :: rest) [] 18 (h :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, nonce, state, bound, rest, hstSz, hnoSz, hbdFit, hpow, rfl, rfl⟩ 0 [] hact (fuel - 18)
    rw [show 18 + (fuel - 18) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 18) { st0 with stack := h :: rest, ip := 15 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

/-- `fn 41` (`CHK_U64_LOOP`, 12 B, 11 ops): verifies every 8-byte u64le limb in `bs` (`bs.size = 8 * n`, `n ≥ 1`)
    is strictly canonical `< P` via `UNP_F` (`fn 67`). -/
def mv2FnOps_41 : Array Opcode :=
  #[.opBegin, .opSmallInt 8, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x43]),
    .opInvoke, .opDrop, .opSize, .opNot, .opUntil, .opDrop]

theorem decode_mv2FnBody_41 : decodeBytecode mv2FnBody_41 = some mv2FnOps_41 :=
  decode_of_list_eq mv2FnBody_41 mv2FnOps_41 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn41_CHK_U64_LOOP :
    FnSpec mv2FnOps_41 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (n : Nat) (rest : List ByteArray),
        1 ≤ n ∧ bs.size = 8 * n ∧ bs.size ≤ 10000 ∧
        (∀ i < n, FpCanon (Int.ofNat (decodeNatLE (bs.extract (8 * i) (8 * (i + 1))).data.toList))) ∧
        cost = 2 + 20 * n ∧
        sin = bs :: rest ∧
        sout = rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, bs, n, rest, hn1, hbsSz, hbsLe, hcan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin
  rw [hsout]
  have hloop : ∀ (k : Nat) (cur : ByteArray),
      1 ≤ k → cur.size = 8 * k → cur.size ≤ 10000 →
      (∀ i < k, FpCanon (Int.ofNat (decodeNatLE (cur.extract (8 * i) (8 * (i + 1))).data.toList))) →
      RunsTo (20 * k)
        { ops := mv2FnOps_41, ip := 1, codeSep := cs, stack := cur :: rest, altStack := altOut,
          controlStack := .loop 0 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_41, ip := 10, codeSep := cs, stack := ByteArray.empty :: rest, altStack := altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ m ih =>
      intro cur _ hcurSz hcurLe hcurCan
      have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by
        simp [executionIsActive, hact]
      let hd := cur.extract 0 8
      let tl := cur.extract 8 cur.size
      have hhdSz : hd.size = 8 := by rw [ba_size_extract cur 0 8 (by decide)]; omega
      have htlSz : tl.size = 8 * m := by rw [ba_size_extract cur 8 cur.size (by omega)]; omega
      have hhdCan : FpCanon (Int.ofNat (decodeNatLE hd.data.toList)) := by
        simpa [hd] using hcurCan 0 (by omega)
      let st1 : VmState := {
        ops := mv2FnOps_41, ip := 1, codeSep := cs, stack := cur :: rest, altStack := altOut,
        controlStack := .loop 0 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      have s1 := step1_smallInt st1 8 rfl hactL (by dsimp [st1]; decide) rfl
      have s2 := step1_split { st1 with stack := encodeScriptNum 8 :: cur :: rest, ip := 2 }
        8 cur rest rfl hcfg hactL (by dsimp [st1]; decide) rfl (fitsNum_small 8 (by decide)) rfl (by omega)
      have s3 := step1_swap { st1 with stack := tl :: hd :: rest, ip := 3 } tl hd rest rfl hactL (by dsimp [st1]; decide) rfl rfl
      have s4 := step1_push { st1 with stack := hd :: tl :: rest, ip := 4 }
        (.direct 1) (ByteArray.mk #[0x43]) rfl hcfg hactL (by dsimp [st1]; decide) rfl (by decide) (by decide)
      have s5 := invoke_spec_fn cert_mv2_fn67_UNP_F
        { st1 with stack := ByteArray.mk #[0x43] :: hd :: tl :: rest, ip := 5 }
        (ByteArray.mk #[0x43]) mv2FnBody_67 (hd :: tl :: rest)
        (encodeScriptNum (Int.ofNat (decodeNatLE hd.data.toList)) :: tl :: rest) altOut fnOut 11
        rfl hactL (by dsimp [st1]; decide) rfl rfl
        (mv2FnLookup_of_hasTable htbl mv2FnLookup_67) decode_mv2FnBody_67
        ⟨hcfg, htbl, rfl, rfl, rfl, hd, tl :: rest, hhdSz, hhdCan, rfl, rfl⟩
      have s6 := step1_drop { st1 with stack := encodeScriptNum (Int.ofNat (decodeNatLE hd.data.toList)) :: tl :: rest, ip := 6 }
        _ (tl :: rest) rfl hactL (by dsimp [st1]; decide) rfl rfl
      have s7 := step1_size { st1 with stack := tl :: rest, ip := 7 } tl rest rfl hactL (by dsimp [st1]; decide) rfl rfl
      have hfitTl : FitsNum (Int.ofNat tl.size) := fitsNum_small tl.size (by omega)
      have s8 := step1_not { st1 with stack := encodeScriptNum (Int.ofNat tl.size) :: tl :: rest, ip := 8 }
        (Int.ofNat tl.size) (tl :: rest) rfl hcfg hactL (by dsimp [st1]; decide) rfl hfitTl rfl
      have hbody := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s1 s2) s3) s4) s5) s6) s7) s8
      cases m with
      | zero =>
        have htlEmpty : tl = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change tl.size = 0; omega
          · intro i hi; change i < tl.size at hi; omega
        have htz : (Int.ofNat tl.size == 0) = true := by rw [htlSz]; decide
        rw [htz, htlEmpty] at hbody
        have hite : (if true = true then (1 : Int) else 0) = 1 := rfl
        rw [hite] at hbody
        have s9 : RunsTo 1
            { st1 with stack := encodeScriptNum 1 :: ByteArray.empty :: rest, ip := 9 }
            { st1 with stack := ByteArray.empty :: rest, controlStack := ctrl, ip := 10 } := by
          apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [st1]; decide) rfl
          unfold stepOne; simp [st1, hact, executionIsActive, toBool, toBoolBytes, encodeScriptNum, encodeScriptNumBytes, encodeNatLE, attachSign]
        have htot := runsTo_trans hbody s9
        exact rt_cast_cost (by omega) htot
      | succ m' =>
        have htnz : (Int.ofNat tl.size == 0) = false := by rw [htlSz]; simp; omega
        rw [htnz] at hbody
        have hite : (if false = true then (1 : Int) else 0) = 0 := rfl
        rw [hite] at hbody
        have s9 : RunsTo 1
            { st1 with stack := encodeScriptNum 0 :: tl :: rest, ip := 9 }
            { st1 with stack := tl :: rest, ip := 1 } := by
          apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [st1]; decide) rfl
          unfold stepOne
          have htb : toBoolBytes (encodeScriptNum 0).data.toList = false := rfl
          simp [st1, hact, executionIsActive, toBool, htb]
        have htlCan : ∀ i < m' + 1, FpCanon (Int.ofNat (decodeNatLE (tl.extract (8 * i) (8 * (i + 1))).data.toList)) := by
          intro i hi
          have hex : tl.extract (8 * i) (8 * (i + 1)) = cur.extract (8 * (i + 1)) (8 * (i + 2)) := by
            have h := ba_extract_extract cur 8 cur.size (8 * i) 8 (by omega) (by omega)
            simpa [tl, show 8 + 8 * i = 8 * (i + 1) by omega,
                   show 8 * i + 8 = 8 * (i + 1) by omega,
                   show 8 * (i + 1) + 8 = 8 * (i + 2) by omega] using h
          rw [hex]; exact hcurCan (i + 1) (by omega)
        have hrec := ih tl (by omega) htlSz (by omega) htlCan
        have htot := runsTo_trans (runsTo_trans hbody s9) hrec
        exact rt_cast_cost (by omega) htot
  let st0 : VmState := {
    ops := mv2FnOps_41, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 : RunsTo 1 st0 { st0 with controlStack := .loop 0 false :: ctrl, ip := 1 } := by
    apply runsTo_step_eq _ _ .opBegin rfl (by dsimp [st0]; decide) rfl
    unfold stepOne; simp [st0, hact]
  have sL := hloop n bs hn1 hbsSz hbsLe hcan
  have sEnd := step1_drop { st0 with stack := ByteArray.empty :: rest, ip := 10 }
    ByteArray.empty rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have htot := runsTo_trans (runsTo_trans s0 sL) sEnd
  exact rt_cast_cost (by omega) htot

/-! ## Section 5: `fn 47` (`UNP_3X_U64_ALT`), `fn 30` (`SPLIT_ROLL6_OBS`), `fn 27` (`ADD_MOD_P_ROT2`) -/

def mv2FnOps_47 : Array Opcode :=
  #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
    .opSmallInt 14, .opInvoke, .opToAltStack,
    .opSmallInt 14, .opInvoke, .opToAltStack,
    .opSmallInt 14, .opInvoke, .opFromAltStack, .opFromAltStack]

theorem decode_mv2FnBody_47 : decodeBytecode mv2FnBody_47 = some mv2FnOps_47 :=
  decode_of_list_eq mv2FnBody_47 mv2FnOps_47 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn47_UNP_3X_U64_ALT :
    FnSpec mv2FnOps_47 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        let e := decodeEF3_24 bs
        sin = bs :: rest ∧
        sout = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, bs, rest, hbsSz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let b0 := bs.extract 0 8
  let b12 := bs.extract 8 24
  let b1 := bs.extract 8 16
  let b2 := bs.extract 16 24
  have hb12Sz : b12.size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbsSz]; decide
  have hb1Eq : b12.extract 0 8 = b1 := by
    have h := ba_extract_extract bs 8 24 0 8 (by decide) (by decide); simpa [b12, b1] using h
  have hb2Eq : b12.extract 8 16 = b2 := by
    have h := ba_extract_extract bs 8 24 8 8 (by decide) (by decide); simpa [b12, b2] using h
  have h0sz : b0.size ≤ 64 := by rw [ba_size_extract bs 0 8 (by decide), hbsSz]; decide
  have h1sz : b1.size ≤ 64 := by rw [ba_size_extract bs 8 16 (by decide), hbsSz]; decide
  have h2sz : b2.size ≤ 64 := by rw [ba_size_extract bs 16 24 (by decide), hbsSz]; decide
  let n0 := encodeScriptNum (Int.ofNat (decodeNatLE b0.data.toList))
  let n1 := encodeScriptNum (Int.ofNat (decodeNatLE b1.data.toList))
  let n2 := encodeScriptNum (Int.ofNat (decodeNatLE b2.data.toList))
  let st0 : VmState := {
    ops := mv2FnOps_47, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_smallInt st0 8 rfl hact (by dsimp [st0]; decide) rfl
  have s1 := step1_split { st0 with stack := encodeScriptNum 8 :: bs :: rest, ip := 1 }
    8 bs rest rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl (by omega)
  rw [hbsSz] at s1
  have s2 := step1_smallInt { st0 with stack := b12 :: b0 :: rest, ip := 2 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have s3 := step1_split { st0 with stack := encodeScriptNum 8 :: b12 :: b0 :: rest, ip := 3 }
    8 b12 (b0 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8 (by decide)) rfl (by rw [hb12Sz]; decide)
  rw [hb12Sz, hb1Eq, hb2Eq] at s3
  have s4 := step1_smallInt { st0 with stack := b2 :: b1 :: b0 :: rest, ip := 4 } 14 rfl hact (by dsimp [st0]; decide) rfl
  have s5 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: b2 :: b1 :: b0 :: rest, ip := 5 }
    (encodeScriptNum 14) mv2FnBody_14 (b2 :: b1 :: b0 :: rest) (n2 :: b1 :: b0 :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, b2, b1 :: b0 :: rest, h2sz, rfl, rfl⟩
  have s6 := step1_toAltStack { st0 with stack := n2 :: b1 :: b0 :: rest, ip := 6 } n2 (b1 :: b0 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_smallInt { st0 with stack := b1 :: b0 :: rest, altStack := n2 :: altOut, ip := 7 } 14 rfl hact (by dsimp [st0]; decide) rfl
  have s8 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: b1 :: b0 :: rest, altStack := n2 :: altOut, ip := 8 }
    (encodeScriptNum 14) mv2FnBody_14 (b1 :: b0 :: rest) (n1 :: b0 :: rest) (n2 :: altOut) fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, b1, b0 :: rest, h1sz, rfl, rfl⟩
  have s9 := step1_toAltStack { st0 with stack := n1 :: b0 :: rest, altStack := n2 :: altOut, ip := 9 } n1 (b0 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_smallInt { st0 with stack := b0 :: rest, altStack := n1 :: n2 :: altOut, ip := 10 } 14 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: b0 :: rest, altStack := n1 :: n2 :: altOut, ip := 11 }
    (encodeScriptNum 14) mv2FnBody_14 (b0 :: rest) (n0 :: rest) (n1 :: n2 :: altOut) fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, b0, rest, h0sz, rfl, rfl⟩
  have s12 := step1_fromAltStack { st0 with stack := n0 :: rest, altStack := n1 :: n2 :: altOut, ip := 12 } n1 (n2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_fromAltStack { st0 with stack := n1 :: n0 :: rest, altStack := n2 :: altOut, ip := 13 } n2 altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s7 s8) s9) s10) s11) s12) s13
  have htot := runsTo_trans hA hB
  have hc0 : n0 = encodeScriptNum (decodeEF3_24 bs).c0 := by
    simp only [n0, decodeEF3_24, b0, decodeScriptNum_append_zeroByte]
  have hc1 : n1 = encodeScriptNum (decodeEF3_24 bs).c1 := by
    simp only [n1, decodeEF3_24, b1, decodeScriptNum_append_zeroByte]
  have hc2 : n2 = encodeScriptNum (decodeEF3_24 bs).c2 := by
    simp only [n2, decodeEF3_24, b2, decodeScriptNum_append_zeroByte]
  rw [hc0, hc1, hc2] at htot
  exact htot

def mv2FnOps_30 : Array Opcode :=
  #[.opSplit, .opSmallInt 6, .opRoll, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke]

theorem decode_mv2FnBody_30 : decodeBytecode mv2FnBody_30 = some mv2FnOps_30 :=
  decode_of_list_eq mv2FnBody_30 mv2FnOps_30 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn30_SPLIT_ROLL6_OBS :
    FnSpec mv2FnOps_30 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (buf a0 a1 a2 a3 st : ByteArray) (rest : List ByteArray),
        n ≤ buf.size ∧ FitsNum (Int.ofNat n) ∧
        st.size + 1 + n ≤ 10000 ∧
        sin = encodeScriptNum (Int.ofNat n) :: buf :: a0 :: a1 :: a2 :: a3 :: st :: rest ∧
        sout = obsSpec st (buf.extract 0 n) :: buf.extract n buf.size :: buf.extract 0 n :: a0 :: a1 :: a2 :: a3 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, n, buf, a0, a1, a2, a3, st, rest, hle, hfitN, hobsSz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let p := buf.extract 0 n
  let s := buf.extract n buf.size
  have hpSz : p.size = n := by rw [ba_size_extract buf 0 n (by omega)]; omega
  let st0 : VmState := {
    ops := mv2FnOps_30, ip := 0, codeSep := cs,
    stack := encodeScriptNum (Int.ofNat n) :: buf :: a0 :: a1 :: a2 :: a3 :: st :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_split st0 n buf (a0 :: a1 :: a2 :: a3 :: st :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hfitN rfl hle
  have s1 := step1_smallInt { st0 with stack := s :: p :: a0 :: a1 :: a2 :: a3 :: st :: rest, ip := 1 } 6 rfl hact (by dsimp [st0]; decide) rfl
  have s2 := step1_roll { st0 with stack := encodeScriptNum 6 :: s :: p :: a0 :: a1 :: a2 :: a3 :: st :: rest, ip := 2 }
    6 st (s :: p :: a0 :: a1 :: a2 :: a3 :: st :: rest) (s :: p :: a0 :: a1 :: a2 :: a3 :: rest)
    rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 6 (by decide)) rfl rfl
  have s3 := step1_smallInt { st0 with stack := st :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest, ip := 3 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have s4 := step1_pick { st0 with stack := encodeScriptNum 2 :: st :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest, ip := 4 }
    2 p (st :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl rfl
  have s5 := step1_push { st0 with stack := p :: st :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest, ip := 5 }
    (.direct 1) (ByteArray.mk #[0x22]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s6 := invoke_spec_fn cert_mv2_fn34_OBS
    { st0 with stack := ByteArray.mk #[0x22] :: p :: st :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest, ip := 6 }
    (ByteArray.mk #[0x22]) mv2FnBody_34 (p :: st :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest)
    (obsSpec st p :: s :: p :: a0 :: a1 :: a2 :: a3 :: rest) altOut fnOut 6
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_34) decode_mv2FnBody_34
    ⟨hcfg, rfl, rfl, rfl, p, st, s :: p :: a0 :: a1 :: a2 :: a3 :: rest, by omega, rfl, rfl⟩
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6

/-- `fn 27` (`ADD_MOD_P_ROT2`, 14 B, 5 ops): `OP_ADD <P> OP_MOD OP_ROT OP_ROT`. -/
def mv2FnOps_27 : Array Opcode :=
  #[.opAdd, .push (.direct 9) pGoldilocksBytes, .opMod, .opRot, .opRot]

theorem decode_mv2FnBody_27 : decodeBytecode mv2FnBody_27 = some mv2FnOps_27 :=
  decode_of_list_eq mv2FnBody_27 mv2FnOps_27 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn27_ADD_MOD_P_ROT2 :
    FnSpec mv2FnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : Int) (x y : ByteArray) (rest : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum (a + b) ∧ FitsNum (Int.tmod (a + b) P) ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: x :: y :: rest ∧
        sout = x :: y :: encodeScriptNum (Int.tmod (a + b) P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, a, b, x, y, rest, ha, hb, hab, hmod, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let m := encodeScriptNum (Int.tmod (a + b) P)
  let st0 : VmState := {
    ops := mv2FnOps_27, ip := 0, codeSep := cs, stack := encodeScriptNum b :: encodeScriptNum a :: x :: y :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_add st0 a b (x :: y :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl ha hb hab rfl
  have s1 := step1_push { st0 with stack := encodeScriptNum (a + b) :: x :: y :: rest, ip := 1 }
    (.direct 9) pGoldilocksBytes rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at s1
  have s2 := step1_mod { st0 with stack := encodeScriptNum P :: encodeScriptNum (a + b) :: x :: y :: rest, ip := 2 }
    (a + b) P (x :: y :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hab fitsNum_P (by decide) hmod rfl
  have s3 := step1_rot { st0 with stack := m :: x :: y :: rest, ip := 3 } m x y rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_rot { st0 with stack := y :: m :: x :: rest, ip := 4 } y m x rest rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4

/-! ## Section 6: 3 Cross-Input Introspection Functions (`40`, `52`, `54`) -/

theorem encodeScriptNum_3624 : encodeScriptNum (Int.ofNat 3624) = ByteArray.mk #[0x28, 0x0e] :=
  encodeScriptNum_of_pos_bytes 3624 [0x28, 0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_8837 : encodeScriptNum (Int.ofNat 8837) = ByteArray.mk #[0x85, 0x22] :=
  encodeScriptNum_of_pos_bytes 8837 [0x85, 0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_7040 : encodeScriptNum (Int.ofNat 7040) = ByteArray.mk #[0x80, 0x1b] :=
  encodeScriptNum_of_pos_bytes 7040 [0x80, 0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)

def mv2FnOps_40 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0x28, 0x0e]), .opSplit, .opNip,
    .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opDrop]

theorem decode_mv2FnBody_40 : decodeBytecode mv2FnBody_40 = some mv2FnOps_40 :=
  decode_of_list_eq mv2FnBody_40 mv2FnOps_40 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn40_READ_HEAD_EVAL_SLICE :
    FnSpec mv2FnOps_40 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 8 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput),
        tx.inputs[0]? = some inp0 ∧
        6696 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
        sout = inp0.unlockingBytecode.extract 3624 6696 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, inp0, hin0, hge, hle, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  let st0 : VmState := {
    ops := mv2FnOps_40, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_push st0 .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s1 : RunsTo 1 { st0 with stack := encodeScriptNum 0 :: sin, ip := 1 }
      { st0 with stack := inp0.unlockingBytecode :: sin, ip := 2 } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hd0 : decodeNum cfg (encodeScriptNum 0) = .ok 0 := decodeNum_okCfg_encode hcfg (fitsNum_small 0 (by decide))
    have hnn0 : ¬ ((0 : Int) < 0) := by decide
    have htn0 : (0 : Int).toNat = 0 := rfl
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd0, hnn0, htn0, hin0]
    exact pushChecked_okCfg (st := { st0 with stack := encodeScriptNum 0 :: sin, ip := 1 }) hcfg hle _
  have s2 := step1_push { st0 with stack := inp0.unlockingBytecode :: sin, ip := 2 } (.direct 2) (ByteArray.mk #[0x28, 0x0e]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_3624] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 3624) :: inp0.unlockingBytecode :: sin, ip := 3 }
    3624 inp0.unlockingBytecode sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3624 (by decide)) rfl (by omega)
  have s4 := step1_nip { st0 with stack := inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size :: inp0.unlockingBytecode.extract 0 3624 :: sin, ip := 4 }
    _ _ sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_push { st0 with stack := inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size :: sin, ip := 5 } (.direct 2) (ByteArray.mk #[0x00, 0x0c]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_3072] at s5
  have hremSz : (inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 3624 := by
    rw [ba_size_extract inp0.unlockingBytecode 3624 inp0.unlockingBytecode.size (by omega)]; omega
  have s6 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 3072) :: inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size :: sin, ip := 6 }
    3072 (inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3072 (by decide)) rfl (by rw [hremSz]; omega)
  have hex : (inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size).extract 0 3072 = inp0.unlockingBytecode.extract 3624 6696 :=
    ba_extract_extract inp0.unlockingBytecode 3624 inp0.unlockingBytecode.size 0 3072 (by omega) (by omega)
  rw [hex] at s6
  have s7 := step1_drop { st0 with stack := (inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size).extract 3072 (inp0.unlockingBytecode.extract 3624 inp0.unlockingBytecode.size).size :: inp0.unlockingBytecode.extract 3624 6696 :: sin, ip := 7 }
    _ (inp0.unlockingBytecode.extract 3624 6696 :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7

def mv2FnOps_52 : Array Opcode :=
  #[.opSmallInt 1, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0x85, 0x22]), .opSplit, .opNip,
    .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opEqualVerify,
    .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]

theorem decode_mv2FnBody_52 : decodeBytecode mv2FnBody_52 = some mv2FnOps_52 :=
  decode_of_list_eq mv2FnBody_52 mv2FnOps_52 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn52_READ_IN1_AUX48 :
    FnSpec mv2FnOps_52 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 15 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp1 : TxInput) (aux48 : ByteArray),
        tx.inputs[1]? = some inp1 ∧
        inp1.unlockingBytecode.size ≤ 10000 ∧
        8886 ≤ inp1.unlockingBytecode.size ∧
        inp1.unlockingBytecode.extract 8837 8838 = ByteArray.mk #[0x30] ∧
        inp1.unlockingBytecode.extract 8838 8886 = aux48 ∧
        sout = aux48.extract 24 48 :: aux48.extract 0 24 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, inp1, aux48, hin1, hle, hge, htag, haux, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hrem1Sz : (inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size).size = inp1.unlockingBytecode.size - 8837 := by
    rw [ba_size_extract inp1.unlockingBytecode 8837 inp1.unlockingBytecode.size (by omega)]; omega
  have htag' : (inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size).extract 0 1 = ByteArray.mk #[0x30] := by
    rw [ba_extract_extract inp1.unlockingBytecode 8837 inp1.unlockingBytecode.size 0 1 (by omega) (by omega)]; exact htag
  have hrem2Eq : (inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size).extract 1
      (inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size).size =
      inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size := by
    rw [hrem1Sz]
    have h := ba_extract_extract inp1.unlockingBytecode 8837 inp1.unlockingBytecode.size 1 (inp1.unlockingBytecode.size - 8838) (by omega) (by omega)
    simpa [show 8837 + 1 = 8838 by rfl, show 1 + (inp1.unlockingBytecode.size - 8838) = inp1.unlockingBytecode.size - 8837 by omega,
           show 8838 + (inp1.unlockingBytecode.size - 8838) = inp1.unlockingBytecode.size by omega] using h
  have hrem2Sz : (inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size).size = inp1.unlockingBytecode.size - 8838 := by
    rw [ba_size_extract inp1.unlockingBytecode 8838 inp1.unlockingBytecode.size (by omega)]; omega
  have haux' : (inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size).extract 0 48 = aux48 := by
    rw [ba_extract_extract inp1.unlockingBytecode 8838 inp1.unlockingBytecode.size 0 48 (by omega) (by omega)]; exact haux
  have hauxSz : aux48.size = 48 := by
    rw [← haux, ba_size_extract inp1.unlockingBytecode 8838 8886 (by decide)]; omega
  let st0 : VmState := {
    ops := mv2FnOps_52, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_smallInt st0 1 rfl hact (by dsimp [st0]; decide) rfl
  have s1 : RunsTo 1 { st0 with stack := encodeScriptNum 1 :: sin, ip := 1 }
      { st0 with stack := inp1.unlockingBytecode :: sin, ip := 2 } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
    have hnn1 : ¬ ((1 : Int) < 0) := by decide
    have htn1 : (1 : Int).toNat = 1 := rfl
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1, hnn1, htn1, hin1]
    exact pushChecked_okCfg (st := { st0 with stack := encodeScriptNum 1 :: sin, ip := 1 }) hcfg hle _
  have s2 := step1_push { st0 with stack := inp1.unlockingBytecode :: sin, ip := 2 } (.direct 2) (ByteArray.mk #[0x85, 0x22]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_8837] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 8837) :: inp1.unlockingBytecode :: sin, ip := 3 }
    8837 inp1.unlockingBytecode sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 8837 (by decide)) rfl (by omega)
  have s4 := step1_nip { st0 with stack := inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size :: inp1.unlockingBytecode.extract 0 8837 :: sin, ip := 4 } _ _ sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_smallInt { st0 with stack := inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size :: sin, ip := 5 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have s6 := step1_split { st0 with stack := encodeScriptNum 1 :: inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size :: sin, ip := 6 }
    1 (inp1.unlockingBytecode.extract 8837 inp1.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (by rw [hrem1Sz]; omega)
  rw [htag', hrem2Eq] at s6
  have s7 := step1_swap { st0 with stack := inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size :: ByteArray.mk #[0x30] :: sin, ip := 7 } _ (ByteArray.mk #[0x30]) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s8 := step1_push { st0 with stack := ByteArray.mk #[0x30] :: inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size :: sin, ip := 8 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s9 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x30] :: ByteArray.mk #[0x30] :: inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size :: sin, ip := 9 }
    (ByteArray.mk #[0x30]) (ByteArray.mk #[0x30]) (inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have s10 := step1_push { st0 with stack := inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size :: sin, ip := 10 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_48] at s10
  have s11 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 48) :: inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size :: sin, ip := 11 }
    48 (inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 48 (by decide)) rfl (by rw [hrem2Sz]; omega)
  rw [haux'] at s11
  have s12 := step1_drop { st0 with stack := (inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size).extract 48 (inp1.unlockingBytecode.extract 8838 inp1.unlockingBytecode.size).size :: aux48 :: sin, ip := 12 } _ (aux48 :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_push { st0 with stack := aux48 :: sin, ip := 13 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24] at s13
  have s14 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 24) :: aux48 :: sin, ip := 14 }
    24 aux48 sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 24 (by decide)) rfl (by rw [hauxSz]; decide)
  rw [hauxSz] at s14
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s8 s9) s10) s11) s12) s13) s14
  exact runsTo_trans hA hB

def mv2FnOps_54 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0x80, 0x1b]), .opSplit, .opNip,
    .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4d]), .opEqualVerify,
    .opSmallInt 2, .opSplit, .opSwap, .opSmallInt 14, .opInvoke,
    .opOver, .opSize, .opNip, .opNumEqualVerify, .opDup]

theorem decode_mv2FnBody_54 : decodeBytecode mv2FnBody_54 = some mv2FnOps_54 :=
  decode_of_list_eq mv2FnBody_54 mv2FnOps_54 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_mv2_fn54_READ_HEAD_SHARED :
    FnSpec mv2FnOps_54 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput) (len2 shared : ByteArray),
        tx.inputs[0]? = some inp0 ∧
        inp0.unlockingBytecode.size ≤ 10000 ∧
        7043 ≤ inp0.unlockingBytecode.size ∧
        inp0.unlockingBytecode.extract 7040 7041 = ByteArray.mk #[0x4d] ∧
        inp0.unlockingBytecode.extract 7041 7043 = len2 ∧
        inp0.unlockingBytecode.extract 7043 inp0.unlockingBytecode.size = shared ∧
        decodeNatLE len2.data.toList = shared.size ∧
        sout = shared :: shared :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, inp0, len2, shared, hin0, hle, hge, htag, hlen2, hsh, hszEq, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hrem1Sz : (inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 7040 := by
    rw [ba_size_extract inp0.unlockingBytecode 7040 inp0.unlockingBytecode.size (by omega)]; omega
  have htag' : (inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size).extract 0 1 = ByteArray.mk #[0x4d] := by
    rw [ba_extract_extract inp0.unlockingBytecode 7040 inp0.unlockingBytecode.size 0 1 (by omega) (by omega)]; exact htag
  have hrem2Eq : (inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size).extract 1
      (inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size).size =
      inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size := by
    rw [hrem1Sz]
    have h := ba_extract_extract inp0.unlockingBytecode 7040 inp0.unlockingBytecode.size 1 (inp0.unlockingBytecode.size - 7041) (by omega) (by omega)
    simpa [show 7040 + 1 = 7041 by rfl, show 1 + (inp0.unlockingBytecode.size - 7041) = inp0.unlockingBytecode.size - 7040 by omega,
           show 7041 + (inp0.unlockingBytecode.size - 7041) = inp0.unlockingBytecode.size by omega] using h
  have hrem2Sz : (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 7041 := by
    rw [ba_size_extract inp0.unlockingBytecode 7041 inp0.unlockingBytecode.size (by omega)]; omega
  have hlen2' : (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size).extract 0 2 = len2 := by
    rw [ba_extract_extract inp0.unlockingBytecode 7041 inp0.unlockingBytecode.size 0 2 (by omega) (by omega)]; exact hlen2
  have hlen2Sz : len2.size = 2 := by
    rw [← hlen2, ba_size_extract inp0.unlockingBytecode 7041 7043 (by decide)]; omega
  have hsh' : (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size).extract 2
      (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size).size = shared := by
    rw [hrem2Sz]
    have h := ba_extract_extract inp0.unlockingBytecode 7041 inp0.unlockingBytecode.size 2 (inp0.unlockingBytecode.size - 7043) (by omega) (by omega)
    have h2 : (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size).extract 2 (inp0.unlockingBytecode.size - 7041) =
        inp0.unlockingBytecode.extract 7043 inp0.unlockingBytecode.size := by
      simpa [show 7041 + 2 = 7043 by rfl, show 2 + (inp0.unlockingBytecode.size - 7043) = inp0.unlockingBytecode.size - 7041 by omega,
             show 7043 + (inp0.unlockingBytecode.size - 7043) = inp0.unlockingBytecode.size by omega] using h
    rw [h2]; exact hsh
  have hshSzLe : shared.size ≤ 10000 := by
    rw [← hsh, ba_size_extract inp0.unlockingBytecode 7043 inp0.unlockingBytecode.size (by omega)]; omega
  let st0 : VmState := {
    ops := mv2FnOps_54, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_push st0 .op0 ByteArray.empty rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s1 : RunsTo 1 { st0 with stack := encodeScriptNum 0 :: sin, ip := 1 }
      { st0 with stack := inp0.unlockingBytecode :: sin, ip := 2 } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hd0 : decodeNum cfg (encodeScriptNum 0) = .ok 0 := decodeNum_okCfg_encode hcfg (fitsNum_small 0 (by decide))
    have hnn0 : ¬ ((0 : Int) < 0) := by decide
    have htn0 : (0 : Int).toNat = 0 := rfl
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd0, hnn0, htn0, hin0]
    exact pushChecked_okCfg (st := { st0 with stack := encodeScriptNum 0 :: sin, ip := 1 }) hcfg hle _
  have s2 := step1_push { st0 with stack := inp0.unlockingBytecode :: sin, ip := 2 } (.direct 2) (ByteArray.mk #[0x80, 0x1b]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_7040] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 7040) :: inp0.unlockingBytecode :: sin, ip := 3 }
    7040 inp0.unlockingBytecode sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 7040 (by decide)) rfl (by omega)
  have s4 := step1_nip { st0 with stack := inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size :: inp0.unlockingBytecode.extract 0 7040 :: sin, ip := 4 } _ _ sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_smallInt { st0 with stack := inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size :: sin, ip := 5 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have s6 := step1_split { st0 with stack := encodeScriptNum 1 :: inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size :: sin, ip := 6 }
    1 (inp0.unlockingBytecode.extract 7040 inp0.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (by rw [hrem1Sz]; omega)
  rw [htag', hrem2Eq] at s6
  have s7 := step1_swap { st0 with stack := inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size :: ByteArray.mk #[0x4d] :: sin, ip := 7 } _ (ByteArray.mk #[0x4d]) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s8 := step1_push { st0 with stack := ByteArray.mk #[0x4d] :: inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size :: sin, ip := 8 } (.direct 1) (ByteArray.mk #[0x4d]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s9 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x4d] :: ByteArray.mk #[0x4d] :: inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size :: sin, ip := 9 }
    (ByteArray.mk #[0x4d]) (ByteArray.mk #[0x4d]) (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have s10 := step1_smallInt { st0 with stack := inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size :: sin, ip := 10 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := step1_split { st0 with stack := encodeScriptNum 2 :: inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size :: sin, ip := 11 }
    2 (inp0.unlockingBytecode.extract 7041 inp0.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl (by rw [hrem2Sz]; omega)
  rw [hlen2', hsh'] at s11
  have s12 := step1_swap { st0 with stack := shared :: len2 :: sin, ip := 12 } shared len2 sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_smallInt { st0 with stack := len2 :: shared :: sin, ip := 13 } 14 rfl hact (by dsimp [st0]; decide) rfl
  have s14 := invoke_spec_fn cert_mv2_fn14_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 14 :: len2 :: shared :: sin, ip := 14 }
    (encodeScriptNum 14) mv2FnBody_14 (len2 :: shared :: sin)
    (encodeScriptNum (Int.ofNat (decodeNatLE len2.data.toList)) :: shared :: sin) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (mv2FnLookup_of_hasTable htbl mv2FnLookup_14_num) decode_mv2FnBody_14
    ⟨hcfg, rfl, rfl, rfl, len2, shared :: sin, by omega, rfl, rfl⟩
  rw [hszEq] at s14
  have s15 := step1_over { st0 with stack := encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 15 }
    (encodeScriptNum (Int.ofNat shared.size)) shared sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s16 := step1_size { st0 with stack := shared :: encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 16 }
    shared _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s17 := step1_nip { st0 with stack := encodeScriptNum (Int.ofNat shared.size) :: shared :: encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 17 }
    _ shared _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s18 := step1_numEqualVerify { st0 with stack := encodeScriptNum (Int.ofNat shared.size) :: encodeScriptNum (Int.ofNat shared.size) :: shared :: sin, ip := 18 }
    (Int.ofNat shared.size) (Int.ofNat shared.size) (shared :: sin) rfl hcfg hact (by dsimp [st0]; decide) rfl
    (fitsNum_small _ (by omega)) (fitsNum_small _ (by omega)) rfl rfl
  have s19 := step1_dup { st0 with stack := shared :: sin, ip := 19 } shared sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7) s8) s9
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s10 s11) s12) s13) s14) s15) s16) s17) s18) s19
  exact runsTo_trans hA hB

end CashVM.MiniVmV2Cert
