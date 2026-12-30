import CashVM.Hoare
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec
import CashVM.WhirD13CertBase
import CashVM.WhirD13CertArith
import CashVM.WhirD13V2Bytes

/-!
# CashVM.WhirD13V2CertBase

Direct zero-`sorry` Lean 4 bytecode certification (Part 1) on the **EXACT shipped bytes**
of `whir-m1-d13-v2/code/R.hex` (`70 B`, 4-input covenant) and `whir-m1-d13-v2/code/blob1.hex`
(`9,528 B`, 116 `OP_DEFINE`s + 4-input dispatch tail) —
**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.Groth16Calibration
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes

/-! ## Section 0: 116-Entry Table Predicate & Fast `fnLookup` Lemmas -/

theorem runLoop_halt_end (fuel : Nat) (st : VmState)
    (he : st.error = none) (hc : st.controlStack = []) (hip : ¬ (st.ip < st.ops.size)) :
    runLoop fuel st = st := by
  unfold runLoop
  have hu : unwindFrames st (st.controlStack.length + 1) = st := by
    rw [hc]; unfold unwindFrames; simp [hc]
  rw [he]; dsimp only; rw [hu]; simp [hip, hc]

/-- Exact 116-element `(id, body)` definition order of `whirD13v2_blob1_ops[0..348)`. -/
def whirD13v2_defPairs : List (ByteArray × ByteArray) := whirD13v2_fnTable.reverse

/-- A function table `tbl` contains the complete 116-function `whirD13v2_blob1` dictionary. -/
def HasWhirD13V2Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirD13v2_fnTable ++ tail

theorem hasWhirD13V2Table_self : HasWhirD13V2Table whirD13v2_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasWhirD13V2Table_after_R :
    HasWhirD13V2Table (whirD13v2_fnTable ++ [(ByteArray.mk #[0x81], whirD13v2_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], whirD13v2_blob1)], rfl⟩

theorem v2FnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirD13V2Table tbl)
    {k v : ByteArray} (h : fnLookup whirD13v2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

/-- 4-input cross-input binding property enforced by shipped `whir-m1-d13-v2/code/R.hex`. -/
def WhirD13V2CrossInputBinding (tx : Tx) (lockR codeHash : ByteArray) : Prop :=
  tx.inputs.size = 4 ∧
  tx.sourceOutputs.size = 4 ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode.size ≥ 9531 ∧
    inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0x38, 0x25] ∧
    inp1.unlockingBytecode.extract 3 9531 = codeBlob ∧
    codeBlob.size = 9528 ∧
    Sha256.sha256 codeBlob = codeHash

/-! ## Section 1: 100% Certified Shipped `whir-m1-d13-v2/code/R.hex` (70/70 B) -/

private theorem whirD13v2_R_loop_extract (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (initStack : List ByteArray) (i : Nat) (hi : i < 4)
    (hSrc4 : tx.sourceOutputs.size = 4)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := whirD13v2_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (∀ k : Nat, i ≤ k → (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13v2_R) ∧
    ∃ fuel',
      (runLoop fuel'
        { ops := whirD13v2_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 4 :: initStack, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
  suffices hgen : ∀ (n : Nat) (i : Nat) (fuel : Nat),
      i < 4 → 4 - i = n →
      (runLoop fuel
        { ops := whirD13v2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none →
      (∀ k : Nat, i ≤ k → (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13v2_R) ∧
      ∃ fuel',
        (runLoop fuel'
          { ops := whirD13v2_R_ops, ip := 14, codeSep := 0,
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
    -- Step 5: OP_DUP
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < whirD13v2_R_ops.size)
    rw [h1] at hok; clear h1
    have hs5 : stepOne
        { ops := whirD13v2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
        { ops := whirD13v2_R_ops, ip := 6, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [executionIsActive]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok
    rw [hs5] at hok
    -- Step 6: OP_UTXOBYTECODE
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < whirD13v2_R_ops.size)
    rw [h2] at hok; clear h2
    have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    have htoNatI : (Int.ofNat i).toNat = i := rfl
    have hnotNegI : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[i]'(by omega)).lockingBytecode with
    | some errU =>
      have hs6 : stepOne
          { ops := whirD13v2_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          fail
            { ops := whirD13v2_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } errU := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs6 : stepOne
          { ops := whirD13v2_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          { ops := whirD13v2_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6] at hok
      -- Step 7: OP_ACTIVEBYTECODE -> whirD13v2_R
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < whirD13v2_R_ops.size)
      rw [h3] at hok; clear h3
      have hs7 : stepOne
          { ops := whirD13v2_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opActiveBytecode =
          { ops := whirD13v2_R_ops, ip := 8, codeSep := 0,
            stack := whirD13v2_R :: (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        have hsub : whirD13v2_R_ops.extract 0 whirD13v2_R_ops.size = whirD13v2_R_ops :=
          Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirD13v2_encode_R]
        exact pushChecked_okCfg hcfg (by change whirD13v2_R.size ≤ 10000; rw [whirD13v2_R_size]; decide) _
      change (runLoop f3 (stepOne _ .opActiveBytecode)).error = none at hok
      rw [hs7] at hok
      -- Step 8: OP_EQUALVERIFY
      obtain ⟨hEqI, f4, _, h4⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < whirD13v2_R_ops.size) rfl rfl
      rw [h4] at hok; clear h4
      -- Step 9: OP_1ADD
      obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 9 < whirD13v2_R_ops.size)
      rw [h5s] at hok; clear h5s
      have hs9 : stepOne
          { ops := whirD13v2_R_ops, ip := 9, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .op1Add =
          { ops := whirD13v2_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive unaryNumOp
        have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
      change (runLoop f5 (stepOne _ .op1Add)).error = none at hok
      rw [hs9] at hok
      -- Step 10: OP_DUP
      obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 10 < whirD13v2_R_ops.size)
      rw [h6] at hok; clear h6
      have hs10 : stepOne
          { ops := whirD13v2_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
          { ops := whirD13v2_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f6 (stepOne _ .opDup)).error = none at hok
      rw [hs10] at hok
      -- Step 11: OP_4
      obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 11 < whirD13v2_R_ops.size)
      rw [h7] at hok; clear h7
      have hs11 : stepOne
          { ops := whirD13v2_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } (.opSmallInt 4) =
          { ops := whirD13v2_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f7 (stepOne _ (.opSmallInt 4))).error = none at hok
      rw [hs11] at hok
      -- Step 12: OP_NUMEQUAL
      obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 12 < whirD13v2_R_ops.size)
      rw [h8] at hok; clear h8
      have hs12 : stepOne
          { ops := whirD13v2_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opNumEqual =
          { ops := whirD13v2_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive binaryCmpOp
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [decodeNum_okCfg_encode hcfg hfit4, decodeNum_okCfg_encode hcfg hfitI1]
      change (runLoop f8 (stepOne _ .opNumEqual)).error = none at hok
      rw [hs12] at hok
      -- Step 13: OP_UNTIL
      obtain ⟨f9, _, h9⟩ := runLoop_step_of_ok hok rfl (by decide : 13 < whirD13v2_R_ops.size)
      rw [h9] at hok; clear h9
      cases m with
      | zero =>
        have hi3 : i = 3 := by omega
        subst hi3
        have hs13 : stepOne
            { ops := whirD13v2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool ((4 : Int) == 4) :: encodeScriptNum 4 :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := whirD13v2_R_ops, ip := 14, codeSep := 0,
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
            { ops := whirD13v2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := whirD13v2_R_ops, ip := 5, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
              controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; rw [hne4]; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
        have hok' : (runLoop f9 (stepOne
            { ops := whirD13v2_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil)).error = none := hok
        rw [hs13] at hok'
        obtain ⟨hTail, fEnd, hEnd⟩ := ih (i + 1) f9 (by omega) (by omega) hok'
        refine ⟨fun k hk1 hk2 => ?_, fEnd, hEnd⟩
        by_cases hki : k = i
        · subst hki; exact hEqI
        · exact hTail k (by omega) hk2

/-- **100% Shipped `whir-m1-d13-v2/code/R.hex` Covenant Pinning & Code-Hash Authentication Theorem:**
    On the EXACT 70-byte shipped locking script `whirD13v2_R`, ANY transaction `tx` accepted by
    `AcceptsTx tx cfg fuel` (where `tx.inputs.size > 0` and Input 0 is locked by `whirD13v2_R`)
    MUST satisfy `WhirD13V2CrossInputBinding tx whirD13v2_R whirD13v2_codeHash`! -/
theorem whirD13v2_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (fuel : Nat)
    (hcfg : OkCfg cfg)
    (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirD13v2_R)
    (hacc : AcceptsTx tx cfg fuel) :
    WhirD13V2CrossInputBinding tx whirD13v2_R whirD13v2_codeHash := by
  obtain ⟨hEqSz, hAllAcc⟩ := hacc
  have hSrcPos : 0 < tx.sourceOutputs.size := by omega
  have h0acc := hAllAcc 0 hpos
  unfold InputAccepts evalInput at h0acc
  have hIn0 : tx.inputs[0]? = some (tx.inputs[0]'hpos) := Array.getElem?_eq_getElem hpos
  have hSrc0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hSrcPos) := Array.getElem?_eq_getElem hSrcPos
  have hR0 : (tx.sourceOutputs[0]'hSrcPos).lockingBytecode = whirD13v2_R := hlock0 hSrcPos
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
        have hNotP2sh : isP2SH32 whirD13v2_R = none := by decide
        simp only [hNotP2sh, evalScript, whirD13v2_decode_R] at h0acc
        have hok : (evalOps whirD13v2_R_ops sk tx 0 cfg fuel).error = none := by
          cases hle : (evalOps whirD13v2_R_ops sk tx 0 cfg fuel).error with
          | none => rfl
          | some e => rw [hle] at h0acc; simp [hle] at h0acc
        unfold evalOps at hok
        by_cases hN4 : tx.inputs.size = 4
        · have hSrc4 : tx.sourceOutputs.size = 4 := by omega
          have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
          obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < whirD13v2_R_ops.size)
          rw [h1] at hok; clear h1
          have hs0 : stepOne
              { ops := whirD13v2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := whirD13v2_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN4]; rfl
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hs0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirD13v2_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := whirD13v2_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 4) =
              { ops := whirD13v2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 4))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < whirD13v2_R_ops.size)
          rw [h3] at hok; clear h3
          have hs2 : stepOne
              { ops := whirD13v2_R_ops, ip := 2, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum 4 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opNumEqualVerify =
              { ops := whirD13v2_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_okCfg_encode hcfg hfit4]
            rfl
          change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
          rw [hs2] at hok
          obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < whirD13v2_R_ops.size)
          rw [h4] at hok; clear h4
          have hs3 : stepOne
              { ops := whirD13v2_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.push .op0 ByteArray.empty) =
              { ops := whirD13v2_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                       show cfg.requireMinimalEncoding = true from hcfg.1]
            exact pushChecked_okCfg hcfg (by decide) _
          change (runLoop f4 (stepOne _ (.push .op0 ByteArray.empty))).error = none at hok
          rw [hs3] at hok
          obtain ⟨f5, _, h5⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < whirD13v2_R_ops.size)
          rw [h5] at hok; clear h5
          have hs4 : stepOne
              { ops := whirD13v2_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opBegin =
              { ops := whirD13v2_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne; simp [executionIsActive]
          change (runLoop f5 (stepOne _ .opBegin)).error = none at hok
          rw [hs4] at hok
          obtain ⟨hAllPin, f14, hok14⟩ := whirD13v2_R_loop_extract tx 0 cfg hcfg sk 0 (by decide) hSrc4 f5 hok
          obtain ⟨f15, _, h15⟩ := runLoop_step_of_ok hok14 rfl (by decide : 14 < whirD13v2_R_ops.size)
          rw [h15] at hok14; clear h15
          have hs14 : stepOne
              { ops := whirD13v2_R_ops, ip := 14, codeSep := 0, stack := encodeScriptNum 4 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
              { ops := whirD13v2_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f15 (stepOne _ .opDrop)).error = none at hok14
          rw [hs14] at hok14
          obtain ⟨f16, _, h16⟩ := runLoop_step_of_ok hok14 rfl (by decide : 15 < whirD13v2_R_ops.size)
          rw [h16] at hok14; clear h16
          have hs15 : stepOne
              { ops := whirD13v2_R_ops, ip := 15, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 1) =
              { ops := whirD13v2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f16 (stepOne _ (.opSmallInt 1))).error = none at hok14
          rw [hs15] at hok14
          obtain ⟨f17, _, h17⟩ := runLoop_step_of_ok hok14 rfl (by decide : 16 < whirD13v2_R_ops.size)
          rw [h17] at hok14; clear h17
          let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
          have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
          change (runLoop f17 (stepOne _ .opInputBytecode)).error = none at hok14
          cases hchkU1 : checkItemLen cfg u1 with
          | some errU1 =>
            have hs16 : stepOne
                { ops := whirD13v2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                fail { ops := whirD13v2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                       controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16, runLoop_error f17 _ errU1 rfl] at hok14; simp [fail] at hok14
          | none =>
            have hs16 : stepOne
                { ops := whirD13v2_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opInputBytecode =
                { ops := whirD13v2_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg (fitsNum_small 1 (by decide))
              rw [hd1]; simp [hIn1, pushChecked, u1, hchkU1]
            rw [hs16] at hok14
            obtain ⟨f18, _, h18⟩ := runLoop_step_of_ok hok14 rfl (by decide : 17 < whirD13v2_R_ops.size)
            rw [h18] at hok14; clear h18
            have hs17 : stepOne
                { ops := whirD13v2_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } (.opSmallInt 3) =
                { ops := whirD13v2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                  controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f18 (stepOne _ (.opSmallInt 3))).error = none at hok14
            rw [hs17] at hok14
            obtain ⟨f19, _, h19⟩ := runLoop_step_of_ok hok14 rfl (by decide : 18 < whirD13v2_R_ops.size)
            rw [h19] at hok14; clear h19
            change (runLoop f19 (stepOne _ .opSplit)).error = none at hok14
            by_cases h3gt : 3 > u1.size
            · have hs18 : stepOne
                  { ops := whirD13v2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  fail { ops := whirD13v2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                         controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide))
                rw [hd3]; simp [h3gt]
              rw [hs18, runLoop_error f19 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
            · have h3le : 3 ≤ u1.size := Nat.le_of_not_lt h3gt
              have hs18 : stepOne
                  { ops := whirD13v2_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                  { ops := whirD13v2_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg (fitsNum_small 3 (by decide))
                rw [hd3]; simp [h3gt]
              rw [hs18] at hok14
              obtain ⟨f20, _, h20⟩ := runLoop_step_of_ok hok14 rfl (by decide : 19 < whirD13v2_R_ops.size)
              rw [h20] at hok14; clear h20
              have hs19 : stepOne
                  { ops := whirD13v2_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSwap =
                  { ops := whirD13v2_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f20 (stepOne _ .opSwap)).error = none at hok14
              rw [hs19] at hok14
              obtain ⟨f21, _, h21⟩ := runLoop_step_of_ok hok14 rfl (by decide : 20 < whirD13v2_R_ops.size)
              rw [h21] at hok14; clear h21
              have hs20 : stepOne
                  { ops := whirD13v2_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 3) (ByteArray.mk #[0x4d, 0x38, 0x25])) =
                  { ops := whirD13v2_R_ops, ip := 21, codeSep := 0,
                    stack := ByteArray.mk #[0x4d, 0x38, 0x25] :: u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1]
                exact pushChecked_okCfg hcfg (by decide) _
              change (runLoop f21 (stepOne _ (.push (.direct 3) (ByteArray.mk #[0x4d, 0x38, 0x25])))).error = none at hok14
              rw [hs20] at hok14
              obtain ⟨hHdrEq, f22, _, h22⟩ := equalVerify_extract hok14 rfl rfl (by decide : 21 < whirD13v2_R_ops.size) rfl rfl
              rw [h22] at hok14; clear h22
              obtain ⟨f23, _, h23⟩ := runLoop_step_of_ok hok14 rfl (by decide : 22 < whirD13v2_R_ops.size)
              rw [h23] at hok14; clear h23
              have h9528 : ByteArray.mk #[0x38, 0x25] = encodeScriptNum 9528 :=
                (encodeScriptNum_of_pos_bytes 9528 [0x38, 0x25] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
              have hs22 : stepOne
                  { ops := whirD13v2_R_ops, ip := 22, codeSep := 0,
                    stack := u1.extract 3 u1.size :: sk, altStack := [],
                    controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 2) (ByteArray.mk #[0x38, 0x25])) =
                  { ops := whirD13v2_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 9528 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1, h9528]
                exact pushChecked_okCfg hcfg (encodeScriptNum_size_of_fits (fitsNum_small 9528 (by decide))) _
              change (runLoop f23 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0x38, 0x25])))).error = none at hok14
              rw [hs22] at hok14
              obtain ⟨f24, _, h24⟩ := runLoop_step_of_ok hok14 rfl (by decide : 23 < whirD13v2_R_ops.size)
              rw [h24] at hok14; clear h24
              change (runLoop f24 (stepOne _ .opSplit)).error = none at hok14
              let rem := u1.extract 3 u1.size
              have hremSz : rem.size = u1.size - 3 := by rw [ba_size_extract u1 3 u1.size h3le]; omega
              by_cases h9gt : 9528 > rem.size
              · have hs23 : stepOne
                    { ops := whirD13v2_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 9528 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    fail { ops := whirD13v2_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 9528 :: rem :: sk,
                           altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hd9 : decodeNum cfg (encodeScriptNum 9528) = .ok 9528 := decodeNum_okCfg_encode hcfg (fitsNum_small 9528 (by decide))
                  rw [hd9]; simp [h9gt]
                rw [hs23, runLoop_error f24 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
              · have h9le : 9528 ≤ rem.size := Nat.le_of_not_lt h9gt
                have hs23 : stepOne
                    { ops := whirD13v2_R_ops, ip := 23, codeSep := 0, stack := encodeScriptNum 9528 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSplit =
                    { ops := whirD13v2_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 9528 rem.size :: rem.extract 0 9528 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hd9 : decodeNum cfg (encodeScriptNum 9528) = .ok 9528 := decodeNum_okCfg_encode hcfg (fitsNum_small 9528 (by decide))
                  rw [hd9]; simp [h9gt]
                rw [hs23] at hok14
                obtain ⟨f25, _, h25⟩ := runLoop_step_of_ok hok14 rfl (by decide : 24 < whirD13v2_R_ops.size)
                rw [h25] at hok14; clear h25
                have hs24 : stepOne
                    { ops := whirD13v2_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 9528 rem.size :: rem.extract 0 9528 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDrop =
                    { ops := whirD13v2_R_ops, ip := 25, codeSep := 0,
                      stack := rem.extract 0 9528 :: sk, altStack := [], controlStack := [], fnTable := [],
                      tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f25 (stepOne _ .opDrop)).error = none at hok14
                rw [hs24] at hok14
                obtain ⟨f26, _, h26⟩ := runLoop_step_of_ok hok14 rfl (by decide : 25 < whirD13v2_R_ops.size)
                rw [h26] at hok14; clear h26
                let cb := rem.extract 0 9528
                have hs25 : stepOne
                    { ops := whirD13v2_R_ops, ip := 25, codeSep := 0, stack := cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opDup =
                    { ops := whirD13v2_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f26 (stepOne _ .opDup)).error = none at hok14
                rw [hs25] at hok14
                obtain ⟨f27, _, h27⟩ := runLoop_step_of_ok hok14 rfl (by decide : 26 < whirD13v2_R_ops.size)
                rw [h27] at hok14; clear h27
                have hs26 : stepOne
                    { ops := whirD13v2_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .opSha256 =
                    { ops := whirD13v2_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f27 (stepOne _ .opSha256)).error = none at hok14
                rw [hs26] at hok14
                obtain ⟨f28, _, h28⟩ := runLoop_step_of_ok hok14 rfl (by decide : 27 < whirD13v2_R_ops.size)
                rw [h28] at hok14; clear h28
                have hs27 : stepOne
                    { ops := whirD13v2_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 32) whirD13v2_codeHash) =
                    { ops := whirD13v2_R_ops, ip := 28, codeSep := 0,
                      stack := whirD13v2_codeHash :: Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1]
                  exact pushChecked_okCfg hcfg (by decide) _
                change (runLoop f28 (stepOne _ (.push (.direct 32) whirD13v2_codeHash))).error = none at hok14
                rw [hs27] at hok14
                obtain ⟨hHashEq, _, _, _⟩ := equalVerify_extract hok14 rfl rfl (by decide : 28 < whirD13v2_R_ops.size) rfl rfl
                have hcbEq : u1.extract 3 9531 = cb := by
                  symm; exact ba_extract_extract u1 3 u1.size 0 9528 (by omega) (by omega)
                have hcbSz : cb.size = 9528 := by rw [ba_size_extract rem 0 9528 (by decide)]; omega
                have hu1_ge : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≥ 9531 := by
                  change u1.size ≥ 9531; omega
                exact ⟨hN4, hSrc4, fun k hk => hAllPin k (Nat.zero_le k) (by omega),
                       tx.inputs[1]'(by omega), cb, hIn1, hu1_ge, hHdrEq, hcbEq, hcbSz, hHashEq⟩
        · obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < whirD13v2_R_ops.size)
          rw [h1] at hok; clear h1
          have hStep0 : stepOne
              { ops := whirD13v2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := whirD13v2_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hStep0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirD13v2_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := whirD13v2_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 4) =
              { ops := whirD13v2_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 4))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < whirD13v2_R_ops.size)
          rw [h3] at hok; clear h3
          have hne4 : (Int.ofNat tx.inputs.size == 4) = false := by simp; omega
          have hd4 : decodeNum cfg (encodeScriptNum 4) = .ok 4 := decodeNum_okCfg_encode hcfg (fitsNum_small 4 (by decide))
          cases hdec : decodeNum cfg (encodeScriptNum (Int.ofNat tx.inputs.size)) with
          | error e =>
            have hs2 : stepOne
                { ops := whirD13v2_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := whirD13v2_R_ops, ip := 2, codeSep := 0,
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
                { ops := whirD13v2_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := whirD13v2_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .failedVerify := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, hd4, hne4]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ .failedVerify rfl] at hok; simp [fail] at hok

/-! ## Section 2: 100% Certified Shipped `blob1.hex` 116-Function Installer & 4-Input Dispatch -/

private theorem v2_define_triple_spec (st : VmState) (pk1 pk2 : PushKind) (bodyBytes idBytes : ByteArray)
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

private def v2CheckDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match o0, o1, o2 with
  | .push pk1 b, .push pk2 id, .opDefine =>
    (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
  | .push pk1 b, .opSmallInt n, .opDefine =>
    (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
  | _, _, _ => false

private def v2CheckDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => v2CheckDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def v2CheckDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => v2CheckDefTriple ops ip idB bodyB && v2CheckDefPairs ops (ip + 3) rest

private def v2IdsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && v2IdsDistinct ks

private theorem encodeScriptNum_small_1_16 (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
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

private theorem v2_runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : v2CheckDefPairs ops ip pairs = true)
    (hdist : v2IdsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil => subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [v2CheckDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, v2IdsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold v2CheckDefTriple v2CheckDefTripleOps at htriple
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
                  have hr := v2_define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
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
                  rw [encodeScriptNum_small_1_16 n hn1 hn16, hidEq] at h2s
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

private def v2Blob1Keys : List ByteArray := whirD13v2_defPairs.map Prod.fst

set_option maxRecDepth 40000 in
private theorem v2Blob1_ids_distinct : v2IdsDistinct v2Blob1Keys = true := by decide

set_option maxRecDepth 20000 in
private theorem v2Blob1_no_neg1 : v2Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = false := by decide

private def v2CheckDefPairsList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: rest, (idB, bodyB) :: ps =>
    v2CheckDefTripleOps o0 o1 o2 idB bodyB && v2CheckDefPairsList rest ps
  | _, _ :: _ => false

private theorem v2CheckDefPairs_of_list (ops : Array Opcode) :
    ∀ (ip : Nat) (ps : List (ByteArray × ByteArray)),
      v2CheckDefPairsList (ops.toList.drop ip) ps = true →
      v2CheckDefPairs ops ip ps = true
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
          simp only [v2CheckDefPairsList, Bool.and_eq_true] at h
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
          unfold v2CheckDefPairs
          rw [Bool.and_eq_true]
          refine ⟨?_, v2CheckDefPairs_of_list ops (ip + 3) ps (by rw [hdrop3]; exact h.2)⟩
          unfold v2CheckDefTriple
          rw [ho0, ho1, ho2]; exact h.1

set_option maxRecDepth 80000 in
private theorem v2Blob1_checkDefPairs : v2CheckDefPairs whirD13v2_blob1_ops 0 whirD13v2_defPairs = true := by
  apply v2CheckDefPairs_of_list
  unfold whirD13v2_blob1_ops whirD13v2_defPairs whirD13v2_fnTable
  simp only [List.toList_toArray, List.drop_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
             List.cons_append, v2CheckDefPairsList, v2CheckDefTripleOps,
             beq_self_eq_true, Bool.true_and, Bool.and_true, isMinimalPush, ByteArray.size,
             v2FnBody_40_size, v2FnBody_8_size, v2FnBody_98_size, v2FnBody_99_size, v2FnBody_10_size,
             v2FnBody_9_size, v2FnBody_100_size, v2FnBody_51_size, v2FnBody_101_size, v2FnBody_102_size,
             v2FnBody_104_size, v2FnBody_105_size, v2FnBody_67_size, v2FnBody_106_size, v2FnBody_107_size,
             v2FnBody_95_size, v2FnBody_111_size, v2FnBody_112_size, v2FnBody_113_size, v2FnBody_114_size,
             v2FnBody_115_size, v2FnBody_60_size, v2FnBody_61_size, v2FnBody_62_size]
  decide

/-- **Shipped `whir-m1-d13-v2/code/blob1.hex` 116-Function Table Installation Theorem:** -/
theorem whirD13v2_blob1_install_table (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirD13v2_blob1_ops) (hip : st.ip = 0)
    (hdisj : ∀ id ∈ whirD13v2_defPairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo 348 st { st with fnTable := whirD13v2_fnTable ++ st.fnTable, ip := 348 } := by
  have hlen : whirD13v2_defPairs.length = 116 := rfl
  have hrev : whirD13v2_defPairs.reverse = whirD13v2_fnTable := List.reverse_reverse _
  have h := v2_runsTo_installDefPairs whirD13v2_blob1_ops whirD13v2_defPairs 0 st he hcfg hact hops hip
    v2Blob1_checkDefPairs v2Blob1_ids_distinct hdisj
  simpa [hlen, hrev] using h

theorem v2FnLookup_role_head : fnLookup whirD13v2_fnTable (encodeScriptNum 60) = some v2FnBody_60 := by
  rw [show encodeScriptNum 60 = ByteArray.mk #[0x3c] from encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem v2FnLookup_role_code : fnLookup whirD13v2_fnTable (encodeScriptNum 61) = some v2FnBody_61 := by
  rw [show encodeScriptNum 61 = ByteArray.mk #[0x3d] from encodeScriptNum_of_pos_bytes 61 [0x3d] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem v2FnLookup_role_t0 : fnLookup whirD13v2_fnTable (encodeScriptNum 62) = some v2FnBody_62 := by
  rw [show encodeScriptNum 62 = ByteArray.mk #[0x3e] from encodeScriptNum_of_pos_bytes 62 [0x3e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

/-- Expected role body for `inputIndex` (`0 ↦ ROLE_HEAD`, `1 ↦ ROLE_CODE`, `2, 3 ↦ ROLE_T0`). -/
def v2ExpectedRoleBody (inputIdx : Nat) : ByteArray :=
  match inputIdx with
  | 0 => v2FnBody_60
  | 1 => v2FnBody_61
  | _ => v2FnBody_62

set_option maxRecDepth 20000 in
private theorem whirD13v2_blob1_ops_size : whirD13v2_blob1_ops.size = 354 := rfl
set_option maxRecDepth 20000 in
private theorem v2Blob1_op_348 : whirD13v2_blob1_ops[348]'(by rw [whirD13v2_blob1_ops_size]; decide) = .opInputIndex := rfl
set_option maxRecDepth 20000 in
private theorem v2Blob1_op_349 : whirD13v2_blob1_ops[349]'(by rw [whirD13v2_blob1_ops_size]; decide) = .opSmallInt 2 := rfl
set_option maxRecDepth 20000 in
private theorem v2Blob1_op_350 : whirD13v2_blob1_ops[350]'(by rw [whirD13v2_blob1_ops_size]; decide) = .opMin := rfl
set_option maxRecDepth 20000 in
private theorem v2Blob1_op_351 : whirD13v2_blob1_ops[351]'(by rw [whirD13v2_blob1_ops_size]; decide) = .push (.direct 1) (ByteArray.mk #[0x3c]) := rfl
set_option maxRecDepth 20000 in
private theorem v2Blob1_op_352 : whirD13v2_blob1_ops[352]'(by rw [whirD13v2_blob1_ops_size]; decide) = .opAdd := rfl
set_option maxRecDepth 20000 in
private theorem v2Blob1_op_353 : whirD13v2_blob1_ops[353]'(by rw [whirD13v2_blob1_ops_size]; decide) = .opInvoke := rfl

/-- **Shipped `whir-m1-d13-v2/code/blob1.hex` 4-Input Role Dispatch Theorem:** -/
theorem whirD13v2_blob1_dispatch (st : VmState) (roleOps : Array Opcode)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirD13v2_blob1_ops) (hip : st.ip = 348)
    (htbl : HasWhirD13V2Table st.fnTable) (hidx : st.inputIndex < 4)
    (hdec : decodeBytecode (v2ExpectedRoleBody st.inputIndex) = some roleOps) :
    RunsTo 6 st
      { st with
        ops := roleOps, ip := 0,
        controlStack := .callFrame whirD13v2_blob1_ops 354 st.codeSep :: st.controlStack } := by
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
    ops := whirD13v2_blob1_ops, ip := 348, codeSep := cs, stack := stk,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_inputIndex s0 rfl hact (by dsimp [s0]; rw [whirD13v2_blob1_ops_size]; decide) v2Blob1_op_348
  have h1 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stk, ip := 349 } 2
    rfl hact (by dsimp [s0]; rw [whirD13v2_blob1_ops_size]; decide) v2Blob1_op_349
  have h2 := step1_min { s0 with stack := encodeScriptNum 2 :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 350 }
    (Int.ofNat idx) 2 stk rfl hcfg hact (by dsimp [s0]; rw [whirD13v2_blob1_ops_size]; decide)
    v2Blob1_op_350 hfitIdx hfit2 rfl
  rw [show (if Int.ofNat idx < 2 then Int.ofNat idx else 2) = min (Int.ofNat idx) 2 from by
    have hc : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> decide] at h2
  have h60bytes : ByteArray.mk #[0x3c] = encodeScriptNum 60 :=
    (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h3 := step1_push { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 351 }
    (.direct 1) (ByteArray.mk #[0x3c]) rfl hcfg hact (by dsimp [s0]; rw [whirD13v2_blob1_ops_size]; decide)
    v2Blob1_op_351 (by decide) (by decide)
  rw [h60bytes] at h3
  have h4 := step1_add { s0 with stack := encodeScriptNum 60 :: encodeScriptNum (min (Int.ofNat idx) 2) :: stk, ip := 352 }
    (min (Int.ofNat idx) 2) 60 stk rfl hcfg hact (by dsimp [s0]; rw [whirD13v2_blob1_ops_size]; decide)
    v2Blob1_op_352 hfitM hfit60 hfitId rfl
  have hlook : fnLookup fn (encodeScriptNum (min (Int.ofNat idx) 2 + 60)) =
      some (v2ExpectedRoleBody idx) := by
    have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hcases with h | h | h | h <;> rw [h]
    · exact v2FnLookup_of_hasTable htbl v2FnLookup_role_head
    · exact v2FnLookup_of_hasTable htbl v2FnLookup_role_code
    · exact v2FnLookup_of_hasTable htbl v2FnLookup_role_t0
    · exact v2FnLookup_of_hasTable htbl v2FnLookup_role_t0
  have h5 : RunsTo 1
      { s0 with stack := encodeScriptNum (min (Int.ofNat idx) 2 + 60) :: stk, ip := 353 }
      { s0 with
        ops := roleOps, ip := 0,
        controlStack := .callFrame whirD13v2_blob1_ops 354 cs :: ctrl } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [s0]; rw [whirD13v2_blob1_ops_size]; decide) v2Blob1_op_353
    unfold stepOne stepActive
    simp only [s0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlook, hdec]
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5

private theorem whirD13v2_R_loop_forward (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (h4 : tx.sourceOutputs.size = 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13v2_R) :
    RunsTo 36
      { ops := whirD13v2_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum 0 :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := whirD13v2_R_ops, ip := 14, codeSep := 0,
        stack := encodeScriptNum 4 :: sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none } := by
  have stepIter : ∀ (i : Nat) (hi : i < 4),
      RunsTo 9
        { ops := whirD13v2_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirD13v2_R_ops, ip := if i + 1 = 4 then 14 else 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := if i + 1 = 4 then [] else [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
    intro i hi
    have hact : executionIsActive [.loop 4 false] = true := rfl
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
    have hs5 := step1_dup
      { ops := whirD13v2_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat i)) sk rfl hact (by dsimp; decide) rfl rfl
    have hs6 : RunsTo 1
        { ops := whirD13v2_R_ops, ip := 6, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirD13v2_R_ops, ip := 7, codeSep := 0, stack := whirD13v2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opUtxoBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hU : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have hnotNeg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
      have htoN : (Int.ofNat i).toNat = i := rfl
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hnotNeg, htoN, hU, hAllR i hi]
      exact pushChecked_okCfg (st := { ops := whirD13v2_R_ops, ip := 6, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) hcfg (by change whirD13v2_R.size ≤ 10000; rw [whirD13v2_R_size]; decide) _
    have hs7 : RunsTo 1
        { ops := whirD13v2_R_ops, ip := 7, codeSep := 0, stack := whirD13v2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirD13v2_R_ops, ip := 8, codeSep := 0, stack := whirD13v2_R :: whirD13v2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opActiveBytecode rfl (by dsimp; decide) rfl
      unfold stepOne stepActive
      have hsub : whirD13v2_R_ops.extract 0 whirD13v2_R_ops.size = whirD13v2_R_ops :=
        Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirD13v2_encode_R]
      exact pushChecked_okCfg (st := { ops := whirD13v2_R_ops, ip := 7, codeSep := 0, stack := whirD13v2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }) hcfg (by change whirD13v2_R.size ≤ 10000; rw [whirD13v2_R_size]; decide) _
    have hs8 := step1_equalVerify
      { ops := whirD13v2_R_ops, ip := 8, codeSep := 0, stack := whirD13v2_R :: whirD13v2_R :: encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      whirD13v2_R whirD13v2_R (encodeScriptNum (Int.ofNat i) :: sk) rfl hact (by dsimp; decide) rfl rfl rfl
    have hs9 : RunsTo 1
        { ops := whirD13v2_R_ops, ip := 9, codeSep := 0, stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirD13v2_R_ops, ip := 10, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .op1Add rfl (by dsimp; decide) rfl
      unfold stepOne stepActive unaryNumOp
      have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
    have hs10 := step1_dup
      { ops := whirD13v2_R_ops, ip := 10, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      (encodeScriptNum (Int.ofNat (i + 1))) sk rfl hact (by dsimp; decide) rfl rfl
    have hs11 := step1_smallInt
      { ops := whirD13v2_R_ops, ip := 11, codeSep := 0, stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      4 rfl hact (by dsimp; decide) rfl
    have hs12 : RunsTo 1
        { ops := whirD13v2_R_ops, ip := 12, codeSep := 0, stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirD13v2_R_ops, ip := 13, codeSep := 0, stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
      apply runsTo_step_eq _ _ .opNumEqual rfl (by dsimp; decide) rfl
      unfold stepOne stepActive binaryCmpOp
      simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfit4, decodeNum_okCfg_encode hcfg hfitI1]
    have hs13 : RunsTo 1
        { ops := whirD13v2_R_ops, ip := 13, codeSep := 0, stack := encodeBool (Int.ofNat (i + 1) == 4) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirD13v2_R_ops, ip := if i + 1 = 4 then 14 else 5, codeSep := 0,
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

private theorem whirD13v2_R_e2e_dispatch_aux (blob : ByteArray)
    (hblobSz : blob.size = 9528) (hsha : Sha256.sha256 blob = whirD13v2_codeHash)
    (hdecBlob : decodeBytecode blob = some whirD13v2_blob1_ops)
    (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (u1Tail : ByteArray) (roleOps : Array Opcode)
    (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (hidx : inputIdx < 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13v2_R)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x38, 0x25] ++ blob ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (v2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 414
      { ops := whirD13v2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame whirD13v2_blob1_ops 354 0,
          .callFrame whirD13v2_R_ops 33 0],
        fnTable := whirD13v2_fnTable ++ [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  let st0 : VmState := {
    ops := whirD13v2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
    controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
  have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
  have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
  have hfit9528 : FitsNum 9528 := fitsNum_small 9528 (by decide)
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
  have hLoop := whirD13v2_R_loop_forward tx inputIdx cfg hcfg sk hSrc4 hAllR
  have h14 := step1_drop { st0 with stack := encodeScriptNum 4 :: sk, ip := 14 } (encodeScriptNum 4) sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h15 := step1_smallInt { st0 with stack := sk, ip := 15 } 1 rfl hact (by dsimp [st0]; decide) rfl
  let u1 := ByteArray.mk #[0x4d, 0x38, 0x25] ++ blob ++ u1Tail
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
  have hSplit3L : u1.extract 0 3 = ByteArray.mk #[0x4d, 0x38, 0x25] := by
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
    have hd3 : List.drop 3 ([77, 56, 37] : List UInt8) = [] := rfl
    change List.take (3 + blob.data.size + u1Tail.data.size - 3)
      (List.drop 3 ([77, 56, 37] : List UInt8) ++ (blob.data.toList ++ u1Tail.data.toList)) = _
    rw [hd3, List.nil_append]
    apply List.take_of_length_le
    rw [List.length_append, Array.length_toList, Array.length_toList]; omega
  rw [hSplit3L, hSplit3R] at h18
  have h19 := step1_swap { st0 with stack := (blob ++ u1Tail) :: ByteArray.mk #[0x4d, 0x38, 0x25] :: sk, ip := 19 }
    (blob ++ u1Tail) (ByteArray.mk #[0x4d, 0x38, 0x25]) sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h20 := step1_push { st0 with stack := ByteArray.mk #[0x4d, 0x38, 0x25] :: (blob ++ u1Tail) :: sk, ip := 20 }
    (.direct 3) (ByteArray.mk #[0x4d, 0x38, 0x25]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h21 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x4d, 0x38, 0x25] :: ByteArray.mk #[0x4d, 0x38, 0x25] :: (blob ++ u1Tail) :: sk, ip := 21 }
    (ByteArray.mk #[0x4d, 0x38, 0x25]) (ByteArray.mk #[0x4d, 0x38, 0x25]) ((blob ++ u1Tail) :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have h9528Eq : ByteArray.mk #[0x38, 0x25] = encodeScriptNum 9528 :=
    (encodeScriptNum_of_pos_bytes 9528 [0x38, 0x25] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have h22 := step1_push { st0 with stack := (blob ++ u1Tail) :: sk, ip := 22 }
    (.direct 2) (ByteArray.mk #[0x38, 0x25]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [h9528Eq] at h22
  have hrem_ge : 9528 ≤ (blob ++ u1Tail).size := by
    change 9528 ≤ (blob ++ u1Tail).data.size
    rw [ba_data_append, Array.size_append]
    have hb : blob.data.size = 9528 := hblobSz
    omega
  have h23 := step1_split { st0 with stack := encodeScriptNum 9528 :: (blob ++ u1Tail) :: sk, ip := 23 }
    9528 (blob ++ u1Tail) sk rfl hcfg hact (by dsimp [st0]; decide) rfl hfit9528 rfl hrem_ge
  have hSplitBL : (blob ++ u1Tail).extract 0 9528 = blob := by
    apply ba_ext
    rw [ba_data_extract _ 0 9528 (by decide)]
    apply Array.toList_inj.mp
    have hb : blob.data.toList.length = 9528 := hblobSz
    simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append, List.drop_zero, Nat.sub_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [hSplitBL] at h23
  have h24 := step1_drop { st0 with stack := (blob ++ u1Tail).extract 9528 (blob ++ u1Tail).size :: blob :: sk, ip := 24 }
    _ (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl
  have h25 := step1_dup { st0 with stack := blob :: sk, ip := 25 } blob sk rfl hact (by dsimp [st0]; decide) rfl rfl
  have h26 := step1_sha256 { st0 with stack := blob :: blob :: sk, ip := 26 }
    blob (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl
  rw [hsha] at h26
  have h27 := step1_push { st0 with stack := whirD13v2_codeHash :: blob :: sk, ip := 27 }
    (.direct 32) whirD13v2_codeHash rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h28 := step1_equalVerify { st0 with stack := whirD13v2_codeHash :: whirD13v2_codeHash :: blob :: sk, ip := 28 }
    whirD13v2_codeHash whirD13v2_codeHash (blob :: sk) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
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
      { ops := whirD13v2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [.callFrame whirD13v2_R_ops 33 0],
        fnTable := [(ByteArray.mk #[0x81], blob)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opInvoke rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hlu : fnLookup [(ByteArray.mk #[0x81], blob)] (ByteArray.mk #[0x81]) = some blob := by simp [fnLookup]
    simp only [st0, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlu, hdecBlob]
  have hDisj : ∀ id ∈ whirD13v2_defPairs.map Prod.fst,
      fnLookup [(ByteArray.mk #[0x81], blob)] id = none := by
    intro id hid
    have hne : (ByteArray.mk #[0x81] == id) = false := by
      cases hEq : (ByteArray.mk #[0x81] == id) with
      | false => rfl
      | true =>
        have hidEq : id = ByteArray.mk #[0x81] := (beq_iff_eq.mp hEq).symm
        subst hidEq
        have hany : v2Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = true :=
          List.any_eq_true.mpr ⟨ByteArray.mk #[0x81], hid, beq_self_eq_true _⟩
        rw [v2Blob1_no_neg1] at hany; cases hany
    simp [fnLookup, hne]
  have hInstall := whirD13v2_blob1_install_table
    { ops := whirD13v2_blob1_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
      controlStack := [.callFrame whirD13v2_R_ops 33 0],
      fnTable := [(ByteArray.mk #[0x81], blob)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    rfl hcfg rfl rfl rfl hDisj
  have hDisp := whirD13v2_blob1_dispatch
    { ops := whirD13v2_blob1_ops, ip := 348, codeSep := 0, stack := sk, altStack := [],
      controlStack := [.callFrame whirD13v2_R_ops 33 0],
      fnTable := whirD13v2_fnTable ++ [(ByteArray.mk #[0x81], blob)],
      tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    roleOps rfl hcfg rfl rfl rfl ⟨[(ByteArray.mk #[0x81], blob)], rfl⟩ hidx hdecRole
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hLoop h14) h15) h16) h17) h18) h19) h20) h21
  have hC := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h22 h23) h24) h25) h26) h27) h28) h29) h30) h31) h32
  exact runsTo_trans (runsTo_trans (runsTo_trans hA hB) hC) (runsTo_trans hInstall hDisp)

/-- **Full End-to-End Shipped `whir-m1-d13-v2/code/R.hex` + `code/blob1.hex` Dispatch Theorem:** -/
theorem whirD13v2_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN4 : tx.inputs.size = 4) (hSrc4 : tx.sourceOutputs.size = 4) (hidx : inputIdx < 4)
    (hAllR : ∀ k : Nat, (hk : k < 4) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirD13v2_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0x38, 0x25] ++ whirD13v2_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (v2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 414
      { ops := whirD13v2_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame whirD13v2_blob1_ops 354 0,
          .callFrame whirD13v2_R_ops 33 0],
        fnTable := whirD13v2_fnTable ++ [(ByteArray.mk #[0x81], whirD13v2_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } :=
  whirD13v2_R_e2e_dispatch_aux whirD13v2_blob1 whirD13v2_blob1_size whirD13v2_sha256_blob1
    whirD13v2_decode_blob1 tx inputIdx cfg hcfg sk u1Tail roleOps hN4 hSrc4 hidx hAllR hU1 hU1Sz hdecRole

/-! ## Section 3: 6 Exact-Byte-Reuse Base `OP_DEFINE` Functions (`22, 17, 18, 33, 35, 66`) -/

theorem v2FnBody_22_eq : v2FnBody_22 = fnBody_17 := by decide
theorem v2FnBody_17_eq : v2FnBody_17 = fnBody_15 := by decide
theorem v2FnBody_18_eq : v2FnBody_18 = fnBody_32 := by decide
theorem v2FnBody_33_eq : v2FnBody_33 = fnBody_23 := by decide
theorem v2FnBody_35_eq : v2FnBody_35 = fnBody_25 := by decide
theorem v2FnBody_66_eq : v2FnBody_66 = fnBody_44 := by decide

theorem decode_v2FnBody_22 : decodeBytecode v2FnBody_22 = some fnOps_17 := by
  rw [v2FnBody_22_eq]; exact decode_fnBody_17
abbrev cert_v2_fn22_P_CONST := @cert_fn17_P_CONST

theorem decode_v2FnBody_17 : decodeBytecode v2FnBody_17 = some fnOps_15 := by
  rw [v2FnBody_17_eq]; exact decode_fnBody_15
abbrev cert_v2_fn17_P_PK := @cert_fn15_P_PK

theorem decode_v2FnBody_18 : decodeBytecode v2FnBody_18 = some fnOps_32 := by
  rw [v2FnBody_18_eq]; exact decode_fnBody_32
abbrev cert_v2_fn18_DUP3_TOP := @cert_fn32_DUP3_TOP

theorem decode_v2FnBody_33 : decodeBytecode v2FnBody_33 = some fnOps_23 := by
  rw [v2FnBody_33_eq]; exact decode_fnBody_23
abbrev cert_v2_fn33_SLICE_24 := @cert_fn23_SLICE_24

theorem decode_v2FnBody_35 : decodeBytecode v2FnBody_35 = some fnOps_25 := by
  rw [v2FnBody_35_eq]; exact decode_fnBody_25
abbrev cert_v2_fn35_SLICE_168 := @cert_fn25_SLICE_168

theorem decode_v2FnBody_66 : decodeBytecode v2FnBody_66 = some fnOps_44 := by
  rw [v2FnBody_66_eq]; exact decode_fnBody_44
abbrev cert_v2_fn66_OBS := @cert_fn44_OBS

/-! ## Section 4: `fn 7` (`UNP_U64_RAW`), `fn 96` (`UNP_F` + `iff`), `fn 92` (`CHK_POW` + `iff`) -/

def v2FnOps_7 : Array Opcode :=
  #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]

theorem decode_v2FnBody_7 : decodeBytecode v2FnBody_7 = some v2FnOps_7 :=
  decode_of_list_eq v2FnBody_7 v2FnOps_7 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_7 : fnLookup whirD13v2_fnTable (encodeScriptNum 7) = some v2FnBody_7 := by
  rw [show encodeScriptNum 7 = ByteArray.mk #[0x07] from encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem v2FnLookup_22 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x16]) = some v2FnBody_22 := rfl

theorem cert_v2_fn7_UNP_U64_RAW :
    FnSpec v2FnOps_7 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 3 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size ≤ 64 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hbsSz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hcatSz : (bs ++ ByteArray.mk #[0x00]).data.size ≤ 65 := by
    rw [ba_data_append, Array.size_append]; change bs.size + 1 ≤ 65; omega
  have hdec : decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) :=
    decodeScriptNum_append_zeroByte bs
  have hlt : decodeNatLE bs.data.toList < 256 ^ 64 := by
    have h1 := decodeNatLE_lt_256_pow bs.data.toList
    have h2 : 256 ^ bs.data.toList.length ≤ 256 ^ 64 := Nat.pow_le_pow_right (by decide) hbsSz
    omega
  have hfit : FitsNum (Int.ofNat (decodeNatLE bs.data.toList)) :=
    fitsNum_of_natAbs_lt _ 64 (by decide) (by simpa using hlt)
  let st0 : VmState := {
    ops := v2FnOps_7, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h1 := step1_cat { st0 with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
    bs (ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have h2 := step1_bin2num { st0 with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
    (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega) (by rw [hdec]; exact hfit)
  rw [hdec] at h2
  exact runsTo_trans (runsTo_trans h0 h1) h2

def v2FnOps_96 : Array Opcode :=
  #[.opSmallInt 7, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opLessThan, .opVerify]

theorem decode_v2FnBody_96 : decodeBytecode v2FnBody_96 = some v2FnOps_96 :=
  decode_of_list_eq v2FnBody_96 v2FnOps_96 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn96_UNP_F :
    FnSpec v2FnOps_96 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 11 ∧ altOut = alt ∧ fnOut = fn ∧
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
    ops := v2FnOps_96, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_smallInt st0 7 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: bs :: rest, ip := 1 }
    (encodeScriptNum 7) v2FnBody_7 (bs :: rest) (encodeScriptNum x :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, bs, rest, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum x :: rest, ip := 2 }
    (encodeScriptNum x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_push { st0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 3 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 := invoke_spec_fn cert_v2_fn22_P_CONST
    { st0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (ByteArray.mk #[0x16]) v2FnBody_22 (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) altOut fnOut 1
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22
    ⟨hcfg, rfl, rfl, rfl, rfl⟩
  have h5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 5 }
    x P (encodeScriptNum x :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hxFit fitsNum_P rfl
  have hltTrue : (decide (x < P)) = true := decide_eq_true hcan.2
  rw [hltTrue] at h5
  have h6 := step1_verify { st0 with stack := encodeBool true :: encodeScriptNum x :: rest, ip := 6 }
    (encodeBool true) (encodeScriptNum x :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h0 h1) h2) h3) h4) h5) h6

/-- **Bidirectional `iff` certification of shipped `v2FnBody_96` (`UNP_F`, 8 B):** -/
theorem cert_v2_fn96_UNP_F_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (bs : ByteArray) (hbsSz : bs.size = 8) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 11) :
    let st0 : VmState := {
      ops := v2FnOps_96, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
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
  have h0 := step1_smallInt st0 7 rfl hact (by dsimp [st0]; decide) rfl
  have h1 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: bs :: rest, ip := 1 }
    (encodeScriptNum 7) v2FnBody_7 (bs :: rest) (encodeScriptNum x :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, bs, rest, by omega, rfl, rfl⟩
  have h2 := step1_dup { st0 with stack := encodeScriptNum x :: rest, ip := 2 }
    (encodeScriptNum x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have h3 := step1_push { st0 with stack := encodeScriptNum x :: encodeScriptNum x :: rest, ip := 3 }
    (.direct 1) (ByteArray.mk #[0x16]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have h4 := invoke_spec_fn cert_v2_fn22_P_CONST
    { st0 with stack := ByteArray.mk #[0x16] :: encodeScriptNum x :: encodeScriptNum x :: rest, ip := 4 }
    (ByteArray.mk #[0x16]) v2FnBody_22 (encodeScriptNum x :: encodeScriptNum x :: rest)
    (encodeScriptNum P :: encodeScriptNum x :: encodeScriptNum x :: rest) [] fn 1
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_22) decode_v2FnBody_22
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
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < v2FnOps_96.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: encodeScriptNum x :: rest, ip := 6 } .opVerify =
          fail { st0 with stack := encodeBool false :: encodeScriptNum x :: rest, ip := 6 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok; simp [fail] at hok
  · intro hcan
    have hfull := cert_v2_fn96_UNP_F tx idx cfg fn (bs :: rest) [] 11 (encodeScriptNum x :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, bs, rest, hbsSz, hcan, rfl, rfl⟩ 0 [] hact (fuel - 11)
    rw [show 11 + (fuel - 11) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 11) { st0 with stack := encodeScriptNum x :: rest, ip := 7 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

def v2FnOps_92 : Array Opcode :=
  #[.opRot, .opSmallInt 3, .opCat, .opRot, .opCat, .opSha256, .opDup,
    .opSmallInt 4, .opSplit, .opDrop, .opSmallInt 7, .opInvoke, .opRot, .opLessThan, .opVerify]

theorem decode_v2FnBody_92 : decodeBytecode v2FnBody_92 = some v2FnOps_92 :=
  decode_of_list_eq v2FnBody_92 v2FnOps_92 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn92_CHK_POW :
    FnSpec v2FnOps_92 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 18 ∧ altOut = alt ∧ fnOut = fn ∧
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
    ops := v2FnOps_92, ip := 0, codeSep := cs, stack := encodeScriptNum bound :: nonce :: state :: rest,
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
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (encodeScriptNum 7) v2FnBody_7 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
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

/-- **Bidirectional `iff` certification of shipped `v2FnBody_92` (`CHK_POW`, 15 B):** -/
theorem cert_v2_fn92_CHK_POW_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirD13V2Table fn)
    (nonce state : ByteArray) (hstSz : state.size ≤ 64) (hnoSz : nonce.size ≤ 64)
    (bound : Int) (hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 18) :
    let h := chkPowNext state nonce
    let st0 : VmState := {
      ops := v2FnOps_92, ip := 0, codeSep := 0,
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
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (encodeScriptNum 7) v2FnBody_7 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, h.extract 0 4, h :: encodeScriptNum bound :: rest, by omega, rfl, rfl⟩
  have s12 := step1_rot { st0 with stack := encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest, ip := 12 }
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList))) h (encodeScriptNum bound) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_lt { st0 with stack := encodeScriptNum bound :: encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: rest, ip := 13 }
    (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) bound (h :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvalFit hbdFit rfl
  have hPre : RunsTo 17 st0 { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } :=
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s7 s8) s9) s10) s11) s12) s13)
  have hfin14 : fin = runLoop (fuel - 17) { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } := by
    have h1 := hPre (fuel - 17)
    rw [show 17 + (fuel - 17) = fuel by omega] at h1; exact h1
  constructor
  · intro ⟨hok, _⟩
    rw [hfin14] at hok
    by_cases hlt : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound
    · unfold chkPowValid; rw [← hvalEq]; exact hlt
    · have hf : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = false := decide_eq_false hlt
      rw [hf] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 14 < v2FnOps_92.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .opVerify =
          fail { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok; simp [fail] at hok
  · intro hpow
    have hfull := cert_v2_fn92_CHK_POW tx idx cfg fn (encodeScriptNum bound :: nonce :: state :: rest) [] 18 (h :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, nonce, state, bound, rest, hstSz, hnoSz, hbdFit, hpow, rfl, rfl⟩ 0 [] hact (fuel - 18)
    rw [show 18 + (fuel - 18) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 18) { st0 with stack := h :: rest, ip := 15 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

/-! ## Section 5: 9 Certified Stack, Splice, Shift & Unpack Helpers (`28, 14, 43, 26, 44, 58, 72, 75, 63`) -/

def v2FnOps_28 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum]

theorem decode_v2FnBody_28 : decodeBytecode v2FnBody_28 = some v2FnOps_28 :=
  decode_of_list_eq v2FnBody_28 v2FnOps_28 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_28 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 := rfl

theorem cert_v2_fn28_SHL_136 :
    FnSpec v2FnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 2 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : Int) (rest : List ByteArray),
        FitsNum x ∧ FitsNum (x * B136) ∧
        sin = encodeScriptNum x :: rest ∧
        sout = encodeScriptNum (x * B136) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x, rest, hxFit, hshFit, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let st0 : VmState := {
    ops := v2FnOps_28, ip := 0, codeSep := cs, stack := encodeScriptNum x :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push st0 (.direct 2) (ByteArray.mk #[0x88, 0x00]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_136] at h0
  have h1 := step1_lshiftnum { st0 with stack := encodeScriptNum (Int.ofNat 136) :: encodeScriptNum x :: rest, ip := 1 }
    x 136 rest rfl hcfg hact (by dsimp [st0]; decide) rfl hxFit (fitsNum_small 136 (by decide)) (by decide)
    (by rw [two_pow_136_eq_B136]; exact hshFit) rfl
  rw [two_pow_136_eq_B136] at h1
  exact runsTo_trans h0 h1

def v2FnOps_14 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit]

theorem decode_v2FnBody_14 : decodeBytecode v2FnBody_14 = some v2FnOps_14 :=
  decode_of_list_eq v2FnBody_14 v2FnOps_14 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem v2FnLookup_14 : fnLookup whirD13v2_fnTable (encodeScriptNum 14) = some v2FnBody_14 := by
  rw [show encodeScriptNum 14 = ByteArray.mk #[0x0e] from encodeScriptNum_of_pos_bytes 14 [0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl

theorem encodeScriptNum_192 : encodeScriptNum (Int.ofNat 192) = ByteArray.mk #[0xc0, 0x00] :=
  encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cert_v2_fn14_SPLIT_192 :
    FnSpec v2FnOps_14 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 2 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        192 ≤ bs.size ∧
        sin = bs :: rest ∧
        sout = bs.extract 192 bs.size :: bs.extract 0 192 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hsz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let st0 : VmState := {
    ops := v2FnOps_14, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have h0 := step1_push st0 (.direct 2) (ByteArray.mk #[0xc0, 0x00]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_192] at h0
  have h1 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 192) :: bs :: rest, ip := 1 }
    192 bs rest rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 192 (by decide)) rfl hsz
  exact runsTo_trans h0 h1

def v2FnOps_43 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]

theorem decode_v2FnBody_43 : decodeBytecode v2FnBody_43 = some v2FnOps_43 :=
  decode_of_list_eq v2FnBody_43 v2FnOps_43 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

set_option maxRecDepth 2000 in
theorem v2FnLookup_43 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2b]) = some v2FnBody_43 := rfl

theorem cert_v2_fn43_ROLL5_3 :
    FnSpec v2FnOps_43 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a2 a1 a0 b2 b1 b0 : ByteArray) (rest : List ByteArray),
        sin = a2 :: a1 :: a0 :: b2 :: b1 :: b0 :: rest ∧
        sout = b2 :: b1 :: b0 :: a2 :: a1 :: a0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a2, a1, a0, b2, b1, b0, rest, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have h5 := fitsNum_small 5 (by decide)
  let st0 : VmState := {
    ops := v2FnOps_43, ip := 0, codeSep := cs, stack := a2 :: a1 :: a0 :: b2 :: b1 :: b0 :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_smallInt st0 5 rfl hact (by dsimp [st0]; decide) rfl
  have s1 := step1_roll { st0 with stack := encodeScriptNum 5 :: a2 :: a1 :: a0 :: b2 :: b1 :: b0 :: rest, ip := 1 }
    5 b0 (a2 :: a1 :: a0 :: b2 :: b1 :: b0 :: rest) (a2 :: a1 :: a0 :: b2 :: b1 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h5 rfl rfl
  have s2 := step1_smallInt { st0 with stack := b0 :: a2 :: a1 :: a0 :: b2 :: b1 :: rest, ip := 2 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have s3 := step1_roll { st0 with stack := encodeScriptNum 5 :: b0 :: a2 :: a1 :: a0 :: b2 :: b1 :: rest, ip := 3 }
    5 b1 (b0 :: a2 :: a1 :: a0 :: b2 :: b1 :: rest) (b0 :: a2 :: a1 :: a0 :: b2 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h5 rfl rfl
  have s4 := step1_smallInt { st0 with stack := b1 :: b0 :: a2 :: a1 :: a0 :: b2 :: rest, ip := 4 } 5 rfl hact (by dsimp [st0]; decide) rfl
  have s5 := step1_roll { st0 with stack := encodeScriptNum 5 :: b1 :: b0 :: a2 :: a1 :: a0 :: b2 :: rest, ip := 5 }
    5 b2 (b1 :: b0 :: a2 :: a1 :: a0 :: b2 :: rest) (b1 :: b0 :: a2 :: a1 :: a0 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h5 rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5

def v2FnOps_26 : Array Opcode := #[.opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll]

theorem decode_v2FnBody_26 : decodeBytecode v2FnBody_26 = some v2FnOps_26 :=
  decode_of_list_eq v2FnBody_26 v2FnOps_26 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

set_option maxRecDepth 2000 in
theorem v2FnLookup_26 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1a]) = some v2FnBody_26 := rfl

theorem cert_v2_fn26_ROLL7_3 :
    FnSpec v2FnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 : ByteArray) (rest : List ByteArray),
        sin = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest ∧
        sout = x5 :: x6 :: x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, rest, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have h7 := fitsNum_small 7 (by decide)
  let st0 : VmState := {
    ops := v2FnOps_26, ip := 0, codeSep := cs, stack := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_smallInt st0 7 rfl hact (by dsimp [st0]; decide) rfl
  have s1 := step1_roll { st0 with stack := encodeScriptNum 7 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest, ip := 1 }
    7 x7 _ (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h7 rfl rfl
  have s2 := step1_smallInt { st0 with stack := x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: rest, ip := 2 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s3 := step1_roll { st0 with stack := encodeScriptNum 7 :: x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: rest, ip := 3 }
    7 x6 _ (x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h7 rfl rfl
  have s4 := step1_smallInt { st0 with stack := x6 :: x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest, ip := 4 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s5 := step1_roll { st0 with stack := encodeScriptNum 7 :: x6 :: x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: rest, ip := 5 }
    7 x5 _ (x6 :: x7 :: x0 :: x1 :: x2 :: x3 :: x4 :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl h7 rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5

def v2FnOps_44 : Array Opcode :=
  #[.opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap]

theorem decode_v2FnBody_44 : decodeBytecode v2FnBody_44 = some v2FnOps_44 :=
  decode_of_list_eq v2FnBody_44 v2FnOps_44 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

set_option maxRecDepth 2000 in
theorem v2FnLookup_44 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2c]) = some v2FnBody_44 := rfl

theorem cert_v2_fn44_POP_TAIL_24 :
    FnSpec v2FnOps_44 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        24 ≤ bs.size ∧ bs.size ≤ 10000 ∧
        sin = bs :: rest ∧
        sout = bs.extract 0 (bs.size - 24) :: bs.extract (bs.size - 24) bs.size :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, bs, rest, hge24, hle10k, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let st0 : VmState := {
    ops := v2FnOps_44, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hsubEq : Int.ofNat bs.size - Int.ofNat 24 = Int.ofNat (bs.size - 24) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have s0 := step1_size st0 bs rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_push { st0 with stack := encodeScriptNum (Int.ofNat bs.size) :: bs :: rest, ip := 1 }
    (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24] at s1
  have s2 := step1_sub { st0 with stack := encodeScriptNum (Int.ofNat 24) :: encodeScriptNum (Int.ofNat bs.size) :: bs :: rest, ip := 2 }
    (Int.ofNat bs.size) (Int.ofNat 24) (bs :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl
    (fitsNum_small bs.size (by omega)) (fitsNum_small 24 (by decide)) (by rw [hsubEq]; exact fitsNum_small _ (by omega)) rfl
  rw [hsubEq] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat (bs.size - 24)) :: bs :: rest, ip := 3 }
    (bs.size - 24) bs rest rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small _ (by omega)) rfl (by omega)
  have s4 := step1_swap { st0 with stack := bs.extract (bs.size - 24) bs.size :: bs.extract 0 (bs.size - 24) :: rest, ip := 4 }
    _ _ rest rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4

def v2FnOps_58 : Array Opcode :=
  #[.opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop]

theorem decode_v2FnBody_58 : decodeBytecode v2FnBody_58 = some v2FnOps_58 :=
  decode_of_list_eq v2FnBody_58 v2FnOps_58 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn58_DROP_11 :
    FnSpec v2FnOps_58 (fun _ _ _ fn sin alt cost sout altOut fnOut =>
      cost = 11 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ByteArray),
        sin = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcost, halt, hfn, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, hsin⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin
  let st0 : VmState := {
    ops := v2FnOps_58, ip := 0, codeSep := cs, stack := x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_drop st0 x0 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_drop { st0 with stack := x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout, ip := 1 } x1 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s2 := step1_drop { st0 with stack := x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout, ip := 2 } x2 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s3 := step1_drop { st0 with stack := x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout, ip := 3 } x3 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_drop { st0 with stack := x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout, ip := 4 } x4 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_drop { st0 with stack := x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: sout, ip := 5 } x5 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_drop { st0 with stack := x6 :: x7 :: x8 :: x9 :: x10 :: sout, ip := 6 } x6 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_drop { st0 with stack := x7 :: x8 :: x9 :: x10 :: sout, ip := 7 } x7 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s8 := step1_drop { st0 with stack := x8 :: x9 :: x10 :: sout, ip := 8 } x8 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s9 := step1_drop { st0 with stack := x9 :: x10 :: sout, ip := 9 } x9 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_drop { st0 with stack := x10 :: sout, ip := 10 } x10 sout rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s5 s6) s7) s8) s9) s10)

def v2FnOps_72 : Array Opcode :=
  #[.opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]

theorem decode_v2FnBody_72 : decodeBytecode v2FnBody_72 = some v2FnOps_72 :=
  decode_of_list_eq v2FnBody_72 v2FnOps_72 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

set_option maxRecDepth 2000 in
theorem v2FnLookup_72 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x48]) = some v2FnBody_72 := rfl

theorem cert_v2_fn72_ALT_SWAP_DROP8 :
    FnSpec v2FnOps_72 (fun _ _ _ fn sin alt cost sout altOut fnOut =>
      cost = 13 ∧ fnOut = fn ∧
      ∃ (y7 y6 y5 y4 y3 y2 y1 y0 x7 x6 x5 x4 x3 x2 x1 x0 : ByteArray) (rest : List ByteArray),
        sin = y7 :: x7 :: x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: x0 :: rest ∧
        alt = y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut ∧
        sout = y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcost, hfn, y7, y6, y5, y4, y3, y2, y1, y0, x7, x6, x5, x4, x3, x2, x1, x0, rest, hsin, haltIn, hsout⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst haltIn; subst hsout
  let st0 : VmState := {
    ops := v2FnOps_72, ip := 0, codeSep := cs,
    stack := y7 :: x7 :: x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: x0 :: rest,
    altStack := y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_toAltStack st0 y7 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_2drop { st0 with stack := x7 :: x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: x0 :: rest, altStack := y7 :: y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 1 } x7 x6 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s2 := step1_2drop { st0 with stack := x5 :: x4 :: x3 :: x2 :: x1 :: x0 :: rest, altStack := y7 :: y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 2 } x5 x4 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s3 := step1_2drop { st0 with stack := x3 :: x2 :: x1 :: x0 :: rest, altStack := y7 :: y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 3 } x3 x2 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_2drop { st0 with stack := x1 :: x0 :: rest, altStack := y7 :: y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 4 } x1 x0 rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_fromAltStack { st0 with stack := rest, altStack := y7 :: y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 5 } y7 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_fromAltStack { st0 with stack := y7 :: rest, altStack := y6 :: y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 6 } y6 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_fromAltStack { st0 with stack := y6 :: y7 :: rest, altStack := y5 :: y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 7 } y5 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s8 := step1_fromAltStack { st0 with stack := y5 :: y6 :: y7 :: rest, altStack := y4 :: y3 :: y2 :: y1 :: y0 :: altOut, ip := 8 } y4 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s9 := step1_fromAltStack { st0 with stack := y4 :: y5 :: y6 :: y7 :: rest, altStack := y3 :: y2 :: y1 :: y0 :: altOut, ip := 9 } y3 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_fromAltStack { st0 with stack := y3 :: y4 :: y5 :: y6 :: y7 :: rest, altStack := y2 :: y1 :: y0 :: altOut, ip := 10 } y2 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s11 := step1_fromAltStack { st0 with stack := y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest, altStack := y1 :: y0 :: altOut, ip := 11 } y1 _ rfl hact (by dsimp [st0]; decide) rfl rfl
  have s12 := step1_fromAltStack { st0 with stack := y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: rest, altStack := y0 :: altOut, ip := 12 } y0 altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s6 s7) s8) s9) s10) s11) s12)

def v2Zeros9 : ByteArray := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]

def v2FnOps_75 : Array Opcode :=
  #[.opCat, .opSwap, .push (.direct 9) v2Zeros9, .opCat, .opSwap]

theorem decode_v2FnBody_75 : decodeBytecode v2FnBody_75 = some v2FnOps_75 :=
  decode_of_list_eq v2FnBody_75 v2FnOps_75 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

set_option maxRecDepth 2000 in
theorem v2FnLookup_75 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x4b]) = some v2FnBody_75 := rfl

theorem cert_v2_fn75_PAD9_CAT_SWAP :
    FnSpec v2FnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y z : ByteArray) (rest : List ByteArray),
        y.size + x.size ≤ 10000 ∧ z.size + 9 ≤ 10000 ∧
        sin = x :: y :: z :: rest ∧
        sout = (y ++ x) :: (z ++ v2Zeros9) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, x, y, z, rest, h1sz, h2sz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let st0 : VmState := {
    ops := v2FnOps_75, ip := 0, codeSep := cs, stack := x :: y :: z :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_cat st0 y x (z :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; exact h1sz)
  have s1 := step1_swap { st0 with stack := (y ++ x) :: z :: rest, ip := 1 } (y ++ x) z rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s2 := step1_push { st0 with stack := z :: (y ++ x) :: rest, ip := 2 } (.direct 9) v2Zeros9 rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s3 := step1_cat { st0 with stack := v2Zeros9 :: z :: (y ++ x) :: rest, ip := 3 } z v2Zeros9 ((y ++ x) :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by rw [ba_data_append, Array.size_append]; exact h2sz)
  have s4 := step1_swap { st0 with stack := (z ++ v2Zeros9) :: (y ++ x) :: rest, ip := 4 } (z ++ v2Zeros9) (y ++ x) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4

def v2FnOps_63 : Array Opcode :=
  #[.opSmallInt 7, .opInvoke, .opToAltStack,
    .opSmallInt 7, .opInvoke, .opToAltStack,
    .opSmallInt 7, .opInvoke, .opFromAltStack, .opFromAltStack]

theorem decode_v2FnBody_63 : decodeBytecode v2FnBody_63 = some v2FnOps_63 :=
  decode_of_list_eq v2FnBody_63 v2FnOps_63 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn63_UNP_3X_U64_ALT :
    FnSpec v2FnOps_63 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 19 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (b2 b1 b0 : ByteArray) (rest : List ByteArray),
        b0.size ≤ 64 ∧ b1.size ≤ 64 ∧ b2.size ≤ 64 ∧
        sin = b2 :: b1 :: b0 :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE b2.data.toList)) ::
               encodeScriptNum (Int.ofNat (decodeNatLE b1.data.toList)) ::
               encodeScriptNum (Int.ofNat (decodeNatLE b0.data.toList)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, b2, b1, b0, rest, h0sz, h1sz, h2sz, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let n0 := encodeScriptNum (Int.ofNat (decodeNatLE b0.data.toList))
  let n1 := encodeScriptNum (Int.ofNat (decodeNatLE b1.data.toList))
  let n2 := encodeScriptNum (Int.ofNat (decodeNatLE b2.data.toList))
  let st0 : VmState := {
    ops := v2FnOps_63, ip := 0, codeSep := cs, stack := b2 :: b1 :: b0 :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_smallInt st0 7 rfl hact (by dsimp [st0]; decide) rfl
  have s1 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: b2 :: b1 :: b0 :: rest, ip := 1 }
    (encodeScriptNum 7) v2FnBody_7 (b2 :: b1 :: b0 :: rest) (n2 :: b1 :: b0 :: rest) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, b2, b1 :: b0 :: rest, h2sz, rfl, rfl⟩
  have s2 := step1_toAltStack { st0 with stack := n2 :: b1 :: b0 :: rest, ip := 2 } n2 (b1 :: b0 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s3 := step1_smallInt { st0 with stack := b1 :: b0 :: rest, altStack := n2 :: altOut, ip := 3 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s4 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: b1 :: b0 :: rest, altStack := n2 :: altOut, ip := 4 }
    (encodeScriptNum 7) v2FnBody_7 (b1 :: b0 :: rest) (n1 :: b0 :: rest) (n2 :: altOut) fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, b1, b0 :: rest, h1sz, rfl, rfl⟩
  have s5 := step1_toAltStack { st0 with stack := n1 :: b0 :: rest, altStack := n2 :: altOut, ip := 5 } n1 (b0 :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_smallInt { st0 with stack := b0 :: rest, altStack := n1 :: n2 :: altOut, ip := 6 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s7 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: b0 :: rest, altStack := n1 :: n2 :: altOut, ip := 7 }
    (encodeScriptNum 7) v2FnBody_7 (b0 :: rest) (n0 :: rest) (n1 :: n2 :: altOut) fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
    ⟨hcfg, rfl, rfl, rfl, b0, rest, h0sz, rfl, rfl⟩
  have s8 := step1_fromAltStack { st0 with stack := n0 :: rest, altStack := n1 :: n2 :: altOut, ip := 8 } n1 (n2 :: altOut) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s9 := step1_fromAltStack { st0 with stack := n1 :: n0 :: rest, altStack := n2 :: altOut, ip := 9 } n2 altOut rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7) s8) s9

/-! ## Section 6: 3 Cross-Input Introspection Functions (`70`, `85`, `86`) -/

theorem encodeScriptNum_3260 : encodeScriptNum (Int.ofNat 3260) = ByteArray.mk #[0xbc, 0x0c] :=
  encodeScriptNum_of_pos_bytes 3260 [0xbc, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_3072 : encodeScriptNum (Int.ofNat 3072) = ByteArray.mk #[0x00, 0x0c] :=
  encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem encodeScriptNum_9531 : encodeScriptNum (Int.ofNat 9531) = ByteArray.mk #[0x3b, 0x25] :=
  encodeScriptNum_of_pos_bytes 9531 [0x3b, 0x25] _ (by decide) (by decide) (by decide) (by decide) (by decide)

def v2FnOps_70 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0xbc, 0x0c]), .opSplit, .opNip,
    .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opDrop]

theorem decode_v2FnBody_70 : decodeBytecode v2FnBody_70 = some v2FnOps_70 :=
  decode_of_list_eq v2FnBody_70 v2FnOps_70 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn70_READ_HEAD_EVAL_SLICE :
    FnSpec v2FnOps_70 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 8 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput),
        tx.inputs[0]? = some inp0 ∧
        6332 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
        sout = inp0.unlockingBytecode.extract 3260 6332 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, inp0, hin0, hge, hle, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  let st0 : VmState := {
    ops := v2FnOps_70, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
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
  have s2 := step1_push { st0 with stack := inp0.unlockingBytecode :: sin, ip := 2 } (.direct 2) (ByteArray.mk #[0xbc, 0x0c]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_3260] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 3260) :: inp0.unlockingBytecode :: sin, ip := 3 }
    3260 inp0.unlockingBytecode sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3260 (by decide)) rfl (by omega)
  have s4 := step1_nip { st0 with stack := inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size :: inp0.unlockingBytecode.extract 0 3260 :: sin, ip := 4 }
    _ _ sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_push { st0 with stack := inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size :: sin, ip := 5 } (.direct 2) (ByteArray.mk #[0x00, 0x0c]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_3072] at s5
  have hremSz : (inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 3260 := by
    rw [ba_size_extract inp0.unlockingBytecode 3260 inp0.unlockingBytecode.size (by omega)]; omega
  have s6 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 3072) :: inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size :: sin, ip := 6 }
    3072 (inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 3072 (by decide)) rfl (by rw [hremSz]; omega)
  have hex : (inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size).extract 0 3072 = inp0.unlockingBytecode.extract 3260 6332 :=
    ba_extract_extract inp0.unlockingBytecode 3260 inp0.unlockingBytecode.size 0 3072 (by omega) (by omega)
  rw [hex] at s6
  have s7 := step1_drop { st0 with stack := (inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size).extract 3072 (inp0.unlockingBytecode.extract 3260 inp0.unlockingBytecode.size).size :: inp0.unlockingBytecode.extract 3260 6332 :: sin, ip := 7 }
    _ (inp0.unlockingBytecode.extract 3260 6332 :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl
  exact runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7

def v2FnOps_85 : Array Opcode :=
  #[.opSmallInt 1, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0x3b, 0x25]), .opSplit, .opNip,
    .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opEqualVerify,
    .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]

theorem decode_v2FnBody_85 : decodeBytecode v2FnBody_85 = some v2FnOps_85 :=
  decode_of_list_eq v2FnBody_85 v2FnOps_85 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn85_READ_IN1_AUX48 :
    FnSpec v2FnOps_85 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 15 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp1 : TxInput) (aux48 : ByteArray),
        tx.inputs[1]? = some inp1 ∧
        inp1.unlockingBytecode.size ≤ 10000 ∧
        9580 ≤ inp1.unlockingBytecode.size ∧
        inp1.unlockingBytecode.extract 9531 9532 = ByteArray.mk #[0x30] ∧
        inp1.unlockingBytecode.extract 9532 9580 = aux48 ∧
        sout = aux48.extract 24 48 :: aux48.extract 0 24 :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, inp1, aux48, hin1, hle, hge, htag, haux, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hrem1Sz : (inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size).size = inp1.unlockingBytecode.size - 9531 := by
    rw [ba_size_extract inp1.unlockingBytecode 9531 inp1.unlockingBytecode.size (by omega)]; omega
  have htag' : (inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size).extract 0 1 = ByteArray.mk #[0x30] := by
    rw [ba_extract_extract inp1.unlockingBytecode 9531 inp1.unlockingBytecode.size 0 1 (by omega) (by omega)]; exact htag
  have hrem2Eq : (inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size).extract 1
      (inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size).size =
      inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size := by
    rw [hrem1Sz]
    have h := ba_extract_extract inp1.unlockingBytecode 9531 inp1.unlockingBytecode.size 1 (inp1.unlockingBytecode.size - 9532) (by omega) (by omega)
    simpa [show 9531 + 1 = 9532 by rfl, show 1 + (inp1.unlockingBytecode.size - 9532) = inp1.unlockingBytecode.size - 9531 by omega,
           show 9532 + (inp1.unlockingBytecode.size - 9532) = inp1.unlockingBytecode.size by omega] using h
  have hrem2Sz : (inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size).size = inp1.unlockingBytecode.size - 9532 := by
    rw [ba_size_extract inp1.unlockingBytecode 9532 inp1.unlockingBytecode.size (by omega)]; omega
  have haux' : (inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size).extract 0 48 = aux48 := by
    rw [ba_extract_extract inp1.unlockingBytecode 9532 inp1.unlockingBytecode.size 0 48 (by omega) (by omega)]; exact haux
  have hauxSz : aux48.size = 48 := by
    rw [← haux, ba_size_extract inp1.unlockingBytecode 9532 9580 (by decide)]; omega
  let st0 : VmState := {
    ops := v2FnOps_85, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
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
  have s2 := step1_push { st0 with stack := inp1.unlockingBytecode :: sin, ip := 2 } (.direct 2) (ByteArray.mk #[0x3b, 0x25]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_9531] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 9531) :: inp1.unlockingBytecode :: sin, ip := 3 }
    9531 inp1.unlockingBytecode sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 9531 (by decide)) rfl (by omega)
  have s4 := step1_nip { st0 with stack := inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size :: inp1.unlockingBytecode.extract 0 9531 :: sin, ip := 4 } _ _ sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_smallInt { st0 with stack := inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size :: sin, ip := 5 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have s6 := step1_split { st0 with stack := encodeScriptNum 1 :: inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size :: sin, ip := 6 }
    1 (inp1.unlockingBytecode.extract 9531 inp1.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (by rw [hrem1Sz]; omega)
  rw [htag', hrem2Eq] at s6
  have s7 := step1_swap { st0 with stack := inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size :: ByteArray.mk #[0x30] :: sin, ip := 7 } _ (ByteArray.mk #[0x30]) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s8 := step1_push { st0 with stack := ByteArray.mk #[0x30] :: inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size :: sin, ip := 8 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s9 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x30] :: ByteArray.mk #[0x30] :: inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size :: sin, ip := 9 }
    (ByteArray.mk #[0x30]) (ByteArray.mk #[0x30]) (inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have s10 := step1_push { st0 with stack := inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size :: sin, ip := 10 } (.direct 1) (ByteArray.mk #[0x30]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_48] at s10
  have s11 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 48) :: inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size :: sin, ip := 11 }
    48 (inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 48 (by decide)) rfl (by rw [hrem2Sz]; omega)
  rw [haux'] at s11
  have s12 := step1_drop { st0 with stack := (inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size).extract 48 (inp1.unlockingBytecode.extract 9532 inp1.unlockingBytecode.size).size :: aux48 :: sin, ip := 12 } _ (aux48 :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_push { st0 with stack := aux48 :: sin, ip := 13 } (.direct 1) (ByteArray.mk #[0x18]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_24] at s13
  have s14 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 24) :: aux48 :: sin, ip := 14 }
    24 aux48 sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 24 (by decide)) rfl (by rw [hauxSz]; decide)
  rw [hauxSz] at s14
  have hA := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6) s7
  have hB := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s8 s9) s10) s11) s12) s13) s14
  exact runsTo_trans hA hB

def v2FnOps_86 : Array Opcode :=
  #[.push .op0 ByteArray.empty, .opInputBytecode,
    .push (.direct 2) (ByteArray.mk #[0x14, 0x1a]), .opSplit, .opNip,
    .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4d]), .opEqualVerify,
    .opSmallInt 2, .opSplit, .opSwap, .opSmallInt 7, .opInvoke,
    .opOver, .opSize, .opNip, .opNumEqualVerify, .opDup]

theorem decode_v2FnBody_86 : decodeBytecode v2FnBody_86 = some v2FnOps_86 :=
  decode_of_list_eq v2FnBody_86 v2FnOps_86 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem cert_v2_fn86_READ_HEAD_SHARED :
    FnSpec v2FnOps_86 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (inp0 : TxInput) (len2 shared : ByteArray),
        tx.inputs[0]? = some inp0 ∧
        inp0.unlockingBytecode.size ≤ 10000 ∧
        6679 ≤ inp0.unlockingBytecode.size ∧
        inp0.unlockingBytecode.extract 6676 6677 = ByteArray.mk #[0x4d] ∧
        inp0.unlockingBytecode.extract 6677 6679 = len2 ∧
        inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size = shared ∧
        decodeNatLE len2.data.toList = shared.size ∧
        sout = shared :: shared :: sin) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, inp0, len2, shared, hin0, hle, hge, htag, hlen2, hsh, hszEq, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsout
  have hrem1Sz : (inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 6676 := by
    rw [ba_size_extract inp0.unlockingBytecode 6676 inp0.unlockingBytecode.size (by omega)]; omega
  have htag' : (inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size).extract 0 1 = ByteArray.mk #[0x4d] := by
    rw [ba_extract_extract inp0.unlockingBytecode 6676 inp0.unlockingBytecode.size 0 1 (by omega) (by omega)]; exact htag
  have hrem2Eq : (inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size).extract 1
      (inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size).size =
      inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size := by
    rw [hrem1Sz]
    have h := ba_extract_extract inp0.unlockingBytecode 6676 inp0.unlockingBytecode.size 1 (inp0.unlockingBytecode.size - 6677) (by omega) (by omega)
    simpa [show 6676 + 1 = 6677 by rfl, show 1 + (inp0.unlockingBytecode.size - 6677) = inp0.unlockingBytecode.size - 6676 by omega,
           show 6677 + (inp0.unlockingBytecode.size - 6677) = inp0.unlockingBytecode.size by omega] using h
  have hrem2Sz : (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 6677 := by
    rw [ba_size_extract inp0.unlockingBytecode 6677 inp0.unlockingBytecode.size (by omega)]; omega
  have hlen2' : (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size).extract 0 2 = len2 := by
    rw [ba_extract_extract inp0.unlockingBytecode 6677 inp0.unlockingBytecode.size 0 2 (by omega) (by omega)]; exact hlen2
  have hlen2Sz : len2.size = 2 := by
    rw [← hlen2, ba_size_extract inp0.unlockingBytecode 6677 6679 (by decide)]; omega
  have hsh' : (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size).extract 2
      (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size).size = shared := by
    rw [hrem2Sz]
    have h := ba_extract_extract inp0.unlockingBytecode 6677 inp0.unlockingBytecode.size 2 (inp0.unlockingBytecode.size - 6679) (by omega) (by omega)
    have h2 : (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size).extract 2 (inp0.unlockingBytecode.size - 6677) =
        inp0.unlockingBytecode.extract 6679 inp0.unlockingBytecode.size := by
      simpa [show 6677 + 2 = 6679 by rfl, show 2 + (inp0.unlockingBytecode.size - 6679) = inp0.unlockingBytecode.size - 6677 by omega,
             show 6679 + (inp0.unlockingBytecode.size - 6679) = inp0.unlockingBytecode.size by omega] using h
    rw [h2]; exact hsh
  have hshSzLe : shared.size ≤ 10000 := by
    rw [← hsh, ba_size_extract inp0.unlockingBytecode 6679 inp0.unlockingBytecode.size (by omega)]; omega
  let st0 : VmState := {
    ops := v2FnOps_86, ip := 0, codeSep := cs, stack := sin, altStack := altOut,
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
  have s2 := step1_push { st0 with stack := inp0.unlockingBytecode :: sin, ip := 2 } (.direct 2) (ByteArray.mk #[0x14, 0x1a]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_6676] at s2
  have s3 := step1_split { st0 with stack := encodeScriptNum (Int.ofNat 6676) :: inp0.unlockingBytecode :: sin, ip := 3 }
    6676 inp0.unlockingBytecode sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 6676 (by decide)) rfl (by omega)
  have s4 := step1_nip { st0 with stack := inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size :: inp0.unlockingBytecode.extract 0 6676 :: sin, ip := 4 } _ _ sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s5 := step1_smallInt { st0 with stack := inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size :: sin, ip := 5 } 1 rfl hact (by dsimp [st0]; decide) rfl
  have s6 := step1_split { st0 with stack := encodeScriptNum 1 :: inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size :: sin, ip := 6 }
    1 (inp0.unlockingBytecode.extract 6676 inp0.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 1 (by decide)) rfl (by rw [hrem1Sz]; omega)
  rw [htag', hrem2Eq] at s6
  have s7 := step1_swap { st0 with stack := inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size :: ByteArray.mk #[0x4d] :: sin, ip := 7 } _ (ByteArray.mk #[0x4d]) sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s8 := step1_push { st0 with stack := ByteArray.mk #[0x4d] :: inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size :: sin, ip := 8 } (.direct 1) (ByteArray.mk #[0x4d]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s9 := step1_equalVerify { st0 with stack := ByteArray.mk #[0x4d] :: ByteArray.mk #[0x4d] :: inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size :: sin, ip := 9 }
    (ByteArray.mk #[0x4d]) (ByteArray.mk #[0x4d]) (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size :: sin) rfl hact (by dsimp [st0]; decide) rfl rfl rfl
  have s10 := step1_smallInt { st0 with stack := inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size :: sin, ip := 10 } 2 rfl hact (by dsimp [st0]; decide) rfl
  have s11 := step1_split { st0 with stack := encodeScriptNum 2 :: inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size :: sin, ip := 11 }
    2 (inp0.unlockingBytecode.extract 6677 inp0.unlockingBytecode.size) sin rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 2 (by decide)) rfl (by rw [hrem2Sz]; omega)
  rw [hlen2', hsh'] at s11
  have s12 := step1_swap { st0 with stack := shared :: len2 :: sin, ip := 12 } shared len2 sin rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_smallInt { st0 with stack := len2 :: shared :: sin, ip := 13 } 7 rfl hact (by dsimp [st0]; decide) rfl
  have s14 := invoke_spec_fn cert_v2_fn7_UNP_U64_RAW
    { st0 with stack := encodeScriptNum 7 :: len2 :: shared :: sin, ip := 14 }
    (encodeScriptNum 7) v2FnBody_7 (len2 :: shared :: sin)
    (encodeScriptNum (Int.ofNat (decodeNatLE len2.data.toList)) :: shared :: sin) altOut fnOut 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (v2FnLookup_of_hasTable htbl v2FnLookup_7) decode_v2FnBody_7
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

end CashVM.WhirD13V2Cert
