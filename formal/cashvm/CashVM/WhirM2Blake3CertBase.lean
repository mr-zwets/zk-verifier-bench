import CashVM.Hoare
import CashVM.HoareStep
import CashVM.WhirLayer2
import CashVM.WhirD13Bytes
import CashVM.WhirD13Spec
import CashVM.WhirD13CertBase
import CashVM.WhirD13CertArith
import CashVM.WhirD13V2CertBase
import CashVM.WhirM2Blake3Bytes
import CashVM.WhirM2Blake3ShaBlob1
import CashVM.WhirM2Blake3ShaBlob2
import CashVM.WhirM2Blake3Decode

/-!
# CashVM.WhirM2Blake3CertBase

Direct zero-`sorry` Lean 4 bytecode certification (Part 1) on the **EXACT shipped bytes**
of `whir-m2-blake3/code/R.hex` (`70 B`, 11-input covenant) and `whir-m2-blake3/code/blob1.hex`
(`9,399 B`, 132 `OP_DEFINE`s + 11-input dispatch tail) —
**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.

Certifies:
- 100% of `code/R.hex` (`70/70 B`, 11-input covenant pinning & `SHA256(blob1)` lock)
- 100% of `code/blob1.hex` table install (`132` `OP_DEFINE`s, 396 steps) & 11-input role dispatch
  (`0 -> fn125 ROLE_HEAD`, `1 -> fn126 ROLE_CODE_W0`, `2 -> fn127 ROLE_CODE_AIR`,
   `3 -> fn128 ROLE_GKR0`, `4..6 -> fn129 ROLE_T0`, `7..8 -> fn130 ROLE_T1`, `9..10 -> fn131 ROLE_T2`)
- Fast `fnLookup` lemmas for all 132 `OP_DEFINE` entries
- `fn79` (`UNP_F`, id `0x86`, 7 ops) with full bidirectional `iff` (`cert_m2_fn79_UNP_F_iff`)
-/

namespace CashVM.WhirM2Blake3Cert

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
open CashVM.Plonky3D28Bytes
open CashVM.WhirM2Blake3Bytes
open CashVM.WhirM2Blake3Decode

/-! ## Section 0: 132-Entry Table Predicate & Fast `fnLookup` Lemmas -/

/-- Exact 132-element `(id, body)` definition order of `whirM2Blake3_blob1_ops[0..396)`. -/
def whirM2Blake3_defPairs : List (ByteArray × ByteArray) := whirM2Blake3_fnTable.reverse

/-- A function table `tbl` contains the complete 132-function `whirM2Blake3_blob1` dictionary. -/
def HasWhirM2Blake3Table (tbl : List (ByteArray × ByteArray)) : Prop :=
  ∃ tail, tbl = whirM2Blake3_fnTable ++ tail

theorem hasWhirM2Blake3Table_self : HasWhirM2Blake3Table whirM2Blake3_fnTable :=
  ⟨[], (List.append_nil _).symm⟩

theorem hasWhirM2Blake3Table_after_R :
    HasWhirM2Blake3Table (whirM2Blake3_fnTable ++ [(ByteArray.mk #[0x81], whirM2Blake3_blob1)]) :=
  ⟨[(ByteArray.mk #[0x81], whirM2Blake3_blob1)], rfl⟩

theorem m2FnLookup_of_hasTable {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2Blake3Table tbl)
    {k v : ByteArray} (h : fnLookup whirM2Blake3_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  exact fnLookup_append_some h

/-- 11-input cross-input binding property enforced by shipped `whir-m2-blake3/code/R.hex`. -/
def WhirM2Blake3CrossInputBinding (tx : Tx) (lockR codeHash : ByteArray) : Prop :=
  tx.inputs.size = 11 ∧
  tx.sourceOutputs.size = 11 ∧
  (∀ k : Nat, (hk : k < tx.sourceOutputs.size) → (tx.sourceOutputs[k]'hk).lockingBytecode = lockR) ∧
  ∃ (inp1 : TxInput) (codeBlob : ByteArray),
    tx.inputs[1]? = some inp1 ∧
    inp1.unlockingBytecode.size ≥ 9402 ∧
    inp1.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xb7, 0x24] ∧
    inp1.unlockingBytecode.extract 3 9402 = codeBlob ∧
    codeBlob.size = 9399 ∧
    Sha256.sha256 codeBlob = codeHash

/-! ## Section 1: 100% Certified Shipped `whir-m2-blake3/code/R.hex` (70/70 B) -/

theorem whirM2Blake3_encode_R : encodeBytecode whirM2Blake3_R_ops = whirM2Blake3_R := by
  have h1 : whirM2Blake3_R.data.toList = (whirM2Blake3_R_ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
  have hEnc : (encodeBytecode whirM2Blake3_R_ops).data.toList =
      (whirM2Blake3_R_ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    unfold encodeBytecode
    rw [← Array.foldl_toList]
    have hgen : ∀ (l : List Opcode) (init : ByteArray),
        (l.foldl (fun acc op => acc ++ encodeOpcode op) init).data.toList =
        init.data.toList ++ (l.map fun op => (encodeOpcode op).data.toList).flatten := by
      intro l; induction l with
      | nil => intro init; simp
      | cons op rest ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
        rw [ih (init ++ encodeOpcode op), p3_ba_data_append, Array.toList_append, List.append_assoc]
    simpa [ByteArray.empty, ByteArray.emptyWithCapacity] using hgen whirM2Blake3_R_ops.toList ByteArray.empty
  apply p3_ba_ext; apply Array.toList_inj.mp; rw [hEnc, ← h1]

private theorem whirM2Blake3_R_loop_extract (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (initStack : List ByteArray) (i : Nat) (hi : i < 11)
    (hSrc11 : tx.sourceOutputs.size = 11)
    (fuel : Nat)
    (hok : (runLoop fuel
      { ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0,
        stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
        controlStack := [.loop 4 false], fnTable := [], tx := tx,
        inputIndex := inputIdx, cfg := cfg, error := none }).error = none) :
    (∀ k : Nat, i ≤ k → (hk : k < 11) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2Blake3_R) ∧
    ∃ fuel',
      (runLoop fuel'
        { ops := whirM2Blake3_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 11 :: initStack, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none := by
  suffices hgen : ∀ (n : Nat) (i : Nat) (fuel : Nat),
      i < 11 → 11 - i = n →
      (runLoop fuel
        { ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }).error = none →
      (∀ k : Nat, i ≤ k → (hk : k < 11) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2Blake3_R) ∧
      ∃ fuel',
        (runLoop fuel'
          { ops := whirM2Blake3_R_ops, ip := 14, codeSep := 0,
            stack := encodeScriptNum 11 :: initStack, altStack := [],
            controlStack := [], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none }).error = none by
    exact hgen (11 - i) i fuel hi rfl hok
  intro n
  induction n with
  | zero => intro i fuel hi hsub _; omega
  | succ m ih =>
    intro i fuel hi hsub hok
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit11 : FitsNum 11 := fitsNum_small 11 (by decide)
    obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 5 < whirM2Blake3_R_ops.size)
    rw [h1] at hok; clear h1
    have hs5 : stepOne
        { ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
        { ops := whirM2Blake3_R_ops, ip := 6, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
          altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [executionIsActive]
    change (runLoop f1 (stepOne _ .opDup)).error = none at hok
    rw [hs5] at hok
    obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < whirM2Blake3_R_ops.size)
    rw [h2] at hok; clear h2
    have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) :=
      Array.getElem?_eq_getElem (by omega)
    change (runLoop f2 (stepOne _ .opUtxoBytecode)).error = none at hok
    have htoNatI : (Int.ofNat i).toNat = i := rfl
    have hnotNegI : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
    cases hchkU : checkItemLen cfg (tx.sourceOutputs[i]'(by omega)).lockingBytecode with
    | some errU =>
      have hs6 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          fail
            { ops := whirM2Blake3_R_ops, ip := 6, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } errU := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6, runLoop_error f2 _ errU rfl] at hok; simp [fail] at hok
    | none =>
      have hs6 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 6, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opUtxoBytecode =
          { ops := whirM2Blake3_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hnotNegI, htoNatI, hUtxo, pushChecked, hchkU]
      rw [hs6] at hok
      obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 7 < whirM2Blake3_R_ops.size)
      rw [h3] at hok; clear h3
      have hs7 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 7, codeSep := 0,
            stack := (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opActiveBytecode =
          { ops := whirM2Blake3_R_ops, ip := 8, codeSep := 0,
            stack := whirM2Blake3_R :: (tx.sourceOutputs[i]'(by omega)).lockingBytecode :: encodeScriptNum (Int.ofNat i) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive
        have hsub : whirM2Blake3_R_ops.extract 0 whirM2Blake3_R_ops.size = whirM2Blake3_R_ops :=
          Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirM2Blake3_encode_R]
        exact pushChecked_okCfg hcfg (by change whirM2Blake3_R.size ≤ 10000; rw [whirM2Blake3_R_size]; decide) _
      change (runLoop f3 (stepOne _ .opActiveBytecode)).error = none at hok
      rw [hs7] at hok
      obtain ⟨hEqI, f4, _, h4⟩ := equalVerify_extract hok rfl rfl (by decide : 8 < whirM2Blake3_R_ops.size) rfl rfl
      rw [h4] at hok; clear h4
      obtain ⟨f5, _, h5s⟩ := runLoop_step_of_ok hok rfl (by decide : 9 < whirM2Blake3_R_ops.size)
      rw [h5s] at hok; clear h5s
      have hs9 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 9, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat i) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .op1Add =
          { ops := whirM2Blake3_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive unaryNumOp
        have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := by change (i : Int) + 1 = ((i + 1 : Nat) : Int); omega
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                   decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
      change (runLoop f5 (stepOne _ .op1Add)).error = none at hok
      rw [hs9] at hok
      obtain ⟨f6, _, h6⟩ := runLoop_step_of_ok hok rfl (by decide : 10 < whirM2Blake3_R_ops.size)
      rw [h6] at hok; clear h6
      have hs10 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 10, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
            controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opDup =
          { ops := whirM2Blake3_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f6 (stepOne _ .opDup)).error = none at hok
      rw [hs10] at hok
      obtain ⟨f7, _, h7⟩ := runLoop_step_of_ok hok rfl (by decide : 11 < whirM2Blake3_R_ops.size)
      rw [h7] at hok; clear h7
      have hs11 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 11, codeSep := 0,
            stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } (.opSmallInt 11) =
          { ops := whirM2Blake3_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive; simp [executionIsActive]
      change (runLoop f7 (stepOne _ (.opSmallInt 11))).error = none at hok
      rw [hs11] at hok
      obtain ⟨f8, _, h8⟩ := runLoop_step_of_ok hok rfl (by decide : 12 < whirM2Blake3_R_ops.size)
      rw [h8] at hok; clear h8
      have hs12 : stepOne
          { ops := whirM2Blake3_R_ops, ip := 12, codeSep := 0,
            stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } .opNumEqual =
          { ops := whirM2Blake3_R_ops, ip := 13, codeSep := 0,
            stack := encodeBool (Int.ofNat (i + 1) == 11) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
            altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
            inputIndex := inputIdx, cfg := cfg, error := none } := by
        unfold stepOne stepActive binaryCmpOp
        simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [decodeNum_okCfg_encode hcfg hfit11, decodeNum_okCfg_encode hcfg hfitI1]
      change (runLoop f8 (stepOne _ .opNumEqual)).error = none at hok
      rw [hs12] at hok
      obtain ⟨f9, _, h9⟩ := runLoop_step_of_ok hok rfl (by decide : 13 < whirM2Blake3_R_ops.size)
      rw [h9] at hok; clear h9
      cases m with
      | zero =>
        have hi10 : i = 10 := by omega
        subst hi10
        have hs13 : stepOne
            { ops := whirM2Blake3_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool ((11 : Int) == 11) :: encodeScriptNum 11 :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := whirM2Blake3_R_ops, ip := 14, codeSep := 0,
              stack := encodeScriptNum 11 :: initStack, altStack := [],
              controlStack := [], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; simp [executionIsActive, encodeBool, toBool, toBoolBytes]
        have h101 : Int.ofNat (10 + 1) = 11 := rfl
        change (runLoop f9 (stepOne _ .opUntil)).error = none at hok
        rw [show (Int.ofNat (10 + 1) == 11) = ((11 : Int) == 11) from rfl, h101] at hok
        rw [hs13] at hok
        refine ⟨fun k hk1 hk2 => ?_, f9, hok⟩
        have hk10 : k = 10 := by omega
        subst hk10; exact hEqI
      | succ m' =>
        have hne11 : (Int.ofNat (i + 1) == 11) = false := by simp; omega
        have hs13 : stepOne
            { ops := whirM2Blake3_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 11) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil =
            { ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0,
              stack := encodeScriptNum (Int.ofNat (i + 1)) :: initStack, altStack := [],
              controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } := by
          unfold stepOne; rw [hne11]; simp [executionIsActive, encodeBool, toBool, toBoolBytes]; rfl
        have hok' : (runLoop f9 (stepOne
            { ops := whirM2Blake3_R_ops, ip := 13, codeSep := 0,
              stack := encodeBool (Int.ofNat (i + 1) == 11) :: encodeScriptNum (Int.ofNat (i + 1)) :: initStack,
              altStack := [], controlStack := [.loop 4 false], fnTable := [], tx := tx,
              inputIndex := inputIdx, cfg := cfg, error := none } .opUntil)).error = none := hok
        rw [hs13] at hok'
        obtain ⟨hTail, fEnd, hEnd⟩ := ih (i + 1) f9 (by omega) (by omega) hok'
        refine ⟨fun k hk1 hk2 => ?_, fEnd, hEnd⟩
        by_cases hki : k = i
        · subst hki; exact hEqI
        · exact hTail k (by omega) hk2

/-- **100% Shipped `whir-m2-blake3/code/R.hex` 11-Input Covenant Pinning & Code-Hash Authentication Theorem:** -/
theorem whirM2Blake3_R_e2e_pinning (tx : Tx) (cfg : VmConfig) (fuel : Nat)
    (hcfg : OkCfg cfg)
    (hpos : 0 < tx.inputs.size)
    (hlock0 : ∀ h0 : 0 < tx.sourceOutputs.size, (tx.sourceOutputs[0]'h0).lockingBytecode = whirM2Blake3_R)
    (hacc : AcceptsTx tx cfg fuel) :
    WhirM2Blake3CrossInputBinding tx whirM2Blake3_R whirM2Blake3_blob1Hash := by
  obtain ⟨hEqSz, hAllAcc⟩ := hacc
  have hSrcPos : 0 < tx.sourceOutputs.size := by omega
  have h0acc := hAllAcc 0 hpos
  unfold InputAccepts evalInput at h0acc
  have hIn0 : tx.inputs[0]? = some (tx.inputs[0]'hpos) := Array.getElem?_eq_getElem hpos
  have hSrc0 : tx.sourceOutputs[0]? = some (tx.sourceOutputs[0]'hSrcPos) := Array.getElem?_eq_getElem hSrcPos
  have hR0 : (tx.sourceOutputs[0]'hSrcPos).lockingBytecode = whirM2Blake3_R := hlock0 hSrcPos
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
        have hNotP2sh : isP2SH32 whirM2Blake3_R = none := by decide
        simp only [hNotP2sh, evalScript, whirM2Blake3_decode_R] at h0acc
        have hok : (evalOps whirM2Blake3_R_ops sk tx 0 cfg fuel).error = none := by
          cases hle : (evalOps whirM2Blake3_R_ops sk tx 0 cfg fuel).error with
          | none => rfl
          | some e => rw [hle] at h0acc; simp [hle] at h0acc
        unfold evalOps at hok
        by_cases hN11 : tx.inputs.size = 11
        · have hSrc11 : tx.sourceOutputs.size = 11 := by omega
          have hfit11 : FitsNum 11 := fitsNum_small 11 (by decide)
          obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < whirM2Blake3_R_ops.size)
          rw [h1] at hok; clear h1
          have hs0 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := whirM2Blake3_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 11 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN11]; rfl
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hs0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirM2Blake3_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 1, codeSep := 0, stack := encodeScriptNum 11 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 11) =
              { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 11 :: encodeScriptNum 11 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 11))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < whirM2Blake3_R_ops.size)
          rw [h3] at hok; clear h3
          have hs2 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 11 :: encodeScriptNum 11 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opNumEqualVerify =
              { ops := whirM2Blake3_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                       decodeNum_okCfg_encode hcfg hfit11, beq_self_eq_true]
          change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
          rw [hs2] at hok
          obtain ⟨f4, _, h4⟩ := runLoop_step_of_ok hok rfl (by decide : 3 < whirM2Blake3_R_ops.size)
          rw [h4] at hok; clear h4
          have hs3 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 3, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.push .op0 ByteArray.empty) =
              { ops := whirM2Blake3_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive
            simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                       show cfg.requireMinimalEncoding = true from hcfg.1]
            have h0eq : ByteArray.empty = encodeScriptNum 0 := rfl
            rw [h0eq]
            exact pushChecked_okCfg hcfg (by decide) _
          change (runLoop f4 (stepOne _ (.push .op0 ByteArray.empty))).error = none at hok
          rw [hs3] at hok
          obtain ⟨f5, _, h5⟩ := runLoop_step_of_ok hok rfl (by decide : 4 < whirM2Blake3_R_ops.size)
          rw [h5] at hok; clear h5
          have hs4 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 4, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opBegin =
              { ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0, stack := encodeScriptNum 0 :: sk, altStack := [],
                controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne; simp [executionIsActive]
          change (runLoop f5 (stepOne _ .opBegin)).error = none at hok
          rw [hs4] at hok
          obtain ⟨hAllPin, f14, hok14⟩ :=
            whirM2Blake3_R_loop_extract tx 0 cfg hcfg sk 0 (by decide) hSrc11 f5 hok
          -- ip 14: DROP
          obtain ⟨f15, _, h15⟩ := runLoop_step_of_ok hok14 rfl (by decide : 14 < whirM2Blake3_R_ops.size)
          rw [h15] at hok14; clear h15
          have hs14 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 14, codeSep := 0, stack := encodeScriptNum 11 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opDrop =
              { ops := whirM2Blake3_R_ops, ip := 15, codeSep := 0, stack := sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f15 (stepOne _ .opDrop)).error = none at hok14
          rw [hs14] at hok14
          -- ip 15: OP_1
          obtain ⟨f16, _, h16⟩ := runLoop_step_of_ok hok14 rfl (by decide : 15 < whirM2Blake3_R_ops.size)
          rw [h16] at hok14; clear h16
          have hs15 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 15, codeSep := 0, stack := sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 1) =
              { ops := whirM2Blake3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f16 (stepOne _ (.opSmallInt 1))).error = none at hok14
          rw [hs15] at hok14
          -- ip 16: OP_INPUTBYTECODE
          obtain ⟨f17, _, h17⟩ := runLoop_step_of_ok hok14 rfl (by decide : 16 < whirM2Blake3_R_ops.size)
          rw [h17] at hok14; clear h17
          have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
          let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
          have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
          have hnotNeg1 : ¬ ((1 : Int) < 0) := by decide
          have htoNat1 : (1 : Int).toNat = 1 := rfl
          change (runLoop f17 (stepOne _ .opInputBytecode)).error = none at hok14
          cases hchkU1 : checkItemLen cfg u1 with
          | some errU1 =>
            have hs16 : stepOne
                { ops := whirM2Blake3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opInputBytecode =
                fail { ops := whirM2Blake3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } errU1 := by
              unfold stepOne stepActive
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg hfit1
              simp [executionIsActive, hd1, hIn1, pushChecked, hchkU1, u1]
            rw [hs16, runLoop_error f17 _ errU1 rfl] at hok14; simp [fail] at hok14
          | none =>
            have hs16 : stepOne
                { ops := whirM2Blake3_R_ops, ip := 16, codeSep := 0, stack := encodeScriptNum 1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opInputBytecode =
                { ops := whirM2Blake3_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive
              have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg hfit1
              simp [executionIsActive, hd1, hIn1, pushChecked, hchkU1, u1]
            rw [hs16] at hok14
            -- ip 17: OP_3
            obtain ⟨f18, _, h18⟩ := runLoop_step_of_ok hok14 rfl (by decide : 17 < whirM2Blake3_R_ops.size)
            rw [h18] at hok14; clear h18
            have hs17 : stepOne
                { ops := whirM2Blake3_R_ops, ip := 17, codeSep := 0, stack := u1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                (.opSmallInt 3) =
                { ops := whirM2Blake3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
              unfold stepOne stepActive; simp [executionIsActive]
            change (runLoop f18 (stepOne _ (.opSmallInt 3))).error = none at hok14
            rw [hs17] at hok14
            -- ip 18: SPLIT at 3
            obtain ⟨f19, _, h19⟩ := runLoop_step_of_ok hok14 rfl (by decide : 18 < whirM2Blake3_R_ops.size)
            rw [h19] at hok14; clear h19
            have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
            have hnotNeg3 : ¬ ((3 : Int) < 0) := by decide
            have htoNat3 : (3 : Int).toNat = 3 := rfl
            change (runLoop f19 (stepOne _ .opSplit)).error = none at hok14
            by_cases hgt3 : 3 > u1.size
            · have hs18 : stepOne
                  { ops := whirM2Blake3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opSplit =
                  fail { ops := whirM2Blake3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                         altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                unfold stepOne stepActive
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg hfit3
                simp [executionIsActive, hd3, hgt3]
              rw [hs18, runLoop_error f19 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
            · have h3le : 3 ≤ u1.size := Nat.le_of_not_lt hgt3
              have hs18 : stepOne
                  { ops := whirM2Blake3_R_ops, ip := 18, codeSep := 0, stack := encodeScriptNum 3 :: u1 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opSplit =
                  { ops := whirM2Blake3_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                have hd3 : decodeNum cfg (encodeScriptNum 3) = .ok 3 := decodeNum_okCfg_encode hcfg hfit3
                simp [executionIsActive, hd3, hgt3]
              rw [hs18] at hok14
              -- ip 19: SWAP
              obtain ⟨f20, _, h20⟩ := runLoop_step_of_ok hok14 rfl (by decide : 19 < whirM2Blake3_R_ops.size)
              rw [h20] at hok14; clear h20
              have hs19 : stepOne
                  { ops := whirM2Blake3_R_ops, ip := 19, codeSep := 0,
                    stack := u1.extract 3 u1.size :: u1.extract 0 3 :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  .opSwap =
                  { ops := whirM2Blake3_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive; simp [executionIsActive]
              change (runLoop f20 (stepOne _ .opSwap)).error = none at hok14
              rw [hs19] at hok14
              -- ip 20: PUSH(3)[4d b7 24]
              obtain ⟨f21, _, h21⟩ := runLoop_step_of_ok hok14 rfl (by decide : 20 < whirM2Blake3_R_ops.size)
              rw [h21] at hok14; clear h21
              have hs20 : stepOne
                  { ops := whirM2Blake3_R_ops, ip := 20, codeSep := 0,
                    stack := u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 3) (ByteArray.mk #[0x4d, 0xb7, 0x24])) =
                  { ops := whirM2Blake3_R_ops, ip := 21, codeSep := 0,
                    stack := ByteArray.mk #[0x4d, 0xb7, 0x24] :: u1.extract 0 3 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1]
                exact pushChecked_okCfg hcfg (by decide) _
              change (runLoop f21 (stepOne _ (.push (.direct 3) (ByteArray.mk #[0x4d, 0xb7, 0x24])))).error = none at hok14
              rw [hs20] at hok14
              -- ip 21: EQUALVERIFY
              obtain ⟨hHdrEq, f22, _, h22⟩ := equalVerify_extract hok14 rfl rfl (by decide : 21 < whirM2Blake3_R_ops.size) rfl rfl
              rw [h22] at hok14; clear h22
              -- ip 22: PUSH(2)[b7 24] = 9399
              obtain ⟨f23, _, h23⟩ := runLoop_step_of_ok hok14 rfl (by decide : 22 < whirM2Blake3_R_ops.size)
              rw [h23] at hok14; clear h23
              have h9399eq : ByteArray.mk #[0xb7, 0x24] = encodeScriptNum 9399 :=
                (encodeScriptNum_of_pos_bytes 9399 [0xb7, 0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
              have hs22 : stepOne
                  { ops := whirM2Blake3_R_ops, ip := 22, codeSep := 0,
                    stack := u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                  (.push (.direct 2) (ByteArray.mk #[0xb7, 0x24])) =
                  { ops := whirM2Blake3_R_ops, ip := 23, codeSep := 0,
                    stack := encodeScriptNum 9399 :: u1.extract 3 u1.size :: sk,
                    altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                unfold stepOne stepActive
                simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                           show cfg.requireMinimalEncoding = true from hcfg.1, h9399eq]
                exact pushChecked_okCfg hcfg (by rw [← h9399eq]; decide) _
              change (runLoop f23 (stepOne _ (.push (.direct 2) (ByteArray.mk #[0xb7, 0x24])))).error = none at hok14
              rw [hs22] at hok14
              -- ip 23: SPLIT at 9399
              obtain ⟨f24, _, h24⟩ := runLoop_step_of_ok hok14 rfl (by decide : 23 < whirM2Blake3_R_ops.size)
              rw [h24] at hok14; clear h24
              let rem := u1.extract 3 u1.size
              have hfit9399 : FitsNum 9399 := fitsNum_small 9399 (by decide)
              have hnotNeg9399 : ¬ ((9399 : Int) < 0) := by decide
              have htoNat9399 : (9399 : Int).toNat = 9399 := rfl
              change (runLoop f24 (stepOne _ .opSplit)).error = none at hok14
              by_cases hgt9399 : 9399 > rem.size
              · have hs23 : stepOne
                    { ops := whirM2Blake3_R_ops, ip := 23, codeSep := 0,
                      stack := encodeScriptNum 9399 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    .opSplit =
                    fail { ops := whirM2Blake3_R_ops, ip := 23, codeSep := 0,
                           stack := encodeScriptNum 9399 :: rem :: sk,
                           altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .invalidSplitIndex := by
                  unfold stepOne stepActive
                  have hd9399 : decodeNum cfg (encodeScriptNum 9399) = .ok 9399 := decodeNum_okCfg_encode hcfg hfit9399
                  simp [executionIsActive, hd9399, hgt9399]
                rw [hs23, runLoop_error f24 _ .invalidSplitIndex rfl] at hok14; simp [fail] at hok14
              · have h9399le : 9399 ≤ rem.size := Nat.le_of_not_lt hgt9399
                have hs23 : stepOne
                    { ops := whirM2Blake3_R_ops, ip := 23, codeSep := 0,
                      stack := encodeScriptNum 9399 :: rem :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    .opSplit =
                    { ops := whirM2Blake3_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 9399 rem.size :: rem.extract 0 9399 :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  have hd9399 : decodeNum cfg (encodeScriptNum 9399) = .ok 9399 := decodeNum_okCfg_encode hcfg hfit9399
                  simp [executionIsActive, hd9399, hgt9399]
                rw [hs23] at hok14
                -- ip 24: DROP
                obtain ⟨f25, _, h25⟩ := runLoop_step_of_ok hok14 rfl (by decide : 24 < whirM2Blake3_R_ops.size)
                rw [h25] at hok14; clear h25
                let cb := rem.extract 0 9399
                have hs24 : stepOne
                    { ops := whirM2Blake3_R_ops, ip := 24, codeSep := 0,
                      stack := rem.extract 9399 rem.size :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    .opDrop =
                    { ops := whirM2Blake3_R_ops, ip := 25, codeSep := 0, stack := cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f25 (stepOne _ .opDrop)).error = none at hok14
                rw [hs24] at hok14
                -- ip 25: DUP
                obtain ⟨f26, _, h26⟩ := runLoop_step_of_ok hok14 rfl (by decide : 25 < whirM2Blake3_R_ops.size)
                rw [h26] at hok14; clear h26
                have hs25 : stepOne
                    { ops := whirM2Blake3_R_ops, ip := 25, codeSep := 0, stack := cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    .opDup =
                    { ops := whirM2Blake3_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f26 (stepOne _ .opDup)).error = none at hok14
                rw [hs25] at hok14
                -- ip 26: SHA256
                obtain ⟨f27, _, h27⟩ := runLoop_step_of_ok hok14 rfl (by decide : 26 < whirM2Blake3_R_ops.size)
                rw [h27] at hok14; clear h27
                have hs26 : stepOne
                    { ops := whirM2Blake3_R_ops, ip := 26, codeSep := 0, stack := cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    .opSha256 =
                    { ops := whirM2Blake3_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive; simp [executionIsActive]
                change (runLoop f27 (stepOne _ .opSha256)).error = none at hok14
                rw [hs26] at hok14
                -- ip 27: PUSH(32)[whirM2Blake3_blob1Hash]
                obtain ⟨f28, _, h28⟩ := runLoop_step_of_ok hok14 rfl (by decide : 27 < whirM2Blake3_R_ops.size)
                rw [h28] at hok14; clear h28
                have hs27 : stepOne
                    { ops := whirM2Blake3_R_ops, ip := 27, codeSep := 0, stack := Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                    (.push (.direct 32) whirM2Blake3_blob1Hash) =
                    { ops := whirM2Blake3_R_ops, ip := 28, codeSep := 0,
                      stack := whirM2Blake3_blob1Hash :: Sha256.sha256 cb :: cb :: sk,
                      altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
                  unfold stepOne stepActive
                  simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                             show cfg.requireMinimalEncoding = true from hcfg.1]
                  exact pushChecked_okCfg hcfg (by decide) _
                change (runLoop f28 (stepOne _ (.push (.direct 32) whirM2Blake3_blob1Hash))).error = none at hok14
                rw [hs27] at hok14
                obtain ⟨hHashEq, _, _, _⟩ := equalVerify_extract hok14 rfl rfl (by decide : 28 < whirM2Blake3_R_ops.size) rfl rfl
                have hremSz : rem.size = u1.size - 3 := by
                  change (u1.extract 3 u1.size).size = u1.size - 3
                  rw [ba_size_extract u1 3 u1.size h3le]; omega
                have hcbEq : u1.extract 3 9402 = cb := by
                  symm; exact ba_extract_extract u1 3 u1.size 0 9399 h3le (by omega)
                have hcbSz : cb.size = 9399 := by rw [ba_size_extract rem 0 9399 (by decide)]; omega
                have hu1_ge : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≥ 9402 := by
                  change u1.size ≥ 9402; omega
                exact ⟨hN11, hSrc11, fun k hk => hAllPin k (Nat.zero_le k) (by omega),
                       tx.inputs[1]'(by omega), cb, hIn1, hu1_ge, hHdrEq, hcbEq, hcbSz, hHashEq⟩
        · obtain ⟨f1, _, h1⟩ := runLoop_step_of_ok hok rfl (by decide : 0 < whirM2Blake3_R_ops.size)
          rw [h1] at hok; clear h1
          have hStep0 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              .opTxInputCount =
              { ops := whirM2Blake3_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (runLoop f1 (stepOne _ .opTxInputCount)).error = none at hok
          rw [hStep0] at hok
          obtain ⟨f2, _, h2⟩ := runLoop_step_of_ok hok rfl (by decide : 1 < whirM2Blake3_R_ops.size)
          rw [h2] at hok; clear h2
          have hs1 : stepOne
              { ops := whirM2Blake3_R_ops, ip := 1, codeSep := 0,
                stack := encodeScriptNum (Int.ofNat tx.inputs.size) :: sk, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
              (.opSmallInt 11) =
              { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } := by
            unfold stepOne stepActive; simp [executionIsActive]
          change (runLoop f2 (stepOne _ (.opSmallInt 11))).error = none at hok
          rw [hs1] at hok
          obtain ⟨f3, _, h3⟩ := runLoop_step_of_ok hok rfl (by decide : 2 < whirM2Blake3_R_ops.size)
          rw [h3] at hok; clear h3
          have hne11 : (Int.ofNat tx.inputs.size == 11) = false := by simp; omega
          have hd11 : decodeNum cfg (encodeScriptNum 11) = .ok 11 := decodeNum_okCfg_encode hcfg (fitsNum_small 11 (by decide))
          cases hdec : decodeNum cfg (encodeScriptNum (Int.ofNat tx.inputs.size)) with
          | error e =>
            have hs2 : stepOne
                { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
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
                { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                  stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                  altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none }
                .opNumEqualVerify =
                fail { ops := whirM2Blake3_R_ops, ip := 2, codeSep := 0,
                       stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat tx.inputs.size) :: sk,
                       altStack := [], controlStack := [], fnTable := [], tx := tx, inputIndex := 0, cfg := cfg, error := none } .failedVerify := by
              unfold stepOne stepActive
              simp only [executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdec, hd11, hne11]
            change (runLoop f3 (stepOne _ .opNumEqualVerify)).error = none at hok
            rw [hs2, runLoop_error f3 _ .failedVerify rfl] at hok; simp [fail] at hok

/-! ## Section 2: 100% Certified Shipped `blob1.hex` 132-Function Installer & 11-Input Dispatch -/

private theorem m2_define_triple_spec (st : VmState) (pk1 pk2 : PushKind) (bodyBytes idBytes : ByteArray)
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

private def m2CheckDefTripleOps (o0 o1 o2 : Opcode) (idBytes bodyBytes : ByteArray) : Bool :=
  match o0, o1, o2 with
  | .push pk1 b, .push pk2 id, .opDefine =>
    (b == bodyBytes) && (id == idBytes) && isMinimalPush pk1 b && isMinimalPush pk2 id && decide (b.size ≤ 10000) && decide (id.size ≤ 7)
  | .push pk1 b, .opSmallInt n, .opDefine =>
    (b == bodyBytes) && decide (1 ≤ n ∧ n ≤ 16) && (ByteArray.mk #[UInt8.ofNat n] == idBytes) && isMinimalPush pk1 b && decide (b.size ≤ 10000) && decide (idBytes.size ≤ 7)
  | _, _, _ => false

private def m2CheckDefTriple (ops : Array Opcode) (ip : Nat) (idBytes bodyBytes : ByteArray) : Bool :=
  match ops[ip]?, ops[ip + 1]?, ops[ip + 2]? with
  | some o0, some o1, some o2 => m2CheckDefTripleOps o0 o1 o2 idBytes bodyBytes
  | _, _, _ => false

private def m2CheckDefPairs (ops : Array Opcode) (ip : Nat) : List (ByteArray × ByteArray) → Bool
  | [] => true
  | (idB, bodyB) :: rest => m2CheckDefTriple ops ip idB bodyB && m2CheckDefPairs ops (ip + 3) rest

private def m2IdsDistinct : List ByteArray → Bool
  | [] => true
  | k :: ks => !(ks.any (fun x => x == k)) && m2IdsDistinct ks

private theorem m2_encodeScriptNum_small_1_16 (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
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

private theorem m2_runsTo_installDefPairs (ops : Array Opcode) (pairs : List (ByteArray × ByteArray))
    (ip : Nat) (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = ops) (hipEq : st.ip = ip)
    (hchk : m2CheckDefPairs ops ip pairs = true)
    (hdist : m2IdsDistinct (pairs.map Prod.fst) = true)
    (hdisj : ∀ id ∈ pairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo (3 * pairs.length) st
      { st with fnTable := pairs.reverse ++ st.fnTable, ip := ip + 3 * pairs.length } := by
  induction pairs generalizing ip st with
  | nil => subst hipEq; simpa using runsTo_refl st
  | cons hd tl ih =>
    rcases hd with ⟨idB, bodyB⟩
    simp only [m2CheckDefPairs, Bool.and_eq_true] at hchk
    obtain ⟨htriple, hrestChk⟩ := hchk
    simp only [List.map_cons, m2IdsDistinct, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    obtain ⟨hnotInTl, htlDist⟩ := hdist
    have hfreshId : fnLookup st.fnTable idB = none := hdisj idB (List.mem_cons_self ..)
    have hstep3 : RunsTo 3 st { st with fnTable := (idB, bodyB) :: st.fnTable, ip := ip + 3 } := by
      unfold m2CheckDefTriple m2CheckDefTripleOps at htriple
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
                  have hr := m2_define_triple_spec st pk1 pk2 b id he hcfg hact (by rw [hops, hipEq]; omega) hop0 hop1 hop2 hmin1 hmin2 hbSz hiSz hfreshId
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
                  rw [m2_encodeScriptNum_small_1_16 n hn1 hn16, hidEq] at h2s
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

private def m2Blob1Keys : List ByteArray := whirM2Blake3_defPairs.map Prod.fst

set_option maxRecDepth 80000 in
private theorem m2Blob1_ids_distinct : m2IdsDistinct m2Blob1Keys = true := by decide

set_option maxRecDepth 40000 in
private theorem m2Blob1_no_neg1 : m2Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = false := by decide

private def m2CheckDefPairsList : List Opcode → List (ByteArray × ByteArray) → Bool
  | _, [] => true
  | o0 :: o1 :: o2 :: rest, (idB, bodyB) :: ps =>
    m2CheckDefTripleOps o0 o1 o2 idB bodyB && m2CheckDefPairsList rest ps
  | _, _ :: _ => false

private theorem m2CheckDefPairs_of_list (ops : Array Opcode) :
    ∀ (ip : Nat) (ps : List (ByteArray × ByteArray)),
      m2CheckDefPairsList (ops.toList.drop ip) ps = true →
      m2CheckDefPairs ops ip ps = true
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
          simp only [m2CheckDefPairsList, Bool.and_eq_true] at h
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
          unfold m2CheckDefPairs
          rw [Bool.and_eq_true]
          refine ⟨?_, m2CheckDefPairs_of_list ops (ip + 3) ps (by rw [hdrop3]; exact h.2)⟩
          unfold m2CheckDefTriple
          rw [ho0, ho1, ho2]; exact h.1

private def m2Blob1OpsList : List Opcode := [
  .push (.direct 12) m2FnBody_0, .push (.direct 1) (ByteArray.mk #[0x52]), .opDefine,
  .push (.direct 12) m2FnBody_1, .push (.direct 1) (ByteArray.mk #[0x53]), .opDefine,
  .push (.direct 6) m2FnBody_2, .push (.direct 1) (ByteArray.mk #[0x25]), .opDefine,
  .push (.direct 7) m2FnBody_3, .push (.direct 1) (ByteArray.mk #[0x26]), .opDefine,
  .push (.direct 12) m2FnBody_4, .push (.direct 1) (ByteArray.mk #[0x54]), .opDefine,
  .push (.direct 6) m2FnBody_5, .push (.direct 1) (ByteArray.mk #[0x27]), .opDefine,
  .push (.direct 5) m2FnBody_6, .push (.direct 1) (ByteArray.mk #[0x29]), .opDefine,
  .push (.direct 6) m2FnBody_7, .push (.direct 1) (ByteArray.mk #[0x2b]), .opDefine,
  .push (.direct 5) m2FnBody_8, .push (.direct 1) (ByteArray.mk #[0x31]), .opDefine,
  .push (.direct 13) m2FnBody_9, .push (.direct 1) (ByteArray.mk #[0x55]), .opDefine,
  .push (.direct 7) m2FnBody_10, .push (.direct 1) (ByteArray.mk #[0x44]), .opDefine,
  .push (.direct 14) m2FnBody_11, .push (.direct 1) (ByteArray.mk #[0x56]), .opDefine,
  .push (.direct 14) m2FnBody_12, .push (.direct 1) (ByteArray.mk #[0x57]), .opDefine,
  .push (.direct 14) m2FnBody_13, .push (.direct 1) (ByteArray.mk #[0x58]), .opDefine,
  .push (.direct 14) m2FnBody_14, .push (.direct 1) (ByteArray.mk #[0x59]), .opDefine,
  .push (.direct 14) m2FnBody_15, .push (.direct 1) (ByteArray.mk #[0x5a]), .opDefine,
  .push (.direct 14) m2FnBody_16, .push (.direct 1) (ByteArray.mk #[0x5b]), .opDefine,
  .push (.direct 9) m2FnBody_17, .push (.direct 1) (ByteArray.mk #[0x45]), .opDefine,
  .push (.direct 9) m2FnBody_18, .push (.direct 1) (ByteArray.mk #[0x46]), .opDefine,
  .push (.direct 17) m2FnBody_19, .push (.direct 1) (ByteArray.mk #[0x5c]), .opDefine,
  .push (.direct 15) m2FnBody_20, .push (.direct 1) (ByteArray.mk #[0x5d]), .opDefine,
  .push (.direct 7) m2FnBody_21, .push (.direct 1) (ByteArray.mk #[0x32]), .opDefine,
  .push (.direct 15) m2FnBody_22, .push (.direct 1) (ByteArray.mk #[0x5e]), .opDefine,
  .push (.direct 14) m2FnBody_23, .push (.direct 1) (ByteArray.mk #[0x5f]), .opDefine,
  .push (.direct 18) m2FnBody_24, .push (.direct 1) (ByteArray.mk #[0x60]), .opDefine,
  .push (.direct 17) m2FnBody_25, .push (.direct 1) (ByteArray.mk #[0x61]), .opDefine,
  .push (.direct 6) m2FnBody_26, .push (.direct 1) (ByteArray.mk #[0x19]), .opDefine,
  .push (.direct 16) m2FnBody_27, .push (.direct 1) (ByteArray.mk #[0x62]), .opDefine,
  .push (.direct 11) m2FnBody_28, .push (.direct 1) (ByteArray.mk #[0x47]), .opDefine,
  .push (.direct 11) m2FnBody_29, .push (.direct 1) (ByteArray.mk #[0x48]), .opDefine,
  .push (.direct 11) m2FnBody_30, .push (.direct 1) (ByteArray.mk #[0x49]), .opDefine,
  .push (.direct 7) m2FnBody_31, .push (.direct 1) (ByteArray.mk #[0x1c]), .opDefine,
  .push (.direct 9) m2FnBody_32, .push (.direct 1) (ByteArray.mk #[0x34]), .opDefine,
  .push (.direct 22) m2FnBody_33, .push (.direct 1) (ByteArray.mk #[0x64]), .opDefine,
  .push (.direct 14) m2FnBody_34, .push (.direct 1) (ByteArray.mk #[0x4a]), .opDefine,
  .push (.direct 8) m2FnBody_35, .push (.direct 1) (ByteArray.mk #[0x1d]), .opDefine,
  .push (.direct 8) m2FnBody_36, .push (.direct 1) (ByteArray.mk #[0x1e]), .opDefine,
  .push (.direct 7) m2FnBody_37, .push (.direct 1) (ByteArray.mk #[0x1f]), .opDefine,
  .push (.direct 20) m2FnBody_38, .push (.direct 1) (ByteArray.mk #[0x65]), .opDefine,
  .push (.direct 7) m2FnBody_39, .push (.direct 1) (ByteArray.mk #[0x20]), .opDefine,
  .push (.direct 24) m2FnBody_40, .push (.direct 1) (ByteArray.mk #[0x66]), .opDefine,
  .push (.direct 23) m2FnBody_41, .push (.direct 1) (ByteArray.mk #[0x67]), .opDefine,
  .push (.direct 11) m2FnBody_42, .push (.direct 1) (ByteArray.mk #[0x4b]), .opDefine,
  .push (.direct 12) m2FnBody_43, .push (.direct 1) (ByteArray.mk #[0x35]), .opDefine,
  .push (.direct 6) m2FnBody_44, .opSmallInt 16, .opDefine,
  .push (.direct 4) m2FnBody_45, .opSmallInt 12, .opDefine,
  .push (.direct 15) m2FnBody_46, .push (.direct 1) (ByteArray.mk #[0x4c]), .opDefine,
  .push (.direct 17) m2FnBody_47, .push (.direct 1) (ByteArray.mk #[0x4d]), .opDefine,
  .push (.direct 4) m2FnBody_48, .push (.direct 1) (ByteArray.mk #[0x11]), .opDefine,
  .push (.direct 30) m2FnBody_49, .push (.direct 1) (ByteArray.mk #[0x68]), .opDefine,
  .push (.direct 17) m2FnBody_50, .push (.direct 1) (ByteArray.mk #[0x69]), .opDefine,
  .push (.direct 30) m2FnBody_51, .push (.direct 1) (ByteArray.mk #[0x6a]), .opDefine,
  .push (.direct 35) m2FnBody_52, .push (.direct 1) (ByteArray.mk #[0x6b]), .opDefine,
  .push (.direct 26) m2FnBody_53, .push (.direct 1) (ByteArray.mk #[0x6c]), .opDefine,
  .push (.direct 4) m2FnBody_54, .push (.direct 1) (ByteArray.mk #[0x21]), .opDefine,
  .push (.direct 14) m2FnBody_55, .push (.direct 1) (ByteArray.mk #[0x36]), .opDefine,
  .push (.direct 4) m2FnBody_56, .push (.direct 1) (ByteArray.mk #[0x12]), .opDefine,
  .push (.direct 10) m2FnBody_57, .push (.direct 1) (ByteArray.mk #[0x17]), .opDefine,
  .push (.direct 4) m2FnBody_58, .opSmallInt 8, .opDefine,
  .push (.direct 4) m2FnBody_59, .opSmallInt 2, .opDefine,
  .push (.direct 7) m2FnBody_60, .opSmallInt 13, .opDefine,
  .push (.direct 21) m2FnBody_61, .push (.direct 1) (ByteArray.mk #[0x22]), .opDefine,
  .push (.direct 43) m2FnBody_62, .push (.direct 1) (ByteArray.mk #[0x6d]), .opDefine,
  .push (.direct 6) m2FnBody_63, .opSmallInt 4, .opDefine,
  .push (.direct 17) m2FnBody_64, .push (.direct 1) (ByteArray.mk #[0x4e]), .opDefine,
  .push (.direct 6) m2FnBody_65, .push (.direct 1) (ByteArray.mk #[0x1a]), .opDefine,
  .push (.direct 35) m2FnBody_66, .push (.direct 1) (ByteArray.mk #[0x37]), .opDefine,
  .push (.direct 10) m2FnBody_67, .opSmallInt 11, .opDefine,
  .push (.direct 13) m2FnBody_68, .push (.direct 1) (ByteArray.mk #[0x4f]), .opDefine,
  .push (.direct 12) m2FnBody_69, .push (.direct 1) (ByteArray.mk #[0x13]), .opDefine,
  .push (.direct 22) m2FnBody_70, .push (.direct 1) (ByteArray.mk #[0x38]), .opDefine,
  .push (.direct 15) m2FnBody_71, .push (.direct 1) (ByteArray.mk #[0x23]), .opDefine,
  .push (.direct 14) m2FnBody_72, .opSmallInt 9, .opDefine,
  .push (.direct 37) m2FnBody_73, .opSmallInt 3, .opDefine,
  .push (.direct 70) m2FnBody_74, .push (.direct 1) (ByteArray.mk #[0x39]), .opDefine,
  .push (.direct 26) m2FnBody_75, .push (.direct 1) (ByteArray.mk #[0x85]), .opDefine,
  .push (.direct 43) m2FnBody_76, .opSmallInt 7, .opDefine,
  .push .pushData1 m2FnBody_77, .push (.direct 1) (ByteArray.mk #[0x50]), .opDefine,
  .push (.direct 42) m2FnBody_78, .push (.direct 1) (ByteArray.mk #[0x6e]), .opDefine,
  .push (.direct 17) m2FnBody_79, .push (.direct 1) (ByteArray.mk #[0x86]), .opDefine,
  .push (.direct 36) m2FnBody_80, .opSmallInt 1, .opDefine,
  .push (.direct 20) m2FnBody_81, .opSmallInt 5, .opDefine,
  .push (.direct 43) m2FnBody_82, .push (.direct 1) (ByteArray.mk #[0x6f]), .opDefine,
  .push .pushData1 m2FnBody_83, .push (.direct 1) (ByteArray.mk #[0x70]), .opDefine,
  .push (.direct 7) m2FnBody_84, .opSmallInt 14, .opDefine,
  .push (.direct 52) m2FnBody_85, .opSmallInt 10, .opDefine,
  .push (.direct 15) m2FnBody_86, .push (.direct 1) (ByteArray.mk #[0x51]), .opDefine,
  .push .pushData2 m2FnBody_87, .push (.direct 1) (ByteArray.mk #[0x74]), .opDefine,
  .push (.direct 55) m2FnBody_88, .push (.direct 1) (ByteArray.mk #[0x1b]), .opDefine,
  .push .pushData1 m2FnBody_89, .push .op0 ByteArray.empty, .opDefine,
  .push .pushData1 m2FnBody_90, .push (.direct 1) (ByteArray.mk #[0x14]), .opDefine,
  .push (.direct 57) m2FnBody_91, .push (.direct 1) (ByteArray.mk #[0x15]), .opDefine,
  .push (.direct 57) m2FnBody_92, .push (.direct 1) (ByteArray.mk #[0x2a]), .opDefine,
  .push .pushData1 m2FnBody_93, .push (.direct 1) (ByteArray.mk #[0x75]), .opDefine,
  .push (.direct 44) m2FnBody_94, .push (.direct 1) (ByteArray.mk #[0x16]), .opDefine,
  .push .pushData1 m2FnBody_95, .push (.direct 1) (ByteArray.mk #[0x76]), .opDefine,
  .push (.direct 49) m2FnBody_96, .opSmallInt 6, .opDefine,
  .push .pushData2 m2FnBody_97, .push (.direct 1) (ByteArray.mk #[0x77]), .opDefine,
  .push .pushData2 m2FnBody_98, .push (.direct 1) (ByteArray.mk #[0x78]), .opDefine,
  .push .pushData1 m2FnBody_99, .push (.direct 1) (ByteArray.mk #[0x79]), .opDefine,
  .push .pushData1 m2FnBody_100, .push (.direct 1) (ByteArray.mk #[0x7a]), .opDefine,
  .push (.direct 64) m2FnBody_101, .push (.direct 1) (ByteArray.mk #[0x7b]), .opDefine,
  .push .pushData2 m2FnBody_102, .push (.direct 1) (ByteArray.mk #[0x7c]), .opDefine,
  .push .pushData1 m2FnBody_103, .push (.direct 1) (ByteArray.mk #[0x7d]), .opDefine,
  .push (.direct 13) m2FnBody_104, .opSmallInt 15, .opDefine,
  .push (.direct 42) m2FnBody_105, .push (.direct 1) (ByteArray.mk #[0x24]), .opDefine,
  .push (.direct 24) m2FnBody_106, .push (.direct 1) (ByteArray.mk #[0x33]), .opDefine,
  .push (.direct 10) m2FnBody_107, .push (.direct 1) (ByteArray.mk #[0x2d]), .opDefine,
  .push (.direct 4) m2FnBody_108, .push (.direct 1) (ByteArray.mk #[0x2e]), .opDefine,
  .push (.direct 9) m2FnBody_109, .push (.direct 1) (ByteArray.mk #[0x2f]), .opDefine,
  .push (.direct 46) m2FnBody_110, .push (.direct 1) (ByteArray.mk #[0x18]), .opDefine,
  .push (.direct 9) m2FnBody_111, .push (.direct 1) (ByteArray.mk #[0x3a]), .opDefine,
  .push (.direct 34) m2FnBody_112, .push (.direct 1) (ByteArray.mk #[0x71]), .opDefine,
  .push (.direct 36) m2FnBody_113, .push (.direct 1) (ByteArray.mk #[0x28]), .opDefine,
  .push (.direct 38) m2FnBody_114, .push (.direct 1) (ByteArray.mk #[0x2c]), .opDefine,
  .push (.direct 69) m2FnBody_115, .push (.direct 1) (ByteArray.mk #[0x30]), .opDefine,
  .push (.direct 30) m2FnBody_116, .push (.direct 1) (ByteArray.mk #[0x72]), .opDefine,
  .push .pushData1 m2FnBody_117, .push (.direct 1) (ByteArray.mk #[0x73]), .opDefine,
  .push .pushData1 m2FnBody_118, .push (.direct 1) (ByteArray.mk #[0x7e]), .opDefine,
  .push .pushData1 m2FnBody_119, .push (.direct 1) (ByteArray.mk #[0x3b]), .opDefine,
  .push .pushData1 m2FnBody_120, .push (.direct 1) (ByteArray.mk #[0x7f]), .opDefine,
  .push (.direct 26) m2FnBody_121, .push (.direct 1) (ByteArray.mk #[0x40]), .opDefine,
  .push .pushData1 m2FnBody_122, .push (.direct 1) (ByteArray.mk #[0x82]), .opDefine,
  .push .pushData2 m2FnBody_123, .push (.direct 1) (ByteArray.mk #[0x83]), .opDefine,
  .push .pushData1 m2FnBody_124, .push (.direct 1) (ByteArray.mk #[0x84]), .opDefine,
  .push .pushData2 m2FnBody_125, .push (.direct 1) (ByteArray.mk #[0x3c]), .opDefine,
  .push .pushData1 m2FnBody_126, .push (.direct 1) (ByteArray.mk #[0x3d]), .opDefine,
  .push (.direct 51) m2FnBody_127, .push (.direct 1) (ByteArray.mk #[0x3e]), .opDefine,
  .push .pushData1 m2FnBody_128, .push (.direct 1) (ByteArray.mk #[0x3f]), .opDefine,
  .push .pushData1 m2FnBody_129, .push (.direct 1) (ByteArray.mk #[0x41]), .opDefine,
  .push .pushData1 m2FnBody_130, .push (.direct 1) (ByteArray.mk #[0x42]), .opDefine,
  .push .pushData2 m2FnBody_131, .push (.direct 1) (ByteArray.mk #[0x43]), .opDefine,
  .opInputIndex, .opDup, .opSmallInt 4, .opLessThan, .opIf, .push (.direct 1) (ByteArray.mk #[0x3c]), .opAdd, .opElse, .opDup, .opSmallInt 7, .opLessThan, .opIf, .opDrop, .push (.direct 1) (ByteArray.mk #[0x41]), .opElse, .opSmallInt 9, .opLessThan, .opIf, .push (.direct 1) (ByteArray.mk #[0x42]), .opElse, .push (.direct 1) (ByteArray.mk #[0x43]), .opEndIf, .opEndIf, .opEndIf, .opInvoke
]

set_option maxRecDepth 80000 in
private theorem m2_blob1_ops_toList_eq : whirM2Blake3_blob1_ops.toList = m2Blob1OpsList := by
  unfold whirM2Blake3_blob1_ops
  rw [List.toList_toArray]
  rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 160000 in
private theorem m2Blob1_checkDefPairs : m2CheckDefPairs whirM2Blake3_blob1_ops 0 whirM2Blake3_defPairs = true := by
  apply m2CheckDefPairs_of_list
  have hrev : whirM2Blake3_defPairs = [(m2FnId_0, m2FnBody_0), (m2FnId_1, m2FnBody_1), (m2FnId_2, m2FnBody_2), (m2FnId_3, m2FnBody_3), (m2FnId_4, m2FnBody_4), (m2FnId_5, m2FnBody_5), (m2FnId_6, m2FnBody_6), (m2FnId_7, m2FnBody_7), (m2FnId_8, m2FnBody_8), (m2FnId_9, m2FnBody_9), (m2FnId_10, m2FnBody_10), (m2FnId_11, m2FnBody_11), (m2FnId_12, m2FnBody_12), (m2FnId_13, m2FnBody_13), (m2FnId_14, m2FnBody_14), (m2FnId_15, m2FnBody_15), (m2FnId_16, m2FnBody_16), (m2FnId_17, m2FnBody_17), (m2FnId_18, m2FnBody_18), (m2FnId_19, m2FnBody_19), (m2FnId_20, m2FnBody_20), (m2FnId_21, m2FnBody_21), (m2FnId_22, m2FnBody_22), (m2FnId_23, m2FnBody_23), (m2FnId_24, m2FnBody_24), (m2FnId_25, m2FnBody_25), (m2FnId_26, m2FnBody_26), (m2FnId_27, m2FnBody_27), (m2FnId_28, m2FnBody_28), (m2FnId_29, m2FnBody_29), (m2FnId_30, m2FnBody_30), (m2FnId_31, m2FnBody_31), (m2FnId_32, m2FnBody_32), (m2FnId_33, m2FnBody_33), (m2FnId_34, m2FnBody_34), (m2FnId_35, m2FnBody_35), (m2FnId_36, m2FnBody_36), (m2FnId_37, m2FnBody_37), (m2FnId_38, m2FnBody_38), (m2FnId_39, m2FnBody_39), (m2FnId_40, m2FnBody_40), (m2FnId_41, m2FnBody_41), (m2FnId_42, m2FnBody_42), (m2FnId_43, m2FnBody_43), (m2FnId_44, m2FnBody_44), (m2FnId_45, m2FnBody_45), (m2FnId_46, m2FnBody_46), (m2FnId_47, m2FnBody_47), (m2FnId_48, m2FnBody_48), (m2FnId_49, m2FnBody_49), (m2FnId_50, m2FnBody_50), (m2FnId_51, m2FnBody_51), (m2FnId_52, m2FnBody_52), (m2FnId_53, m2FnBody_53), (m2FnId_54, m2FnBody_54), (m2FnId_55, m2FnBody_55), (m2FnId_56, m2FnBody_56), (m2FnId_57, m2FnBody_57), (m2FnId_58, m2FnBody_58), (m2FnId_59, m2FnBody_59), (m2FnId_60, m2FnBody_60), (m2FnId_61, m2FnBody_61), (m2FnId_62, m2FnBody_62), (m2FnId_63, m2FnBody_63), (m2FnId_64, m2FnBody_64), (m2FnId_65, m2FnBody_65), (m2FnId_66, m2FnBody_66), (m2FnId_67, m2FnBody_67), (m2FnId_68, m2FnBody_68), (m2FnId_69, m2FnBody_69), (m2FnId_70, m2FnBody_70), (m2FnId_71, m2FnBody_71), (m2FnId_72, m2FnBody_72), (m2FnId_73, m2FnBody_73), (m2FnId_74, m2FnBody_74), (m2FnId_75, m2FnBody_75), (m2FnId_76, m2FnBody_76), (m2FnId_77, m2FnBody_77), (m2FnId_78, m2FnBody_78), (m2FnId_79, m2FnBody_79), (m2FnId_80, m2FnBody_80), (m2FnId_81, m2FnBody_81), (m2FnId_82, m2FnBody_82), (m2FnId_83, m2FnBody_83), (m2FnId_84, m2FnBody_84), (m2FnId_85, m2FnBody_85), (m2FnId_86, m2FnBody_86), (m2FnId_87, m2FnBody_87), (m2FnId_88, m2FnBody_88), (m2FnId_89, m2FnBody_89), (m2FnId_90, m2FnBody_90), (m2FnId_91, m2FnBody_91), (m2FnId_92, m2FnBody_92), (m2FnId_93, m2FnBody_93), (m2FnId_94, m2FnBody_94), (m2FnId_95, m2FnBody_95), (m2FnId_96, m2FnBody_96), (m2FnId_97, m2FnBody_97), (m2FnId_98, m2FnBody_98), (m2FnId_99, m2FnBody_99), (m2FnId_100, m2FnBody_100), (m2FnId_101, m2FnBody_101), (m2FnId_102, m2FnBody_102), (m2FnId_103, m2FnBody_103), (m2FnId_104, m2FnBody_104), (m2FnId_105, m2FnBody_105), (m2FnId_106, m2FnBody_106), (m2FnId_107, m2FnBody_107), (m2FnId_108, m2FnBody_108), (m2FnId_109, m2FnBody_109), (m2FnId_110, m2FnBody_110), (m2FnId_111, m2FnBody_111), (m2FnId_112, m2FnBody_112), (m2FnId_113, m2FnBody_113), (m2FnId_114, m2FnBody_114), (m2FnId_115, m2FnBody_115), (m2FnId_116, m2FnBody_116), (m2FnId_117, m2FnBody_117), (m2FnId_118, m2FnBody_118), (m2FnId_119, m2FnBody_119), (m2FnId_120, m2FnBody_120), (m2FnId_121, m2FnBody_121), (m2FnId_122, m2FnBody_122), (m2FnId_123, m2FnBody_123), (m2FnId_124, m2FnBody_124), (m2FnId_125, m2FnBody_125), (m2FnId_126, m2FnBody_126), (m2FnId_127, m2FnBody_127), (m2FnId_128, m2FnBody_128), (m2FnId_129, m2FnBody_129), (m2FnId_130, m2FnBody_130), (m2FnId_131, m2FnBody_131)] := rfl
  rw [m2_blob1_ops_toList_eq, hrev]
  unfold m2Blob1OpsList
  simp only [List.drop_zero, m2CheckDefPairsList, m2CheckDefTripleOps,
             beq_self_eq_true, Bool.true_and, Bool.and_true, isMinimalPush, ByteArray.size,
             m2FnBody_0_size, m2FnBody_1_size, m2FnBody_2_size, m2FnBody_3_size, m2FnBody_4_size, m2FnBody_5_size, m2FnBody_6_size, m2FnBody_7_size, m2FnBody_8_size, m2FnBody_9_size, m2FnBody_10_size, m2FnBody_11_size, m2FnBody_12_size, m2FnBody_13_size, m2FnBody_14_size, m2FnBody_15_size, m2FnBody_16_size, m2FnBody_17_size, m2FnBody_18_size, m2FnBody_19_size, m2FnBody_20_size, m2FnBody_21_size, m2FnBody_22_size, m2FnBody_23_size, m2FnBody_24_size, m2FnBody_25_size, m2FnBody_26_size, m2FnBody_27_size, m2FnBody_28_size, m2FnBody_29_size, m2FnBody_30_size, m2FnBody_31_size, m2FnBody_32_size, m2FnBody_33_size, m2FnBody_34_size, m2FnBody_35_size, m2FnBody_36_size, m2FnBody_37_size, m2FnBody_38_size, m2FnBody_39_size, m2FnBody_40_size, m2FnBody_41_size, m2FnBody_42_size, m2FnBody_43_size, m2FnBody_44_size, m2FnBody_45_size, m2FnBody_46_size, m2FnBody_47_size, m2FnBody_48_size, m2FnBody_49_size, m2FnBody_50_size, m2FnBody_51_size, m2FnBody_52_size, m2FnBody_53_size, m2FnBody_54_size, m2FnBody_55_size, m2FnBody_56_size, m2FnBody_57_size, m2FnBody_58_size, m2FnBody_59_size, m2FnBody_60_size, m2FnBody_61_size, m2FnBody_62_size, m2FnBody_63_size, m2FnBody_64_size, m2FnBody_65_size, m2FnBody_66_size, m2FnBody_67_size, m2FnBody_68_size, m2FnBody_69_size, m2FnBody_70_size, m2FnBody_71_size, m2FnBody_72_size, m2FnBody_73_size, m2FnBody_74_size, m2FnBody_75_size, m2FnBody_76_size, m2FnBody_77_size, m2FnBody_78_size, m2FnBody_79_size, m2FnBody_80_size, m2FnBody_81_size, m2FnBody_82_size, m2FnBody_83_size, m2FnBody_84_size, m2FnBody_85_size, m2FnBody_86_size, m2FnBody_87_size, m2FnBody_88_size, m2FnBody_89_size, m2FnBody_90_size, m2FnBody_91_size, m2FnBody_92_size, m2FnBody_93_size, m2FnBody_94_size, m2FnBody_95_size, m2FnBody_96_size, m2FnBody_97_size, m2FnBody_98_size, m2FnBody_99_size, m2FnBody_100_size, m2FnBody_101_size, m2FnBody_102_size, m2FnBody_103_size, m2FnBody_104_size, m2FnBody_105_size, m2FnBody_106_size, m2FnBody_107_size, m2FnBody_108_size, m2FnBody_109_size, m2FnBody_110_size, m2FnBody_111_size, m2FnBody_112_size, m2FnBody_113_size, m2FnBody_114_size, m2FnBody_115_size, m2FnBody_116_size, m2FnBody_117_size, m2FnBody_118_size, m2FnBody_119_size, m2FnBody_120_size, m2FnBody_121_size, m2FnBody_122_size, m2FnBody_123_size, m2FnBody_124_size, m2FnBody_125_size, m2FnBody_126_size, m2FnBody_127_size, m2FnBody_128_size, m2FnBody_129_size, m2FnBody_130_size, m2FnBody_131_size]
  decide

/-- **Shipped `whir-m2-blake3/code/blob1.hex` 132-Function Table Installation Theorem:** -/
theorem whirM2Blake3_blob1_install_table (st : VmState)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirM2Blake3_blob1_ops) (hip : st.ip = 0)
    (hdisj : ∀ id ∈ whirM2Blake3_defPairs.map Prod.fst, fnLookup st.fnTable id = none) :
    RunsTo 396 st
      { st with fnTable := whirM2Blake3_fnTable ++ st.fnTable, ip := 396 } := by
  have h := m2_runsTo_installDefPairs whirM2Blake3_blob1_ops whirM2Blake3_defPairs 0 st
    he hcfg hact hops hip m2Blob1_checkDefPairs m2Blob1_ids_distinct hdisj
  have hlen : whirM2Blake3_defPairs.length = 132 := by unfold whirM2Blake3_defPairs whirM2Blake3_fnTable; simp
  have hrev : whirM2Blake3_defPairs.reverse = whirM2Blake3_fnTable := List.reverse_reverse _
  simpa [hlen, hrev] using h

def m2ExpectedRoleBody (inputIdx : Nat) : ByteArray :=
  match inputIdx with
  | 0 => m2FnBody_125
  | 1 => m2FnBody_126
  | 2 => m2FnBody_127
  | 3 => m2FnBody_128
  | 4 | 5 | 6 => m2FnBody_129
  | 7 | 8 => m2FnBody_130
  | _ => m2FnBody_131

theorem m2FnLookup_125 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x3c]) = some m2FnBody_125 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131, m2FnId_130, m2FnId_129, m2FnId_128, m2FnId_127, m2FnId_126, m2FnId_125]; rfl
theorem m2FnLookup_126 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x3d]) = some m2FnBody_126 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131, m2FnId_130, m2FnId_129, m2FnId_128, m2FnId_127, m2FnId_126]; rfl
theorem m2FnLookup_127 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x3e]) = some m2FnBody_127 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131, m2FnId_130, m2FnId_129, m2FnId_128, m2FnId_127]; rfl
theorem m2FnLookup_128 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x3f]) = some m2FnBody_128 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131, m2FnId_130, m2FnId_129, m2FnId_128]; rfl
theorem m2FnLookup_129 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x41]) = some m2FnBody_129 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131, m2FnId_130, m2FnId_129]; rfl
theorem m2FnLookup_130 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x42]) = some m2FnBody_130 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131, m2FnId_130]; rfl
theorem m2FnLookup_131 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x43]) = some m2FnBody_131 := by
  unfold whirM2Blake3_fnTable; simp only [fnLookup, m2FnId_131]; rfl

private def m2Blob1TailList : List Opcode := [
  .opInputIndex, .opDup, .opSmallInt 4, .opLessThan, .opIf,
    .push (.direct 1) (ByteArray.mk #[0x3c]), .opAdd,
  .opElse,
    .opDup, .opSmallInt 7, .opLessThan, .opIf,
      .opDrop, .push (.direct 1) (ByteArray.mk #[0x41]),
    .opElse,
      .opSmallInt 9, .opLessThan, .opIf,
        .push (.direct 1) (ByteArray.mk #[0x42]),
      .opElse,
        .push (.direct 1) (ByteArray.mk #[0x43]),
      .opEndIf,
    .opEndIf,
  .opEndIf,
  .opInvoke
]

set_option maxRecDepth 80000 in
private theorem m2Blob1_drop396 : whirM2Blake3_blob1_ops.toList.drop 396 = m2Blob1TailList := by
  rw [m2_blob1_ops_toList_eq]; rfl

private theorem m2Blob1_tail_op (j : Nat) (hj : j < 25) :
    whirM2Blake3_blob1_ops[396 + j]'(by rw [whirM2Blake3_blob1_ops_size]; omega) =
      m2Blob1TailList.toArray[j]'(by simpa [m2Blob1TailList] using hj) := by
  have h1 : whirM2Blake3_blob1_ops[396 + j]'(by rw [whirM2Blake3_blob1_ops_size]; omega) =
      (whirM2Blake3_blob1_ops.toList.drop 396)[j]'(by rw [m2Blob1_drop396]; simpa [m2Blob1TailList] using hj) := by
    simp [List.getElem_drop]
  rw [h1]; simp only [m2Blob1_drop396]; rfl

private theorem step1_invoke (st : VmState) (fnId bodyBytes : ByteArray) (bodyOps : Array Opcode) (srest : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInvoke)
    (hs : st.stack = fnId :: srest)
    (hlook : fnLookup st.fnTable fnId = some bodyBytes)
    (hdec : decodeBytecode bodyBytes = some bodyOps) :
    RunsTo 1 st
      { st with
        ops := bodyOps, ip := 0, stack := srest,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack } := by
  apply runsTo_step_eq st _ .opInvoke he hip hop
  unfold stepOne stepActive
  simp [hact, hs, hlook, hdec]

private def isNonCtrlOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => false
  | _ => true

private theorem step1_inactive_nop (st : VmState) (op : Opcode)
    (he : st.error = none) (hact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = op)
    (hskip : isNonCtrlOp op = true) :
    RunsTo 1 st { st with ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ op he hip hop
  unfold stepOne
  cases op <;> simp_all [isNonCtrlOp]

private theorem step1_inactive_if (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = false)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf) :
    RunsTo 1 st { st with controlStack := .cond false :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact]

private theorem step1_if_true (st : VmState) (cond : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf)
    (hs : st.stack = cond :: r) (hb : toBool cond = true) :
    RunsTo 1 st { st with stack := r, controlStack := .cond true :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact, hs, hb]

private theorem step1_if_false (st : VmState) (cond : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf)
    (hs : st.stack = cond :: r) (hb : toBool cond = false) :
    RunsTo 1 st { st with stack := r, controlStack := .cond false :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact, hs, hb]

private theorem step1_else_cond (st : VmState) (b : Bool) (restCtrl : List ControlEntry)
    (he : st.error = none)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opElse)
    (hctrl : st.controlStack = .cond b :: restCtrl) :
    RunsTo 1 st { st with controlStack := .cond (!b) :: restCtrl, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opElse he hip hop
  unfold stepOne
  by_cases ha : executionIsActive st.controlStack = true <;> simp [ha, hctrl]

private theorem step1_endif_cond (st : VmState) (b : Bool) (restCtrl : List ControlEntry)
    (he : st.error = none)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opEndIf)
    (hctrl : st.controlStack = .cond b :: restCtrl) :
    RunsTo 1 st { st with controlStack := restCtrl, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opEndIf he hip hop
  unfold stepOne
  by_cases ha : executionIsActive st.controlStack = true <;> simp [ha, hctrl]

private theorem m2Blob1_tail_op_at (j : Nat) (hj : j < 25) :
    whirM2Blake3_blob1_ops[396 + j]'(by rw [whirM2Blake3_blob1_ops_size]; omega) =
      m2Blob1TailList[j]'(by simpa [m2Blob1TailList] using hj) := by
  have h1 := m2Blob1_tail_op j hj
  simpa using h1

/-- **Shipped `whir-m2-blake3/code/blob1.hex` 11-Input Role Dispatch Theorem (`ops[396..420]`, 25 steps):** -/
theorem whirM2Blake3_blob1_dispatch (st : VmState) (roleOps : Array Opcode)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hops : st.ops = whirM2Blake3_blob1_ops) (hip : st.ip = 396)
    (htbl : HasWhirM2Blake3Table st.fnTable)
    (hidx : st.inputIndex < 11)
    (hdec : decodeBytecode (m2ExpectedRoleBody st.inputIndex) = some roleOps) :
    RunsTo 25 st
      { st with
        ops := roleOps, ip := 0,
        controlStack := .callFrame whirM2Blake3_blob1_ops 421 st.codeSep :: st.controlStack } := by
  cases st with | mk ops ip cs stk alt ctrl fn tx idx cfg err =>
  dsimp only at he hcfg hact hops hip htbl hidx hdec ⊢
  subst hops; subst hip; subst he
  let s0 : VmState := {
    ops := whirM2Blake3_blob1_ops, ip := 396, codeSep := cs, stack := stk,
    altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hfitIdx : FitsNum (Int.ofNat idx) := fitsNum_small idx (by omega)
  have hfit4 : FitsNum 4 := fitsNum_small 4 (by decide)
  have hfit7 : FitsNum 7 := fitsNum_small 7 (by decide)
  have hfit9 : FitsNum 9 := fitsNum_small 9 (by decide)
  have hfit60 : FitsNum 60 := fitsNum_small 60 (by decide)
  have henc60 : ByteArray.mk #[0x3c] = encodeScriptNum 60 :=
    (encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hsz : whirM2Blake3_blob1_ops.size = 421 := whirM2Blake3_blob1_ops_size
  have opAt : ∀ (j : Nat) (hj : j < 25),
      whirM2Blake3_blob1_ops[396 + j]'(by rw [hsz]; omega) = m2Blob1TailList[j]'(by simpa [m2Blob1TailList] using hj) :=
    m2Blob1_tail_op_at
  have p0 := step1_inputIndex s0 rfl hact (by dsimp [s0]; rw [hsz]; decide) (opAt 0 (by decide))
  have p1 := step1_dup { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stk, ip := 397 }
    (encodeScriptNum (Int.ofNat idx)) stk rfl hact (by dsimp [s0]; rw [hsz]; decide) (opAt 1 (by decide)) rfl
  have p2 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat idx) :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 398 }
    4 rfl hact (by dsimp [s0]; rw [hsz]; decide) (opAt 2 (by decide))
  have p3 := step1_lt { s0 with stack := encodeScriptNum 4 :: encodeScriptNum (Int.ofNat idx) :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 399 }
    (Int.ofNat idx) 4 (encodeScriptNum (Int.ofNat idx) :: stk) rfl hcfg hact (by dsimp [s0]; rw [hsz]; decide) (opAt 3 (by decide)) hfitIdx hfit4 rfl
  have p0_4 : RunsTo 4 s0 { s0 with stack := encodeBool (decide (Int.ofNat idx < 4)) :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 400 } :=
    runsTo_trans (runsTo_trans (runsTo_trans p0 p1) p2) p3
  have finishInvoke : ∀ (idB : ByteArray),
      fnLookup whirM2Blake3_fnTable idB = some (m2ExpectedRoleBody idx) →
      RunsTo 1 { s0 with stack := idB :: stk, ip := 420 }
        { s0 with ops := roleOps, ip := 0,
                  controlStack := .callFrame whirM2Blake3_blob1_ops 421 cs :: ctrl } := by
    intro idB hlk
    exact step1_invoke { s0 with stack := idB :: stk, ip := 420 }
      idB (m2ExpectedRoleBody idx) roleOps stk rfl hact (by dsimp [s0]; rw [hsz]; decide) (opAt 24 (by decide)) rfl
      (m2FnLookup_of_hasTable htbl hlk) hdec
  by_cases hlt4 : idx < 4
  · have hb4 : decide (Int.ofNat idx < 4) = true := by simp; omega
    rw [hb4] at p0_4
    have p4 := step1_if_true { s0 with stack := encodeBool true :: encodeScriptNum (Int.ofNat idx) :: stk, ip := 400 }
      (encodeBool true) (encodeScriptNum (Int.ofNat idx) :: stk) rfl hact (by dsimp [s0]; rw [hsz]; decide) (opAt 4 (by decide)) rfl (by decide)
    have hact1 : executionIsActive (.cond true :: ctrl) = true := by simp [executionIsActive, hact]
    have p5 := step1_push { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stk, controlStack := .cond true :: ctrl, ip := 401 }
      (.direct 1) (ByteArray.mk #[0x3c]) rfl hcfg hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 5 (by decide)) (by decide) (by decide)
    rw [henc60] at p5
    have hfitSum : FitsNum (Int.ofNat idx + 60) := by
      have : Int.ofNat idx + 60 = Int.ofNat (idx + 60) := rfl
      rw [this]; exact fitsNum_small _ (by omega)
    have p6 := step1_add { s0 with stack := encodeScriptNum 60 :: encodeScriptNum (Int.ofNat idx) :: stk, controlStack := .cond true :: ctrl, ip := 402 }
      (Int.ofNat idx) 60 stk rfl hcfg hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 6 (by decide)) hfitIdx hfit60 hfitSum rfl
    have p7 := step1_else_cond { s0 with stack := encodeScriptNum (Int.ofNat idx + 60) :: stk, controlStack := .cond true :: ctrl, ip := 403 }
      true ctrl rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 7 (by decide)) rfl
    let stkA := encodeScriptNum (Int.ofNat idx + 60) :: stk
    let cF1 : List ControlEntry := .cond false :: ctrl
    let cF2 : List ControlEntry := .cond false :: cF1
    let cF2t : List ControlEntry := .cond true :: cF1
    let cF3 : List ControlEntry := .cond false :: cF2t
    let cF3t : List ControlEntry := .cond true :: cF2t
    have p8  := step1_inactive_nop { s0 with stack := stkA, controlStack := cF1,  ip := 404 } .opDup rfl (by simp [cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 8 (by decide)) (by decide)
    have p9  := step1_inactive_nop { s0 with stack := stkA, controlStack := cF1,  ip := 405 } (.opSmallInt 7) rfl (by simp [cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 9 (by decide)) (by decide)
    have p10 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF1,  ip := 406 } .opLessThan rfl (by simp [cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 10 (by decide)) (by decide)
    have p11 := step1_inactive_if  { s0 with stack := stkA, controlStack := cF1,  ip := 407 } rfl (by simp [cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 11 (by decide))
    have p12 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF2,  ip := 408 } .opDrop rfl (by simp [cF2, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 12 (by decide)) (by decide)
    have p13 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF2,  ip := 409 } (.push (.direct 1) (ByteArray.mk #[0x41])) rfl (by simp [cF2, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 13 (by decide)) (by decide)
    have p14 := step1_else_cond    { s0 with stack := stkA, controlStack := cF2,  ip := 410 } false cF1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 14 (by decide)) rfl
    have p15 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF2t, ip := 411 } (.opSmallInt 9) rfl (by simp [cF2t, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 15 (by decide)) (by decide)
    have p16 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF2t, ip := 412 } .opLessThan rfl (by simp [cF2t, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 16 (by decide)) (by decide)
    have p17 := step1_inactive_if  { s0 with stack := stkA, controlStack := cF2t, ip := 413 } rfl (by simp [cF2t, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 17 (by decide))
    have p18 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF3,  ip := 414 } (.push (.direct 1) (ByteArray.mk #[0x42])) rfl (by simp [cF3, cF2t, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 18 (by decide)) (by decide)
    have p19 := step1_else_cond    { s0 with stack := stkA, controlStack := cF3,  ip := 415 } false cF2t rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 19 (by decide)) rfl
    have p20 := step1_inactive_nop { s0 with stack := stkA, controlStack := cF3t, ip := 416 } (.push (.direct 1) (ByteArray.mk #[0x43])) rfl (by simp [cF3t, cF2t, cF1, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 20 (by decide)) (by decide)
    have p21 := step1_endif_cond   { s0 with stack := stkA, controlStack := cF3t, ip := 417 } true cF2t rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 21 (by decide)) rfl
    have p22 := step1_endif_cond   { s0 with stack := stkA, controlStack := cF2t, ip := 418 } true cF1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 22 (by decide)) rfl
    have p23 := step1_endif_cond   { s0 with stack := stkA, controlStack := cF1,  ip := 419 } false ctrl rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 23 (by decide)) rfl
    have hlk : fnLookup whirM2Blake3_fnTable (encodeScriptNum (Int.ofNat idx + 60)) = some (m2ExpectedRoleBody idx) := by
      have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [show encodeScriptNum (Int.ofNat 0 + 60) = ByteArray.mk #[0x3c] from
          encodeScriptNum_of_pos_bytes 60 [0x3c] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact m2FnLookup_125
      · rw [show encodeScriptNum (Int.ofNat 1 + 60) = ByteArray.mk #[0x3d] from
          encodeScriptNum_of_pos_bytes 61 [0x3d] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact m2FnLookup_126
      · rw [show encodeScriptNum (Int.ofNat 2 + 60) = ByteArray.mk #[0x3e] from
          encodeScriptNum_of_pos_bytes 62 [0x3e] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact m2FnLookup_127
      · rw [show encodeScriptNum (Int.ofNat 3 + 60) = ByteArray.mk #[0x3f] from
          encodeScriptNum_of_pos_bytes 63 [0x3f] _ (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact m2FnLookup_128
    have p24 := finishInvoke (encodeScriptNum (Int.ofNat idx + 60)) hlk
    exact runsTo_trans p0_4 (runsTo_trans p4 (runsTo_trans p5 (runsTo_trans p6 (runsTo_trans p7
      (runsTo_trans p8 (runsTo_trans p9 (runsTo_trans p10 (runsTo_trans p11 (runsTo_trans p12
      (runsTo_trans p13 (runsTo_trans p14 (runsTo_trans p15 (runsTo_trans p16 (runsTo_trans p17
      (runsTo_trans p18 (runsTo_trans p19 (runsTo_trans p20 (runsTo_trans p21 (runsTo_trans p22
      (runsTo_trans p23 p24))))))))))))))))))))
  · have hb4 : decide (Int.ofNat idx < 4) = false := by simp; omega
    rw [hb4] at p0_4
    let stkI := encodeScriptNum (Int.ofNat idx) :: stk
    let cF0 : List ControlEntry := .cond false :: ctrl
    let cT1 : List ControlEntry := .cond true :: ctrl
    have hact1 : executionIsActive cT1 = true := by simp [cT1, executionIsActive, hact]
    have p4 := step1_if_false { s0 with stack := encodeBool false :: stkI, ip := 400 } (encodeBool false) stkI rfl hact (by dsimp [s0]; rw [hsz]; decide) (opAt 4 (by decide)) rfl (by decide)
    have p5 := step1_inactive_nop { s0 with stack := stkI, controlStack := cF0, ip := 401 } (.push (.direct 1) (ByteArray.mk #[0x3c])) rfl (by simp [cF0, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 5 (by decide)) (by decide)
    have p6 := step1_inactive_nop { s0 with stack := stkI, controlStack := cF0, ip := 402 } .opAdd rfl (by simp [cF0, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 6 (by decide)) (by decide)
    have p7 := step1_else_cond { s0 with stack := stkI, controlStack := cF0, ip := 403 } false ctrl rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 7 (by decide)) rfl
    have p8 := step1_dup { s0 with stack := stkI, controlStack := cT1, ip := 404 } (encodeScriptNum (Int.ofNat idx)) stk rfl hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 8 (by decide)) rfl
    have p9 := step1_smallInt { s0 with stack := encodeScriptNum (Int.ofNat idx) :: stkI, controlStack := cT1, ip := 405 } 7 rfl hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 9 (by decide))
    have p10 := step1_lt { s0 with stack := encodeScriptNum 7 :: encodeScriptNum (Int.ofNat idx) :: stkI, controlStack := cT1, ip := 406 }
      (Int.ofNat idx) 7 stkI rfl hcfg hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 10 (by decide)) hfitIdx hfit7 rfl
    have p0_11 := runsTo_trans p0_4 (runsTo_trans p4 (runsTo_trans p5 (runsTo_trans p6 (runsTo_trans p7 (runsTo_trans p8 (runsTo_trans p9 p10))))))
    by_cases hlt7 : idx < 7
    · have hb7 : decide (Int.ofNat idx < 7) = true := by simp; omega
      rw [hb7] at p0_11
      let cT2 : List ControlEntry := .cond true :: cT1
      let cF2e : List ControlEntry := .cond false :: cT1
      let cF3 : List ControlEntry := .cond false :: cF2e
      let cF3t : List ControlEntry := .cond true :: cF2e
      have hact2 : executionIsActive cT2 = true := by simp [cT2, cT1, executionIsActive, hact]
      have p11 := step1_if_true { s0 with stack := encodeBool true :: stkI, controlStack := cT1, ip := 407 } (encodeBool true) stkI rfl hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 11 (by decide)) rfl (by decide)
      have p12 := step1_drop { s0 with stack := stkI, controlStack := cT2, ip := 408 } (encodeScriptNum (Int.ofNat idx)) stk rfl hact2 (by dsimp [s0]; rw [hsz]; decide) (opAt 12 (by decide)) rfl
      have p13 := step1_push { s0 with stack := stk, controlStack := cT2, ip := 409 } (.direct 1) (ByteArray.mk #[0x41]) rfl hcfg hact2 (by dsimp [s0]; rw [hsz]; decide) (opAt 13 (by decide)) (by decide) (by decide)
      have p14 := step1_else_cond { s0 with stack := ByteArray.mk #[0x41] :: stk, controlStack := cT2, ip := 410 } true cT1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 14 (by decide)) rfl
      let stkB := ByteArray.mk #[0x41] :: stk
      have p15 := step1_inactive_nop { s0 with stack := stkB, controlStack := cF2e, ip := 411 } (.opSmallInt 9) rfl (by simp [cF2e, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 15 (by decide)) (by decide)
      have p16 := step1_inactive_nop { s0 with stack := stkB, controlStack := cF2e, ip := 412 } .opLessThan rfl (by simp [cF2e, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 16 (by decide)) (by decide)
      have p17 := step1_inactive_if  { s0 with stack := stkB, controlStack := cF2e, ip := 413 } rfl (by simp [cF2e, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 17 (by decide))
      have p18 := step1_inactive_nop { s0 with stack := stkB, controlStack := cF3,  ip := 414 } (.push (.direct 1) (ByteArray.mk #[0x42])) rfl (by simp [cF3, cF2e, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 18 (by decide)) (by decide)
      have p19 := step1_else_cond    { s0 with stack := stkB, controlStack := cF3,  ip := 415 } false cF2e rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 19 (by decide)) rfl
      have p20 := step1_inactive_nop { s0 with stack := stkB, controlStack := cF3t, ip := 416 } (.push (.direct 1) (ByteArray.mk #[0x43])) rfl (by simp [cF3t, cF2e, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 20 (by decide)) (by decide)
      have p21 := step1_endif_cond   { s0 with stack := stkB, controlStack := cF3t, ip := 417 } true cF2e rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 21 (by decide)) rfl
      have p22 := step1_endif_cond   { s0 with stack := stkB, controlStack := cF2e, ip := 418 } false cT1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 22 (by decide)) rfl
      have p23 := step1_endif_cond   { s0 with stack := stkB, controlStack := cT1,  ip := 419 } true ctrl rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 23 (by decide)) rfl
      have hlk : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x41]) = some (m2ExpectedRoleBody idx) := by
        have hcases : idx = 4 ∨ idx = 5 ∨ idx = 6 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact m2FnLookup_129
      have p24 := finishInvoke (ByteArray.mk #[0x41]) hlk
      exact runsTo_trans p0_11 (runsTo_trans p11 (runsTo_trans p12 (runsTo_trans p13 (runsTo_trans p14
        (runsTo_trans p15 (runsTo_trans p16 (runsTo_trans p17 (runsTo_trans p18 (runsTo_trans p19
        (runsTo_trans p20 (runsTo_trans p21 (runsTo_trans p22 (runsTo_trans p23 p24)))))))))))))
    · have hb7 : decide (Int.ofNat idx < 7) = false := by simp; omega
      rw [hb7] at p0_11
      let cF2 : List ControlEntry := .cond false :: cT1
      let cT2e : List ControlEntry := .cond true :: cT1
      have hact2 : executionIsActive cT2e = true := by simp [cT2e, cT1, executionIsActive, hact]
      have p11 := step1_if_false { s0 with stack := encodeBool false :: stkI, controlStack := cT1, ip := 407 } (encodeBool false) stkI rfl hact1 (by dsimp [s0]; rw [hsz]; decide) (opAt 11 (by decide)) rfl (by decide)
      have p12 := step1_inactive_nop { s0 with stack := stkI, controlStack := cF2, ip := 408 } .opDrop rfl (by simp [cF2, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 12 (by decide)) (by decide)
      have p13 := step1_inactive_nop { s0 with stack := stkI, controlStack := cF2, ip := 409 } (.push (.direct 1) (ByteArray.mk #[0x41])) rfl (by simp [cF2, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 13 (by decide)) (by decide)
      have p14 := step1_else_cond { s0 with stack := stkI, controlStack := cF2, ip := 410 } false cT1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 14 (by decide)) rfl
      have p15 := step1_smallInt { s0 with stack := stkI, controlStack := cT2e, ip := 411 } 9 rfl hact2 (by dsimp [s0]; rw [hsz]; decide) (opAt 15 (by decide))
      have p16 := step1_lt { s0 with stack := encodeScriptNum 9 :: stkI, controlStack := cT2e, ip := 412 }
        (Int.ofNat idx) 9 stk rfl hcfg hact2 (by dsimp [s0]; rw [hsz]; decide) (opAt 16 (by decide)) hfitIdx hfit9 rfl
      have p0_17 := runsTo_trans p0_11 (runsTo_trans p11 (runsTo_trans p12 (runsTo_trans p13 (runsTo_trans p14 (runsTo_trans p15 p16)))))
      by_cases hlt9 : idx < 9
      · have hb9 : decide (Int.ofNat idx < 9) = true := by simp; omega
        rw [hb9] at p0_17
        let cT3 : List ControlEntry := .cond true :: cT2e
        let cF3e : List ControlEntry := .cond false :: cT2e
        have hact3 : executionIsActive cT3 = true := by simp [cT3, cT2e, cT1, executionIsActive, hact]
        have p17 := step1_if_true { s0 with stack := encodeBool true :: stk, controlStack := cT2e, ip := 413 } (encodeBool true) stk rfl hact2 (by dsimp [s0]; rw [hsz]; decide) (opAt 17 (by decide)) rfl (by decide)
        have p18 := step1_push { s0 with stack := stk, controlStack := cT3, ip := 414 } (.direct 1) (ByteArray.mk #[0x42]) rfl hcfg hact3 (by dsimp [s0]; rw [hsz]; decide) (opAt 18 (by decide)) (by decide) (by decide)
        have p19 := step1_else_cond { s0 with stack := ByteArray.mk #[0x42] :: stk, controlStack := cT3, ip := 415 } true cT2e rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 19 (by decide)) rfl
        have p20 := step1_inactive_nop { s0 with stack := ByteArray.mk #[0x42] :: stk, controlStack := cF3e, ip := 416 } (.push (.direct 1) (ByteArray.mk #[0x43])) rfl (by simp [cF3e, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 20 (by decide)) (by decide)
        have p21 := step1_endif_cond { s0 with stack := ByteArray.mk #[0x42] :: stk, controlStack := cF3e, ip := 417 } false cT2e rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 21 (by decide)) rfl
        have p22 := step1_endif_cond { s0 with stack := ByteArray.mk #[0x42] :: stk, controlStack := cT2e, ip := 418 } true cT1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 22 (by decide)) rfl
        have p23 := step1_endif_cond { s0 with stack := ByteArray.mk #[0x42] :: stk, controlStack := cT1, ip := 419 } true ctrl rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 23 (by decide)) rfl
        have hlk : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x42]) = some (m2ExpectedRoleBody idx) := by
          have hcases : idx = 7 ∨ idx = 8 := by omega
          rcases hcases with rfl | rfl <;> exact m2FnLookup_130
        have p24 := finishInvoke (ByteArray.mk #[0x42]) hlk
        exact runsTo_trans p0_17 (runsTo_trans p17 (runsTo_trans p18 (runsTo_trans p19
          (runsTo_trans p20 (runsTo_trans p21 (runsTo_trans p22 (runsTo_trans p23 p24)))))))
      · have hb9 : decide (Int.ofNat idx < 9) = false := by simp; omega
        rw [hb9] at p0_17
        let cF3 : List ControlEntry := .cond false :: cT2e
        let cT3e : List ControlEntry := .cond true :: cT2e
        have hact3 : executionIsActive cT3e = true := by simp [cT3e, cT2e, cT1, executionIsActive, hact]
        have p17 := step1_if_false { s0 with stack := encodeBool false :: stk, controlStack := cT2e, ip := 413 } (encodeBool false) stk rfl hact2 (by dsimp [s0]; rw [hsz]; decide) (opAt 17 (by decide)) rfl (by decide)
        have p18 := step1_inactive_nop { s0 with stack := stk, controlStack := cF3, ip := 414 } (.push (.direct 1) (ByteArray.mk #[0x42])) rfl (by simp [cF3, executionIsActive]) (by dsimp [s0]; rw [hsz]; decide) (opAt 18 (by decide)) (by decide)
        have p19 := step1_else_cond { s0 with stack := stk, controlStack := cF3, ip := 415 } false cT2e rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 19 (by decide)) rfl
        have p20 := step1_push { s0 with stack := stk, controlStack := cT3e, ip := 416 } (.direct 1) (ByteArray.mk #[0x43]) rfl hcfg hact3 (by dsimp [s0]; rw [hsz]; decide) (opAt 20 (by decide)) (by decide) (by decide)
        have p21 := step1_endif_cond { s0 with stack := ByteArray.mk #[0x43] :: stk, controlStack := cT3e, ip := 417 } true cT2e rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 21 (by decide)) rfl
        have p22 := step1_endif_cond { s0 with stack := ByteArray.mk #[0x43] :: stk, controlStack := cT2e, ip := 418 } true cT1 rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 22 (by decide)) rfl
        have p23 := step1_endif_cond { s0 with stack := ByteArray.mk #[0x43] :: stk, controlStack := cT1, ip := 419 } true ctrl rfl (by dsimp [s0]; rw [hsz]; decide) (opAt 23 (by decide)) rfl
        have hlk : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x43]) = some (m2ExpectedRoleBody idx) := by
          have hcases : idx = 9 ∨ idx = 10 := by omega
          rcases hcases with rfl | rfl <;> exact m2FnLookup_131
        have p24 := finishInvoke (ByteArray.mk #[0x43]) hlk
        exact runsTo_trans p0_17 (runsTo_trans p17 (runsTo_trans p18 (runsTo_trans p19
          (runsTo_trans p20 (runsTo_trans p21 (runsTo_trans p22 (runsTo_trans p23 p24)))))))

private theorem whirM2Blake3_R_loop_run (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (hSrc11 : tx.sourceOutputs.size = 11)
    (hAllR : ∀ k : Nat, (hk : k < 11) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2Blake3_R) :
    ∀ (n i : Nat), i < 11 → 11 - i = n →
      RunsTo (9 * n)
        { ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0,
          stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
          controlStack := [.loop 4 false], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none }
        { ops := whirM2Blake3_R_ops, ip := 14, codeSep := 0,
          stack := encodeScriptNum 11 :: sk, altStack := [],
          controlStack := [], fnTable := [], tx := tx,
          inputIndex := inputIdx, cfg := cfg, error := none } := by
  intro n
  induction n with
  | zero => intro i hi hsub; omega
  | succ m ih =>
    intro i hi hsub
    have hfitI : FitsNum (Int.ofNat i) := fitsNum_small i (by omega)
    have hfitI1 : FitsNum (Int.ofNat (i + 1)) := fitsNum_small (i + 1) (by omega)
    have hfit11 : FitsNum 11 := fitsNum_small 11 (by decide)
    have hact : executionIsActive [.loop 4 false] = true := by simp [executionIsActive]
    let stB : VmState := {
      ops := whirM2Blake3_R_ops, ip := 5, codeSep := 0,
      stack := encodeScriptNum (Int.ofNat i) :: sk, altStack := [],
      controlStack := [.loop 4 false], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
    have s5 := step1_dup stB (encodeScriptNum (Int.ofNat i)) sk rfl hact (by dsimp [stB]; decide) rfl rfl
    have s6 : RunsTo 1 { stB with ip := 6, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk }
        { stB with ip := 7, stack := whirM2Blake3_R :: encodeScriptNum (Int.ofNat i) :: sk } := by
      apply runsTo_step_eq _ _ .opUtxoBytecode rfl (by dsimp [stB]; decide) rfl
      unfold stepOne stepActive
      have hUtxo : tx.sourceOutputs[i]? = some (tx.sourceOutputs[i]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have hnotNeg : ¬ (Int.ofNat i < 0) := Int.not_lt.mpr (Int.ofNat_nonneg _)
      simp only [stB, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hnotNeg, show (Int.ofNat i).toNat = i from rfl, hUtxo, hAllR i hi]
      exact pushChecked_okCfg (st := { stB with ip := 6, stack := encodeScriptNum (Int.ofNat i) :: encodeScriptNum (Int.ofNat i) :: sk }) hcfg (by change whirM2Blake3_R.size ≤ 10000; rw [whirM2Blake3_R_size]; decide) _
    have s7 : RunsTo 1 { stB with ip := 7, stack := whirM2Blake3_R :: encodeScriptNum (Int.ofNat i) :: sk }
        { stB with ip := 8, stack := whirM2Blake3_R :: whirM2Blake3_R :: encodeScriptNum (Int.ofNat i) :: sk } := by
      apply runsTo_step_eq _ _ .opActiveBytecode rfl (by dsimp [stB]; decide) rfl
      unfold stepOne stepActive
      have hsub : whirM2Blake3_R_ops.extract 0 whirM2Blake3_R_ops.size = whirM2Blake3_R_ops :=
        Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
      simp only [stB, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsub, whirM2Blake3_encode_R]
      exact pushChecked_okCfg (st := { stB with ip := 7, stack := whirM2Blake3_R :: encodeScriptNum (Int.ofNat i) :: sk }) hcfg (by change whirM2Blake3_R.size ≤ 10000; rw [whirM2Blake3_R_size]; decide) _
    have s8 := step1_equalVerify { stB with ip := 8, stack := whirM2Blake3_R :: whirM2Blake3_R :: encodeScriptNum (Int.ofNat i) :: sk }
      whirM2Blake3_R whirM2Blake3_R (encodeScriptNum (Int.ofNat i) :: sk) rfl hact (by dsimp [stB]; decide) rfl rfl rfl
    have s9 : RunsTo 1 { stB with ip := 9, stack := encodeScriptNum (Int.ofNat i) :: sk }
        { stB with ip := 10, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk } := by
      apply runsTo_step_eq _ _ .op1Add rfl (by dsimp [stB]; decide) rfl
      unfold stepOne stepActive unaryNumOp
      have hadd : Int.ofNat i + 1 = Int.ofNat (i + 1) := rfl
      simp only [stB, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 decodeNum_okCfg_encode hcfg hfitI, hadd, encodeNumChecked_okCfg hcfg hfitI1]
    have s10 := step1_dup { stB with ip := 10, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk }
      (encodeScriptNum (Int.ofNat (i + 1))) sk rfl hact (by dsimp [stB]; decide) rfl rfl
    have s11 := step1_smallInt { stB with ip := 11, stack := encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk }
      11 rfl hact (by dsimp [stB]; decide) rfl
    have s12 := step1_numEqual { stB with ip := 12, stack := encodeScriptNum 11 :: encodeScriptNum (Int.ofNat (i + 1)) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk }
      (Int.ofNat (i + 1)) 11 (encodeScriptNum (Int.ofNat (i + 1)) :: sk) rfl hcfg hact (by dsimp [stB]; decide) rfl hfitI1 hfit11 rfl
    have p8 := runsTo_trans s5 (runsTo_trans s6 (runsTo_trans s7 (runsTo_trans s8 (runsTo_trans s9 (runsTo_trans s10 (runsTo_trans s11 s12))))))
    cases m with
    | zero =>
      have hi10 : i = 10 := by omega
      subst hi10
      have s13 : RunsTo 1
          { stB with ip := 13, stack := encodeBool (Int.ofNat (10 + 1) == 11) :: encodeScriptNum (Int.ofNat (10 + 1)) :: sk }
          { stB with ip := 14, stack := encodeScriptNum 11 :: sk, controlStack := [] } := by
        apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [stB]; decide) rfl
        unfold stepOne; simp [stB, executionIsActive, encodeBool, toBool, toBoolBytes]
      simpa [stB, Nat.add_assoc] using runsTo_trans p8 s13
    | succ m' =>
      have hne11 : (Int.ofNat (i + 1) == 11) = false := by simp; omega
      have s13 : RunsTo 1
          { stB with ip := 13, stack := encodeBool (Int.ofNat (i + 1) == 11) :: encodeScriptNum (Int.ofNat (i + 1)) :: sk }
          { stB with ip := 5, stack := encodeScriptNum (Int.ofNat (i + 1)) :: sk } := by
        apply runsTo_step_eq _ _ .opUntil rfl (by dsimp [stB]; decide) rfl
        unfold stepOne; rw [hne11]; simp [stB, executionIsActive, encodeBool, toBool]; rfl
      have hrec := ih (i + 1) (by omega) (by omega)
      have hall := runsTo_trans (runsTo_trans p8 s13) hrec
      have hcost : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))) + 1 + 9 * (m' + 1) = 9 * (m' + 1 + 1) := by omega
      rw [hcost] at hall; exact hall

private theorem m2_extract_append_left (a b : ByteArray) {n : Nat} (ha : a.size = n) :
    (a ++ b).extract 0 n = a := by
  apply p3_ba_ext
  rw [ba_data_extract _ 0 n (by omega)]
  apply Array.toList_inj.mp
  rw [p3_ba_data_append, Array.toList_extract, Array.toList_append, List.extract_eq_drop_take,
      List.drop_zero, Nat.sub_zero, ← ha, List.take_left' (by simp [ByteArray.size])]

private theorem m2_extract_append_right (a b : ByteArray) {n : Nat} (ha : a.size = n) :
    (a ++ b).extract n (a ++ b).size = b := by
  have hsz : (a ++ b).size = a.size + b.size := by
    change (a ++ b).data.size = a.data.size + b.data.size
    rw [p3_ba_data_append, Array.size_append]
  apply p3_ba_ext
  rw [ba_data_extract _ n (a ++ b).size (by rw [hsz]; omega)]
  apply Array.toList_inj.mp
  rw [hsz, p3_ba_data_append, Array.toList_extract, Array.toList_append,
      List.extract_eq_drop_take, ← ha, List.drop_left' (by simp [ByteArray.size])]
  have hlen : a.size + b.size - a.size = b.data.toList.length := by simp [ByteArray.size]
  rw [hlen, List.take_length]

/-- **End-to-End `whir-m2-blake3` 11-Input `R.hex` + `blob1.hex` Install & Role Dispatch Theorem (`RunsTo 544`):** -/
theorem whirM2Blake3_R_e2e_dispatch (tx : Tx) (inputIdx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (sk : List ByteArray) (roleOps : Array Opcode)
    (hN11 : tx.inputs.size = 11) (hSrc11 : tx.sourceOutputs.size = 11) (hidx : inputIdx < 11)
    (hAllR : ∀ k : Nat, (hk : k < 11) → (tx.sourceOutputs[k]'(by omega)).lockingBytecode = whirM2Blake3_R)
    (u1Tail : ByteArray)
    (hU1 : (tx.inputs[1]'(by omega)).unlockingBytecode = ByteArray.mk #[0x4d, 0xb7, 0x24] ++ whirM2Blake3_blob1 ++ u1Tail)
    (hU1Sz : (tx.inputs[1]'(by omega)).unlockingBytecode.size ≤ 10000)
    (hdecRole : decodeBytecode (m2ExpectedRoleBody inputIdx) = some roleOps) :
    RunsTo 544
      { ops := whirM2Blake3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
      { ops := roleOps, ip := 0, codeSep := 0, stack := sk, altStack := [],
        controlStack := [
          .callFrame whirM2Blake3_blob1_ops 421 0,
          .callFrame whirM2Blake3_R_ops 33 0
        ],
        fnTable := whirM2Blake3_fnTable ++ [(ByteArray.mk #[0x81], whirM2Blake3_blob1)],
        tx := tx, inputIndex := inputIdx, cfg := cfg, error := none } := by
  let st0 : VmState := {
    ops := whirM2Blake3_R_ops, ip := 0, codeSep := 0, stack := sk, altStack := [],
    controlStack := [], fnTable := [], tx := tx, inputIndex := inputIdx, cfg := cfg, error := none }
  have hact0 : executionIsActive ([] : List ControlEntry) = true := rfl
  have hfit11 : FitsNum 11 := fitsNum_small 11 (by decide)
  have hfit1 : FitsNum 1 := fitsNum_small 1 (by decide)
  have hfit3 : FitsNum 3 := fitsNum_small 3 (by decide)
  have hfit9399 : FitsNum 9399 := fitsNum_small 9399 (by decide)
  have r0 : RunsTo 1 st0 { st0 with ip := 1, stack := encodeScriptNum 11 :: sk } := by
    apply runsTo_step_eq _ _ .opTxInputCount rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp only [st0, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hN11]; rfl
  have r1 := step1_smallInt { st0 with ip := 1, stack := encodeScriptNum 11 :: sk } 11 rfl hact0 (by dsimp [st0]; decide) rfl
  have r2 := step1_numEqualVerify { st0 with ip := 2, stack := encodeScriptNum 11 :: encodeScriptNum 11 :: sk }
    11 11 sk rfl hcfg hact0 (by dsimp [st0]; decide) rfl hfit11 hfit11 rfl rfl
  have r3 := step1_push { st0 with ip := 3, stack := sk } .op0 ByteArray.empty rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have r4 : RunsTo 1 { st0 with ip := 3 + 1, stack := ByteArray.empty :: sk }
      { st0 with ip := 5, stack := encodeScriptNum 0 :: sk, controlStack := [.loop 4 false] } := by
    apply runsTo_step_eq _ _ .opBegin rfl (by dsimp [st0]; decide) rfl
    unfold stepOne; simp [st0, executionIsActive]; rfl
  have rLoop := whirM2Blake3_R_loop_run tx inputIdx cfg hcfg sk hSrc11 hAllR 11 0 (by decide) rfl
  let u1 := (tx.inputs[1]'(by omega)).unlockingBytecode
  have hhdrSz : (ByteArray.mk #[0x4d, 0xb7, 0x24]).size = 3 := rfl
  have hu1_eq : u1 = ByteArray.mk #[0x4d, 0xb7, 0x24] ++ (whirM2Blake3_blob1 ++ u1Tail) := by
    change (tx.inputs[1]'(by omega)).unlockingBytecode = _
    rw [hU1]; apply p3_ba_ext; simp only [p3_ba_data_append, Array.append_assoc]
  have hu1_ext03 : u1.extract 0 3 = ByteArray.mk #[0x4d, 0xb7, 0x24] := by
    rw [hu1_eq]; exact m2_extract_append_left _ _ hhdrSz
  have hu1_ext3 : u1.extract 3 u1.size = whirM2Blake3_blob1 ++ u1Tail := by
    rw [hu1_eq]; exact m2_extract_append_right _ _ hhdrSz
  have hu1_ge3 : 3 ≤ u1.size := by
    rw [hu1_eq]
    have hs1 : (ByteArray.mk #[0x4d, 0xb7, 0x24] ++ (whirM2Blake3_blob1 ++ u1Tail)).data.size =
        (ByteArray.mk #[0x4d, 0xb7, 0x24]).data.size + (whirM2Blake3_blob1 ++ u1Tail).data.size := by
      rw [p3_ba_data_append, Array.size_append]
    change 3 ≤ (ByteArray.mk #[0x4d, 0xb7, 0x24] ++ (whirM2Blake3_blob1 ++ u1Tail)).data.size
    rw [hs1, show (ByteArray.mk #[0x4d, 0xb7, 0x24]).data.size = 3 from rfl]
    omega
  have hrem_ext0 : (whirM2Blake3_blob1 ++ u1Tail).extract 0 9399 = whirM2Blake3_blob1 :=
    m2_extract_append_left whirM2Blake3_blob1 u1Tail whirM2Blake3_blob1_size
  have hrem_ge : 9399 ≤ (whirM2Blake3_blob1 ++ u1Tail).size := by
    have hs2 : (whirM2Blake3_blob1 ++ u1Tail).data.size = whirM2Blake3_blob1.data.size + u1Tail.data.size := by
      simp only [p3_ba_data_append, Array.size_append]
    change 9399 ≤ (whirM2Blake3_blob1 ++ u1Tail).data.size
    have hb : whirM2Blake3_blob1.data.size = 9399 := whirM2Blake3_blob1_size
    omega
  have r14 := step1_drop { st0 with ip := 14, stack := encodeScriptNum 11 :: sk } (encodeScriptNum 11) sk rfl hact0 (by dsimp [st0]; decide) rfl rfl
  have r15 := step1_smallInt { st0 with ip := 15, stack := sk } 1 rfl hact0 (by dsimp [st0]; decide) rfl
  have r16 : RunsTo 1 { st0 with ip := 16, stack := encodeScriptNum 1 :: sk } { st0 with ip := 17, stack := u1 :: sk } := by
    apply runsTo_step_eq _ _ .opInputBytecode rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive
    have hIn1 : tx.inputs[1]? = some (tx.inputs[1]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have hd1 : decodeNum cfg (encodeScriptNum 1) = .ok 1 := decodeNum_okCfg_encode hcfg hfit1
    simp only [st0, executionIsActive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd1,
               show ((1 : Int) < 0) = false by decide, show (1 : Int).toNat = 1 from rfl, hIn1]
    exact pushChecked_okCfg hcfg hU1Sz _
  have r17 := step1_smallInt { st0 with ip := 17, stack := u1 :: sk } 3 rfl hact0 (by dsimp [st0]; decide) rfl
  have r18 := step1_split { st0 with ip := 18, stack := encodeScriptNum 3 :: u1 :: sk } 3 u1 sk rfl hcfg hact0 (by dsimp [st0]; decide) rfl hfit3 rfl hu1_ge3
  rw [hu1_ext03, hu1_ext3] at r18
  have r19 := step1_swap { st0 with ip := 19, stack := (whirM2Blake3_blob1 ++ u1Tail) :: ByteArray.mk #[0x4d, 0xb7, 0x24] :: sk }
    (whirM2Blake3_blob1 ++ u1Tail) (ByteArray.mk #[0x4d, 0xb7, 0x24]) sk rfl hact0 (by dsimp [st0]; decide) rfl rfl
  have r20 := step1_push { st0 with ip := 20, stack := ByteArray.mk #[0x4d, 0xb7, 0x24] :: (whirM2Blake3_blob1 ++ u1Tail) :: sk }
    (.direct 3) (ByteArray.mk #[0x4d, 0xb7, 0x24]) rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have r21 := step1_equalVerify { st0 with ip := 21, stack := ByteArray.mk #[0x4d, 0xb7, 0x24] :: ByteArray.mk #[0x4d, 0xb7, 0x24] :: (whirM2Blake3_blob1 ++ u1Tail) :: sk }
    (ByteArray.mk #[0x4d, 0xb7, 0x24]) (ByteArray.mk #[0x4d, 0xb7, 0x24]) ((whirM2Blake3_blob1 ++ u1Tail) :: sk) rfl hact0 (by dsimp [st0]; decide) rfl rfl rfl
  have h9399eq : ByteArray.mk #[0xb7, 0x24] = encodeScriptNum 9399 :=
    (encodeScriptNum_of_pos_bytes 9399 [0xb7, 0x24] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have r22 := step1_push { st0 with ip := 22, stack := (whirM2Blake3_blob1 ++ u1Tail) :: sk }
    (.direct 2) (ByteArray.mk #[0xb7, 0x24]) rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [h9399eq] at r22
  have r23 := step1_split { st0 with ip := 23, stack := encodeScriptNum 9399 :: (whirM2Blake3_blob1 ++ u1Tail) :: sk }
    9399 (whirM2Blake3_blob1 ++ u1Tail) sk rfl hcfg hact0 (by dsimp [st0]; decide) rfl hfit9399 rfl hrem_ge
  rw [hrem_ext0] at r23
  have r24 := step1_drop { st0 with ip := 24, stack := (whirM2Blake3_blob1 ++ u1Tail).extract 9399 (whirM2Blake3_blob1 ++ u1Tail).size :: whirM2Blake3_blob1 :: sk }
    ((whirM2Blake3_blob1 ++ u1Tail).extract 9399 (whirM2Blake3_blob1 ++ u1Tail).size) (whirM2Blake3_blob1 :: sk) rfl hact0 (by dsimp [st0]; decide) rfl rfl
  have r25 := step1_dup { st0 with ip := 25, stack := whirM2Blake3_blob1 :: sk } whirM2Blake3_blob1 sk rfl hact0 (by dsimp [st0]; decide) rfl rfl
  have r26 := step1_sha256 { st0 with ip := 26, stack := whirM2Blake3_blob1 :: whirM2Blake3_blob1 :: sk }
    whirM2Blake3_blob1 (whirM2Blake3_blob1 :: sk) rfl hact0 (by dsimp [st0]; decide) rfl rfl
  rw [whirM2Blake3_sha256_blob1] at r26
  have r27 := step1_push { st0 with ip := 27, stack := whirM2Blake3_blob1Hash :: whirM2Blake3_blob1 :: sk }
    (.direct 32) whirM2Blake3_blob1Hash rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have r28 := step1_equalVerify { st0 with ip := 28, stack := whirM2Blake3_blob1Hash :: whirM2Blake3_blob1Hash :: whirM2Blake3_blob1 :: sk }
    whirM2Blake3_blob1Hash whirM2Blake3_blob1Hash (whirM2Blake3_blob1 :: sk) rfl hact0 (by dsimp [st0]; decide) rfl rfl rfl
  have r29 : RunsTo 1 { st0 with ip := 29, stack := whirM2Blake3_blob1 :: sk }
      { st0 with ip := 30, stack := ByteArray.mk #[0x81] :: whirM2Blake3_blob1 :: sk } := by
    apply runsTo_step_eq _ _ .op1Negate rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, executionIsActive]
  have r30 := define_spec { st0 with ip := 30, stack := ByteArray.mk #[0x81] :: whirM2Blake3_blob1 :: sk }
    (ByteArray.mk #[0x81]) whirM2Blake3_blob1 sk rfl hact0 (by dsimp [st0]; decide) rfl rfl
    (Nat.le_trans (by decide : (ByteArray.mk #[0x81]).size ≤ 7) hcfg.2.2.2) rfl
  have r31 : RunsTo 1 { st0 with ip := 31, stack := sk, fnTable := [(ByteArray.mk #[0x81], whirM2Blake3_blob1)] }
      { st0 with ip := 32, stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], whirM2Blake3_blob1)] } := by
    apply runsTo_step_eq _ _ .op1Negate rfl (by dsimp [st0]; decide) rfl
    unfold stepOne stepActive; simp [st0, executionIsActive]
  have r32 := step1_invoke { st0 with ip := 32, stack := ByteArray.mk #[0x81] :: sk, fnTable := [(ByteArray.mk #[0x81], whirM2Blake3_blob1)] }
    (ByteArray.mk #[0x81]) whirM2Blake3_blob1 whirM2Blake3_blob1_ops sk rfl hact0
    (by dsimp [st0]; decide) rfl rfl (by simp [fnLookup]) whirM2Blake3_decode_blob1
  have hdisj : ∀ id ∈ whirM2Blake3_defPairs.map Prod.fst, fnLookup [(ByteArray.mk #[0x81], whirM2Blake3_blob1)] id = none := by
    intro id hid
    have hne : ByteArray.mk #[0x81] ≠ id := by
      intro heq; subst heq
      have hany : m2Blob1Keys.any (fun k => k == ByteArray.mk #[0x81]) = true :=
        List.any_eq_true.mpr ⟨ByteArray.mk #[0x81], hid, beq_self_eq_true _⟩
      rw [m2Blob1_no_neg1] at hany; cases hany
    rw [fnLookup_cons_ne (beq_false_of_ne hne)]; rfl
  have hInst := whirM2Blake3_blob1_install_table
    { st0 with ops := whirM2Blake3_blob1_ops, ip := 0, controlStack := [.callFrame whirM2Blake3_R_ops 33 0],
               fnTable := [(ByteArray.mk #[0x81], whirM2Blake3_blob1)] }
    rfl hcfg (by simp [executionIsActive]) rfl rfl hdisj
  have hDisp := whirM2Blake3_blob1_dispatch
    { st0 with ops := whirM2Blake3_blob1_ops, ip := 396, controlStack := [.callFrame whirM2Blake3_R_ops 33 0],
               fnTable := whirM2Blake3_fnTable ++ [(ByteArray.mk #[0x81], whirM2Blake3_blob1)] }
    roleOps rfl hcfg (by simp [executionIsActive]) rfl rfl hasWhirM2Blake3Table_after_R hidx hdecRole
  have hR := runsTo_trans r0 (runsTo_trans r1 (runsTo_trans r2 (runsTo_trans r3 (runsTo_trans r4
    (runsTo_trans rLoop (runsTo_trans r14 (runsTo_trans r15 (runsTo_trans r16 (runsTo_trans r17
    (runsTo_trans r18 (runsTo_trans r19 (runsTo_trans r20 (runsTo_trans r21 (runsTo_trans r22
    (runsTo_trans r23 (runsTo_trans r24 (runsTo_trans r25 (runsTo_trans r26 (runsTo_trans r27
    (runsTo_trans r28 (runsTo_trans r29 (runsTo_trans r30 (runsTo_trans r31 r32)))))))))))))))))))))))
  exact runsTo_trans (runsTo_trans hR hInst) hDisp

/-! ## Section 3: Canonical Base-Field Unpack `fn79` (`UNP_F`, id `0x86`, 7 ops) + Bidirectional `iff` -/

theorem cert_m2_fn79_UNP_F :
    FnSpec m2FnOps_79 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 7 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 8 ∧
        FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, bs, rest, hbsSz, hcanon, rfl, rfl⟩
  let v : Int := Int.ofNat (decodeNatLE bs.data.toList)
  have hvFit : FitsNum v := fitsNum_canon hcanon
  have hcatSz : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
    rw [p3_ba_data_append, Array.size_append]; change bs.size + 1 = 9; omega
  have hdec : decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = v :=
    decodeScriptNum_append_zero bs
  have hlt : decide (v < P) = true := decide_eq_true hcanon.2
  let st0 : VmState := {
    ops := m2FnOps_79, ip := 0, codeSep := cs, stack := bs :: rest, altStack := altOut,
    controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have s0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  have s1 := step1_cat { st0 with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
    bs (ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s2 := step1_bin2num { st0 with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
    (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega) (by rw [hdec]; exact hvFit)
  rw [hdec] at s2
  have s3 := step1_dup { st0 with stack := encodeScriptNum v :: rest, ip := 3 }
    (encodeScriptNum v) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_push { st0 with stack := encodeScriptNum v :: encodeScriptNum v :: rest, ip := 4 }
    (.direct 9) pGoldilocksBytes
    rfl hcfg hact (by dsimp [st0]; decide) rfl (by decide) (by decide)
  rw [← encodeScriptNum_pGoldilocks] at s4
  have s5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum v :: encodeScriptNum v :: rest, ip := 5 }
    v P (encodeScriptNum v :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvFit fitsNum_P rfl
  rw [hlt] at s5
  have s6 := step1_verify { st0 with stack := encodeBool true :: encodeScriptNum v :: rest, ip := 6 }
    (encodeBool true) (encodeScriptNum v :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl (by decide)
  exact runsTo_trans s0 (runsTo_trans s1 (runsTo_trans s2 (runsTo_trans s3 (runsTo_trans s4 (runsTo_trans s5 s6)))))

theorem cert_m2_fn79_UNP_F_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray))
    (bs : ByteArray) (hbsSz : bs.size = 8) (rest : List ByteArray)
    (fuel : Nat) (hfuel : fuel ≥ 7) :
    let st0 : VmState := {
      ops := m2FnOps_79, ip := 0, codeSep := 0, stack := bs :: rest, altStack := [],
      controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = encodeScriptNum (Int.ofNat (decodeNatLE bs.data.toList)) :: rest) ↔
      FpCanon (Int.ofNat (decodeNatLE bs.data.toList)) := by
  intro st0 fin
  let v : Int := Int.ofNat (decodeNatLE bs.data.toList)
  constructor
  · intro ⟨hok, _⟩
    have hvNn : 0 ≤ v := Int.ofNat_nonneg _
    have hlt64 : decodeNatLE bs.data.toList < 256 ^ 8 := by
      have h := decodeNatLE_lt_256_pow bs.data.toList
      have hlen : bs.data.toList.length = 8 := hbsSz
      rw [hlen] at h; exact h
    have hvFit : FitsNum v := fitsNum_small (decodeNatLE bs.data.toList) (by
      have : 256 ^ 8 < 256 ^ 10 := by decide
      omega)
    have hcatSz : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
      rw [p3_ba_data_append, Array.size_append]; change bs.size + 1 = 9; omega
    have hdec : decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = v := decodeScriptNum_append_zero bs
    have hact0 : executionIsActive ([] : List ControlEntry) = true := rfl
    have s0 := step1_push st0 (.direct 1) (ByteArray.mk #[0x00]) rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
    have s1 := step1_cat { st0 with stack := ByteArray.mk #[0x00] :: bs :: rest, ip := 1 }
      bs (ByteArray.mk #[0x00]) rest rfl hcfg hact0 (by dsimp [st0]; decide) rfl rfl (by omega)
    have s2 := step1_bin2num { st0 with stack := (bs ++ ByteArray.mk #[0x00]) :: rest, ip := 2 }
      (bs ++ ByteArray.mk #[0x00]) rest rfl hcfg hact0 (by dsimp [st0]; decide) rfl rfl (by omega) (by rw [hdec]; exact hvFit)
    rw [hdec] at s2
    have s3 := step1_dup { st0 with stack := encodeScriptNum v :: rest, ip := 3 }
      (encodeScriptNum v) rest rfl hact0 (by dsimp [st0]; decide) rfl rfl
    have s4 := step1_push { st0 with stack := encodeScriptNum v :: encodeScriptNum v :: rest, ip := 4 }
      (.direct 9) pGoldilocksBytes
      rfl hcfg hact0 (by dsimp [st0]; decide) rfl (by decide) (by decide)
    rw [← encodeScriptNum_pGoldilocks] at s4
    have s5 := step1_lt { st0 with stack := encodeScriptNum P :: encodeScriptNum v :: encodeScriptNum v :: rest, ip := 5 }
      v P (encodeScriptNum v :: rest) rfl hcfg hact0 (by dsimp [st0]; decide) rfl hvFit fitsNum_P rfl
    have p6 : RunsTo 6 st0 { st0 with stack := encodeBool (decide (v < P)) :: encodeScriptNum v :: rest, ip := 6 } :=
      runsTo_trans s0 (runsTo_trans s1 (runsTo_trans s2 (runsTo_trans s3 (runsTo_trans s4 s5))))
    have hrun6 := p6 (fuel - 6)
    rw [show 6 + (fuel - 6) = fuel by omega] at hrun6
    change (runLoop fuel st0).error = none at hok
    rw [hrun6] at hok
    by_cases hvLt : v < P
    · exact ⟨hvNn, hvLt⟩
    · have hbf : decide (v < P) = false := decide_eq_false hvLt
      rw [hbf] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 6 < m2FnOps_79.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: encodeScriptNum v :: rest, ip := 6 } .opVerify =
          fail { st0 with stack := encodeBool false :: encodeScriptNum v :: rest, ip := 6 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact0, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      rw [hfail, runLoop_error f' _ .failedVerify rfl] at hok
      simp [fail] at hok
  · intro hcanon
    have hfull := cert_m2_fn79_UNP_F tx idx cfg fn (bs :: rest) [] 7
      (encodeScriptNum v :: rest) [] fn
      ⟨hcfg, rfl, rfl, rfl, bs, rest, hbsSz, hcanon, rfl, rfl⟩ 0 [] rfl (fuel - 7)
    rw [show 7 + (fuel - 7) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 7) { st0 with stack := encodeScriptNum v :: rest, ip := 7 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

end CashVM.WhirM2Blake3Cert
