import CashVM.Hoare
import CashVM.HoareStep
import CashVM.WhirD13CertBase

/-!
# CashVM.MiniVmV2Bisim

Pure-kernel step-for-step `OP_INVOKE` function-ID remapping bisimulation theorem (`bisim_fnSpec`)
for CashVM (**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**).

If two decoded CashVM opcode arrays `ops1, ops2` are identical everywhere except at matched
`(push id1, OP_INVOKE)` ↔ `(push id2, OP_INVOKE)` call sites (with neither containing
`OP_ACTIVEBYTECODE` or `OP_DEFINE`, and never jumping directly onto `OP_INVOKE`), and every
mapped callee `(id1, id2)` resolves in `(fn1, fn2)` to recursively bisimilar decoded bodies,
then ANY `RunsTo cost` judgment proved on `(ops1, fn1)` transports with the **EXACT SAME
`cost`, `stack`, `altStack`, and `error = none`** to `(ops2, fn2)`!
-/

namespace CashVM.MiniVmV2Bisim

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirD13Cert

/-! ## Section 1: O(1)-Compile Propositional `Opcode` Equality via Tag+Payload Retract -/

def opcodeRepr : Opcode → Nat × Option (PushKind × ByteArray) × Nat
  | .push k d => (0, some (k, d), 0)
  | .op1Negate => (1, none, 0)
  | .opSmallInt n => (2, none, n)
  | .opNop => (3, none, 0)
  | .opIf => (4, none, 0)
  | .opNotIf => (5, none, 0)
  | .opBegin => (6, none, 0)
  | .opUntil => (7, none, 0)
  | .opElse => (8, none, 0)
  | .opEndIf => (9, none, 0)
  | .opVerify => (10, none, 0)
  | .opReturn => (11, none, 0)
  | .opToAltStack => (12, none, 0)
  | .opFromAltStack => (13, none, 0)
  | .op2Drop => (14, none, 0)
  | .op2Dup => (15, none, 0)
  | .op3Dup => (16, none, 0)
  | .op2Over => (17, none, 0)
  | .op2Rot => (18, none, 0)
  | .op2Swap => (19, none, 0)
  | .opIfDup => (20, none, 0)
  | .opDepth => (21, none, 0)
  | .opDrop => (22, none, 0)
  | .opDup => (23, none, 0)
  | .opNip => (24, none, 0)
  | .opOver => (25, none, 0)
  | .opPick => (26, none, 0)
  | .opRoll => (27, none, 0)
  | .opRot => (28, none, 0)
  | .opSwap => (29, none, 0)
  | .opTuck => (30, none, 0)
  | .opCat => (31, none, 0)
  | .opSplit => (32, none, 0)
  | .opNum2Bin => (33, none, 0)
  | .opBin2Num => (34, none, 0)
  | .opSize => (35, none, 0)
  | .opReverseBytes => (36, none, 0)
  | .opInvert => (37, none, 0)
  | .opAnd => (38, none, 0)
  | .opOr => (39, none, 0)
  | .opXor => (40, none, 0)
  | .opEqual => (41, none, 0)
  | .opEqualVerify => (42, none, 0)
  | .opLShiftNum => (43, none, 0)
  | .opRShiftNum => (44, none, 0)
  | .opLShiftBin => (45, none, 0)
  | .opRShiftBin => (46, none, 0)
  | .opDefine => (47, none, 0)
  | .opInvoke => (48, none, 0)
  | .op1Add => (49, none, 0)
  | .op1Sub => (50, none, 0)
  | .opNegate => (51, none, 0)
  | .opAbs => (52, none, 0)
  | .opNot => (53, none, 0)
  | .op0NotEqual => (54, none, 0)
  | .opAdd => (55, none, 0)
  | .opSub => (56, none, 0)
  | .opMul => (57, none, 0)
  | .opDiv => (58, none, 0)
  | .opMod => (59, none, 0)
  | .opBoolAnd => (60, none, 0)
  | .opBoolOr => (61, none, 0)
  | .opNumEqual => (62, none, 0)
  | .opNumEqualVerify => (63, none, 0)
  | .opNumNotEqual => (64, none, 0)
  | .opLessThan => (65, none, 0)
  | .opGreaterThan => (66, none, 0)
  | .opLessThanOrEqual => (67, none, 0)
  | .opGreaterThanOrEqual => (68, none, 0)
  | .opMin => (69, none, 0)
  | .opMax => (70, none, 0)
  | .opWithin => (71, none, 0)
  | .opSha256 => (72, none, 0)
  | .opHash256 => (73, none, 0)
  | .opCodeSeparator => (74, none, 0)
  | .opInputIndex => (75, none, 0)
  | .opActiveBytecode => (76, none, 0)
  | .opTxVersion => (77, none, 0)
  | .opTxInputCount => (78, none, 0)
  | .opTxOutputCount => (79, none, 0)
  | .opTxLocktime => (80, none, 0)
  | .opUtxoValue => (81, none, 0)
  | .opUtxoBytecode => (82, none, 0)
  | .opOutpointTxHash => (83, none, 0)
  | .opOutpointIndex => (84, none, 0)
  | .opInputBytecode => (85, none, 0)
  | .opInputSequenceNumber => (86, none, 0)
  | .opOutputValue => (87, none, 0)
  | .opOutputBytecode => (88, none, 0)
  | .opUtxoTokenCategory => (89, none, 0)
  | .opUtxoTokenCommitment => (90, none, 0)
  | .opUtxoTokenAmount => (91, none, 0)
  | .opOutputTokenCategory => (92, none, 0)
  | .opOutputTokenCommitment => (93, none, 0)
  | .opOutputTokenAmount => (94, none, 0)
  | .opUnknown b => (95, none, b.toNat)

def ofOpcodeRepr : Nat × Option (PushKind × ByteArray) × Nat → Option Opcode
  | (0, some (k, d), 0) => some (.push k d)
  | (1, none, 0) => some .op1Negate
  | (2, none, n) => some (.opSmallInt n)
  | (3, none, 0) => some .opNop
  | (4, none, 0) => some .opIf
  | (5, none, 0) => some .opNotIf
  | (6, none, 0) => some .opBegin
  | (7, none, 0) => some .opUntil
  | (8, none, 0) => some .opElse
  | (9, none, 0) => some .opEndIf
  | (10, none, 0) => some .opVerify
  | (11, none, 0) => some .opReturn
  | (12, none, 0) => some .opToAltStack
  | (13, none, 0) => some .opFromAltStack
  | (14, none, 0) => some .op2Drop
  | (15, none, 0) => some .op2Dup
  | (16, none, 0) => some .op3Dup
  | (17, none, 0) => some .op2Over
  | (18, none, 0) => some .op2Rot
  | (19, none, 0) => some .op2Swap
  | (20, none, 0) => some .opIfDup
  | (21, none, 0) => some .opDepth
  | (22, none, 0) => some .opDrop
  | (23, none, 0) => some .opDup
  | (24, none, 0) => some .opNip
  | (25, none, 0) => some .opOver
  | (26, none, 0) => some .opPick
  | (27, none, 0) => some .opRoll
  | (28, none, 0) => some .opRot
  | (29, none, 0) => some .opSwap
  | (30, none, 0) => some .opTuck
  | (31, none, 0) => some .opCat
  | (32, none, 0) => some .opSplit
  | (33, none, 0) => some .opNum2Bin
  | (34, none, 0) => some .opBin2Num
  | (35, none, 0) => some .opSize
  | (36, none, 0) => some .opReverseBytes
  | (37, none, 0) => some .opInvert
  | (38, none, 0) => some .opAnd
  | (39, none, 0) => some .opOr
  | (40, none, 0) => some .opXor
  | (41, none, 0) => some .opEqual
  | (42, none, 0) => some .opEqualVerify
  | (43, none, 0) => some .opLShiftNum
  | (44, none, 0) => some .opRShiftNum
  | (45, none, 0) => some .opLShiftBin
  | (46, none, 0) => some .opRShiftBin
  | (47, none, 0) => some .opDefine
  | (48, none, 0) => some .opInvoke
  | (49, none, 0) => some .op1Add
  | (50, none, 0) => some .op1Sub
  | (51, none, 0) => some .opNegate
  | (52, none, 0) => some .opAbs
  | (53, none, 0) => some .opNot
  | (54, none, 0) => some .op0NotEqual
  | (55, none, 0) => some .opAdd
  | (56, none, 0) => some .opSub
  | (57, none, 0) => some .opMul
  | (58, none, 0) => some .opDiv
  | (59, none, 0) => some .opMod
  | (60, none, 0) => some .opBoolAnd
  | (61, none, 0) => some .opBoolOr
  | (62, none, 0) => some .opNumEqual
  | (63, none, 0) => some .opNumEqualVerify
  | (64, none, 0) => some .opNumNotEqual
  | (65, none, 0) => some .opLessThan
  | (66, none, 0) => some .opGreaterThan
  | (67, none, 0) => some .opLessThanOrEqual
  | (68, none, 0) => some .opGreaterThanOrEqual
  | (69, none, 0) => some .opMin
  | (70, none, 0) => some .opMax
  | (71, none, 0) => some .opWithin
  | (72, none, 0) => some .opSha256
  | (73, none, 0) => some .opHash256
  | (74, none, 0) => some .opCodeSeparator
  | (75, none, 0) => some .opInputIndex
  | (76, none, 0) => some .opActiveBytecode
  | (77, none, 0) => some .opTxVersion
  | (78, none, 0) => some .opTxInputCount
  | (79, none, 0) => some .opTxOutputCount
  | (80, none, 0) => some .opTxLocktime
  | (81, none, 0) => some .opUtxoValue
  | (82, none, 0) => some .opUtxoBytecode
  | (83, none, 0) => some .opOutpointTxHash
  | (84, none, 0) => some .opOutpointIndex
  | (85, none, 0) => some .opInputBytecode
  | (86, none, 0) => some .opInputSequenceNumber
  | (87, none, 0) => some .opOutputValue
  | (88, none, 0) => some .opOutputBytecode
  | (89, none, 0) => some .opUtxoTokenCategory
  | (90, none, 0) => some .opUtxoTokenCommitment
  | (91, none, 0) => some .opUtxoTokenAmount
  | (92, none, 0) => some .opOutputTokenCategory
  | (93, none, 0) => some .opOutputTokenCommitment
  | (94, none, 0) => some .opOutputTokenAmount
  | (95, none, n) => some (.opUnknown (UInt8.ofNat n))
  | _ => none

private theorem ofOpcodeRepr_left (o : Opcode) : ofOpcodeRepr (opcodeRepr o) = some o := by
  cases o with
  | opUnknown b =>
    dsimp only [opcodeRepr, ofOpcodeRepr]
    exact congrArg (fun x => some (Opcode.opUnknown x)) (@UInt8.ofNat_toNat b)
  | _ => rfl

def opcodeEq (a b : Opcode) : Bool :=
  opcodeRepr a == opcodeRepr b

theorem opcodeEq_eq {a b : Opcode} (h : opcodeEq a b = true) : a = b := by
  have heq : opcodeRepr a = opcodeRepr b := beq_iff_eq.mp h
  have h1 := congrArg ofOpcodeRepr heq
  rw [ofOpcodeRepr_left, ofOpcodeRepr_left] at h1
  exact Option.some.inj h1

def isInvokeOp : Opcode → Bool
  | .opInvoke => true
  | _ => false

def isSafeSameOp : Opcode → Bool
  | .opInvoke => false
  | .opDefine => false
  | .opActiveBytecode => false
  | .opCodeSeparator => false
  | _ => true

def isNoTxOp : Opcode → Bool
  | .opTxVersion => false
  | .opTxInputCount => false
  | .opTxOutputCount => false
  | .opTxLocktime => false
  | .opUtxoValue => false
  | .opUtxoBytecode => false
  | .opOutpointTxHash => false
  | .opOutpointIndex => false
  | .opInputBytecode => false
  | .opInputSequenceNumber => false
  | .opOutputValue => false
  | .opOutputBytecode => false
  | .opUtxoTokenCategory => false
  | .opUtxoTokenCommitment => false
  | .opUtxoTokenAmount => false
  | .opOutputTokenCategory => false
  | .opOutputTokenCommitment => false
  | .opOutputTokenAmount => false
  | _ => true

def pushIdOf : Opcode → Option ByteArray
  | .push .op0 bs => if bs == ByteArray.empty then some ByteArray.empty else none
  | .push (.direct n) bs =>
    if isMinimalPush (.direct n) bs && decide (bs.size ≤ 7) then some bs else none
  | .opSmallInt n =>
    if decide (1 ≤ n ∧ n ≤ 16) then some (ByteArray.mk #[UInt8.ofNat n]) else none
  | _ => none

private theorem smallInt_encode_id (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
  all_goals
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
              n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem stepOne_pushId (st : VmState) (op : Opcode) (id : ByteArray)
    (hcfg : OkCfg st.cfg) (hpush : pushIdOf op = some id) :
    stepOne st op =
      if executionIsActive st.controlStack then
        { st with stack := id :: st.stack, ip := st.ip + 1 }
      else
        { st with ip := st.ip + 1 } := by
  cases op with
  | push pk bs =>
    cases pk with
    | op0 =>
      simp only [pushIdOf] at hpush
      split at hpush
      · rename_i heq
        have hbs : bs = ByteArray.empty := beq_iff_eq.mp heq
        have hid : id = ByteArray.empty := (Option.some.inj hpush).symm
        subst hbs; subst hid
        unfold stepOne stepActive
        by_cases ha : executionIsActive st.controlStack = true
        · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush,
                     show st.cfg.requireMinimalEncoding = true from hcfg.1]
          exact pushChecked_okCfg hcfg (by decide) _
        · simp [ha]
      · cases hpush
    | direct n =>
      simp only [pushIdOf] at hpush
      split at hpush
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hid : id = bs := (Option.some.inj hpush).symm
        subst hid
        unfold stepOne stepActive
        by_cases ha : executionIsActive st.controlStack = true
        · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond.1,
                     show st.cfg.requireMinimalEncoding = true from hcfg.1]
          exact pushChecked_okCfg hcfg (by change id.size ≤ 10000; omega) _
        · simp [ha]
      · cases hpush
    | pushData1 => simp [pushIdOf] at hpush
    | pushData2 => simp [pushIdOf] at hpush
    | pushData4 => simp [pushIdOf] at hpush
  | opSmallInt n =>
    simp only [pushIdOf] at hpush
    split at hpush
    · rename_i hcond
      simp only [decide_eq_true_eq] at hcond
      have hid : id = ByteArray.mk #[UInt8.ofNat n] := (Option.some.inj hpush).symm
      subst hid
      unfold stepOne stepActive
      by_cases ha : executionIsActive st.controlStack = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [smallInt_encode_id n hcond.1 hcond.2]
      · simp [ha]
    · cases hpush
  | _ => simp [pushIdOf] at hpush

/-! ## Section 2: Decidable Checker `checkOpsRemap` & Soundness -/

def notInvokeAt (ops : Array Opcode) (i : Nat) : Bool :=
  match ops[i]? with
  | some .opInvoke => false
  | _ => true

def checkOpsRemapAux (idMap : List (ByteArray × ByteArray)) (ops1 ops2 : Array Opcode) :
    Nat → Nat → Bool
  | _, 0 => true
  | i, fuel + 1 =>
    if i ≥ ops1.size then true
    else
      match ops1[i]?, ops2[i]? with
      | some o1, some o2 =>
        if isInvokeOp (ops1.getD (i + 1) .opNop) && (i + 1 < ops1.size) then
          match pushIdOf o1, pushIdOf o2, ops2[i + 1]? with
          | some id1, some id2, some .opInvoke =>
            idMap.any (fun p => p.1 == id1 && p.2 == id2) &&
            notInvokeAt ops1 (i + 2) &&
            checkOpsRemapAux idMap ops1 ops2 (i + 2) fuel
          | _, _, _ => false
        else
          opcodeEq o1 o2 && isSafeSameOp o1 &&
          (if opcodeEq o1 .opBegin then notInvokeAt ops1 (i + 1) else true) &&
          checkOpsRemapAux idMap ops1 ops2 (i + 1) fuel
      | _, _ => false

/-- Decidable pure-kernel checker verifying that `ops1` and `ops2` are step-for-step
    bisimilar under function-ID remapping `idMap`. -/
def checkOpsRemap (idMap : List (ByteArray × ByteArray)) (ops1 ops2 : Array Opcode) : Bool :=
  (ops1.size == ops2.size) && notInvokeAt ops1 0 &&
  checkOpsRemapAux idMap ops1 ops2 0 ops1.size

/-- Pointwise semantic invariant guaranteed by `checkOpsRemap idMap ops1 ops2 = true`. -/
def OpsRemapInv (idMap : List (ByteArray × ByteArray)) (ops1 ops2 : Array Opcode) : Prop :=
  ops1.size = ops2.size ∧
  notInvokeAt ops1 0 = true ∧
  ∀ i : Nat, (hi : i < ops1.size) → (hi2 : i < ops2.size) →
    notInvokeAt ops1 i = true →
    (∃ (id1 id2 : ByteArray) (h1 : i + 1 < ops1.size) (h2 : i + 1 < ops2.size),
        pushIdOf (ops1[i]'hi) = some id1 ∧
        pushIdOf (ops2[i]'hi2) = some id2 ∧
        ops1[i + 1]'h1 = .opInvoke ∧
        ops2[i + 1]'h2 = .opInvoke ∧
        (id1, id2) ∈ idMap ∧
        notInvokeAt ops1 (i + 2) = true) ∨
    (ops1[i]'hi = ops2[i]'hi2 ∧
     isSafeSameOp (ops1[i]'hi) = true ∧
     notInvokeAt ops1 (i + 1) = true)

private theorem notInvokeAt_iff (ops : Array Opcode) (i : Nat) :
    notInvokeAt ops i = true ↔ ops[i]? ≠ some .opInvoke := by
  unfold notInvokeAt
  cases h : ops[i]? with
  | none => simp
  | some o => cases o <;> simp

private theorem checkOpsRemapAux_sound (idMap : List (ByteArray × ByteArray))
    (ops1 ops2 : Array Opcode) (hsz : ops1.size = ops2.size) :
    ∀ (fuel start : Nat),
      ops1.size - start ≤ fuel →
      checkOpsRemapAux idMap ops1 ops2 start fuel = true →
      ∀ i : Nat, start ≤ i → (hi : i < ops1.size) → (hi2 : i < ops2.size) → notInvokeAt ops1 i = true →
        (∃ (id1 id2 : ByteArray) (h1 : i + 1 < ops1.size) (h2 : i + 1 < ops2.size),
            pushIdOf (ops1[i]'hi) = some id1 ∧
            pushIdOf (ops2[i]'hi2) = some id2 ∧
            ops1[i + 1]'h1 = .opInvoke ∧
            ops2[i + 1]'h2 = .opInvoke ∧
            (id1, id2) ∈ idMap ∧
            notInvokeAt ops1 (i + 2) = true) ∨
        (ops1[i]'hi = ops2[i]'hi2 ∧
         isSafeSameOp (ops1[i]'hi) = true ∧
         notInvokeAt ops1 (i + 1) = true) := by
  intro fuel
  induction fuel with
  | zero => intro start hle _ i hsi hi _ _; omega
  | succ f ih =>
    intro start hle hchk i hsi hi hi2 hni
    unfold checkOpsRemapAux at hchk
    have hltStart : ¬ (start ≥ ops1.size) := by omega
    simp only [hltStart, ↓reduceIte] at hchk
    have hget1 : ops1[start]? = some (ops1[start]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    have hget2 : ops2[start]? = some (ops2[start]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    rw [hget1, hget2] at hchk
    dsimp only at hchk
    split at hchk
    · rename_i hinvNext
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hinvNext
      obtain ⟨hinvOp, hltNext⟩ := hinvNext
      have hop1Next : ops1[start + 1]'hltNext = .opInvoke := by
        have hgd : ops1.getD (start + 1) .opNop = ops1[start + 1]'hltNext := by simp [Array.getD, hltNext]
        rw [hgd] at hinvOp
        cases h : ops1[start + 1]'hltNext <;> simp [h, isInvokeOp] at hinvOp ⊢
      cases hp1 : pushIdOf (ops1[start]'(by omega)) with
      | none => rw [hp1] at hchk; cases hchk
      | some id1 =>
        cases hp2 : pushIdOf (ops2[start]'(by omega)) with
        | none => rw [hp1, hp2] at hchk; cases hchk
        | some id2 =>
          cases h2next : ops2[start + 1]? with
          | none => rw [hp1, hp2, h2next] at hchk; cases hchk
          | some o2n =>
            cases o2n with
            | opInvoke =>
              rw [hp1, hp2, h2next] at hchk
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨⟨hany, hni2⟩, hrec⟩ := hchk
              have hmem : (id1, id2) ∈ idMap := by
                rcases List.any_eq_true.mp hany with ⟨⟨a, b⟩, hm, hab⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hab
                rw [← hab.1, ← hab.2]; exact hm
              have hltNext2 : start + 1 < ops2.size := by omega
              have hop2Next : ops2[start + 1]'hltNext2 = .opInvoke := by
                have h2g : ops2[start + 1]? = some (ops2[start + 1]'hltNext2) := Array.getElem?_eq_getElem hltNext2
                rw [h2next] at h2g; exact (Option.some.inj h2g).symm
              by_cases his : i = start
              · subst his
                exact Or.inl ⟨id1, id2, hltNext, hltNext2, hp1, hp2, hop1Next, hop2Next, hmem, hni2⟩
              · have hne1 : i ≠ start + 1 := by
                  intro hEq; subst hEq
                  rw [notInvokeAt_iff, Array.getElem?_eq_getElem hltNext, hop1Next] at hni
                  exact hni rfl
                exact ih (start + 2) (by omega) hrec i (by omega) hi hi2 hni
            | _ => rw [hp1, hp2, h2next] at hchk; cases hchk
    · rename_i hnotInvNext
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨heq, hsafe⟩, hbeg⟩, hrec⟩ := hchk
      have hopEq := opcodeEq_eq heq
      have hni1 : notInvokeAt ops1 (start + 1) = true := by
        rw [notInvokeAt_iff]
        intro hEq
        have hlt1 : start + 1 < ops1.size := by
          apply Classical.byContradiction; intro hge
          rw [Array.getElem?_eq_none (by omega)] at hEq; cases hEq
        have hgd : ops1.getD (start + 1) .opNop = .opInvoke := by
          simp only [Array.getD, hlt1, ↓reduceDIte]
          have h1g := Array.getElem?_eq_getElem hlt1
          rw [hEq] at h1g; exact (Option.some.inj h1g).symm
        have htrue : (isInvokeOp (ops1.getD (start + 1) .opNop) && decide (start + 1 < ops1.size)) = true := by
          rw [hgd]; simp [isInvokeOp, hlt1]
        exact hnotInvNext htrue
      by_cases his : i = start
      · subst his
        exact Or.inr ⟨hopEq, hsafe, hni1⟩
      · exact ih (start + 1) (by omega) hrec i (by omega) hi hi2 hni

theorem checkOpsRemap_sound {idMap : List (ByteArray × ByteArray)} {ops1 ops2 : Array Opcode}
    (h : checkOpsRemap idMap ops1 ops2 = true) :
    OpsRemapInv idMap ops1 ops2 := by
  unfold checkOpsRemap at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hsz, hni0⟩, haux⟩ := h
  exact ⟨hsz, hni0, fun i hi hi2 hni => checkOpsRemapAux_sound idMap ops1 ops2 hsz ops1.size 0 (by omega) haux i (Nat.zero_le i) hi hi2 hni⟩

/-- Byte-identical safe opcode array without any `OP_INVOKE`/`OP_DEFINE`/`OP_ACTIVEBYTECODE`
    satisfies `OpsRemapInv idMap ops ops` for ANY `idMap`! -/
theorem opsRemapInv_of_safe_noInvoke (idMap : List (ByteArray × ByteArray)) (ops : Array Opcode)
    (hsafe : ops.all isSafeSameOp = true) :
    OpsRemapInv idMap ops ops := by
  have hall : ∀ (i : Nat) (hi : i < ops.size), isSafeSameOp (ops[i]'hi) = true := by
    rw [Array.all_eq_true] at hsafe; exact hsafe
  have hni : ∀ j : Nat, notInvokeAt ops j = true := by
    intro j
    rw [notInvokeAt_iff]
    intro hEq
    have hlt : j < ops.size := by
      apply Classical.byContradiction; intro hge
      rw [Array.getElem?_eq_none (by omega)] at hEq; cases hEq
    have hget := Array.getElem?_eq_getElem hlt
    rw [hEq] at hget
    have hj := hall j hlt
    rw [(Option.some.inj hget).symm] at hj
    cases hj
  exact ⟨rfl, hni 0, fun i hi _ _ => Or.inr ⟨rfl, hall i hi, hni (i + 1)⟩⟩

/-- Monotonicity of `OpsRemapInv` in `idMap`: check each function against only its own callees! -/
theorem opsRemapInv_mono {m1 m2 : List (ByteArray × ByteArray)} {ops1 ops2 : Array Opcode}
    (hsub : ∀ p ∈ m1, p ∈ m2) (h : OpsRemapInv m1 ops1 ops2) :
    OpsRemapInv m2 ops1 ops2 := by
  refine ⟨h.1, h.2.1, fun i hi hi2 hni => ?_⟩
  rcases h.2.2 i hi hi2 hni with ⟨id1, id2, h1, h2, hp1, hp2, ho1, ho2, hmem, hni2⟩ | hsame
  · exact Or.inl ⟨id1, id2, h1, h2, hp1, hp2, ho1, ho2, hsub _ hmem, hni2⟩
  · exact Or.inr hsame

private def listHeadNotInvoke : List Opcode → Bool
  | .opInvoke :: _ => false
  | _ => true

/-- Single-pass O(N) list-based checker for `OpsRemapInv`. -/
def checkOpsRemapListAux (idMap : List (ByteArray × ByteArray)) :
    List Opcode → List Opcode → Bool
  | [], [] => true
  | o1 :: t1, o2 :: t2 =>
    match t1, t2 with
    | o1' :: r1, o2' :: r2 =>
      if isInvokeOp o1' then
        if isInvokeOp o2' then
          match pushIdOf o1, pushIdOf o2 with
          | some id1, some id2 =>
            idMap.any (fun p => p.1 == id1 && p.2 == id2) &&
            listHeadNotInvoke r1 &&
            checkOpsRemapListAux idMap r1 r2
          | _, _ => false
        else false
      else
        opcodeEq o1 o2 && isSafeSameOp o1 &&
        checkOpsRemapListAux idMap (o1' :: r1) (o2' :: r2)
    | [], [] =>
      opcodeEq o1 o2 && isSafeSameOp o1
    | _, _ => false
  | _, _ => false

def checkOpsRemapList (idMap : List (ByteArray × ByteArray)) (ops1 ops2 : Array Opcode) : Bool :=
  let l1 := ops1.toList
  let l2 := ops2.toList
  listHeadNotInvoke l1 && checkOpsRemapListAux idMap l1 l2

private theorem isInvokeOp_eq_true {o : Opcode} (h : isInvokeOp o = true) : o = .opInvoke := by
  cases o <;> simp [isInvokeOp] at h ⊢

private theorem isInvokeOp_eq_false {o : Opcode} (h : isInvokeOp o = false) : o ≠ .opInvoke := by
  intro heq; subst heq; cases h

private theorem listHeadNotInvoke_iff (l : List Opcode) :
    listHeadNotInvoke l = true ↔ l[0]? ≠ some .opInvoke := by
  cases l with
  | nil => simp [listHeadNotInvoke]
  | cons o r => cases o <;> simp [listHeadNotInvoke]

private theorem checkOpsRemapListAux_len (idMap : List (ByteArray × ByteArray)) :
    ∀ (n : Nat) (l1 l2 : List Opcode), l1.length = n → checkOpsRemapListAux idMap l1 l2 = true → l1.length = l2.length := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro l1 l2 hlen h
  cases l1 with
  | nil => cases l2 <;> simp [checkOpsRemapListAux] at h ⊢
  | cons o1 t1 =>
    cases l2 with
    | nil => simp [checkOpsRemapListAux] at h
    | cons o2 t2 =>
      cases t1 with
      | nil =>
        cases t2 with
        | nil => rfl
        | cons _ _ => simp [checkOpsRemapListAux] at h
      | cons o1' r1 =>
        cases t2 with
        | nil => simp [checkOpsRemapListAux] at h
        | cons o2' r2 =>
          simp only [checkOpsRemapListAux] at h
          cases hi1 : isInvokeOp o1' with
          | true =>
            simp only [hi1, ↓reduceIte] at h
            cases hi2 : isInvokeOp o2' with
            | false => simp [hi2] at h
            | true =>
              simp only [hi2, ↓reduceIte] at h
              cases hp1 : pushIdOf o1 <;> rw [hp1] at h
              · cases h
              · cases hp2 : pushIdOf o2 <;> rw [hp2] at h
                · cases h
                · simp only [Bool.and_eq_true] at h
                  have hrec := ih r1.length (by simp at hlen; omega) r1 r2 rfl h.2
                  simp [hrec]
          | false =>
            simp only [hi1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
            have hrec := ih (r1.length + 1) (by simp at hlen; omega) (o1' :: r1) (o2' :: r2) (by simp) h.2
            simp at hrec ⊢; omega

private theorem checkOpsRemapListAux_pointwise (idMap : List (ByteArray × ByteArray)) :
    ∀ (n : Nat) (l1 l2 : List Opcode),
      l1.length = n →
      checkOpsRemapListAux idMap l1 l2 = true →
      ∀ (i : Nat) (hi : i < l1.length) (hi2 : i < l2.length),
        l1[i]? ≠ some .opInvoke →
        (∃ (id1 id2 : ByteArray) (h1 : i + 1 < l1.length) (h2 : i + 1 < l2.length),
            pushIdOf (l1[i]'hi) = some id1 ∧
            pushIdOf (l2[i]'hi2) = some id2 ∧
            l1[i + 1]'h1 = .opInvoke ∧
            l2[i + 1]'h2 = .opInvoke ∧
            (id1, id2) ∈ idMap ∧
            l1[i + 2]? ≠ some .opInvoke) ∨
        (l1[i]'hi = l2[i]'hi2 ∧
         isSafeSameOp (l1[i]'hi) = true ∧
         l1[i + 1]? ≠ some .opInvoke) := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro l1 l2 hlen hchk i hi hi2 hni
  cases l1 with
  | nil => simp at hi
  | cons o1 t1 =>
    cases l2 with
    | nil => simp at hi2
    | cons o2 t2 =>
      cases t1 with
      | nil =>
        cases t2 with
        | nil =>
          simp only [checkOpsRemapListAux, Bool.and_eq_true] at hchk
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact Or.inr ⟨opcodeEq_eq hchk.1, hchk.2, by simp⟩
        | cons _ _ => simp [checkOpsRemapListAux] at hchk
      | cons o1' r1 =>
        cases t2 with
        | nil => simp [checkOpsRemapListAux] at hchk
        | cons o2' r2 =>
          simp only [checkOpsRemapListAux] at hchk
          cases hinv1 : isInvokeOp o1' with
          | true =>
            simp only [hinv1, ↓reduceIte] at hchk
            cases hinv2 : isInvokeOp o2' with
            | false => simp [hinv2] at hchk
            | true =>
              simp only [hinv2, ↓reduceIte] at hchk
              have ho1' : o1' = .opInvoke := isInvokeOp_eq_true hinv1
              have ho2' : o2' = .opInvoke := isInvokeOp_eq_true hinv2
              cases hp1 : pushIdOf o1 with
              | none => rw [hp1] at hchk; cases hchk
              | some id1 =>
                rw [hp1] at hchk
                cases hp2 : pushIdOf o2 with
                | none => rw [hp2] at hchk; cases hchk
                | some id2 =>
                  rw [hp2] at hchk
                  simp only [Bool.and_eq_true] at hchk
                  obtain ⟨⟨hany, hni2⟩, hrec⟩ := hchk
                  have hmem : (id1, id2) ∈ idMap := by
                    rcases List.any_eq_true.mp hany with ⟨⟨a, b⟩, hm, hab⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hab
                    rw [← hab.1, ← hab.2]; exact hm
                  cases i with
                  | zero =>
                    left
                    refine ⟨id1, id2, by simp, by simp, hp1, hp2, ho1', ho2', hmem, ?_⟩
                    exact (listHeadNotInvoke_iff r1).mp hni2
                  | succ j =>
                    cases j with
                    | zero => simp [ho1'] at hni
                    | succ k =>
                      have hres := ih r1.length (by simp at hlen; omega) r1 r2 rfl hrec k
                        (by simp at hi; omega) (by simp at hi2; omega) (by simpa using hni)
                      simpa using hres
          | false =>
            simp only [hinv1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            obtain ⟨⟨heq, hsafe⟩, hrec⟩ := hchk
            cases i with
            | zero =>
              right
              refine ⟨opcodeEq_eq heq, hsafe, ?_⟩
              simp [isInvokeOp_eq_false hinv1]
            | succ j =>
              have hres := ih (r1.length + 1) (by simp at hlen; omega) (o1' :: r1) (o2' :: r2) (by simp) hrec j
                (by simp at hi ⊢; omega) (by simp at hi2 ⊢; omega) (by simpa using hni)
              simpa using hres

theorem checkOpsRemapList_sound {idMap : List (ByteArray × ByteArray)} {ops1 ops2 : Array Opcode}
    (h : checkOpsRemapList idMap ops1 ops2 = true) :
    OpsRemapInv idMap ops1 ops2 := by
  unfold checkOpsRemapList at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h0, haux⟩ := h
  have hlen : ops1.size = ops2.size := by
    have := checkOpsRemapListAux_len idMap _ ops1.toList ops2.toList rfl haux
    simpa [Array.length_toList] using this
  have hni0 : notInvokeAt ops1 0 = true := by
    rw [notInvokeAt_iff]
    have h0' := (listHeadNotInvoke_iff ops1.toList).mp h0
    simpa [Array.getElem?_toList] using h0'
  refine ⟨hlen, hni0, fun i hi hi2 hni => ?_⟩
  have hni' : ops1.toList[i]? ≠ some .opInvoke := by
    have := (notInvokeAt_iff ops1 i).mp hni
    simpa [Array.getElem?_toList] using this
  have hpt := checkOpsRemapListAux_pointwise idMap _ ops1.toList ops2.toList rfl haux i
    (by simpa [Array.length_toList] using hi) (by simpa [Array.length_toList] using hi2) hni'
  rcases hpt with ⟨id1, id2, h1, h2, hp1, hp2, ho1, ho2, hmem, hni2⟩ | ⟨heq, hsafe, hni1⟩
  · left
    refine ⟨id1, id2, by simpa [Array.length_toList] using h1, by simpa [Array.length_toList] using h2,
      hp1, hp2, ho1, ho2, hmem, ?_⟩
    rw [notInvokeAt_iff]; simpa [Array.getElem?_toList] using hni2
  · right
    refine ⟨heq, hsafe, ?_⟩
    rw [notInvokeAt_iff]; simpa [Array.getElem?_toList] using hni1

theorem checkOpsRemapListAux_append (idMap : List (ByteArray × ByteArray)) :
    ∀ (n : Nat) (a1 a2 b1 b2 : List Opcode),
      a1.length = n →
      listHeadNotInvoke b1 = true →
      checkOpsRemapListAux idMap a1 a2 = true →
      checkOpsRemapListAux idMap b1 b2 = true →
      checkOpsRemapListAux idMap (a1 ++ b1) (a2 ++ b2) = true := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro a1 a2 b1 b2 hlen hb0 ha hb
  cases a1 with
  | nil =>
    cases a2 with
    | nil => simpa using hb
    | cons _ _ => simp [checkOpsRemapListAux] at ha
  | cons o1 t1 =>
    cases a2 with
    | nil => simp [checkOpsRemapListAux] at ha
    | cons o2 t2 =>
      cases t1 with
      | nil =>
        cases t2 with
        | nil =>
          simp only [checkOpsRemapListAux, Bool.and_eq_true] at ha
          cases b1 with
          | nil =>
            cases b2 with
            | nil => simp [checkOpsRemapListAux, ha]
            | cons _ _ => simp [checkOpsRemapListAux] at hb
          | cons bo1 bt1 =>
            cases b2 with
            | nil => simp [checkOpsRemapListAux] at hb
            | cons bo2 bt2 =>
              have hni : isInvokeOp bo1 = false := by
                cases bo1 <;> simp [listHeadNotInvoke, isInvokeOp] at hb0 ⊢
              simp [checkOpsRemapListAux, hni, ha.1, ha.2, hb]
        | cons _ _ => simp [checkOpsRemapListAux] at ha
      | cons o1' r1 =>
        cases t2 with
        | nil => simp [checkOpsRemapListAux] at ha
        | cons o2' r2 =>
          simp only [checkOpsRemapListAux] at ha
          cases hi1 : isInvokeOp o1' with
          | true =>
            simp only [hi1, ↓reduceIte] at ha
            cases hi2 : isInvokeOp o2' with
            | false => simp [hi2] at ha
            | true =>
              simp only [hi2, ↓reduceIte] at ha
              cases hp1 : pushIdOf o1 <;> rw [hp1] at ha
              · cases ha
              · cases hp2 : pushIdOf o2 <;> rw [hp2] at ha
                · cases ha
                · simp only [Bool.and_eq_true] at ha
                  have hniR : listHeadNotInvoke (r1 ++ b1) = true := by
                    cases r1 with
                    | nil => simpa using hb0
                    | cons x xs => rw [List.cons_append]; cases x <;> exact ha.1.2
                  have hrec := ih r1.length (by simp at hlen; omega) r1 r2 b1 b2 rfl hb0 ha.2 hb
                  simp only [List.cons_append, checkOpsRemapListAux, hi1, hi2, ↓reduceIte, hp1, hp2,
                             ha.1.1, hniR, hrec, Bool.and_self]
          | false =>
            simp only [hi1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha
            have hrec := ih (r1.length + 1) (by simp at hlen; omega) (o1' :: r1) (o2' :: r2) b1 b2 (by simp) hb0 ha.2 hb
            rw [List.cons_append, List.cons_append] at hrec
            simp only [List.cons_append, checkOpsRemapListAux, hi1, Bool.false_eq_true, ↓reduceIte,
                       ha.1.1, ha.1.2, hrec, Bool.and_self]

/-- Chunked `OpsRemapInv` verification: check `ops1` and `ops2` piece-by-piece with O(chunk)
    kernel reduction per chunk! -/
theorem opsRemapInv_of_chunks (idMap : List (ByteArray × ByteArray))
    (ops1 ops2 : Array Opcode) (c1 c2 : List (Array Opcode))
    (h1 : ops1.toList = (c1.map Array.toList).flatten)
    (h2 : ops2.toList = (c2.map Array.toList).flatten)
    (hlen : c1.length = c2.length)
    (hhead : ∀ a ∈ c1, listHeadNotInvoke a.toList = true)
    (hchk : ∀ (i : Nat) (hi1 : i < c1.length) (hi2 : i < c2.length),
      checkOpsRemapListAux idMap (c1[i]'hi1).toList (c2[i]'hi2).toList = true) :
    OpsRemapInv idMap ops1 ops2 := by
  have hall : listHeadNotInvoke (c1.map Array.toList).flatten = true ∧
              checkOpsRemapListAux idMap (c1.map Array.toList).flatten (c2.map Array.toList).flatten = true := by
    clear h1 h2 ops1 ops2
    induction c1 generalizing c2 with
    | nil =>
      cases c2 with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp at hlen
    | cons a1 r1 ih =>
      cases c2 with
      | nil => simp at hlen
      | cons a2 r2 =>
        have ha1 := hhead a1 (by simp)
        have hch0 := hchk 0 (by simp) (by simp)
        have ⟨hhr, hcr⟩ := ih r2 (by simp at hlen; exact hlen)
          (fun x hx => hhead x (by simp [hx]))
          (fun i hi1 hi2 => hchk (i + 1) (by simp; omega) (by simp; omega))
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.flatten_cons]
          cases h : a1.toList with
          | nil => simpa using hhr
          | cons x xs => rw [h] at ha1; rw [List.cons_append]; cases x <;> exact ha1
        · simp only [List.map_cons, List.flatten_cons]
          exact checkOpsRemapListAux_append idMap _ a1.toList a2.toList _ _ rfl hhr hch0 hcr
  apply checkOpsRemapList_sound
  unfold checkOpsRemapList
  dsimp only
  rw [h1, h2, hall.1, hall.2]; rfl

/-! ## Section 3: Self-Contained Control-Stack & Unwind Bisimulation -/

/-- Bisimulation relation on inner control stacks, carrying loop-target safety and root frame internally. -/
inductive CtrlRel (R : Array Opcode → Array Opcode → Prop) (root2 : Array Opcode) (rootCs : Nat) :
    Array Opcode → Array Opcode → Nat → List ControlEntry → List ControlEntry → Prop where
  | nil {o1} : CtrlRel R root2 rootCs o1 root2 rootCs [] []
  | cond {o1 o2 cs} (b : Bool) {c1 c2} :
      CtrlRel R root2 rootCs o1 o2 cs c1 c2 →
      CtrlRel R root2 rootCs o1 o2 cs (.cond b :: c1) (.cond b :: c2)
  | loop {o1 o2 cs} (startIp : Nat) (inact : Bool) {c1 c2} :
      (inact = false → notInvokeAt o1 (startIp + 1) = true ∧ startIp + 1 ≤ o1.size) →
      (inact = true → executionIsActive c1 = false) →
      CtrlRel R root2 rootCs o1 o2 cs c1 c2 →
      CtrlRel R root2 rootCs o1 o2 cs (.loop startIp inact :: c1) (.loop startIp inact :: c2)
  | callFrame {o1 o2 prev1 prev2 : Array Opcode} {cs : Nat} (savedIp savedCs : Nat) {c1 c2} :
      R prev1 prev2 → notInvokeAt prev1 savedIp = true → savedIp ≤ prev1.size →
      CtrlRel R root2 rootCs prev1 prev2 savedCs c1 c2 →
      CtrlRel R root2 rootCs o1 o2 cs (.callFrame prev1 savedIp savedCs :: c1) (.callFrame prev2 savedIp savedCs :: c2)

private theorem executionIsActive_append (a b : List ControlEntry) :
    executionIsActive (a ++ b) = (executionIsActive a && executionIsActive b) := by
  induction a with
  | nil => simp [executionIsActive]
  | cons hd tl ih =>
    cases hd with
    | cond v => cases v <;> simp [executionIsActive, ih]
    | loop _ _ => simp [executionIsActive, ih]
    | callFrame _ _ _ => simp [executionIsActive, ih]

private theorem ctrlRel_active {R : Array Opcode → Array Opcode → Prop}
    {root2 o1 o2 : Array Opcode} {rootCs cs : Nat}
    {c1 c2 : List ControlEntry} (h : CtrlRel R root2 rootCs o1 o2 cs c1 c2) :
    executionIsActive c1 = executionIsActive c2 := by
  induction h with
  | nil => rfl
  | cond b _ ih => cases b <;> simp [executionIsActive, ih]
  | loop _ _ _ _ _ ih => simp [executionIsActive, ih]
  | callFrame _ _ _ _ _ _ ih => simp [executionIsActive, ih]

private theorem ctrlRel_length {R : Array Opcode → Array Opcode → Prop}
    {root2 o1 o2 : Array Opcode} {rootCs cs : Nat}
    {c1 c2 : List ControlEntry} (h : CtrlRel R root2 rootCs o1 o2 cs c1 c2) :
    c1.length = c2.length := by
  induction h with
  | nil => rfl
  | cond _ _ ih => simp [ih]
  | loop _ _ _ _ _ ih => simp [ih]
  | callFrame _ _ _ _ _ _ ih => simp [ih]

private def isCtrlOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => true
  | _ => false

private theorem stepOne_nonCtrl (st : VmState) (op : Opcode) (h : isCtrlOp op = false) :
    stepOne st op =
      if !executionIsActive st.controlStack then { st with ip := st.ip + 1 }
      else stepActive st op := by
  cases op <;> (try simp [isCtrlOp] at h) <;> (unfold stepOne; rfl)

/-- Active-step preservation for identical safe non-control opcodes (same transaction). -/
private theorem stepActive_safeSame_eq (op : Opcode) (hsafe : isSafeSameOp op = true) (hnc : isCtrlOp op = false)
    (ops1 ops2 : Array Opcode) (ip cs : Nat) (stk alt : List ByteArray)
    (ctrl1 ctrl2 : List ControlEntry) (fn1 fn2 : List (ByteArray × ByteArray))
    (tx : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := ops1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := ctrl1, fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := ops2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := ctrl2, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepActive s1 op
    let r2 := stepActive s2 op
    r1.controlStack = ctrl1 ∧
    ((∃ e, r1.error = some e) ∨
     (∃ stk' alt',
        r1 = { s1 with ip := ip + 1, stack := stk', altStack := alt' } ∧
        r2 = { s2 with ip := ip + 1, stack := stk', altStack := alt' })) := by
  intro s1 s2 r1 r2
  have hraw :
      r1.ops = ops1 ∧ r2.ops = ops2 ∧
      r1.ip = r2.ip ∧ r1.codeSep = cs ∧ r2.codeSep = cs ∧
      r1.stack = r2.stack ∧ r1.altStack = r2.altStack ∧
      r1.controlStack = ctrl1 ∧ r2.controlStack = ctrl2 ∧
      r1.fnTable = fn1 ∧ r2.fnTable = fn2 ∧
      r1.tx = tx ∧ r2.tx = tx ∧
      r1.inputIndex = idx ∧ r2.inputIndex = idx ∧
      r1.cfg = cfg ∧ r2.cfg = cfg ∧
      r1.error = r2.error ∧
      (r1.error = none → r1.ip = ip + 1) := by
    cases op <;> simp [isSafeSameOp, isCtrlOp] at hsafe hnc <;>
      dsimp only [r1, r2, s1, s2, stepActive, fail, pushChecked, encodeNumChecked, unaryNumOp, binaryNumOp,
                  binaryCmpOp] <;>
      repeat (first | rfl | split | simp_all [fail, pushChecked, encodeNumChecked])
  obtain ⟨ho1r, ho2r, hipr, hcs1r, hcs2r, hstkr, haltr, hc1r, hc2r, hfn1r, hfn2r, htx1r, htx2r, hidx1r, hidx2r, hcfg1r, hcfg2r, herrr, hipNext⟩ := hraw
  refine ⟨hc1r, ?_⟩
  cases hErr1 : r1.error with
  | some e => exact Or.inl ⟨e, rfl⟩
  | none =>
    right
    refine ⟨r1.stack, r1.altStack, ?_, ?_⟩
    · have hip1 : r1.ip = ip + 1 := hipNext hErr1
      have hmk : ∀ (s : VmState),
          s.ops = ops1 → s.ip = ip + 1 → s.codeSep = cs → s.controlStack = ctrl1 →
          s.fnTable = fn1 → s.tx = tx → s.inputIndex = idx → s.cfg = cfg → s.error = none →
          s = { s1 with ip := ip + 1, stack := s.stack, altStack := s.altStack } := by
        intro s a1 a2 a3 a4 a5 a6 a7 a8 a9
        cases s; dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
        subst a1 a2 a3 a4 a5 a6 a7 a8 a9; rfl
      exact hmk r1 ho1r hip1 hcs1r hc1r hfn1r htx1r hidx1r hcfg1r hErr1
    · have hip2 : r2.ip = ip + 1 := by rw [← hipr, hipNext hErr1]
      have hErr2 : r2.error = none := by rw [← herrr, hErr1]
      have hmk : ∀ (s : VmState),
          s.ops = ops2 → s.ip = ip + 1 → s.codeSep = cs → s.stack = r1.stack → s.altStack = r1.altStack →
          s.controlStack = ctrl2 → s.fnTable = fn2 → s.tx = tx → s.inputIndex = idx → s.cfg = cfg → s.error = none →
          s = { s2 with ip := ip + 1, stack := r1.stack, altStack := r1.altStack } := by
        intro s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
        cases s; dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ⊢
        subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11; rfl
      exact hmk r2 ho2r hip2 hcs2r hstkr.symm haltr.symm hc2r hfn2r htx2r hidx2r hcfg2r hErr2

/-- Active-step preservation across distinct transactions `tx1, tx2` for opcodes that do not read `tx`. -/
private theorem stepActive_safeNoTx_eq (op : Opcode) (hsafe : isSafeSameOp op = true)
    (hnc : isCtrlOp op = false) (hnotx : isNoTxOp op = true)
    (ops1 ops2 : Array Opcode) (ip cs : Nat) (stk alt : List ByteArray)
    (ctrl1 ctrl2 : List ControlEntry) (fn1 fn2 : List (ByteArray × ByteArray))
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := ops1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := ops2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepActive s1 op
    let r2 := stepActive s2 op
    r1.controlStack = ctrl1 ∧
    ((∃ e, r1.error = some e) ∨
     (∃ stk' alt',
        r1 = { s1 with ip := ip + 1, stack := stk', altStack := alt' } ∧
        r2 = { s2 with ip := ip + 1, stack := stk', altStack := alt' })) := by
  intro s1 s2 r1 r2
  have hraw :
      r1.ops = ops1 ∧ r2.ops = ops2 ∧
      r1.ip = r2.ip ∧ r1.codeSep = cs ∧ r2.codeSep = cs ∧
      r1.stack = r2.stack ∧ r1.altStack = r2.altStack ∧
      r1.controlStack = ctrl1 ∧ r2.controlStack = ctrl2 ∧
      r1.fnTable = fn1 ∧ r2.fnTable = fn2 ∧
      r1.tx = tx1 ∧ r2.tx = tx2 ∧
      r1.inputIndex = idx ∧ r2.inputIndex = idx ∧
      r1.cfg = cfg ∧ r2.cfg = cfg ∧
      r1.error = r2.error ∧
      (r1.error = none → r1.ip = ip + 1) := by
    cases op <;> simp [isSafeSameOp, isCtrlOp, isNoTxOp] at hsafe hnc hnotx <;>
      dsimp only [r1, r2, s1, s2, stepActive, fail, pushChecked, encodeNumChecked, unaryNumOp, binaryNumOp,
                  binaryCmpOp] <;>
      repeat (first | rfl | split | simp_all [fail, pushChecked, encodeNumChecked])
  obtain ⟨ho1r, ho2r, hipr, hcs1r, hcs2r, hstkr, haltr, hc1r, hc2r, hfn1r, hfn2r, htx1r, htx2r, hidx1r, hidx2r, hcfg1r, hcfg2r, herrr, hipNext⟩ := hraw
  refine ⟨hc1r, ?_⟩
  cases hErr1 : r1.error with
  | some e => exact Or.inl ⟨e, rfl⟩
  | none =>
    right
    refine ⟨r1.stack, r1.altStack, ?_, ?_⟩
    · have hip1 : r1.ip = ip + 1 := hipNext hErr1
      have hmk : ∀ (s : VmState),
          s.ops = ops1 → s.ip = ip + 1 → s.codeSep = cs → s.controlStack = ctrl1 →
          s.fnTable = fn1 → s.tx = tx1 → s.inputIndex = idx → s.cfg = cfg → s.error = none →
          s = { s1 with ip := ip + 1, stack := s.stack, altStack := s.altStack } := by
        intro s a1 a2 a3 a4 a5 a6 a7 a8 a9
        cases s; dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢
        subst a1 a2 a3 a4 a5 a6 a7 a8 a9; rfl
      exact hmk r1 ho1r hip1 hcs1r hc1r hfn1r htx1r hidx1r hcfg1r hErr1
    · have hip2 : r2.ip = ip + 1 := by rw [← hipr, hipNext hErr1]
      have hErr2 : r2.error = none := by rw [← herrr, hErr1]
      have hmk : ∀ (s : VmState),
          s.ops = ops2 → s.ip = ip + 1 → s.codeSep = cs → s.stack = r1.stack → s.altStack = r1.altStack →
          s.controlStack = ctrl2 → s.fnTable = fn2 → s.tx = tx2 → s.inputIndex = idx → s.cfg = cfg → s.error = none →
          s = { s2 with ip := ip + 1, stack := r1.stack, altStack := r1.altStack } := by
        intro s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
        cases s; dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ⊢
        subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11; rfl
      exact hmk r2 ho2r hip2 hcs2r hstkr.symm haltr.symm hc2r hfn2r htx2r hidx2r hcfg2r hErr2

def sentinelFrame : ControlEntry := .callFrame #[.opReturn] 0 0

private theorem unwind_bisim
    (R : Array Opcode → Array Opcode → Prop)
    (idMap : List (ByteArray × ByteArray))
    (hR_remap : ∀ o1 o2, R o1 o2 → OpsRemapInv idMap o1 o2)
    (fn1 fn2 : List (ByteArray × ByteArray))
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig)
    (baseCtrl : List ControlEntry)
    (root2 : Array Opcode) (rootCs : Nat)
    (o1 o2 : Array Opcode) (ip cs : Nat) (stk alt : List ByteArray)
    (inner1 inner2 : List ControlEntry)
    (hR : R o1 o2) (hni : notInvokeAt o1 ip = true) (hipLe : ip ≤ o1.size)
    (hCtrl : CtrlRel R root2 rootCs o1 o2 cs inner1 inner2) :
    ∀ (lim : Nat), inner1.length < lim →
      let st1 : VmState := { ops := o1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                             controlStack := inner1 ++ [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
      let st2 : VmState := { ops := o2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                             controlStack := inner2 ++ baseCtrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      (∃ o1' o2' ip' cs' inner1' inner2',
        R o1' o2' ∧ notInvokeAt o1' ip' = true ∧ CtrlRel R root2 rootCs o1' o2' cs' inner1' inner2' ∧
        ip' < o1'.size ∧
        unwindFrames st1 (lim + 1) = { st1 with ops := o1', ip := ip', codeSep := cs', controlStack := inner1' ++ [sentinelFrame] } ∧
        RunsTo 0 st2 { st2 with ops := o2', ip := ip', codeSep := cs', controlStack := inner2' ++ baseCtrl }) ∨
      (unwindFrames st1 (lim + 1) = { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } ∧
       RunsTo 0 st2 { st2 with ops := root2, ip := root2.size, codeSep := rootCs, controlStack := baseCtrl }) ∨
      (∃ o1' ip' cs' inner1',
        ip' ≥ o1'.size ∧ inner1' ≠ [] ∧
        unwindFrames st1 (lim + 1) = { st1 with ops := o1', ip := ip', codeSep := cs', controlStack := inner1' ++ [sentinelFrame] }) := by
  intro lim
  induction lim generalizing o1 o2 ip cs inner1 inner2 with
  | zero => intro h; omega
  | succ k ih =>
    intro hlim
    have hsz : o1.size = o2.size := (hR_remap o1 o2 hR).1
    by_cases hip : ip < o1.size
    · left
      refine ⟨o1, o2, ip, cs, inner1, inner2, hR, hni, hCtrl, hip, ?_, runsTo_refl _⟩
      unfold unwindFrames; simp [Nat.not_le.mpr hip]
    · have hge : ip ≥ o1.size := Nat.le_of_not_lt hip
      have hge2 : ip ≥ o2.size := by omega
      cases hCtrl with
      | nil =>
        have hipEq : ip = root2.size := by omega
        right; left
        refine ⟨?_, ?_⟩
        · unfold unwindFrames sentinelFrame
          simp only [hge, ↓reduceIte, List.nil_append]
          cases k with
          | zero => rfl
          | succ k' => unfold unwindFrames; simp
        · subst hipEq
          exact runsTo_refl _
      | cond b hC =>
        rename_i c1' c2'
        right; right
        refine ⟨o1, ip, cs, .cond b :: c1', hge, by simp, ?_⟩
        unfold unwindFrames; simp [hge]
      | loop s inact hsafe hinact hC =>
        rename_i c1' c2'
        right; right
        refine ⟨o1, ip, cs, .loop s inact :: c1', hge, by simp, ?_⟩
        unfold unwindFrames; simp [hge]
      | callFrame savedIp savedCs hR' hni' hle' hC =>
        rename_i o1' o2' c1' c2'
        have hunw2 : RunsTo 0
            { ops := o2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
              controlStack := .callFrame o2' savedIp savedCs :: (c2' ++ baseCtrl),
              fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
            { ops := o2', ip := savedIp, codeSep := savedCs, stack := stk, altStack := alt,
              controlStack := c2' ++ baseCtrl,
              fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
          runsTo_unwind _ o2' savedIp savedCs (c2' ++ baseCtrl) rfl hge2 rfl
        have hrec := ih o1' o2' savedIp savedCs c1' c2' hR' hni' hle' hC (by simp at hlim; omega)
        have hstep1 :
            unwindFrames
              { ops := o1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                controlStack := (.callFrame o1' savedIp savedCs :: c1') ++ [sentinelFrame],
                fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
              (k + 2) =
            unwindFrames
              { ops := o1', ip := savedIp, codeSep := savedCs, stack := stk, altStack := alt,
                controlStack := c1' ++ [sentinelFrame],
                fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
              (k + 1) := by
          conv => lhs; unfold unwindFrames
          simp [hge]
        rcases hrec with ⟨a1, a2, aip, acs, ai1, ai2, haR, hani, haC, haip, haU1, haR2⟩ |
                         ⟨haU1, haR2⟩ |
                         ⟨a1, aip, acs, ai1, hage, hane, haU1⟩
        · left
          refine ⟨a1, a2, aip, acs, ai1, ai2, haR, hani, haC, haip, ?_, runsTo_trans hunw2 haR2⟩
          rw [hstep1]; exact haU1
        · right; left
          refine ⟨?_, runsTo_trans hunw2 haR2⟩
          rw [hstep1]; exact haU1
        · right; right
          refine ⟨a1, aip, acs, ai1, hage, hane, ?_⟩
          rw [hstep1]; exact haU1

private theorem runLoop_err (n : Nat) (st : VmState) (e : VmError)
    (he : st.error = some e) :
    runLoop n st = st := by
  cases n with
  | zero => unfold runLoop; rw [he]
  | succ m => unfold runLoop; rw [he]

private theorem runLoop_nonzero_sentinel_ne_oof (n : Nat) (st : VmState)
    (he : st.error = none) (hops : st.ops = #[.opReturn]) (hip : st.ip = 0) (hc : st.controlStack = []) :
    (runLoop (n + 1) st).error ≠ some .outOfFuel := by
  cases st with
  | mk ops ip cs stk alt ctrl fn tx idx cfg err =>
    dsimp only at he hops hip hc; subst he hops hip hc
    unfold runLoop unwindFrames
    simp only [List.length_nil, List.size_toArray, List.length_singleton, Nat.not_le_of_lt Nat.zero_lt_one,
               ↓reduceIte, Nat.zero_lt_one, ↓reduceDIte]
    have hop : (#[Opcode.opReturn])[0]'(by decide) = .opReturn := rfl
    rw [hop]
    have hs : stepOne { ops := #[Opcode.opReturn], ip := 0, codeSep := cs, stack := stk, altStack := alt,
                        controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .opReturn =
              fail { ops := #[Opcode.opReturn], ip := 0, codeSep := cs, stack := stk, altStack := alt,
                     controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } .calledReturn := by
      unfold stepOne stepActive; rfl
    rw [hs, runLoop_err n _ .calledReturn rfl]
    simp [fail]

/-! ## Section 4: Master Strong-Induction Bisimulation Theorem (`bisim_fnSpec`) -/

private theorem bisim_core
    (R : Array Opcode → Array Opcode → Prop)
    (idMap : List (ByteArray × ByteArray))
    (fn1 fn2 : List (ByteArray × ByteArray))
    (hR_remap : ∀ o1 o2, R o1 o2 → OpsRemapInv idMap o1 o2)
    (hMap_ok : ∀ id1 id2, (id1, id2) ∈ idMap →
      ∃ b1 b2 o1 o2,
        fnLookup fn1 id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn2 id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        R o1 o2)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (baseCtrl : List ControlEntry) (hactBase : executionIsActive baseCtrl = true)
    (root2 : Array Opcode) (rootCs : Nat)
    (sout altOut : List ByteArray)
    (n : Nat) :
    ∀ (o1 o2 : Array Opcode) (ip cs : Nat) (stk alt : List ByteArray)
      (inner1 inner2 : List ControlEntry),
      R o1 o2 → notInvokeAt o1 ip = true → ip ≤ o1.size →
      CtrlRel R root2 rootCs o1 o2 cs inner1 inner2 →
      runLoop n
        { ops := o1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
          controlStack := inner1 ++ [sentinelFrame], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      RunsTo n
        { ops := o2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
          controlStack := inner2 ++ baseCtrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := root2, ip := root2.size, codeSep := rootCs, stack := sout, altStack := altOut,
          controlStack := baseCtrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro o1 o2 ip cs stk alt inner1 inner2 hR hni hipLe hCtrl hrun
  let st1 : VmState := { ops := o1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                         controlStack := inner1 ++ [sentinelFrame], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  let st2 : VmState := { ops := o2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                         controlStack := inner2 ++ baseCtrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hlim : inner1.length < (inner1 ++ [sentinelFrame]).length := by simp
  have hunw := unwind_bisim R idMap hR_remap fn1 fn2 tx tx idx cfg baseCtrl root2 rootCs o1 o2 ip cs stk alt inner1 inner2 hR hni hipLe hCtrl
    (inner1 ++ [sentinelFrame]).length hlim
  rcases hunw with ⟨o1', o2', ip', cs', inner1', inner2', hR', hni', hCtrl', hip', hu1, hr2⟩ |
                   ⟨hu1, hr2⟩ |
                   ⟨o1', ip', cs', inner1', hge', hne', hu1⟩
  · -- Case 1: active instruction at ip' < o1'.size
    have hsz' : o1'.size = o2'.size := (hR_remap o1' o2' hR').1
    have hip2' : ip' < o2'.size := by omega
    have hactEq : executionIsActive (inner1' ++ [sentinelFrame]) = executionIsActive (inner2' ++ baseCtrl) := by
      rw [executionIsActive_append, executionIsActive_append, ctrlRel_active hCtrl', hactBase]
      rfl
    cases n with
    | zero =>
      unfold runLoop at hrun
      dsimp only [st1] at hu1 hrun
      rw [hu1] at hrun
      simp only [hip', ↓reduceDIte, fail] at hrun
      have hcs := congrArg VmState.controlStack hrun
      simp at hcs
    | succ m =>
      unfold runLoop at hrun
      dsimp only [st1] at hu1 hrun
      rw [hu1] at hrun
      simp only [hip', ↓reduceDIte] at hrun
      have hcase := (hR_remap o1' o2' hR').2.2 ip' hip' hip2' hni'
      let s1' : VmState := { ops := o1', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                             controlStack := inner1' ++ [sentinelFrame], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let s2' : VmState := { ops := o2', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                             controlStack := inner2' ++ baseCtrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      rcases hcase with ⟨id1, id2, hltNext, hltNext2, hp1, hp2, hop1N, hop2N, hmem, hni2⟩ | ⟨hopEq, hsafe, hni1⟩
      · -- Subcase 1A: matched (push id, opInvoke) 2-step call site!
        have hstep1_1 := stepOne_pushId s1' (o1'[ip']'hip') id1 hcfg hp1
        have hstep1_2 := stepOne_pushId s2' (o2'[ip']'hip2') id2 hcfg hp2
        have hrStep1 : RunsTo 1 s2' (stepOne s2' (o2'[ip']'hip2')) :=
          runsTo_step_eq s2' _ (o2'[ip']'hip2') rfl hip2' rfl rfl
        rw [hstep1_1] at hrun
        rw [hstep1_2] at hrStep1
        dsimp only [s1', s2'] at hrun hrStep1
        rw [hactEq] at hrun
        cases hact : executionIsActive (inner2' ++ baseCtrl) with
        | false =>
          simp only [hact, Bool.false_eq_true, ↓reduceIte] at hrun hrStep1
          cases m with
          | zero =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) = { s1' with ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, fail] at hrun
            have hcs := congrArg VmState.controlStack hrun; simp at hcs
          | succ m2 =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) = { s1' with ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, hop1N] at hrun
            have hstep2_1 : stepOne { s1' with ip := ip' + 1 } .opInvoke = { s1' with ip := ip' + 2 } := by
              unfold stepOne; simp [s1', hactEq, hact]
            dsimp only [s1'] at hstep2_1; rw [hstep2_1] at hrun
            have hrStep2 : RunsTo 1 { s2' with ip := ip' + 1 } { s2' with ip := ip' + 2 } := by
              apply runsTo_step_eq _ _ .opInvoke rfl hltNext2 hop2N
              unfold stepOne; simp [s2', hact]
            have hrFin :=
              ih m2 (by omega) o1' o2' (ip' + 2) cs' stk alt inner1' inner2' hR' hni2 (by omega) hCtrl' hrun
            have htot := runsTo_trans (runsTo_trans (runsTo_trans hr2 hrStep1) hrStep2) hrFin
            exact rt_cast_cost (by omega) htot
        | true =>
          simp only [hact, ↓reduceIte] at hrun hrStep1
          obtain ⟨b1, b2, bo1, bo2, hlu1, hdec1, hlu2, hdec2, hRb⟩ := hMap_ok id1 id2 hmem
          cases m with
          | zero =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with stack := id1 :: stk, ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) =
                { s1' with stack := id1 :: stk, ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, fail] at hrun
            have hcs := congrArg VmState.controlStack hrun; simp at hcs
          | succ m2 =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with stack := id1 :: stk, ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) =
                { s1' with stack := id1 :: stk, ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, hop1N] at hrun
            have hstep2_1 : stepOne { s1' with stack := id1 :: stk, ip := ip' + 1 } .opInvoke =
                { s1' with ops := bo1, ip := 0, codeSep := cs', stack := stk,
                           controlStack := (.callFrame o1' (ip' + 2) cs' :: inner1') ++ [sentinelFrame] } := by
              unfold stepOne stepActive
              simp [s1', hactEq, hact, hlu1, hdec1, List.cons_append, Nat.add_assoc]
            dsimp only [s1'] at hstep2_1; rw [hstep2_1] at hrun
            have hrStep2 : RunsTo 1 { s2' with stack := id2 :: stk, ip := ip' + 1 }
                { s2' with ops := bo2, ip := 0, codeSep := cs', stack := stk,
                           controlStack := (.callFrame o2' (ip' + 2) cs' :: inner2') ++ baseCtrl } := by
              apply runsTo_step_eq _ _ .opInvoke rfl hltNext2 hop2N
              unfold stepOne stepActive
              simp [s2', hact, hlu2, hdec2, List.cons_append, Nat.add_assoc]
            have hniB : notInvokeAt bo1 0 = true := (hR_remap bo1 bo2 hRb).2.1
            have hCtrlB : CtrlRel R root2 rootCs bo1 bo2 cs'
                (.callFrame o1' (ip' + 2) cs' :: inner1')
                (.callFrame o2' (ip' + 2) cs' :: inner2') :=
              .callFrame (ip' + 2) cs' hR' hni2 (by omega) hCtrl'
            have hrFin :=
              ih m2 (by omega) bo1 bo2 0 cs' stk alt
                (.callFrame o1' (ip' + 2) cs' :: inner1')
                (.callFrame o2' (ip' + 2) cs' :: inner2') hRb hniB (Nat.zero_le _) hCtrlB hrun
            have htot := runsTo_trans (runsTo_trans (runsTo_trans hr2 hrStep1) hrStep2) hrFin
            exact rt_cast_cost (by omega) htot
      · -- Subcase 1B: identical safe opcode `op`
        have hrStep : RunsTo 1 s2' (stepOne s2' (o1'[ip']'hip')) :=
          runsTo_step_eq s2' _ (o1'[ip']'hip') rfl hip2' hopEq.symm rfl
        generalize o1'[ip']'hip' = op at hrun hrStep hsafe
        cases hCtrlOp : isCtrlOp op with
        | false =>
          have hstep1_eq := stepOne_nonCtrl s1' op hCtrlOp
          have hstep2_eq := stepOne_nonCtrl s2' op hCtrlOp
          dsimp only [s1', s2'] at hstep1_eq hstep2_eq
          rw [hactEq] at hstep1_eq
          rw [hstep1_eq] at hrun; rw [hstep2_eq] at hrStep
          cases hact : executionIsActive (inner2' ++ baseCtrl) with
          | false =>
            simp only [hact, Bool.not_false, ↓reduceIte] at hrun hrStep
            have hrFin :=
              ih m (by omega) o1' o2' (ip' + 1) cs' stk alt inner1' inner2' hR' hni1 (by omega) hCtrl' hrun
            exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
          | true =>
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun hrStep
            have ⟨hc1r, hres⟩ := stepActive_safeSame_eq op hsafe hCtrlOp o1' o2' ip' cs' stk alt
              (inner1' ++ [sentinelFrame]) (inner2' ++ baseCtrl) fn1 fn2 tx idx cfg
            rcases hres with ⟨err, hErr1⟩ | ⟨stk', alt', hs1mk, hs2mk⟩
            · rw [runLoop_err m _ err hErr1] at hrun
              have hcs := congrArg VmState.controlStack hrun
              rw [hc1r] at hcs; simp at hcs
            · rw [hs1mk] at hrun; rw [hs2mk] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk' alt' inner1' inner2' hR' hni1 (by omega) hCtrl' hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
        | true =>
          cases op with
          | opIf =>
            cases hact : executionIsActive (inner2' ++ baseCtrl) with
            | false =>
              have hs1 : stepOne s1' .opIf = { s1' with controlStack := (.cond false :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opIf = { s2' with controlStack := (.cond false :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.cond false :: inner1') (.cond false :: inner2') hR' hni1 (by omega) (.cond false hCtrl') hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
            | true =>
              cases stk with
              | nil =>
                have hs1 : stepOne s1' .opIf = fail s1' .stackUnderflow := by unfold stepOne; simp [s1', hactEq, hact]
                dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .stackUnderflow rfl] at hrun; simp [fail] at hrun
              | cons top srest =>
                have hs1 : stepOne s1' .opIf = { s1' with stack := srest, controlStack := (.cond (toBool top) :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                  unfold stepOne; simp [s1', hactEq, hact]
                have hs2 : stepOne s2' .opIf = { s2' with stack := srest, controlStack := (.cond (toBool top) :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                  unfold stepOne; simp [s2', hact]
                dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                have hrFin :=
                  ih m (by omega) o1' o2' (ip' + 1) cs' srest alt (.cond (toBool top) :: inner1') (.cond (toBool top) :: inner2') hR' hni1 (by omega) (.cond (toBool top) hCtrl') hrun
                exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
          | opNotIf =>
            cases hact : executionIsActive (inner2' ++ baseCtrl) with
            | false =>
              have hs1 : stepOne s1' .opNotIf = { s1' with controlStack := (.cond false :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opNotIf = { s2' with controlStack := (.cond false :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.cond false :: inner1') (.cond false :: inner2') hR' hni1 (by omega) (.cond false hCtrl') hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
            | true =>
              cases stk with
              | nil =>
                have hs1 : stepOne s1' .opNotIf = fail s1' .stackUnderflow := by unfold stepOne; simp [s1', hactEq, hact]
                dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .stackUnderflow rfl] at hrun; simp [fail] at hrun
              | cons top srest =>
                have hs1 : stepOne s1' .opNotIf = { s1' with stack := srest, controlStack := (.cond (!toBool top) :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                  unfold stepOne; simp [s1', hactEq, hact]
                have hs2 : stepOne s2' .opNotIf = { s2' with stack := srest, controlStack := (.cond (!toBool top) :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                  unfold stepOne; simp [s2', hact]
                dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                have hrFin :=
                  ih m (by omega) o1' o2' (ip' + 1) cs' srest alt (.cond (!toBool top) :: inner1') (.cond (!toBool top) :: inner2') hR' hni1 (by omega) (.cond (!toBool top) hCtrl') hrun
                exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
          | opElse =>
            cases hCtrl' with
            | cond b hC =>
              rename_i c1' c2'
              have hs1 : stepOne s1' .opElse = { s1' with controlStack := (.cond (!b) :: c1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1']
              have hs2 : stepOne s2' .opElse = { s2' with controlStack := (.cond (!b) :: c2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2']
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.cond (!b) :: c1') (.cond (!b) :: c2') hR' hni1 (by omega) (.cond (!b) hC) hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
            | nil =>
              have hs1 : stepOne s1' .opElse = fail s1' .unexpectedElse := by unfold stepOne; simp [s1', sentinelFrame]
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedElse rfl] at hrun; simp [fail] at hrun
            | loop _ _ _ _ _ =>
              have hs1 : stepOne s1' .opElse = fail s1' .unexpectedElse := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedElse rfl] at hrun; simp [fail] at hrun
            | callFrame _ _ _ _ _ _ =>
              have hs1 : stepOne s1' .opElse = fail s1' .unexpectedElse := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedElse rfl] at hrun; simp [fail] at hrun
          | opEndIf =>
            cases hCtrl' with
            | cond b hC =>
              rename_i c1' c2'
              have hs1 : stepOne s1' .opEndIf = { s1' with controlStack := c1' ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1']
              have hs2 : stepOne s2' .opEndIf = { s2' with controlStack := c2' ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2']
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt c1' c2' hR' hni1 (by omega) hC hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
            | nil =>
              have hs1 : stepOne s1' .opEndIf = fail s1' .unexpectedEndIf := by unfold stepOne; simp [s1', sentinelFrame]
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedEndIf rfl] at hrun; simp [fail] at hrun
            | loop _ _ _ _ _ =>
              have hs1 : stepOne s1' .opEndIf = fail s1' .unexpectedEndIf := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedEndIf rfl] at hrun; simp [fail] at hrun
            | callFrame _ _ _ _ _ _ =>
              have hs1 : stepOne s1' .opEndIf = fail s1' .unexpectedEndIf := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedEndIf rfl] at hrun; simp [fail] at hrun
          | opBegin =>
            cases hact : executionIsActive (inner2' ++ baseCtrl) with
            | false =>
              have hinact1 : executionIsActive inner1' = false := by
                rw [executionIsActive_append, hactBase, Bool.and_true] at hact
                rw [ctrlRel_active hCtrl']; exact hact
              have hs1 : stepOne s1' .opBegin = { s1' with controlStack := (.loop 0 true :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opBegin = { s2' with controlStack := (.loop 0 true :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.loop 0 true :: inner1') (.loop 0 true :: inner2') hR' hni1 (by omega)
                  (.loop 0 true (fun h => Bool.noConfusion h) (fun _ => hinact1) hCtrl') hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
            | true =>
              have hs1 : stepOne s1' .opBegin = { s1' with controlStack := (.loop ip' false :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opBegin = { s2' with controlStack := (.loop ip' false :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              have hrFin :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.loop ip' false :: inner1') (.loop ip' false :: inner2') hR' hni1 (by omega)
                  (.loop ip' false (fun _ => ⟨hni1, by omega⟩) (fun h => Bool.noConfusion h) hCtrl') hrun
              exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
          | opUntil =>
            cases hCtrl' with
            | loop sIp inact hsafeLoop hinactLoop hC =>
              rename_i c1' c2'
              cases hact : executionIsActive ((.loop sIp inact :: c2') ++ baseCtrl) with
              | false =>
                rw [List.cons_append] at hactEq hact
                cases inact with
                | false =>
                  have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntilMissingEndIf := by
                    unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
                  dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntilMissingEndIf rfl] at hrun; simp [fail] at hrun
                | true =>
                  have hs1 : stepOne s1' .opUntil = { s1' with controlStack := c1' ++ [sentinelFrame], ip := ip' + 1 } := by
                    unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, Bool.not_false, ↓reduceIte]
                  have hs2 : stepOne s2' .opUntil = { s2' with controlStack := c2' ++ baseCtrl, ip := ip' + 1 } := by
                    unfold stepOne; simp only [s2', List.cons_append, hact, Bool.not_false, ↓reduceIte]
                  dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                  have hrFin :=
                    ih m (by omega) o1' o2' (ip' + 1) cs' stk alt c1' c2' hR' hni1 (by omega) hC hrun
                  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
              | true =>
                rw [List.cons_append] at hactEq hact
                cases stk with
                | nil =>
                  have hs1 : stepOne s1' .opUntil = fail s1' .stackUnderflow := by
                    unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .stackUnderflow rfl] at hrun; simp [fail] at hrun
                | cons top srest =>
                  cases htb : toBool top with
                  | true =>
                    have hs1 : stepOne s1' .opUntil = { s1' with stack := srest, controlStack := c1' ++ [sentinelFrame], ip := ip' + 1 } := by
                      unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hs2 : stepOne s2' .opUntil = { s2' with stack := srest, controlStack := c2' ++ baseCtrl, ip := ip' + 1 } := by
                      unfold stepOne; simp only [s2', List.cons_append, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                    have hrFin :=
                      ih m (by omega) o1' o2' (ip' + 1) cs' srest alt c1' c2' hR' hni1 (by omega) hC hrun
                    exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
                  | false =>
                    cases inact with
                    | true =>
                      have hactC2 : executionIsActive c2' = true := by
                        simp only [executionIsActive, executionIsActive_append, hactBase, Bool.and_true] at hact
                        exact hact
                      rw [← ctrlRel_active hC, hinactLoop rfl] at hactC2
                      exact Bool.noConfusion hactC2
                    | false =>
                      have hs1 : stepOne s1' .opUntil = { s1' with stack := srest, ip := sIp + 1 } := by
                        unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hs2 : stepOne s2' .opUntil = { s2' with stack := srest, ip := sIp + 1 } := by
                        unfold stepOne; simp only [s2', List.cons_append, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                      have hrFin :=
                        ih m (by omega) o1' o2' (sIp + 1) cs' srest alt (.loop sIp false :: c1') (.loop sIp false :: c2')
                          hR' (hsafeLoop rfl).1 (hsafeLoop rfl).2 (.loop sIp false hsafeLoop hinactLoop hC) hrun
                      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hr2 hrStep) hrFin)
            | nil =>
              have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntil := by unfold stepOne; simp [s1', sentinelFrame]
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntil rfl] at hrun; simp [fail] at hrun
            | cond _ _ =>
              have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntil := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntil rfl] at hrun; simp [fail] at hrun
            | callFrame _ _ _ _ _ _ =>
              have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntil := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntil rfl] at hrun; simp [fail] at hrun
          | _ => exact Bool.noConfusion hCtrlOp
  · -- Case 2: unwound all inner frames to sentinel!
    cases n with
    | zero =>
      unfold runLoop at hrun
      dsimp only [st1] at hu1 hrun
      rw [hu1] at hrun
      simp only [show (0 : Nat) < (#[Opcode.opReturn]).size by decide, ↓reduceDIte, fail] at hrun
      have hstk := congrArg VmState.stack hrun
      have halt := congrArg VmState.altStack hrun
      dsimp only at hstk halt
      subst hstk; subst halt
      exact hr2
    | succ m =>
      have hne := runLoop_nonzero_sentinel_ne_oof m
        { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } rfl rfl rfl rfl
      have hrun' : runLoop (m + 1) st1 = runLoop (m + 1) { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } := by
        unfold runLoop; dsimp only [st1] at hu1 ⊢; rw [hu1]
        have huS : unwindFrames { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } 1 =
            { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } := by
          unfold unwindFrames; simp
        dsimp only [st1] at huS
        simp only [List.length_nil, Nat.zero_add, huS]
      rw [hrun'] at hrun
      have herr := congrArg VmState.error hrun
      exact absurd herr hne
  · -- Case 3: stuck with non-empty non-callFrame inner controlStack → unclosedControlStack ≠ outOfFuel!
    unfold runLoop at hrun
    dsimp only [st1] at hu1 hrun
    rw [hu1] at hrun
    have hnotlt : ¬ (ip' < o1'.size) := by omega
    simp only [hnotlt, ↓reduceDIte] at hrun
    have hneAll : (inner1' ++ [sentinelFrame]).isEmpty = false := by simp
    simp only [hneAll, Bool.false_eq_true, ↓reduceIte, fail] at hrun
    have herr := congrArg VmState.error hrun
    simp at herr

/-- Master `OP_INVOKE`-remapping bisimulation theorem: any `RunsTo cost` judgment proved on
    `(o1, fn1)` transports with the **EXACT SAME `cost`, `stack`, `altStack`, and `error = none`**
    to `(o2, fn2)` whenever `(o1, o2)` and all mapped callees satisfy `checkOpsRemap idMap`. -/
theorem bisim_runsTo
    (R : Array Opcode → Array Opcode → Prop)
    (idMap : List (ByteArray × ByteArray))
    (fn1 fn2 : List (ByteArray × ByteArray))
    (hR_remap : ∀ o1 o2, R o1 o2 → OpsRemapInv idMap o1 o2)
    (hMap_ok : ∀ id1 id2, (id1, id2) ∈ idMap →
      ∃ b1 b2 o1 o2,
        fnLookup fn1 id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn2 id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        R o1 o2)
    {o1 o2 : Array Opcode} (hR : R o1 o2)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (sin altIn sout altOut : List ByteArray) (cost : Nat)
    (hrun1 : RunsTo cost
      { ops := o1, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
        controlStack := [sentinelFrame], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := o1, ip := o1.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := [sentinelFrame], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    RunsTo cost
      { ops := o2, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
        controlStack := ctrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := o2, ip := o2.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := ctrl, fnTable := fn2, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h0 := hrun1 0
  simp only [Nat.add_zero] at h0
  have hend :
      runLoop 0
        { ops := o1, ip := o1.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := [sentinelFrame], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx, inputIndex := idx, cfg := cfg, error := some .outOfFuel } := by
    unfold runLoop unwindFrames sentinelFrame
    simp only [Nat.le_refl, ↓reduceIte, List.length_singleton, Nat.zero_lt_one]
    unfold unwindFrames
    simp [fail]
  rw [hend] at h0
  exact bisim_core R idMap fn1 fn2 hR_remap hMap_ok tx idx cfg hcfg ctrl hact o2 cs sout altOut cost
    o1 o2 0 cs sin altIn [] [] hR (hR_remap o1 o2 hR).2.1 (Nat.zero_le _) .nil h0

/-! ## Section 5: Flexible Bisimulation with Oracle Callees & Cross-Transaction Transport (`bisim_runsTo_flex`) -/

/-- Oracle callee simulation: whenever `bo1` is invoked in `fn1, tx1` with return frame `(o1', retIp, retCs)`
    and eventually reaches the sentinel exit in `m2` steps, it returns cleanly to `(o1', retIp, retCs)` with
    some `(stk', alt')` in `≤ m2` steps while `bo2` in `fn2, tx2` simulates the exact same call into
    `(o2', retIp, retCs)` in some finite `c2` steps. -/
def OracleCalleeSim (fn1 fn2 : List (ByteArray × ByteArray)) (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig)
    (baseCtrl : List ControlEntry) (bo1 bo2 : Array Opcode) : Prop :=
  ∀ (o1' o2' : Array Opcode) (retIp retCs cs : Nat) (stk alt sout altOut : List ByteArray)
    (inner1 inner2 : List ControlEntry) (m2 : Nat),
    executionIsActive (inner1 ++ [sentinelFrame]) = true →
    executionIsActive (inner2 ++ baseCtrl) = true →
    runLoop m2
      { ops := bo1, ip := 0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := (.callFrame o1' retIp retCs :: inner1) ++ [sentinelFrame],
        fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
    ∃ (kRest c2 : Nat) (stk' alt' : List ByteArray),
      kRest ≤ m2 ∧
      runLoop kRest
        { ops := o1', ip := retIp, codeSep := retCs, stack := stk', altStack := alt',
          controlStack := inner1 ++ [sentinelFrame],
          fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
      RunsTo c2
        { ops := bo2, ip := 0, codeSep := cs, stack := stk, altStack := alt,
          controlStack := (.callFrame o2' retIp retCs :: inner2) ++ baseCtrl,
          fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := o2', ip := retIp, codeSep := retCs, stack := stk', altStack := alt',
          controlStack := inner2 ++ baseCtrl,
          fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }

private theorem bisim_core_flex
    (R : Array Opcode → Array Opcode → Prop)
    (idMap : List (ByteArray × ByteArray))
    (fn1 fn2 : List (ByteArray × ByteArray))
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (baseCtrl : List ControlEntry) (hactBase : executionIsActive baseCtrl = true)
    (hR_remap : ∀ o1 o2, R o1 o2 → OpsRemapInv idMap o1 o2)
    (hR_noTx : tx1 = tx2 ∨ ∀ o1 o2, R o1 o2 → ∀ i (hi : i < o1.size), isNoTxOp (o1[i]'hi) = true)
    (hMap_ok : ∀ id1 id2, (id1, id2) ∈ idMap →
      ∃ b1 b2 o1 o2,
        fnLookup fn1 id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn2 id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        (R o1 o2 ∨ OracleCalleeSim fn1 fn2 tx1 tx2 idx cfg baseCtrl o1 o2))
    (root2 : Array Opcode) (rootCs : Nat)
    (sout altOut : List ByteArray)
    (n : Nat) :
    ∀ (o1 o2 : Array Opcode) (ip cs : Nat) (stk alt : List ByteArray)
      (inner1 inner2 : List ControlEntry),
      R o1 o2 → notInvokeAt o1 ip = true → ip ≤ o1.size →
      CtrlRel R root2 rootCs o1 o2 cs inner1 inner2 →
      runLoop n
        { ops := o1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
          controlStack := inner1 ++ [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ c2, RunsTo c2
        { ops := o2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
          controlStack := inner2 ++ baseCtrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := root2, ip := root2.size, codeSep := rootCs, stack := sout, altStack := altOut,
          controlStack := baseCtrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro o1 o2 ip cs stk alt inner1 inner2 hR hni hipLe hCtrl hrun
  let st1 : VmState := { ops := o1, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                         controlStack := inner1 ++ [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
  let st2 : VmState := { ops := o2, ip := ip, codeSep := cs, stack := stk, altStack := alt,
                         controlStack := inner2 ++ baseCtrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
  have hlim : inner1.length < (inner1 ++ [sentinelFrame]).length := by simp
  have hunw := unwind_bisim R idMap hR_remap fn1 fn2 tx1 tx2 idx cfg baseCtrl root2 rootCs o1 o2 ip cs stk alt inner1 inner2 hR hni hipLe hCtrl
    (inner1 ++ [sentinelFrame]).length hlim
  rcases hunw with ⟨o1', o2', ip', cs', inner1', inner2', hR', hni', hCtrl', hip', hu1, hr2⟩ |
                   ⟨hu1, hr2⟩ |
                   ⟨o1', ip', cs', inner1', hge', hne', hu1⟩
  · have hsz' : o1'.size = o2'.size := (hR_remap o1' o2' hR').1
    have hip2' : ip' < o2'.size := by omega
    have hactEq : executionIsActive (inner1' ++ [sentinelFrame]) = executionIsActive (inner2' ++ baseCtrl) := by
      rw [executionIsActive_append, executionIsActive_append, ctrlRel_active hCtrl', hactBase]; rfl
    cases n with
    | zero =>
      unfold runLoop at hrun; dsimp only [st1] at hu1 hrun; rw [hu1] at hrun
      simp only [hip', ↓reduceDIte, fail] at hrun
      have hcs := congrArg VmState.controlStack hrun; simp at hcs
    | succ m =>
      unfold runLoop at hrun; dsimp only [st1] at hu1 hrun; rw [hu1] at hrun
      simp only [hip', ↓reduceDIte] at hrun
      have hcase := (hR_remap o1' o2' hR').2.2 ip' hip' hip2' hni'
      let s1' : VmState := { ops := o1', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                             controlStack := inner1' ++ [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
      let s2' : VmState := { ops := o2', ip := ip', codeSep := cs', stack := stk, altStack := alt,
                             controlStack := inner2' ++ baseCtrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      rcases hcase with ⟨id1, id2, hltNext, hltNext2, hp1, hp2, hop1N, hop2N, hmem, hni2⟩ | ⟨hopEq, hsafe, hni1⟩
      · have hstep1_1 := stepOne_pushId s1' (o1'[ip']'hip') id1 hcfg hp1
        have hstep1_2 := stepOne_pushId s2' (o2'[ip']'hip2') id2 hcfg hp2
        have hrStep1 : RunsTo 1 s2' (stepOne s2' (o2'[ip']'hip2')) :=
          runsTo_step_eq s2' _ (o2'[ip']'hip2') rfl hip2' rfl rfl
        rw [hstep1_1] at hrun; rw [hstep1_2] at hrStep1
        dsimp only [s1', s2'] at hrun hrStep1
        rw [hactEq] at hrun
        cases hact : executionIsActive (inner2' ++ baseCtrl) with
        | false =>
          simp only [hact, Bool.false_eq_true, ↓reduceIte] at hrun hrStep1
          cases m with
          | zero =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) = { s1' with ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, fail] at hrun
            have hcs := congrArg VmState.controlStack hrun; simp at hcs
          | succ m2 =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) = { s1' with ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, hop1N] at hrun
            have hstep2_1 : stepOne { s1' with ip := ip' + 1 } .opInvoke = { s1' with ip := ip' + 2 } := by
              unfold stepOne; simp [s1', hactEq, hact]
            dsimp only [s1'] at hstep2_1; rw [hstep2_1] at hrun
            have hrStep2 : RunsTo 1 { s2' with ip := ip' + 1 } { s2' with ip := ip' + 2 } := by
              apply runsTo_step_eq _ _ .opInvoke rfl hltNext2 hop2N; unfold stepOne; simp [s2', hact]
            obtain ⟨cFin, hrFin⟩ :=
              ih m2 (by omega) o1' o2' (ip' + 2) cs' stk alt inner1' inner2' hR' hni2 (by omega) hCtrl' hrun
            exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans hr2 hrStep1) hrStep2) hrFin⟩
        | true =>
          simp only [hact, ↓reduceIte] at hrun hrStep1
          obtain ⟨b1, b2, bo1, bo2, hlu1, hdec1, hlu2, hdec2, hBodyCase⟩ := hMap_ok id1 id2 hmem
          cases m with
          | zero =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with stack := id1 :: stk, ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) =
                { s1' with stack := id1 :: stk, ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, fail] at hrun
            have hcs := congrArg VmState.controlStack hrun; simp at hcs
          | succ m2 =>
            unfold runLoop at hrun
            have huN : unwindFrames { s1' with stack := id1 :: stk, ip := ip' + 1 } ((inner1' ++ [sentinelFrame]).length + 1) =
                { s1' with stack := id1 :: stk, ip := ip' + 1 } := by
              unfold unwindFrames; simp [s1', Nat.not_le.mpr hltNext]
            dsimp only [s1'] at huN; rw [huN] at hrun; simp only [hltNext, ↓reduceDIte, hop1N] at hrun
            have hstep2_1 : stepOne { s1' with stack := id1 :: stk, ip := ip' + 1 } .opInvoke =
                { s1' with ops := bo1, ip := 0, codeSep := cs', stack := stk,
                           controlStack := (.callFrame o1' (ip' + 2) cs' :: inner1') ++ [sentinelFrame] } := by
              unfold stepOne stepActive
              simp [s1', hactEq, hact, hlu1, hdec1, List.cons_append, Nat.add_assoc]
            dsimp only [s1'] at hstep2_1; rw [hstep2_1] at hrun
            have hrStep2 : RunsTo 1 { s2' with stack := id2 :: stk, ip := ip' + 1 }
                { s2' with ops := bo2, ip := 0, codeSep := cs', stack := stk,
                           controlStack := (.callFrame o2' (ip' + 2) cs' :: inner2') ++ baseCtrl } := by
              apply runsTo_step_eq _ _ .opInvoke rfl hltNext2 hop2N
              unfold stepOne stepActive
              simp [s2', hact, hlu2, hdec2, List.cons_append, Nat.add_assoc]
            rcases hBodyCase with hRb | hOracle
            · have hniB : notInvokeAt bo1 0 = true := (hR_remap bo1 bo2 hRb).2.1
              have hCtrlB : CtrlRel R root2 rootCs bo1 bo2 cs'
                  (.callFrame o1' (ip' + 2) cs' :: inner1')
                  (.callFrame o2' (ip' + 2) cs' :: inner2') :=
                .callFrame (ip' + 2) cs' hR' hni2 (by omega) hCtrl'
              obtain ⟨cFin, hrFin⟩ :=
                ih m2 (by omega) bo1 bo2 0 cs' stk alt
                  (.callFrame o1' (ip' + 2) cs' :: inner1')
                  (.callFrame o2' (ip' + 2) cs' :: inner2') hRb hniB (Nat.zero_le _) hCtrlB hrun
              exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans hr2 hrStep1) hrStep2) hrFin⟩
            · have hact1 : executionIsActive (inner1' ++ [sentinelFrame]) = true := by rw [hactEq, hact]
              obtain ⟨kRest, c2, stk', alt', hkLe, hrunRest, hrBody2⟩ :=
                hOracle o1' o2' (ip' + 2) cs' cs' stk alt sout altOut inner1' inner2' m2 hact1 hact hrun
              obtain ⟨cFin, hrFin⟩ :=
                ih kRest (by omega) o1' o2' (ip' + 2) cs' stk' alt' inner1' inner2' hR' hni2 (by omega) hCtrl' hrunRest
              exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hr2 hrStep1) hrStep2) hrBody2) hrFin⟩
      · have hrStep : RunsTo 1 s2' (stepOne s2' (o1'[ip']'hip')) :=
          runsTo_step_eq s2' _ (o1'[ip']'hip') rfl hip2' hopEq.symm rfl
        have htxOp : tx1 = tx2 ∨ isNoTxOp (o1'[ip']'hip') = true := by
          rcases hR_noTx with heq | hnt
          · exact Or.inl heq
          · exact Or.inr (hnt o1' o2' hR' ip' hip')
        generalize o1'[ip']'hip' = op at hrun hrStep hsafe htxOp
        cases hCtrlOp : isCtrlOp op with
        | false =>
          have hstep1_eq := stepOne_nonCtrl s1' op hCtrlOp
          have hstep2_eq := stepOne_nonCtrl s2' op hCtrlOp
          dsimp only [s1', s2'] at hstep1_eq hstep2_eq
          rw [hactEq] at hstep1_eq
          rw [hstep1_eq] at hrun; rw [hstep2_eq] at hrStep
          cases hact : executionIsActive (inner2' ++ baseCtrl) with
          | false =>
            simp only [hact, Bool.not_false, ↓reduceIte] at hrun hrStep
            obtain ⟨cFin, hrFin⟩ :=
              ih m (by omega) o1' o2' (ip' + 1) cs' stk alt inner1' inner2' hR' hni1 (by omega) hCtrl' hrun
            exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
          | true =>
            simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun hrStep
            have ⟨hc1r, hres⟩ :
                (stepActive s1' op).controlStack = inner1' ++ [sentinelFrame] ∧
                ((∃ e, (stepActive s1' op).error = some e) ∨
                 (∃ stk' alt',
                    stepActive s1' op = { s1' with ip := ip' + 1, stack := stk', altStack := alt' } ∧
                    stepActive s2' op = { s2' with ip := ip' + 1, stack := stk', altStack := alt' })) := by
              cases htxOp with
              | inl htxEq =>
                subst htxEq
                exact stepActive_safeSame_eq op hsafe hCtrlOp o1' o2' ip' cs' stk alt
                  (inner1' ++ [sentinelFrame]) (inner2' ++ baseCtrl) fn1 fn2 tx1 idx cfg
              | inr hnotx =>
                exact stepActive_safeNoTx_eq op hsafe hCtrlOp hnotx o1' o2' ip' cs' stk alt
                  (inner1' ++ [sentinelFrame]) (inner2' ++ baseCtrl) fn1 fn2 tx1 tx2 idx cfg
            rcases hres with ⟨err, hErr1⟩ | ⟨stk', alt', hs1mk, hs2mk⟩
            · rw [runLoop_err m _ err hErr1] at hrun
              have hcs := congrArg VmState.controlStack hrun; rw [hc1r] at hcs; simp at hcs
            · rw [hs1mk] at hrun; rw [hs2mk] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk' alt' inner1' inner2' hR' hni1 (by omega) hCtrl' hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
        | true =>
          cases op with
          | opIf =>
            cases hact : executionIsActive (inner2' ++ baseCtrl) with
            | false =>
              have hs1 : stepOne s1' .opIf = { s1' with controlStack := (.cond false :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opIf = { s2' with controlStack := (.cond false :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.cond false :: inner1') (.cond false :: inner2')
                  hR' hni1 (by omega) (.cond false hCtrl') hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
            | true =>
              cases stk with
              | nil =>
                have hs1 : stepOne s1' .opIf = fail s1' .stackUnderflow := by unfold stepOne; simp [s1', hactEq, hact]
                dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .stackUnderflow rfl] at hrun; simp [fail] at hrun
              | cons top srest =>
                have hs1 : stepOne s1' .opIf = { s1' with stack := srest, controlStack := (.cond (toBool top) :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                  unfold stepOne; simp [s1', hactEq, hact]
                have hs2 : stepOne s2' .opIf = { s2' with stack := srest, controlStack := (.cond (toBool top) :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                  unfold stepOne; simp [s2', hact]
                dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                obtain ⟨cFin, hrFin⟩ :=
                  ih m (by omega) o1' o2' (ip' + 1) cs' srest alt (.cond (toBool top) :: inner1') (.cond (toBool top) :: inner2')
                    hR' hni1 (by omega) (.cond (toBool top) hCtrl') hrun
                exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
          | opNotIf =>
            cases hact : executionIsActive (inner2' ++ baseCtrl) with
            | false =>
              have hs1 : stepOne s1' .opNotIf = { s1' with controlStack := (.cond false :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opNotIf = { s2' with controlStack := (.cond false :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.cond false :: inner1') (.cond false :: inner2')
                  hR' hni1 (by omega) (.cond false hCtrl') hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
            | true =>
              cases stk with
              | nil =>
                have hs1 : stepOne s1' .opNotIf = fail s1' .stackUnderflow := by unfold stepOne; simp [s1', hactEq, hact]
                dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .stackUnderflow rfl] at hrun; simp [fail] at hrun
              | cons top srest =>
                have hs1 : stepOne s1' .opNotIf = { s1' with stack := srest, controlStack := (.cond (!toBool top) :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                  unfold stepOne; simp [s1', hactEq, hact]
                have hs2 : stepOne s2' .opNotIf = { s2' with stack := srest, controlStack := (.cond (!toBool top) :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                  unfold stepOne; simp [s2', hact]
                dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                obtain ⟨cFin, hrFin⟩ :=
                  ih m (by omega) o1' o2' (ip' + 1) cs' srest alt (.cond (!toBool top) :: inner1') (.cond (!toBool top) :: inner2')
                    hR' hni1 (by omega) (.cond (!toBool top) hCtrl') hrun
                exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
          | opElse =>
            cases hCtrl' with
            | cond b hC =>
              rename_i c1' c2'
              have hs1 : stepOne s1' .opElse = { s1' with controlStack := (.cond (!b) :: c1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1']
              have hs2 : stepOne s2' .opElse = { s2' with controlStack := (.cond (!b) :: c2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2']
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.cond (!b) :: c1') (.cond (!b) :: c2')
                  hR' hni1 (by omega) (.cond (!b) hC) hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
            | nil =>
              have hs1 : stepOne s1' .opElse = fail s1' .unexpectedElse := by unfold stepOne; simp [s1', sentinelFrame]
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedElse rfl] at hrun; simp [fail] at hrun
            | loop _ _ _ _ _ =>
              have hs1 : stepOne s1' .opElse = fail s1' .unexpectedElse := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedElse rfl] at hrun; simp [fail] at hrun
            | callFrame _ _ _ _ _ _ =>
              have hs1 : stepOne s1' .opElse = fail s1' .unexpectedElse := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedElse rfl] at hrun; simp [fail] at hrun
          | opEndIf =>
            cases hCtrl' with
            | cond b hC =>
              rename_i c1' c2'
              have hs1 : stepOne s1' .opEndIf = { s1' with controlStack := c1' ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1']
              have hs2 : stepOne s2' .opEndIf = { s2' with controlStack := c2' ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2']
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt c1' c2' hR' hni1 (by omega) hC hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
            | nil =>
              have hs1 : stepOne s1' .opEndIf = fail s1' .unexpectedEndIf := by unfold stepOne; simp [s1', sentinelFrame]
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedEndIf rfl] at hrun; simp [fail] at hrun
            | loop _ _ _ _ _ =>
              have hs1 : stepOne s1' .opEndIf = fail s1' .unexpectedEndIf := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedEndIf rfl] at hrun; simp [fail] at hrun
            | callFrame _ _ _ _ _ _ =>
              have hs1 : stepOne s1' .opEndIf = fail s1' .unexpectedEndIf := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedEndIf rfl] at hrun; simp [fail] at hrun
          | opBegin =>
            cases hact : executionIsActive (inner2' ++ baseCtrl) with
            | false =>
              have hactIn1 : executionIsActive inner1' = false := by
                have h1 : executionIsActive (inner1' ++ [sentinelFrame]) = false := by rw [hactEq, hact]
                simpa [executionIsActive_append, executionIsActive, sentinelFrame] using h1
              have hs1 : stepOne s1' .opBegin = { s1' with controlStack := (.loop 0 true :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opBegin = { s2' with controlStack := (.loop 0 true :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.loop 0 true :: inner1') (.loop 0 true :: inner2')
                  hR' hni1 (by omega) (.loop 0 true (fun h => Bool.noConfusion h) (fun _ => hactIn1) hCtrl') hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
            | true =>
              have hs1 : stepOne s1' .opBegin = { s1' with controlStack := (.loop ip' false :: inner1') ++ [sentinelFrame], ip := ip' + 1 } := by
                unfold stepOne; simp [s1', hactEq, hact]
              have hs2 : stepOne s2' .opBegin = { s2' with controlStack := (.loop ip' false :: inner2') ++ baseCtrl, ip := ip' + 1 } := by
                unfold stepOne; simp [s2', hact]
              dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
              obtain ⟨cFin, hrFin⟩ :=
                ih m (by omega) o1' o2' (ip' + 1) cs' stk alt (.loop ip' false :: inner1') (.loop ip' false :: inner2')
                  hR' hni1 (by omega) (.loop ip' false (fun _ => ⟨hni1, by omega⟩) (fun h => Bool.noConfusion h) hCtrl') hrun
              exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
          | opUntil =>
            cases hCtrl' with
            | loop sIp inact hsafeLoop hinactLoop hC =>
              rename_i c1' c2'
              cases hact : executionIsActive ((.loop sIp inact :: c2') ++ baseCtrl) with
              | false =>
                rw [List.cons_append] at hactEq hact
                cases inact with
                | false =>
                  have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntilMissingEndIf := by
                    unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
                  dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntilMissingEndIf rfl] at hrun; simp [fail] at hrun
                | true =>
                  have hs1 : stepOne s1' .opUntil = { s1' with controlStack := c1' ++ [sentinelFrame], ip := ip' + 1 } := by
                    unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, Bool.not_false, ↓reduceIte]
                  have hs2 : stepOne s2' .opUntil = { s2' with controlStack := c2' ++ baseCtrl, ip := ip' + 1 } := by
                    unfold stepOne; simp only [s2', List.cons_append, hact, Bool.not_false, ↓reduceIte]
                  dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                  obtain ⟨cFin, hrFin⟩ :=
                    ih m (by omega) o1' o2' (ip' + 1) cs' stk alt c1' c2' hR' hni1 (by omega) hC hrun
                  exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
              | true =>
                rw [List.cons_append] at hactEq hact
                cases stk with
                | nil =>
                  have hs1 : stepOne s1' .opUntil = fail s1' .stackUnderflow := by
                    unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .stackUnderflow rfl] at hrun; simp [fail] at hrun
                | cons top srest =>
                  cases htb : toBool top with
                  | true =>
                    have hs1 : stepOne s1' .opUntil = { s1' with stack := srest, controlStack := c1' ++ [sentinelFrame], ip := ip' + 1 } := by
                      unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hs2 : stepOne s2' .opUntil = { s2' with stack := srest, controlStack := c2' ++ baseCtrl, ip := ip' + 1 } := by
                      unfold stepOne; simp only [s2', List.cons_append, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                    obtain ⟨cFin, hrFin⟩ :=
                      ih m (by omega) o1' o2' (ip' + 1) cs' srest alt c1' c2' hR' hni1 (by omega) hC hrun
                    exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
                  | false =>
                    cases inact with
                    | true =>
                      have hactC2 : executionIsActive c2' = true := by
                        simp only [executionIsActive, executionIsActive_append, hactBase, Bool.and_true] at hact
                        exact hact
                      rw [← ctrlRel_active hC, hinactLoop rfl] at hactC2
                      exact Bool.noConfusion hactC2
                    | false =>
                      have hs1 : stepOne s1' .opUntil = { s1' with stack := srest, ip := sIp + 1 } := by
                        unfold stepOne; simp only [s1', List.cons_append, hactEq, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      have hs2 : stepOne s2' .opUntil = { s2' with stack := srest, ip := sIp + 1 } := by
                        unfold stepOne; simp only [s2', List.cons_append, hact, htb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      dsimp only [s1'] at hs1; rw [hs1] at hrun; rw [hs2] at hrStep
                      obtain ⟨cFin, hrFin⟩ :=
                        ih m (by omega) o1' o2' (sIp + 1) cs' srest alt (.loop sIp false :: c1') (.loop sIp false :: c2')
                          hR' (hsafeLoop rfl).1 (hsafeLoop rfl).2 (.loop sIp false hsafeLoop hinactLoop hC) hrun
                      exact ⟨_, runsTo_trans (runsTo_trans hr2 hrStep) hrFin⟩
            | nil =>
              have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntil := by unfold stepOne; simp [s1', sentinelFrame]
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntil rfl] at hrun; simp [fail] at hrun
            | cond _ _ =>
              have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntil := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntil rfl] at hrun; simp [fail] at hrun
            | callFrame _ _ _ _ _ _ =>
              have hs1 : stepOne s1' .opUntil = fail s1' .unexpectedUntil := by unfold stepOne; simp [s1']
              dsimp only [s1'] at hs1; rw [hs1, runLoop_err m _ .unexpectedUntil rfl] at hrun; simp [fail] at hrun
          | _ => exact Bool.noConfusion hCtrlOp
  · cases n with
    | zero =>
      unfold runLoop at hrun; dsimp only [st1] at hu1 hrun; rw [hu1] at hrun
      simp only [show (0 : Nat) < (#[Opcode.opReturn]).size by decide, ↓reduceDIte, fail] at hrun
      have hstk := congrArg VmState.stack hrun; have halt := congrArg VmState.altStack hrun
      dsimp only at hstk halt; subst hstk; subst halt
      exact ⟨0, hr2⟩
    | succ m =>
      have hne := runLoop_nonzero_sentinel_ne_oof m
        { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } rfl rfl rfl rfl
      have hrun' : runLoop (m + 1) st1 = runLoop (m + 1) { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } := by
        unfold runLoop; dsimp only [st1] at hu1 ⊢; rw [hu1]
        have huS : unwindFrames { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } 1 =
            { st1 with ops := #[.opReturn], ip := 0, codeSep := 0, controlStack := [] } := by
          unfold unwindFrames; simp
        dsimp only [st1] at huS; simp only [List.length_nil, Nat.zero_add, huS]
      rw [hrun'] at hrun; exact absurd (congrArg VmState.error hrun) hne
  · unfold runLoop at hrun; dsimp only [st1] at hu1 hrun; rw [hu1] at hrun
    have hnotlt : ¬ (ip' < o1'.size) := by omega
    simp only [hnotlt, ↓reduceDIte] at hrun
    have hneAll : (inner1' ++ [sentinelFrame]).isEmpty = false := by simp
    simp only [hneAll, Bool.false_eq_true, ↓reduceIte, fail] at hrun
    have herr := congrArg VmState.error hrun; simp at herr

/-- Flexible bisimulation theorem with oracle callees and optional cross-transaction transport. -/
theorem bisim_runsTo_flex
    (R : Array Opcode → Array Opcode → Prop)
    (idMap : List (ByteArray × ByteArray))
    (fn1 fn2 : List (ByteArray × ByteArray))
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (hR_remap : ∀ o1 o2, R o1 o2 → OpsRemapInv idMap o1 o2)
    (hR_noTx : tx1 = tx2 ∨ ∀ o1 o2, R o1 o2 → ∀ i (hi : i < o1.size), isNoTxOp (o1[i]'hi) = true)
    (hMap_ok : ∀ id1 id2, (id1, id2) ∈ idMap →
      ∃ b1 b2 o1 o2,
        fnLookup fn1 id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn2 id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        (R o1 o2 ∨ OracleCalleeSim fn1 fn2 tx1 tx2 idx cfg ctrl o1 o2))
    {o1 o2 : Array Opcode} (hR : R o1 o2)
    (sin altIn sout altOut : List ByteArray) (cost1 : Nat)
    (hrun1 : RunsTo cost1
      { ops := o1, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
        controlStack := [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
      { ops := o1, ip := o1.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) :
    ∃ cost2, RunsTo cost2
      { ops := o2, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
        controlStack := ctrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      { ops := o2, ip := o2.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := ctrl, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
  have h0 := hrun1 0
  simp only [Nat.add_zero] at h0
  have hend :
      runLoop 0
        { ops := o1, ip := o1.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := [sentinelFrame], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } := by
    unfold runLoop unwindFrames sentinelFrame
    simp only [Nat.le_refl, ↓reduceIte, List.length_singleton, Nat.zero_lt_one]
    unfold unwindFrames; simp [fail]
  rw [hend] at h0
  exact bisim_core_flex R idMap fn1 fn2 tx1 tx2 idx cfg hcfg ctrl hact hR_remap hR_noTx hMap_ok o2 cs sout altOut cost1
    o1 o2 0 cs sin altIn [] [] hR (hR_remap o1 o2 hR).2.1 (Nat.zero_le _) .nil h0

end CashVM.MiniVmV2Bisim
