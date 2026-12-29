import CashVM.WhirM2Blake3V2CertBase

/-!
# CashVM.WhirM2Blake3V2CertLift

General function-table lifting lemma for CashVM `RunsTo` / `FnSpec`:
any certified `blob1` helper (`HasWhirM2V2Table fn` with `fnOut = fn`) automatically lifts
to any extended function table `fn'` that preserves all `whirM2V2_fnTable` lookups —
including `HasWhirM2V2Blob2Table`, `HasWhirM2V2Blob3Table`, `HasWhirM2V2Blob4Table`,
and intermediate tables after `OP_DEFINE 0x62` / `0x63` / `0x82`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode

/-! ## Section 1: Monotonicity & Lifting of `stepOne` and `unwindFrames` -/

/-- A function table `fn'` extends `fn` if every defined lookup in `fn` returns the same body in `fn'`. -/
def FnTableExtends (fn fn' : List (ByteArray × ByteArray)) : Prop :=
  ∀ id b, fnLookup fn id = some b → fnLookup fn' id = some b

private theorem executionIsActive_append (a b : List ControlEntry) :
    executionIsActive (a ++ b) = (executionIsActive a && executionIsActive b) := by
  induction a with
  | nil => simp [executionIsActive]
  | cons hd tl ih =>
    cases hd with
    | cond c => cases c <;> simp [executionIsActive, ih]
    | loop _ _ => simp [executionIsActive, ih]
    | callFrame _ _ _ => simp [executionIsActive, ih]

private theorem executionIsActive_append_true (a b : List ControlEntry) (hb : executionIsActive b = true) :
    executionIsActive (a ++ b) = executionIsActive a := by
  rw [executionIsActive_append, hb, Bool.and_true]

private theorem unaryNumOp_indep (st : VmState) (f : Int → Int) :
    (unaryNumOp st f).controlStack = st.controlStack ∧
    (unaryNumOp st f).fnTable = st.fnTable ∧
    ∀ ctrl' fn', unaryNumOp { st with controlStack := ctrl', fnTable := fn' } f =
      { unaryNumOp st f with controlStack := ctrl', fnTable := fn' } := by
  rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
  unfold unaryNumOp; dsimp only
  cases stack with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons a rest =>
    cases h1 : decodeNum cfg a cfg.requireMinimalEncoding with
    | error e => exact ⟨by simp [h1, fail], by simp [h1, fail], fun _ _ => by simp [h1, fail]⟩
    | ok x =>
      cases h2 : encodeNumChecked cfg (f x) cfg.maxVmNumberLength with
      | error e => exact ⟨by simp [h1, h2, fail], by simp [h1, h2, fail], fun _ _ => by simp [h1, h2, fail]⟩
      | ok out => exact ⟨by simp [h1, h2], by simp [h1, h2], fun _ _ => by simp [h1, h2]⟩

private theorem binaryNumOp_indep (st : VmState) (f : Int → Int → Int) :
    (binaryNumOp st f).controlStack = st.controlStack ∧
    (binaryNumOp st f).fnTable = st.fnTable ∧
    ∀ ctrl' fn', binaryNumOp { st with controlStack := ctrl', fnTable := fn' } f =
      { binaryNumOp st f with controlStack := ctrl', fnTable := fn' } := by
  rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
  unfold binaryNumOp; dsimp only
  cases stack with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons b r1 =>
    cases r1 with
    | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | cons a rest =>
      cases h1 : decodeNum cfg a cfg.requireMinimalEncoding with
      | error e => exact ⟨by simp [h1, fail], by simp [h1, fail], fun _ _ => by simp [h1, fail]⟩
      | ok x =>
        cases h2 : decodeNum cfg b cfg.requireMinimalEncoding with
        | error e => exact ⟨by simp [h1, h2, fail], by simp [h1, h2, fail], fun _ _ => by simp [h1, h2, fail]⟩
        | ok y =>
          cases h3 : encodeNumChecked cfg (f x y) cfg.maxVmNumberLength with
          | error e => exact ⟨by simp [h1, h2, h3, fail], by simp [h1, h2, h3, fail], fun _ _ => by simp [h1, h2, h3, fail]⟩
          | ok out => exact ⟨by simp [h1, h2, h3], by simp [h1, h2, h3], fun _ _ => by simp [h1, h2, h3]⟩

private theorem binaryCmpOp_indep (st : VmState) (f : Int → Int → Bool) :
    (binaryCmpOp st f).controlStack = st.controlStack ∧
    (binaryCmpOp st f).fnTable = st.fnTable ∧
    ∀ ctrl' fn', binaryCmpOp { st with controlStack := ctrl', fnTable := fn' } f =
      { binaryCmpOp st f with controlStack := ctrl', fnTable := fn' } := by
  rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
  unfold binaryCmpOp; dsimp only
  cases stack with
  | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | cons b r1 =>
    cases r1 with
    | nil => exact ⟨rfl, rfl, fun _ _ => rfl⟩
    | cons a rest =>
      cases h1 : decodeNum cfg a cfg.requireMinimalEncoding with
      | error e => exact ⟨by simp [h1, fail], by simp [h1, fail], fun _ _ => by simp [h1, fail]⟩
      | ok x =>
        cases h2 : decodeNum cfg b cfg.requireMinimalEncoding with
        | error e => exact ⟨by simp [h1, h2, fail], by simp [h1, h2, fail], fun _ _ => by simp [h1, h2, fail]⟩
        | ok y => exact ⟨by simp [h1, h2], by simp [h1, h2], fun _ _ => by simp [h1, h2]⟩

private theorem lift_of_indep {st : VmState} (f : VmState → VmState)
    (hc : (f st).controlStack = st.controlStack)
    (hf : (f st).fnTable = st.fnTable)
    (hi : ∀ ctrl' fn', f { st with controlStack := ctrl', fnTable := fn' } = { f st with controlStack := ctrl', fnTable := fn' }) :
    st.fnTable.length ≤ (f st).fnTable.length ∧
    ((f st).error = none → (f st).fnTable.length = st.fnTable.length →
      (f st).fnTable = st.fnTable ∧
      ∀ (ctrl : List ControlEntry) (fn' : List (ByteArray × ByteArray)),
        FnTableExtends st.fnTable fn' →
        f { st with controlStack := st.controlStack ++ ctrl, fnTable := fn' } =
          { f st with controlStack := (f st).controlStack ++ ctrl, fnTable := fn' }) :=
  ⟨by rw [hf]; exact Nat.le_refl _, fun _ _ => ⟨hf, fun ctrl fn' _ => by rw [hc]; exact hi (st.controlStack ++ ctrl) fn'⟩⟩

private theorem stepActive_nonFunc_indep (st : VmState) (op : Opcode)
    (hnd : op ≠ .opDefine) (hni : op ≠ .opInvoke) :
    (stepActive st op).controlStack = st.controlStack ∧
    (stepActive st op).fnTable = st.fnTable ∧
    ∀ ctrl' fn', stepActive { st with controlStack := ctrl', fnTable := fn' } op =
      { stepActive st op with controlStack := ctrl', fnTable := fn' } := by
  cases op with
  | opDefine => exact absurd rfl hnd
  | opInvoke => exact absurd rfl hni
  | op1Add | op1Sub | opNegate | opAbs | opNot | op0NotEqual =>
    exact unaryNumOp_indep st _
  | opAdd | opSub | opMul | opMin | opMax =>
    exact binaryNumOp_indep st _
  | opBoolAnd | opBoolOr | opNumEqual | opNumNotEqual | opLessThan | opGreaterThan
  | opLessThanOrEqual | opGreaterThanOrEqual =>
    exact binaryCmpOp_indep st _
  | _ =>
    rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
    simp only [stepActive, pushChecked, fail]
    refine ⟨?_, ?_, ?_⟩
    · repeat (any_goals split)
      all_goals first | rfl | trivial
    · repeat (any_goals split)
      all_goals first | rfl | trivial
    · intro ctrl' fn'
      repeat (any_goals split)
      all_goals simp_all

private theorem stepActive_fnTable_len_and_lift (st : VmState) (op : Opcode) :
    st.fnTable.length ≤ (stepActive st op).fnTable.length ∧
    ((stepActive st op).error = none → (stepActive st op).fnTable.length = st.fnTable.length →
      (stepActive st op).fnTable = st.fnTable ∧
      ∀ (ctrl : List ControlEntry) (fn' : List (ByteArray × ByteArray)),
        FnTableExtends st.fnTable fn' →
        stepActive { st with controlStack := st.controlStack ++ ctrl, fnTable := fn' } op =
          { stepActive st op with controlStack := (stepActive st op).controlStack ++ ctrl, fnTable := fn' }) := by
  by_cases h1 : op = .opDefine
  · subst h1
    rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
    simp only [stepActive]
    cases stack with
    | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
    | cons fnId r1 =>
      cases r1 with
      | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
      | cons fnBody rest =>
        dsimp only
        by_cases hlen : fnId.size > cfg.maxFunctionIdLength
        · simp [hlen, fail]
        · simp only [hlen, ↓reduceIte]
          cases hdup : (fnLookup fn fnId).isSome with
          | true => simp [fail]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            exact ⟨Nat.le_succ _, fun _ h => by omega⟩
  · by_cases h2 : op = .opInvoke
    · subst h2
      rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
      simp only [stepActive]
      cases stack with
      | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
      | cons fnId srest =>
        dsimp only
        cases hlook : fnLookup fn fnId with
        | none => exact ⟨by simp [hlook, fail], fun herr _ => by simp [hlook, fail] at herr⟩
        | some body =>
          cases hdec : decodeBytecode body with
          | none => exact ⟨by simp [hlook, hdec, fail], fun herr _ => by simp [hlook, hdec, fail] at herr⟩
          | some bodyOps =>
            refine ⟨by simp [hlook, hdec], fun _ _ => ⟨by simp [hlook, hdec], fun ctrl fn' hext => ?_⟩⟩
            have hlook' := hext fnId body hlook
            simp [hlook, hlook', hdec, List.cons_append]
    · have ⟨hc, hf, hi⟩ := stepActive_nonFunc_indep st op h1 h2
      exact lift_of_indep (fun s => stepActive s op) hc hf hi

private theorem stepOne_fnTable_len_and_lift (st : VmState) (op : Opcode) :
    st.fnTable.length ≤ (stepOne st op).fnTable.length ∧
    ((stepOne st op).error = none → (stepOne st op).fnTable.length = st.fnTable.length →
      (stepOne st op).fnTable = st.fnTable ∧
      ∀ (ctrl : List ControlEntry) (fn' : List (ByteArray × ByteArray)),
        executionIsActive ctrl = true → FnTableExtends st.fnTable fn' →
        stepOne { st with controlStack := st.controlStack ++ ctrl, fnTable := fn' } op =
          { stepOne st op with controlStack := (stepOne st op).controlStack ++ ctrl, fnTable := fn' }) := by
  have hOther : op ≠ .opIf → op ≠ .opNotIf → op ≠ .opElse → op ≠ .opEndIf → op ≠ .opBegin → op ≠ .opUntil →
      st.fnTable.length ≤ (stepOne st op).fnTable.length ∧
      ((stepOne st op).error = none → (stepOne st op).fnTable.length = st.fnTable.length →
        (stepOne st op).fnTable = st.fnTable ∧
        ∀ (ctrl : List ControlEntry) (fn' : List (ByteArray × ByteArray)),
          executionIsActive ctrl = true → FnTableExtends st.fnTable fn' →
          stepOne { st with controlStack := st.controlStack ++ ctrl, fnTable := fn' } op =
            { stepOne st op with controlStack := (stepOne st op).controlStack ++ ctrl, fnTable := fn' }) := by
    intro h1 h2 h3 h4 h5 h6
    have hEqStep : ∀ s : VmState, stepOne s op = if !executionIsActive s.controlStack then { s with ip := s.ip + 1 } else stepActive s op := by
      intro s; cases op <;> simp_all [stepOne]
    rw [hEqStep st]
    by_cases hact : executionIsActive st.controlStack = true
    · have hnot : (!executionIsActive st.controlStack) = false := by simp [hact]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have ⟨hlen, hlift⟩ := stepActive_fnTable_len_and_lift st op
      refine ⟨hlen, fun herr heq => ?_⟩
      have ⟨hfn, hst⟩ := hlift herr heq
      refine ⟨hfn, fun ctrl fn' hctrl hext => ?_⟩
      rw [hEqStep _]
      have hact' : executionIsActive (st.controlStack ++ ctrl) = true := by
        rw [executionIsActive_append_true _ _ hctrl]; exact hact
      simp only [hact', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hst ctrl fn' hext
    · have hactf : executionIsActive st.controlStack = false := Bool.eq_false_iff.mpr hact
      have hnot : (!executionIsActive st.controlStack) = true := by simp [hactf]
      simp only [hnot, ↓reduceIte]
      refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => ?_⟩⟩
      rw [hEqStep _]
      have hact' : executionIsActive (st.controlStack ++ ctrl) = false := by
        rw [executionIsActive_append_true _ _ hctrl]; exact hactf
      simp [hact']
  cases op with
  | opIf | opNotIf =>
    rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
    simp only [stepOne]
    by_cases hact : executionIsActive ctrl0 = true
    · simp only [hact, ↓reduceIte]
      cases stack with
      | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
      | cons top rest =>
        refine ⟨Nat.le_refl _, fun _ _ => ⟨rfl, fun ctrl fn' hctrl _ => by
          simp [executionIsActive_append_true _ _ hctrl, hact, List.cons_append]⟩⟩
    · have hactf : executionIsActive ctrl0 = false := Bool.eq_false_iff.mpr hact
      simp only [hactf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => by
        simp [executionIsActive_append_true _ _ hctrl, hactf, List.cons_append]⟩⟩
  | opBegin =>
    rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
    simp only [stepOne]
    by_cases hact : executionIsActive ctrl0 = true
    · simp only [hact, ↓reduceIte]
      refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => by
        simp [executionIsActive_append_true _ _ hctrl, hact, List.cons_append]⟩⟩
    · have hactf : executionIsActive ctrl0 = false := Bool.eq_false_iff.mpr hact
      simp only [hactf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => by
        simp [executionIsActive_append_true _ _ hctrl, hactf, List.cons_append]⟩⟩
  | opElse | opEndIf =>
    rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
    simp only [stepOne]
    cases ctrl0 with
    | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
    | cons hd tl =>
      cases hd with
      | cond b =>
        exact ⟨Nat.le_refl _, fun _ _ => ⟨rfl, fun ctrl fn' _ _ => by simp [List.cons_append]⟩⟩
      | loop _ _ | callFrame _ _ _ =>
        exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
  | opUntil =>
    rcases st with ⟨ops, ip, cs, stack, alt, ctrl0, fn, tx, idx, cfg, err⟩
    simp only [stepOne]
    cases ctrl0 with
    | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
    | cons hd tl =>
      cases hd with
      | loop startIp inactive =>
        dsimp only
        by_cases hact : executionIsActive (.loop startIp inactive :: tl) = true
        · have hnot : (!executionIsActive (.loop startIp inactive :: tl)) = false := by simp [hact]
          simp only [hnot, Bool.false_eq_true, ↓reduceIte]
          cases stack with
          | nil => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
          | cons top srest =>
            by_cases htb : toBool top = true
            · simp only [htb, ↓reduceIte]
              refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => ?_⟩⟩
              have hact' : executionIsActive (.loop startIp inactive :: (tl ++ ctrl)) = true := by
                have := executionIsActive_append_true (.loop startIp inactive :: tl) ctrl hctrl
                simpa [List.cons_append, hact] using this
              simp [hact', htb, List.cons_append]
            · have htbf : toBool top = false := Bool.eq_false_iff.mpr htb
              simp only [htbf, Bool.false_eq_true, ↓reduceIte]
              refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => ?_⟩⟩
              have hact' : executionIsActive (.loop startIp inactive :: (tl ++ ctrl)) = true := by
                have := executionIsActive_append_true (.loop startIp inactive :: tl) ctrl hctrl
                simpa [List.cons_append, hact] using this
              simp [hact', htbf, List.cons_append]
        · have hactf : executionIsActive (.loop startIp inactive :: tl) = false := Bool.eq_false_iff.mpr hact
          have hnot : (!executionIsActive (.loop startIp inactive :: tl)) = true := by simp [hactf]
          simp only [hnot, ↓reduceIte]
          cases inactive with
          | true =>
            refine ⟨Nat.le_refl _, fun _ _ => ⟨by simp, fun ctrl fn' hctrl _ => ?_⟩⟩
            have hact' : executionIsActive (.loop startIp true :: (tl ++ ctrl)) = false := by
              have := executionIsActive_append_true (.loop startIp true :: tl) ctrl hctrl
              simpa [List.cons_append, hactf] using this
            simp [hact', List.cons_append]
          | false => exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
      | cond _ | callFrame _ _ _ =>
        exact ⟨Nat.le_refl _, fun herr _ => by simp [fail] at herr⟩
  | _ => exact hOther (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)

private theorem unwindFrames_fnTable (st : VmState) (n : Nat) :
    (unwindFrames st n).fnTable = st.fnTable := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    unfold unwindFrames; split
    · cases st.controlStack with
      | nil => rfl
      | cons hd tl =>
        cases hd with
        | callFrame _ _ _ => exact ih _
        | _ => rfl
    · rfl

private theorem unwindFrames_error (st : VmState) (n : Nat) :
    (unwindFrames st n).error = st.error := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    unfold unwindFrames; split
    · cases st.controlStack with
      | nil => rfl
      | cons hd tl =>
        cases hd with
        | callFrame _ _ _ => exact ih _
        | _ => rfl
    · rfl

private theorem runLoop_fnTable_len (k : Nat) (st : VmState) :
    st.fnTable.length ≤ (runLoop k st).fnTable.length := by
  induction k generalizing st with
  | zero =>
    unfold runLoop
    cases st.error with
    | some _ => exact Nat.le_refl _
    | none =>
      dsimp only
      split
      · simp [fail, unwindFrames_fnTable]
      · split <;> simp [fail, unwindFrames_fnTable]
  | succ k ih =>
    unfold runLoop
    cases st.error with
    | some _ => exact Nat.le_refl _
    | none =>
      dsimp only
      split
      · rename_i hlt
        let u := unwindFrames st (st.controlStack.length + 1)
        have h1 := (stepOne_fnTable_len_and_lift u (u.ops[u.ip]'hlt)).1
        have h2 := ih (stepOne u (u.ops[u.ip]'hlt))
        have hu : u.fnTable = st.fnTable := unwindFrames_fnTable st (st.controlStack.length + 1)
        rw [hu] at h1
        exact Nat.le_trans h1 h2
      · split <;> simp [fail, unwindFrames_fnTable]

private def sentOps : Array Opcode := #[.opNop]
private def sentFrame : ControlEntry := .callFrame sentOps 0 0

private theorem unwindFrames_split_append (n : Nat) (st : VmState) (inner tail : List ControlEntry)
    (fn' : List (ByteArray × ByteArray)) (hn : inner.length ≤ n) :
    (∃ (u : VmState) (inner' : List ControlEntry),
      unwindFrames { st with controlStack := inner } (inner.length + 1) = { u with controlStack := inner' } ∧
      (u.ip < u.ops.size ∨ ¬ inner'.isEmpty) ∧
      unwindFrames { st with controlStack := inner ++ tail, fnTable := fn' } (n + 1) =
        { u with controlStack := inner' ++ tail, fnTable := fn' }) ∨
    (∃ (u : VmState),
      unwindFrames { st with controlStack := inner } (inner.length + 1) = { u with controlStack := [] } ∧
      u.ops.size ≤ u.ip ∧
      unwindFrames { st with controlStack := inner ++ tail, fnTable := fn' } (n + 1) =
        unwindFrames { u with controlStack := tail, fnTable := fn' } (n - inner.length + 1)) := by
  induction inner generalizing st n with
  | nil =>
    by_cases hlt : st.ip < st.ops.size
    · left
      refine ⟨st, [], ?_, Or.inl hlt, ?_⟩
      · unfold unwindFrames; simp [Nat.not_le_of_lt hlt]
      · unfold unwindFrames; simp [Nat.not_le_of_lt hlt]
    · right
      refine ⟨st, ?_, Nat.le_of_not_lt hlt, ?_⟩
      · unfold unwindFrames; simp [Nat.le_of_not_lt hlt]
      · simp
  | cons hd tl ih =>
    by_cases hlt : st.ip < st.ops.size
    · left
      refine ⟨st, hd :: tl, ?_, Or.inl hlt, ?_⟩
      · unfold unwindFrames; simp [Nat.not_le_of_lt hlt]
      · unfold unwindFrames; simp [Nat.not_le_of_lt hlt]
    · have hge : st.ops.size ≤ st.ip := Nat.le_of_not_lt hlt
      cases hd with
      | callFrame sOps sIp sCs =>
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
        have hn' : tl.length ≤ n' := by simp at hn; omega
        have hstep := ih n' { st with ops := sOps, ip := sIp, codeSep := sCs } hn'
        have hEq1 : unwindFrames { st with controlStack := .callFrame sOps sIp sCs :: tl }
            ((.callFrame sOps sIp sCs :: tl).length + 1) =
            unwindFrames { st with ops := sOps, ip := sIp, codeSep := sCs, controlStack := tl } (tl.length + 1) := by
          simp [unwindFrames, hge]
        have hEq2 : unwindFrames { st with controlStack := (.callFrame sOps sIp sCs :: tl) ++ tail, fnTable := fn' }
            (n' + 1 + 1) =
            unwindFrames { st with ops := sOps, ip := sIp, codeSep := sCs, controlStack := tl ++ tail, fnTable := fn' }
            (n' + 1) := by
          simp [unwindFrames, hge]
        rcases hstep with ⟨u, inner', h1, h2, h3⟩ | ⟨u, h1, h2, h3⟩
        · left; exact ⟨u, inner', hEq1.trans h1, h2, hEq2.trans h3⟩
        · right
          refine ⟨u, hEq1.trans h1, h2, hEq2.trans ?_⟩
          simpa [Nat.succ_sub_succ] using h3
      | cond b =>
        left
        refine ⟨st, .cond b :: tl, ?_, Or.inr (by simp), ?_⟩
        · unfold unwindFrames; simp [hge]
        · unfold unwindFrames; simp [hge]
      | loop sip inact =>
        left
        refine ⟨st, .loop sip inact :: tl, ?_, Or.inr (by simp), ?_⟩
        · unfold unwindFrames; simp [hge]
        · unfold unwindFrames; simp [hge]

private theorem runLoop_zero_of_unw {st u : VmState}
    (hu : unwindFrames st (st.controlStack.length + 1) = u) (he : st.error = none) :
    runLoop 0 st = if u.ip < u.ops.size then fail u .outOfFuel
                   else if u.controlStack.isEmpty then u else fail u .unclosedControlStack := by
  unfold runLoop; rw [he]; dsimp only; rw [hu]
  by_cases h : u.ip < u.ops.size <;> simp [h]

private theorem runLoop_succ_of_unw {k : Nat} {st u : VmState}
    (hu : unwindFrames st (st.controlStack.length + 1) = u) (he : st.error = none) :
    runLoop (k + 1) st =
      if h : u.ip < u.ops.size then runLoop k (stepOne u (u.ops[u.ip]'h))
      else if u.controlStack.isEmpty then u else fail u .unclosedControlStack := by
  conv => lhs; unfold runLoop
  rw [he]; dsimp only; rw [hu]

private theorem runLoop_eq_of_unwind_eq (fuel : Nat) (s1 s2 : VmState)
    (he1 : s1.error = none) (he2 : s2.error = none)
    (hu : unwindFrames s1 (s1.controlStack.length + 1) = unwindFrames s2 (s2.controlStack.length + 1)) :
    runLoop fuel s1 = runLoop fuel s2 := by
  cases fuel with
  | zero => rw [runLoop_zero_of_unw hu he1, runLoop_zero_of_unw rfl he2]
  | succ f => rw [runLoop_succ_of_unw hu he1, runLoop_succ_of_unw rfl he2]

private theorem runLoop_lift_inner (k : Nat) (st stEnd : VmState) (inner : List ControlEntry)
    (herr : st.error = none)
    (hEndErr : stEnd.error = none)
    (hEndFn : stEnd.fnTable = st.fnTable)
    (hRunNil : runLoop k { st with controlStack := inner } = stEnd)
    (hRunSent : (runLoop k { st with controlStack := inner ++ [sentFrame] }).error = some .outOfFuel) :
    ∀ (ctrl : List ControlEntry) (fn' : List (ByteArray × ByteArray)) (fuel : Nat),
      executionIsActive ctrl = true →
      FnTableExtends st.fnTable fn' →
      runLoop (k + fuel) { st with controlStack := inner ++ ctrl, fnTable := fn' } =
        runLoop fuel { stEnd with controlStack := ctrl, fnTable := fn' } := by
  induction k generalizing st inner with
  | zero =>
    intro ctrl fn' fuel _ _
    have hsplitSent := unwindFrames_split_append (inner.length + 1) st inner [sentFrame] st.fnTable (Nat.le_succ _)
    have hsplitCtrl := unwindFrames_split_append (inner.length + ctrl.length) st inner ctrl fn' (Nat.le_add_right _ _)
    rcases hsplitSent with ⟨u, inner', hNilU, hCase, _⟩ | ⟨u, hNilU, hGeU, _⟩
    · exfalso
      have hrl := (runLoop_zero_of_unw hNilU herr).symm.trans hRunNil
      by_cases hlt : u.ip < u.ops.size
      · simp [hlt, fail] at hrl; rw [← hrl] at hEndErr; cases hEndErr
      · have hne : inner'.isEmpty = false := by
          rcases hCase with h1 | h2
          · exact absurd h1 hlt
          · exact Bool.eq_false_iff.mpr h2
        simp [hlt, hne, fail] at hrl; rw [← hrl] at hEndErr; cases hEndErr
    · have huEq : { u with controlStack := [] } = stEnd := by
        have hrl := (runLoop_zero_of_unw hNilU herr).symm.trans hRunNil
        simp [Nat.not_lt_of_ge hGeU] at hrl
        exact hrl
      have hCtrlU : unwindFrames { st with controlStack := inner ++ ctrl, fnTable := fn' } ((inner ++ ctrl).length + 1) =
          unwindFrames { stEnd with controlStack := ctrl, fnTable := fn' } (ctrl.length + 1) := by
        rcases hsplitCtrl with ⟨u2, inner2, hNilU2, hCase2, _⟩ | ⟨u2, hNilU2, _, hCtrlU2⟩
        · rw [hNilU] at hNilU2
          have h1 : inner2 = [] := (congrArg VmState.controlStack hNilU2).symm
          have h2 : u2.ops = u.ops ∧ u2.ip = u.ip := ⟨(congrArg VmState.ops hNilU2).symm, (congrArg VmState.ip hNilU2).symm⟩
          rcases hCase2 with hlt | hne
          · rw [h2.1, h2.2] at hlt; omega
          · simp [h1] at hne
        · rw [hNilU] at hNilU2
          have hEqU : ({ u2 with controlStack := ctrl, fnTable := fn' } : VmState) =
              { stEnd with controlStack := ctrl, fnTable := fn' } := by
            rw [← huEq]; cases u; cases u2; simp at hNilU2; simp [hNilU2]
          simp only [List.length_append, Nat.add_sub_cancel_left] at hCtrlU2 ⊢
          rw [hCtrlU2, hEqU]
      simp only [Nat.zero_add]
      exact runLoop_eq_of_unwind_eq fuel _ _ herr hEndErr hCtrlU
  | succ k' ih =>
    intro ctrl fn' fuel hctrl hext
    have hsplitSent := unwindFrames_split_append (inner.length + 1) st inner [sentFrame] st.fnTable (Nat.le_succ _)
    have hsplitCtrl := unwindFrames_split_append (inner.length + ctrl.length) st inner ctrl fn' (Nat.le_add_right _ _)
    rcases hsplitSent with ⟨u, inner', hNilU, hCase, hSentU⟩ | ⟨u, hNilU, hGeU, hSentU⟩
    · have hlt : u.ip < u.ops.size := by
        rcases Nat.lt_or_ge u.ip u.ops.size with h | hge
        · exact h
        · exfalso
          have hnot : ¬ (u.ip < u.ops.size) := Nat.not_lt_of_ge hge
          have hrl := (runLoop_succ_of_unw (k := k') hNilU herr).symm.trans hRunNil
          have hne : inner'.isEmpty = false := by
            rcases hCase with h1 | h2
            · exact absurd h1 hnot
            · exact Bool.eq_false_iff.mpr h2
          simp [hnot, hne, fail] at hrl; rw [← hrl] at hEndErr; cases hEndErr
      have huFn : u.fnTable = st.fnTable := by
        have h1 := unwindFrames_fnTable { st with controlStack := inner } (inner.length + 1)
        rw [hNilU] at h1; exact h1
      have hCtrlU : unwindFrames { st with controlStack := inner ++ ctrl, fnTable := fn' } ((inner ++ ctrl).length + 1) =
          { u with controlStack := inner' ++ ctrl, fnTable := fn' } := by
        rcases hsplitCtrl with ⟨u2, inner2, hNilU2, _, hCtrlU2⟩ | ⟨u2, hNilU2, hGe2, _⟩
        · rw [hNilU] at hNilU2
          have hEq1 : inner2 = inner' := (congrArg VmState.controlStack hNilU2).symm
          have hEqU : ({ u2 with controlStack := inner2 ++ ctrl, fnTable := fn' } : VmState) =
              { u with controlStack := inner' ++ ctrl, fnTable := fn' } := by
            subst hEq1; cases u; cases u2; simp at hNilU2; simp [hNilU2]
          simpa [List.length_append] using hCtrlU2.trans hEqU
        · rw [hNilU] at hNilU2
          have h1 : u2.ops = u.ops ∧ u2.ip = u.ip := ⟨(congrArg VmState.ops hNilU2).symm, (congrArg VmState.ip hNilU2).symm⟩
          rw [h1.1, h1.2] at hGe2; omega
      let op := u.ops[u.ip]'hlt
      let st1 := stepOne { u with controlStack := inner' } op
      have hRunNil1 : runLoop k' st1 = stEnd := by
        have hrl := (runLoop_succ_of_unw (k := k') hNilU herr).symm.trans hRunNil
        simpa [hlt, st1, op] using hrl
      have hSt1Err : st1.error = none := by
        cases he : st1.error with
        | none => rfl
        | some e =>
          have hrl := hRunNil1; rw [runLoop] at hrl; rw [he] at hrl
          rw [← hrl] at hEndErr; simp [he] at hEndErr
      have hSt1FnLen : st1.fnTable.length = u.fnTable.length := by
        have h1 := (stepOne_fnTable_len_and_lift { u with controlStack := inner' } op).1
        have h2 := runLoop_fnTable_len k' st1
        rw [hRunNil1, hEndFn, ← huFn] at h2
        exact Nat.le_antisymm h2 h1
      have ⟨hSt1Fn, hSt1Lift⟩ := (stepOne_fnTable_len_and_lift { u with controlStack := inner' } op).2 hSt1Err hSt1FnLen
      have hSt1Fn' : st1.fnTable = st.fnTable := hSt1Fn.trans huFn
      have hStepSent : stepOne { u with controlStack := inner' ++ [sentFrame], fnTable := st.fnTable } op =
          { st1 with controlStack := st1.controlStack ++ [sentFrame] } := by
        have h := hSt1Lift [sentFrame] st.fnTable (by decide) (fun _ _ h => by simpa [huFn] using h)
        change stepOne { u with controlStack := inner' ++ [sentFrame], fnTable := st.fnTable } op =
          { st1 with controlStack := st1.controlStack ++ [sentFrame], fnTable := st1.fnTable }
        rw [hSt1Fn']; exact h
      have hStepCtrl : stepOne { u with controlStack := inner' ++ ctrl, fnTable := fn' } op =
          { st1 with controlStack := st1.controlStack ++ ctrl, fnTable := fn' } := by
        have h := hSt1Lift ctrl fn' hctrl (by simpa [huFn] using hext)
        simpa [st1] using h
      have hSentU' : unwindFrames { st with controlStack := inner ++ [sentFrame] } ((inner ++ [sentFrame]).length + 1) =
          { u with controlStack := inner' ++ [sentFrame], fnTable := st.fnTable } := by
        simpa [List.length_append] using hSentU
      have hRunSent1 : (runLoop k' { st1 with controlStack := st1.controlStack ++ [sentFrame] }).error = some .outOfFuel := by
        have hrl := runLoop_succ_of_unw (k := k') hSentU' herr
        rw [hrl] at hRunSent
        simpa [hlt, op, hStepSent] using hRunSent
      have hIh := ih st1 st1.controlStack hSt1Err (by rw [hSt1Fn', hEndFn]) (by simpa using hRunNil1) hRunSent1
        ctrl fn' fuel hctrl (by simpa [hSt1Fn'] using hext)
      rw [Nat.succ_add, runLoop_succ_of_unw hCtrlU herr]
      simp only [hlt, ↓reduceDIte, op, hStepCtrl]
      exact hIh
    · exfalso
      have hUnwS : unwindFrames { st with controlStack := inner ++ [sentFrame] } ((inner ++ [sentFrame]).length + 1) =
          { u with ops := sentOps, ip := 0, codeSep := 0, controlStack := [], fnTable := st.fnTable } := by
        simp only [List.length_append, List.length_singleton]
        rw [hSentU]
        simp [Nat.add_sub_cancel_left, unwindFrames, hGeU, sentFrame, sentOps]
      have hrl := runLoop_succ_of_unw (k := k') hUnwS herr
      rw [hrl] at hRunSent
      have hStepNop : stepOne { u with ops := sentOps, ip := 0, codeSep := 0, controlStack := [], fnTable := st.fnTable }
          (sentOps[0]'(by decide)) =
          { u with ops := sentOps, ip := 1, codeSep := 0, controlStack := [], fnTable := st.fnTable } := by
        simp [sentOps, stepOne, stepActive, executionIsActive]
      have hIpLt : (0 : Nat) < sentOps.size := by decide
      simp only [hIpLt, ↓reduceDIte, hStepNop] at hRunSent
      have huErr : u.error = none := by
        have h1 := unwindFrames_error { st with controlStack := inner } (inner.length + 1)
        rw [hNilU] at h1; exact h1.trans herr
      have hHalt : (runLoop k' { u with ops := sentOps, ip := 1, codeSep := 0, controlStack := [], fnTable := st.fnTable }).error = none := by
        cases k' <;> simp [runLoop, huErr, unwindFrames, sentOps]
      rw [hHalt] at hRunSent; cases hRunSent

/-! ## Section 2: Public Lifting Theorems for `FnSpec` -/

/-- **General `FnSpec` Function-Table Lifting Theorem:**
    Any `RunsTo cost` proved at `fnTable = fn0` (with `fnOut = fn0`, `ip = ops.size`) for ALL active
    `controlStack`s lifts cleanly to ANY `fn'` extending `fn0` (same `cost`, same `sout`, same `altOut`). -/
theorem runsTo_fnTable_lift_of_all_ctrl {ops : Array Opcode} {tx : Tx} {idx cs cost : Nat} {cfg : VmConfig}
    {fn0 fn' : List (ByteArray × ByteArray)} {sin alt sout altOut : List ByteArray}
    (hall : ∀ ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := ops, ip := 0, codeSep := cs, stack := sin, altStack := alt,
          controlStack := ctrl, fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (hext : FnTableExtends fn0 fn') :
    ∀ ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := ops, ip := 0, codeSep := cs, stack := sin, altStack := alt,
          controlStack := ctrl, fnTable := fn', tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := ops, ip := ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fn', tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hNil : runLoop cost
      { ops := ops, ip := 0, codeSep := cs, stack := sin, altStack := alt,
        controlStack := [], fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
      { ops := ops, ip := ops.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h := hall [] (by decide) 0
    simp only [Nat.add_zero] at h
    rw [h]; simp [runLoop, unwindFrames]
  have hSent : (runLoop cost
      { ops := ops, ip := 0, codeSep := cs, stack := sin, altStack := alt,
        controlStack := [sentFrame], fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none }).error =
      some .outOfFuel := by
    have h := hall [sentFrame] (by decide) 0
    simp only [Nat.add_zero] at h
    rw [h]; simp [runLoop, unwindFrames, sentFrame, sentOps, fail]
  intro ctrl hctrl fuel
  exact runLoop_lift_inner cost
    { ops := ops, ip := 0, codeSep := cs, stack := sin, altStack := alt,
      controlStack := [], fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    { ops := ops, ip := ops.size, codeSep := cs, stack := sout, altStack := altOut,
      controlStack := [], fnTable := fn0, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    [] rfl rfl rfl hNil hSent ctrl fn' fuel hctrl hext

/-! ## Section 3: Disjoint-Prefix Key Checks for `blob2`, `blob3`, `blob4` -/

private def m2v2KeysDisjoint (xs ys : List ByteArray) : Bool :=
  xs.all (fun x => ys.all (fun y => !(x == y)))

private theorem fnLookup_mem_keys {tbl : List (ByteArray × ByteArray)} {k v : ByteArray}
    (hlk : fnLookup tbl k = some v) : k ∈ tbl.map Prod.fst := by
  induction tbl with
  | nil => simp [fnLookup] at hlk
  | cons hd tl ih =>
    simp only [fnLookup] at hlk
    split at hlk
    · rename_i heq
      have h1 : hd.1 = k := beq_iff_eq.mp heq
      rw [← h1]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hlk)

private theorem fnLookup_append_some_local {a b : List (ByteArray × ByteArray)} {k v : ByteArray}
    (h : fnLookup a k = some v) : fnLookup (a ++ b) k = some v := by
  induction a with
  | nil => simp [fnLookup] at h
  | cons hd tl ih =>
    simp only [List.cons_append, fnLookup] at h ⊢
    split at h
    · rename_i heq; simp [heq, h]
    · rename_i hne; simp [hne]; exact ih h

private theorem fnLookup_prepend_disjoint {pfx tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (hnot : ∀ x ∈ pfx.map Prod.fst, (x == k) = false) :
    fnLookup (pfx ++ tbl) k = fnLookup tbl k := by
  induction pfx with
  | nil => rfl
  | cons hd tl ih =>
    have hne : (hd.1 == k) = false := hnot hd.1 List.mem_cons_self
    simp only [List.cons_append, fnLookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hnot x (List.mem_cons_of_mem _ hx))

theorem fnTableExtends_prefix_tail (pfx tail : List (ByteArray × ByteArray))
    (hdisj : m2v2KeysDisjoint (pfx.map Prod.fst) (whirM2V2_fnTable.map Prod.fst) = true) :
    FnTableExtends whirM2V2_fnTable (pfx ++ whirM2V2_fnTable ++ tail) := by
  intro id b hlk
  have hkMem := fnLookup_mem_keys hlk
  rw [List.append_assoc]
  rw [fnLookup_prepend_disjoint (fun x hx => by
    have hall := List.all_eq_true.mp (List.all_eq_true.mp hdisj x hx) id hkMem
    simpa [Bool.not_eq_true'] using hall)]
  exact fnLookup_append_some_local hlk

theorem fnTableExtends_blob2 {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob2Table tbl) :
    FnTableExtends whirM2V2_fnTable tbl := by
  rcases htbl with ⟨tail, rfl⟩
  have hdisj : m2v2KeysDisjoint ((whirM2V2_blob2_fnTable ++ [(ByteArray.mk #[0x62], whirM2V2_blob2)]).map Prod.fst)
      (whirM2V2_fnTable.map Prod.fst) = true := by decide
  have h := fnTableExtends_prefix_tail (whirM2V2_blob2_fnTable ++ [(ByteArray.mk #[0x62], whirM2V2_blob2)]) tail hdisj
  simpa [List.append_assoc] using h

theorem fnTableExtends_blob3 {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob3Table tbl) :
    FnTableExtends whirM2V2_fnTable tbl := by
  rcases htbl with ⟨tail, rfl⟩
  have hdisj : m2v2KeysDisjoint ((whirM2V2_blob3_fnTable ++ [(ByteArray.mk #[0x63], whirM2V2_blob3)]).map Prod.fst)
      (whirM2V2_fnTable.map Prod.fst) = true := by decide
  have h := fnTableExtends_prefix_tail (whirM2V2_blob3_fnTable ++ [(ByteArray.mk #[0x63], whirM2V2_blob3)]) tail hdisj
  simpa [List.append_assoc] using h

theorem fnTableExtends_blob4 {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Blob4Table tbl) :
    FnTableExtends whirM2V2_fnTable tbl := by
  rcases htbl with ⟨tail, rfl⟩
  have hdisj : m2v2KeysDisjoint ((whirM2V2_blob4_fnTable ++ [(ByteArray.mk #[0x82], whirM2V2_blob4)]).map Prod.fst)
      (whirM2V2_fnTable.map Prod.fst) = true := by decide
  have h := fnTableExtends_prefix_tail (whirM2V2_blob4_fnTable ++ [(ByteArray.mk #[0x82], whirM2V2_blob4)]) tail hdisj
  simpa [List.append_assoc] using h

theorem fnTableExtends_cons_62 {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table tbl) :
    FnTableExtends whirM2V2_fnTable ((ByteArray.mk #[0x62], whirM2V2_blob2) :: tbl) := by
  rcases htbl with ⟨tail, rfl⟩
  have hdisj : m2v2KeysDisjoint ([(ByteArray.mk #[0x62], whirM2V2_blob2)].map Prod.fst)
      (whirM2V2_fnTable.map Prod.fst) = true := by decide
  simpa using fnTableExtends_prefix_tail [(ByteArray.mk #[0x62], whirM2V2_blob2)] tail hdisj

theorem fnTableExtends_cons_63 {tbl : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table tbl) :
    FnTableExtends whirM2V2_fnTable ((ByteArray.mk #[0x63], whirM2V2_blob3) :: tbl) := by
  rcases htbl with ⟨tail, rfl⟩
  have hdisj : m2v2KeysDisjoint ([(ByteArray.mk #[0x63], whirM2V2_blob3)].map Prod.fst)
      (whirM2V2_fnTable.map Prod.fst) = true := by decide
  simpa using fnTableExtends_prefix_tail [(ByteArray.mk #[0x63], whirM2V2_blob3)] tail hdisj

/-- Lift any `FnSpec` whose precondition holds at `whirM2V2_fnTable` (with `fnOut = whirM2V2_fnTable`)
    to any extended table `fn'` (`FnTableExtends whirM2V2_fnTable fn'`). -/
theorem fnSpec_lift_to_ext {bodyOps : Array Opcode} {P : _}
    (hspec : FnSpec bodyOps P)
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn' : List (ByteArray × ByteArray)}
    {sin alt sout altOut : List ByteArray} {cost : Nat}
    (hpre : P tx idx cfg whirM2V2_fnTable sin alt cost sout altOut whirM2V2_fnTable)
    (hext : FnTableExtends whirM2V2_fnTable fn') :
    ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := bodyOps, ip := 0, codeSep := cs, stack := sin, altStack := alt,
          controlStack := ctrl, fnTable := fn', tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fn', tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
  fun cs ctrl hact =>
    runsTo_fnTable_lift_of_all_ctrl (fun c hc => hspec tx idx cfg whirM2V2_fnTable sin alt cost sout altOut whirM2V2_fnTable hpre cs c hc) hext ctrl hact

end CashVM.WhirM2Blake3V2Cert
