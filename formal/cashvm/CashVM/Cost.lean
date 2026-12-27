import CashVM.Eval

/-!
# CashVM.Cost

Orthogonal BCH-2026 (`BCH_2026_05`) op-cost & resource-tracking sidecar for `CashVM.Eval`,
matching patched `@bitauth/libauth` (including CHIP-2025-05 `OP_DEFINE` body-byte charge)
and BCHN `v29.2.0` bit-for-bit across all 6 metrics:
- `evalOps` (`evaluatedInstructionCount`, `+100` op-cost per executed instruction)
- `pushBytes` (`stackPushedBytes`, `+1` op-cost per pushed byte)
- `arithCost` (`arithmeticCost`, `+1` op-cost per unit)
- `hashIters` (`hashDigestIterations`, `+192` standard / `+64` consensus op-cost per iteration)
- `sigChecks` (`signatureCheckCount`, `+26000` op-cost per sigcheck)
- `fnCount` (`functionCount`, memory slot count for `OP_DEFINE`d functions)

**Zero-Breakage Design:** `CashVM.VmState` (`CashVM/Eval.lean`) is completely unmodified.
`runLoopCost` runs orthogonally alongside `runLoop` and satisfies:
- `runLoopCost_fst : (runLoopCost fuel st m).1 = runLoop fuel st`
- `runLoopCost_add : (runLoopCost fuel st (m0 + m1)).2 = m0 + (runLoopCost fuel st m1).2`
- `evalInputCost_fst : (evalInputCost tx i cfg fuel).1 = evalInput tx i cfg fuel`

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM

/-! ## 1. BCH-2026 VM Metrics & Budget Definitions -/

/-- Exact BCH-2026 (`BCH_2026_05`) execution metrics matching patched `@bitauth/libauth` & BCHN. -/
structure VmMetrics where
  evalOps   : Nat := 0
  pushBytes : Nat := 0
  arithCost : Nat := 0
  hashIters : Nat := 0
  sigChecks : Nat := 0
  fnCount   : Nat := 0
  deriving DecidableEq, Repr

instance : Zero VmMetrics where
  zero := {}

instance : Add VmMetrics where
  add a b := {
    evalOps   := a.evalOps + b.evalOps
    pushBytes := a.pushBytes + b.pushBytes
    arithCost := a.arithCost + b.arithCost
    hashIters := a.hashIters + b.hashIters
    sigChecks := a.sigChecks + b.sigChecks
    fnCount   := a.fnCount + b.fnCount
  }

instance : LE VmMetrics where
  le a b :=
    a.evalOps ≤ b.evalOps ∧
    a.pushBytes ≤ b.pushBytes ∧
    a.arithCost ≤ b.arithCost ∧
    a.hashIters ≤ b.hashIters ∧
    a.sigChecks ≤ b.sigChecks ∧
    a.fnCount ≤ b.fnCount

/-- BCH-2026 standard-relay op-cost (`hashDigestIterationCostStandard = 192`). -/
def opCostStd (m : VmMetrics) : Nat :=
  m.evalOps * 100 + m.pushBytes + m.arithCost + m.hashIters * 192 + m.sigChecks * 26000

/-- BCH-2026 block-consensus op-cost (`hashDigestIterationCostConsensus = 64`). -/
def opCostCons (m : VmMetrics) : Nat :=
  m.evalOps * 100 + m.pushBytes + m.arithCost + m.hashIters * 64 + m.sigChecks * 26000

/-- BCH-2026 op-cost budget for an input with `scriptSigLen`-byte unlocking bytecode:
    `800 * (scriptSigLen + 41)`. -/
def maxOpCost (scriptSigLen : Nat) : Nat :=
  800 * (scriptSigLen + 41)

/-- BCH-2026 standard-relay hash digest iteration budget: `⌊(scriptSigLen + 41) / 2⌋`. -/
def maxHashItersStd (scriptSigLen : Nat) : Nat :=
  (scriptSigLen + 41) / 2

/-- BCH-2026 block-consensus hash digest iteration budget: `⌊3.5 * (scriptSigLen + 41)⌋`. -/
def maxHashItersCons (scriptSigLen : Nat) : Nat :=
  7 * (scriptSigLen + 41) / 2

/-- Input metrics satisfy BCH-2026 standard-relay op-cost and hash-iteration budgets. -/
def withinBch2026Budget (m : VmMetrics) (scriptSigLen : Nat) : Prop :=
  opCostStd m ≤ maxOpCost scriptSigLen ∧ m.hashIters ≤ maxHashItersStd scriptSigLen

/-- Input metrics satisfy BCH-2026 block-consensus op-cost and hash-iteration budgets. -/
def withinBch2026ConsBudget (m : VmMetrics) (scriptSigLen : Nat) : Prop :=
  opCostCons m ≤ maxOpCost scriptSigLen ∧ m.hashIters ≤ maxHashItersCons scriptSigLen

/-- SHA-256 compression block count (`CHIP-2021-05-vm-limits`): `1 + ⌊(L + 8) / 64⌋`. -/
@[inline] def sha256Iters (msgLen : Nat) : Nat :=
  1 + (msgLen + 8) / 64

/-- Double-SHA-256 (`OP_HASH256`) compression block count: `2 + ⌊(L + 8) / 64⌋`. -/
@[inline] def hash256Iters (msgLen : Nat) : Nat :=
  2 + (msgLen + 8) / 64

/-! ### Algebraic & Monotonicity Properties of `VmMetrics` -/

@[simp] theorem VmMetrics.zero_evalOps : (0 : VmMetrics).evalOps = 0 := rfl
@[simp] theorem VmMetrics.zero_pushBytes : (0 : VmMetrics).pushBytes = 0 := rfl
@[simp] theorem VmMetrics.zero_arithCost : (0 : VmMetrics).arithCost = 0 := rfl
@[simp] theorem VmMetrics.zero_hashIters : (0 : VmMetrics).hashIters = 0 := rfl
@[simp] theorem VmMetrics.zero_sigChecks : (0 : VmMetrics).sigChecks = 0 := rfl
@[simp] theorem VmMetrics.zero_fnCount : (0 : VmMetrics).fnCount = 0 := rfl

@[simp] theorem VmMetrics.add_evalOps (a b : VmMetrics) : (a + b).evalOps = a.evalOps + b.evalOps := rfl
@[simp] theorem VmMetrics.add_pushBytes (a b : VmMetrics) : (a + b).pushBytes = a.pushBytes + b.pushBytes := rfl
@[simp] theorem VmMetrics.add_arithCost (a b : VmMetrics) : (a + b).arithCost = a.arithCost + b.arithCost := rfl
@[simp] theorem VmMetrics.add_hashIters (a b : VmMetrics) : (a + b).hashIters = a.hashIters + b.hashIters := rfl
@[simp] theorem VmMetrics.add_sigChecks (a b : VmMetrics) : (a + b).sigChecks = a.sigChecks + b.sigChecks := rfl
@[simp] theorem VmMetrics.add_fnCount (a b : VmMetrics) : (a + b).fnCount = a.fnCount + b.fnCount := rfl

@[simp] theorem VmMetrics.zero_add (m : VmMetrics) : 0 + m = m := by
  cases m; show VmMetrics.mk _ _ _ _ _ _ = VmMetrics.mk _ _ _ _ _ _
  congr 1 <;> exact Nat.zero_add _

@[simp] theorem VmMetrics.add_zero (m : VmMetrics) : m + 0 = m := by
  cases m; show VmMetrics.mk _ _ _ _ _ _ = VmMetrics.mk _ _ _ _ _ _
  congr 1 <;> exact Nat.add_zero _

theorem VmMetrics.add_assoc (a b c : VmMetrics) : a + b + c = a + (b + c) := by
  cases a; cases b; cases c
  show VmMetrics.mk _ _ _ _ _ _ = VmMetrics.mk _ _ _ _ _ _
  congr 1 <;> exact Nat.add_assoc _ _ _

theorem VmMetrics.le_refl (m : VmMetrics) : m ≤ m :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem VmMetrics.le_trans {a b c : VmMetrics} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2.1 h2.2.2.1,
   Nat.le_trans h1.2.2.2.1 h2.2.2.2.1, Nat.le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   Nat.le_trans h1.2.2.2.2.2 h2.2.2.2.2.2⟩

theorem VmMetrics.add_le_add {a1 a2 b1 b2 : VmMetrics} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    a1 + a2 ≤ b1 + b2 :=
  ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2.1 h2.2.1, Nat.add_le_add h1.2.2.1 h2.2.2.1,
   Nat.add_le_add h1.2.2.2.1 h2.2.2.2.1, Nat.add_le_add h1.2.2.2.2.1 h2.2.2.2.2.1,
   Nat.add_le_add h1.2.2.2.2.2 h2.2.2.2.2.2⟩

theorem opCostStd_add (a b : VmMetrics) : opCostStd (a + b) = opCostStd a + opCostStd b := by
  unfold opCostStd; simp only [VmMetrics.add_evalOps, VmMetrics.add_pushBytes,
    VmMetrics.add_arithCost, VmMetrics.add_hashIters, VmMetrics.add_sigChecks]; omega

theorem opCostCons_add (a b : VmMetrics) : opCostCons (a + b) = opCostCons a + opCostCons b := by
  unfold opCostCons; simp only [VmMetrics.add_evalOps, VmMetrics.add_pushBytes,
    VmMetrics.add_arithCost, VmMetrics.add_hashIters, VmMetrics.add_sigChecks]; omega

theorem opCostStd_mono {a b : VmMetrics} (h : a ≤ b) : opCostStd a ≤ opCostStd b := by
  rcases h with ⟨h1, h2, h3, h4, h5, _⟩
  unfold opCostStd; omega

theorem opCostCons_mono {a b : VmMetrics} (h : a ≤ b) : opCostCons a ≤ opCostCons b := by
  rcases h with ⟨h1, h2, h3, h4, h5, _⟩
  unfold opCostCons; omega

theorem opCostCons_le_opCostStd (m : VmMetrics) : opCostCons m ≤ opCostStd m := by
  unfold opCostCons opCostStd; omega

theorem withinBch2026Budget_mono {a b : VmMetrics} {len : Nat}
    (hle : a ≤ b) (hb : withinBch2026Budget b len) : withinBch2026Budget a len :=
  ⟨Nat.le_trans (opCostStd_mono hle) hb.1, Nat.le_trans hle.2.2.2.1 hb.2⟩

theorem withinBch2026Cons_of_std {m : VmMetrics} {len : Nat}
    (h : withinBch2026Budget m len) : withinBch2026ConsBudget m len := by
  refine ⟨Nat.le_trans (opCostCons_le_opCostStd m) h.1, ?_⟩
  have h2 : m.hashIters ≤ (len + 41) / 2 := h.2
  unfold maxHashItersCons
  omega

/-! ## 2. Exact Per-Instruction BCH-2026 Cost Accounting (`stepCost`) -/

/-- Helper: cost of a unary numeric op (`hasEncodingCost = true` for `1ADD/1SUB/NEGATE/ABS`,
    `false` for `NOT/0NOTEQUAL`). -/
def unaryNumCost (st : VmState) (f : Int → Int) (hasEncodingCost : Bool) : VmMetrics :=
  match st.stack with
  | [] => 0
  | a :: _ =>
    match decodeNum st.cfg a with
    | .error _ => 0
    | .ok av =>
      match encodeNumChecked st.cfg (f av) with
      | .error _ => 0
      | .ok bs => { pushBytes := bs.size, arithCost := if hasEncodingCost then bs.size else 0 }

/-- Helper: cost of a binary numeric op (`isQuadratic = true` for `MUL`, `false` for `ADD/SUB/MIN/MAX`). -/
def binaryNumCost (st : VmState) (f : Int → Int → Int) (isQuadratic : Bool) : VmMetrics :=
  match st.stack with
  | b :: a :: _ =>
    let quad := if isQuadratic then a.size * b.size else 0
    match decodeNum st.cfg a, decodeNum st.cfg b with
    | .ok av, .ok bv =>
      match encodeNumChecked st.cfg (f av bv) with
      | .error _ => { arithCost := quad }
      | .ok bs => { pushBytes := bs.size, arithCost := quad + bs.size }
    | _, _ => { arithCost := quad }
  | _ => 0

/-- Helper: cost of `OP_DIV` / `OP_MOD` (charges `a.size * b.size` + result encoding length). -/
def divModCost (st : VmState) (f : Int → Int → Int) : VmMetrics :=
  match st.stack with
  | b :: a :: _ =>
    let quad := a.size * b.size
    match decodeNum st.cfg a, decodeNum st.cfg b with
    | .ok av, .ok bv =>
      if bv == 0 then { arithCost := quad }
      else
        match encodeNumChecked st.cfg (f av bv) with
        | .error _ => { arithCost := quad }
        | .ok bs => { pushBytes := bs.size, arithCost := quad + bs.size }
    | _, _ => { arithCost := quad }
  | _ => 0

/-- Helper: cost of a binary boolean comparison (`hasEncodingCost = false`, pushes `encodeBool`). -/
def binaryCmpCost (st : VmState) (f : Int → Int → Bool) : VmMetrics :=
  match st.stack with
  | b :: a :: _ =>
    match decodeNum st.cfg a, decodeNum st.cfg b with
    | .ok av, .ok bv => { pushBytes := if f av bv then 1 else 0 }
    | _, _ => 0
  | _ => 0

/-- Helper: `pushBytes` for `pushChecked` (`0` if item exceeds `maxStackItemLength`). -/
@[inline] def pushCheckedCost (cfg : VmConfig) (item : ByteArray) : VmMetrics :=
  match checkItemLen cfg item with
  | some _ => 0
  | none => { pushBytes := item.size }

/-- Extra cost (beyond the base `evalOps := 1`) of executing non-control-flow `op`
    in an active branch on state `st`. Matches patched `@bitauth/libauth` bit-for-bit. -/
def stepActiveCost (st : VmState) (op : Opcode) : VmMetrics :=
  match op with
  -- Data pushes
  | .push kind data =>
    if st.cfg.requireMinimalEncoding && !isMinimalPush kind data then 0
    else pushCheckedCost st.cfg data
  | .op1Negate => { pushBytes := 1 }
  | .opSmallInt n => { pushBytes := (encodeScriptNum (Int.ofNat n)).size }
  | .opNop | .opVerify | .opReturn => 0
  -- Stack ops
  | .opToAltStack | .op2Drop | .op2Swap | .opDrop | .opNip | .opRot | .opSwap => 0
  | .opFromAltStack =>
    match st.altStack with
    | top :: _ => { pushBytes := top.size }
    | [] => 0
  | .op2Dup =>
    match st.stack with
    | b :: a :: _ => { pushBytes := a.size + b.size }
    | _ => 0
  | .op3Dup =>
    match st.stack with
    | c :: b :: a :: _ => { pushBytes := a.size + b.size + c.size }
    | _ => 0
  | .op2Over =>
    match st.stack with
    | _ :: _ :: b :: a :: _ => { pushBytes := a.size + b.size }
    | _ => 0
  | .op2Rot =>
    match st.stack with
    | _ :: _ :: _ :: _ :: b :: a :: _ => { pushBytes := a.size + b.size }
    | _ => 0
  | .opIfDup =>
    match st.stack with
    | top :: _ => if toBool top then { pushBytes := top.size } else 0
    | [] => 0
  | .opDepth => { pushBytes := (encodeScriptNum (Int.ofNat st.stack.length)).size }
  | .opDup =>
    match st.stack with
    | top :: _ => { pushBytes := top.size }
    | [] => 0
  | .opOver =>
    match st.stack with
    | _ :: a :: _ => { pushBytes := a.size }
    | _ => 0
  | .opPick =>
    match st.stack with
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match rest[idx.toNat]? with
        | some item => { pushBytes := item.size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opRoll =>
    match st.stack with
    | idxBytes :: rest =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match removeAt idx.toNat rest with
        | some (item, _) => { pushBytes := item.size + idx.toNat }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opTuck =>
    match st.stack with
    | b :: _ :: _ => { pushBytes := b.size }
    | _ => 0
  -- Byte / splice ops
  | .opCat =>
    match st.stack with
    | b :: a :: _ => pushCheckedCost st.cfg (a ++ b)
    | _ => 0
  | .opSplit =>
    match st.stack with
    | idxBytes :: item :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 || idx.toNat > item.size then 0
        else { pushBytes := item.size }
      | .error _ => 0
    | _ => 0
  | .opNum2Bin =>
    match st.stack with
    | lenBytes :: targetBytes :: _ =>
      match decodeNum st.cfg lenBytes with
      | .error _ => 0
      | .ok targetLen =>
        if targetLen < 0 then 0
        else if st.cfg.maxStackItemLength != 0 && targetLen.toNat > st.cfg.maxStackItemLength then 0
        else
          match decodeNum st.cfg targetBytes (requireMinimal := false) (maxLen := st.cfg.maxStackItemLength) with
          | .error _ => 0
          | .ok z =>
            match padScriptNum (encodeScriptNum z) targetLen.toNat with
            | none => 0
            | some padded => { pushBytes := padded.size }
    | _ => 0
  | .opBin2Num =>
    match st.stack with
    | targetBytes :: _ =>
      match decodeNum st.cfg targetBytes (requireMinimal := false) (maxLen := st.cfg.maxStackItemLength) with
      | .error _ => 0
      | .ok z =>
        match encodeNumChecked st.cfg z with
        | .error _ => 0
        | .ok bs => { pushBytes := bs.size }
    | [] => 0
  | .opSize =>
    match st.stack with
    | top :: _ => { pushBytes := (encodeScriptNum (Int.ofNat top.size)).size }
    | [] => 0
  | .opReverseBytes =>
    match st.stack with
    | top :: _ => { pushBytes := top.size }
    | [] => 0
  -- Bitwise & BCH 2026 shifts
  | .opInvert =>
    match st.stack with
    | top :: _ => { pushBytes := top.size }
    | [] => 0
  | .opAnd | .opOr | .opXor =>
    match st.stack with
    | b :: a :: _ => if a.size == b.size then { pushBytes := a.size } else 0
    | _ => 0
  | .opEqual | .opEqualVerify =>
    match st.stack with
    | b :: a :: _ => { pushBytes := if a == b then 1 else 0 }
    | _ => 0
  | .opLShiftNum =>
    match st.stack with
    | bitsBytes :: numBytes :: _ =>
      match decodeNum st.cfg bitsBytes with
      | .error _ => 0
      | .ok bits =>
        if bits < 0 then 0
        else
          match decodeNum st.cfg numBytes with
          | .error _ => 0
          | .ok num =>
            if num == 0 then 0
            else if st.cfg.maxStackItemLength != 0 && bits.toNat > st.cfg.maxStackItemLength * 8 then 0
            else
              let res := num * (Int.ofNat (2 ^ bits.toNat))
              match encodeNumChecked st.cfg res (maxLen := st.cfg.maxStackItemLength) with
              | .error _ => 0
              | .ok bs => { pushBytes := bs.size }
    | _ => 0
  | .opRShiftNum =>
    match st.stack with
    | bitsBytes :: numBytes :: _ =>
      match decodeNum st.cfg bitsBytes with
      | .error _ => 0
      | .ok bits =>
        if bits < 0 then 0
        else
          match decodeNum st.cfg numBytes with
          | .error _ => 0
          | .ok num =>
            if num == 0 then 0
            else if bits.toNat > numBytes.size * 8 then
              { pushBytes := if num < 0 then 1 else 0 }
            else
              let res := Int.fdiv num (Int.ofNat (2 ^ bits.toNat))
              match encodeNumChecked st.cfg res (maxLen := st.cfg.maxStackItemLength) with
              | .error _ => 0
              | .ok bs => { pushBytes := bs.size }
    | _ => 0
  | .opLShiftBin | .opRShiftBin =>
    match st.stack with
    | bitsBytes :: binBytes :: _ =>
      match decodeNum st.cfg bitsBytes with
      | .ok bits => if bits < 0 then 0 else { pushBytes := binBytes.size }
      | .error _ => 0
    | _ => 0
  -- Functions (CHIP-2025-05, including OP_DEFINE body-byte push charge)
  | .opDefine =>
    match st.stack with
    | fnId :: fnBody :: _ =>
      if fnId.size > st.cfg.maxFunctionIdLength then 0
      else if (fnLookup st.fnTable fnId).isSome then 0
      else { pushBytes := fnBody.size, fnCount := 1 }
    | _ => 0
  | .opInvoke => 0
  -- Arithmetic
  | .op1Add => unaryNumCost st (· + 1) true
  | .op1Sub => unaryNumCost st (· - 1) true
  | .opNegate => unaryNumCost st (- ·) true
  | .opAbs => unaryNumCost st (fun x => if x < 0 then -x else x) true
  | .opNot => unaryNumCost st (fun x => if x == 0 then 1 else 0) false
  | .op0NotEqual => unaryNumCost st (fun x => if x == 0 then 0 else 1) false
  | .opAdd => binaryNumCost st (· + ·) false
  | .opSub => binaryNumCost st (· - ·) false
  | .opMul => binaryNumCost st (· * ·) true
  | .opDiv => divModCost st Int.tdiv
  | .opMod => divModCost st Int.tmod
  | .opBoolAnd => binaryCmpCost st (fun a b => a != 0 && b != 0)
  | .opBoolOr => binaryCmpCost st (fun a b => a != 0 || b != 0)
  | .opNumEqual => binaryCmpCost st (· == ·)
  | .opNumEqualVerify => binaryCmpCost st (· == ·)
  | .opNumNotEqual => binaryCmpCost st (· != ·)
  | .opLessThan => binaryCmpCost st (· < ·)
  | .opGreaterThan => binaryCmpCost st (· > ·)
  | .opLessThanOrEqual => binaryCmpCost st (· ≤ ·)
  | .opGreaterThanOrEqual => binaryCmpCost st (· ≥ ·)
  | .opMin => binaryNumCost st (fun a b => if a < b then a else b) false
  | .opMax => binaryNumCost st (fun a b => if a > b then a else b) false
  | .opWithin =>
    match st.stack with
    | c :: b :: a :: _ =>
      match decodeNum st.cfg a, decodeNum st.cfg b, decodeNum st.cfg c with
      | .ok av, .ok bv, .ok cv => { pushBytes := if bv ≤ av && av < cv then 1 else 0 }
      | _, _, _ => 0
    | _ => 0
  -- Crypto & code separator
  | .opSha256 =>
    match st.stack with
    | top :: _ => { pushBytes := 32, hashIters := sha256Iters top.size }
    | [] => 0
  | .opHash256 =>
    match st.stack with
    | top :: _ => { pushBytes := 32, hashIters := hash256Iters top.size }
    | [] => 0
  | .opCodeSeparator => 0
  -- Native introspection
  | .opInputIndex => { pushBytes := (encodeScriptNum (Int.ofNat st.inputIndex)).size }
  | .opActiveBytecode =>
    let activeOps := st.ops.extract st.codeSep st.ops.size
    pushCheckedCost st.cfg (encodeBytecode activeOps)
  | .opTxVersion => { pushBytes := (encodeScriptNum st.tx.version).size }
  | .opTxInputCount => { pushBytes := (encodeScriptNum (Int.ofNat st.tx.inputs.size)).size }
  | .opTxOutputCount => { pushBytes := (encodeScriptNum (Int.ofNat st.tx.outputs.size)).size }
  | .opTxLocktime => { pushBytes := (encodeScriptNum (Int.ofNat st.tx.locktime)).size }
  | .opUtxoValue =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.sourceOutputs[idx.toNat]? with
        | some u => { pushBytes := (encodeScriptNum u.valueSatoshis).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opUtxoBytecode =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.sourceOutputs[idx.toNat]? with
        | some u => pushCheckedCost st.cfg u.lockingBytecode
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutpointTxHash =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.inputs[idx.toNat]? with
        | some inp => { pushBytes := inp.outpointTxHash.size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutpointIndex =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.inputs[idx.toNat]? with
        | some inp => { pushBytes := (encodeScriptNum (Int.ofNat inp.outpointIndex)).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opInputBytecode =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.inputs[idx.toNat]? with
        | some inp => pushCheckedCost st.cfg inp.unlockingBytecode
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opInputSequenceNumber =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.inputs[idx.toNat]? with
        | some inp => { pushBytes := (encodeScriptNum (Int.ofNat inp.sequenceNumber)).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutputValue =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.outputs[idx.toNat]? with
        | some out => { pushBytes := (encodeScriptNum out.valueSatoshis).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutputBytecode =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.outputs[idx.toNat]? with
        | some out => pushCheckedCost st.cfg out.lockingBytecode
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opUtxoTokenCategory =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.sourceOutputs[idx.toNat]? with
        | some u => { pushBytes := (encodeTokenCategory u.token).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opUtxoTokenCommitment =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.sourceOutputs[idx.toNat]? with
        | some u => pushCheckedCost st.cfg (encodeTokenCommitment u.token)
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opUtxoTokenAmount =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.sourceOutputs[idx.toNat]? with
        | some u => { pushBytes := (encodeTokenAmount u.token).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutputTokenCategory =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.outputs[idx.toNat]? with
        | some out => { pushBytes := (encodeTokenCategory out.token).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutputTokenCommitment =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.outputs[idx.toNat]? with
        | some out => pushCheckedCost st.cfg (encodeTokenCommitment out.token)
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opOutputTokenAmount =>
    match st.stack with
    | idxBytes :: _ =>
      match decodeNum st.cfg idxBytes with
      | .ok idx =>
        if idx < 0 then 0
        else match st.tx.outputs[idx.toNat]? with
        | some out => { pushBytes := (encodeTokenAmount out.token).size }
        | none => 0
      | .error _ => 0
    | [] => 0
  | .opUnknown _ => 0
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => 0

/-- Exact BCH-2026 cost delta of executing a single instruction `op` on `st`.
    Always charges `evalOps := 1` (including inactive-branch skipped instructions and control flow). -/
def stepCost (st : VmState) (op : Opcode) : VmMetrics :=
  let base : VmMetrics := { evalOps := 1 }
  if executionIsActive st.controlStack then
    base + stepActiveCost st op
  else
    base

@[simp] theorem stepCost_inactive (st : VmState) (op : Opcode)
    (h : executionIsActive st.controlStack = false) :
    stepCost st op = { evalOps := 1 } := by
  simp [stepCost, h]

theorem stepCost_active (st : VmState) (op : Opcode)
    (h : executionIsActive st.controlStack = true) :
    stepCost st op = { evalOps := 1 } + stepActiveCost st op := by
  simp [stepCost, h]

/-! ## 3. Orthogonal Cost-Tracking Execution (`runLoopCost` & `evalInputCost`) -/

/-- Orthogonal cost-tracking twin of `CashVM.runLoop`.
    Unwinding completed `OP_INVOKE` call frames costs `0` (matching libauth `continue`). -/
def runLoopCost (fuel : Nat) (st : VmState) (m : VmMetrics) : VmState × VmMetrics :=
  match st.error with
  | some _ => (st, m)
  | none =>
    let st' := unwindFrames st (st.controlStack.length + 1)
    if h : st'.ip < st'.ops.size then
      match fuel with
      | 0 => (fail st' .outOfFuel, m)
      | fuel' + 1 =>
        let op := st'.ops[st'.ip]'h
        runLoopCost fuel' (stepOne st' op) (m + stepCost st' op)
    else
      if st'.controlStack.isEmpty then (st', m)
      else (fail st' .unclosedControlStack, m)

/-- Execute a decoded opcode array on an initial stack while accumulating BCH-2026 metrics. -/
def evalOpsCost (ops : Array Opcode) (initStack : List ByteArray)
    (tx : Tx := {}) (inputIndex : Nat := 0) (cfg : VmConfig := VmConfig.bch2026)
    (fuel : Nat := 1000000) (m0 : VmMetrics := 0) : VmState × VmMetrics :=
  runLoopCost fuel {
    ops := ops
    ip := 0
    codeSep := 0
    stack := initStack
    altStack := []
    controlStack := []
    fnTable := []
    tx := tx
    inputIndex := inputIndex
    cfg := cfg
    error := none
  } m0

/-- Execute raw bytecode on an initial stack while accumulating BCH-2026 metrics. -/
def evalScriptCost (bytecode : ByteArray) (initStack : List ByteArray)
    (tx : Tx := {}) (inputIndex : Nat := 0) (cfg : VmConfig := VmConfig.bch2026)
    (fuel : Nat := 1000000) (m0 : VmMetrics := 0) : VmState × VmMetrics :=
  match decodeBytecode bytecode with
  | none => ({ tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .malformedBytecode }, m0)
  | some ops => evalOpsCost ops initStack tx inputIndex cfg fuel m0

/-- Exact BCH-2026 metrics for a matching P2SH32 locking script
    `[OP_HASH256, OP_PUSHBYTES_32 <expectedHash>, OP_EQUAL]` on a `redeemLen`-byte redeem script:
    - `OP_HASH256`: `evalOps += 1`, `pushBytes += 32`, `hashIters += 2 + (redeemLen + 8) / 64`
    - `OP_PUSHBYTES_32`: `evalOps += 1`, `pushBytes += 32`
    - `OP_EQUAL` (equal): `evalOps += 1`, `pushBytes += 1` -/
def p2sh32LockCost (redeemLen : Nat) : VmMetrics := {
  evalOps   := 3
  pushBytes := 65
  hashIters := hash256Iters redeemLen
}

/-- Orthogonal cost-tracking twin of `CashVM.evalInput` (supporting both P2S and P2SH32). -/
def evalInputCost (tx : Tx) (inputIndex : Nat) (cfg : VmConfig := VmConfig.bch2026)
    (fuel : Nat := 1000000) : VmState × VmMetrics :=
  match tx.inputs[inputIndex]?, tx.sourceOutputs[inputIndex]? with
  | some inp, some utxo =>
    match decodeBytecode inp.unlockingBytecode with
    | none => ({ tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .malformedBytecode }, 0)
    | some unlockOps =>
      if cfg.requirePushOnlyUnlocking && !allPushOnly unlockOps then
        ({ tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .nonPushOnlyUnlocking }, 0)
      else
        let (stUnlock, mUnlock) := evalOpsCost unlockOps [] tx inputIndex cfg fuel 0
        match stUnlock.error with
        | some _ => (stUnlock, mUnlock)
        | none =>
          match isP2SH32 utxo.lockingBytecode with
          | some expectedHash =>
            match stUnlock.stack with
            | [] => ({ stUnlock with error := some .stackUnderflow }, mUnlock)
            | redeemScript :: restStack =>
              if Sha256.hash256 redeemScript != expectedHash then
                ({ stUnlock with error := some .p2shHashMismatch }, mUnlock)
              else
                let mLock := mUnlock + p2sh32LockCost redeemScript.size
                let (stRedeem, mRedeem) := evalScriptCost redeemScript restStack tx inputIndex cfg fuel mLock
                if stRedeem.error.isSome then (stRedeem, mRedeem)
                else if isCleanAccept stRedeem then (stRedeem, mRedeem)
                else ({ stRedeem with error := some .cleanStackFailed }, mRedeem)
          | none =>
            let (stLock, mLock) := evalScriptCost utxo.lockingBytecode stUnlock.stack tx inputIndex cfg fuel mUnlock
            if stLock.error.isSome then (stLock, mLock)
            else if isCleanAccept stLock then (stLock, mLock)
            else ({ stLock with error := some .cleanStackFailed }, mLock)
  | _, _ => ({ tx := tx, inputIndex := inputIndex, cfg := cfg, error := some .invalidInputIndex }, 0)

/-! ## 4. Zero-Breakage Projection & Additivity Theorems -/

/-- **Zero-Breakage Projection Theorem:** `runLoopCost` computes the exact same final `VmState`
    as `CashVM.runLoop` for every `fuel`, `st`, and initial metric accumulator `m`. -/
theorem runLoopCost_fst :
    ∀ (fuel : Nat) (st : VmState) (m : VmMetrics),
      (runLoopCost fuel st m).1 = runLoop fuel st
  | 0, st, m => by
    unfold runLoopCost runLoop
    cases st.error with
    | some _ => rfl
    | none =>
      dsimp only
      split
      · rfl
      · split <;> rfl
  | fuel + 1, st, m => by
    unfold runLoopCost runLoop
    cases st.error with
    | some _ => rfl
    | none =>
      dsimp only
      split
      · exact runLoopCost_fst fuel _ _
      · split <;> rfl

/-- **Metric Additivity Theorem:** shifting the initial metric accumulator by `m0`
    shifts the final metrics by `m0`. -/
theorem runLoopCost_add :
    ∀ (fuel : Nat) (st : VmState) (m0 m1 : VmMetrics),
      (runLoopCost fuel st (m0 + m1)).2 = m0 + (runLoopCost fuel st m1).2
  | 0, st, m0, m1 => by
    unfold runLoopCost
    cases st.error with
    | some _ => rfl
    | none =>
      dsimp only
      split
      · rfl
      · split <;> rfl
  | fuel + 1, st, m0, m1 => by
    unfold runLoopCost
    cases st.error with
    | some _ => rfl
    | none =>
      dsimp only
      split
      · rw [VmMetrics.add_assoc]
        exact runLoopCost_add fuel _ m0 _
      · split <;> rfl

/-- Corollary: `(runLoopCost fuel st m).2 = m + (runLoopCost fuel st 0).2`. -/
theorem runLoopCost_from_zero (fuel : Nat) (st : VmState) (m : VmMetrics) :
    (runLoopCost fuel st m).2 = m + (runLoopCost fuel st 0).2 := by
  have h := runLoopCost_add fuel st m 0
  rw [VmMetrics.add_zero] at h
  exact h

/-- `evalOpsCost` projects identically to `evalOps`. -/
theorem evalOpsCost_fst (ops : Array Opcode) (initStack : List ByteArray)
    (tx : Tx) (inputIndex : Nat) (cfg : VmConfig) (fuel : Nat) (m0 : VmMetrics) :
    (evalOpsCost ops initStack tx inputIndex cfg fuel m0).1 =
    evalOps ops initStack tx inputIndex cfg fuel :=
  runLoopCost_fst fuel _ m0

/-- `evalScriptCost` projects identically to `evalScript`. -/
theorem evalScriptCost_fst (bytecode : ByteArray) (initStack : List ByteArray)
    (tx : Tx) (inputIndex : Nat) (cfg : VmConfig) (fuel : Nat) (m0 : VmMetrics) :
    (evalScriptCost bytecode initStack tx inputIndex cfg fuel m0).1 =
    evalScript bytecode initStack tx inputIndex cfg fuel := by
  unfold evalScriptCost evalScript
  cases decodeBytecode bytecode with
  | none => rfl
  | some ops => exact evalOpsCost_fst ops initStack tx inputIndex cfg fuel m0

/-- **Input-Level Zero-Breakage Theorem:** `evalInputCost` projects identically to `evalInput`. -/
theorem evalInputCost_fst (tx : Tx) (inputIndex : Nat) (cfg : VmConfig) (fuel : Nat) :
    (evalInputCost tx inputIndex cfg fuel).1 = evalInput tx inputIndex cfg fuel := by
  unfold evalInputCost evalInput
  cases h1 : tx.inputs[inputIndex]? with
  | none => rfl
  | some inp =>
    cases h2 : tx.sourceOutputs[inputIndex]? with
    | none => rfl
    | some utxo =>
      simp only
      cases h3 : decodeBytecode inp.unlockingBytecode with
      | none => rfl
      | some unlockOps =>
        simp only
        split
        · rfl
        · have hu : (evalOpsCost unlockOps [] tx inputIndex cfg fuel 0).1 =
                    evalOps unlockOps [] tx inputIndex cfg fuel :=
            evalOpsCost_fst unlockOps [] tx inputIndex cfg fuel 0
          rcases hU : evalOpsCost unlockOps [] tx inputIndex cfg fuel 0 with ⟨stU, mU⟩
          rw [hU] at hu
          dsimp only at hu ⊢
          rw [← hu]
          cases stU.error with
          | some _ => rfl
          | none =>
            cases isP2SH32 utxo.lockingBytecode with
            | none =>
              have hl := evalScriptCost_fst utxo.lockingBytecode stU.stack tx inputIndex cfg fuel mU
              rcases hL : evalScriptCost utxo.lockingBytecode stU.stack tx inputIndex cfg fuel mU with ⟨stL, mL⟩
              rw [hL] at hl
              dsimp only at hl ⊢
              rw [← hl]
              split
              · rfl
              · split <;> rfl
            | some expectedHash =>
              cases stU.stack with
              | nil => rfl
              | cons redeemScript restStack =>
                dsimp only
                split
                · rfl
                · have hr := evalScriptCost_fst redeemScript restStack tx inputIndex cfg fuel
                    (mU + p2sh32LockCost redeemScript.size)
                  rcases hR : evalScriptCost redeemScript restStack tx inputIndex cfg fuel
                    (mU + p2sh32LockCost redeemScript.size) with ⟨stR, mR⟩
                  rw [hR] at hr
                  dsimp only at hr ⊢
                  rw [← hr]
                  split
                  · rfl
                  · split <;> rfl

/-- Single-step unfolding of `runLoopCost` on an active/inactive instruction without unwinding. -/
theorem runLoopCost_step {fuel : Nat} {st : VmState} {m : VmMetrics}
    (herr : st.error = none) (hip : st.ip < st.ops.size) :
    runLoopCost (fuel + 1) st m =
    runLoopCost fuel (stepOne st (st.ops[st.ip]'hip)) (m + stepCost st (st.ops[st.ip]'hip)) := by
  have hu : unwindFrames st (st.controlStack.length + 1) = st := by
    unfold unwindFrames
    have hge : ¬ (st.ip ≥ st.ops.size) := by omega
    simp [hge]
  conv => lhs; unfold runLoopCost
  simp only [herr, hu, hip, ↓reduceDIte]

/-- 0-cost call-frame unwind lemma for `runLoopCost`. -/
theorem runLoopCost_unwind {fuel : Nat} {st : VmState} {m : VmMetrics}
    {savedOps : Array Opcode} {savedIp savedCodeSep : Nat} {rest : List ControlEntry}
    (herr : st.error = none) (hge : st.ip ≥ st.ops.size)
    (hcs : st.controlStack = .callFrame savedOps savedIp savedCodeSep :: rest) :
    runLoopCost fuel st m =
    runLoopCost fuel { st with ops := savedOps, ip := savedIp, codeSep := savedCodeSep, controlStack := rest } m := by
  have hu : unwindFrames st (st.controlStack.length + 1) =
      unwindFrames { st with ops := savedOps, ip := savedIp, codeSep := savedCodeSep, controlStack := rest }
        (rest.length + 1) := by
    conv => lhs; unfold unwindFrames
    rw [hcs]
    simp only [hge, ↓reduceIte, List.length_cons]
  conv => lhs; unfold runLoopCost
  conv => rhs; unfold runLoopCost
  simp only [herr, hu]

/-! ## 5. BCH-2026 Resource-Limits Predicate (`AcceptsInputBch2026Bounded`) -/

/-- BCH-2026 per-step memory & control-stack limits (`ConsensusBch2026`):
    - `stack.length + altStack.length ≤ 1000` (`maximumStackDepth`)
    - `controlStack.length ≤ 100` (`maximumControlStackDepth`)
    - `stack.length + altStack.length + fnCount ≤ 1000` (`maximumMemorySlots`) -/
def WithinResourceLimits (st : VmState) (fnCount : Nat) : Prop :=
  st.stack.length + st.altStack.length ≤ 1000 ∧
  st.controlStack.length ≤ 100 ∧
  st.stack.length + st.altStack.length + fnCount ≤ 1000

/-- Every intermediate state visited during `runLoopCost fuel st` satisfies BCH-2026
    stack, alt-stack, control-stack, and memory-slot limits. -/
def RunLoopWithinLimits : Nat → VmState → Nat → Prop
  | fuel, st, fnCount =>
    match st.error with
    | some _ => True
    | none =>
      let st' := unwindFrames st (st.controlStack.length + 1)
      WithinResourceLimits st' fnCount ∧
      if h : st'.ip < st'.ops.size then
        match fuel with
        | 0 => True
        | fuel' + 1 =>
          let op := st'.ops[st'.ip]'h
          let nextSt := stepOne st' op
          let nextFn := fnCount + (stepCost st' op).fnCount
          WithinResourceLimits nextSt nextFn ∧ RunLoopWithinLimits fuel' nextSt nextFn
      else True

/-- **Full BCH-2026 Bounded Acceptance Predicate:**
    Input `i` of transaction `tx` accepts cleanly under `evalInput`, satisfies BCH-2026
    standard-relay op-cost (`≤ 800 * (scriptSigLen + 41)`) and hash-iteration
    (`≤ (scriptSigLen + 41) / 2`) budgets, and stays within BCH-2026 stack / control-stack /
    memory-slot limits (`≤ 1000` / `≤ 100` / `≤ 1000`) at every step. -/
def AcceptsInputBch2026Bounded (tx : Tx) (i : Nat)
    (cfg : VmConfig := VmConfig.bch2026) (fuel : Nat := 1000000) : Prop :=
  InputAccepts tx i cfg fuel ∧
  ∃ inp utxo,
    tx.inputs[i]? = some inp ∧
    tx.sourceOutputs[i]? = some utxo ∧
    withinBch2026Budget (evalInputCost tx i cfg fuel).2 inp.unlockingBytecode.size ∧
    ∃ unlockOps,
      decodeBytecode inp.unlockingBytecode = some unlockOps ∧
      RunLoopWithinLimits fuel { ops := unlockOps, tx := tx, inputIndex := i, cfg := cfg } 0 ∧
      match isP2SH32 utxo.lockingBytecode with
      | some _ =>
        ∃ redeemScript restStack redeemOps,
          (evalOps unlockOps [] tx i cfg fuel).stack = redeemScript :: restStack ∧
          decodeBytecode redeemScript = some redeemOps ∧
          RunLoopWithinLimits fuel
            { ops := redeemOps, stack := restStack, tx := tx, inputIndex := i, cfg := cfg } 0
      | none =>
        ∃ lockOps,
          decodeBytecode utxo.lockingBytecode = some lockOps ∧
          RunLoopWithinLimits fuel
            { ops := lockOps, stack := (evalOps unlockOps [] tx i cfg fuel).stack, tx := tx, inputIndex := i, cfg := cfg } 0

end CashVM
