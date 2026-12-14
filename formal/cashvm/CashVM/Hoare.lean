import CashVM.ScriptNum
import CashVM.Sha256
import CashVM.Types
import CashVM.Opcodes
import CashVM.Eval
import CashVM.Groth16Calibration
import CashVM.WhirLayer2

/-!
# CashVM.Hoare

Compositional Hoare-logic and symbolic execution engine over `CashVM.runLoop` and
`CashVM.evalOps` (**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

## Core Abstractions
1. `RunsTo cost st st'`: fuel-polymorphic continuation judgment
   `∀ fuel, runLoop (cost + fuel) st = runLoop fuel st'`, closed under reflexivity,
   transitivity (`runsTo_trans`), single-step execution (`runsTo_step`), and 0-step
   call-frame unwinding (`runsTo_unwind`).
2. `OkCfg cfg`: configuration predicate satisfied by both `VmConfig.bch2026`
   (production BCH 2026 consensus) and `VmConfig.unbounded`.
3. Compositional rules:
   - Sequencing: `runsTo_trans`, `evalOps_append`
   - Stack framing: `stepOne_frame`, `evalOps_frame` (arbitrary bottom stack untouched)
   - Function registration & calls: `define_spec`, `invoke_spec`, `FnSpec`, `invoke_spec_fn`
   - Control flow: `if_true_spec`, `if_false_spec`, `if_else_spec`
   - Loops (`OP_BEGIN .. OP_UNTIL`): `loop_n_spec` (exact `n`-iteration) and
     `loop_invariant` (general partial-correctness invariant extraction)
   - Verification extraction: `verify_extract`, `equalVerify_extract`, `numEqualVerify_extract`
-/

namespace CashVM.Hoare

open CashVM
open CashVM.Groth16Calibration
open CashVM.WhirLayer2

/-! ## Section 1: Configuration Bounds & ScriptNum Size Lemmas -/

/-- Configuration predicate satisfied by both `VmConfig.bch2026` and `VmConfig.unbounded`. -/
def OkCfg (cfg : VmConfig) : Prop :=
  cfg.requireMinimalEncoding = true ∧
  (cfg.maxStackItemLength = 0 ∨ 10000 ≤ cfg.maxStackItemLength) ∧
  (cfg.maxVmNumberLength = 0 ∨ 10000 ≤ cfg.maxVmNumberLength) ∧
  7 ≤ cfg.maxFunctionIdLength

theorem okCfg_bch2026 : OkCfg VmConfig.bch2026 := by
  unfold OkCfg VmConfig.bch2026; decide

theorem okCfg_unbounded : OkCfg VmConfig.unbounded := by
  unfold OkCfg VmConfig.unbounded; decide

theorem encodeNatLE_length_le (k n : Nat) (h : n < 256 ^ k) :
    (encodeNatLE n).length ≤ k :=
  (encodeNatLE_pad_eq_encodeNatFixed k n h).1

theorem attachSign_length_le (neg : Bool) (bs : List UInt8) :
    (attachSign neg bs).length ≤ bs.length + 1 := by
  induction bs with
  | nil => simp [attachSign]
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [attachSign]
      split <;> simp
    | cons b' rest =>
      simp only [attachSign, List.length_cons] at ih ⊢
      omega

theorem encodeScriptNum_size_le (z : Int) (k : Nat) (h : z.natAbs < 256 ^ k) :
    (encodeScriptNum z).data.size ≤ k + 1 := by
  unfold encodeScriptNum encodeScriptNumBytes
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ m =>
      have hm : m + 1 < 256 ^ k := h
      simp only [List.size_toArray]
      have h1 := attachSign_length_le false (encodeNatLE (m + 1))
      have h2 := encodeNatLE_length_le k (m + 1) hm
      omega
  | negSucc m =>
    have hm : m + 1 < 256 ^ k := h
    simp only [List.size_toArray]
    have h1 := attachSign_length_le true (encodeNatLE (m + 1))
    have h2 := encodeNatLE_length_le k (m + 1) hm
    omega

/-- Bound sufficient for all Goldilocks / 17B-slot Kronecker arithmetic (`≤ 10,000 B`). -/
def FitsNum (z : Int) : Prop :=
  (encodeScriptNum z).data.size ≤ 10000

theorem fitsNum_of_natAbs_lt (z : Int) (k : Nat) (hk : k ≤ 9999) (h : z.natAbs < 256 ^ k) :
    FitsNum z := by
  have h1 := encodeScriptNum_size_le z k h
  unfold FitsNum; omega

theorem fitsNum_of_lt_256_pow_100 (z : Int) (h : z.natAbs < 256 ^ 100) : FitsNum z :=
  fitsNum_of_natAbs_lt z 100 (by omega) h

theorem fitsNum_of_nat (n : Nat) (h : n < 256 ^ 100) : FitsNum (Int.ofNat n) :=
  fitsNum_of_lt_256_pow_100 (Int.ofNat n) h

theorem fitsNum_of_bounds (z : Int) (hlo : -(256 ^ 100 : Int) < z) (hhi : z < (256 ^ 100 : Int)) :
    FitsNum z := by
  apply fitsNum_of_lt_256_pow_100
  omega

theorem checkItemLen_okCfg {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray}
    (hsz : bs.data.size ≤ 10000) : checkItemLen cfg bs = none := by
  unfold checkItemLen
  rcases hcfg.2.1 with h0 | hle
  · simp [h0]
  · have : ¬ (bs.data.size > cfg.maxStackItemLength) := by omega
    simp [this]

theorem pushChecked_okCfg {st : VmState} (hcfg : OkCfg st.cfg) {item : ByteArray}
    (hsz : item.data.size ≤ 10000) (rest : List ByteArray) :
    pushChecked st item rest = { st with stack := item :: rest, ip := st.ip + 1 } := by
  unfold pushChecked
  rw [checkItemLen_okCfg hcfg hsz]

theorem decodeNum_okCfg_minimal {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray}
    (hm : isMinimal bs = true) (hsz : bs.data.size ≤ 10000) :
    decodeNum cfg bs = .ok (decodeScriptNum bs) := by
  unfold decodeNum
  have h1 : (cfg.maxVmNumberLength != 0 && bs.data.size > cfg.maxVmNumberLength) = false := by
    rcases hcfg.2.2.1 with h0 | hle
    · simp [h0]
    · have : ¬ (bs.data.size > cfg.maxVmNumberLength) := by omega
      simp [this]
  simp [h1, hm]

theorem decodeNum_okCfg_encode {cfg : VmConfig} (hcfg : OkCfg cfg) {z : Int} (hz : FitsNum z) :
    decodeNum cfg (encodeScriptNum z) = .ok z := by
  rw [decodeNum_okCfg_minimal hcfg (encode_isMinimal z) hz, decode_encode_id z]

theorem decodeNum_okCfg_nonminimal {cfg : VmConfig} (hcfg : OkCfg cfg) {bs : ByteArray}
    (hsz : bs.data.size ≤ 10000) :
    decodeNum cfg bs false cfg.maxStackItemLength = .ok (decodeScriptNum bs) := by
  unfold decodeNum
  have h1 : (cfg.maxStackItemLength != 0 && bs.data.size > cfg.maxStackItemLength) = false := by
    rcases hcfg.2.1 with h0 | hle
    · simp [h0]
    · have : ¬ (bs.data.size > cfg.maxStackItemLength) := by omega
      simp [this]
  simp [h1]

theorem encodeNumChecked_okCfg {cfg : VmConfig} (hcfg : OkCfg cfg) {z : Int} (hz : FitsNum z) :
    encodeNumChecked cfg z = .ok (encodeScriptNum z) := by
  unfold encodeNumChecked
  have h1 : (cfg.maxVmNumberLength != 0 && (encodeScriptNum z).data.size > cfg.maxVmNumberLength) = false := by
    rcases hcfg.2.2.1 with h0 | hle
    · simp [h0]
    · have : ¬ ((encodeScriptNum z).data.size > cfg.maxVmNumberLength) := by unfold FitsNum at hz; omega
      simp [this]
  have h2 : (cfg.maxStackItemLength != 0 && (encodeScriptNum z).data.size > cfg.maxStackItemLength) = false := by
    rcases hcfg.2.1 with h0 | hle
    · simp [h0]
    · have : ¬ ((encodeScriptNum z).data.size > cfg.maxStackItemLength) := by unfold FitsNum at hz; omega
      simp [this]
  simp [h1, h2]

theorem encodeNumChecked_okCfg_stackMax {cfg : VmConfig} (hcfg : OkCfg cfg) {z : Int} (hz : FitsNum z) :
    encodeNumChecked cfg z cfg.maxStackItemLength = .ok (encodeScriptNum z) := by
  unfold encodeNumChecked
  have h2 : (cfg.maxStackItemLength != 0 && (encodeScriptNum z).data.size > cfg.maxStackItemLength) = false := by
    rcases hcfg.2.1 with h0 | hle
    · simp [h0]
    · have : ¬ ((encodeScriptNum z).data.size > cfg.maxStackItemLength) := by unfold FitsNum at hz; omega
      simp [this]
  simp [h2]

/-! ## Section 2: Fuel-Polymorphic Continuation Judgment `RunsTo` -/

/-- `RunsTo cost st st'` means running `st` for `cost + fuel` steps produces the exact
    same final state as running `st'` for `fuel` steps, for EVERY `fuel : Nat`. -/
def RunsTo (cost : Nat) (st st' : VmState) : Prop :=
  ∀ fuel : Nat, runLoop (cost + fuel) st = runLoop fuel st'

theorem runsTo_refl (st : VmState) : RunsTo 0 st st := by
  intro fuel; simp

theorem runsTo_trans {c1 c2 : Nat} {st1 st2 st3 : VmState}
    (h1 : RunsTo c1 st1 st2) (h2 : RunsTo c2 st2 st3) :
    RunsTo (c1 + c2) st1 st3 := by
  intro fuel
  rw [Nat.add_assoc, h1 (c2 + fuel), h2 fuel]

theorem unwindFrames_lt (st : VmState) (n : Nat) (hip : st.ip < st.ops.size) :
    unwindFrames st (n + 1) = st := by
  unfold unwindFrames
  have hge : ¬ (st.ip ≥ st.ops.size) := by omega
  simp [hge]

/-- Single-step execution rule: works under ANY `controlStack` (including inside `OP_INVOKE`
    call frames and `OP_BEGIN..OP_UNTIL` loops) whenever `st.error = none` and `st.ip < st.ops.size`. -/
theorem runsTo_step (st : VmState) (he : st.error = none) (hip : st.ip < st.ops.size) :
    RunsTo 1 st (stepOne st (st.ops[st.ip]'hip)) := by
  intro fuel
  rw [show 1 + fuel = fuel + 1 from Nat.add_comm 1 fuel]
  rw [runLoop.eq_def]
  rw [he, unwindFrames_lt st st.controlStack.length hip]
  simp [hip]

/-- Single-step rule when `st.ops[st.ip] = op` and `stepOne st op = st'`. -/
theorem runsTo_step_eq (st st' : VmState) (op : Opcode)
    (he : st.error = none) (hip : st.ip < st.ops.size)
    (hop : st.ops[st.ip]'hip = op) (hstep : stepOne st op = st') :
    RunsTo 1 st st' := by
  rw [← hstep, ← hop]
  exact runsTo_step st he hip

/-- 0-step call-frame unwinding rule: when a called function reaches `ip ≥ ops.size`,
    `runLoop` immediately pops its `.callFrame` without consuming fuel! -/
theorem runsTo_unwind (st : VmState) (savedOps : Array Opcode) (savedIp savedCodeSep : Nat)
    (rest : List ControlEntry)
    (he : st.error = none) (hip : st.ip ≥ st.ops.size)
    (hc : st.controlStack = .callFrame savedOps savedIp savedCodeSep :: rest) :
    RunsTo 0 st { st with ops := savedOps, ip := savedIp, codeSep := savedCodeSep, controlStack := rest } := by
  cases st with | mk ops ip cs sk alt ctrl fn tx ii cfg err =>
  dsimp only at he hip hc ⊢
  subst he hc
  intro fuel
  rw [Nat.zero_add]
  rw [runLoop.eq_def]
  conv => rhs; rw [runLoop.eq_def]
  let s1 := VmState.mk ops ip cs sk alt (.callFrame savedOps savedIp savedCodeSep :: rest) fn tx ii cfg none
  let s2 := VmState.mk savedOps savedIp savedCodeSep sk alt rest fn tx ii cfg none
  have hu : unwindFrames s1 (s1.controlStack.length + 1) = unwindFrames s2 (s2.controlStack.length + 1) := by
    simp only [s1, s2, List.length_cons]
    conv => lhs; unfold unwindFrames
    simp [hip]
  change (let st' := unwindFrames s1 (s1.controlStack.length + 1);
    if h : st'.ip < st'.ops.size then
      match fuel with | 0 => fail st' .outOfFuel | fuel' + 1 => runLoop fuel' (stepOne st' (st'.ops[st'.ip]'h))
    else if st'.controlStack.isEmpty then st' else fail st' .unclosedControlStack) =
    (let st' := unwindFrames s2 (s2.controlStack.length + 1);
    if h : st'.ip < st'.ops.size then
      match fuel with | 0 => fail st' .outOfFuel | fuel' + 1 => runLoop fuel' (stepOne st' (st'.ops[st'.ip]'h))
    else if st'.controlStack.isEmpty then st' else fail st' .unclosedControlStack)
  rw [hu]

/-- Connect `RunsTo` directly to `evalOps` when reaching end of `ops` with empty control stack. -/
theorem runsTo_evalOps {ops : Array Opcode} {initStack : List ByteArray}
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {cost : Nat} {stEnd : VmState}
    (hrun : RunsTo cost {
      ops := ops, ip := 0, codeSep := 0, stack := initStack, altStack := [],
      controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none
    } stEnd)
    (he : stEnd.error = none) (hc : stEnd.controlStack = []) (hip : ¬ stEnd.ip < stEnd.ops.size)
    {fuel : Nat} (hfuel : cost ≤ fuel) :
    evalOps ops initStack tx idx cfg fuel = stEnd := by
  unfold evalOps
  have hEq : fuel = cost + (fuel - cost) := by omega
  rw [hEq, hrun (fuel - cost)]
  exact runLoop_done_empty (fuel - cost) stEnd he hc hip

/-! ## Section 3: Backward Extraction Rules (Soundness Direction) -/

/-- If `runLoop fuel st` succeeds (`error = none`) at an in-bounds instruction `st.ip < st.ops.size`,
    then `fuel ≥ 1` and `runLoop fuel st = runLoop (fuel - 1) (stepOne st op)`. -/
theorem runLoop_step_of_ok {fuel : Nat} {st : VmState}
    (hok : (runLoop fuel st).error = none) (he : st.error = none) (hip : st.ip < st.ops.size) :
    ∃ fuel', fuel = fuel' + 1 ∧ runLoop fuel st = runLoop fuel' (stepOne st (st.ops[st.ip]'hip)) := by
  cases fuel with
  | zero =>
    exfalso
    rw [runLoop.eq_def] at hok
    rw [he, unwindFrames_lt st st.controlStack.length hip] at hok
    simp [hip, fail] at hok
  | succ fuel' =>
    refine ⟨fuel', rfl, ?_⟩
    have h := runsTo_step st he hip fuel'
    rw [Nat.add_comm 1 fuel'] at h
    exact h

/-- Backward extraction at `OP_VERIFY`: error-free execution forces `toBool top = true`. -/
theorem verify_extract {fuel : Nat} {st : VmState} {top : ByteArray} {rest : List ByteArray}
    (hok : (runLoop fuel st).error = none) (he : st.error = none)
    (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opVerify)
    (hs : st.stack = top :: rest) :
    toBool top = true ∧
    ∃ fuel', fuel = fuel' + 1 ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  obtain ⟨fuel', hfuel, hstep⟩ := runLoop_step_of_ok hok he hip
  rw [hop] at hstep
  have hs1 : stepOne st .opVerify =
      if toBool top then { st with stack := rest, ip := st.ip + 1 } else fail st .failedVerify := by
    unfold stepOne stepActive
    simp [hact, hs]
  rw [hs1] at hstep
  by_cases ht : toBool top = true
  · simp only [ht, ↓reduceIte] at hstep
    exact ⟨ht, fuel', hfuel, hstep⟩
  · simp only [ht, ↓reduceIte] at hstep
    rw [hstep, runLoop_error fuel' _ .failedVerify rfl] at hok
    simp [fail] at hok

/-- Backward extraction at `OP_EQUALVERIFY`: error-free execution forces `a = b`. -/
theorem equalVerify_extract {fuel : Nat} {st : VmState} {a b : ByteArray} {rest : List ByteArray}
    (hok : (runLoop fuel st).error = none) (he : st.error = none)
    (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opEqualVerify)
    (hs : st.stack = b :: a :: rest) :
    a = b ∧
    ∃ fuel', fuel = fuel' + 1 ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  obtain ⟨fuel', hfuel, hstep⟩ := runLoop_step_of_ok hok he hip
  rw [hop] at hstep
  have hs1 : stepOne st .opEqualVerify =
      if a == b then { st with stack := rest, ip := st.ip + 1 } else fail st .failedVerify := by
    unfold stepOne stepActive
    simp [hact, hs]
  rw [hs1] at hstep
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte] at hstep
    exact ⟨eq_of_beq hab, fuel', hfuel, hstep⟩
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hstep
    rw [hstep, runLoop_error fuel' _ .failedVerify rfl] at hok
    simp [fail] at hok

/-- Backward extraction at `OP_NUMEQUALVERIFY` on encoded integers: error-free execution forces `a = b`. -/
theorem numEqualVerify_extract {fuel : Nat} {st : VmState} {a b : Int} {rest : List ByteArray}
    (hok : (runLoop fuel st).error = none) (he : st.error = none)
    (hcfg : OkCfg st.cfg) (ha : FitsNum a) (hb : FitsNum b)
    (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNumEqualVerify)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: rest) :
    a = b ∧
    ∃ fuel', fuel = fuel' + 1 ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  obtain ⟨fuel', hfuel, hstep⟩ := runLoop_step_of_ok hok he hip
  rw [hop] at hstep
  have hs1 : stepOne st .opNumEqualVerify =
      if a == b then { st with stack := rest, ip := st.ip + 1 } else fail st .failedVerify := by
    unfold stepOne stepActive
    simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]
  rw [hs1] at hstep
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte] at hstep
    exact ⟨eq_of_beq hab, fuel', hfuel, hstep⟩
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hstep
    rw [hstep, runLoop_error fuel' _ .failedVerify rfl] at hok
    simp [fail] at hok

/-! ## Section 4: `OP_DEFINE` & Compositional `OP_INVOKE` Rules -/

/-- `OP_DEFINE` function-table registration rule (`define_spec`). -/
theorem define_spec (st : VmState) (fnId fnBody : ByteArray) (rest : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opDefine)
    (hs : st.stack = fnId :: fnBody :: rest)
    (hlen : fnId.size ≤ st.cfg.maxFunctionIdLength)
    (hfresh : fnLookup st.fnTable fnId = none) :
    RunsTo 1 st { st with stack := rest, fnTable := (fnId, fnBody) :: st.fnTable, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opDefine he hip hop
  unfold stepOne stepActive
  have hgt : ¬ (fnId.size > st.cfg.maxFunctionIdLength) := by omega
  simp [hact, hs, hgt, hfresh]

/-- Helper: `executionIsActive` ignores `.callFrame` entries on top of `controlStack`. -/
@[simp] theorem executionIsActive_callFrame (ops : Array Opcode) (ip cs : Nat)
    (ctrl : List ControlEntry) :
    executionIsActive (.callFrame ops ip cs :: ctrl) = executionIsActive ctrl := rfl

/-- Helper: `executionIsActive` ignores `.loop` entries on top of `controlStack`. -/
@[simp] theorem executionIsActive_loop (startIp : Nat) (inact : Bool)
    (ctrl : List ControlEntry) :
    executionIsActive (.loop startIp inact :: ctrl) = executionIsActive ctrl := rfl

/-- Compositional `OP_INVOKE` call rule (`invoke_spec`):
    Any verified body `RunsTo cost` (proved once for `bodyOps` with arbitrary active `ctrl`)
    composes cleanly at every call site in `1 + cost` steps without re-expanding `bodyOps`! -/
theorem invoke_spec (st : VmState) (fnId bodyBytes : ByteArray) (bodyOps : Array Opcode)
    (srest sout altOut : List ByteArray) (fnOut : List (ByteArray × ByteArray)) (cost : Nat)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInvoke)
    (hs : st.stack = fnId :: srest)
    (hlook : fnLookup st.fnTable fnId = some bodyBytes)
    (hdec : decodeBytecode bodyBytes = some bodyOps)
    (hbody : RunsTo cost
      { st with
        ops := bodyOps, ip := 0, stack := srest,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack }
      { st with
        ops := bodyOps, ip := bodyOps.size, stack := sout, altStack := altOut, fnTable := fnOut,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack }) :
    RunsTo (1 + cost) st
      { st with ip := st.ip + 1, stack := sout, altStack := altOut, fnTable := fnOut } := by
  have h1 : RunsTo 1 st
      { st with
        ops := bodyOps, ip := 0, stack := srest,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack } := by
    apply runsTo_step_eq st _ .opInvoke he hip hop
    unfold stepOne stepActive
    simp [hact, hs, hlook, hdec]
  have h3 : RunsTo 0
      { st with
        ops := bodyOps, ip := bodyOps.size, stack := sout, altStack := altOut, fnTable := fnOut,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack }
      { st with ip := st.ip + 1, stack := sout, altStack := altOut, fnTable := fnOut } :=
    runsTo_unwind _ st.ops (st.ip + 1) st.codeSep st.controlStack he (Nat.le_refl _) rfl
  have h123 := runsTo_trans (runsTo_trans h1 hbody) h3
  simpa using h123

/-- Packaged Hoare specification for a decoded function body `bodyOps`:
    reusable across every call site via `invoke_spec_fn`. -/
def FnSpec (bodyOps : Array Opcode)
    (spec : Tx → Nat → VmConfig → List (ByteArray × ByteArray) →
            List ByteArray → List ByteArray →
            Nat → List ByteArray → List ByteArray → List (ByteArray × ByteArray) → Prop) : Prop :=
  ∀ (tx : Tx) (idx : Nat) (cfg : VmConfig) (fn : List (ByteArray × ByteArray))
    (sin altIn : List ByteArray) (cost : Nat) (sout altOut : List ByteArray)
    (fnOut : List (ByteArray × ByteArray)),
    spec tx idx cfg fn sin altIn cost sout altOut fnOut →
    ∀ (cs : Nat) (ctrl : List ControlEntry),
      executionIsActive ctrl = true →
      RunsTo cost
        { ops := bodyOps, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }

theorem invoke_spec_fn {bodyOps : Array Opcode} {spec}
    (hfn : FnSpec bodyOps spec)
    (st : VmState) (fnId bodyBytes : ByteArray)
    (srest sout altOut : List ByteArray) (fnOut : List (ByteArray × ByteArray)) (cost : Nat)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInvoke)
    (hs : st.stack = fnId :: srest)
    (hlook : fnLookup st.fnTable fnId = some bodyBytes)
    (hdec : decodeBytecode bodyBytes = some bodyOps)
    (hpre : spec st.tx st.inputIndex st.cfg st.fnTable srest st.altStack cost sout altOut fnOut) :
    RunsTo (1 + cost) st
      { st with ip := st.ip + 1, stack := sout, altStack := altOut, fnTable := fnOut } := by
  have hbody := hfn st.tx st.inputIndex st.cfg st.fnTable srest st.altStack cost sout altOut fnOut
    hpre st.codeSep (.callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack) (by simpa)
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at he hact hip hop hs hlook hbody ⊢
  subst he
  exact invoke_spec _ fnId bodyBytes bodyOps srest sout altOut fnOut cost rfl hact hip hop hs hlook hdec hbody

/-! ## Section 5: `OP_IF / OP_ELSE / OP_ENDIF` Branching Rules -/

theorem runsTo_if_enter (st : VmState) (cond : ByteArray) (rest : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf)
    (hs : st.stack = cond :: rest) :
    RunsTo 1 st { st with
      stack := rest,
      controlStack := .cond (toBool cond) :: st.controlStack,
      ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opIf he hip hop
  unfold stepOne; simp [hact, hs]

theorem runsTo_else (st : VmState) (b : Bool) (ctrlRest : List ControlEntry)
    (he : st.error = none) (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opElse)
    (hc : st.controlStack = .cond b :: ctrlRest) :
    RunsTo 1 st { st with controlStack := .cond (!b) :: ctrlRest, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opElse he hip hop
  unfold stepOne; simp [hc]

theorem runsTo_endif (st : VmState) (b : Bool) (ctrlRest : List ControlEntry)
    (he : st.error = none) (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opEndIf)
    (hc : st.controlStack = .cond b :: ctrlRest) :
    RunsTo 1 st { st with controlStack := ctrlRest, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opEndIf he hip hop
  unfold stepOne; simp [hc]

/-- Predicate: an opcode is non-control-flow (skipped in 1 step when inactive). -/
def isNonControlOp : Opcode → Bool
  | .opIf | .opNotIf | .opElse | .opEndIf | .opBegin | .opUntil => false
  | _ => true

/-- Skipping a straight-line (non-control-flow) inactive segment `ops[ip .. ip + len)`. -/
theorem runsTo_skip_inactive (st : VmState) (len : Nat)
    (he : st.error = none) (hinact : executionIsActive st.controlStack = false)
    (hbound : st.ip + len ≤ st.ops.size)
    (hnc : ∀ k (hk : k < len), isNonControlOp (st.ops[st.ip + k]'(by omega)) = true) :
    RunsTo len st { st with ip := st.ip + len } := by
  induction len generalizing st with
  | zero =>
    simpa using runsTo_refl st
  | succ n ih =>
    have hip : st.ip < st.ops.size := by omega
    have h0 : isNonControlOp (st.ops[st.ip]'hip) = true := by
      simpa using hnc 0 (Nat.zero_lt_succ n)
    have hstep : stepOne st (st.ops[st.ip]'hip) = { st with ip := st.ip + 1 } := by
      unfold stepOne
      cases hop : st.ops[st.ip]'hip <;> simp [hop, isNonControlOp] at h0 <;> simp [hinact]
    have h1 : RunsTo 1 st { st with ip := st.ip + 1 } :=
      runsTo_step_eq st _ _ he hip rfl hstep
    have hrest := ih { st with ip := st.ip + 1 } he hinact (by dsimp; omega) (by
      intro k hk
      have := hnc (k + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this)
    have hcomb := runsTo_trans h1 hrest
    simpa [Nat.add_comm 1 n, Nat.add_assoc] using hcomb

/-- Active `OP_IF .. OP_ENDIF` (no `OP_ELSE`) when `toBool cond = true`. -/
theorem if_true_spec (st stBody : VmState) (cond : ByteArray) (rest : List ByteArray)
    (endIp cost : Nat)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hopIf : st.ops[st.ip]'hip = .opIf)
    (hs : st.stack = cond :: rest) (ht : toBool cond = true)
    (hbody : RunsTo cost
      { st with stack := rest, controlStack := .cond true :: st.controlStack, ip := st.ip + 1 }
      stBody)
    (heB : stBody.error = none) (hcB : stBody.controlStack = .cond true :: st.controlStack)
    (hipEnd : stBody.ip < stBody.ops.size) (hEndEq : stBody.ip = endIp)
    (hopEnd : stBody.ops[stBody.ip]'hipEnd = .opEndIf) :
    RunsTo (1 + cost + 1) st { stBody with controlStack := st.controlStack, ip := endIp + 1 } := by
  have h1 := runsTo_if_enter st cond rest he hact hip hopIf hs
  rw [ht] at h1
  have h3 := runsTo_endif stBody true st.controlStack heB hipEnd hopEnd hcB
  rw [hEndEq] at h3
  exact runsTo_trans (runsTo_trans h1 hbody) h3

/-- Active `OP_IF <straight-line> OP_ENDIF` when `toBool cond = false`. -/
theorem if_false_spec (st : VmState) (cond : ByteArray) (rest : List ByteArray) (bodyLen : Nat)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hbound : st.ip + 1 + bodyLen < st.ops.size)
    (hopIf : st.ops[st.ip]'(by omega) = .opIf)
    (hs : st.stack = cond :: rest) (hf : toBool cond = false)
    (hnc : ∀ k (hk : k < bodyLen), isNonControlOp (st.ops[st.ip + 1 + k]'(by omega)) = true)
    (hopEnd : st.ops[st.ip + 1 + bodyLen]'hbound = .opEndIf) :
    RunsTo (1 + bodyLen + 1) st { st with stack := rest, ip := st.ip + 1 + bodyLen + 1 } := by
  have h1 := runsTo_if_enter st cond rest he hact (by omega) hopIf hs
  rw [hf] at h1
  have h2 := runsTo_skip_inactive
    { st with stack := rest, controlStack := .cond false :: st.controlStack, ip := st.ip + 1 }
    bodyLen he rfl (by dsimp; omega) (by simpa using hnc)
  have h3 := runsTo_endif
    { st with stack := rest, controlStack := .cond false :: st.controlStack, ip := st.ip + 1 + bodyLen }
    false st.controlStack he hbound hopEnd rfl
  exact runsTo_trans (runsTo_trans h1 h2) h3

/-- Active `OP_IF <then> OP_ELSE <else> OP_ENDIF` branching rule when both branches are
    straight-line (`if_else_spec`). -/
theorem if_else_spec (st : VmState) (cond : ByteArray) (rest : List ByteArray)
    (thenLen elseLen cost : Nat) (stOut : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hbound : st.ip + 1 + thenLen + 1 + elseLen < st.ops.size)
    (hopIf : st.ops[st.ip]'(by omega) = .opIf)
    (hopElse : st.ops[st.ip + 1 + thenLen]'(by omega) = .opElse)
    (hopEnd : st.ops[st.ip + 1 + thenLen + 1 + elseLen]'hbound = .opEndIf)
    (hs : st.stack = cond :: rest)
    (hncThen : ∀ k (hk : k < thenLen), isNonControlOp (st.ops[st.ip + 1 + k]'(by omega)) = true)
    (hncElse : ∀ k (hk : k < elseLen), isNonControlOp (st.ops[st.ip + 1 + thenLen + 1 + k]'(by omega)) = true)
    (hBranch :
      if toBool cond then
        RunsTo cost
          { st with stack := rest, controlStack := .cond true :: st.controlStack, ip := st.ip + 1 }
          { stOut with ops := st.ops, controlStack := .cond true :: st.controlStack,
                       ip := st.ip + 1 + thenLen, error := none }
      else
        RunsTo cost
          { st with stack := rest, controlStack := .cond true :: st.controlStack,
                    ip := st.ip + 1 + thenLen + 1 }
          { stOut with ops := st.ops, controlStack := .cond true :: st.controlStack,
                       ip := st.ip + 1 + thenLen + 1 + elseLen, error := none }) :
    ∃ totalCost, RunsTo totalCost st
      { stOut with ops := st.ops, controlStack := st.controlStack,
                   ip := st.ip + 1 + thenLen + 1 + elseLen + 1, error := none } := by
  have h1 := runsTo_if_enter st cond rest he hact (by omega) hopIf hs
  cases htb : toBool cond
  · rw [htb] at h1 hBranch
    simp only [Bool.false_eq_true, ↓reduceIte] at hBranch
    have h2 := runsTo_skip_inactive
      { st with stack := rest, controlStack := .cond false :: st.controlStack, ip := st.ip + 1 }
      thenLen he rfl (by dsimp; omega) (by simpa using hncThen)
    have h3 := runsTo_else
      { st with stack := rest, controlStack := .cond false :: st.controlStack, ip := st.ip + 1 + thenLen }
      false st.controlStack he (by dsimp; omega) hopElse rfl
    have h5 := runsTo_endif
      { stOut with ops := st.ops, controlStack := .cond true :: st.controlStack,
                   ip := st.ip + 1 + thenLen + 1 + elseLen, error := none }
      true st.controlStack rfl hbound hopEnd rfl
    exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h1 h2) h3) hBranch) h5⟩
  · rw [htb] at h1 hBranch
    simp only [↓reduceIte] at hBranch
    have h3 := runsTo_else
      { stOut with ops := st.ops, controlStack := .cond true :: st.controlStack,
                   ip := st.ip + 1 + thenLen, error := none }
      true st.controlStack rfl (by dsimp; omega) hopElse rfl
    have h4 := runsTo_skip_inactive
      { stOut with ops := st.ops, controlStack := .cond false :: st.controlStack,
                   ip := st.ip + 1 + thenLen + 1, error := none }
      elseLen rfl rfl (by dsimp; omega) (by simpa using hncElse)
    have h5 := runsTo_endif
      { stOut with ops := st.ops, controlStack := .cond false :: st.controlStack,
                   ip := st.ip + 1 + thenLen + 1 + elseLen, error := none }
      false st.controlStack rfl hbound hopEnd rfl
    exact ⟨_, runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h1 hBranch) h3) h4) h5⟩

/-! ## Section 6: `OP_BEGIN .. OP_UNTIL` Loop Invariant Rules -/

theorem runsTo_begin (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opBegin) :
    RunsTo 1 st { st with controlStack := .loop st.ip false :: st.controlStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opBegin he hip hop
  unfold stepOne; simp [hact]

theorem runsTo_until_continue (st : VmState) (startIp : Nat) (ctrlRest : List ControlEntry)
    (cond : ByteArray) (srest : List ByteArray)
    (he : st.error = none) (hact : executionIsActive ctrlRest = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opUntil)
    (hc : st.controlStack = .loop startIp false :: ctrlRest)
    (hs : st.stack = cond :: srest) (hf : toBool cond = false) :
    RunsTo 1 st { st with stack := srest, ip := startIp + 1 } := by
  apply runsTo_step_eq st _ .opUntil he hip hop
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hc hs ⊢; subst hc hs
  unfold stepOne
  simp [executionIsActive, hact, hf]

theorem runsTo_until_exit (st : VmState) (startIp : Nat) (ctrlRest : List ControlEntry)
    (cond : ByteArray) (srest : List ByteArray)
    (he : st.error = none) (hact : executionIsActive ctrlRest = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opUntil)
    (hc : st.controlStack = .loop startIp false :: ctrlRest)
    (hs : st.stack = cond :: srest) (ht : toBool cond = true) :
    RunsTo 1 st { st with stack := srest, controlStack := ctrlRest, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opUntil he hip hop
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only at hc hs ⊢; subst hc hs
  unfold stepOne
  simp [executionIsActive, hact, ht]

/-- Helper to extract `ops[ip] = op` from equalities `s.ops = ops`, `s.ip = idx`. -/
private theorem ops_get_eq {s : VmState} {ops : Array Opcode} {idx : Nat} {op : Opcode}
    (h1 : s.ops = ops) (h2 : s.ip = idx) (hlt : idx < ops.size) (hop : ops[idx]'hlt = op)
    (hlt' : s.ip < s.ops.size) :
    s.ops[s.ip]'hlt' = op := by
  cases s with | mk sops sip scs ssk sas sctrl sfn stx sii scfg serr =>
  dsimp only at h1 h2 hlt' ⊢
  subst h1 h2; exact hop

/-- Exact `n`-iteration `OP_BEGIN .. OP_UNTIL` loop body composition. -/
theorem loop_n_body {ops : Array Opcode} {startIp endIp : Nat} {ctrl : List ControlEntry}
    (hact : executionIsActive ctrl = true)
    (hend : endIp < ops.size) (hopUntil : ops[endIp]'hend = .opUntil)
    (n : Nat) (S : Nat → VmState) (B : Nat → VmState) (C : Nat → Nat)
    (hStep : ∀ k < n, RunsTo (C k) (S k) (B k))
    (hB : ∀ k < n, (B k).ops = ops ∧ (B k).ip = endIp ∧
                   (B k).controlStack = .loop startIp false :: ctrl ∧ (B k).error = none)
    (hCont : ∀ k, k + 1 < n →
      ∃ cond srest, (B k).stack = cond :: srest ∧ toBool cond = false ∧
        S (k + 1) = { B k with stack := srest, ip := startIp + 1 }) :
    ∀ k, k < n →
      ∃ cost, RunsTo cost (S 0) (B k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨C 0, hStep 0 (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨costPrev, hPrev⟩ := ih (by omega)
    obtain ⟨cond, srest, hBstk, hBf, hSnext⟩ := hCont m hm
    obtain ⟨hBops, hBip, hBctrl, hBerr⟩ := hB m (by omega)
    have hBipLt : (B m).ip < (B m).ops.size := by rw [hBops, hBip]; exact hend
    have hBop : (B m).ops[(B m).ip]'hBipLt = .opUntil := ops_get_eq hBops hBip hend hopUntil hBipLt
    have hUntil := runsTo_until_continue (B m) startIp ctrl cond srest hBerr hact hBipLt hBop hBctrl hBstk hBf
    rw [← hSnext] at hUntil
    exact ⟨costPrev + 1 + C (m + 1), runsTo_trans (runsTo_trans hPrev hUntil) (hStep (m + 1) hm)⟩

/-- Full `OP_BEGIN .. OP_UNTIL` loop invariant rule for `n ≥ 1` iterations (`loop_n_spec`). -/
theorem loop_n_spec (st0 : VmState) (startIp endIp n : Nat) (hn : 1 ≤ n)
    (S : Nat → VmState) (B : Nat → VmState) (C : Nat → Nat)
    (he0 : st0.error = none) (hact : executionIsActive st0.controlStack = true)
    (hstart : startIp < st0.ops.size) (hst0Ip : st0.ip = startIp)
    (hopBegin : st0.ops[startIp]'hstart = .opBegin)
    (hend : endIp < st0.ops.size) (hopUntil : st0.ops[endIp]'hend = .opUntil)
    (hS0 : S 0 = { st0 with controlStack := .loop startIp false :: st0.controlStack, ip := startIp + 1 })
    (hStep : ∀ k < n, RunsTo (C k) (S k) (B k))
    (hB : ∀ k < n, (B k).ops = st0.ops ∧ (B k).ip = endIp ∧
                   (B k).controlStack = .loop startIp false :: st0.controlStack ∧ (B k).error = none)
    (hCont : ∀ k, k + 1 < n →
      ∃ cond srest, (B k).stack = cond :: srest ∧ toBool cond = false ∧
        S (k + 1) = { B k with stack := srest, ip := startIp + 1 })
    (condEnd : ByteArray) (srestEnd : List ByteArray)
    (hExitStk : (B (n - 1)).stack = condEnd :: srestEnd)
    (hExitTrue : toBool condEnd = true) :
    ∃ cost, RunsTo cost st0
      { B (n - 1) with stack := srestEnd, controlStack := st0.controlStack, ip := endIp + 1 } := by
  have hBegin : RunsTo 1 st0 (S 0) := by
    rw [hS0]
    have hst0IpLt : st0.ip < st0.ops.size := by rw [hst0Ip]; exact hstart
    have hopB : st0.ops[st0.ip]'hst0IpLt = .opBegin := ops_get_eq rfl hst0Ip hstart hopBegin hst0IpLt
    have hb := runsTo_begin st0 he0 hact hst0IpLt hopB
    simpa [hst0Ip] using hb
  obtain ⟨costBody, hBody⟩ := loop_n_body hact hend hopUntil n S B C hStep hB hCont (n - 1) (by omega)
  obtain ⟨hBops, hBip, hBctrl, hBerr⟩ := hB (n - 1) (by omega)
  have hBipLt : (B (n - 1)).ip < (B (n - 1)).ops.size := by rw [hBops, hBip]; exact hend
  have hBop : (B (n - 1)).ops[(B (n - 1)).ip]'hBipLt = .opUntil := ops_get_eq hBops hBip hend hopUntil hBipLt
  have hExit := runsTo_until_exit (B (n - 1)) startIp st0.controlStack condEnd srestEnd
    hBerr hact hBipLt hBop hBctrl hExitStk hExitTrue
  rw [hBip] at hExit
  exact ⟨1 + costBody + 1, runsTo_trans (runsTo_trans hBegin hBody) hExit⟩

/-- Pure-Lean strong induction on `Nat`. -/
private theorem nat_strong_ind {P : Nat → Prop} (step : ∀ n, (∀ m < n, P m) → P n) : ∀ n, P n := by
  have hAll : ∀ n m, m ≤ n → P m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this; exact step 0 (fun k hk => absurd hk (Nat.not_lt_zero k))
    | succ k ih =>
      intro m hm
      exact step m (fun j hj => ih j (by omega))
  intro n; exact hAll n n (Nat.le_refl n)

/-- General partial-correctness `OP_BEGIN .. OP_UNTIL` loop invariant extraction (`loop_invariant`):
    If a loop body preserves invariant `Inv` on every iteration and `runLoop fuel` terminates
    without error (even for data-dependent / unbounded rejection loops like `SQZ_EF`), then
    there is an exit state satisfying `ExitPost`! -/
theorem loop_invariant {ops : Array Opcode} {startIp endIp : Nat} {ctrl : List ControlEntry}
    (Inv : VmState → Prop) (ExitPost : VmState → Prop)
    (hact : executionIsActive ctrl = true)
    (hend : endIp < ops.size) (hopUntil : ops[endIp]'hend = .opUntil)
    (hBody : ∀ fuel st, Inv st → (runLoop fuel st).error = none →
      ∃ fuel' stB cond srest, fuel' < fuel ∧
        runLoop fuel st = runLoop fuel' stB ∧
        stB.ops = ops ∧ stB.ip = endIp ∧ stB.controlStack = .loop startIp false :: ctrl ∧
        stB.error = none ∧ stB.stack = cond :: srest ∧
        (toBool cond = false → Inv { stB with stack := srest, ip := startIp + 1 }) ∧
        (toBool cond = true → ExitPost { stB with stack := srest, controlStack := ctrl, ip := endIp + 1 })) :
    ∀ fuel st, Inv st → (runLoop fuel st).error = none →
      ∃ fuelExit stExit, fuelExit < fuel ∧
        runLoop fuel st = runLoop fuelExit stExit ∧ ExitPost stExit := by
  refine nat_strong_ind (P := fun fuel => ∀ st, Inv st → (runLoop fuel st).error = none →
      ∃ fuelExit stExit, fuelExit < fuel ∧ runLoop fuel st = runLoop fuelExit stExit ∧ ExitPost stExit) ?_
  intro fuel ih st hinv hok
  obtain ⟨fuel', stB, cond, srest, hlt, heq, hBops, hBip, hBctrl, hBerr, hBstk, hCont, hExit⟩ :=
    hBody fuel st hinv hok
  have hokB : (runLoop fuel' stB).error = none := by rw [← heq]; exact hok
  have hBipLt : stB.ip < stB.ops.size := by rw [hBops, hBip]; exact hend
  have hBop : stB.ops[stB.ip]'hBipLt = .opUntil := ops_get_eq hBops hBip hend hopUntil hBipLt
  obtain ⟨fuel'', hfuel'', _⟩ := runLoop_step_of_ok hokB hBerr hBipLt
  by_cases ht : toBool cond = true
  · have hu := runsTo_until_exit stB startIp ctrl cond srest hBerr hact hBipLt hBop hBctrl hBstk ht
    have hrunB : runLoop fuel' stB =
        runLoop fuel'' { stB with stack := srest, controlStack := ctrl, ip := endIp + 1 } := by
      rw [hfuel'', Nat.add_comm fuel'' 1, hu fuel'', hBip]
    exact ⟨fuel'', { stB with stack := srest, controlStack := ctrl, ip := endIp + 1 },
      by omega, by rw [heq, hrunB], hExit ht⟩
  · have hf : toBool cond = false := Bool.eq_false_iff.mpr ht
    have hu := runsTo_until_continue stB startIp ctrl cond srest hBerr hact hBipLt hBop hBctrl hBstk hf
    have hrunB : runLoop fuel' stB =
        runLoop fuel'' { stB with stack := srest, ip := startIp + 1 } := by
      rw [hfuel'', Nat.add_comm fuel'' 1, hu fuel'']
    have hokNext : (runLoop fuel'' { stB with stack := srest, ip := startIp + 1 }).error = none := by
      rw [← hrunB]; exact hokB
    obtain ⟨fuelExit, stExit, hltExit, heqExit, hPost⟩ :=
      ih fuel'' (by omega) { stB with stack := srest, ip := startIp + 1 } (hCont hf) hokNext
    exact ⟨fuelExit, stExit, by omega, by rw [heq, hrunB, heqExit], hPost⟩

/-! ## Section 7: Sequencing (`evalOps_append`) & Stack Framing (`evalOps_frame`) -/

/-- Opcode does not inspect `OP_ACTIVEBYTECODE`, `OP_CODESEPARATOR`, or `OP_INVOKE`, so it is
    invariant under embedding inside `pre ++ ops ++ post` with shifted `ip`. -/
def isIpShiftSafe : Opcode → Bool
  | .opActiveBytecode | .opCodeSeparator | .opInvoke => false
  | _ => true

/-- Shift active loop `startIp`s inside the current frame (stopping at any `.callFrame` boundary). -/
def shiftCtrl (off : Nat) : List ControlEntry → List ControlEntry
  | [] => []
  | .cond b :: rest => .cond b :: shiftCtrl off rest
  | .loop s false :: rest => .loop (s + off) false :: shiftCtrl off rest
  | .loop s true :: rest => .loop s true :: shiftCtrl off rest
  | .callFrame ops ip cs :: rest => .callFrame ops ip cs :: rest

theorem executionIsActive_shiftCtrl (off : Nat) (ctrl : List ControlEntry) :
    executionIsActive (shiftCtrl off ctrl) = executionIsActive ctrl := by
  induction ctrl with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | cond b => cases b <;> simp [shiftCtrl, executionIsActive, ih]
    | loop s inact => cases inact <;> simp [shiftCtrl, executionIsActive, ih]
    | callFrame ops ip cs => rfl

/-- Check whether `ctrl` has no `.callFrame` entries and every inactive loop is under an inactive branch. -/
def noCallFrames : List ControlEntry → Bool
  | [] => true
  | .cond _ :: rest => noCallFrames rest
  | .loop _ false :: rest => noCallFrames rest
  | .loop _ true :: rest => !executionIsActive rest && noCallFrames rest
  | .callFrame _ _ _ :: _ => false

/-- `stepActive` on any `isIpShiftSafe` opcode only depends on `(stack, altStack, fnTable, tx, inputIndex, cfg)`
    and sets `ip := ip + 1` (or fails with unchanged `ip`), preserving `ops` and `controlStack`! -/
theorem stepActive_shift_ops_ctrl (ops ops' : Array Opcode) (ip off cs : Nat)
    (sk as : List ByteArray) (ctrl ctrl' : List ControlEntry)
    (fn : List (ByteArray × ByteArray)) (tx : Tx) (ii : Nat) (cfg : VmConfig) (err : Option VmError)
    (op : Opcode) (hsafe : isIpShiftSafe op = true) :
    let st : VmState := { ops, ip, codeSep := cs, stack := sk, altStack := as, controlStack := ctrl,
                          fnTable := fn, tx, inputIndex := ii, cfg, error := err }
    let r := stepActive st op
    stepActive { st with ops := ops', ip := ip + off, controlStack := ctrl' } op =
      { r with ops := ops', ip := r.ip + off, controlStack := ctrl' } := by
  cases op <;> try (simp [isIpShiftSafe] at hsafe)
  all_goals (
    dsimp only [stepActive, fail, pushChecked, unaryNumOp, binaryNumOp, binaryCmpOp]
    repeat (first
      | rfl
      | simp only [Nat.add_right_comm]
      | split)
  )

/-- `stepActive` never modifies `controlStack` on any non-`opInvoke` opcode. -/
theorem stepActive_ctrl_eq (st : VmState) (op : Opcode) (hnoinv : op ≠ .opInvoke) :
    (stepActive st op).controlStack = st.controlStack := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  cases op <;> try (exact absurd rfl hnoinv)
  all_goals (
    dsimp only [stepActive, fail, pushChecked, unaryNumOp, binaryNumOp, binaryCmpOp]
    repeat (first | rfl | split))

/-- Full `stepOne` IP-shift invariance for `isIpShiftSafe` opcodes. -/
theorem stepOne_shift_ops (st : VmState) (op : Opcode) (ops' : Array Opcode) (off : Nat)
    (hsafe : isIpShiftSafe op = true) (hnc : noCallFrames st.controlStack = true) :
    let r := stepOne st op
    stepOne { st with ops := ops', ip := st.ip + off, controlStack := shiftCtrl off st.controlStack } op =
      { r with ops := ops', ip := r.ip + off, controlStack := shiftCtrl off r.controlStack } := by
  cases st with | mk ops ip cs sk alt ctrl fn tx ii cfg err =>
  have hnoinv : op ≠ Opcode.opInvoke := by intro heq; simp [heq, isIpShiftSafe] at hsafe
  have hactShift := stepActive_shift_ops_ctrl ops ops' ip off cs sk alt ctrl (shiftCtrl off ctrl)
    fn tx ii cfg err op hsafe
  have hctrlPres := stepActive_ctrl_eq (VmState.mk ops ip cs sk alt ctrl fn tx ii cfg err) op hnoinv
  dsimp only [stepOne]
  rw [executionIsActive_shiftCtrl]
  cases op with
  | opIf | opNotIf =>
    cases hact : executionIsActive ctrl <;> simp [shiftCtrl, fail, Nat.add_right_comm]
    cases sk <;> simp [shiftCtrl, fail, Nat.add_right_comm]
  | opElse | opEndIf =>
    cases ctrl with
    | nil => simp [shiftCtrl, fail]
    | cons e cr => cases e with
      | cond _ => simp [shiftCtrl, Nat.add_right_comm]
      | loop _ inact => cases inact <;> simp [shiftCtrl, fail]
      | callFrame _ _ _ => simp [shiftCtrl, fail]
  | opBegin =>
    cases hact : executionIsActive ctrl <;> simp [shiftCtrl, Nat.add_right_comm]
  | opUntil =>
    cases ctrl with
    | nil => simp [shiftCtrl, fail]
    | cons e cr =>
      cases e with
      | cond _ => simp [shiftCtrl, fail]
      | callFrame _ _ _ => simp [noCallFrames] at hnc
      | loop sip inact =>
        cases inact
        · cases hact : executionIsActive (.loop sip false :: cr)
          · simp [shiftCtrl, fail]
          · cases sk with
            | nil => simp [shiftCtrl, fail]
            | cons top sr => cases ht : toBool top <;> simp [ht, shiftCtrl, Nat.add_right_comm]
        · cases hact : executionIsActive (.loop sip true :: cr)
          · simp [shiftCtrl, Nat.add_right_comm]
          · simp [noCallFrames, executionIsActive] at hnc hact
            simp [hact] at hnc
  | _ =>
    cases hact : executionIsActive ctrl
    · simp [Nat.add_right_comm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only at hactShift hctrlPres ⊢
      rw [hactShift, hctrlPres]

/-- Deterministic multi-step execution helper for `evalOps_append` / `evalOps_frame`. -/
def stepIter (ops : Array Opcode) : Nat → VmState → VmState
  | 0, st => st
  | k + 1, st =>
    let sk := stepIter ops k st
    if h : sk.ip < ops.size then stepOne sk (ops[sk.ip]'h) else sk

/-- Embedding a straight-line/looping segment `sub` inside `pre ++ sub ++ post`. -/
theorem runsTo_embed (pre sub post : Array Opcode)
    (hsafe : ∀ i (hi : i < sub.size), isIpShiftSafe (sub[i]'hi) = true)
    (cost : Nat) (st : VmState)
    (hSteps : ∀ k ≤ cost,
      let sk := stepIter sub k st
      sk.error = none ∧ sk.ops = sub ∧ noCallFrames sk.controlStack = true ∧ (k < cost → sk.ip < sub.size)) :
    RunsTo cost
      { st with ops := pre ++ sub ++ post, ip := st.ip + pre.size, controlStack := shiftCtrl pre.size st.controlStack }
      { stepIter sub cost st with
        ops := pre ++ sub ++ post,
        ip := (stepIter sub cost st).ip + pre.size,
        controlStack := shiftCtrl pre.size (stepIter sub cost st).controlStack } := by
  induction cost with
  | zero => exact runsTo_refl _
  | succ k ih =>
    have hPrev := ih (fun j hj => by
      obtain ⟨a, b, c, d⟩ := hSteps j (by omega)
      exact ⟨a, b, c, fun hlt => d (by omega)⟩)
    let sk := stepIter sub k st
    have ⟨hkErr, hkOps, hkCtrl, hkIp⟩ := hSteps k (by omega)
    have hIpLt : sk.ip < sub.size := hkIp (by omega)
    have hBigSz : (pre ++ sub ++ post).size = pre.size + sub.size + post.size := by
      simp [Array.size_append]; omega
    have hBigIp : sk.ip + pre.size < (pre ++ sub ++ post).size := by rw [hBigSz]; omega
    have hGet : (pre ++ sub ++ post)[sk.ip + pre.size]'hBigIp = sub[sk.ip]'hIpLt := by
      rw [Array.getElem_append_left (by simp [Array.size_append]; omega)]
      rw [Array.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel]
    have hStepBig := stepOne_shift_ops sk (sub[sk.ip]'hIpLt) (pre ++ sub ++ post) pre.size
      (hsafe sk.ip hIpLt) hkCtrl
    have hNextEq : stepIter sub (k + 1) st = stepOne sk (sub[sk.ip]'hIpLt) := by
      simp [stepIter, hIpLt, sk]
    rw [hNextEq]
    have hLast : RunsTo 1
        { sk with ops := pre ++ sub ++ post, ip := sk.ip + pre.size, controlStack := shiftCtrl pre.size sk.controlStack }
        { stepOne sk (sub[sk.ip]'hIpLt) with
          ops := pre ++ sub ++ post,
          ip := (stepOne sk (sub[sk.ip]'hIpLt)).ip + pre.size,
          controlStack := shiftCtrl pre.size (stepOne sk (sub[sk.ip]'hIpLt)).controlStack } :=
      runsTo_step_eq _ _ (sub[sk.ip]'hIpLt) hkErr hBigIp hGet hStepBig
    exact runsTo_trans hPrev hLast

/-- Compositional sequencing theorem (`evalOps_append`):
    If `ops1` executes cleanly from `initStack` to `midStack` in `c1` steps and `ops2`
    executes cleanly from `midStack` to `endStack` in `c2` steps (both `isIpShiftSafe`),
    then `evalOps (ops1 ++ ops2)` executes cleanly to `endStack` in `c1 + c2` steps! -/
theorem evalOps_append {ops1 ops2 : Array Opcode}
    (hsafe1 : ∀ i (hi : i < ops1.size), isIpShiftSafe (ops1[i]'hi) = true)
    (hsafe2 : ∀ i (hi : i < ops2.size), isIpShiftSafe (ops2[i]'hi) = true)
    {initStack midStack endStack midAlt endAlt : List ByteArray}
    {midFn endFn : List (ByteArray × ByteArray)}
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {c1 c2 : Nat}
    (h1 : ∀ k ≤ c1,
      let st0 : VmState := { ops := ops1, ip := 0, codeSep := 0, stack := initStack, altStack := [],
                             controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let sk := stepIter ops1 k st0
      sk.error = none ∧ sk.ops = ops1 ∧ noCallFrames sk.controlStack = true ∧ (k < c1 → sk.ip < ops1.size))
    (h1End : stepIter ops1 c1
              { ops := ops1, ip := 0, codeSep := 0, stack := initStack, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none } =
             { ops := ops1, ip := ops1.size, codeSep := 0, stack := midStack, altStack := midAlt,
               controlStack := [], fnTable := midFn, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (h2 : ∀ k ≤ c2,
      let st0 : VmState := { ops := ops2, ip := 0, codeSep := 0, stack := midStack, altStack := midAlt,
                             controlStack := [], fnTable := midFn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let sk := stepIter ops2 k st0
      sk.error = none ∧ sk.ops = ops2 ∧ noCallFrames sk.controlStack = true ∧ (k < c2 → sk.ip < ops2.size))
    (h2End : stepIter ops2 c2
              { ops := ops2, ip := 0, codeSep := 0, stack := midStack, altStack := midAlt,
                controlStack := [], fnTable := midFn, tx := tx, inputIndex := idx, cfg := cfg, error := none } =
             { ops := ops2, ip := ops2.size, codeSep := 0, stack := endStack, altStack := endAlt,
               controlStack := [], fnTable := endFn, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    {fuel : Nat} (hfuel : c1 + c2 ≤ fuel) :
    evalOps (ops1 ++ ops2) initStack tx idx cfg fuel =
      { ops := ops1 ++ ops2, ip := (ops1 ++ ops2).size, codeSep := 0, stack := endStack,
        altStack := endAlt, controlStack := [], fnTable := endFn, tx := tx, inputIndex := idx,
        cfg := cfg, error := none } := by
  have r1 := runsTo_embed #[] ops1 ops2 hsafe1 c1
    { ops := ops1, ip := 0, codeSep := 0, stack := initStack, altStack := [],
      controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none } h1
  rw [h1End] at r1
  have r2 := runsTo_embed ops1 ops2 #[] hsafe2 c2
    { ops := ops2, ip := 0, codeSep := 0, stack := midStack, altStack := midAlt,
      controlStack := [], fnTable := midFn, tx := tx, inputIndex := idx, cfg := cfg, error := none } h2
  rw [h2End] at r2
  simp only [Array.empty_append, Array.append_empty, Array.size_empty, Nat.add_zero, Nat.zero_add,
    shiftCtrl] at r1 r2
  have hsz : ops2.size + ops1.size = (ops1 ++ ops2).size := by
    rw [Array.size_append, Nat.add_comm]
  rw [hsz] at r2
  exact runsTo_evalOps (runsTo_trans r1 r2) rfl rfl (Nat.lt_irrefl _) hfuel

/-- Opcodes that preserve any untouched bottom stack `frame : List ByteArray`
    (all opcodes except `OP_DEPTH`, `OP_PICK`, `OP_ROLL`, which inspect absolute depth). -/
def isFrameSafeOp : Opcode → Bool
  | .opDepth | .opPick | .opRoll => false
  | _ => true

set_option maxHeartbeats 1200000 in
/-- Single-step stack framing for `stepActive`. -/
theorem stepActive_frame (ops : Array Opcode) (ip cs : Nat)
    (sk as : List ByteArray) (ctrl : List ControlEntry)
    (fn : List (ByteArray × ByteArray)) (tx : Tx) (ii : Nat) (cfg : VmConfig) (err : Option VmError)
    (op : Opcode) (frame : List ByteArray)
    (hsafe : isFrameSafeOp op = true)
    (hok : (stepActive { ops, ip, codeSep := cs, stack := sk, altStack := as, controlStack := ctrl,
                         fnTable := fn, tx, inputIndex := ii, cfg, error := err } op).error = none) :
    stepActive { ops, ip, codeSep := cs, stack := sk ++ frame, altStack := as, controlStack := ctrl,
                 fnTable := fn, tx, inputIndex := ii, cfg, error := err } op =
      { stepActive { ops, ip, codeSep := cs, stack := sk, altStack := as, controlStack := ctrl,
                     fnTable := fn, tx, inputIndex := ii, cfg, error := err } op with
        stack := (stepActive { ops, ip, codeSep := cs, stack := sk, altStack := as, controlStack := ctrl,
                               fnTable := fn, tx, inputIndex := ii, cfg, error := err } op).stack ++ frame } := by
  cases op <;> try (simp [isFrameSafeOp] at hsafe)
  all_goals (
    dsimp only [stepActive, fail, pushChecked, unaryNumOp, binaryNumOp, binaryCmpOp] at hok ⊢
    repeat (first
      | rfl
      | contradiction
      | omega
      | (split at hok <;> simp_all [List.cons_append, fail, Bool.not_eq_true'])
      | (split <;> simp_all [List.cons_append, fail, Bool.not_eq_true'])))

/-- Single-step stack framing (`stepOne_frame`): appending an arbitrary bottom `frame : List ByteArray`
    commutes with `stepOne` for every `isFrameSafeOp` instruction when `st` does not error! -/
theorem stepOne_frame (st : VmState) (op : Opcode) (frame : List ByteArray)
    (hsafe : isFrameSafeOp op = true) (hok : (stepOne st op).error = none) :
    stepOne { st with stack := st.stack ++ frame } op =
      { stepOne st op with stack := (stepOne st op).stack ++ frame } := by
  cases st with | mk ops ip cs sk as ctrl fn tx ii cfg err =>
  dsimp only [stepOne] at hok ⊢
  cases op with
  | opIf | opNotIf =>
    cases hact : executionIsActive ctrl
    · simp [hact]
    · cases sk with
      | nil => simp [hact, fail] at hok
      | cons t r => simp [hact, List.cons_append]
  | opElse | opEndIf =>
    cases ctrl with
    | nil => simp [fail] at hok
    | cons e cr => cases e <;> simp [fail] at hok ⊢
  | opBegin =>
    cases hact : executionIsActive ctrl <;> simp [hact]
  | opUntil =>
    cases ctrl with
    | nil => simp [fail] at hok
    | cons e cr =>
      cases e with
      | cond _ => simp [fail] at hok
      | callFrame _ _ _ => simp [fail] at hok
      | loop sip inact =>
        cases hact : executionIsActive (.loop sip inact :: cr)
        · cases inact <;> simp [hact, fail] at hok ⊢
        · cases sk with
          | nil => simp [hact, fail] at hok
          | cons t r => cases ht : toBool t <;> simp [hact, ht, List.cons_append]
  | _ =>
    cases hact : executionIsActive ctrl
    · simp [hact]
    · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      exact stepActive_frame ops ip cs sk as ctrl fn tx ii cfg err _ frame hsafe hok

/-- Multi-step stack framing (`evalOps_frame`):
    Executing a frame-safe opcode array on `initStack ++ frame` preserves the bottom `frame` verbatim! -/
theorem evalOps_frame {ops : Array Opcode}
    (hsafe : ∀ i (hi : i < ops.size), isFrameSafeOp (ops[i]'hi) = true ∧ ops[i]'hi ≠ .opInvoke)
    {initStack endStack endAlt : List ByteArray} {endFn : List (ByteArray × ByteArray)}
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {cost : Nat}
    (hSteps : ∀ k ≤ cost,
      let st0 : VmState := { ops := ops, ip := 0, codeSep := 0, stack := initStack, altStack := [],
                             controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
      let sk := stepIter ops k st0
      sk.error = none ∧ sk.ops = ops ∧ (k < cost → sk.ip < ops.size))
    (hEnd : stepIter ops cost
              { ops := ops, ip := 0, codeSep := 0, stack := initStack, altStack := [],
                controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none } =
            { ops := ops, ip := ops.size, codeSep := 0, stack := endStack, altStack := endAlt,
              controlStack := [], fnTable := endFn, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (frame : List ByteArray) {fuel : Nat} (hfuel : cost ≤ fuel) :
    evalOps ops (initStack ++ frame) tx idx cfg fuel =
      { ops := ops, ip := ops.size, codeSep := 0, stack := endStack ++ frame, altStack := endAlt,
        controlStack := [], fnTable := endFn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let st0 : VmState := { ops := ops, ip := 0, codeSep := 0, stack := initStack, altStack := [],
                         controlStack := [], fnTable := [], tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hrun : ∀ k ≤ cost,
      let sk := stepIter ops k st0
      RunsTo k { st0 with stack := initStack ++ frame } { sk with stack := sk.stack ++ frame } := by
    intro k
    induction k with
    | zero => intro _; exact runsTo_refl _
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let sm := stepIter ops m st0
      have ⟨hmErr, hmOps, hmIp⟩ := hSteps m (by omega)
      have hmIpLt : sm.ip < ops.size := hmIp (by omega)
      have hNextErr : (stepOne sm (ops[sm.ip]'hmIpLt)).error = none := by
        have h := (hSteps (m + 1) hm).1
        dsimp only [stepIter] at h
        change (if h' : sm.ip < ops.size then stepOne sm (ops[sm.ip]'h') else sm).error = none at h
        rw [dif_pos hmIpLt] at h
        exact h
      have hStepF := stepOne_frame sm (ops[sm.ip]'hmIpLt) frame (hsafe sm.ip hmIpLt).1 hNextErr
      have hIpSm : sm.ip < sm.ops.size := by rw [hmOps]; exact hmIpLt
      have hGetSm : sm.ops[sm.ip]'hIpSm = ops[sm.ip]'hmIpLt := by
        revert hIpSm; rw [hmOps]; intro _; rfl
      have h1 : RunsTo 1 { sm with stack := sm.stack ++ frame }
          { stepOne sm (ops[sm.ip]'hmIpLt) with stack := (stepOne sm (ops[sm.ip]'hmIpLt)).stack ++ frame } :=
        runsTo_step_eq _ _ (ops[sm.ip]'hmIpLt) hmErr hIpSm hGetSm hStepF
      have hnextEq : stepIter ops (m + 1) st0 = stepOne sm (ops[sm.ip]'hmIpLt) := by
        simp [stepIter, hmIpLt, sm]
      rw [hnextEq]
      exact runsTo_trans hprev h1
  have hFinal := hrun cost (Nat.le_refl _)
  rw [hEnd] at hFinal
  exact runsTo_evalOps hFinal rfl rfl (Nat.lt_irrefl _) hfuel

/-! ## Section 8: Fast Single-Step `RunsTo 1` Library (`OkCfg cfg`) -/

section StepLibrary

theorem step1_push (st : VmState) (kind : PushKind) (data : ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .push kind data)
    (hmin : isMinimalPush kind data = true) (hsz : data.data.size ≤ 10000) :
    RunsTo 1 st { st with stack := data :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ (.push kind data) he hip hop
  unfold stepOne stepActive
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin, Bool.not_true, Bool.and_false]
  exact pushChecked_okCfg hcfg hsz st.stack

theorem step1_smallInt (st : VmState) (n : Nat)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSmallInt n) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.ofNat n) :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ (.opSmallInt n) he hip hop
  unfold stepOne stepActive; simp [hact]

theorem step1_op1Negate (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .op1Negate) :
    RunsTo 1 st { st with stack := ByteArray.mk #[0x81] :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .op1Negate he hip hop
  unfold stepOne stepActive; simp [hact]

theorem step1_dup (st : VmState) (a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opDup) (hs : st.stack = a :: r) :
    RunsTo 1 st { st with stack := a :: a :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opDup he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_drop (st : VmState) (a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opDrop) (hs : st.stack = a :: r) :
    RunsTo 1 st { st with stack := r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opDrop he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_2drop (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .op2Drop) (hs : st.stack = b :: a :: r) :
    RunsTo 1 st { st with stack := r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .op2Drop he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_2dup (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .op2Dup) (hs : st.stack = b :: a :: r) :
    RunsTo 1 st { st with stack := b :: a :: b :: a :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .op2Dup he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_swap (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSwap) (hs : st.stack = b :: a :: r) :
    RunsTo 1 st { st with stack := a :: b :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opSwap he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_over (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOver) (hs : st.stack = b :: a :: r) :
    RunsTo 1 st { st with stack := a :: b :: a :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOver he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_nip (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNip) (hs : st.stack = b :: a :: r) :
    RunsTo 1 st { st with stack := b :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opNip he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_tuck (st : VmState) (b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opTuck) (hs : st.stack = b :: a :: r) :
    RunsTo 1 st { st with stack := b :: a :: b :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opTuck he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_rot (st : VmState) (c b a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opRot) (hs : st.stack = c :: b :: a :: r) :
    RunsTo 1 st { st with stack := a :: c :: b :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opRot he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_toAltStack (st : VmState) (a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opToAltStack) (hs : st.stack = a :: r) :
    RunsTo 1 st { st with stack := r, altStack := a :: st.altStack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opToAltStack he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_fromAltStack (st : VmState) (a : ByteArray) (ar : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opFromAltStack) (ha : st.altStack = a :: ar) :
    RunsTo 1 st { st with stack := a :: st.stack, altStack := ar, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opFromAltStack he hip hop; unfold stepOne stepActive; simp [hact, ha]

theorem step1_pick (st : VmState) (n : Nat) (item : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opPick)
    (hn : FitsNum (Int.ofNat n)) (hs : st.stack = encodeScriptNum (Int.ofNat n) :: r)
    (hget : r[n]? = some item) :
    RunsTo 1 st { st with stack := item :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opPick he hip hop
  unfold stepOne stepActive
  have hneg : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.ofNat_nonneg n)
  have hdec := decodeNum_okCfg_encode hcfg hn
  have hto : (Int.ofNat n).toNat = n := rfl
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hget]

theorem step1_roll (st : VmState) (n : Nat) (item : ByteArray) (r r' : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opRoll)
    (hn : FitsNum (Int.ofNat n)) (hs : st.stack = encodeScriptNum (Int.ofNat n) :: r)
    (hrem : removeAt n r = some (item, r')) :
    RunsTo 1 st { st with stack := item :: r', ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opRoll he hip hop
  unfold stepOne stepActive
  have hneg : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.ofNat_nonneg n)
  have hdec := decodeNum_okCfg_encode hcfg hn
  have hto : (Int.ofNat n).toNat = n := rfl
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hrem]

theorem step1_depth (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opDepth) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.ofNat st.stack.length) :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opDepth he hip hop; unfold stepOne stepActive; simp [hact]

theorem step1_size (st : VmState) (a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSize) (hs : st.stack = a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.ofNat a.size) :: a :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opSize he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_cat (st : VmState) (a b : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opCat) (hs : st.stack = b :: a :: r)
    (hsz : (a ++ b).data.size ≤ 10000) :
    RunsTo 1 st { st with stack := (a ++ b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opCat he hip hop
  unfold stepOne stepActive
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
  exact pushChecked_okCfg hcfg hsz r

theorem step1_split (st : VmState) (k : Nat) (item : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSplit)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: item :: r)
    (hle : k ≤ item.size) :
    RunsTo 1 st { st with stack := item.extract k item.size :: item.extract 0 k :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opSplit he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have h1 : (decide (Int.ofNat k < 0) || decide (k > item.size)) = false := by
    have : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
    have : ¬ (k > item.size) := by omega
    simp [*]
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hto, h1]

theorem step1_bin2num (st : VmState) (bs : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opBin2Num) (hs : st.stack = bs :: r)
    (hsz : bs.data.size ≤ 10000) (hfit : FitsNum (decodeScriptNum bs)) :
    RunsTo 1 st { st with stack := encodeScriptNum (decodeScriptNum bs) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opBin2Num he hip hop
  unfold stepOne stepActive
  simp [hact, hs, decodeNum_okCfg_nonminimal hcfg hsz, encodeNumChecked_okCfg hcfg hfit]

theorem step1_num2bin (st : VmState) (len : Nat) (z : Int) (out : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNum2Bin)
    (hlenFit : FitsNum (Int.ofNat len)) (hlenMax : len ≤ 10000) (hz : FitsNum z)
    (hs : st.stack = encodeScriptNum (Int.ofNat len) :: encodeScriptNum z :: r)
    (hpad : padScriptNum (encodeScriptNum z) len = some out) :
    RunsTo 1 st { st with stack := out :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opNum2Bin he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hlenFit
  have hto : (Int.ofNat len).toNat = len := rfl
  have hneg : ¬ (Int.ofNat len < 0) := Int.not_lt.mpr (Int.ofNat_nonneg len)
  have hmax : (st.cfg.maxStackItemLength != 0 && len > st.cfg.maxStackItemLength) = false := by
    rcases hcfg.2.1 with h0 | hle
    · simp [h0]
    · have : ¬ (len > st.cfg.maxStackItemLength) := by omega
      simp [this]
  have hd : decodeNum st.cfg (encodeScriptNum z) false st.cfg.maxStackItemLength = .ok z := by
    rw [decodeNum_okCfg_nonminimal hcfg hz, decode_encode_id z]
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs,
    hdec, hneg, hto, hmax, hd, hpad]

theorem step1_add (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opAdd)
    (ha : FitsNum a) (hb : FitsNum b) (hab : FitsNum (a + b))
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (a + b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opAdd he hip hop
  unfold stepOne stepActive binaryNumOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb, encodeNumChecked_okCfg hcfg hab]

theorem step1_sub (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSub)
    (ha : FitsNum a) (hb : FitsNum b) (hab : FitsNum (a - b))
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (a - b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opSub he hip hop
  unfold stepOne stepActive binaryNumOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb, encodeNumChecked_okCfg hcfg hab]

theorem step1_mul (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opMul)
    (ha : FitsNum a) (hb : FitsNum b) (hab : FitsNum (a * b))
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (a * b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opMul he hip hop
  unfold stepOne stepActive binaryNumOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb, encodeNumChecked_okCfg hcfg hab]

theorem step1_mod (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opMod)
    (ha : FitsNum a) (hb : FitsNum b) (hbne : b ≠ 0) (hm : FitsNum (Int.tmod a b))
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.tmod a b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opMod he hip hop
  unfold stepOne stepActive
  have hne : (b == 0) = false := beq_false_of_ne hbne
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb, hne, encodeNumChecked_okCfg hcfg hm]

theorem step1_lshiftnum (st : VmState) (x : Int) (s : Nat) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opLShiftNum)
    (hx : FitsNum x) (hsFit : FitsNum (Int.ofNat s)) (hsMax : s ≤ 80000)
    (hres : FitsNum (x * Int.ofNat (2 ^ s)))
    (hs : st.stack = encodeScriptNum (Int.ofNat s) :: encodeScriptNum x :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (x * Int.ofNat (2 ^ s)) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opLShiftNum he hip hop
  unfold stepOne stepActive
  have hdecS := decodeNum_okCfg_encode hcfg hsFit
  have hdecX := decodeNum_okCfg_encode hcfg hx
  have hto : (Int.ofNat s).toNat = s := rfl
  have hneg : ¬ (Int.ofNat s < 0) := Int.not_lt.mpr (Int.ofNat_nonneg s)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs,
    hdecS, hdecX, hneg, hto]
  by_cases hx0 : x = 0
  · subst hx0; simp; rfl
  · have hxne : (x == 0) = false := beq_false_of_ne hx0
    have hmax : (st.cfg.maxStackItemLength != 0 && s > st.cfg.maxStackItemLength * 8) = false := by
      rcases hcfg.2.1 with h0 | hle
      · simp [h0]
      · have : ¬ (s > st.cfg.maxStackItemLength * 8) := by omega
        simp [this]
    simp only [hxne, Bool.false_eq_true, ↓reduceIte, hmax, encodeNumChecked_okCfg_stackMax hcfg hres]

theorem step1_rshiftnum (st : VmState) (x : Int) (s : Nat) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opRShiftNum)
    (hx : FitsNum x) (hsFit : FitsNum (Int.ofNat s)) (hxNonneg : 0 ≤ x)
    (hres : FitsNum (Int.fdiv x (Int.ofNat (2 ^ s))))
    (hs : st.stack = encodeScriptNum (Int.ofNat s) :: encodeScriptNum x :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.fdiv x (Int.ofNat (2 ^ s))) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opRShiftNum he hip hop
  unfold stepOne stepActive
  have hdecS := decodeNum_okCfg_encode hcfg hsFit
  have hdecX := decodeNum_okCfg_encode hcfg hx
  have hto : (Int.ofNat s).toNat = s := rfl
  have hneg : ¬ (Int.ofNat s < 0) := Int.not_lt.mpr (Int.ofNat_nonneg s)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs,
    hdecS, hdecX, hneg, hto]
  by_cases hx0 : x = 0
  · subst hx0
    have hf0 : Int.fdiv 0 (Int.ofNat (2 ^ s)) = 0 := by simp [Int.fdiv]
    rw [hf0]; simp; rfl
  · have hxne : (x == 0) = false := beq_false_of_ne hx0
    simp only [hxne, Bool.false_eq_true, ↓reduceIte]
    by_cases hbig : s > (encodeScriptNum x).size * 8
    · simp only [hbig, ↓reduceIte]
      have hxn : ¬ (x < 0) := by omega
      have hpow : x < Int.ofNat (2 ^ s) := by
        have hlen : x.natAbs < 256 ^ (encodeScriptNum x).data.size := by
          cases x with
          | ofNat n =>
            have hdn : decodeScriptNum (encodeScriptNum (Int.ofNat n)) = Int.ofNat n := decode_encode_id _
            unfold decodeScriptNum decodeScriptNumBytes at hdn
            have hle : ∀ (l : List UInt8), decodeNatLE (splitSign l).2 < 256 ^ l.length := by
              intro l; induction l with
              | nil => simp [splitSign, decodeNatLE]
              | cons b tl ihl =>
                cases tl with
                | nil =>
                  simp only [splitSign, decodeNatLE, List.length_singleton, Nat.pow_one]
                  have : (UInt8.ofNat (b.toNat % 128)).toNat < 128 := by
                    change (b.toNat % 128) % 256 < 128; omega
                  omega
                | cons b' tl' =>
                  simp only [splitSign, decodeNatLE, List.length_cons] at ihl ⊢
                  have hb : b.toNat < 256 := b.toNat_lt
                  have hp : 256 ^ (tl'.length + 1 + 1) = 256 * 256 ^ (tl'.length + 1) := by
                    rw [Nat.pow_succ, Nat.mul_comm]
                  rw [hp]; omega
            have hbound := hle (encodeScriptNum (Int.ofNat n)).data.toList
            simp only [Array.length_toList] at hbound
            have hna : (Int.ofNat n).natAbs = n := rfl
            rw [hna]
            by_cases hneg' : (splitSign (encodeScriptNum (Int.ofNat n)).data.toList).1
            · simp only [hneg', ↓reduceIte] at hdn
              have : (n : Int) ≤ 0 := by omega
              omega
            · simp only [hneg', Bool.false_eq_true, ↓reduceIte] at hdn
              have : decodeNatLE (splitSign (encodeScriptNum (Int.ofNat n)).data.toList).2 = n := by omega
              omega
          | negSucc _ => omega
        have hpow2 : 256 ^ (encodeScriptNum x).data.size = 2 ^ ((encodeScriptNum x).data.size * 8) := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.mul_comm]
        have hlt2 : 2 ^ ((encodeScriptNum x).data.size * 8) < 2 ^ s :=
          Nat.pow_lt_pow_right (by decide) hbig
        change x < (2 ^ s : Nat)
        omega
      have hfdiv0 : Int.fdiv x (Int.ofNat (2 ^ s)) = 0 := by
        cases x with
        | ofNat n =>
          have hnlt : n < 2 ^ s := Int.ofNat_lt.mp hpow
          cases n with
          | zero => simp [Int.fdiv]
          | succ m =>
            change Int.ofNat ((m + 1) / (2 ^ s)) = 0
            rw [Nat.div_eq_of_lt hnlt]; rfl
        | negSucc _ => omega
      simp only [hxn, ↓reduceIte, hfdiv0]
    · simp only [hbig, ↓reduceIte, encodeNumChecked_okCfg_stackMax hcfg hres]

theorem step1_max (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opMax)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (if a > b then a else b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opMax he hip hop
  unfold stepOne stepActive binaryNumOp
  have hfit : FitsNum (if a > b then a else b) := by split <;> assumption
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb, encodeNumChecked_okCfg hcfg hfit]

theorem step1_min (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opMin)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (if a < b then a else b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opMin he hip hop
  unfold stepOne stepActive binaryNumOp
  have hfit : FitsNum (if a < b then a else b) := by split <;> assumption
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb, encodeNumChecked_okCfg hcfg hfit]

theorem step1_lt (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opLessThan)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeBool (decide (a < b)) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opLessThan he hip hop
  unfold stepOne stepActive binaryCmpOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]

theorem step1_verify (st : VmState) (top : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opVerify)
    (hs : st.stack = top :: r) (ht : toBool top = true) :
    RunsTo 1 st { st with stack := r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opVerify he hip hop
  unfold stepOne stepActive; simp [hact, hs, ht]

theorem step1_equalVerify (st : VmState) (a b : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opEqualVerify)
    (hs : st.stack = b :: a :: r) (hab : a = b) :
    RunsTo 1 st { st with stack := r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opEqualVerify he hip hop
  unfold stepOne stepActive; subst hab; simp [hact, hs]

theorem step1_numEqualVerify (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNumEqualVerify)
    (ha : FitsNum a) (hb : FitsNum b) (hab : a = b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opNumEqualVerify he hip hop
  unfold stepOne stepActive; subst hab
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha]

theorem step1_1add (st : VmState) (a : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .op1Add)
    (ha : FitsNum a) (ha1 : FitsNum (a + 1)) (hs : st.stack = encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (a + 1) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .op1Add he hip hop
  unfold stepOne stepActive unaryNumOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, encodeNumChecked_okCfg hcfg ha1]

theorem step1_1sub (st : VmState) (a : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .op1Sub)
    (ha : FitsNum a) (ha1 : FitsNum (a - 1)) (hs : st.stack = encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (a - 1) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .op1Sub he hip hop
  unfold stepOne stepActive unaryNumOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, encodeNumChecked_okCfg hcfg ha1]

theorem step1_not (st : VmState) (a : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNot)
    (ha : FitsNum a) (hs : st.stack = encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeScriptNum (if a == 0 then 1 else 0) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opNot he hip hop
  unfold stepOne stepActive unaryNumOp
  have hfit : FitsNum (if a == 0 then (1 : Int) else 0) := by
    by_cases h : a == 0 <;> simp [h, FitsNum, encodeScriptNum, encodeScriptNumBytes, attachSign, encodeNatLE]
  have hdec := decodeNum_okCfg_encode hcfg ha
  have henc := encodeNumChecked_okCfg hcfg hfit
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, henc]

theorem step1_numEqual (st : VmState) (a b : Int) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNumEqual)
    (ha : FitsNum a) (hb : FitsNum b)
    (hs : st.stack = encodeScriptNum b :: encodeScriptNum a :: r) :
    RunsTo 1 st { st with stack := encodeBool (a == b) :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opNumEqual he hip hop
  unfold stepOne stepActive binaryCmpOp
  simp [hact, hs, decodeNum_okCfg_encode hcfg ha, decodeNum_okCfg_encode hcfg hb]

theorem step1_sha256 (st : VmState) (a : ByteArray) (r : List ByteArray)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSha256) (hs : st.stack = a :: r) :
    RunsTo 1 st { st with stack := Sha256.sha256 a :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opSha256 he hip hop; unfold stepOne stepActive; simp [hact, hs]

theorem step1_inputIndex (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInputIndex) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.ofNat st.inputIndex) :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opInputIndex he hip hop; unfold stepOne stepActive; simp [hact]

theorem step1_txOutputCount (st : VmState)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opTxOutputCount) :
    RunsTo 1 st { st with stack := encodeScriptNum (Int.ofNat st.tx.outputs.size) :: st.stack, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opTxOutputCount he hip hop; unfold stepOne stepActive; simp [hact]

theorem step1_inputBytecode (st : VmState) (k : Nat) (inp : TxInput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInputBytecode)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r)
    (hinp : st.tx.inputs[k]? = some inp) (hsz : inp.unlockingBytecode.data.size ≤ 10000) :
    RunsTo 1 st { st with stack := inp.unlockingBytecode :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opInputBytecode he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have hneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hinp]
  exact pushChecked_okCfg hcfg hsz r

theorem step1_outputValue (st : VmState) (k : Nat) (out : TxOutput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOutputValue)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r)
    (hout : st.tx.outputs[k]? = some out) :
    RunsTo 1 st { st with stack := encodeScriptNum out.valueSatoshis :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOutputValue he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have hneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hout]

theorem step1_outputTokenCategory (st : VmState) (k : Nat) (out : TxOutput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOutputTokenCategory)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r)
    (hout : st.tx.outputs[k]? = some out) :
    RunsTo 1 st { st with stack := encodeTokenCategory out.token :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOutputTokenCategory he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have hneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hout]

theorem step1_outputTokenCommitment (st : VmState) (k : Nat) (out : TxOutput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOutputTokenCommitment)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r)
    (hout : st.tx.outputs[k]? = some out) (hsz : (encodeTokenCommitment out.token).data.size ≤ 10000) :
    RunsTo 1 st { st with stack := encodeTokenCommitment out.token :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOutputTokenCommitment he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have hneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hout]
  exact pushChecked_okCfg hcfg hsz r

theorem step1_outputTokenAmount (st : VmState) (k : Nat) (out : TxOutput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOutputTokenAmount)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r)
    (hout : st.tx.outputs[k]? = some out) :
    RunsTo 1 st { st with stack := encodeTokenAmount out.token :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOutputTokenAmount he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have hneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hout]

theorem step1_outputBytecode (st : VmState) (k : Nat) (out : TxOutput) (r : List ByteArray)
    (he : st.error = none) (hcfg : OkCfg st.cfg) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opOutputBytecode)
    (hk : FitsNum (Int.ofNat k)) (hs : st.stack = encodeScriptNum (Int.ofNat k) :: r)
    (hout : st.tx.outputs[k]? = some out) (hsz : out.lockingBytecode.data.size ≤ 10000) :
    RunsTo 1 st { st with stack := out.lockingBytecode :: r, ip := st.ip + 1 } := by
  apply runsTo_step_eq st _ .opOutputBytecode he hip hop
  unfold stepOne stepActive
  have hdec := decodeNum_okCfg_encode hcfg hk
  have hto : (Int.ofNat k).toNat = k := rfl
  have hneg : ¬ (Int.ofNat k < 0) := Int.not_lt.mpr (Int.ofNat_nonneg k)
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, hdec, hneg, hto, hout]
  exact pushChecked_okCfg hcfg hsz r

end StepLibrary

end CashVM.Hoare
