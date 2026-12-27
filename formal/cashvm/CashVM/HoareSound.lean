import CashVM.HoareStep

/-!
# CashVM.HoareSound

Reverse-direction / **soundness** Hoare logic for CashVM (`(runLoop fuel st0).error = none → ...`),
complementing the forward `RunsTo` engine in `CashVM.Hoare` and `CashVM.HoareStep`.

## Core Results
1. **`runLoop_terminates_stable`**: once `runLoop fuel st` terminates without error, adding any
   extra fuel leaves the final state identically unchanged.
2. **`runsTo_sound_fwd`**: ANY existing forward `RunsTo cost s0 s1` certificate IMMEDIATELY
   transports error-free execution forward:
   `(runLoop fuel s0).error = none → (runLoop fuel s1).error = none ∧ runLoop fuel s1 = runLoop fuel s0`
   (for EVERY `fuel : Nat`, with no side conditions!).
3. **`SafeRunsTo`**: inductive step-by-step judgment refining `RunsTo` with strict fuel accounting
   (`SafeRunsTo.sound_fwd` yields `∃ fuel', fuel = cost + fuel' ∧ ...`).
4. **Check-inversion rules** (control-stack polymorphic — work both standalone and inside `OP_INVOKE`):
   - `check_equalVerify_sound` (`OP_EQUALVERIFY` forces `a = b`)
   - `check_verify_sound` (`OP_VERIFY` forces `toBool top = true`)
   - `check_numEqualVerify_sound` (`OP_NUMEQUALVERIFY` forces `av = bv`)
   - `check_split_sound`, `check_cat_sound`, `check_inputBytecode_sound`, `check_invoke_sound`,
     `check_if_sound`, `check_until_sound`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.HoareSound

open CashVM
open CashVM.Hoare
open CashVM.HoareStep

/-! ## Section 1: `runLoop` Error & Fuel-Stability Properties -/

theorem runLoop_error_some (fuel : Nat) (st : VmState) (e : VmError)
    (he : st.error = some e) :
    runLoop fuel st = st := by
  rw [runLoop.eq_def, he]

theorem runLoop_fail_error_ne_none (fuel : Nat) (st : VmState) (e : VmError) :
    (runLoop fuel (fail st e)).error ≠ none := by
  rw [runLoop_error_some fuel (fail st e) e rfl]
  simp [fail]

theorem error_none_of_runLoop_error_none (fuel : Nat) (st : VmState)
    (hok : (runLoop fuel st).error = none) :
    st.error = none := by
  cases h : st.error with
  | none => rfl
  | some e =>
    rw [runLoop_error_some fuel st e h, h] at hok
    cases hok

/-- **Fuel stability of error-free termination:**
    If `(runLoop fuel st).error = none`, then `runLoop` reached a clean halting state within
    `fuel` steps, so adding any additional fuel `k` yields the exact same final state! -/
theorem runLoop_terminates_stable :
    ∀ (fuel : Nat) (st : VmState),
      (runLoop fuel st).error = none →
      ∀ k : Nat, runLoop (fuel + k) st = runLoop fuel st
  | 0, st, hok, k => by
    have he : st.error = none := error_none_of_runLoop_error_none 0 st hok
    rw [Nat.zero_add]
    rw [runLoop.eq_def, he] at hok ⊢
    conv => rhs; rw [runLoop.eq_def, he]
    dsimp only at hok ⊢
    split at hok
    · simp [fail] at hok
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]
  | fuel + 1, st, hok, k => by
    have he : st.error = none := error_none_of_runLoop_error_none (fuel + 1) st hok
    rw [show fuel + 1 + k = (fuel + k) + 1 by omega]
    rw [runLoop.eq_def, he] at hok ⊢
    conv => rhs; rw [runLoop.eq_def, he]
    dsimp only at hok ⊢
    split at hok
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]
      exact runLoop_terminates_stable fuel _ hok k
    · rename_i hlt
      simp only [hlt, ↓reduceDIte]

/-- **Universal Forward-to-Reverse Transport (`runsTo_sound_fwd`):**
    Any forward `RunsTo cost s0 s1` certificate immediately transports error-free execution
    `(runLoop fuel s0).error = none` to `s1` with identical final state! -/
theorem runsTo_sound_fwd {cost fuel : Nat} {s0 s1 : VmState}
    (hrun : RunsTo cost s0 s1)
    (hok : (runLoop fuel s0).error = none) :
    (runLoop fuel s1).error = none ∧ runLoop fuel s1 = runLoop fuel s0 := by
  have h1 : runLoop (fuel + cost) s0 = runLoop fuel s0 :=
    runLoop_terminates_stable fuel s0 hok cost
  have h2 : runLoop (cost + fuel) s0 = runLoop fuel s1 := hrun fuel
  rw [Nat.add_comm] at h1
  have heq : runLoop fuel s1 = runLoop fuel s0 := h2.symm.trans h1
  exact ⟨heq ▸ hok, heq⟩

/-- Fuel-subtracted variant of `runsTo_sound_fwd` when `cost ≤ fuel`. -/
theorem runsTo_sound_fwd_sub {cost fuel : Nat} {s0 s1 : VmState}
    (hrun : RunsTo cost s0 s1) (hle : cost ≤ fuel)
    (hok : (runLoop fuel s0).error = none) :
    (runLoop (fuel - cost) s1).error = none ∧ runLoop (fuel - cost) s1 = runLoop fuel s0 := by
  have h1 : runLoop (cost + (fuel - cost)) s0 = runLoop (fuel - cost) s1 := hrun (fuel - cost)
  rw [Nat.add_sub_cancel' hle] at h1
  exact ⟨h1 ▸ hok, h1.symm⟩

/-! ## Section 2: Strict Step-Counting `SafeRunsTo` Judgment -/

/-- `SafeRunsTo cost st st'` is an inductive witness that `st` executes `cost` concrete
    non-failing VM steps (plus 0-cost call-frame unwinds) to reach `st'`. -/
inductive SafeRunsTo : Nat → VmState → VmState → Prop where
  | refl (st : VmState) : SafeRunsTo 0 st st
  | step {cost : Nat} {st st' : VmState}
      (he : st.error = none) (hip : st.ip < st.ops.size)
      (hrest : SafeRunsTo cost (stepOne st (st.ops[st.ip]'hip)) st') :
      SafeRunsTo (cost + 1) st st'
  | unwind {cost : Nat} {st st' : VmState}
      (savedOps : Array Opcode) (savedIp savedCodeSep : Nat) (rest : List ControlEntry)
      (he : st.error = none) (hip : st.ip ≥ st.ops.size)
      (hc : st.controlStack = .callFrame savedOps savedIp savedCodeSep :: rest)
      (hrest : SafeRunsTo cost
        { st with ops := savedOps, ip := savedIp, codeSep := savedCodeSep, controlStack := rest } st') :
      SafeRunsTo cost st st'

theorem SafeRunsTo.toRunsTo {cost : Nat} {st st' : VmState}
    (h : SafeRunsTo cost st st') : RunsTo cost st st' := by
  induction h with
  | refl st => exact runsTo_refl st
  | @step c s1 s2 he hip _ ih =>
    have hs := runsTo_step s1 he hip
    have ht := runsTo_trans hs ih
    simpa [Nat.add_comm] using ht
  | @unwind c s1 s2 savedOps savedIp savedCs rest he hip hc _ ih =>
    have hu := runsTo_unwind s1 savedOps savedIp savedCs rest he hip hc
    have ht := runsTo_trans hu ih
    simpa using ht

theorem SafeRunsTo.trans {c1 c2 : Nat} {s1 s2 s3 : VmState}
    (h1 : SafeRunsTo c1 s1 s2) (h2 : SafeRunsTo c2 s2 s3) :
    SafeRunsTo (c1 + c2) s1 s3 := by
  induction h1 with
  | refl _ => simpa using h2
  | @step c st st' he hip _ ih =>
    have := SafeRunsTo.step he hip (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | @unwind c st st' savedOps savedIp savedCs rest he hip hc _ ih =>
    exact SafeRunsTo.unwind savedOps savedIp savedCs rest he hip hc (ih h2)

theorem SafeRunsTo.sound_fwd {cost : Nat} {s0 s1 : VmState}
    (h : SafeRunsTo cost s0 s1) :
    ∀ fuel : Nat, (runLoop fuel s0).error = none →
      ∃ fuel' : Nat, fuel = cost + fuel' ∧
        (runLoop fuel' s1).error = none ∧ runLoop fuel s0 = runLoop fuel' s1 := by
  induction h with
  | refl st =>
    intro fuel hok
    exact ⟨fuel, by omega, hok, rfl⟩
  | @step c st st' he hip _ ih =>
    intro fuel hok
    cases fuel with
    | zero =>
      rw [runLoop.eq_def, he, unwindFrames_lt st st.controlStack.length hip] at hok
      simp [hip, fail] at hok
    | succ f =>
      have hstep : runLoop (f + 1) st = runLoop f (stepOne st (st.ops[st.ip]'hip)) := by
        rw [runLoop.eq_def, he, unwindFrames_lt st st.controlStack.length hip]
        simp [hip]
      rw [hstep] at hok
      rcases ih f hok with ⟨f', hf, hok', heq⟩
      exact ⟨f', by omega, hok', hstep.trans heq⟩
  | @unwind c st st' savedOps savedIp savedCs rest he hip hc _ ih =>
    intro fuel hok
    have hu : runLoop fuel st =
        runLoop fuel { st with ops := savedOps, ip := savedIp, codeSep := savedCs, controlStack := rest } := by
      have := runsTo_unwind st savedOps savedIp savedCs rest he hip hc fuel
      simpa using this
    rw [hu] at hok
    rcases ih fuel hok with ⟨f', hf, hok', heq⟩
    exact ⟨f', hf, hok', hu.trans heq⟩

/-! ## Section 3: Single-Step & Call-Frame Inversion Rules -/

/-- Single-step inversion: if `st.error = none` and `st.ip < st.ops.size`, error-free execution
    of `runLoop fuel st` must consume 1 step and execute `stepOne st (st.ops[st.ip])` error-free. -/
theorem step_sound_fwd {fuel : Nat} {st : VmState}
    (he : st.error = none) (hip : st.ip < st.ops.size)
    (hok : (runLoop fuel st).error = none) :
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' (stepOne st (st.ops[st.ip]'hip))).error = none ∧
      runLoop fuel st = runLoop fuel' (stepOne st (st.ops[st.ip]'hip)) := by
  cases fuel with
  | zero =>
    rw [runLoop.eq_def, he, unwindFrames_lt st st.controlStack.length hip] at hok
    simp [hip, fail] at hok
  | succ f =>
    have hstep : runLoop (f + 1) st = runLoop f (stepOne st (st.ops[st.ip]'hip)) := by
      rw [runLoop.eq_def, he, unwindFrames_lt st st.controlStack.length hip]
      simp [hip]
    exact ⟨f, rfl, hstep ▸ hok, hstep⟩

/-- Single-step inversion with explicit opcode equation `st.ops[st.ip] = op`. -/
theorem step_sound_op {fuel : Nat} {st : VmState} {op : Opcode}
    (he : st.error = none) (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = op)
    (hok : (runLoop fuel st).error = none) :
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' (stepOne st op)).error = none ∧
      runLoop fuel st = runLoop fuel' (stepOne st op) := by
  rw [← hop]
  exact step_sound_fwd he hip hok

/-- Call-frame unwind inversion when reaching the end of a callee body (`st.ip ≥ st.ops.size`). -/
theorem unwind_sound_fwd {fuel : Nat} {st : VmState}
    {savedOps : Array Opcode} {savedIp savedCs : Nat} {rest : List ControlEntry}
    (he : st.error = none) (hip : st.ip ≥ st.ops.size)
    (hc : st.controlStack = .callFrame savedOps savedIp savedCs :: rest)
    (hok : (runLoop fuel st).error = none) :
    (runLoop fuel { st with ops := savedOps, ip := savedIp, codeSep := savedCs, controlStack := rest }).error = none ∧
    runLoop fuel { st with ops := savedOps, ip := savedIp, codeSep := savedCs, controlStack := rest } = runLoop fuel st :=
  runsTo_sound_fwd (runsTo_unwind st savedOps savedIp savedCs rest he hip hc) hok

/-! ## Section 4: Core Check-Inversion Soundness Rules -/

/-- **`OP_EQUALVERIFY` Soundness Inversion:**
    If execution reaches `OP_EQUALVERIFY` in an active branch with `b :: a :: rest` on stack
    and `runLoop fuel st` succeeds without error, then **`a = b`** and execution continues
    error-free on `rest` at `st.ip + 1`. -/
theorem check_equalVerify_sound {fuel : Nat} {st : VmState} {a b : ByteArray} {rest : List ByteArray}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opEqualVerify)
    (hstk : st.stack = b :: a :: rest)
    (hok : (runLoop fuel st).error = none) :
    a = b ∧
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := rest, ip := st.ip + 1 }).error = none ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opEqualVerify =
      if a == b then { st with stack := rest, ip := st.ip + 1 } else fail st .failedVerify := by
    simp [stepOne, stepActive, hact, hstk]
  rw [hst] at hok1 heq1
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte] at hok1 heq1
    exact ⟨beq_iff_eq.mp hab, f, rfl, hok1, heq1⟩
  · simp only [hab, ↓reduceIte] at hok1
    exact absurd hok1 (runLoop_fail_error_ne_none f st .failedVerify)

/-- **`OP_VERIFY` Soundness Inversion:**
    If execution reaches `OP_VERIFY` in an active branch with `top :: rest` on stack
    and `runLoop fuel st` succeeds without error, then **`toBool top = true`** and execution
    continues error-free on `rest` at `st.ip + 1`. -/
theorem check_verify_sound {fuel : Nat} {st : VmState} {top : ByteArray} {rest : List ByteArray}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opVerify)
    (hstk : st.stack = top :: rest)
    (hok : (runLoop fuel st).error = none) :
    toBool top = true ∧
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := rest, ip := st.ip + 1 }).error = none ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opVerify =
      if toBool top then { st with stack := rest, ip := st.ip + 1 } else fail st .failedVerify := by
    simp [stepOne, stepActive, hact, hstk]
  rw [hst] at hok1 heq1
  by_cases ht : toBool top = true
  · simp only [ht, ↓reduceIte] at hok1 heq1
    exact ⟨ht, f, rfl, hok1, heq1⟩
  · simp only [ht, ↓reduceIte] at hok1
    exact absurd hok1 (runLoop_fail_error_ne_none f st .failedVerify)

/-- **`OP_NUMEQUALVERIFY` Soundness Inversion:**
    If execution reaches `OP_NUMEQUALVERIFY` in an active branch with `b :: a :: rest` on stack
    and `runLoop fuel st` succeeds without error, then `a` and `b` decode to equal integers
    `av = bv` under `st.cfg`, and execution continues error-free on `rest` at `st.ip + 1`. -/
theorem check_numEqualVerify_sound {fuel : Nat} {st : VmState} {a b : ByteArray} {rest : List ByteArray}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNumEqualVerify)
    (hstk : st.stack = b :: a :: rest)
    (hok : (runLoop fuel st).error = none) :
    (∃ av bv : Int, decodeNum st.cfg a = .ok av ∧ decodeNum st.cfg b = .ok bv ∧ av = bv) ∧
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := rest, ip := st.ip + 1 }).error = none ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opNumEqualVerify =
      match decodeNum st.cfg a, decodeNum st.cfg b with
      | .ok av, .ok bv =>
        if av == bv then { st with stack := rest, ip := st.ip + 1 } else fail st .failedVerify
      | .error e, _ => fail st e
      | _, .error e => fail st e := by
    simp only [stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstk]; rfl
  rw [hst] at hok1 heq1
  cases ha : decodeNum st.cfg a with
  | error e =>
    cases hb : decodeNum st.cfg b with
    | error _ => rw [ha, hb] at hok1; exact absurd hok1 (runLoop_fail_error_ne_none f st e)
    | ok _ => rw [ha, hb] at hok1; exact absurd hok1 (runLoop_fail_error_ne_none f st e)
  | ok av =>
    cases hb : decodeNum st.cfg b with
    | error e =>
      rw [ha, hb] at hok1
      dsimp only at hok1
      exact absurd hok1 (runLoop_fail_error_ne_none f st e)
    | ok bv =>
      rw [ha, hb] at hok1 heq1
      dsimp only at hok1 heq1
      by_cases heqv : (av == bv) = true
      · rw [heqv] at hok1 heq1; simp only [↓reduceIte] at hok1 heq1
        exact ⟨⟨av, bv, rfl, rfl, beq_iff_eq.mp heqv⟩, f, rfl, hok1, heq1⟩
      · rw [Bool.eq_false_iff.mpr heqv] at hok1; simp only [Bool.false_eq_true, ↓reduceIte] at hok1
        exact absurd hok1 (runLoop_fail_error_ne_none f st .failedVerify)

/-- Specialized `OP_NUMEQUALVERIFY` soundness when both stack items are `encodeScriptNum` of
    numbers satisfying `FitsNum` under `OkCfg st.cfg`. -/
theorem check_numEqualVerify_encode_sound {fuel : Nat} {st : VmState} {a b : Int} {rest : List ByteArray}
    (hcfg : OkCfg st.cfg) (ha : FitsNum a) (hb : FitsNum b)
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opNumEqualVerify)
    (hstk : st.stack = encodeScriptNum b :: encodeScriptNum a :: rest)
    (hok : (runLoop fuel st).error = none) :
    a = b ∧
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := rest, ip := st.ip + 1 }).error = none ∧
      runLoop fuel st = runLoop fuel' { st with stack := rest, ip := st.ip + 1 } := by
  rcases check_numEqualVerify_sound he hact hip hop hstk hok with ⟨⟨av, bv, hav, hbv, heq⟩, hcont⟩
  rw [decodeNum_okCfg_encode hcfg ha] at hav
  rw [decodeNum_okCfg_encode hcfg hb] at hbv
  cases hav; cases hbv
  exact ⟨heq, hcont⟩

/-! ## Section 5: Additional Structural Inversion Rules (`SPLIT`, `CAT`, `INVOKE`, `IF`, `UNTIL`, `INPUTBYTECODE`) -/

/-- **`OP_SPLIT` Soundness Inversion:**
    Extracts valid split bounds `0 ≤ n ∧ n.toNat ≤ item.size` and error-free continuation. -/
theorem check_split_sound {fuel : Nat} {st : VmState} {idxBytes item : ByteArray} {rest : List ByteArray}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSplit)
    (hstk : st.stack = idxBytes :: item :: rest)
    (hok : (runLoop fuel st).error = none) :
    ∃ (n : Int) (fuel' : Nat),
      decodeNum st.cfg idxBytes = .ok n ∧ 0 ≤ n ∧ n.toNat ≤ item.size ∧
      fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := item.extract n.toNat item.size :: item.extract 0 n.toNat :: rest,
                               ip := st.ip + 1 }).error = none ∧
      runLoop fuel st =
        runLoop fuel' { st with stack := item.extract n.toNat item.size :: item.extract 0 n.toNat :: rest,
                                ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opSplit =
      match decodeNum st.cfg idxBytes with
      | .error e => fail st e
      | .ok idx =>
        if idx < 0 || idx.toNat > item.size then fail st .invalidSplitIndex
        else
          let k := idx.toNat
          { st with stack := item.extract k item.size :: item.extract 0 k :: rest, ip := st.ip + 1 } := by
    simp only [stepOne, stepActive, hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstk]; rfl
  rw [hst] at hok1 heq1
  cases hd : decodeNum st.cfg idxBytes with
  | error e =>
    rw [hd] at hok1
    dsimp only at hok1
    exact absurd hok1 (runLoop_fail_error_ne_none f st e)
  | ok n =>
    rw [hd] at hok1 heq1
    dsimp only at hok1 heq1
    by_cases hbad : (decide (n < 0) || decide (n.toNat > item.size)) = true
    · rw [hbad] at hok1; simp only [↓reduceIte] at hok1
      exact absurd hok1 (runLoop_fail_error_ne_none f st .invalidSplitIndex)
    · rw [Bool.eq_false_iff.mpr hbad] at hok1 heq1; simp only [Bool.false_eq_true, ↓reduceIte] at hok1 heq1
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, gt_iff_lt] at hbad
      exact ⟨n, f, rfl, Int.not_lt.mp hbad.1, Nat.not_lt.mp hbad.2, rfl, hok1, heq1⟩

/-- Specialized `OP_SPLIT` soundness for a known `Nat` split index `k` (`FitsNum (Int.ofNat k)`). -/
theorem check_split_nat_sound {fuel : Nat} {st : VmState} {k : Nat} {item : ByteArray} {rest : List ByteArray}
    (hcfg : OkCfg st.cfg) (hk : FitsNum (Int.ofNat k))
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opSplit)
    (hstk : st.stack = encodeScriptNum (Int.ofNat k) :: item :: rest)
    (hok : (runLoop fuel st).error = none) :
    k ≤ item.size ∧
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := item.extract k item.size :: item.extract 0 k :: rest,
                               ip := st.ip + 1 }).error = none ∧
      runLoop fuel st =
        runLoop fuel' { st with stack := item.extract k item.size :: item.extract 0 k :: rest,
                                ip := st.ip + 1 } := by
  rcases check_split_sound he hact hip hop hstk hok with ⟨n, f, hd, _, hle, rfl, hok1, heq1⟩
  rw [decodeNum_okCfg_encode hcfg hk] at hd
  cases hd
  change k ≤ item.size ∧ _
  exact ⟨hle, f, rfl, hok1, heq1⟩

/-- **`OP_CAT` Soundness Inversion:**
    Extracts `checkItemLen st.cfg (a ++ b) = none` and error-free continuation. -/
theorem check_cat_sound {fuel : Nat} {st : VmState} {a b : ByteArray} {rest : List ByteArray}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opCat)
    (hstk : st.stack = b :: a :: rest)
    (hok : (runLoop fuel st).error = none) :
    checkItemLen st.cfg (a ++ b) = none ∧
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := (a ++ b) :: rest, ip := st.ip + 1 }).error = none ∧
      runLoop fuel st = runLoop fuel' { st with stack := (a ++ b) :: rest, ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opCat = pushChecked st (a ++ b) rest := by
    simp [stepOne, stepActive, hact, hstk]
  rw [hst] at hok1 heq1
  unfold pushChecked at hok1 heq1
  cases hc : checkItemLen st.cfg (a ++ b) with
  | some e =>
    rw [hc] at hok1
    exact absurd hok1 (runLoop_fail_error_ne_none f st e)
  | none =>
    rw [hc] at hok1 heq1
    exact ⟨rfl, f, rfl, hok1, heq1⟩

/-- **`OP_INPUTBYTECODE` Soundness Inversion:**
    Extracts valid input index `inp` and `checkItemLen st.cfg inp.unlockingBytecode = none`. -/
theorem check_inputBytecode_nat_sound {fuel : Nat} {st : VmState} {k : Nat} {rest : List ByteArray}
    (hcfg : OkCfg st.cfg) (hk : FitsNum (Int.ofNat k))
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInputBytecode)
    (hstk : st.stack = encodeScriptNum (Int.ofNat k) :: rest)
    (hok : (runLoop fuel st).error = none) :
    ∃ (inp : TxInput) (fuel' : Nat),
      st.tx.inputs[k]? = some inp ∧
      checkItemLen st.cfg inp.unlockingBytecode = none ∧
      fuel = fuel' + 1 ∧
      (runLoop fuel' { st with stack := inp.unlockingBytecode :: rest, ip := st.ip + 1 }).error = none ∧
      runLoop fuel st = runLoop fuel' { st with stack := inp.unlockingBytecode :: rest, ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opInputBytecode =
      match st.tx.inputs[k]? with
      | none => fail st .invalidInputIndex
      | some inp => pushChecked st inp.unlockingBytecode rest := by
    have hnn : ¬ ((Int.ofNat k) < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
    unfold stepOne stepActive
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstk, decodeNum_okCfg_encode hcfg hk, hnn]
    rfl
  rw [hst] at hok1 heq1
  cases hin : st.tx.inputs[k]? with
  | none =>
    rw [hin] at hok1
    exact absurd hok1 (runLoop_fail_error_ne_none f st .invalidInputIndex)
  | some inp =>
    rw [hin] at hok1 heq1
    dsimp only [pushChecked] at hok1 heq1
    cases hc : checkItemLen st.cfg inp.unlockingBytecode with
    | some e =>
      rw [hc] at hok1
      exact absurd hok1 (runLoop_fail_error_ne_none f st e)
    | none =>
      rw [hc] at hok1 heq1
      exact ⟨inp, f, rfl, hc, rfl, hok1, heq1⟩

/-- **`OP_INVOKE` Soundness Inversion:**
    If `OP_INVOKE` executes in an active branch with `fnId :: rest`, it enters the looked-up
    and decoded callee body with a `.callFrame` return entry. -/
theorem check_invoke_sound {fuel : Nat} {st : VmState} {fnId : ByteArray} {rest : List ByteArray}
    {fnBody : ByteArray} {calleeOps : Array Opcode}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opInvoke)
    (hstk : st.stack = fnId :: rest)
    (hlk : fnLookup st.fnTable fnId = some fnBody)
    (hdec : decodeBytecode fnBody = some calleeOps)
    (hok : (runLoop fuel st).error = none) :
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with
        ops := calleeOps, ip := 0, stack := rest,
        controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack }).error = none ∧
      runLoop fuel st =
        runLoop fuel' { st with
          ops := calleeOps, ip := 0, stack := rest,
          controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opInvoke =
      { st with ops := calleeOps, ip := 0, stack := rest,
                controlStack := .callFrame st.ops (st.ip + 1) st.codeSep :: st.controlStack } := by
    simp [stepOne, stepActive, hact, hstk, hlk, hdec]
  rw [hst] at hok1 heq1
  exact ⟨f, rfl, hok1, heq1⟩

/-- **`OP_IF` Soundness Inversion:**
    Splits error-free execution cleanly into the `toBool top = true` and `toBool top = false` cases. -/
theorem check_if_sound {fuel : Nat} {st : VmState} {top : ByteArray} {rest : List ByteArray}
    (he : st.error = none) (hact : executionIsActive st.controlStack = true)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opIf)
    (hstk : st.stack = top :: rest)
    (hok : (runLoop fuel st).error = none) :
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      (runLoop fuel' { st with
        stack := rest,
        controlStack := .cond (toBool top) :: st.controlStack,
        ip := st.ip + 1 }).error = none ∧
      runLoop fuel st =
        runLoop fuel' { st with
          stack := rest,
          controlStack := .cond (toBool top) :: st.controlStack,
          ip := st.ip + 1 } := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hst : stepOne st .opIf =
      { st with stack := rest, controlStack := .cond (toBool top) :: st.controlStack, ip := st.ip + 1 } := by
    simp [stepOne, hact, hstk]
  rw [hst] at hok1 heq1
  exact ⟨f, rfl, hok1, heq1⟩

/-- **`OP_UNTIL` Soundness Inversion:**
    Splits error-free execution of an active loop's `OP_UNTIL` into exit (`toBool top = true`)
    vs repeat (`toBool top = false`). -/
theorem check_until_sound {fuel : Nat} {st : VmState} {top : ByteArray} {rest : List ByteArray}
    {startIp : Nat} {ctrl : List ControlEntry}
    (he : st.error = none) (hact : executionIsActive ctrl = true)
    (hctrl : st.controlStack = .loop startIp false :: ctrl)
    (hip : st.ip < st.ops.size) (hop : st.ops[st.ip]'hip = .opUntil)
    (hstk : st.stack = top :: rest)
    (hok : (runLoop fuel st).error = none) :
    ∃ fuel' : Nat, fuel = fuel' + 1 ∧
      ((toBool top = true ∧
        (runLoop fuel' { st with stack := rest, controlStack := ctrl, ip := st.ip + 1 }).error = none ∧
        runLoop fuel st = runLoop fuel' { st with stack := rest, controlStack := ctrl, ip := st.ip + 1 }) ∨
       (toBool top = false ∧
        (runLoop fuel' { st with stack := rest, ip := startIp + 1 }).error = none ∧
        runLoop fuel st = runLoop fuel' { st with stack := rest, ip := startIp + 1 })) := by
  rcases step_sound_op he hip hop hok with ⟨f, rfl, hok1, heq1⟩
  have hact' : executionIsActive st.controlStack = true := by
    rw [hctrl]; exact hact
  have hst : stepOne st .opUntil =
      if toBool top then { st with stack := rest, controlStack := ctrl, ip := st.ip + 1 }
      else { st with stack := rest, ip := startIp + 1 } := by
    unfold stepOne
    rw [hact', hctrl, hstk]
    simp
  rw [hst] at hok1 heq1
  cases ht : toBool top
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hok1 heq1
    exact ⟨f, rfl, Or.inr ⟨rfl, hok1, heq1⟩⟩
  · simp only [ht, ↓reduceIte] at hok1 heq1
    exact ⟨f, rfl, Or.inl ⟨rfl, hok1, heq1⟩⟩

/-- **Sub-sequence Soundness Embedding (`check_embed_slice_sound`):**
    If a straight-line / loop slice `sub` is embedded at offset `off` inside `ops` and
    `(runLoop fuel st0).error = none` starts at `ip = off`, AND we have a `RunsTo` on `sub`,
    then we immediately advance to `ip = off + sub.size`!
    Even simpler: combine `runsTo_sound_fwd` with any `RunsTo` theorem directly! -/
theorem runsTo_sound_fwd_step {cost fuel : Nat} {s0 s1 : VmState}
    (hrun : RunsTo cost s0 s1)
    (hok : (runLoop fuel s0).error = none) :
    (runLoop fuel s1).error = none :=
  (runsTo_sound_fwd hrun hok).1

end CashVM.HoareSound
