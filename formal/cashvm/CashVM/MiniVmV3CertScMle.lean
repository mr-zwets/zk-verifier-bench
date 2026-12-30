import CashVM.MiniVmV3CertBisim
import CashVM.MiniVmV3CertEqShift

/-!
# CashVM.MiniVmV3CertScMle

Direct zero-`sorry` Lean 4 bytecode certification of:
1. `mv3FnBody_80` (`SC_DEG8`, 153 ops) — multi-round degree-8 sumcheck verifier via
   `MiniVmV2Bisim.bisim_runsTo_flex` from `cert_v2_fn111_SC_DEG8` with 1 pure-kernel
   oracle callee simulation (`v2 fn23 → mv3 fn50` `COLSK`).
2. `mv3FnBody_86` (`EVAL_FINAL_MLE`, 102 ops, 5 loops, 0 branches) — multilinear polynomial
   evaluation over `F_{p³}` (`3 ≤ k ≤ 8`), composing `mv3FnBody_27` (`PACK17_HORNER_PART`),
   `mv3FnBody_50` (`COLSK`), `mv3FnBody_6` (`ALT_DRAIN_SENTINEL`), `mv3FnBody_53` (`MUL_COL17_PK`),
   `mv3FnBody_42` (`UNP_EF`), `mv3FnBody_64` (`UNPF_FAST`), and `mv3FnBody_58` (`UNPK_SK`),
   matching exact `WhirD13V2Spec.evalMleEF3`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

set_option maxRecDepth 4000

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Bisim CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 1: Oracle Callee Simulation (`v2FnOps_23 → mv3FnOps_50` `COLSK`) -/

private theorem sc_runLoop_err (n : Nat) (st : VmState) (e : VmError) (he : st.error = some e) :
    runLoop n st = st := by
  cases n <;> (unfold runLoop; rw [he])

private theorem sc_runLoop_step_ex {m : Nat} {st : VmState} {sout altOut : List ByteArray}
    {fn1 : List (ByteArray × ByteArray)} {tx1 : Tx} {idx : Nat} {cfg : VmConfig}
    (herr : st.error = none) (hip : st.ip < st.ops.size) (hne : st.controlStack ≠ [])
    (hrun : runLoop m st =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel }) :
    ∃ m', m = m' + 1 ∧
      runLoop m' (stepOne st (st.ops[st.ip]'hip)) =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } := by
  have hu : unwindFrames st (st.controlStack.length + 1) = st := by
    unfold unwindFrames; simp [herr, Nat.not_le.mpr hip]
  cases m with
  | zero =>
    unfold runLoop at hrun; rw [herr, hu] at hrun
    simp only [hip, ↓reduceDIte, fail] at hrun
    exact absurd (congrArg VmState.controlStack hrun) hne
  | succ m' =>
    unfold runLoop at hrun; rw [herr, hu] at hrun
    simp only [hip, ↓reduceDIte] at hrun
    exact ⟨m', rfl, hrun⟩

private theorem sc_runLoop_unwind_top {m : Nat} {bo retOps : Array Opcode} {cs retIp retCs : Nat}
    {stk alt sout altOut : List ByteArray} {ctrl : List ControlEntry}
    {fn1 : List (ByteArray × ByteArray)} {tx1 : Tx} {idx : Nat} {cfg : VmConfig}
    (hrun : runLoop m
      { ops := bo, ip := bo.size, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .callFrame retOps retIp retCs :: ctrl,
        fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel }) :
    runLoop m
      { ops := retOps, ip := retIp, codeSep := retCs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } := by
  have hu : unwindFrames
      { ops := bo, ip := bo.size, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .callFrame retOps retIp retCs :: ctrl,
        fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
      ((.callFrame retOps retIp retCs :: ctrl).length + 1) =
      unwindFrames
      { ops := retOps, ip := retIp, codeSep := retCs, stack := stk, altStack := alt,
        controlStack := ctrl, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
      (ctrl.length + 1) := by
    conv => lhs; unfold unwindFrames
    simp [Nat.le_refl]
  cases m with
  | zero => unfold runLoop at hrun ⊢; simp only [hu] at hrun; exact hrun
  | succ m' => unfold runLoop at hrun ⊢; simp only [hu] at hrun; exact hrun

private def scIsStraightOp : Opcode → Bool
  | .push _ _ | .opSmallInt _ | .opDup | .opOver | .opPick | .opRot | .opSwap
  | .opToAltStack | .opFromAltStack | .opAdd | .opMul | .opMod | .opLShiftNum => true
  | _ => false

private theorem sc_stepActive_straight_eq (op : Opcode) (hop : scIsStraightOp op = true)
    (ops1 ops2 : Array Opcode) (ip1 ip2 cs : Nat) (stk alt : List ByteArray)
    (ctrl1 ctrl2 : List ControlEntry) (fn1 fn2 : List (ByteArray × ByteArray))
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig) :
    let s1 : VmState := { ops := ops1, ip := ip1, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }
    let s2 : VmState := { ops := ops2, ip := ip2, codeSep := cs, stack := stk, altStack := alt,
                          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    let r1 := stepActive s1 op
    let r2 := stepActive s2 op
    r1.controlStack = ctrl1 ∧
    ((∃ e, r1.error = some e) ∨
     (∃ stk' alt',
        r1 = { s1 with ip := ip1 + 1, stack := stk', altStack := alt' } ∧
        r2 = { s2 with ip := ip2 + 1, stack := stk', altStack := alt' })) := by
  intro s1 s2 r1 r2
  have hraw :
      r1.ops = ops1 ∧ r2.ops = ops2 ∧ r1.codeSep = cs ∧ r2.codeSep = cs ∧
      r1.stack = r2.stack ∧ r1.altStack = r2.altStack ∧
      r1.controlStack = ctrl1 ∧ r2.controlStack = ctrl2 ∧
      r1.fnTable = fn1 ∧ r2.fnTable = fn2 ∧ r1.tx = tx1 ∧ r2.tx = tx2 ∧
      r1.inputIndex = idx ∧ r2.inputIndex = idx ∧ r1.cfg = cfg ∧ r2.cfg = cfg ∧
      r1.error = r2.error ∧ (r1.error = none → r1.ip = ip1 + 1 ∧ r2.ip = ip2 + 1) := by
    cases op <;> simp [scIsStraightOp] at hop <;>
      dsimp only [r1, r2, s1, s2, stepActive, fail, pushChecked, encodeNumChecked, unaryNumOp, binaryNumOp] <;>
      repeat (first | rfl | split | simp_all [fail, pushChecked, encodeNumChecked])
  obtain ⟨ho1r, ho2r, hcs1r, hcs2r, hstkr, haltr, hc1r, hc2r, hfn1r, hfn2r, htx1r, htx2r, hidx1r, hidx2r, hcfg1r, hcfg2r, herrr, hipNext⟩ := hraw
  refine ⟨hc1r, ?_⟩
  cases hErr1 : r1.error with
  | some e => exact Or.inl ⟨e, rfl⟩
  | none =>
    right
    obtain ⟨hip1', hip2'⟩ := hipNext hErr1
    refine ⟨r1.stack, r1.altStack, ?_, ?_⟩
    · have hmk : ∀ (s : VmState),
          s.ops = ops1 → s.ip = ip1 + 1 → s.codeSep = cs → s.controlStack = ctrl1 →
          s.fnTable = fn1 → s.tx = tx1 → s.inputIndex = idx → s.cfg = cfg → s.error = none →
          s = { s1 with ip := ip1 + 1, stack := s.stack, altStack := s.altStack } := by
        intro s a1 a2 a3 a4 a5 a6 a7 a8 a9; cases s; dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 ⊢; subst a1 a2 a3 a4 a5 a6 a7 a8 a9; rfl
      exact hmk r1 ho1r hip1' hcs1r hc1r hfn1r htx1r hidx1r hcfg1r hErr1
    · have hErr2 : r2.error = none := by rw [← herrr, hErr1]
      have hmk : ∀ (s : VmState),
          s.ops = ops2 → s.ip = ip2 + 1 → s.codeSep = cs → s.stack = r1.stack → s.altStack = r1.altStack →
          s.controlStack = ctrl2 → s.fnTable = fn2 → s.tx = tx2 → s.inputIndex = idx → s.cfg = cfg → s.error = none →
          s = { s2 with ip := ip2 + 1, stack := r1.stack, altStack := r1.altStack } := by
        intro s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11; cases s; dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ⊢; subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11; rfl
      exact hmk r2 ho2r hip2' hcs2r hstkr.symm haltr.symm hc2r hfn2r htx2r hidx2r hcfg2r hErr2

private theorem sc_stepOne_straight (st : VmState) (op : Opcode) (hop : scIsStraightOp op = true)
    (hact : executionIsActive st.controlStack = true) :
    stepOne st op = stepActive st op := by
  cases op <;> (try simp [scIsStraightOp] at hop) <;> (unfold stepOne; simp [hact])

private theorem sc_sim_straight_one
    {o1 o2 : Array Opcode} {ip1 ip2 cs : Nat} {stk alt sout altOut : List ByteArray}
    {ctrl1 ctrl2 : List ControlEntry} {fn1 fn2 : List (ByteArray × ByteArray)}
    {tx1 tx2 : Tx} {idx : Nat} {cfg : VmConfig} {m : Nat}
    (hact1 : executionIsActive ctrl1 = true) (hact2 : executionIsActive ctrl2 = true) (hne1 : ctrl1 ≠ [])
    (h1 : ip1 < o1.size) (h2 : ip2 < o2.size)
    (heq : o1[ip1]'h1 = o2[ip2]'h2) (hstr : scIsStraightOp (o1[ip1]'h1) = true)
    (hrun : runLoop m
      { ops := o1, ip := ip1, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel }) :
    ∃ m' stk' alt', m' ≤ m ∧
      runLoop m'
        { ops := o1, ip := ip1 + 1, codeSep := cs, stack := stk', altStack := alt',
          controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
      RunsTo 1
        { ops := o2, ip := ip2, codeSep := cs, stack := stk, altStack := alt,
          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := o2, ip := ip2 + 1, codeSep := cs, stack := stk', altStack := alt',
          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
  obtain ⟨m', hm, hstep⟩ := sc_runLoop_step_ex rfl h1 hne1 hrun
  rw [sc_stepOne_straight _ _ hstr hact1] at hstep
  have ⟨hc1r, hres⟩ := sc_stepActive_straight_eq (o1[ip1]'h1) hstr o1 o2 ip1 ip2 cs stk alt ctrl1 ctrl2 fn1 fn2 tx1 tx2 idx cfg
  rcases hres with ⟨err, hErr1⟩ | ⟨stk', alt', hs1, hs2⟩
  · rw [sc_runLoop_err m' _ err hErr1] at hstep
    have hcs := congrArg VmState.controlStack hstep; rw [hc1r] at hcs; exact absurd hcs hne1
  · rw [hs1] at hstep
    refine ⟨m', stk', alt', by omega, hstep, ?_⟩
    apply runsTo_step_eq _ _ (o1[ip1]'h1) rfl h2 heq.symm
    rw [sc_stepOne_straight _ _ hstr hact2]; exact hs2

private theorem sc_sim_straight_n
    (o1 o2 : Array Opcode) (cs : Nat) (ctrl1 ctrl2 : List ControlEntry)
    (fn1 fn2 : List (ByteArray × ByteArray)) (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig)
    (sout altOut : List ByteArray)
    (hact1 : executionIsActive ctrl1 = true) (hact2 : executionIsActive ctrl2 = true) (hne1 : ctrl1 ≠ []) :
    ∀ (k ip1 ip2 m : Nat) (stk alt : List ByteArray),
      ip1 + k ≤ o1.size → ip2 + k ≤ o2.size →
      (∀ j < k, ∃ (h1 : ip1 + j < o1.size) (h2 : ip2 + j < o2.size),
        o1[ip1 + j]'h1 = o2[ip2 + j]'h2 ∧ scIsStraightOp (o1[ip1 + j]'h1) = true) →
      runLoop m
        { ops := o1, ip := ip1, codeSep := cs, stack := stk, altStack := alt,
          controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' stk' alt', m' ≤ m ∧
        runLoop m'
          { ops := o1, ip := ip1 + k, codeSep := cs, stack := stk', altStack := alt',
            controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo k
          { ops := o2, ip := ip2, codeSep := cs, stack := stk, altStack := alt,
            controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
          { ops := o2, ip := ip2 + k, codeSep := cs, stack := stk', altStack := alt',
            controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
  intro k; induction k with
  | zero => intro ip1 ip2 m stk alt _ _ _ hrun; exact ⟨m, stk, alt, Nat.le_refl _, hrun, runsTo_refl _⟩
  | succ k ih =>
    intro ip1 ip2 m stk alt hle1 hle2 hall hrun
    obtain ⟨h1, h2, heq, hstr⟩ := hall 0 (by omega)
    obtain ⟨m1, stk1, alt1, hm1, hrun1, hr1⟩ :=
      sc_sim_straight_one hact1 hact2 hne1 h1 h2 heq hstr hrun
    have hall' : ∀ j < k, ∃ (h1' : ip1 + 1 + j < o1.size) (h2' : ip2 + 1 + j < o2.size),
        o1[ip1 + 1 + j]'h1' = o2[ip2 + 1 + j]'h2' ∧ scIsStraightOp (o1[ip1 + 1 + j]'h1') = true := by
      intro j hj
      obtain ⟨ha, hb, hc, hd⟩ := hall (j + 1) (by omega)
      have ea : ip1 + 1 + j = ip1 + (j + 1) := by omega
      have eb : ip2 + 1 + j = ip2 + (j + 1) := by omega
      exact ⟨by omega, by omega, by simpa only [ea, eb] using hc, by simpa only [ea] using hd⟩
    obtain ⟨m2, stk2, alt2, hm2, hrun2, hr2⟩ := ih (ip1 + 1) (ip2 + 1) m1 stk1 alt1 (by omega) (by omega) hall' hrun1
    have ea : ip1 + 1 + k = ip1 + (k + 1) := by omega
    have eb : ip2 + 1 + k = ip2 + (k + 1) := by omega
    rw [ea] at hrun2; rw [eb] at hr2
    exact ⟨m2, stk2, alt2, by omega, hrun2, rt_cast_cost (by omega) (runsTo_trans hr1 hr2)⟩

private theorem oracle_v2_fn23_to_mv3_fn50
    (fn2 : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn2)
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (baseCtrl : List ControlEntry) :
    OracleCalleeSim whirD13v2_fnTable fn2 tx1 tx2 idx cfg baseCtrl v2FnOps_23 mv3FnOps_50 := by
  intro o1' o2' retIp retCs cs stk alt sout altOut inner1 inner2 m2 hact1 hact2 hrun
  let c1 := (.callFrame o1' retIp retCs :: inner1) ++ [sentinelFrame]
  let c2 := (.callFrame o2' retIp retCs :: inner2) ++ baseCtrl
  have hc1a : executionIsActive c1 = true := by simp [c1, executionIsActive, hact1]
  have hc2a : executionIsActive c2 = true := by simp [c2, executionIsActive, hact2]
  have hc1ne : c1 ≠ [] := by simp [c1]
  have hlu27 := mv3FnLookup_of_hasTable htbl mv3FnLookup_27
  have hlu34 := mv3FnLookup_of_hasTable htbl mv3FnLookup_34
  have hlu25 := mv3FnLookup_of_hasTable htbl mv3FnLookup_25
  have simSeg : ∀ (k ip1 ip2 m : Nat) (s a : List ByteArray),
      ip1 + k ≤ v2FnOps_23.size → ip2 + k ≤ mv3FnOps_50.size →
      (∀ j < k, ∃ (h1 : ip1 + j < v2FnOps_23.size) (h2 : ip2 + j < mv3FnOps_50.size),
        v2FnOps_23[ip1 + j]'h1 = mv3FnOps_50[ip2 + j]'h2 ∧ scIsStraightOp (v2FnOps_23[ip1 + j]'h1) = true) →
      runLoop m { ops := v2FnOps_23, ip := ip1, codeSep := cs, stack := s, altStack := a,
                  controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' s' a', m' ≤ m ∧
        runLoop m' { ops := v2FnOps_23, ip := ip1 + k, codeSep := cs, stack := s', altStack := a',
                     controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo k { ops := mv3FnOps_50, ip := ip2, codeSep := cs, stack := s, altStack := a,
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
                 { ops := mv3FnOps_50, ip := ip2 + k, codeSep := cs, stack := s', altStack := a',
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
    fun k ip1 ip2 m s a h1 h2 hall hr => sc_sim_straight_n v2FnOps_23 mv3FnOps_50 cs c1 c2 whirD13v2_fnTable fn2 tx1 tx2 idx cfg sout altOut hc1a hc2a hc1ne k ip1 ip2 m s a h1 h2 hall hr
  -- Helper: `v2FnOps_23` calls `0x1c` (`v2FnOps_28` = `#[push 136, opLShiftNum]`), while `mv3FnOps_50` inlines `#[push 136, opLShiftNum]`.
  have simLsh : ∀ (ip1 ip2 m : Nat) (s a : List ByteArray)
      (h1a : ip1 < v2FnOps_23.size) (h1b : ip1 + 1 < v2FnOps_23.size)
      (h2a : ip2 < mv3FnOps_50.size) (h2b : ip2 + 1 < mv3FnOps_50.size),
      pushIdOf (v2FnOps_23[ip1]'h1a) = some (ByteArray.mk #[0x1c]) → v2FnOps_23[ip1 + 1]'h1b = .opInvoke →
      mv3FnOps_50[ip2]'h2a = .push (.direct 2) (ByteArray.mk #[0x88, 0x00]) →
      mv3FnOps_50[ip2 + 1]'h2b = .opLShiftNum →
      runLoop m { ops := v2FnOps_23, ip := ip1, codeSep := cs, stack := s, altStack := a,
                  controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' s' a', m' ≤ m ∧
        runLoop m' { ops := v2FnOps_23, ip := ip1 + 2, codeSep := cs, stack := s', altStack := a',
                     controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo 2 { ops := mv3FnOps_50, ip := ip2, codeSep := cs, stack := s, altStack := a,
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
                 { ops := mv3FnOps_50, ip := ip2 + 2, codeSep := cs, stack := s', altStack := a',
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    intro ip1 ip2 m s a h1a h1b h2a h2b hp28 hi28 hm0 hm1 hr
    obtain ⟨ma, _, hra⟩ := sc_runLoop_step_ex rfl h1a hc1ne hr
    rw [stepOne_pushId _ _ _ hcfg hp28] at hra; simp only [hc1a, ↓reduceIte] at hra
    obtain ⟨mb, _, hrb⟩ := sc_runLoop_step_ex rfl h1b hc1ne hra
    rw [hi28] at hrb
    have hinv28 : stepOne ({ ops := v2FnOps_23, ip := ip1 + 1, codeSep := cs, stack := ByteArray.mk #[0x1c] :: s, altStack := a, controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) .opInvoke =
        { ops := v2FnOps_28, ip := 0, codeSep := cs, stack := s, altStack := a,
          controlStack := .callFrame v2FnOps_23 (ip1 + 2) cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hc1a, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl, decode_v2FnBody_28, Nat.add_assoc]
    rw [hinv28] at hrb
    have hc1b : executionIsActive (.callFrame v2FnOps_23 (ip1 + 2) cs :: c1) = true := by simp [executionIsActive, hc1a]
    obtain ⟨mc, s1, a1, _, hrc, hr2⟩ := sc_sim_straight_n v2FnOps_28 mv3FnOps_50 cs
      (.callFrame v2FnOps_23 (ip1 + 2) cs :: c1) c2 whirD13v2_fnTable fn2 tx1 tx2 idx cfg sout altOut hc1b hc2a (by simp)
      2 0 ip2 mb s a (by decide) (by omega)
      (fun j hj => by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨by decide, h2a, hm0.symm, by decide⟩
        · exact ⟨by decide, h2b, hm1.symm, by decide⟩) hrb
    exact ⟨mc, s1, a1, by omega, sc_runLoop_unwind_top hrc, hr2⟩
  -- Helper: `v2FnOps_23` calls `0x22` (`v2FnOps_34` = `#[7, opMul, 0x16, opInvoke, opMod]`),
  -- while `mv3FnOps_50` runs `#[7, 0x11, opInvoke]` (`mv3FnOps_34` = `#[opMul, P_CONST, opMod]`).
  have simMul7 : ∀ (ip1 ip2 m : Nat) (s a : List ByteArray)
      (h1a : ip1 < v2FnOps_23.size) (h1b : ip1 + 1 < v2FnOps_23.size)
      (h2_0 : ip2 < mv3FnOps_50.size) (h2_1 : ip2 + 1 < mv3FnOps_50.size) (h2_2 : ip2 + 2 < mv3FnOps_50.size),
      pushIdOf (v2FnOps_23[ip1]'h1a) = some (ByteArray.mk #[0x22]) → v2FnOps_23[ip1 + 1]'h1b = .opInvoke →
      mv3FnOps_50[ip2]'h2_0 = .opSmallInt 7 →
      pushIdOf (mv3FnOps_50[ip2 + 1]'h2_1) = some (ByteArray.mk #[0x11]) →
      mv3FnOps_50[ip2 + 2]'h2_2 = .opInvoke →
      runLoop m { ops := v2FnOps_23, ip := ip1, codeSep := cs, stack := s, altStack := a,
                  controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' s' a', m' ≤ m ∧
        runLoop m' { ops := v2FnOps_23, ip := ip1 + 2, codeSep := cs, stack := s', altStack := a',
                     controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo 6 { ops := mv3FnOps_50, ip := ip2, codeSep := cs, stack := s, altStack := a,
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
                 { ops := mv3FnOps_50, ip := ip2 + 3, codeSep := cs, stack := s', altStack := a',
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    intro ip1 ip2 m s a h1a h1b h2_0 h2_1 h2_2 hp34 hi34 hm0 hm1 hm2 hr
    obtain ⟨ma, _, hra⟩ := sc_runLoop_step_ex rfl h1a hc1ne hr
    rw [stepOne_pushId _ _ _ hcfg hp34] at hra; simp only [hc1a, ↓reduceIte] at hra
    obtain ⟨mb, _, hrb⟩ := sc_runLoop_step_ex rfl h1b hc1ne hra
    rw [hi34] at hrb
    have hinv34 : stepOne ({ ops := v2FnOps_23, ip := ip1 + 1, codeSep := cs, stack := ByteArray.mk #[0x22] :: s, altStack := a, controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) .opInvoke =
        { ops := v2FnOps_34, ip := 0, codeSep := cs, stack := s, altStack := a,
          controlStack := .callFrame v2FnOps_23 (ip1 + 2) cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hc1a, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x22]) = some v2FnBody_34 from rfl, decode_v2FnBody_34, Nat.add_assoc]
    rw [hinv34] at hrb
    have hc1b : executionIsActive (.callFrame v2FnOps_23 (ip1 + 2) cs :: c1) = true := by simp [executionIsActive, hc1a]
    -- Step 0: `.opSmallInt 7`
    obtain ⟨mc, s1, a1, _, hrc, hr7⟩ := sc_sim_straight_one hc1b hc2a (by simp)
      (by decide : 0 < v2FnOps_34.size) h2_0 hm0.symm (by decide) hrb
    -- Push `0x11` & invoke `mv3FnOps_34` (`#[opMul, push P, opMod]`) on side 2
    have hp11 : RunsTo 1
        { ops := mv3FnOps_50, ip := ip2 + 1, codeSep := cs, stack := s1, altStack := a1,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_50, ip := ip2 + 2, codeSep := cs, stack := ByteArray.mk #[0x11] :: s1, altStack := a1,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_step_eq _ _ (mv3FnOps_50[ip2 + 1]'h2_1) rfl h2_1 rfl
        (by rw [stepOne_pushId _ _ _ hcfg hm1]; simp [hc2a])
    have hi11 : RunsTo 1
        { ops := mv3FnOps_50, ip := ip2 + 2, codeSep := cs, stack := ByteArray.mk #[0x11] :: s1, altStack := a1,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_34, ip := 0, codeSep := cs, stack := s1, altStack := a1,
          controlStack := .callFrame mv3FnOps_50 (ip2 + 3) cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_step_eq _ _ .opInvoke rfl h2_2 hm2
        (by unfold stepOne stepActive; simp [hc2a, hlu34, decode_mv3FnBody_34, Nat.add_assoc])
    have hc2b : executionIsActive (.callFrame mv3FnOps_50 (ip2 + 3) cs :: c2) = true := by simp [executionIsActive, hc2a]
    -- Step 1: `.opMul`
    obtain ⟨md, s2, a2, _, hrd, hrmul⟩ := sc_sim_straight_one hc1b hc2b (by simp)
      (by decide : 1 < v2FnOps_34.size) (by decide : 0 < mv3FnOps_34.size) rfl (by decide) hrc
    -- Step 2..3 on side 1: `0x16 INVOKE` (`fnOps_17` = `#[push P]`) vs side 2 `mv3FnOps_34[1]` (`push P`)
    obtain ⟨me1, _, hre1⟩ := sc_runLoop_step_ex rfl (by decide : 2 < v2FnOps_34.size) (by simp) hrd
    rw [stepOne_pushId _ _ (ByteArray.mk #[0x16]) hcfg rfl] at hre1; simp only [hc1b, ↓reduceIte] at hre1
    obtain ⟨me2, _, hre2⟩ := sc_runLoop_step_ex rfl (by decide : 3 < v2FnOps_34.size) (by simp) hre1
    have hinv22 : stepOne ({ ops := v2FnOps_34, ip := 3, codeSep := cs, stack := ByteArray.mk #[0x16] :: s2, altStack := a2, controlStack := .callFrame v2FnOps_23 (ip1 + 2) cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) .opInvoke =
        { ops := fnOps_17, ip := 0, codeSep := cs, stack := s2, altStack := a2,
          controlStack := .callFrame v2FnOps_34 4 cs :: .callFrame v2FnOps_23 (ip1 + 2) cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hc1b, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x16]) = some v2FnBody_22 from rfl, decode_v2FnBody_22]
    rw [show v2FnOps_34[3]'(by decide) = .opInvoke from rfl, hinv22] at hre2
    have hc1c : executionIsActive (.callFrame v2FnOps_34 4 cs :: .callFrame v2FnOps_23 (ip1 + 2) cs :: c1) = true := hc1b
    obtain ⟨me3, s3, a3, _, hre3, hrP⟩ := sc_sim_straight_one hc1c hc2b (by simp)
      (by decide : 0 < fnOps_17.size) (by decide : 1 < mv3FnOps_34.size) rfl (by decide) hre2
    have hre4 := sc_runLoop_unwind_top hre3
    -- Step 4: `.opMod`
    obtain ⟨mf, s4, a4, _, hrf, hrmod⟩ := sc_sim_straight_one hc1b hc2b (by simp)
      (by decide : 4 < v2FnOps_34.size) (by decide : 2 < mv3FnOps_34.size) rfl (by decide) hre4
    have hret1 := sc_runLoop_unwind_top hrf
    have hu11 := runsTo_unwind
      { ops := mv3FnOps_34, ip := mv3FnOps_34.size, codeSep := cs, stack := s4, altStack := a4,
        controlStack := .callFrame mv3FnOps_50 (ip2 + 3) cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      mv3FnOps_50 (ip2 + 3) cs c2 rfl (Nat.le_refl _) rfl
    exact ⟨mf, s4, a4, by omega, hret1,
      rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hr7 hp11) hi11) hrmul) hrP) hrmod) hu11)⟩
  -- Execute all segments of `v2FnOps_23` (36 ops) vs `mv3FnOps_50` (38 ops)
  obtain ⟨m_1, s_1, a_1, _, hr_1, r_1⟩ := simSeg 1 0 0 m2 stk alt (by decide) (by decide)
    (fun j hj => by cases j with | zero => exact ⟨by decide, by decide, rfl, by decide⟩ | succ _ => omega) hrun
  obtain ⟨m_2, s_2, a_2, _, hr_2, r_2⟩ := simLsh 1 1 m_1 s_1 a_1 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl hr_1
  obtain ⟨m_3, s_3, a_3, _, hr_3, r_3⟩ := simSeg 3 3 3 m_2 s_2 a_2 (by decide) (by decide)
    (fun j hj => by have h : j = 0 ∨ j = 1 ∨ j = 2 := (by omega); rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_2
  obtain ⟨m_4, s_4, a_4, _, hr_4, r_4⟩ := simLsh 6 6 m_3 s_3 a_3 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl hr_3
  obtain ⟨m_5, s_5, a_5, _, hr_5, r_5⟩ := simSeg 4 8 8 m_4 s_4 a_4 (by decide) (by decide)
    (fun j hj => by have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_4
  obtain ⟨m_6, s_6, a_6, _, hr_6, r_6⟩ := simMul7 12 12 m_5 s_5 a_5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) rfl hr_5
  obtain ⟨m_7, s_7, a_7, _, hr_7, r_7⟩ := simSeg 1 14 15 m_6 s_6 a_6 (by decide) (by decide)
    (fun j hj => by cases j with | zero => exact ⟨by decide, by decide, rfl, by decide⟩ | succ _ => omega) hr_6
  obtain ⟨m_8, s_8, a_8, _, hr_8, r_8⟩ := simLsh 15 16 m_7 s_7 a_7 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl hr_7
  obtain ⟨m_9, s_9, a_9, _, hr_9, r_9⟩ := simSeg 3 17 18 m_8 s_8 a_8 (by decide) (by decide)
    (fun j hj => by have h : j = 0 ∨ j = 1 ∨ j = 2 := (by omega); rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_8
  obtain ⟨m_10, s_10, a_10, _, hr_10, r_10⟩ := simLsh 20 21 m_9 s_9 a_9 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl hr_9
  obtain ⟨m_11, s_11, a_11, _, hr_11, r_11⟩ := simSeg 4 22 23 m_10 s_10 a_10 (by decide) (by decide)
    (fun j hj => by have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_10
  -- Segment 12: `v2[47]` (`0x2f`: `CALL(28) ADD CALL(28)`) vs `mv3[27]` (`0x18`: `136 LSH ADD 136 LSH`)
  obtain ⟨m_12a, _, hr_12a⟩ := sc_runLoop_step_ex rfl (by decide : 26 < v2FnOps_23.size) hc1ne hr_11
  rw [stepOne_pushId _ _ (ByteArray.mk #[0x2f]) hcfg rfl] at hr_12a; simp only [hc1a, ↓reduceIte] at hr_12a
  obtain ⟨m_12b, _, hr_12b⟩ := sc_runLoop_step_ex rfl (by decide : 27 < v2FnOps_23.size) hc1ne hr_12a
  have hinv47 : stepOne ({ ops := v2FnOps_23, ip := 27, codeSep := cs, stack := ByteArray.mk #[0x2f] :: s_11, altStack := a_11, controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) .opInvoke =
      { ops := v2FnOps_47, ip := 0, codeSep := cs, stack := s_11, altStack := a_11,
        controlStack := .callFrame v2FnOps_23 28 cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive; simp [hc1a, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2f]) = some v2FnBody_47 from rfl, decode_v2FnBody_47]
  rw [show v2FnOps_23[27]'(by decide) = .opInvoke from rfl, hinv47] at hr_12b
  have hc1_47 : executionIsActive (.callFrame v2FnOps_23 28 cs :: c1) = true := by simp [executionIsActive, hc1a]
  have hc2_27 : executionIsActive (.callFrame mv3FnOps_50 29 cs :: c2) = true := by simp [executionIsActive, hc2a]
  -- `v2FnOps_47` = `[0x1c, inv, add, 0x1c, inv]` vs `mv3FnOps_27` = `[136, lsh, add, 136, lsh]`
  have simLsh47 : ∀ (i1 i2 m : Nat) (s a : List ByteArray)
      (ha1 : i1 < v2FnOps_47.size) (hb1 : i1 + 1 < v2FnOps_47.size)
      (ha2 : i2 < mv3FnOps_27.size) (hb2 : i2 + 1 < mv3FnOps_27.size),
      pushIdOf (v2FnOps_47[i1]'ha1) = some (ByteArray.mk #[0x1c]) → v2FnOps_47[i1 + 1]'hb1 = .opInvoke →
      mv3FnOps_27[i2]'ha2 = .push (.direct 2) (ByteArray.mk #[0x88, 0x00]) → mv3FnOps_27[i2 + 1]'hb2 = .opLShiftNum →
      runLoop m { ops := v2FnOps_47, ip := i1, codeSep := cs, stack := s, altStack := a,
                  controlStack := .callFrame v2FnOps_23 28 cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' s' a', m' ≤ m ∧
        runLoop m' { ops := v2FnOps_47, ip := i1 + 2, codeSep := cs, stack := s', altStack := a',
                     controlStack := .callFrame v2FnOps_23 28 cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo 2 { ops := mv3FnOps_27, ip := i2, codeSep := cs, stack := s, altStack := a,
                   controlStack := .callFrame mv3FnOps_50 29 cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
                 { ops := mv3FnOps_27, ip := i2 + 2, codeSep := cs, stack := s', altStack := a',
                   controlStack := .callFrame mv3FnOps_50 29 cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    intro i1 i2 m s a ha1 hb1 ha2 hb2 hp28 hi28 hm0 hm1 hr
    obtain ⟨ma, _, hra⟩ := sc_runLoop_step_ex rfl ha1 (by simp) hr
    rw [stepOne_pushId _ _ _ hcfg hp28] at hra; simp only [hc1_47, ↓reduceIte] at hra
    obtain ⟨mb, _, hrb⟩ := sc_runLoop_step_ex rfl hb1 (by simp) hra
    rw [hi28] at hrb
    have hinv28 : stepOne ({ ops := v2FnOps_47, ip := i1 + 1, codeSep := cs, stack := ByteArray.mk #[0x1c] :: s, altStack := a, controlStack := .callFrame v2FnOps_23 28 cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) .opInvoke =
        { ops := v2FnOps_28, ip := 0, codeSep := cs, stack := s, altStack := a,
          controlStack := .callFrame v2FnOps_47 (i1 + 2) cs :: .callFrame v2FnOps_23 28 cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hc1_47, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl, decode_v2FnBody_28, Nat.add_assoc]
    rw [hinv28] at hrb
    have hc1x : executionIsActive (.callFrame v2FnOps_47 (i1 + 2) cs :: .callFrame v2FnOps_23 28 cs :: c1) = true := hc1_47
    obtain ⟨mc, s1, a1, _, hrc, hr2⟩ := sc_sim_straight_n v2FnOps_28 mv3FnOps_27 cs
      (.callFrame v2FnOps_47 (i1 + 2) cs :: .callFrame v2FnOps_23 28 cs :: c1) (.callFrame mv3FnOps_50 29 cs :: c2)
      whirD13v2_fnTable fn2 tx1 tx2 idx cfg sout altOut hc1x hc2_27 (by simp)
      2 0 i2 mb s a (by decide) (by omega)
      (fun j hj => by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨by decide, ha2, hm0.symm, by decide⟩
        · exact ⟨by decide, hb2, hm1.symm, by decide⟩) hrb
    exact ⟨mc, s1, a1, by omega, sc_runLoop_unwind_top hrc, hr2⟩
  obtain ⟨m_12c, s_12c, a_12c, _, hr_12c, r_12c⟩ := simLsh47 0 0 m_12b s_11 a_11 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl hr_12b
  obtain ⟨m_12d, s_12d, a_12d, _, hr_12d, r_12d⟩ := sc_sim_straight_one (o1 := v2FnOps_47) (o2 := mv3FnOps_27) (ip1 := 2) (ip2 := 2) (fn2 := fn2) (tx2 := tx2) hc1_47 hc2_27 (by simp) (by decide) (by decide) rfl (by decide) hr_12c
  obtain ⟨m_12e, s_12e, a_12e, _, hr_12e, r_12e⟩ := simLsh47 3 3 m_12d s_12d a_12d (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl hr_12d
  have hr_12 := sc_runLoop_unwind_top hr_12e
  have r_12 : RunsTo 7
      { ops := mv3FnOps_50, ip := 27, codeSep := cs, stack := s_11, altStack := a_11,
        controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_50, ip := 29, codeSep := cs, stack := s_12e, altStack := a_12e,
        controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    have hp27 : RunsTo 1
        { ops := mv3FnOps_50, ip := 27, codeSep := cs, stack := s_11, altStack := a_11,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_50, ip := 28, codeSep := cs, stack := ByteArray.mk #[0x18] :: s_11, altStack := a_11,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_step_eq _ _ (mv3FnOps_50[27]'(by decide)) rfl (show 27 < mv3FnOps_50.size by decide) rfl
        (by rw [stepOne_pushId _ _ (ByteArray.mk #[0x18]) hcfg rfl]; simp [hc2a])
    have hi27 : RunsTo 1
        { ops := mv3FnOps_50, ip := 28, codeSep := cs, stack := ByteArray.mk #[0x18] :: s_11, altStack := a_11,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_27, ip := 0, codeSep := cs, stack := s_11, altStack := a_11,
          controlStack := .callFrame mv3FnOps_50 29 cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_step_eq _ _ .opInvoke rfl (show 28 < mv3FnOps_50.size by decide) rfl
        (by unfold stepOne stepActive; simp [hc2a, hlu27, decode_mv3FnBody_27])
    have hu27 := runsTo_unwind
      { ops := mv3FnOps_27, ip := mv3FnOps_27.size, codeSep := cs, stack := s_12e, altStack := a_12e,
        controlStack := .callFrame mv3FnOps_50 29 cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      mv3FnOps_50 29 cs c2 rfl (Nat.le_refl _) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hp27 hi27) r_12c) r_12d) r_12e) hu27)
  obtain ⟨m_13, s_13, a_13, _, hr_13, r_13⟩ := simSeg 1 28 29 m_12e s_12e a_12e (by decide) (by decide)
    (fun j hj => by cases j with | zero => exact ⟨by decide, by decide, rfl, by decide⟩ | succ _ => omega) hr_12
  obtain ⟨m_14, s_14, a_14, _, hr_14, r_14⟩ := simMul7 29 30 m_13 s_13 a_13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) rfl hr_13
  obtain ⟨m_15, s_15, a_15, _, hr_15, r_15⟩ := simSeg 5 31 33 m_14 s_14 a_14 (by decide) (by decide)
    (fun j hj => by have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := (by omega); rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_14
  have hrFin := sc_runLoop_unwind_top hr_15
  have rUnw := runsTo_unwind
    { ops := mv3FnOps_50, ip := mv3FnOps_50.size, codeSep := cs, stack := s_15, altStack := a_15,
      controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    o2' retIp retCs (inner2 ++ baseCtrl) rfl (Nat.le_refl _) rfl
  exact ⟨m_15, _, s_15, a_15, by omega, hrFin,
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
        (runsTo_trans (runsTo_trans r_1 r_2) r_3) r_4) r_5) r_6) r_7) r_8) r_9) r_10) r_11) r_12) r_13) r_14) r_15) rUnw⟩

/-! ## Section 2: Certified `mv3FnBody_80` (`SC_DEG8`, 153 ops) -/

private def mv3FlexScIdMap : List (ByteArray × ByteArray) := [
  (ByteArray.mk #[0x02], ByteArray.mk #[0x04]), -- v2_2  -> mv3_43 (PK_EF)
  (ByteArray.mk #[0x04], ByteArray.mk #[0x07]), -- v2_4  -> mv3_58 (UNPK_SK)
  (ByteArray.mk #[0x05], ByteArray.mk #[0x09]), -- v2_5  -> mv3_42 (UNP_EF)
  (ByteArray.mk #[0x08], ByteArray.mk #[0x06]), -- v2_8  -> mv3_39 (SUBE)
  (ByteArray.mk #[0x13], ByteArray.mk #[0x0a]), -- v2_19 -> mv3_53 (MUL_COL17_PK)
  (ByteArray.mk #[0x17], ByteArray.mk #[0x12]), -- v2_23 -> mv3_50 (COLSK, oracle!)
  (ByteArray.mk #[0x29], ByteArray.mk #[0x16])  -- v2_41 -> mv3_47 (SQZ_EF)
]

private inductive Mv3FlexScRel : Array Opcode → Array Opcode → Prop where
  | p_43 : Mv3FlexScRel v2FnOps_2   mv3FnOps_43
  | p_58 : Mv3FlexScRel v2FnOps_4   mv3FnOps_58
  | p_42 : Mv3FlexScRel v2FnOps_5   mv3FnOps_42
  | p_39 : Mv3FlexScRel fnOps_5     mv3FnOps_39
  | p_53 : Mv3FlexScRel fnOps_14    mv3FnOps_53
  | p_47 : Mv3FlexScRel fnOps_30    mv3FnOps_47
  | p_80 : Mv3FlexScRel v2FnOps_111 mv3FnOps_80

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1200000 in
private theorem mv3FlexScRel_remap {o1 o2 : Array Opcode} (h : Mv3FlexScRel o1 o2) :
    OpsRemapInv mv3FlexScIdMap o1 o2 := by
  cases h <;> exact checkOpsRemapList_sound (by decide)

private theorem mv3FlexScMap_ok {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (ctrl : List ControlEntry) :
    ∀ id1 id2, (id1, id2) ∈ mv3FlexScIdMap →
      ∃ b1 b2 o1 o2,
        fnLookup whirD13v2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        (Mv3FlexScRel o1 o2 ∨ OracleCalleeSim whirD13v2_fnTable fn tx tx idx cfg ctrl o1 o2) := by
  intro k1 k2 hmem
  simp only [mv3FlexScIdMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v2FnBody_2,  mv3FnBody_43, v2FnOps_2,  mv3FnOps_43, rfl, decode_v2FnBody_2,  mv3FnLookup_of_hasTable htbl mv3FnLookup_43, decode_mv3FnBody_43, Or.inl .p_43⟩
  · exact ⟨v2FnBody_4,  mv3FnBody_58, v2FnOps_4,  mv3FnOps_58, rfl, decode_v2FnBody_4,  mv3FnLookup_of_hasTable htbl mv3FnLookup_58, decode_mv3FnBody_58, Or.inl .p_58⟩
  · exact ⟨v2FnBody_5,  mv3FnBody_42, v2FnOps_5,  mv3FnOps_42, rfl, decode_v2FnBody_5,  mv3FnLookup_of_hasTable htbl mv3FnLookup_42, decode_mv3FnBody_42, Or.inl .p_42⟩
  · exact ⟨v2FnBody_8,  mv3FnBody_39, fnOps_5,    mv3FnOps_39, rfl, decode_v2FnBody_8,  mv3FnLookup_of_hasTable htbl mv3FnLookup_39, decode_mv3FnBody_39, Or.inl .p_39⟩
  · exact ⟨v2FnBody_19, mv3FnBody_53, fnOps_14,   mv3FnOps_53, rfl, decode_v2FnBody_19, mv3FnLookup_of_hasTable htbl mv3FnLookup_53, decode_mv3FnBody_53, Or.inl .p_53⟩
  · exact ⟨v2FnBody_23, mv3FnBody_50, v2FnOps_23, mv3FnOps_50, rfl, decode_v2FnBody_23, mv3FnLookup_of_hasTable htbl mv3FnLookup_50, decode_mv3FnBody_50, Or.inr (oracle_v2_fn23_to_mv3_fn50 fn htbl tx tx idx cfg hcfg ctrl)⟩
  · exact ⟨v2FnBody_41, mv3FnBody_47, fnOps_30,   mv3FnOps_47, rfl, decode_v2FnBody_41, mv3FnLookup_of_hasTable htbl mv3FnLookup_47, decode_mv3FnBody_47, Or.inl .p_47⟩

set_option maxRecDepth 80000 in
/-- **Certified Shipped `mv3FnBody_80` (`SC_DEG8`, 153 ops):**
    Multi-round degree-8 sumcheck verifier matching pure `F_{p^3}` `scDeg8Spec`. -/
theorem cert_mv3_fn80_SC_DEG8
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV3Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ws : List ScDeg8RoundWitness) (st tailMsg : ByteArray) (claim : EF3)
    (rest alt : List ByteArray)
    (hlen1 : 1 ≤ ws.length) (hlen64 : ws.length ≤ 64) (hstSz : st.size ≤ 64) (hclC : claim.canonical)
    (hok : (scDeg8Spec ws st claim ByteArray.empty).1) :
    let (st', claim', chals') := (scDeg8Spec ws st claim ByteArray.empty).2.1
    ∃ cost, RunsTo cost
      { ops := mv3FnOps_80, ip := 0, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (scDeg8Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_80, ip := mv3FnOps_80.size, codeSep := cs,
        stack := chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
                 st' :: tailMsg :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hrun1 := cert_v2_fn111_SC_DEG8 tx idx cfg whirD13v2_fnTable _ alt _ _ alt whirD13v2_fnTable
    ⟨hcfg, hasWhirD13V2Table_self, rfl, rfl, ws, st, tailMsg, claim, rest, hlen1, hlen64, hstSz, hclC, hok, rfl, rfl, rfl⟩
    cs [sentinelFrame] rfl
  exact bisim_runsTo_flex Mv3FlexScRel mv3FlexScIdMap whirD13v2_fnTable fn tx tx idx cfg hcfg cs ctrl hact
    (fun _ _ h => mv3FlexScRel_remap h) (Or.inl rfl) (mv3FlexScMap_ok htbl tx idx cfg hcfg ctrl)
    .p_80 _ alt _ alt _ hrun1

end CashVM.MiniVmV3Cert
