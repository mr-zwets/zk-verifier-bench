import CashVM.MiniVmV2CertHelpers
import CashVM.WhirD13V2Cert

/-!
# CashVM.MiniVmV2CertFlexBisim

Certifies **3 major WHIR & top-level `ROLE_T0` functions** of shipped `minivm-v2/code/blob1.hex`
via `MiniVmV2Bisim.bisim_runsTo_flex` with 3 pure-kernel oracle callee simulations
(`v2 fn23 → mv2 fn16` `COLSK`, `v2 fn70 → mv2 fn40` `READ_HEAD_EVAL_SLICE`,
`v2 fn86 → mv2 fn54` `READ_HEAD_SHARED`), advancing direct certification from `73 / 83` to **`76 / 83`**:
- `fn78` (`SC_DEG8`, 171 B, 153 ops)
- `fn82` (`EVAL_FINAL_MLE`, 116 B, 105 ops)
- `fn62` (`ROLE_T0`, 298 B, 247 ops) + bidirectional `cert_mv2_roleT0_checked_zero_pad_iff`

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Bisim

/-! ## Section 1: Cross-Transaction `in0` 364-Byte Prefix-Drop Helper -/

def txDropIn0Prefix (n : Nat) (tx : Tx) : Tx :=
  if h : 0 < tx.inputs.size then
    let inp0 := tx.inputs[0]'h
    let inp0' : TxInput := { inp0 with unlockingBytecode := inp0.unlockingBytecode.extract n inp0.unlockingBytecode.size }
    { tx with inputs := tx.inputs.set 0 inp0' h }
  else tx

theorem txDropIn0Prefix_in0 (n : Nat) (tx : Tx) (inp0 : TxInput)
    (hin0 : tx.inputs[0]? = some inp0) :
    (txDropIn0Prefix n tx).inputs[0]? =
      some { inp0 with unlockingBytecode := inp0.unlockingBytecode.extract n inp0.unlockingBytecode.size } := by
  have hpos : 0 < tx.inputs.size := by
    apply Classical.byContradiction; intro hle
    rw [Array.getElem?_eq_none (by omega)] at hin0; cases hin0
  have hget : tx.inputs[0]'hpos = inp0 := by
    rw [Array.getElem?_eq_getElem hpos] at hin0; exact Option.some.inj hin0
  unfold txDropIn0Prefix
  simp only [hpos, ↓reduceDIte, hget]
  rw [Array.getElem?_eq_getElem (by simp [hpos]), Array.getElem_set_self]

/-! ## Section 2: Straight-Line `runLoop` Unrolling & 3 Oracle Callee Simulations -/

private theorem runLoop_err_flex (n : Nat) (st : VmState) (e : VmError) (he : st.error = some e) :
    runLoop n st = st := by
  cases n <;> (unfold runLoop; rw [he])

private theorem runLoop_step_ex {m : Nat} {st : VmState} {sout altOut : List ByteArray}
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

private theorem runLoop_unwind_top {m : Nat} {bo retOps : Array Opcode} {cs retIp retCs : Nat}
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

private def isStraightOracleOp : Opcode → Bool
  | .push _ _ | .opSmallInt _ | .opDup | .opOver | .opPick | .opRot | .opSwap
  | .opToAltStack | .opFromAltStack | .opAdd | .opMul | .opMod | .opLShiftNum
  | .opSplit | .opNip | .opDrop | .opEqualVerify | .opSize | .opNumEqualVerify
  | .opCat | .opBin2Num => true
  | _ => false

private theorem stepActive_straightOracle_eq (op : Opcode) (hop : isStraightOracleOp op = true)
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
      r1.ops = ops1 ∧ r2.ops = ops2 ∧
      r1.codeSep = cs ∧ r2.codeSep = cs ∧
      r1.stack = r2.stack ∧ r1.altStack = r2.altStack ∧
      r1.controlStack = ctrl1 ∧ r2.controlStack = ctrl2 ∧
      r1.fnTable = fn1 ∧ r2.fnTable = fn2 ∧
      r1.tx = tx1 ∧ r2.tx = tx2 ∧
      r1.inputIndex = idx ∧ r2.inputIndex = idx ∧
      r1.cfg = cfg ∧ r2.cfg = cfg ∧
      r1.error = r2.error ∧
      (r1.error = none → r1.ip = ip1 + 1 ∧ r2.ip = ip2 + 1) := by
    cases op <;> simp [isStraightOracleOp] at hop <;>
      dsimp only [r1, r2, s1, s2, stepActive, fail, pushChecked, encodeNumChecked, unaryNumOp, binaryNumOp,
                  binaryCmpOp] <;>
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

private theorem stepOne_straightOracle (st : VmState) (op : Opcode) (hop : isStraightOracleOp op = true)
    (hact : executionIsActive st.controlStack = true) :
    stepOne st op = stepActive st op := by
  cases op <;> (try simp [isStraightOracleOp] at hop) <;> (unfold stepOne; simp [hact])

private theorem sim_straight_one
    {o1 o2 : Array Opcode} {ip1 ip2 cs : Nat} {stk alt sout altOut : List ByteArray}
    {ctrl1 ctrl2 : List ControlEntry} {fn1 fn2 : List (ByteArray × ByteArray)}
    {tx1 tx2 : Tx} {idx : Nat} {cfg : VmConfig} {m : Nat}
    (hact1 : executionIsActive ctrl1 = true) (hact2 : executionIsActive ctrl2 = true) (hne1 : ctrl1 ≠ [])
    (h1 : ip1 < o1.size) (h2 : ip2 < o2.size)
    (heq : o1[ip1]'h1 = o2[ip2]'h2) (hstr : isStraightOracleOp (o1[ip1]'h1) = true)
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
  obtain ⟨m', hm, hstep⟩ := runLoop_step_ex rfl h1 hne1 hrun
  rw [stepOne_straightOracle _ _ hstr hact1] at hstep
  have ⟨hc1r, hres⟩ := stepActive_straightOracle_eq (o1[ip1]'h1) hstr o1 o2 ip1 ip2 cs stk alt ctrl1 ctrl2 fn1 fn2 tx1 tx2 idx cfg
  rcases hres with ⟨err, hErr1⟩ | ⟨stk', alt', hs1, hs2⟩
  · rw [runLoop_err_flex m' _ err hErr1] at hstep
    have hcs := congrArg VmState.controlStack hstep; rw [hc1r] at hcs; exact absurd hcs hne1
  · rw [hs1] at hstep
    refine ⟨m', stk', alt', by omega, hstep, ?_⟩
    apply runsTo_step_eq _ _ (o1[ip1]'h1) rfl h2 heq.symm
    rw [stepOne_straightOracle _ _ hstr hact2]; exact hs2

private theorem sim_straight_n
    (o1 o2 : Array Opcode) (cs : Nat) (ctrl1 ctrl2 : List ControlEntry)
    (fn1 fn2 : List (ByteArray × ByteArray)) (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig)
    (sout altOut : List ByteArray)
    (hact1 : executionIsActive ctrl1 = true) (hact2 : executionIsActive ctrl2 = true) (hne1 : ctrl1 ≠ []) :
    ∀ (k ip1 ip2 m : Nat) (stk alt : List ByteArray),
      ip1 + k ≤ o1.size → ip2 + k ≤ o2.size →
      (∀ j < k, ∃ (h1 : ip1 + j < o1.size) (h2 : ip2 + j < o2.size),
        o1[ip1 + j]'h1 = o2[ip2 + j]'h2 ∧ isStraightOracleOp (o1[ip1 + j]'h1) = true) →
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
  intro k
  induction k with
  | zero => intro ip1 ip2 m stk alt _ _ _ hrun; exact ⟨m, stk, alt, Nat.le_refl _, hrun, runsTo_refl _⟩
  | succ k ih =>
    intro ip1 ip2 m stk alt hle1 hle2 hall hrun
    obtain ⟨h1, h2, heq, hstr⟩ := hall 0 (by omega)
    obtain ⟨m1, stk1, alt1, hm1, hrun1, hr1⟩ :=
      sim_straight_one hact1 hact2 hne1 h1 h2 heq hstr hrun
    have hall' : ∀ j < k, ∃ (h1' : ip1 + 1 + j < o1.size) (h2' : ip2 + 1 + j < o2.size),
        o1[ip1 + 1 + j]'h1' = o2[ip2 + 1 + j]'h2' ∧ isStraightOracleOp (o1[ip1 + 1 + j]'h1') = true := by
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

private theorem sim_invoke_same_straight
    {o1 o2 bo : Array Opcode} {ip1 ip2 cs : Nat} {id1 id2 b1 b2 : ByteArray}
    {stk alt sout altOut : List ByteArray} {ctrl1 ctrl2 : List ControlEntry}
    {fn1 fn2 : List (ByteArray × ByteArray)} {tx1 tx2 : Tx} {idx : Nat} {cfg : VmConfig} {m : Nat}
    (hcfg : OkCfg cfg)
    (hact1 : executionIsActive ctrl1 = true) (hact2 : executionIsActive ctrl2 = true) (hne1 : ctrl1 ≠ [])
    (h1a : ip1 < o1.size) (h1b : ip1 + 1 < o1.size) (h2a : ip2 < o2.size) (h2b : ip2 + 1 < o2.size)
    (hp1 : pushIdOf (o1[ip1]'h1a) = some id1) (hp2 : pushIdOf (o2[ip2]'h2a) = some id2)
    (hi1 : o1[ip1 + 1]'h1b = .opInvoke) (hi2 : o2[ip2 + 1]'h2b = .opInvoke)
    (hlu1 : fnLookup fn1 id1 = some b1) (hdec1 : decodeBytecode b1 = some bo)
    (hlu2 : fnLookup fn2 id2 = some b2) (hdec2 : decodeBytecode b2 = some bo)
    (hbo : ∀ (j : Nat) (hj : j < bo.size), isStraightOracleOp (bo[j]'hj) = true)
    (hrun : runLoop m
      { ops := o1, ip := ip1, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel }) :
    ∃ m' stk' alt', m' ≤ m ∧
      runLoop m'
        { ops := o1, ip := ip1 + 2, codeSep := cs, stack := stk', altStack := alt',
          controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
      RunsTo (2 + bo.size)
        { ops := o2, ip := ip2, codeSep := cs, stack := stk, altStack := alt,
          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := o2, ip := ip2 + 2, codeSep := cs, stack := stk', altStack := alt',
          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
  obtain ⟨m1, hm1, hr1⟩ := runLoop_step_ex rfl h1a hne1 hrun
  rw [stepOne_pushId _ _ id1 hcfg hp1] at hr1; simp only [hact1, ↓reduceIte] at hr1
  obtain ⟨m2, hm2, hr2⟩ := runLoop_step_ex rfl h1b hne1 hr1
  rw [hi1] at hr2
  have hinv1 : stepOne ({ ops := o1, ip := ip1 + 1, codeSep := cs, stack := id1 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opInvoke =
      { ops := bo, ip := 0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .callFrame o1 (ip1 + 2) cs :: ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive; simp [hact1, hlu1, hdec1, Nat.add_assoc]
  rw [hinv1] at hr2
  have hact1' : executionIsActive (.callFrame o1 (ip1 + 2) cs :: ctrl1) = true := by simp [executionIsActive, hact1]
  have hact2' : executionIsActive (.callFrame o2 (ip2 + 2) cs :: ctrl2) = true := by simp [executionIsActive, hact2]
  obtain ⟨m3, stk', alt', hm3, hr3, hbody2⟩ := sim_straight_n bo bo cs
    (.callFrame o1 (ip1 + 2) cs :: ctrl1) (.callFrame o2 (ip2 + 2) cs :: ctrl2)
    fn1 fn2 tx1 tx2 idx cfg sout altOut hact1' hact2' (by simp) bo.size 0 0 m2 stk alt
    (by omega) (by omega) (fun j hj => ⟨by omega, by omega, rfl, by simpa only [Nat.zero_add] using hbo j hj⟩) hr2
  simp only [Nat.zero_add] at hr3 hbody2
  have hrRet := runLoop_unwind_top hr3
  have hsPush2 : RunsTo 1
      { ops := o2, ip := ip2, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      { ops := o2, ip := ip2 + 1, codeSep := cs, stack := id2 :: stk, altStack := alt,
        controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ (o2[ip2]'h2a) rfl h2a rfl
    rw [stepOne_pushId _ _ id2 hcfg hp2]; simp [hact2]
  have hsInv2 : RunsTo 1
      { ops := o2, ip := ip2 + 1, codeSep := cs, stack := id2 :: stk, altStack := alt,
        controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      { ops := bo, ip := 0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := .callFrame o2 (ip2 + 2) cs :: ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opInvoke rfl h2b hi2
    unfold stepOne stepActive; simp [hact2, hlu2, hdec2, Nat.add_assoc]
  have hsUnw2 := runsTo_unwind
    { ops := bo, ip := bo.size, codeSep := cs, stack := stk', altStack := alt',
      controlStack := .callFrame o2 (ip2 + 2) cs :: ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    o2 (ip2 + 2) cs ctrl2 rfl (Nat.le_refl _) rfl
  exact ⟨m3, stk', alt', by omega, hrRet,
    rt_cast_cost (by omega) (runsTo_trans (runsTo_trans (runsTo_trans hsPush2 hsInv2) hbody2) hsUnw2)⟩

private theorem oracle_v2_fn23_to_mv2_fn16
    (fn2 : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn2)
    (tx1 tx2 : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (baseCtrl : List ControlEntry) :
    OracleCalleeSim whirD13v2_fnTable fn2 tx1 tx2 idx cfg baseCtrl v2FnOps_23 mv2FnOps_16 := by
  intro o1' o2' retIp retCs cs stk alt sout altOut inner1 inner2 m2 hact1 hact2 hrun
  let c1 := (.callFrame o1' retIp retCs :: inner1) ++ [sentinelFrame]
  let c2 := (.callFrame o2' retIp retCs :: inner2) ++ baseCtrl
  have hc1a : executionIsActive c1 = true := by simp [c1, executionIsActive, hact1]
  have hc2a : executionIsActive c2 = true := by simp [c2, executionIsActive, hact2]
  have hc1ne : c1 ≠ [] := by simp [c1]
  have hlu21 := mv2FnLookup_of_hasTable htbl mv2FnLookup_21
  have hlu15 := mv2FnLookup_of_hasTable htbl mv2FnLookup_15
  have hlu26 := mv2FnLookup_of_hasTable htbl mv2FnLookup_26
  have hstr28 : ∀ (j : Nat) (hj : j < v2FnOps_28.size), isStraightOracleOp (v2FnOps_28[j]'hj) = true := by
    intro j hj
    have hc : j = 0 ∨ j = 1 := by simp [v2FnOps_28] at hj; omega
    rcases hc with rfl | rfl <;> rfl
  have hstr17 : ∀ (j : Nat) (hj : j < fnOps_17.size), isStraightOracleOp (fnOps_17[j]'hj) = true := by
    intro j hj
    have hc : j = 0 := by simp [fnOps_17] at hj; omega
    subst hc; rfl
  have simSeg : ∀ (k ip1 ip2 m : Nat) (s a : List ByteArray),
      ip1 + k ≤ v2FnOps_23.size → ip2 + k ≤ mv2FnOps_16.size →
      (∀ j < k, ∃ (h1 : ip1 + j < v2FnOps_23.size) (h2 : ip2 + j < mv2FnOps_16.size),
        v2FnOps_23[ip1 + j]'h1 = mv2FnOps_16[ip2 + j]'h2 ∧ isStraightOracleOp (v2FnOps_23[ip1 + j]'h1) = true) →
      runLoop m { ops := v2FnOps_23, ip := ip1, codeSep := cs, stack := s, altStack := a,
                  controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' s' a', m' ≤ m ∧
        runLoop m' { ops := v2FnOps_23, ip := ip1 + k, codeSep := cs, stack := s', altStack := a',
                     controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo k { ops := mv2FnOps_16, ip := ip2, codeSep := cs, stack := s, altStack := a,
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
                 { ops := mv2FnOps_16, ip := ip2 + k, codeSep := cs, stack := s', altStack := a',
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
    fun k ip1 ip2 m s a h1 h2 hall hr => sim_straight_n v2FnOps_23 mv2FnOps_16 cs c1 c2 whirD13v2_fnTable fn2 tx1 tx2 idx cfg sout altOut hc1a hc2a hc1ne k ip1 ip2 m s a h1 h2 hall hr
  have simFn34 : ∀ (ip1 ip2 m : Nat) (s a : List ByteArray)
      (h1a : ip1 < v2FnOps_23.size) (h1b : ip1 + 1 < v2FnOps_23.size)
      (h2_0 : ip2 < mv2FnOps_16.size) (h2_1 : ip2 + 1 < mv2FnOps_16.size)
      (h2_2 : ip2 + 2 < mv2FnOps_16.size) (h2_3 : ip2 + 3 < mv2FnOps_16.size) (h2_4 : ip2 + 4 < mv2FnOps_16.size),
      pushIdOf (v2FnOps_23[ip1]'h1a) = some (ByteArray.mk #[0x22]) → v2FnOps_23[ip1 + 1]'h1b = .opInvoke →
      mv2FnOps_16[ip2]'h2_0 = .opSmallInt 7 → mv2FnOps_16[ip2 + 1]'h2_1 = .opMul →
      pushIdOf (mv2FnOps_16[ip2 + 2]'h2_2) = some (ByteArray.mk #[0x0f]) →
      mv2FnOps_16[ip2 + 3]'h2_3 = .opInvoke → mv2FnOps_16[ip2 + 4]'h2_4 = .opMod →
      runLoop m { ops := v2FnOps_23, ip := ip1, codeSep := cs, stack := s, altStack := a,
                  controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } →
      ∃ m' s' a', m' ≤ m ∧
        runLoop m' { ops := v2FnOps_23, ip := ip1 + 2, codeSep := cs, stack := s', altStack := a',
                     controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } =
          { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
            controlStack := [], fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
        RunsTo 6 { ops := mv2FnOps_16, ip := ip2, codeSep := cs, stack := s, altStack := a,
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
                 { ops := mv2FnOps_16, ip := ip2 + 5, codeSep := cs, stack := s', altStack := a',
                   controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    intro ip1 ip2 m s a h1a h1b h2_0 h2_1 h2_2 h2_3 h2_4 hp34 hi34 hm0 hm1 hm2 hm3 hm4 hr
    obtain ⟨ma, _, hra⟩ := runLoop_step_ex rfl h1a hc1ne hr
    rw [stepOne_pushId _ _ _ hcfg hp34] at hra; simp only [hc1a, ↓reduceIte] at hra
    obtain ⟨mb, _, hrb⟩ := runLoop_step_ex rfl h1b hc1ne hra
    rw [hi34] at hrb
    have hinv34 : stepOne ({ ops := v2FnOps_23, ip := ip1 + 1, codeSep := cs, stack := ByteArray.mk #[0x22] :: s, altStack := a, controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opInvoke =
        { ops := v2FnOps_34, ip := 0, codeSep := cs, stack := s, altStack := a,
          controlStack := .callFrame v2FnOps_23 (ip1 + 2) cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
      unfold stepOne stepActive; simp [hc1a, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x22]) = some v2FnBody_34 from rfl, decode_v2FnBody_34, Nat.add_assoc]
    rw [hinv34] at hrb
    have hc1b : executionIsActive (.callFrame v2FnOps_23 (ip1 + 2) cs :: c1) = true := by simp [executionIsActive, hc1a]
    obtain ⟨mc, s1, a1, _, hrc, hr2_01⟩ := sim_straight_n v2FnOps_34 mv2FnOps_16 cs
      (.callFrame v2FnOps_23 (ip1 + 2) cs :: c1) c2 whirD13v2_fnTable fn2 tx1 tx2 idx cfg sout altOut hc1b hc2a (by simp)
      2 0 ip2 mb s a (by decide) (by omega)
      (fun j hj => by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · exact ⟨by decide, h2_0, hm0.symm, by decide⟩
        · exact ⟨by decide, h2_1, hm1.symm, by decide⟩) hrb
    obtain ⟨md, s2, a2, _, hrd, hr2_23⟩ := sim_invoke_same_straight hcfg hc1b hc2a (by simp)
      (by decide : 2 < v2FnOps_34.size) (by decide : 3 < v2FnOps_34.size) h2_2 h2_3
      (by decide) hm2 rfl hm3 (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x16]) = some v2FnBody_22 from rfl)
      decode_v2FnBody_22 hlu15 decode_mv2FnBody_15 hstr17 hrc
    obtain ⟨me, s3, a3, _, hre, hr2_4⟩ := sim_straight_one hc1b hc2a (by simp)
      (by decide : 4 < v2FnOps_34.size) h2_4 hm4.symm (by decide) hrd
    have hret := runLoop_unwind_top hre
    exact ⟨me, s3, a3, by omega, hret, rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hr2_01 hr2_23) hr2_4)⟩
  obtain ⟨m_1, s_1, a_1, _, hr_1, r_1⟩ := simSeg 1 0 0 m2 stk alt (by decide) (by decide)
    (fun j hj => by cases j with | zero => exact ⟨by decide, by decide, rfl, by decide⟩ | succ _ => omega) hrun
  obtain ⟨m_2, s_2, a_2, _, hr_2, r_2⟩ := sim_invoke_same_straight (o1 := v2FnOps_23) (o2 := mv2FnOps_16) (ip1 := 1) (ip2 := 1) hcfg hc1a hc2a hc1ne
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl) decode_v2FnBody_28 hlu21 decode_mv2FnBody_21 hstr28 hr_1
  obtain ⟨m_3, s_3, a_3, _, hr_3, r_3⟩ := simSeg 3 3 3 m_2 s_2 a_2 (by decide) (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_2
  obtain ⟨m_4, s_4, a_4, _, hr_4, r_4⟩ := sim_invoke_same_straight (o1 := v2FnOps_23) (o2 := mv2FnOps_16) (ip1 := 6) (ip2 := 6) hcfg hc1a hc2a hc1ne
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl) decode_v2FnBody_28 hlu21 decode_mv2FnBody_21 hstr28 hr_3
  obtain ⟨m_5, s_5, a_5, _, hr_5, r_5⟩ := simSeg 4 8 8 m_4 s_4 a_4 (by decide) (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_4
  obtain ⟨m_6, s_6, a_6, _, hr_6, r_6⟩ := simFn34 12 12 m_5 s_5 a_5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) rfl rfl hr_5
  obtain ⟨m_7, s_7, a_7, _, hr_7, r_7⟩ := simSeg 1 14 17 m_6 s_6 a_6 (by decide) (by decide)
    (fun j hj => by cases j with | zero => exact ⟨by decide, by decide, rfl, by decide⟩ | succ _ => omega) hr_6
  obtain ⟨m_8, s_8, a_8, _, hr_8, r_8⟩ := sim_invoke_same_straight (o1 := v2FnOps_23) (o2 := mv2FnOps_16) (ip1 := 15) (ip2 := 18) hcfg hc1a hc2a hc1ne
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl) decode_v2FnBody_28 hlu21 decode_mv2FnBody_21 hstr28 hr_7
  obtain ⟨m_9, s_9, a_9, _, hr_9, r_9⟩ := simSeg 3 17 20 m_8 s_8 a_8 (by decide) (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_8
  obtain ⟨m_10, s_10, a_10, _, hr_10, r_10⟩ := sim_invoke_same_straight (o1 := v2FnOps_23) (o2 := mv2FnOps_16) (ip1 := 20) (ip2 := 23) hcfg hc1a hc2a hc1ne
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl) decode_v2FnBody_28 hlu21 decode_mv2FnBody_21 hstr28 hr_9
  obtain ⟨m_11, s_11, a_11, _, hr_11, r_11⟩ := simSeg 4 22 25 m_10 s_10 a_10 (by decide) (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_10
  obtain ⟨m_12a, _, hr_12a⟩ := runLoop_step_ex rfl (by decide : 26 < v2FnOps_23.size) hc1ne hr_11
  rw [stepOne_pushId _ _ (ByteArray.mk #[0x2f]) hcfg rfl] at hr_12a; simp only [hc1a, ↓reduceIte] at hr_12a
  obtain ⟨m_12b, _, hr_12b⟩ := runLoop_step_ex rfl (by decide : 27 < v2FnOps_23.size) hc1ne hr_12a
  have hinv47 : stepOne ({ ops := v2FnOps_23, ip := 27, codeSep := cs, stack := ByteArray.mk #[0x2f] :: s_11, altStack := a_11, controlStack := c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opInvoke =
      { ops := v2FnOps_47, ip := 0, codeSep := cs, stack := s_11, altStack := a_11,
        controlStack := .callFrame v2FnOps_23 28 cs :: c1, fnTable := whirD13v2_fnTable, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive; simp [hc1a, show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2f]) = some v2FnBody_47 from rfl, decode_v2FnBody_47]
  rw [show v2FnOps_23[27]'(by decide) = .opInvoke from rfl, hinv47] at hr_12b
  have hc1_47 : executionIsActive (.callFrame v2FnOps_23 28 cs :: c1) = true := by simp [executionIsActive, hc1a]
  have hc2_26 : executionIsActive (.callFrame mv2FnOps_16 31 cs :: c2) = true := by simp [executionIsActive, hc2a]
  obtain ⟨m_12c, s_12c, a_12c, _, hr_12c, r_12c⟩ := sim_invoke_same_straight (o1 := v2FnOps_47) (o2 := mv2FnOps_26) (ip1 := 0) (ip2 := 0) hcfg hc1_47 hc2_26 (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl) decode_v2FnBody_28 hlu21 decode_mv2FnBody_21 hstr28 hr_12b
  obtain ⟨m_12d, s_12d, a_12d, _, hr_12d, r_12d⟩ := sim_straight_one (o1 := v2FnOps_47) (o2 := mv2FnOps_26) (ip1 := 2) (ip2 := 2) (fn2 := fn2) (tx2 := tx2) hc1_47 hc2_26 (by simp)
    (by decide) (by decide) rfl (by decide) hr_12c
  obtain ⟨m_12e, s_12e, a_12e, _, hr_12e, r_12e⟩ := sim_invoke_same_straight (o1 := v2FnOps_47) (o2 := mv2FnOps_26) (ip1 := 3) (ip2 := 3) hcfg hc1_47 hc2_26 (by simp)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x1c]) = some v2FnBody_28 from rfl) decode_v2FnBody_28 hlu21 decode_mv2FnBody_21 hstr28 hr_12d
  have hr_12 := runLoop_unwind_top hr_12e
  have r_12 : RunsTo 11
      { ops := mv2FnOps_16, ip := 29, codeSep := cs, stack := s_11, altStack := a_11,
        controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_16, ip := 31, codeSep := cs, stack := s_12e, altStack := a_12e,
        controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
    have hp26 : RunsTo 1
        { ops := mv2FnOps_16, ip := 29, codeSep := cs, stack := s_11, altStack := a_11,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_16, ip := 30, codeSep := cs, stack := ByteArray.mk #[0x1a] :: s_11, altStack := a_11,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_step_eq _ _ (mv2FnOps_16[29]'(by decide)) rfl (show 29 < mv2FnOps_16.size by decide) rfl
        (by rw [stepOne_pushId _ _ (ByteArray.mk #[0x1a]) hcfg rfl]; simp [hc2a])
    have hi26 : RunsTo 1
        { ops := mv2FnOps_16, ip := 30, codeSep := cs, stack := ByteArray.mk #[0x1a] :: s_11, altStack := a_11,
          controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_26, ip := 0, codeSep := cs, stack := s_11, altStack := a_11,
          controlStack := .callFrame mv2FnOps_16 31 cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } :=
      runsTo_step_eq _ _ .opInvoke rfl (show 30 < mv2FnOps_16.size by decide) rfl
        (by unfold stepOne stepActive; simp [hc2a, hlu26, decode_mv2FnBody_26])
    have hu26 := runsTo_unwind
      { ops := mv2FnOps_26, ip := mv2FnOps_26.size, codeSep := cs, stack := s_12e, altStack := a_12e,
        controlStack := .callFrame mv2FnOps_16 31 cs :: c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
      mv2FnOps_16 31 cs c2 rfl (Nat.le_refl _) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hp26 hi26) r_12c) r_12d) r_12e) hu26)
  obtain ⟨m_13, s_13, a_13, _, hr_13, r_13⟩ := simSeg 1 28 31 m_12e s_12e a_12e (by decide) (by decide)
    (fun j hj => by cases j with | zero => exact ⟨by decide, by decide, rfl, by decide⟩ | succ _ => omega) hr_12
  obtain ⟨m_14, s_14, a_14, _, hr_14, r_14⟩ := simFn34 29 32 m_13 s_13 a_13
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) rfl rfl hr_13
  obtain ⟨m_15, s_15, a_15, _, hr_15, r_15⟩ := simSeg 5 31 37 m_14 s_14 a_14 (by decide) (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr_14
  have hrFin := runLoop_unwind_top hr_15
  have rUnw := runsTo_unwind
    { ops := mv2FnOps_16, ip := mv2FnOps_16.size, codeSep := cs, stack := s_15, altStack := a_15,
      controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    o2' retIp retCs (inner2 ++ baseCtrl) rfl (Nat.le_refl _) rfl
  exact ⟨m_15, _, s_15, a_15, by omega, hrFin,
    runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans
        (runsTo_trans r_1 r_2) r_3) r_4) r_5) r_6) r_7) r_8) r_9) r_10) r_11) r_12) r_13) r_14) r_15) rUnw⟩

private theorem sim_read_in0_prefix5
    {o1 o2 : Array Opcode} {cs : Nat} {stk alt sout altOut : List ByteArray}
    {ctrl1 ctrl2 : List ControlEntry} {fn1 fn2 : List (ByteArray × ByteArray)}
    {tx2 : Tx} {inp0 : TxInput} {idx : Nat} {cfg : VmConfig} {m off1 : Nat} {b1 b2 : ByteArray}
    (hcfg : OkCfg cfg) (hin0 : tx2.inputs[0]? = some inp0) (hleIn0 : inp0.unlockingBytecode.size ≤ 10000)
    (hge364 : 364 ≤ inp0.unlockingBytecode.size)
    (hoff1F : FitsNum (Int.ofNat off1)) (hoff2F : FitsNum (Int.ofNat (off1 + 364)))
    (hb1 : b1 = encodeScriptNum (Int.ofNat off1)) (hb2 : b2 = encodeScriptNum (Int.ofNat (off1 + 364)))
    (hact1 : executionIsActive ctrl1 = true) (hact2 : executionIsActive ctrl2 = true) (hne1 : ctrl1 ≠ [])
    (ho1 : 5 ≤ o1.size) (ho2 : 5 ≤ o2.size)
    (h1_0 : o1[0]'(by omega) = .push .op0 ByteArray.empty) (h1_1 : o1[1]'(by omega) = .opInputBytecode)
    (h1_2 : o1[2]'(by omega) = .push (.direct 2) b1) (h1_3 : o1[3]'(by omega) = .opSplit) (h1_4 : o1[4]'(by omega) = .opNip)
    (h2_0 : o2[0]'(by omega) = .push .op0 ByteArray.empty) (h2_1 : o2[1]'(by omega) = .opInputBytecode)
    (h2_2 : o2[2]'(by omega) = .push (.direct 2) b2) (h2_3 : o2[3]'(by omega) = .opSplit) (h2_4 : o2[4]'(by omega) = .opNip)
    (hmin1 : isMinimalPush (.direct 2) b1 = true) (hmin2 : isMinimalPush (.direct 2) b2 = true)
    (hbsz1 : b1.size ≤ 10000) (hbsz2 : b2.size ≤ 10000)
    (hrun : runLoop m
      { ops := o1, ip := 0, codeSep := cs, stack := stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := txDropIn0Prefix 364 tx2, inputIndex := idx, cfg := cfg, error := none } =
      { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
        controlStack := [], fnTable := fn1, tx := txDropIn0Prefix 364 tx2, inputIndex := idx, cfg := cfg, error := some .outOfFuel }) :
    ∃ m', m' ≤ m ∧
      let slice := inp0.unlockingBytecode.extract (off1 + 364) inp0.unlockingBytecode.size
      runLoop m'
        { ops := o1, ip := 5, codeSep := cs, stack := slice :: stk, altStack := alt,
          controlStack := ctrl1, fnTable := fn1, tx := txDropIn0Prefix 364 tx2, inputIndex := idx, cfg := cfg, error := none } =
        { ops := #[.opReturn], ip := 0, codeSep := 0, stack := sout, altStack := altOut,
          controlStack := [], fnTable := fn1, tx := txDropIn0Prefix 364 tx2, inputIndex := idx, cfg := cfg, error := some .outOfFuel } ∧
      RunsTo 5
        { ops := o2, ip := 0, codeSep := cs, stack := stk, altStack := alt,
          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
        { ops := o2, ip := 5, codeSep := cs, stack := slice :: stk, altStack := alt,
          controlStack := ctrl2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none } := by
  let tx1 := txDropIn0Prefix 364 tx2
  let u1 := inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size
  have hin1 : tx1.inputs[0]? = some { inp0 with unlockingBytecode := u1 } := txDropIn0Prefix_in0 364 tx2 inp0 hin0
  have hu1Sz : u1.size = inp0.unlockingBytecode.size - 364 := by
    rw [ba_size_extract _ 364 _ (by omega)]; omega
  have hu1Le : u1.size ≤ 10000 := by omega
  obtain ⟨m1, _, hr1⟩ := runLoop_step_ex rfl (by omega : 0 < o1.size) hne1 hrun
  rw [h1_0] at hr1
  have hs0 : stepOne ({ ops := o1, ip := 0, codeSep := cs, stack := stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) (.push .op0 ByteArray.empty) =
      { ops := o1, ip := 1, codeSep := cs, stack := encodeScriptNum 0 :: stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive; simp only [hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, isMinimalPush, hcfg.1]
    exact pushChecked_okCfg hcfg (by decide) _
  rw [hs0] at hr1
  obtain ⟨m2, _, hr2⟩ := runLoop_step_ex rfl (by omega : 1 < o1.size) hne1 hr1
  rw [h1_1] at hr2
  have hs1 : stepOne ({ ops := o1, ip := 1, codeSep := cs, stack := encodeScriptNum 0 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opInputBytecode =
      { ops := o1, ip := 2, codeSep := cs, stack := u1 :: stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive
    have h0eq : encodeScriptNum 0 = encodeScriptNum (Int.ofNat 0) := rfl
    rw [h0eq]
    simp only [hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
               decodeNum_okCfg_encode hcfg (fitsNum_small 0 (by decide)),
               show ¬ (Int.ofNat 0 < 0) by decide,
               show (Int.ofNat 0).toNat = 0 from rfl, hin1]
    exact pushChecked_okCfg hcfg hu1Le _
  rw [hs1] at hr2
  obtain ⟨m3, _, hr3⟩ := runLoop_step_ex rfl (by omega : 2 < o1.size) hne1 hr2
  rw [h1_2] at hr3
  have hs2 : stepOne ({ ops := o1, ip := 2, codeSep := cs, stack := u1 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) (.push (.direct 2) b1) =
      { ops := o1, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat off1) :: u1 :: stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive; simp only [hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmin1, hcfg.1, ← hb1]
    exact pushChecked_okCfg hcfg hbsz1 _
  rw [hs2] at hr3
  obtain ⟨m4, _, hr4⟩ := runLoop_step_ex rfl (by omega : 3 < o1.size) hne1 hr3
  rw [h1_3] at hr4
  have hoff1Le : off1 ≤ u1.size := by
    apply Classical.byContradiction; intro hgt
    have hs3err : stepOne ({ ops := o1, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat off1) :: u1 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opSplit =
        fail ({ ops := o1, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat off1) :: u1 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none }) .invalidSplitIndex := by
      unfold stepOne stepActive
      simp only [hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_okCfg_encode hcfg hoff1F,
                 show (Int.ofNat off1).toNat = off1 from rfl, decide_eq_true (show off1 > u1.size by omega),
                 Bool.or_true, ↓reduceIte]
    rw [hs3err, runLoop_err_flex m4 _ .invalidSplitIndex rfl] at hr4
    exact absurd (congrArg VmState.controlStack hr4) hne1
  have hs3 : stepOne ({ ops := o1, ip := 3, codeSep := cs, stack := encodeScriptNum (Int.ofNat off1) :: u1 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opSplit =
      { ops := o1, ip := 4, codeSep := cs, stack := u1.extract off1 u1.size :: u1.extract 0 off1 :: stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive
    simp only [hact1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodeNum_okCfg_encode hcfg hoff1F,
               Int.not_lt.mpr (Int.ofNat_nonneg _), decide_false, Bool.false_or,
               show (Int.ofNat off1).toNat = off1 from rfl, decide_eq_false (show ¬ (off1 > u1.size) by omega),
               Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hs3] at hr4
  obtain ⟨m5, _, hr5⟩ := runLoop_step_ex rfl (by omega : 4 < o1.size) hne1 hr4
  rw [h1_4] at hr5
  have hs4 : stepOne ({ ops := o1, ip := 4, codeSep := cs, stack := u1.extract off1 u1.size :: u1.extract 0 off1 :: stk, altStack := alt, controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none  }) .opNip =
      { ops := o1, ip := 5, codeSep := cs, stack := u1.extract off1 u1.size :: stk, altStack := alt,
        controlStack := ctrl1, fnTable := fn1, tx := tx1, inputIndex := idx, cfg := cfg, error := none } := by
    unfold stepOne stepActive; simp [hact1]
  rw [hs4] at hr5
  have hsliceEq : u1.extract off1 u1.size = inp0.unlockingBytecode.extract (off1 + 364) inp0.unlockingBytecode.size := by
    have hex := ba_extract_extract inp0.unlockingBytecode 364 inp0.unlockingBytecode.size off1 (u1.size - off1) (by omega) (by omega)
    rw [show off1 + (u1.size - off1) = u1.size by omega, show 364 + off1 = off1 + 364 by omega,
        show off1 + 364 + (u1.size - off1) = inp0.unlockingBytecode.size by omega] at hex
    exact hex
  rw [hsliceEq] at hr5
  refine ⟨m5, by omega, hr5, ?_⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact2 (by omega) h2_0 (by decide) (by decide)
  apply rt_inputBytecode hcfg hact2 (by omega) h2_1 (fitsNum_small 0 (by decide)) hin0 hleIn0
  apply rt_push (.direct 2) b2 hcfg hact2 (by omega) h2_2 hmin2 hbsz2
  rw [hb2]
  apply rt_split hcfg hact2 (by omega) h2_3 hoff2F (by omega)
  apply rt_nip hact2 (by omega) h2_4
  exact runsTo_refl _

private theorem oracle_v2_fn70_to_mv2_fn40
    (fn2 : List (ByteArray × ByteArray)) (tx2 : Tx) (inp0 : TxInput)
    (hin0 : tx2.inputs[0]? = some inp0) (hleIn0 : inp0.unlockingBytecode.size ≤ 10000)
    (hge364 : 364 ≤ inp0.unlockingBytecode.size)
    (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (baseCtrl : List ControlEntry) :
    OracleCalleeSim whirD13v2_fnTable fn2 (txDropIn0Prefix 364 tx2) tx2 idx cfg baseCtrl v2FnOps_70 mv2FnOps_40 := by
  intro o1' o2' retIp retCs cs stk alt sout altOut inner1 inner2 m2 hact1 hact2 hrun
  let c1 := (.callFrame o1' retIp retCs :: inner1) ++ [sentinelFrame]
  let c2 := (.callFrame o2' retIp retCs :: inner2) ++ baseCtrl
  have hc1a : executionIsActive c1 = true := by simp [c1, executionIsActive, hact1]
  have hc2a : executionIsActive c2 = true := by simp [c2, executionIsActive, hact2]
  have hc1ne : c1 ≠ [] := by simp [c1]
  have hb3260 : ByteArray.mk #[0xbc, 0x0c] = encodeScriptNum (Int.ofNat 3260) :=
    (encodeScriptNum_of_pos_bytes 3260 [0xbc, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hb3624 : ByteArray.mk #[0x28, 0x0e] = encodeScriptNum (Int.ofNat (3260 + 364)) :=
    (encodeScriptNum_of_pos_bytes 3624 [0x28, 0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  obtain ⟨m1, hm1, hr1, r1⟩ := sim_read_in0_prefix5 (o1 := v2FnOps_70) (o2 := mv2FnOps_40) hcfg hin0 hleIn0 hge364
    (fitsNum_small 3260 (by decide)) (fitsNum_small 3624 (by decide)) hb3260 hb3624 hc1a hc2a hc1ne
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hrun
  obtain ⟨m3, s3, a3, hm3, hr3, r3⟩ := sim_straight_n v2FnOps_70 mv2FnOps_40 cs c1 c2
    whirD13v2_fnTable fn2 (txDropIn0Prefix 364 tx2) tx2 idx cfg sout altOut hc1a hc2a hc1ne
    3 5 5 m1 _ alt (by decide) (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr1
  have hrFin := runLoop_unwind_top hr3
  have rUnw := runsTo_unwind
    { ops := mv2FnOps_40, ip := mv2FnOps_40.size, codeSep := cs, stack := s3, altStack := a3,
      controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    o2' retIp retCs (inner2 ++ baseCtrl) rfl (Nat.le_refl _) rfl
  exact ⟨m3, _, s3, a3, by omega, hrFin, runsTo_trans (runsTo_trans r1 r3) rUnw⟩

private theorem oracle_v2_fn86_to_mv2_fn54
    (fn2 : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn2) (tx2 : Tx) (inp0 : TxInput)
    (hin0 : tx2.inputs[0]? = some inp0) (hleIn0 : inp0.unlockingBytecode.size ≤ 10000)
    (hge364 : 364 ≤ inp0.unlockingBytecode.size)
    (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (baseCtrl : List ControlEntry) :
    OracleCalleeSim whirD13v2_fnTable fn2 (txDropIn0Prefix 364 tx2) tx2 idx cfg baseCtrl v2FnOps_86 mv2FnOps_54 := by
  intro o1' o2' retIp retCs cs stk alt sout altOut inner1 inner2 m2 hact1 hact2 hrun
  let c1 := (.callFrame o1' retIp retCs :: inner1) ++ [sentinelFrame]
  let c2 := (.callFrame o2' retIp retCs :: inner2) ++ baseCtrl
  have hc1a : executionIsActive c1 = true := by simp [c1, executionIsActive, hact1]
  have hc2a : executionIsActive c2 = true := by simp [c2, executionIsActive, hact2]
  have hc1ne : c1 ≠ [] := by simp [c1]
  have hlu14 := mv2FnLookup_of_hasTable htbl mv2FnLookup_14
  have hstr7 : ∀ (j : Nat) (hj : j < v2FnOps_7.size), isStraightOracleOp (v2FnOps_7[j]'hj) = true := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 := by simp [v2FnOps_7] at hj; omega
    rcases hc with rfl | rfl | rfl <;> rfl
  have hb6676 : ByteArray.mk #[0x14, 0x1a] = encodeScriptNum (Int.ofNat 6676) :=
    (encodeScriptNum_of_pos_bytes 6676 [0x14, 0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hb7040 : ByteArray.mk #[0x80, 0x1b] = encodeScriptNum (Int.ofNat (6676 + 364)) :=
    (encodeScriptNum_of_pos_bytes 7040 [0x80, 0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  obtain ⟨m1, hm1, hr1, r1⟩ := sim_read_in0_prefix5 (o1 := v2FnOps_86) (o2 := mv2FnOps_54) hcfg hin0 hleIn0 hge364
    (fitsNum_small 6676 (by decide)) (fitsNum_small 7040 (by decide)) hb6676 hb7040 hc1a hc2a hc1ne
    (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hrun
  obtain ⟨m3, s3, a3, hm3, hr3, r3⟩ := sim_straight_n v2FnOps_86 mv2FnOps_54 cs c1 c2
    whirD13v2_fnTable fn2 (txDropIn0Prefix 364 tx2) tx2 idx cfg sout altOut hc1a hc2a hc1ne
    8 5 5 m1 _ alt (by decide) (by decide)
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr1
  obtain ⟨m4, s4, a4, hm4, hr4, r4⟩ := sim_invoke_same_straight (o1 := v2FnOps_86) (o2 := mv2FnOps_54) (ip1 := 13) (ip2 := 13) hcfg hc1a hc2a hc1ne
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x07]) = some v2FnBody_7 from rfl)
    decode_v2FnBody_7 hlu14 decode_mv2FnBody_14 hstr7 hr3
  obtain ⟨m5, s5, a5, hm5, hr5, r5⟩ := sim_straight_n v2FnOps_86 mv2FnOps_54 cs c1 c2
    whirD13v2_fnTable fn2 (txDropIn0Prefix 364 tx2) tx2 idx cfg sout altOut hc1a hc2a hc1ne
    5 15 15 m4 s4 a4 (by decide) (by decide)
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, rfl, by decide⟩) hr4
  have hrFin := runLoop_unwind_top hr5
  have rUnw := runsTo_unwind
    { ops := mv2FnOps_54, ip := mv2FnOps_54.size, codeSep := cs, stack := s5, altStack := a5,
      controlStack := c2, fnTable := fn2, tx := tx2, inputIndex := idx, cfg := cfg, error := none }
    o2' retIp retCs (inner2 ++ baseCtrl) rfl (Nat.le_refl _) rfl
  exact ⟨m5, _, s5, a5, by omega, hrFin, runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans r1 r3) r4) r5) rUnw⟩

/-! ## Section 3: Chunked Decodes, `OpsRemapInv`, and `noTx` for `fn78`, `fn82`, `fn62` -/

private theorem array_noTx_of_chunks (chunks : List (Array Opcode)) {arr : Array Opcode}
    (hflat : arr.toList = (chunks.map Array.toList).flatten)
    (hall : ∀ a ∈ chunks, a.toList.all isNoTxOp = true) :
    ∀ i (hi : i < arr.size), isNoTxOp (arr[i]'hi) = true := by
  have hL : arr.toList.all isNoTxOp = true := by
    rw [hflat, List.all_flatten, List.all_map]
    exact List.all_eq_true.mpr (fun a ha => hall a ha)
  intro i hi
  exact List.all_eq_true.mp hL _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

private theorem array_noTx_of_decide {arr : Array Opcode} (h : arr.toList.all isNoTxOp = true) :
    ∀ i (hi : i < arr.size), isNoTxOp (arr[i]'hi) = true := by
  intro i hi; exact List.all_eq_true.mp h _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

def mv2FlexMathIdMap : List (ByteArray × ByteArray) := [
  (ByteArray.mk #[0x02], ByteArray.mk #[0x03]),
  (ByteArray.mk #[0x04], ByteArray.mk #[0x09]),
  (ByteArray.mk #[0x05], ByteArray.mk #[0x07]),
  (ByteArray.mk #[0x06], ByteArray.mk #[0x11]),
  (ByteArray.mk #[0x07], ByteArray.mk #[0x0e]),
  (ByteArray.mk #[0x08], ByteArray.mk #[0x05]),
  (ByteArray.mk #[0x09], ByteArray.mk #[0x0a]),
  (ByteArray.mk #[0x0a], ByteArray.mk #[0x0c]),
  (ByteArray.mk #[0x13], ByteArray.mk #[0x0b]),
  (ByteArray.mk #[0x16], ByteArray.mk #[0x0f]),
  (ByteArray.mk #[0x1c], ByteArray.mk #[0x15]),
  (ByteArray.mk #[0x1f], ByteArray.mk #[0x12]),
  (ByteArray.mk #[0x26], ByteArray.mk #[0x18]),
  (ByteArray.mk #[0x27], ByteArray.mk #[0x19]),
  (ByteArray.mk #[0x28], ByteArray.mk #[0x42]),
  (ByteArray.mk #[0x29], ByteArray.mk #[0x13]),
  (ByteArray.mk #[0x31], ByteArray.mk #[0x1d]),
  (ByteArray.mk #[0x4a], ByteArray.mk #[0x2c]),
  (ByteArray.mk #[0x59], ByteArray.mk #[0x37]),
  (ByteArray.mk #[0x62], ByteArray.mk #[0x45]),
  (ByteArray.mk #[0x63], ByteArray.mk #[0x46]),
  (ByteArray.mk #[0x0c], ByteArray.mk #[0x04]),
  (ByteArray.mk #[0x2f], ByteArray.mk #[0x1a]),
  (ByteArray.mk #[0x41], ByteArray.mk #[0x21]),
  (ByteArray.mk #[0x61], ByteArray.mk #[0x44]),
  (ByteArray.mk #[0x65], ByteArray.mk #[0x48]),
  (ByteArray.mk #[0x66], ByteArray.mk #[0x49]),
  (ByteArray.mk #[0x67], ByteArray.mk #[0x4a]),
  (ByteArray.mk #[0x68], ByteArray.mk #[0x4b]),
  (ByteArray.mk #[0x17], ByteArray.mk #[0x10]),
  (ByteArray.mk #[0x6f], ByteArray.mk #[0x4e]),
  (ByteArray.mk #[0x73], ByteArray.mk #[0x52])
]

def mv2FlexRoleT0IdMap : List (ByteArray × ByteArray) :=
  mv2FlexMathIdMap ++ [
    (ByteArray.mk #[0x46], ByteArray.mk #[0x28]),
    (ByteArray.mk #[0x56], ByteArray.mk #[0x36]),
    (ByteArray.mk #[0x3e], ByteArray.mk #[0x3e])
  ]

private def mv2FnOps_78_c0 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .opSmallInt 16, .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum]
private def mv2FnOps_78_b0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x02, 0xc0, 0x00, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x01, 0x13, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x53, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x60, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x57, 0x8a, 0x02, 0x88, 0x00, 0x8d]
private def mv2FnOps_78_c1 : Array Opcode := #[
  .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 7, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .opSmallInt 11, .opInvoke, .opAdd]
private def mv2FnOps_78_b1 : List UInt8 := [0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x57, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x5b, 0x8a, 0x93]
private def mv2FnOps_78_c2 : Array Opcode := #[
  .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opFromAltStack, .opDup, .opToAltStack, .opDup, .opAdd, .opAdd, .opSmallInt 9, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick]
private def mv2FnOps_78_b2 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76, 0x93, 0x93, 0x59, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79]
private def mv2FnOps_78_c3 : Array Opcode := #[
  .opSmallInt 4, .opRoll, .opSmallInt 11, .opInvoke, .opAdd, .opSmallInt 11, .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 9, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def mv2FnOps_78_b3 : List UInt8 := [0x54, 0x7a, 0x5b, 0x8a, 0x93, 0x5b, 0x8a, 0x6c, 0x93, 0x59, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x55, 0x7a, 0x75, 0x6c]
def mv2FnOps_78 : Array Opcode := mv2FnOps_78_c0 ++ mv2FnOps_78_c1 ++ mv2FnOps_78_c2 ++ mv2FnOps_78_c3
set_option maxRecDepth 40000 in
theorem decode_mv2FnBody_78 : decodeBytecode mv2FnBody_78 = some mv2FnOps_78 := by
  apply decode_of_chunks_eq mv2FnBody_78 mv2FnOps_78
    [mv2FnOps_78_b0, mv2FnOps_78_b1, mv2FnOps_78_b2, mv2FnOps_78_b3]
    [mv2FnOps_78_c0, mv2FnOps_78_c1, mv2FnOps_78_c2, mv2FnOps_78_c3]
  · decide
  · simp only [mv2FnOps_78, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide

private def v2FnOps_111_fc0 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 5, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum]
private def v2FnOps_111_fb0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x02, 0xc0, 0x00, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x01, 0x29, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x52, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x01, 0x17, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x02, 0x88, 0x00, 0x8d]
private def v2FnOps_111_fc1 : Array Opcode := #[
  .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 5, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opAdd]
private def v2FnOps_111_fb1 : List UInt8 := [0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x55, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x01, 0x13, 0x8a, 0x93]
private def v2FnOps_111_fc2 : Array Opcode := #[
  .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opFromAltStack, .opDup, .opToAltStack, .opDup, .opAdd, .opAdd, .opSmallInt 4, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick]
private def v2FnOps_111_fb2 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76, 0x93, 0x93, 0x54, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x58, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79]
private def v2FnOps_111_fc3 : Array Opcode := #[
  .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def v2FnOps_111_fb3 : List UInt8 := [0x54, 0x7a, 0x01, 0x13, 0x8a, 0x93, 0x01, 0x13, 0x8a, 0x6c, 0x93, 0x54, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x55, 0x7a, 0x75, 0x6c]
private def v2FnOps_111_fchk : Array Opcode := v2FnOps_111_fc0 ++ v2FnOps_111_fc1 ++ v2FnOps_111_fc2 ++ v2FnOps_111_fc3
set_option maxRecDepth 40000 in
private theorem v2FnOps_111_eq_fchk : v2FnOps_111 = v2FnOps_111_fchk := by
  have hd : decodeBytecode v2FnBody_111 = some v2FnOps_111_fchk := by
    apply decode_of_chunks_eq v2FnBody_111 v2FnOps_111_fchk
      [v2FnOps_111_fb0, v2FnOps_111_fb1, v2FnOps_111_fb2, v2FnOps_111_fb3]
      [v2FnOps_111_fc0, v2FnOps_111_fc1, v2FnOps_111_fc2, v2FnOps_111_fc3]
    · decide
    · simp only [v2FnOps_111_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_v2FnBody_111.symm.trans hd)

set_option maxRecDepth 40000 in
private theorem mv2Flex_remap_78 : OpsRemapInv mv2FlexMathIdMap v2FnOps_111 mv2FnOps_78 := by
  rw [v2FnOps_111_eq_fchk]
  apply opsRemapInv_of_chunks mv2FlexMathIdMap v2FnOps_111_fchk mv2FnOps_78
    [v2FnOps_111_fc0, v2FnOps_111_fc1, v2FnOps_111_fc2, v2FnOps_111_fc3]
    [mv2FnOps_78_c0, mv2FnOps_78_c1, mv2FnOps_78_c2, mv2FnOps_78_c3]
  · simp only [v2FnOps_111_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · simp only [mv2FnOps_78, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · rfl
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  · intro i h1 h2
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
private theorem v2FnOps_111_noTx : ∀ i (hi : i < v2FnOps_111.size), isNoTxOp (v2FnOps_111[i]'hi) = true := by
  rw [v2FnOps_111_eq_fchk]
  apply array_noTx_of_chunks [v2FnOps_111_fc0, v2FnOps_111_fc1, v2FnOps_111_fc2, v2FnOps_111_fc3]
  · simp only [v2FnOps_111_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide


private def mv2FnOps_82_c0 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 16, .opInvoke, .opSmallInt 3, .opRoll, .op1Negate, .opToAltStack, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSub, .opSplit, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 7, .opInvoke, .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7]
private def mv2FnOps_82_b0 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x54, 0x8a, 0x60, 0x8a, 0x53, 0x7a, 0x4f, 0x6b, 0x65, 0x82, 0x02, 0xc0, 0x00, 0x94, 0x7f, 0x65, 0x82, 0x01, 0x30, 0x94, 0x7f, 0x01, 0x18, 0x7f, 0x57, 0x8a, 0x56, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x57]
private def mv2FnOps_82_c1 : Array Opcode := #[
  .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opAdd, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNot, .opUntil, .op2Drop, .op2Drop, .op1Negate, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]
private def mv2FnOps_82_b1 : List UInt8 := [0x79, 0x95, 0x93, 0x7c, 0x57, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x93, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x82, 0x91, 0x66, 0x6d, 0x6d, 0x4f, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x65, 0x6c, 0x01, 0x18, 0x7f]
private def mv2FnOps_82_c2 : Array Opcode := #[
  .opToAltStack, .op1Negate, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 16, .opInvoke, .opBegin, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opNip, .opSmallInt 9, .opInvoke]
private def mv2FnOps_82_b2 : List UInt8 := [0x6b, 0x4f, 0x6b, 0x54, 0x8a, 0x60, 0x8a, 0x65, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x2c, 0x8a, 0x66, 0x6c, 0x75, 0x77, 0x59, 0x8a]
def mv2FnOps_82 : Array Opcode := mv2FnOps_82_c0 ++ mv2FnOps_82_c1 ++ mv2FnOps_82_c2
set_option maxRecDepth 40000 in
theorem decode_mv2FnBody_82 : decodeBytecode mv2FnBody_82 = some mv2FnOps_82 := by
  apply decode_of_chunks_eq mv2FnBody_82 mv2FnOps_82
    [mv2FnOps_82_b0, mv2FnOps_82_b1, mv2FnOps_82_b2]
    [mv2FnOps_82_c0, mv2FnOps_82_c1, mv2FnOps_82_c2]
  · decide
  · simp only [mv2FnOps_82, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> decide

private def v2FnOps_115_fc0 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 3, .opRoll, .op1Negate, .opToAltStack, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSub, .opSplit, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 5, .opInvoke, .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7]
private def v2FnOps_115_fb0 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x5c, 0x8a, 0x01, 0x17, 0x8a, 0x53, 0x7a, 0x4f, 0x6b, 0x65, 0x82, 0x02, 0xc0, 0x00, 0x94, 0x7f, 0x65, 0x82, 0x01, 0x30, 0x94, 0x7f, 0x01, 0x18, 0x7f, 0x55, 0x8a, 0x56, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x57]
private def v2FnOps_115_fc1 : Array Opcode := #[
  .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 5, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opAdd, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNot, .opUntil, .op2Drop, .op2Drop, .op1Negate, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]
private def v2FnOps_115_fb1 : List UInt8 := [0x79, 0x95, 0x93, 0x7c, 0x55, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x93, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x82, 0x91, 0x66, 0x6d, 0x6d, 0x4f, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x65, 0x6c, 0x01, 0x18, 0x7f]
private def v2FnOps_115_fc2 : Array Opcode := #[
  .opToAltStack, .op1Negate, .opToAltStack, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opBegin, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opNip, .opSmallInt 4, .opInvoke]
private def v2FnOps_115_fb2 : List UInt8 := [0x6b, 0x4f, 0x6b, 0x5c, 0x8a, 0x01, 0x17, 0x8a, 0x65, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x01, 0x13, 0x8a, 0x54, 0x7a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x4a, 0x8a, 0x66, 0x6c, 0x75, 0x77, 0x54, 0x8a]
private def v2FnOps_115_fchk : Array Opcode := v2FnOps_115_fc0 ++ v2FnOps_115_fc1 ++ v2FnOps_115_fc2
set_option maxRecDepth 40000 in
private theorem v2FnOps_115_eq_fchk : v2FnOps_115 = v2FnOps_115_fchk := by
  have hd : decodeBytecode v2FnBody_115 = some v2FnOps_115_fchk := by
    apply decode_of_chunks_eq v2FnBody_115 v2FnOps_115_fchk
      [v2FnOps_115_fb0, v2FnOps_115_fb1, v2FnOps_115_fb2]
      [v2FnOps_115_fc0, v2FnOps_115_fc1, v2FnOps_115_fc2]
    · decide
    · simp only [v2FnOps_115_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_v2FnBody_115.symm.trans hd)

set_option maxRecDepth 40000 in
private theorem mv2Flex_remap_82 : OpsRemapInv mv2FlexMathIdMap v2FnOps_115 mv2FnOps_82 := by
  rw [v2FnOps_115_eq_fchk]
  apply opsRemapInv_of_chunks mv2FlexMathIdMap v2FnOps_115_fchk mv2FnOps_82
    [v2FnOps_115_fc0, v2FnOps_115_fc1, v2FnOps_115_fc2]
    [mv2FnOps_82_c0, mv2FnOps_82_c1, mv2FnOps_82_c2]
  · simp only [v2FnOps_115_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · simp only [mv2FnOps_82, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · rfl
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  · intro i h1 h2
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
private theorem v2FnOps_115_noTx : ∀ i (hi : i < v2FnOps_115.size), isNoTxOp (v2FnOps_115[i]'hi) = true := by
  rw [v2FnOps_115_eq_fchk]
  apply array_noTx_of_chunks [v2FnOps_115_fc0, v2FnOps_115_fc1, v2FnOps_115_fc2]
  · simp only [v2FnOps_115_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide


private def mv2FnOps_62_c0 : Array Opcode := #[
  .opDepth, .opSmallInt 3, .opNumEqualVerify, .push .op0 ByteArray.empty, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 2) (ByteArray.mk #[0xc0, 0x12]), .opElse, .push (.direct 2) (ByteArray.mk #[0x00, 0x11]), .opEndIf, .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .opSmallInt 14, .opInvoke, .opSmallInt 2, .opLShiftNum, .opSplit, .opDrop, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop]
private def mv2FnOps_62_b0 : List UInt8 := [0x74, 0x53, 0x9d, 0x00, 0xc0, 0x52, 0x9c, 0x63, 0x02, 0xc0, 0x12, 0x67, 0x02, 0x00, 0x11, 0x68, 0x53, 0x79, 0x82, 0x77, 0x94, 0x80, 0x88, 0x01, 0x36, 0x8a, 0x02, 0x08, 0x03, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x5e, 0x8a, 0x52, 0x8d, 0x7f, 0x75, 0xc0, 0x52, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x75]
private def mv2FnOps_62_c1 : Array Opcode := #[
  .opElse, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opNip, .opEndIf, .opSize, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opSmallInt 2, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opToAltStack, .opSha256, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop]
private def mv2FnOps_62_b1 : List UInt8 := [0x67, 0x01, 0x24, 0x7f, 0x77, 0x68, 0x82, 0x00, 0xa0, 0x69, 0x00, 0x54, 0x79, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x7c, 0x02, 0x10, 0x02, 0x7f, 0x6b, 0xa8, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x01, 0x20, 0x7f, 0x75]
private def mv2FnOps_62_c2 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x13]), .opRot, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00]), .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opSmallInt 5, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop]
private def mv2FnOps_62_b2 : List UInt8 := [0x01, 0x13, 0x7b, 0x55, 0x79, 0x01, 0x46, 0x8a, 0x51, 0x79, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x4f, 0x6b, 0x09, 0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00, 0x55, 0x01, 0x44, 0x8a, 0x55, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x5e, 0x8a, 0x01, 0x45, 0x8a, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d]
private def mv2FnOps_62_c3 : Array Opcode := #[
  .opDrop, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opAdd, .opSwap, .opBegin]
private def mv2FnOps_62_b3 : List UInt8 := [0x75, 0x00, 0x54, 0x79, 0x65, 0x82, 0x02, 0x10, 0x02, 0x94, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x75, 0x6c, 0x01, 0x18, 0x7f, 0x7c, 0x57, 0x8a, 0x01, 0x1a, 0x8a, 0x93, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x57, 0x8a, 0x01, 0x1a, 0x8a, 0x93, 0x7c, 0x65]
private def mv2FnOps_62_c4 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 16, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 15, .opRoll, .opSmallInt 15, .opRoll, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .opToAltStack, .opSmallInt 9, .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opToAltStack, .opSmallInt 14, .opPick, .opSize, .opNip, .opNot, .opUntil, .op2Drop, .op2Drop]
private def mv2FnOps_62_b4 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x57, 0x8a, 0x60, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x4f, 0x6b, 0x65, 0x5f, 0x7a, 0x5f, 0x7a, 0x01, 0x49, 0x8a, 0x6b, 0x59, 0x8a, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x6b, 0x5e, 0x79, 0x82, 0x77, 0x91, 0x66, 0x6d, 0x6d]
private def mv2FnOps_62_c5 : Array Opcode := #[
  .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opDrop, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00]), .opMul, .opSmallInt 15, .opInvoke, .opMod, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot, .opNumEqualVerify, .opNumEqualVerify, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opSwap, .opToAltStack, .opUntil, .opFromAltStack]
private def mv2FnOps_62_b5 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x75, 0x01, 0x28, 0x8a, 0x01, 0x4a, 0x8a, 0x65, 0x6c, 0x01, 0x4b, 0x8a, 0x6c, 0x6c, 0x6c, 0x56, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00, 0x95, 0x5f, 0x8a, 0x97, 0x01, 0x12, 0x8a, 0x53, 0x7a, 0x9d, 0x7b, 0x9d, 0x9d, 0x6c, 0x76, 0x00, 0x9f, 0x7c, 0x6b, 0x66, 0x6c]
private def mv2FnOps_62_c6 : Array Opcode := #[
  .opDrop, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def mv2FnOps_62_b6 : List UInt8 := [0x75, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]
def mv2FnOps_62 : Array Opcode := mv2FnOps_62_c0 ++ mv2FnOps_62_c1 ++ mv2FnOps_62_c2 ++ mv2FnOps_62_c3 ++ mv2FnOps_62_c4 ++ mv2FnOps_62_c5 ++ mv2FnOps_62_c6
set_option maxRecDepth 40000 in
theorem decode_mv2FnBody_62 : decodeBytecode mv2FnBody_62 = some mv2FnOps_62 := by
  apply decode_of_chunks_eq mv2FnBody_62 mv2FnOps_62
    [mv2FnOps_62_b0, mv2FnOps_62_b1, mv2FnOps_62_b2, mv2FnOps_62_b3, mv2FnOps_62_b4, mv2FnOps_62_b5, mv2FnOps_62_b6]
    [mv2FnOps_62_c0, mv2FnOps_62_c1, mv2FnOps_62_c2, mv2FnOps_62_c3, mv2FnOps_62_c4, mv2FnOps_62_c5, mv2FnOps_62_c6]
  · decide
  · simp only [mv2FnOps_62, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def v2FnOps_62_fc0 : Array Opcode := #[
  .opDepth, .opSmallInt 3, .opNumEqualVerify, .push .op0 ByteArray.empty, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 2) (ByteArray.mk #[0xc0, 0x12]), .opElse, .push (.direct 2) (ByteArray.mk #[0x00, 0x11]), .opEndIf, .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .opSmallInt 7, .opInvoke, .opSmallInt 2, .opLShiftNum, .opSplit, .opDrop, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop]
private def v2FnOps_62_fb0 : List UInt8 := [0x74, 0x53, 0x9d, 0x00, 0xc0, 0x52, 0x9c, 0x63, 0x02, 0xc0, 0x12, 0x67, 0x02, 0x00, 0x11, 0x68, 0x53, 0x79, 0x82, 0x77, 0x94, 0x80, 0x88, 0x01, 0x56, 0x8a, 0x02, 0x08, 0x03, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x57, 0x8a, 0x52, 0x8d, 0x7f, 0x75, 0xc0, 0x52, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x75]
private def v2FnOps_62_fc1 : Array Opcode := #[
  .opElse, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opNip, .opEndIf, .opSize, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opSmallInt 2, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opToAltStack, .opSha256, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop]
private def v2FnOps_62_fb1 : List UInt8 := [0x67, 0x01, 0x24, 0x7f, 0x77, 0x68, 0x82, 0x00, 0xa0, 0x69, 0x00, 0x54, 0x79, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x7c, 0x02, 0x10, 0x02, 0x7f, 0x6b, 0xa8, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x01, 0x20, 0x7f, 0x75]
private def v2FnOps_62_fc2 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x13]), .opRot, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x63]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00]), .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 5, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x62]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop]
private def v2FnOps_62_fb2 : List UInt8 := [0x01, 0x13, 0x7b, 0x55, 0x79, 0x01, 0x63, 0x8a, 0x51, 0x79, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x4f, 0x6b, 0x09, 0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00, 0x55, 0x01, 0x61, 0x8a, 0x55, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x57, 0x8a, 0x01, 0x62, 0x8a, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d]
private def v2FnOps_62_fc3 : Array Opcode := #[
  .opDrop, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opAdd, .opSwap, .opBegin]
private def v2FnOps_62_fb3 : List UInt8 := [0x75, 0x00, 0x54, 0x79, 0x65, 0x82, 0x02, 0x10, 0x02, 0x94, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x75, 0x6c, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x01, 0x2f, 0x8a, 0x93, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x55, 0x8a, 0x01, 0x2f, 0x8a, 0x93, 0x7c, 0x65]
private def v2FnOps_62_fc4 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 15, .opRoll, .opSmallInt 15, .opRoll, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .opToAltStack, .opSmallInt 4, .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opToAltStack, .opSmallInt 14, .opPick, .opSize, .opNip, .opNot, .opUntil, .op2Drop, .op2Drop]
private def v2FnOps_62_fb4 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x55, 0x8a, 0x01, 0x17, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x4f, 0x6b, 0x65, 0x5f, 0x7a, 0x5f, 0x7a, 0x01, 0x66, 0x8a, 0x6b, 0x54, 0x8a, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x6b, 0x5e, 0x79, 0x82, 0x77, 0x91, 0x66, 0x6d, 0x6d]
private def v2FnOps_62_fc5 : Array Opcode := #[
  .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opDrop, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00]), .opMul, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opMod, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot, .opNumEqualVerify, .opNumEqualVerify, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opSwap, .opToAltStack, .opUntil, .opFromAltStack]
private def v2FnOps_62_fb5 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x75, 0x01, 0x46, 0x8a, 0x01, 0x67, 0x8a, 0x65, 0x6c, 0x01, 0x68, 0x8a, 0x6c, 0x6c, 0x6c, 0x56, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00, 0x95, 0x01, 0x16, 0x8a, 0x97, 0x01, 0x1f, 0x8a, 0x53, 0x7a, 0x9d, 0x7b, 0x9d, 0x9d, 0x6c, 0x76, 0x00, 0x9f, 0x7c, 0x6b, 0x66, 0x6c]
private def v2FnOps_62_fc6 : Array Opcode := #[
  .opDrop, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def v2FnOps_62_fb6 : List UInt8 := [0x75, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]
private def v2FnOps_62_fchk : Array Opcode := v2FnOps_62_fc0 ++ v2FnOps_62_fc1 ++ v2FnOps_62_fc2 ++ v2FnOps_62_fc3 ++ v2FnOps_62_fc4 ++ v2FnOps_62_fc5 ++ v2FnOps_62_fc6
set_option maxRecDepth 40000 in
private theorem v2FnOps_62_eq_fchk : v2FnOps_62 = v2FnOps_62_fchk := by
  have hd : decodeBytecode v2FnBody_62 = some v2FnOps_62_fchk := by
    apply decode_of_chunks_eq v2FnBody_62 v2FnOps_62_fchk
      [v2FnOps_62_fb0, v2FnOps_62_fb1, v2FnOps_62_fb2, v2FnOps_62_fb3, v2FnOps_62_fb4, v2FnOps_62_fb5, v2FnOps_62_fb6]
      [v2FnOps_62_fc0, v2FnOps_62_fc1, v2FnOps_62_fc2, v2FnOps_62_fc3, v2FnOps_62_fc4, v2FnOps_62_fc5, v2FnOps_62_fc6]
    · decide
    · simp only [v2FnOps_62_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_v2FnBody_62.symm.trans hd)

set_option maxRecDepth 40000 in
private theorem mv2Flex_remap_62 : OpsRemapInv mv2FlexRoleT0IdMap v2FnOps_62 mv2FnOps_62 := by
  rw [v2FnOps_62_eq_fchk]
  apply opsRemapInv_of_chunks mv2FlexRoleT0IdMap v2FnOps_62_fchk mv2FnOps_62
    [v2FnOps_62_fc0, v2FnOps_62_fc1, v2FnOps_62_fc2, v2FnOps_62_fc3, v2FnOps_62_fc4, v2FnOps_62_fc5, v2FnOps_62_fc6]
    [mv2FnOps_62_c0, mv2FnOps_62_c1, mv2FnOps_62_c2, mv2FnOps_62_c3, mv2FnOps_62_c4, mv2FnOps_62_c5, mv2FnOps_62_c6]
  · simp only [v2FnOps_62_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · simp only [mv2FnOps_62, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · rfl
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i h1 h2
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
private theorem v2FnOps_62_noTx : ∀ i (hi : i < v2FnOps_62.size), isNoTxOp (v2FnOps_62[i]'hi) = true := by
  rw [v2FnOps_62_eq_fchk]
  apply array_noTx_of_chunks [v2FnOps_62_fc0, v2FnOps_62_fc1, v2FnOps_62_fc2, v2FnOps_62_fc3, v2FnOps_62_fc4, v2FnOps_62_fc5, v2FnOps_62_fc6]
  · simp only [v2FnOps_62_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide


private def v2Fn104_fchk_c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opDrop]
private def v2Fn104_fchk_b0 : List UInt8 := [0x76, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x75]
private def v2Fn104_fchk_c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b1 : List UInt8 := [0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c2 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b2 : List UInt8 := [0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c3 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b3 : List UInt8 := [0x78, 0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c4 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b4 : List UInt8 := [0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c5 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b5 : List UInt8 := [0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c6 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b6 : List UInt8 := [0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c7 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_fchk_b7 : List UInt8 := [0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_fchk_c8 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 4, .opInvoke]
private def v2Fn104_fchk_b8 : List UInt8 := [0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x54, 0x8a]
private def v2Fn104_fchk_c9 : Array Opcode := #[.opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def v2Fn104_fchk_b9 : List UInt8 := [0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x59, 0x8a, 0x01, 0x59, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
private def v2Fn104_fchk : Array Opcode := (((v2Fn104_fchk_c0 ++ v2Fn104_fchk_c1) ++ (v2Fn104_fchk_c2 ++ (v2Fn104_fchk_c3 ++ v2Fn104_fchk_c4))) ++ ((v2Fn104_fchk_c5 ++ v2Fn104_fchk_c6) ++ (v2Fn104_fchk_c7 ++ (v2Fn104_fchk_c8 ++ v2Fn104_fchk_c9))))
set_option maxRecDepth 80000 in
private theorem v2FnOps_104_eq_fchk : v2FnOps_104 = v2Fn104_fchk := by
  have hdec : decodeBytecode v2FnBody_104 = some v2Fn104_fchk := by
    apply decode_of_chunks_eq v2FnBody_104 v2Fn104_fchk [v2Fn104_fchk_b0, v2Fn104_fchk_b1, v2Fn104_fchk_b2, v2Fn104_fchk_b3, v2Fn104_fchk_b4, v2Fn104_fchk_b5, v2Fn104_fchk_b6, v2Fn104_fchk_b7, v2Fn104_fchk_b8, v2Fn104_fchk_b9] [v2Fn104_fchk_c0, v2Fn104_fchk_c1, v2Fn104_fchk_c2, v2Fn104_fchk_c3, v2Fn104_fchk_c4, v2Fn104_fchk_c5, v2Fn104_fchk_c6, v2Fn104_fchk_c7, v2Fn104_fchk_c8, v2Fn104_fchk_c9]
    · decide
    · simp only [v2Fn104_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_v2FnBody_104.symm.trans hdec)


private def mv2Fn75_fchk_c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opDrop]
private def mv2Fn75_fchk_b0 : List UInt8 := [0x76, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x75]
private def mv2Fn75_fchk_c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b1 : List UInt8 := [0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c2 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b2 : List UInt8 := [0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c3 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b3 : List UInt8 := [0x78, 0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c4 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b4 : List UInt8 := [0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c5 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b5 : List UInt8 := [0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c6 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b6 : List UInt8 := [0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c7 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2Fn75_fchk_b7 : List UInt8 := [0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2Fn75_fchk_c8 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 9, .opInvoke]
private def mv2Fn75_fchk_b8 : List UInt8 := [0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x59, 0x8a]
private def mv2Fn75_fchk_c9 : Array Opcode := #[.opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv2Fn75_fchk_b9 : List UInt8 := [0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x37, 0x8a, 0x01, 0x37, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
private def mv2Fn75_fchk : Array Opcode := (((mv2Fn75_fchk_c0 ++ mv2Fn75_fchk_c1) ++ (mv2Fn75_fchk_c2 ++ (mv2Fn75_fchk_c3 ++ mv2Fn75_fchk_c4))) ++ ((mv2Fn75_fchk_c5 ++ mv2Fn75_fchk_c6) ++ (mv2Fn75_fchk_c7 ++ (mv2Fn75_fchk_c8 ++ mv2Fn75_fchk_c9))))
set_option maxRecDepth 80000 in
set_option maxRecDepth 80000 in
private theorem mv2FnOps_75_eq_fchk : mv2FnOps_75 = mv2Fn75_fchk := by
  have hd : decodeBytecode mv2FnBody_75 = some mv2Fn75_fchk := by
    apply decode_of_chunks_eq mv2FnBody_75 mv2Fn75_fchk [mv2Fn75_fchk_b0, mv2Fn75_fchk_b1, mv2Fn75_fchk_b2, mv2Fn75_fchk_b3, mv2Fn75_fchk_b4, mv2Fn75_fchk_b5, mv2Fn75_fchk_b6, mv2Fn75_fchk_b7, mv2Fn75_fchk_b8, mv2Fn75_fchk_b9] [mv2Fn75_fchk_c0, mv2Fn75_fchk_c1, mv2Fn75_fchk_c2, mv2Fn75_fchk_c3, mv2Fn75_fchk_c4, mv2Fn75_fchk_c5, mv2Fn75_fchk_c6, mv2Fn75_fchk_c7, mv2Fn75_fchk_c8, mv2Fn75_fchk_c9]
    · decide
    · simp only [mv2Fn75_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_mv2FnBody_75.symm.trans hd)


set_option maxRecDepth 80000 in
private theorem mv2Flex_remap_75 : OpsRemapInv mv2FlexMathIdMap v2FnOps_104 mv2FnOps_75 := by
  rw [v2FnOps_104_eq_fchk, mv2FnOps_75_eq_fchk]
  apply opsRemapInv_mono (m1 := [(ByteArray.mk #[0x41], ByteArray.mk #[0x21]), (ByteArray.mk #[0x06], ByteArray.mk #[0x11]), (ByteArray.mk #[0x04], ByteArray.mk #[0x09]), (ByteArray.mk #[0x59], ByteArray.mk #[0x37])]) (by decide)
  apply opsRemapInv_of_chunks _ v2Fn104_fchk mv2Fn75_fchk
    [v2Fn104_fchk_c0, v2Fn104_fchk_c1, v2Fn104_fchk_c2, v2Fn104_fchk_c3, v2Fn104_fchk_c4, v2Fn104_fchk_c5, v2Fn104_fchk_c6, v2Fn104_fchk_c7, v2Fn104_fchk_c8, v2Fn104_fchk_c9]
    [mv2Fn75_fchk_c0, mv2Fn75_fchk_c1, mv2Fn75_fchk_c2, mv2Fn75_fchk_c3, mv2Fn75_fchk_c4, mv2Fn75_fchk_c5, mv2Fn75_fchk_c6, mv2Fn75_fchk_c7, mv2Fn75_fchk_c8, mv2Fn75_fchk_c9]
  · simp only [v2Fn104_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · simp only [mv2Fn75_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · rfl
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i h1 h2
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)

private theorem v2Fn104_fchk_all_noTx : v2Fn104_fchk.toList.all isNoTxOp = true := by
  have hflat : v2Fn104_fchk.toList = ([v2Fn104_fchk_c0, v2Fn104_fchk_c1, v2Fn104_fchk_c2, v2Fn104_fchk_c3, v2Fn104_fchk_c4, v2Fn104_fchk_c5, v2Fn104_fchk_c6, v2Fn104_fchk_c7, v2Fn104_fchk_c8, v2Fn104_fchk_c9].map Array.toList).flatten := by
    simp only [v2Fn104_fchk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hflat, List.all_flatten, List.all_map]
  apply List.all_eq_true.mpr
  intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide



private inductive Mv2FlexMathRel : Array Opcode → Array Opcode → Prop where
  | p_3 : Mv2FlexMathRel v2FnOps_2 v2FnOps_2
  | p_9 : Mv2FlexMathRel v2FnOps_4 v2FnOps_4
  | p_7 : Mv2FlexMathRel v2FnOps_5 v2FnOps_5
  | p_17 : Mv2FlexMathRel fnOps_8 fnOps_8
  | p_14 : Mv2FlexMathRel v2FnOps_7 v2FnOps_7
  | p_5 : Mv2FlexMathRel fnOps_5 fnOps_5
  | p_10 : Mv2FlexMathRel v2FnOps_9 v2FnOps_9
  | p_12 : Mv2FlexMathRel v2FnOps_10 v2FnOps_10
  | p_11 : Mv2FlexMathRel fnOps_14 fnOps_14
  | p_15 : Mv2FlexMathRel fnOps_17 fnOps_17
  | p_21 : Mv2FlexMathRel v2FnOps_28 v2FnOps_28
  | p_18 : Mv2FlexMathRel fnOps_29 fnOps_29
  | p_24 : Mv2FlexMathRel fnOps_27 fnOps_27
  | p_25 : Mv2FlexMathRel v2FnOps_39 v2FnOps_39
  | p_66 : Mv2FlexMathRel fnOps_28 fnOps_28
  | p_19 : Mv2FlexMathRel fnOps_30 fnOps_30
  | p_29 : Mv2FlexMathRel v2FnOps_49 v2FnOps_49
  | p_44 : Mv2FlexMathRel v2FnOps_74 v2FnOps_74
  | p_55 : Mv2FlexMathRel v2FnOps_89 v2FnOps_89
  | p_69 : Mv2FlexMathRel fnOps_73 fnOps_73
  | p_70 : Mv2FlexMathRel v2FnOps_99 v2FnOps_99
  | p_4 : Mv2FlexMathRel v2FnOps_12 mv2FnOps_4
  | p_26 : Mv2FlexMathRel v2FnOps_47 mv2FnOps_26
  | p_33 : Mv2FlexMathRel v2FnOps_65 mv2FnOps_33
  | p_68 : Mv2FlexMathRel v2FnOps_97 mv2FnOps_68
  | p_72 : Mv2FlexMathRel v2FnOps_101 mv2FnOps_72
  | p_73 : Mv2FlexMathRel v2FnOps_102 mv2FnOps_73
  | p_74 : Mv2FlexMathRel v2FnOps_103 mv2FnOps_74
  | p_75 : Mv2FlexMathRel v2FnOps_104 mv2FnOps_75
  | p_78 : Mv2FlexMathRel v2FnOps_111 mv2FnOps_78
  | p_82 : Mv2FlexMathRel v2FnOps_115 mv2FnOps_82

set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
private theorem mv2FlexMathRel_remap {o1 o2 : Array Opcode} (h : Mv2FlexMathRel o1 o2) :
    OpsRemapInv mv2FlexMathIdMap o1 o2 := by
  cases h with
  | p_3 => exact checkOpsRemapList_sound (by decide)
  | p_9 => exact checkOpsRemapList_sound (by decide)
  | p_7 => exact checkOpsRemapList_sound (by decide)
  | p_17 => exact checkOpsRemapList_sound (by decide)
  | p_14 => exact checkOpsRemapList_sound (by decide)
  | p_5 => exact checkOpsRemapList_sound (by decide)
  | p_10 => exact checkOpsRemapList_sound (by decide)
  | p_12 => exact checkOpsRemapList_sound (by decide)
  | p_11 => exact checkOpsRemapList_sound (by decide)
  | p_15 => exact checkOpsRemapList_sound (by decide)
  | p_21 => exact checkOpsRemapList_sound (by decide)
  | p_18 => exact checkOpsRemapList_sound (by decide)
  | p_24 => exact checkOpsRemapList_sound (by decide)
  | p_25 => exact checkOpsRemapList_sound (by decide)
  | p_66 => exact checkOpsRemapList_sound (by decide)
  | p_19 => exact checkOpsRemapList_sound (by decide)
  | p_29 => exact checkOpsRemapList_sound (by decide)
  | p_44 => exact checkOpsRemapList_sound (by decide)
  | p_55 => exact checkOpsRemapList_sound (by decide)
  | p_69 => exact checkOpsRemapList_sound (by decide)
  | p_70 => exact checkOpsRemapList_sound (by decide)
  | p_4 => exact checkOpsRemapList_sound (by decide)
  | p_26 => exact checkOpsRemapList_sound (by decide)
  | p_33 => exact checkOpsRemapList_sound (by decide)
  | p_68 => exact checkOpsRemapList_sound (by decide)
  | p_72 => exact checkOpsRemapList_sound (by decide)
  | p_73 => exact checkOpsRemapList_sound (by decide)
  | p_74 => exact checkOpsRemapList_sound (by decide)
  | p_75 => exact mv2Flex_remap_75
  | p_78 => exact mv2Flex_remap_78
  | p_82 => exact mv2Flex_remap_82

set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
private theorem mv2FlexMathRel_noTx {o1 o2 : Array Opcode} (h : Mv2FlexMathRel o1 o2) :
    ∀ i (hi : i < o1.size), isNoTxOp (o1[i]'hi) = true := by
  cases h with
  | p_3 => exact array_noTx_of_decide (by decide)
  | p_9 => exact array_noTx_of_decide (by decide)
  | p_7 => exact array_noTx_of_decide (by decide)
  | p_17 => exact array_noTx_of_decide (by decide)
  | p_14 => exact array_noTx_of_decide (by decide)
  | p_5 => exact array_noTx_of_decide (by decide)
  | p_10 => exact array_noTx_of_decide (by decide)
  | p_12 => exact array_noTx_of_decide (by decide)
  | p_11 => exact array_noTx_of_decide (by decide)
  | p_15 => exact array_noTx_of_decide (by decide)
  | p_21 => exact array_noTx_of_decide (by decide)
  | p_18 => exact array_noTx_of_decide (by decide)
  | p_24 => exact array_noTx_of_decide (by decide)
  | p_25 => exact array_noTx_of_decide (by decide)
  | p_66 => exact array_noTx_of_decide (by decide)
  | p_19 => exact array_noTx_of_decide (by decide)
  | p_29 => exact array_noTx_of_decide (by decide)
  | p_44 => exact array_noTx_of_decide (by decide)
  | p_55 => exact array_noTx_of_decide (by decide)
  | p_69 => exact array_noTx_of_decide (by decide)
  | p_70 => exact array_noTx_of_decide (by decide)
  | p_4 => exact array_noTx_of_decide (by decide)
  | p_26 => exact array_noTx_of_decide (by decide)
  | p_33 => exact array_noTx_of_decide (by decide)
  | p_68 => exact array_noTx_of_decide (by decide)
  | p_72 => exact array_noTx_of_decide (by decide)
  | p_73 => exact array_noTx_of_decide (by decide)
  | p_74 => exact array_noTx_of_decide (by decide)
  | p_75 => exact Eq.subst (motive := fun arr => ∀ i (hi : i < arr.size), isNoTxOp (arr[i]'hi) = true) v2FnOps_104_eq_fchk.symm (array_noTx_of_decide v2Fn104_fchk_all_noTx)
  | p_78 => exact v2FnOps_111_noTx
  | p_82 => exact v2FnOps_115_noTx

private theorem mv2FlexMathMap_ok {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (ctrl : List ControlEntry) :
    ∀ id1 id2, (id1, id2) ∈ mv2FlexMathIdMap →
      ∃ b1 b2 o1 o2,
        fnLookup whirD13v2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        (Mv2FlexMathRel o1 o2 ∨ OracleCalleeSim whirD13v2_fnTable fn tx tx idx cfg ctrl o1 o2) := by
  intro id1 id2 hmem
  simp only [mv2FlexMathIdMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v2FnBody_2, mv2FnBody_3, v2FnOps_2, v2FnOps_2, rfl, decode_v2FnBody_2, mv2FnLookup_of_hasTable htbl mv2FnLookup_3, decode_mv2FnBody_3, Or.inl .p_3⟩
  · exact ⟨v2FnBody_4, mv2FnBody_9, v2FnOps_4, v2FnOps_4, rfl, decode_v2FnBody_4, mv2FnLookup_of_hasTable htbl mv2FnLookup_9, decode_mv2FnBody_9, Or.inl .p_9⟩
  · exact ⟨v2FnBody_5, mv2FnBody_7, v2FnOps_5, v2FnOps_5, rfl, decode_v2FnBody_5, mv2FnLookup_of_hasTable htbl mv2FnLookup_7, decode_mv2FnBody_7, Or.inl .p_7⟩
  · exact ⟨v2FnBody_6, mv2FnBody_17, fnOps_8, fnOps_8, rfl, decode_v2FnBody_6, mv2FnLookup_of_hasTable htbl mv2FnLookup_17, decode_mv2FnBody_17, Or.inl .p_17⟩
  · exact ⟨v2FnBody_7, mv2FnBody_14, v2FnOps_7, v2FnOps_7, rfl, decode_v2FnBody_7, mv2FnLookup_of_hasTable htbl mv2FnLookup_14, decode_mv2FnBody_14, Or.inl .p_14⟩
  · exact ⟨v2FnBody_8, mv2FnBody_5, fnOps_5, fnOps_5, rfl, decode_v2FnBody_8, mv2FnLookup_of_hasTable htbl mv2FnLookup_5, decode_mv2FnBody_5, Or.inl .p_5⟩
  · exact ⟨v2FnBody_9, mv2FnBody_10, v2FnOps_9, v2FnOps_9, rfl, decode_v2FnBody_9, mv2FnLookup_of_hasTable htbl mv2FnLookup_10, decode_mv2FnBody_10, Or.inl .p_10⟩
  · exact ⟨v2FnBody_10, mv2FnBody_12, v2FnOps_10, v2FnOps_10, rfl, decode_v2FnBody_10, mv2FnLookup_of_hasTable htbl mv2FnLookup_12, decode_mv2FnBody_12, Or.inl .p_12⟩
  · exact ⟨v2FnBody_19, mv2FnBody_11, fnOps_14, fnOps_14, rfl, decode_v2FnBody_19, mv2FnLookup_of_hasTable htbl mv2FnLookup_11, decode_mv2FnBody_11, Or.inl .p_11⟩
  · exact ⟨v2FnBody_22, mv2FnBody_15, fnOps_17, fnOps_17, rfl, decode_v2FnBody_22, mv2FnLookup_of_hasTable htbl mv2FnLookup_15, decode_mv2FnBody_15, Or.inl .p_15⟩
  · exact ⟨v2FnBody_28, mv2FnBody_21, v2FnOps_28, v2FnOps_28, rfl, decode_v2FnBody_28, mv2FnLookup_of_hasTable htbl mv2FnLookup_21, decode_mv2FnBody_21, Or.inl .p_21⟩
  · exact ⟨v2FnBody_31, mv2FnBody_18, fnOps_29, fnOps_29, rfl, decode_v2FnBody_31, mv2FnLookup_of_hasTable htbl mv2FnLookup_18, decode_mv2FnBody_18, Or.inl .p_18⟩
  · exact ⟨v2FnBody_38, mv2FnBody_24, fnOps_27, fnOps_27, rfl, decode_v2FnBody_38, mv2FnLookup_of_hasTable htbl mv2FnLookup_24, decode_mv2FnBody_24, Or.inl .p_24⟩
  · exact ⟨v2FnBody_39, mv2FnBody_25, v2FnOps_39, v2FnOps_39, rfl, decode_v2FnBody_39, mv2FnLookup_of_hasTable htbl mv2FnLookup_25, decode_mv2FnBody_25, Or.inl .p_25⟩
  · exact ⟨v2FnBody_40, mv2FnBody_66, fnOps_28, fnOps_28, rfl, decode_v2FnBody_40, mv2FnLookup_of_hasTable htbl mv2FnLookup_66, decode_mv2FnBody_66, Or.inl .p_66⟩
  · exact ⟨v2FnBody_41, mv2FnBody_19, fnOps_30, fnOps_30, rfl, decode_v2FnBody_41, mv2FnLookup_of_hasTable htbl mv2FnLookup_19, decode_mv2FnBody_19, Or.inl .p_19⟩
  · exact ⟨v2FnBody_49, mv2FnBody_29, v2FnOps_49, v2FnOps_49, rfl, decode_v2FnBody_49, mv2FnLookup_of_hasTable htbl mv2FnLookup_29, decode_mv2FnBody_29, Or.inl .p_29⟩
  · exact ⟨v2FnBody_74, mv2FnBody_44, v2FnOps_74, v2FnOps_74, rfl, decode_v2FnBody_74, mv2FnLookup_of_hasTable htbl mv2FnLookup_44, decode_mv2FnBody_44, Or.inl .p_44⟩
  · exact ⟨v2FnBody_89, mv2FnBody_55, v2FnOps_89, v2FnOps_89, rfl, decode_v2FnBody_89, mv2FnLookup_of_hasTable htbl mv2FnLookup_55, decode_mv2FnBody_55, Or.inl .p_55⟩
  · exact ⟨v2FnBody_98, mv2FnBody_69, fnOps_73, fnOps_73, rfl, decode_v2FnBody_98, mv2FnLookup_of_hasTable htbl mv2FnLookup_69, decode_mv2FnBody_69, Or.inl .p_69⟩
  · exact ⟨v2FnBody_99, mv2FnBody_70, v2FnOps_99, v2FnOps_99, rfl, decode_v2FnBody_99, mv2FnLookup_of_hasTable htbl mv2FnLookup_70, decode_mv2FnBody_70, Or.inl .p_70⟩
  · exact ⟨v2FnBody_12, mv2FnBody_4, v2FnOps_12, mv2FnOps_4, rfl, decode_v2FnBody_12, mv2FnLookup_of_hasTable htbl mv2FnLookup_4, decode_mv2FnBody_4, Or.inl .p_4⟩
  · exact ⟨v2FnBody_47, mv2FnBody_26, v2FnOps_47, mv2FnOps_26, rfl, decode_v2FnBody_47, mv2FnLookup_of_hasTable htbl mv2FnLookup_26, decode_mv2FnBody_26, Or.inl .p_26⟩
  · exact ⟨v2FnBody_65, mv2FnBody_33, v2FnOps_65, mv2FnOps_33, rfl, decode_v2FnBody_65, mv2FnLookup_of_hasTable htbl mv2FnLookup_33, decode_mv2FnBody_33, Or.inl .p_33⟩
  · exact ⟨v2FnBody_97, mv2FnBody_68, v2FnOps_97, mv2FnOps_68, rfl, decode_v2FnBody_97, mv2FnLookup_of_hasTable htbl mv2FnLookup_68, decode_mv2FnBody_68, Or.inl .p_68⟩
  · exact ⟨v2FnBody_101, mv2FnBody_72, v2FnOps_101, mv2FnOps_72, rfl, decode_v2FnBody_101, mv2FnLookup_of_hasTable htbl mv2FnLookup_72, decode_mv2FnBody_72, Or.inl .p_72⟩
  · exact ⟨v2FnBody_102, mv2FnBody_73, v2FnOps_102, mv2FnOps_73, rfl, decode_v2FnBody_102, mv2FnLookup_of_hasTable htbl mv2FnLookup_73, decode_mv2FnBody_73, Or.inl .p_73⟩
  · exact ⟨v2FnBody_103, mv2FnBody_74, v2FnOps_103, mv2FnOps_74, rfl, decode_v2FnBody_103, mv2FnLookup_of_hasTable htbl mv2FnLookup_74, decode_mv2FnBody_74, Or.inl .p_74⟩
  · exact ⟨v2FnBody_104, mv2FnBody_75, v2FnOps_104, mv2FnOps_75, rfl, decode_v2FnBody_104, mv2FnLookup_of_hasTable htbl mv2FnLookup_75, decode_mv2FnBody_75, Or.inl .p_75⟩
  · exact ⟨v2FnBody_23, mv2FnBody_16, v2FnOps_23, mv2FnOps_16, rfl, decode_v2FnBody_23, mv2FnLookup_of_hasTable htbl mv2FnLookup_16, decode_mv2FnBody_16, Or.inr (oracle_v2_fn23_to_mv2_fn16 fn htbl tx tx idx cfg hcfg ctrl)⟩
  · exact ⟨v2FnBody_111, mv2FnBody_78, v2FnOps_111, mv2FnOps_78, rfl, decode_v2FnBody_111, mv2FnLookup_of_hasTable htbl mv2FnLookup_78, decode_mv2FnBody_78, Or.inl .p_78⟩
  · exact ⟨v2FnBody_115, mv2FnBody_82, v2FnOps_115, mv2FnOps_82, rfl, decode_v2FnBody_115, mv2FnLookup_of_hasTable htbl mv2FnLookup_82, decode_mv2FnBody_82, Or.inl .p_82⟩

private inductive Mv2FlexRoleT0Rel : Array Opcode → Array Opcode → Prop where
  | math {o1 o2} : Mv2FlexMathRel o1 o2 → Mv2FlexRoleT0Rel o1 o2
  | p_62 : Mv2FlexRoleT0Rel v2FnOps_62 mv2FnOps_62

private theorem mv2FlexRoleT0Rel_remap {o1 o2 : Array Opcode} (h : Mv2FlexRoleT0Rel o1 o2) :
    OpsRemapInv mv2FlexRoleT0IdMap o1 o2 := by
  cases h with
  | math hm =>
    exact opsRemapInv_mono (fun p hp => List.mem_append_left _ hp) (mv2FlexMathRel_remap hm)
  | p_62 => exact mv2Flex_remap_62

private theorem mv2FlexRoleT0Rel_noTx {o1 o2 : Array Opcode} (h : Mv2FlexRoleT0Rel o1 o2) :
    ∀ i (hi : i < o1.size), isNoTxOp (o1[i]'hi) = true := by
  cases h with
  | math hm => exact mv2FlexMathRel_noTx hm
  | p_62 => exact v2FnOps_62_noTx

set_option maxRecDepth 80000 in
private theorem mv2FlexRoleT0Map_ok {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (tx2 : Tx) (inp0 : TxInput) (hin0 : tx2.inputs[0]? = some inp0)
    (hleIn0 : inp0.unlockingBytecode.size ≤ 10000) (hge364 : 364 ≤ inp0.unlockingBytecode.size)
    (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg) (ctrl : List ControlEntry) :
    ∀ id1 id2, (id1, id2) ∈ mv2FlexRoleT0IdMap →
      ∃ b1 b2 o1 o2,
        fnLookup whirD13v2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        (Mv2FlexRoleT0Rel o1 o2 ∨ OracleCalleeSim whirD13v2_fnTable fn (txDropIn0Prefix 364 tx2) tx2 idx cfg ctrl o1 o2) := by
  intro id1 id2 hmem
  simp only [mv2FlexRoleT0IdMap, mv2FlexMathIdMap, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v2FnBody_2, mv2FnBody_3, v2FnOps_2, v2FnOps_2, rfl, decode_v2FnBody_2, mv2FnLookup_of_hasTable htbl mv2FnLookup_3, decode_mv2FnBody_3, Or.inl (.math .p_3)⟩
  · exact ⟨v2FnBody_4, mv2FnBody_9, v2FnOps_4, v2FnOps_4, rfl, decode_v2FnBody_4, mv2FnLookup_of_hasTable htbl mv2FnLookup_9, decode_mv2FnBody_9, Or.inl (.math .p_9)⟩
  · exact ⟨v2FnBody_5, mv2FnBody_7, v2FnOps_5, v2FnOps_5, rfl, decode_v2FnBody_5, mv2FnLookup_of_hasTable htbl mv2FnLookup_7, decode_mv2FnBody_7, Or.inl (.math .p_7)⟩
  · exact ⟨v2FnBody_6, mv2FnBody_17, fnOps_8, fnOps_8, rfl, decode_v2FnBody_6, mv2FnLookup_of_hasTable htbl mv2FnLookup_17, decode_mv2FnBody_17, Or.inl (.math .p_17)⟩
  · exact ⟨v2FnBody_7, mv2FnBody_14, v2FnOps_7, v2FnOps_7, rfl, decode_v2FnBody_7, mv2FnLookup_of_hasTable htbl mv2FnLookup_14, decode_mv2FnBody_14, Or.inl (.math .p_14)⟩
  · exact ⟨v2FnBody_8, mv2FnBody_5, fnOps_5, fnOps_5, rfl, decode_v2FnBody_8, mv2FnLookup_of_hasTable htbl mv2FnLookup_5, decode_mv2FnBody_5, Or.inl (.math .p_5)⟩
  · exact ⟨v2FnBody_9, mv2FnBody_10, v2FnOps_9, v2FnOps_9, rfl, decode_v2FnBody_9, mv2FnLookup_of_hasTable htbl mv2FnLookup_10, decode_mv2FnBody_10, Or.inl (.math .p_10)⟩
  · exact ⟨v2FnBody_10, mv2FnBody_12, v2FnOps_10, v2FnOps_10, rfl, decode_v2FnBody_10, mv2FnLookup_of_hasTable htbl mv2FnLookup_12, decode_mv2FnBody_12, Or.inl (.math .p_12)⟩
  · exact ⟨v2FnBody_19, mv2FnBody_11, fnOps_14, fnOps_14, rfl, decode_v2FnBody_19, mv2FnLookup_of_hasTable htbl mv2FnLookup_11, decode_mv2FnBody_11, Or.inl (.math .p_11)⟩
  · exact ⟨v2FnBody_22, mv2FnBody_15, fnOps_17, fnOps_17, rfl, decode_v2FnBody_22, mv2FnLookup_of_hasTable htbl mv2FnLookup_15, decode_mv2FnBody_15, Or.inl (.math .p_15)⟩
  · exact ⟨v2FnBody_28, mv2FnBody_21, v2FnOps_28, v2FnOps_28, rfl, decode_v2FnBody_28, mv2FnLookup_of_hasTable htbl mv2FnLookup_21, decode_mv2FnBody_21, Or.inl (.math .p_21)⟩
  · exact ⟨v2FnBody_31, mv2FnBody_18, fnOps_29, fnOps_29, rfl, decode_v2FnBody_31, mv2FnLookup_of_hasTable htbl mv2FnLookup_18, decode_mv2FnBody_18, Or.inl (.math .p_18)⟩
  · exact ⟨v2FnBody_38, mv2FnBody_24, fnOps_27, fnOps_27, rfl, decode_v2FnBody_38, mv2FnLookup_of_hasTable htbl mv2FnLookup_24, decode_mv2FnBody_24, Or.inl (.math .p_24)⟩
  · exact ⟨v2FnBody_39, mv2FnBody_25, v2FnOps_39, v2FnOps_39, rfl, decode_v2FnBody_39, mv2FnLookup_of_hasTable htbl mv2FnLookup_25, decode_mv2FnBody_25, Or.inl (.math .p_25)⟩
  · exact ⟨v2FnBody_40, mv2FnBody_66, fnOps_28, fnOps_28, rfl, decode_v2FnBody_40, mv2FnLookup_of_hasTable htbl mv2FnLookup_66, decode_mv2FnBody_66, Or.inl (.math .p_66)⟩
  · exact ⟨v2FnBody_41, mv2FnBody_19, fnOps_30, fnOps_30, rfl, decode_v2FnBody_41, mv2FnLookup_of_hasTable htbl mv2FnLookup_19, decode_mv2FnBody_19, Or.inl (.math .p_19)⟩
  · exact ⟨v2FnBody_49, mv2FnBody_29, v2FnOps_49, v2FnOps_49, rfl, decode_v2FnBody_49, mv2FnLookup_of_hasTable htbl mv2FnLookup_29, decode_mv2FnBody_29, Or.inl (.math .p_29)⟩
  · exact ⟨v2FnBody_74, mv2FnBody_44, v2FnOps_74, v2FnOps_74, rfl, decode_v2FnBody_74, mv2FnLookup_of_hasTable htbl mv2FnLookup_44, decode_mv2FnBody_44, Or.inl (.math .p_44)⟩
  · exact ⟨v2FnBody_89, mv2FnBody_55, v2FnOps_89, v2FnOps_89, rfl, decode_v2FnBody_89, mv2FnLookup_of_hasTable htbl mv2FnLookup_55, decode_mv2FnBody_55, Or.inl (.math .p_55)⟩
  · exact ⟨v2FnBody_98, mv2FnBody_69, fnOps_73, fnOps_73, rfl, decode_v2FnBody_98, mv2FnLookup_of_hasTable htbl mv2FnLookup_69, decode_mv2FnBody_69, Or.inl (.math .p_69)⟩
  · exact ⟨v2FnBody_99, mv2FnBody_70, v2FnOps_99, v2FnOps_99, rfl, decode_v2FnBody_99, mv2FnLookup_of_hasTable htbl mv2FnLookup_70, decode_mv2FnBody_70, Or.inl (.math .p_70)⟩
  · exact ⟨v2FnBody_12, mv2FnBody_4, v2FnOps_12, mv2FnOps_4, rfl, decode_v2FnBody_12, mv2FnLookup_of_hasTable htbl mv2FnLookup_4, decode_mv2FnBody_4, Or.inl (.math .p_4)⟩
  · exact ⟨v2FnBody_47, mv2FnBody_26, v2FnOps_47, mv2FnOps_26, rfl, decode_v2FnBody_47, mv2FnLookup_of_hasTable htbl mv2FnLookup_26, decode_mv2FnBody_26, Or.inl (.math .p_26)⟩
  · exact ⟨v2FnBody_65, mv2FnBody_33, v2FnOps_65, mv2FnOps_33, rfl, decode_v2FnBody_65, mv2FnLookup_of_hasTable htbl mv2FnLookup_33, decode_mv2FnBody_33, Or.inl (.math .p_33)⟩
  · exact ⟨v2FnBody_97, mv2FnBody_68, v2FnOps_97, mv2FnOps_68, rfl, decode_v2FnBody_97, mv2FnLookup_of_hasTable htbl mv2FnLookup_68, decode_mv2FnBody_68, Or.inl (.math .p_68)⟩
  · exact ⟨v2FnBody_101, mv2FnBody_72, v2FnOps_101, mv2FnOps_72, rfl, decode_v2FnBody_101, mv2FnLookup_of_hasTable htbl mv2FnLookup_72, decode_mv2FnBody_72, Or.inl (.math .p_72)⟩
  · exact ⟨v2FnBody_102, mv2FnBody_73, v2FnOps_102, mv2FnOps_73, rfl, decode_v2FnBody_102, mv2FnLookup_of_hasTable htbl mv2FnLookup_73, decode_mv2FnBody_73, Or.inl (.math .p_73)⟩
  · exact ⟨v2FnBody_103, mv2FnBody_74, v2FnOps_103, mv2FnOps_74, rfl, decode_v2FnBody_103, mv2FnLookup_of_hasTable htbl mv2FnLookup_74, decode_mv2FnBody_74, Or.inl (.math .p_74)⟩
  · exact ⟨v2FnBody_104, mv2FnBody_75, v2FnOps_104, mv2FnOps_75, rfl, decode_v2FnBody_104, mv2FnLookup_of_hasTable htbl mv2FnLookup_75, decode_mv2FnBody_75, Or.inl (.math .p_75)⟩
  · exact ⟨v2FnBody_23, mv2FnBody_16, v2FnOps_23, mv2FnOps_16, rfl, decode_v2FnBody_23, mv2FnLookup_of_hasTable htbl mv2FnLookup_16, decode_mv2FnBody_16, Or.inr (oracle_v2_fn23_to_mv2_fn16 fn htbl (txDropIn0Prefix 364 tx2) tx2 idx cfg hcfg ctrl)⟩
  · exact ⟨v2FnBody_111, mv2FnBody_78, v2FnOps_111, mv2FnOps_78, rfl, decode_v2FnBody_111, mv2FnLookup_of_hasTable htbl mv2FnLookup_78, decode_mv2FnBody_78, Or.inl (.math .p_78)⟩
  · exact ⟨v2FnBody_115, mv2FnBody_82, v2FnOps_115, mv2FnOps_82, rfl, decode_v2FnBody_115, mv2FnLookup_of_hasTable htbl mv2FnLookup_82, decode_mv2FnBody_82, Or.inl (.math .p_82)⟩
  · exact ⟨v2FnBody_70, mv2FnBody_40, v2FnOps_70, mv2FnOps_40, rfl, decode_v2FnBody_70, mv2FnLookup_of_hasTable htbl mv2FnLookup_40, decode_mv2FnBody_40, Or.inr (oracle_v2_fn70_to_mv2_fn40 fn tx2 inp0 hin0 hleIn0 hge364 idx cfg hcfg ctrl)⟩
  · exact ⟨v2FnBody_86, mv2FnBody_54, v2FnOps_86, mv2FnOps_54, rfl, decode_v2FnBody_86, mv2FnLookup_of_hasTable htbl mv2FnLookup_54, decode_mv2FnBody_54, Or.inr (oracle_v2_fn86_to_mv2_fn54 fn htbl tx2 inp0 hin0 hleIn0 hge364 idx cfg hcfg ctrl)⟩
  · exact ⟨v2FnBody_62, mv2FnBody_62, v2FnOps_62, mv2FnOps_62, rfl, decode_v2FnBody_62, mv2FnLookup_of_hasTable htbl mv2FnLookup_62, decode_mv2FnBody_62, Or.inl .p_62⟩

/-! ## Section 4: Certified `fn78` (`SC_DEG8`), `fn82` (`EVAL_FINAL_MLE`), and `fn62` (`ROLE_T0`) -/

set_option maxRecDepth 80000 in
/-- **Certified Shipped `mv2FnBody_78` (`SC_DEG8`, 171 B, 153 ops):**
    Multi-round degree-8 sumcheck verifier matching pure `F_{p^3}` `scDeg8Spec`. -/
theorem cert_mv2_fn78_SC_DEG8
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ws : List ScDeg8RoundWitness) (st tailMsg : ByteArray) (claim : EF3)
    (rest alt : List ByteArray)
    (hlen1 : 1 ≤ ws.length) (hlen64 : ws.length ≤ 64) (hstSz : st.size ≤ 64) (hclC : claim.canonical)
    (hok : (scDeg8Spec ws st claim ByteArray.empty).1) :
    let (st', claim', chals') := (scDeg8Spec ws st claim ByteArray.empty).2.1
    ∃ cost, RunsTo cost
      { ops := mv2FnOps_78, ip := 0, codeSep := cs,
        stack := encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
                 st :: (scDeg8Stream ws ++ tailMsg) :: encodeScriptNum (Int.ofNat ws.length) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_78, ip := mv2FnOps_78.size, codeSep := cs,
        stack := chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
                 st' :: tailMsg :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hrun1 := cert_v2_fn111_SC_DEG8 tx idx cfg whirD13v2_fnTable _ alt _ _ alt whirD13v2_fnTable
    ⟨hcfg, hasWhirD13V2Table_self, rfl, rfl, ws, st, tailMsg, claim, rest, hlen1, hlen64, hstSz, hclC, hok, rfl, rfl, rfl⟩
    cs [sentinelFrame] rfl
  exact bisim_runsTo_flex Mv2FlexMathRel mv2FlexMathIdMap whirD13v2_fnTable fn tx tx idx cfg hcfg cs ctrl hact
    (fun _ _ h => mv2FlexMathRel_remap h) (Or.inl rfl) (mv2FlexMathMap_ok htbl tx idx cfg hcfg ctrl)
    .p_78 _ alt _ alt _ hrun1

set_option maxRecDepth 80000 in
/-- **Certified Shipped `mv2FnBody_82` (`EVAL_FINAL_MLE`, 116 B, 105 ops):**
    Evaluates a `2^k`-element `EF3` multilinear polynomial at `k` canonical challenges,
    matching pure algebraic `evalMleEF3`. -/
theorem cert_mv2_fn82_EVAL_FINAL_MLE
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (k : Nat) (aFinal alphaBuf : ByteArray) (res : EF3) (rest alt : List ByteArray)
    (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (haSz : aFinal.size = 24 * 2 ^ k) (halSz : alphaBuf.size = 24 * k)
    (haCan : ∀ i < 2 ^ k, (decodeEF3_24 (aFinal.extract (24 * i) (24 * (i + 1)))).canonical)
    (halCan : ∀ i < k, (decodeEF3_24 (alphaBuf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hresEq : evalMleEF3 (decodeEF3List alphaBuf k) (decodeEF3List aFinal (2 ^ k)) = [res]) :
    ∃ cost, RunsTo cost
      { ops := mv2FnOps_82, ip := 0, codeSep := cs, stack := alphaBuf :: aFinal :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_82, ip := mv2FnOps_82.size, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hrun1 := cert_v2_fn115_EVAL_FINAL_MLE tx idx cfg whirD13v2_fnTable _ alt _ _ alt whirD13v2_fnTable
    ⟨hcfg, hasWhirD13V2Table_self, rfl, rfl, k, aFinal, alphaBuf, res, rest, hk3, hk8, haSz, halSz, haCan, halCan, hresEq, rfl, rfl, rfl⟩
    cs [sentinelFrame] rfl
  exact bisim_runsTo_flex Mv2FlexMathRel mv2FlexMathIdMap whirD13v2_fnTable fn tx tx idx cfg hcfg cs ctrl hact
    (fun _ _ h => mv2FlexMathRel_remap h) (Or.inl rfl) (mv2FlexMathMap_ok htbl tx idx cfg hcfg ctrl)
    .p_82 _ alt _ alt _ hrun1

/-- **Complete mathematical specification of `minivm-v2` `ROLE_T0` (`mv2FnBody_62`, Inputs 2 & 3):**
    Verifies dual-shard non-malleable zero-padding (`4800 B` / `4352 B`), Input-0 `shared@7040`
    & `a_final@3624..6696` framing, height-19 pruned Merkle multiproof against `rt0`,
    canonical `alphas0`, `a_final`, and leaf lanes, and for EVERY query `i < m` in the shard,
    exact equality `foldT0BaseK6EF3 · (u_i^{127} · 64^{-1}) = evalPoly128EF3 aFinal u_i`. -/
def MiniVmRoleT0Valid (tx : Tx) (idx : Nat) (pad sibs leaves : ByteArray) : Prop :=
  idx < 2 ^ 31 ∧
  let padTarget := miniVmRoleT0PadTarget idx
  sibs.size ≤ padTarget ∧
  pad = zeroBytes (padTarget - sibs.size) ∧
  ∃ inp0 : TxInput,
    tx.inputs[0]? = some inp0 ∧
    7043 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000 ∧
    inp0.unlockingBytecode.extract 7040 7041 = ByteArray.mk #[0x4d] ∧
    let len2 := inp0.unlockingBytecode.extract 7041 7043
    let shared := inp0.unlockingBytecode.extract 7043 inp0.unlockingBytecode.size
    decodeNatLE len2.data.toList = shared.size ∧
    777 ≤ shared.size ∧
    let qCount := decodeNatLE (shared.extract 776 777).data.toList
    9 ≤ qCount ∧
    777 + 4 * qCount ≤ shared.size ∧
    let qAll := shared.extract 777 (777 + 4 * qCount)
    let qShard := if idx = 2 then qAll.extract 0 36 else qAll.extract 36 (4 * qCount)
    let m := if idx = 2 then 9 else qCount - 9
    0 < m ∧
    leaves.size = 528 * m ∧
    let rt0 := shared.extract 0 32
    merklePrunedSpec rt0 19 (roleT0MerkleLeaves qShard leaves 0 m) sibs ∧
    let a0 := roleT0Alpha shared 0
    let a1 := roleT0Alpha shared 1
    let a2 := roleT0Alpha shared 2
    let a3 := roleT0Alpha shared 3
    let a4 := roleT0Alpha shared 4
    let a5 := roleT0Alpha shared 5
    a0.canonical ∧ a1.canonical ∧ a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
    let fp := inp0.unlockingBytecode.extract 3624 6696
    let aFinal := decodeEF3List fp 128
    (∀ c ∈ aFinal, c.canonical) ∧
    (∀ i : Nat, i < m →
      let q_i := readU32LE qShard (4 * i)
      let ybi_i := (W25_INV ^ q_i) % P
      let u_i := (W25_INV ^ (64 * q_i)) % P
      let leaf512_i := leaves.extract (528 * i) (528 * i + 512)
      (∀ j : Nat, j < 64 → FpCanon (readU64LE leaf512_i (8 * j))) ∧
      let folded_i := foldT0BaseK6EF3 a0 a1 a2 a3 a4 a5 leaf512_i ybi_i
      let fe_i := finalEvalSpec aFinal u_i
      EF3.scale folded_i ((fe_i.2 * INV_64) % P) = fe_i.1)

private theorem miniVmRoleT0Valid_to_v2 {tx : Tx} {idx : Nat} {pad sibs leaves : ByteArray}
    (h : MiniVmRoleT0Valid tx idx pad sibs leaves) :
    RoleT0Valid (txDropIn0Prefix 364 tx) idx pad sibs leaves := by
  rcases h with ⟨hidx, hsib, hpad, inp0, hin0, hge, hle, htag, hlen, hshGe, hqGe, hqFit, hmPos, hlSz, hmk, ha0, ha1, ha2, ha3, ha4, ha5, haFC, hqs⟩
  refine ⟨hidx, hsib, hpad, { inp0 with unlockingBytecode := inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size },
          txDropIn0Prefix_in0 364 tx inp0 hin0, ?_, ?_, ?_, ?_⟩
  · rw [ba_size_extract _ 364 _ (by omega)]; omega
  · rw [ba_size_extract _ 364 _ (by omega)]; omega
  · have hex := ba_extract_extract inp0.unlockingBytecode 364 inp0.unlockingBytecode.size 6676 1 (by omega) (by omega)
    simpa only [show 6676 + 1 = 6677 by decide, show 364 + 6676 = 7040 by decide, show 7040 + 1 = 7041 by decide] using hex.trans htag
  · have hlen2 : (inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size).extract 6677 6679 = inp0.unlockingBytecode.extract 7041 7043 := by
      have hex := ba_extract_extract inp0.unlockingBytecode 364 inp0.unlockingBytecode.size 6677 2 (by omega) (by omega)
      simpa only [show 6677 + 2 = 6679 by decide, show 364 + 6677 = 7041 by decide, show 7041 + 2 = 7043 by decide] using hex
    have huSz : (inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size).size = inp0.unlockingBytecode.size - 364 := by
      rw [ba_size_extract _ 364 _ (by omega)]; omega
    have hshEq : (inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size).extract 6679 (inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size).size =
                 inp0.unlockingBytecode.extract 7043 inp0.unlockingBytecode.size := by
      rw [huSz]
      have hex := ba_extract_extract inp0.unlockingBytecode 364 inp0.unlockingBytecode.size 6679 (inp0.unlockingBytecode.size - 7043) (by omega) (by omega)
      simpa only [show 6679 + (inp0.unlockingBytecode.size - 7043) = inp0.unlockingBytecode.size - 364 by omega,
                  show 364 + 6679 = 7043 by decide,
                  show 7043 + (inp0.unlockingBytecode.size - 7043) = inp0.unlockingBytecode.size by omega] using hex
    have hfpEq : (inp0.unlockingBytecode.extract 364 inp0.unlockingBytecode.size).extract 3260 6332 = inp0.unlockingBytecode.extract 3624 6696 := by
      have hex := ba_extract_extract inp0.unlockingBytecode 364 inp0.unlockingBytecode.size 3260 3072 (by omega) (by omega)
      simpa only [show 3260 + 3072 = 6332 by decide, show 364 + 3260 = 3624 by decide, show 3624 + 3072 = 6696 by decide] using hex
    dsimp only at hlen hshGe hqGe hqFit hmPos hlSz hmk ha0 ha1 ha2 ha3 ha4 ha5 haFC hqs ⊢
    rw [hlen2, hshEq, hfpEq]
    exact ⟨hlen, hshGe, hqGe, hqFit, hmPos, hlSz, hmk, ha0, ha1, ha2, ha3, ha4, ha5, haFC, hqs⟩

set_option maxRecDepth 80000 in
/-- **Certified Shipped `mv2FnBody_62` (`ROLE_T0`, 298 B, 247 ops, Inputs 2 & 3):**
    Whenever `MiniVmRoleT0Valid tx idx pad sibs leaves` holds, `mv2FnBody_62` runs to
    completion in finite CashVM steps with output stack `[encodeScriptNum 1]`,
    unmodified `altStack`, and unmodified `fnTable`. -/
theorem cert_mv2_fn62_ROLE_T0
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasMiniVmV2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (pad sibs leaves : ByteArray) (alt : List ByteArray)
    (hvalid : MiniVmRoleT0Valid tx idx pad sibs leaves) :
    ∃ cost, RunsTo cost
      { ops := mv2FnOps_62, ip := 0, codeSep := cs, stack := [pad, sibs, leaves],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_62, ip := mv2FnOps_62.size, codeSep := cs, stack := [encodeScriptNum 1],
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hv2 := miniVmRoleT0Valid_to_v2 hvalid
  rcases hvalid with ⟨_, _, _, inp0, hin0, hge, hle, _⟩
  have hrun1 := cert_v2_fn62_ROLE_T0 (txDropIn0Prefix 364 tx) idx cfg whirD13v2_fnTable
    [pad, sibs, leaves] alt (roleT0CostOf (txDropIn0Prefix 364 tx) idx sibs leaves) [encodeScriptNum 1] alt whirD13v2_fnTable
    ⟨hcfg, hasWhirD13V2Table_self, rfl, rfl, pad, sibs, leaves, hv2, rfl, rfl, rfl⟩
    cs [sentinelFrame] rfl
  exact bisim_runsTo_flex Mv2FlexRoleT0Rel mv2FlexRoleT0IdMap whirD13v2_fnTable fn
    (txDropIn0Prefix 364 tx) tx idx cfg hcfg cs ctrl hact
    (fun _ _ h => mv2FlexRoleT0Rel_remap h) (Or.inr (fun _ _ h => mv2FlexRoleT0Rel_noTx h))
    (mv2FlexRoleT0Map_ok htbl tx inp0 hin0 hle (by omega) idx cfg hcfg ctrl)
    .p_62 [pad, sibs, leaves] alt [encodeScriptNum 1] alt _ hrun1

set_option maxRecDepth 80000 in
/-- Exact 23-byte zero-pad prefix of shipped `mv2FnBody_62` is byte-identical to `v2FnBody_62`. -/
theorem mv2RoleT0_zeroPad_prefix_eq :
    mv2FnBody_62.extract 0 23 = v2FnBody_62.extract 0 23 := by
  decide

theorem decode_mv2RoleT0_zeroPad :
    decodeBytecode (mv2FnBody_62.extract 0 23) = some v2RoleT0_zeroPad_ops := by
  rw [mv2RoleT0_zeroPad_prefix_eq]; exact decode_v2RoleT0_zeroPad

/-- **Certified Shipped `minivm-v2` `ROLE_T0` Checked Zero-Pad (`mv2FnBody_62[0..23]`, Bidirectional `iff`):**
    Accepts `[pad, sibs, x]` if and only if `sibs.size ≤ target ∧ pad = 0^{target - sibs.size}`
    (`target = 4800` on Input 2, `4352` on Input 3). -/
theorem cert_mv2_roleT0_checked_zero_pad_iff
    (tx : Tx) (idx : Nat) (hidx : idx ≤ 10000) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (pad sibs x : ByteArray) (hsibsSz : sibs.size ≤ 10000) (fuel : Nat) (hfuel : fuel ≥ 19) :
    let fin := evalOps v2RoleT0_zeroPad_ops [pad, sibs, x] tx idx cfg fuel
    (fin.error = none ∧ fin.stack = [sibs, x]) ↔ checkedZeroPadSpec (miniVmRoleT0PadTarget idx) sibs pad :=
  cert_v2_roleT0_checked_zero_pad_iff tx idx hidx cfg hcfg pad sibs x hsibsSz fuel hfuel

end CashVM.MiniVmV2Cert
