import Air.Goldilocks

/-!
# Air.MiniVmG1

Formal **Layer 3 `AIR ⇒ G1` semantic soundness & completeness bridge** for the universal
62-constraint 13-opcode `minivm-v2` STARK verifier (`general-program.open-system.bch-2026.128/minivm-v2`):

- Independent specification of the canonical `G1` 8-register Goldilocks ISA (`SPEC.md` §3 / `src/stark/g1.ts`).
- Exact 1-to-1 mirror of the 62 `minivm-v2` `EVAL_AIR` polynomial constraints (`CashVM.MiniVmV2Spec.minivmAirConstraints`)
  and 6-bit cyclic shift bijection (`evalMinivmShiftT`).
- **Unconditional Soundness (`air_satisfies_implies_g1_air_run`)**: proves that any 64×32 trace satisfying
  all 62 constraints executes a valid 64-cycle run matching `SPEC.md` §3 on all 12 opcodes `{0..10, 12}`
  and enforcing `(valSrc - 4 * res) ∈ {0, 1, 2, 3}` in `F_p` on `SHR2` (`op = 11`).
- **Genuine Under-Constrained `SHR2` Gap Discovered & Proved (`shr2_wraparound_counterexample`)**:
  constructively exhibits a valid canonical `G1` program (`[SHR2 r0 r1, HALT]`), `stateIn = [0, 0, 0, 0]`,
  forged `stateOut = [4611686017353646080, 0, 0, 0]`, and a 64×32 trace satisfying all 62 AIR constraints
  on every row while violating `executeG1` (`floor(0 / 4) = 0 ≠ 4611686017353646080`).
- **Full `G1` Soundness (`air_satisfies_implies_g1_valid`)**: holds unconditionally for `SHR2`-free programs
  (`air_satisfies_implies_g1_valid_of_no_shr2`) and whenever `4 * res.val < P` on `SHR2` rows.
- **Backwards Range-Check Soundness (`shr2_chain_to_zero_no_wraparound`)**: proves that any `k ≤ 31`
  `SHR2` chain terminated by `ASSERT_Z` (as in `rollup_transfer` and `escrow_settle`) admits ZERO
  mod-`p` wrap-around and forces `x_0 < 4^k` with exact floor division at every step.
- **Completeness (`g1_exec_satisfies_air`)**: every valid `G1` execution deterministically produces a
  64×32 trace satisfying all 62 constraints on all 64 rows.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Air.MiniVmG1

open Air Air.Fp

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-! ## 1. Independent Canonical `G1` Reference ISA (`SPEC.md` §3) -/

/-- Valid `G1` opcodes `0..12` (opcodes `13..15` are forbidden). -/
def OP_HALT     : Nat := 0
def OP_ADD      : Nat := 1
def OP_SUB      : Nat := 2
def OP_MUL      : Nat := 3
def OP_ADDI     : Nat := 4
def OP_MOV      : Nat := 5
def OP_MOVI     : Nat := 6
def OP_EQZ      : Nat := 7
def OP_JNZ      : Nat := 8
def OP_WIT      : Nat := 9
def OP_ASSERT_Z : Nat := 10
def OP_SHR2     : Nat := 11
def OP_MIX      : Nat := 12

/-- A single `G1` instruction `(op, dst, src, imm)`. -/
structure G1Instr where
  op  : Nat
  dst : Nat
  src : Nat
  imm : Fp
  deriving DecidableEq, Repr

/-- Canonical instruction validity (`op ≤ 12`, `dst < 8`, `src < 8`). -/
def G1Instr.valid (ins : G1Instr) : Prop :=
  ins.op ≤ 12 ∧ ins.dst < 8 ∧ ins.src < 8

/-- Packed 10-bit control word `op | (dst << 4) | (src << 7)` (`< 1024`). -/
def G1Instr.ctlWord (ins : G1Instr) : Nat :=
  ins.op + 16 * ins.dst + 128 * ins.src

/-- Decode a 16-bit control word into `(op, dst, src)` (valid iff `ctl < 1024 ∧ ctl % 16 ≤ 12`). -/
def decodeCtlWord (ctl : Nat) : Nat × Nat × Nat :=
  (ctl % 16, (ctl / 16) % 8, (ctl / 128) % 8)

theorem decodeCtlWord_ctlWord (ins : G1Instr) (hv : ins.valid) :
    decodeCtlWord ins.ctlWord = (ins.op, ins.dst, ins.src) := by
  rcases hv with ⟨hop, hdst, hsrc⟩
  simp only [decodeCtlWord, G1Instr.ctlWord, Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem ctlWord_lt_1024 (ins : G1Instr) (hv : ins.valid) : ins.ctlWord < 1024 := by
  rcases hv with ⟨hop, hdst, hsrc⟩
  unfold G1Instr.ctlWord; omega

theorem ctlWord_lt_P (ins : G1Instr) (hv : ins.valid) : ins.ctlWord < P := by
  have := ctlWord_lt_1024 ins hv
  have : 1024 < P := by decide
  omega

/-- A 32-instruction `G1` program ROM. -/
abbrev G1Prog := Fin 32 → G1Instr

/-- Canonical program ROM validity (every slot has `op ≤ 12`, `dst < 8`, `src < 8`). -/
def G1ProgValid (prog : G1Prog) : Prop :=
  ∀ k : Fin 32, (prog k).valid

/-- Architectural VM state at a cycle (`r0..r7`, `pc`, `clk`, `halted`). -/
structure G1State where
  regs   : Fin 8 → Fp
  pc     : Nat
  clk    : Nat
  halted : Bool

/-- Update register `dst` to `v` in `regs : Fin 8 → Fp`. -/
def updateReg (regs : Fin 8 → Fp) (dst : Nat) (v : Fp) : Fin 8 → Fp :=
  fun k => if k.val = dst then v else regs k

/-- Exact initial VM state from `stateIn : Fin 4 → Fp` (`r4..r7 = 0, pc = 0, clk = 0, halted = false`). -/
def g1InitState (stateIn : Fin 4 → Fp) : G1State where
  regs   := fun k => if h : k.val < 4 then stateIn ⟨k.val, h⟩ else 0
  pc     := 0
  clk    := 0
  halted := false

/-- Relational single-step semantics of the canonical `G1` ISA (`SPEC.md` §3).
    `exactShr2 = true` enforces `res = floor(valSrc / 4)` (normative `SPEC.md` §3);
    `exactShr2 = false` enforces the field congruence `(valSrc - 4 * res) ∈ {0, 1, 2, 3}` (exact `minivm-v2` AIR). -/
def G1StepRel (exactShr2 : Bool) (prog : G1Prog) (st st' : G1State) (wit : Option Fp) : Prop :=
  ∃ hpc : st.pc < 32,
    let ins := prog ⟨st.pc, hpc⟩
    ins.valid ∧
    (st.halted = true → ins.op = OP_HALT) ∧
    ∃ hdst : ins.dst < 8, ∃ hsrc : ins.src < 8,
      let valDst := st.regs ⟨ins.dst, hdst⟩
      let valSrc := st.regs ⟨ins.src, hsrc⟩
      let imm := ins.imm
      ∃ res : Fp,
        -- Opcode ALU & witness semantics
        (match ins.op with
         | 0  => res = valDst ∧ wit = none                                    -- HALT
         | 1  => res = valDst + valSrc ∧ wit = none                           -- ADD
         | 2  => res = valDst - valSrc ∧ wit = none                           -- SUB
         | 3  => res = valDst * valSrc ∧ wit = none                           -- MUL
         | 4  => res = valDst + imm ∧ wit = none                              -- ADDI
         | 5  => res = valSrc ∧ wit = none                                    -- MOV
         | 6  => res = imm ∧ wit = none                                       -- MOVI
         | 7  => res = (if valSrc = 0 then 1 else 0) ∧ wit = none             -- EQZ
         | 8  => res = valDst ∧ wit = none                                    -- JNZ
         | 9  => wit = some res                                               -- WIT
         | 10 => res = valDst ∧ valSrc = 0 ∧ wit = none                       -- ASSERT_Z
         | 11 =>                                                              -- SHR2
           (if exactShr2 then res = Fp.ofNat (valSrc.val / 4)
            else
              let d := valSrc - Fp.ofNat 4 * res
              d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) ∧ wit = none
         | 12 =>                                                              -- MIX
           let t := valDst + valSrc + imm
           res = Fp.sbox7 t + valDst ∧ wit = none
         | _  => False) ∧
        -- Next-state register, pc, clk, halted updates
        st'.regs = updateReg st.regs ins.dst res ∧
        st'.pc = (if ins.op = OP_HALT then st.pc
                  else if ins.op = OP_JNZ ∧ valSrc ≠ 0 then imm.val
                  else st.pc + 1) ∧
        st'.clk = st.clk + 1 ∧
        st'.halted = (ins.op == OP_HALT)

/-- Exact 64-cycle execution relation: states `s 0 .. s 63` start at `g1InitState stateIn`,
    take 63 valid transitions `s t → s (t+1)` consuming `wit t`, execute `HALT` at cycle 63,
    and output `stateOut` in `r0..r3` at cycle 63. -/
def G1ExecRel (exactShr2 : Bool) (prog : G1Prog) (stateIn stateOut : Fin 4 → Fp)
    (wits : List Fp) : Prop :=
  ∃ (s : Fin 64 → G1State) (stepWit : Fin 63 → Option Fp),
    s ⟨0, by decide⟩ = g1InitState stateIn ∧
    (∀ t : Fin 63,
      G1StepRel exactShr2 prog (s ⟨t.val, by omega⟩) (s ⟨t.val + 1, by omega⟩) (stepWit t)) ∧
    (∃ hpc : (s ⟨63, by decide⟩).pc < 32,
      (prog ⟨(s ⟨63, by decide⟩).pc, hpc⟩).valid ∧
      (prog ⟨(s ⟨63, by decide⟩).pc, hpc⟩).op = OP_HALT) ∧
    (∀ k : Fin 4, (s ⟨63, by decide⟩).regs ⟨k.val, by omega⟩ = stateOut k) ∧
    wits = (List.finRange 63).filterMap stepWit

/-- Normative `G1` execution (`SPEC.md` §3: exact `SHR2` floor division). -/
abbrev G1Run (prog : G1Prog) (stateIn stateOut : Fin 4 → Fp) (wits : List Fp) : Prop :=
  G1ExecRel true prog stateIn stateOut wits

/-- Exact `minivm-v2` AIR relational execution (exact `SPEC.md` §3 on 12/13 opcodes,
    field congruence `(valSrc - 4 * res) ∈ {0, 1, 2, 3}` on `SHR2`). -/
abbrev G1AirRun (prog : G1Prog) (stateIn stateOut : Fin 4 → Fp) (wits : List Fp) : Prop :=
  G1ExecRel false prog stateIn stateOut wits

/-! ## 2. Exact Mirror of the 62 `minivm-v2` `EVAL_AIR` Constraints & `EVAL_SHIFT_T` -/

/-- Exact 6-bit cyclic shift bijection `EVAL_SHIFT_T` (`CashVM.MiniVmV2Spec.evalMinivmShiftTSpec`)
    over `Fp` on boolean hypercube coordinates `r, y : Fin 7 → Fp`. -/
def eqBit (a b : Fp) : Fp := a * b + (1 - a) * (1 - b)

def shiftTStep (acc carry r y : Fp) : Fp × Fp :=
  (acc * eqBit r y + carry * (1 - r) * y, carry * r * (1 - y))

def shiftTLoop : List Fp → List Fp → Fp → Fp → Fp × Fp
  | r :: rs, y :: ys, acc, carry =>
    let (acc', carry') := shiftTStep acc carry r y
    shiftTLoop rs ys acc' carry'
  | _, _, acc, carry => (acc, carry)

def evalMinivmShiftT (r y : List Fp) : Fp :=
  let eq6 := eqBit (r.getD 6 0) (y.getD 6 0)
  let (acc, carry) := shiftTLoop (r.take 6) (y.take 6) 0 1
  eq6 * (acc + carry)

private theorem shiftTLoop_bools :
    ∀ (rb yb : List Bool), rb.length = yb.length → ∀ (acc carry : Bool),
      ¬ (acc = true ∧ carry = true) →
      shiftTLoop (rb.map ofBool) (yb.map ofBool) (ofBool acc) (ofBool carry) =
        let n := rb.length
        let rv := boolsToNat rb
        let yv := boolsToNat yb
        (ofBool ((acc && (yv == rv)) || (carry && (yv == rv + 1))),
         ofBool (carry && (rv == 2 ^ n - 1) && (yv == 0))) := by
  intro rb
  induction rb with
  | nil =>
    intro yb h acc carry hdisj
    cases yb with
    | cons _ _ => simp at h
    | nil =>
      cases acc <;> cases carry <;> simp [shiftTLoop, boolsToNat, ofBool] at hdisj ⊢
  | cons r rs ih =>
    intro yb h acc carry hdisj
    cases yb with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.map_cons, shiftTLoop, shiftTStep]
      have hstep :
          (ofBool acc * eqBit (ofBool r) (ofBool y) + ofBool carry * (1 - ofBool r) * ofBool y,
           ofBool carry * ofBool r * (1 - ofBool y)) =
          (ofBool ((acc && (r == y)) || (carry && !r && y)),
           ofBool (carry && r && !y)) := by
        cases acc <;> cases carry <;> cases r <;> cases y <;>
          simp [ofBool, eqBit, sub_self, sub_zero, zero_mul, mul_zero, one_mul, mul_one,
                zero_add, add_zero] at hdisj ⊢
      have hfst : ofBool acc * eqBit (ofBool r) (ofBool y) + ofBool carry * (1 - ofBool r) * ofBool y =
          ofBool ((acc && (r == y)) || (carry && !r && y)) := congrArg Prod.fst hstep
      have hsnd : ofBool carry * ofBool r * (1 - ofBool y) =
          ofBool (carry && r && !y) := congrArg Prod.snd hstep
      rw [hfst, hsnd]
      have hdisj' : ¬ (((acc && (r == y)) || (carry && !r && y)) = true ∧ (carry && r && !y) = true) := by
        cases acc <;> cases carry <;> cases r <;> cases y <;> simp at hdisj ⊢
      rw [ih ys h _ _ hdisj']
      have hlt_r := boolsToNat_lt rs
      have hlt_y := boolsToNat_lt ys
      have hpow : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_pos : 1 ≤ 2 ^ rs.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, boolsToNat, hpow]
      cases acc <;> cases carry <;> cases r <;> cases y <;> simp at hdisj ⊢
      all_goals
        first
        | rfl
        | (constructor <;> (first | rfl | (congr 1; apply Bool.eq_iff_iff.mpr; simp; try omega) | (apply Bool.eq_iff_iff.mpr; simp; try omega)))
        | (congr 1; apply Bool.eq_iff_iff.mpr; simp; try omega)
        | (apply Bool.eq_iff_iff.mpr; simp; try omega)

/-- **Exact Boolean-Hypercube Shift Bijection Theorem for `minivm-v2`**:
    On 7-bit boolean coordinates `r, y` representing rows `0..127` (with bit 6 = blinding half),
    `evalMinivmShiftT r y = 1` iff `r` and `y` lie in the same half (`r_6 = y_6`) and
    `y_lo = (r_lo + 1) mod 64`, and `0` otherwise! -/
theorem evalMinivmShiftT_bools (rlo ylo : Nat) (hr : rlo < 64) (hy : ylo < 64) (r6 y6 : Bool) :
    let rBits := (natToBools 6 rlo ++ [r6]).map ofBool
    let yBits := (natToBools 6 ylo ++ [y6]).map ofBool
    evalMinivmShiftT rBits yBits =
      if r6 = y6 ∧ ylo = (rlo + 1) % 64 then 1 else 0 := by
  dsimp only
  unfold evalMinivmShiftT
  have htakeR : ((natToBools 6 rlo ++ [r6]).map ofBool).take 6 = (natToBools 6 rlo).map ofBool := by
    rw [List.map_append, List.take_append_of_le_length (by simp [natToBools_length]),
        List.take_of_length_le (by simp [natToBools_length])]
  have htakeY : ((natToBools 6 ylo ++ [y6]).map ofBool).take 6 = (natToBools 6 ylo).map ofBool := by
    rw [List.map_append, List.take_append_of_le_length (by simp [natToBools_length]),
        List.take_of_length_le (by simp [natToBools_length])]
  have hgetR6 : ((natToBools 6 rlo ++ [r6]).map ofBool).getD 6 0 = ofBool r6 := by
    simp [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append, natToBools_length]
  have hgetY6 : ((natToBools 6 ylo ++ [y6]).map ofBool).getD 6 0 = ofBool y6 := by
    simp [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append, natToBools_length]
  rw [htakeR, htakeY, hgetR6, hgetY6]
  have hloop := shiftTLoop_bools (natToBools 6 rlo) (natToBools 6 ylo) (by simp [natToBools_length]) false true (by simp)
  rw [boolsToNat_natToBools 6 rlo hr, boolsToNat_natToBools 6 ylo hy, natToBools_length] at hloop
  simp only [Bool.false_and, Bool.false_or, Bool.true_and] at hloop
  have hsumLoop :
      let res := shiftTLoop ((natToBools 6 rlo).map ofBool) ((natToBools 6 ylo).map ofBool) 0 1
      res.1 + res.2 = if ylo = (rlo + 1) % 64 then 1 else 0 := by
    change (shiftTLoop ((natToBools 6 rlo).map ofBool) ((natToBools 6 ylo).map ofBool) (ofBool false) (ofBool true)).1 +
           (shiftTLoop ((natToBools 6 rlo).map ofBool) ((natToBools 6 ylo).map ofBool) (ofBool false) (ofBool true)).2 = _
    rw [hloop]
    have hcase : (ylo = (rlo + 1) % 64) ↔ (ylo = rlo + 1 ∨ (rlo = 63 ∧ ylo = 0)) := by omega
    by_cases hstep : ylo = rlo + 1
    · have hmod : ylo = (rlo + 1) % 64 := hcase.mpr (Or.inl hstep)
      have hne63 : rlo ≠ 63 := by omega
      rw [if_pos hmod]
      simp [hstep, hne63, ofBool, add_zero]
    · by_cases hwrap : rlo = 63 ∧ ylo = 0
      · have hmod : ylo = (rlo + 1) % 64 := hcase.mpr (Or.inr hwrap)
        rw [if_pos hmod]
        simp [hstep, hwrap.1, hwrap.2, ofBool, zero_add]
      · have hmod : ylo ≠ (rlo + 1) % 64 := fun hm => (hcase.mp hm).elim hstep hwrap
        have hb : ((rlo == 63) && (ylo == 0)) = false := by
          cases h1' : (rlo == 63) <;> cases h2' : (ylo == 0) <;> simp at h1' h2' ⊢
          exact hwrap ⟨h1', h2'⟩
        rw [if_neg hmod]
        simp only [show (ylo == rlo + 1) = false from beq_false_of_ne hstep, hb,
                   ofBool, Bool.false_eq_true, ite_false, add_zero]
  dsimp only at hsumLoop ⊢
  rw [hsumLoop]
  by_cases h6 : r6 = y6
  · subst h6
    have heq6 : eqBit (ofBool r6) (ofBool r6) = 1 := by
      cases r6 <;> simp [eqBit, ofBool, sub_self, sub_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero]
    rw [heq6, one_mul]
    by_cases hm : ylo = (rlo + 1) % 64 <;> simp [hm]
  · have heq6 : eqBit (ofBool r6) (ofBool y6) = 0 := by
      cases r6 <;> cases y6 <;> simp [eqBit, ofBool, sub_self, sub_zero, zero_mul, mul_zero, one_mul, zero_add, add_zero] at h6 ⊢
    rw [heq6, zero_mul, if_neg (fun ⟨h, _⟩ => h6 h)]

/-- Group A (`17` constraints): boolean checks on `halted`, `col[11..25]`, `isZero`. -/
def miniVmGrpA (col : Fin 32 → Fp) : List Fp :=
  let colL : List Fp := (List.finRange 32).map col
  let boolChk (x : Fp) : Fp := x * (x - 1)
  [boolChk (col ⟨10, by decide⟩)] ++
  ((List.range 15).map (fun i => boolChk (colL.getD (11 + i) 0))) ++
  [boolChk (col ⟨31, by decide⟩)]

/-- Group B (`7` constraints): forbidden opcodes 13..15, `pc` bit decomp, ROM `ctl`/`imm` lookup, register muxes. -/
def miniVmGrpB (col : Fin 32 → Fp) (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp) : List Fp :=
  let colL : List Fp := (List.finRange 32).map col
  let isPc  := expandEqBits ((colL.drop 11).take 5)
  let isDst := expandEqBits ((colL.drop 20).take 3)
  let isSrc := expandEqBits ((colL.drop 23).take 3)
  let progCtlV := sumRange 32 (fun k =>
    isPc.getD k 0 * if h : k < 32 then Fp.ofNat (progCtl ⟨k, h⟩) else 0)
  let progImmV := sumRange 32 (fun k =>
    isPc.getD k 0 * if h : k < 32 then progImm ⟨k, h⟩ else 0)
  let muxDst := dot isDst (colL.take 8)
  let muxSrc := dot isSrc (colL.take 8)
  let op32 := col ⟨19, by decide⟩ * col ⟨18, by decide⟩
  let pcBits := col ⟨11, by decide⟩ + col ⟨12, by decide⟩ * Fp.ofNat 2 +
                col ⟨13, by decide⟩ * Fp.ofNat 4 + col ⟨14, by decide⟩ * Fp.ofNat 8 +
                col ⟨15, by decide⟩ * Fp.ofNat 16
  let opVal  := (col ⟨16, by decide⟩ + col ⟨17, by decide⟩ * Fp.ofNat 2) +
                (col ⟨18, by decide⟩ * Fp.ofNat 4 + col ⟨19, by decide⟩ * Fp.ofNat 8)
  let dstVal := (col ⟨20, by decide⟩ + col ⟨21, by decide⟩ * Fp.ofNat 2) +
                col ⟨22, by decide⟩ * Fp.ofNat 4
  let srcVal := (col ⟨23, by decide⟩ + col ⟨24, by decide⟩ * Fp.ofNat 2) +
                col ⟨25, by decide⟩ * Fp.ofNat 4
  let ctlWord := opVal + (dstVal * Fp.ofNat 16 + srcVal * Fp.ofNat 128)
  [ op32 * col ⟨16, by decide⟩,
    op32 * col ⟨17, by decide⟩,
    col ⟨8, by decide⟩ - pcBits,
    ctlWord - progCtlV,
    col ⟨26, by decide⟩ - progImmV,
    col ⟨27, by decide⟩ - muxDst,
    col ⟨28, by decide⟩ - muxSrc ]

/-- Group C (`11` constraints): `HALT` freeze, ALU, `EQZ`/`JNZ` zero-check, `ASSERT_Z`, `SHR2`, `MIX`, `aux`/`isZero` zeroing. -/
def miniVmGrpC (col : Fin 32 → Fp) : List Fp :=
  let colL : List Fp := (List.finRange 32).map col
  let isOp   := expandEqBits ((colL.drop 16).take 4)
  let halted := col ⟨10, by decide⟩
  let imm    := col ⟨26, by decide⟩
  let valDst := col ⟨27, by decide⟩
  let valSrc := col ⟨28, by decide⟩
  let res    := col ⟨29, by decide⟩
  let aux    := col ⟨30, by decide⟩
  let isZero := col ⟨31, by decide⟩
  let tMix := valDst + valSrc + imm
  let isKeep := isOp.getD 0 0 + isOp.getD 8 0 + isOp.getD 10 0
  let aluRes :=
    isKeep * (res - valDst) +
    isOp.getD 1 0 * ((res - valDst) - valSrc) +
    isOp.getD 2 0 * ((res - valDst) + valSrc) +
    isOp.getD 3 0 * (res - valDst * valSrc) +
    isOp.getD 4 0 * ((res - valDst) - imm) +
    isOp.getD 5 0 * (res - valSrc) +
    isOp.getD 6 0 * (res - imm) +
    isOp.getD 7 0 * (res - isZero) +
    isOp.getD 12 0 * ((res - (aux * aux) * tMix) - valDst)
  let isZop := isOp.getD 7 0 + isOp.getD 8 0
  let dShr  := valSrc - res * Fp.ofNat 4
  let t3    := (tMix * tMix) * tMix
  let usesAux := isZop + isOp.getD 11 0 + isOp.getD 12 0
  [ halted * (1 - isOp.getD 0 0),
    aluRes,
    (isZop * valSrc) * isZero,
    isZop * (valSrc * aux - (1 - isZero)),
    isOp.getD 10 0 * valSrc,
    isOp.getD 11 0 * (aux - dShr * (dShr - 1)),
    ((isOp.getD 11 0 * aux) * (dShr - Fp.ofNat 2)) * (dShr - Fp.ofNat 3),
    isOp.getD 12 0 * (aux - t3),
    (1 - usesAux) * aux,
    (1 - isZop) * isZero,
    isZero * aux ]

/-- Group D (`11` constraints, gated by `notLast`): register transitions, `pc`, `clk`, `halted`. -/
def miniVmGrpD (t : Fin 64) (col : Fin 32 → Fp) (next : Fin 11 → Fp) : List Fp :=
  let rBits := (natToBools 6 t.val).map ofBool
  let isLast  := (List.range 6).foldl (fun acc i => acc * rBits.getD i 0) 1
  let notLast := 1 - isLast
  let colL : List Fp := (List.finRange 32).map col
  let isOp  := expandEqBits ((colL.drop 16).take 4)
  let isDst := expandEqBits ((colL.drop 20).take 3)
  let pc     := col ⟨8, by decide⟩
  let clk    := col ⟨9, by decide⟩
  let imm    := col ⟨26, by decide⟩
  let res    := col ⟨29, by decide⟩
  let isZero := col ⟨31, by decide⟩
  let regStep (k : Fin 8) : Fp :=
    let ck := col ⟨k.val, by omega⟩
    let target := ck + isDst.getD k.val 0 * (res - ck)
    notLast * (next ⟨k.val, by omega⟩ - target)
  let pcPlus1 := pc + 1
  let pcTarget := (pcPlus1 - isOp.getD 0 0) +
                  (isOp.getD 8 0 * (1 - isZero)) * (imm - pcPlus1)
  ((List.finRange 8).map regStep) ++
  [ notLast * (next ⟨8, by decide⟩ - pcTarget),
    notLast * (next ⟨9, by decide⟩ - (clk + 1)),
    notLast * (next ⟨10, by decide⟩ - isOp.getD 0 0) ]

/-- Group E (`16` constraints: 11 gated by `isFirst`, 5 gated by `isLast`): boundary constraints. -/
def miniVmGrpE (t : Fin 64) (col : Fin 32 → Fp) (stateIn stateOut : Fin 4 → Fp) : List Fp :=
  let rBits := (natToBools 6 t.val).map ofBool
  let isFirst := (List.range 6).foldl (fun acc i => acc * (1 - rBits.getD i 0)) 1
  let isLast  := (List.range 6).foldl (fun acc i => acc * rBits.getD i 0) 1
  let colL : List Fp := (List.finRange 32).map col
  let isOp := expandEqBits ((colL.drop 16).take 4)
  ((List.finRange 4).map (fun k => isFirst * (col ⟨k.val, by omega⟩ - stateIn k))) ++
  ((List.finRange 4).map (fun k => isFirst * col ⟨4 + k.val, by omega⟩)) ++
  [ isFirst * col ⟨8, by decide⟩,
    isFirst * col ⟨9, by decide⟩,
    isFirst * col ⟨10, by decide⟩ ] ++
  ((List.finRange 4).map (fun k => isLast * (col ⟨k.val, by omega⟩ - stateOut k))) ++
  [ isLast * (1 - isOp.getD 0 0) ]

/-- Exact 62-constraint list of the universal `G1` `minivm-v2` AIR
    (1-to-1 mirror of `CashVM.MiniVmV2Spec.minivmAirConstraints` over base field `Fp`
    at boolean row `t : Fin 64`). -/
def minivmAirConstraints (t : Fin 64) (col : Fin 32 → Fp) (next : Fin 11 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp)
    (stateIn stateOut : Fin 4 → Fp) : List Fp :=
  miniVmGrpA col ++
  miniVmGrpB col progCtl progImm ++
  miniVmGrpC col ++
  miniVmGrpD t col next ++
  miniVmGrpE t col stateIn stateOut

/-- Exact constraint count: `minivm-v2` enforces 62 constraints (`17 + 7 + 11 + 11 + 16 = 62`). -/
theorem minivmAirConstraints_length (t : Fin 64) (col : Fin 32 → Fp) (next : Fin 11 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp) (stateIn stateOut : Fin 4 → Fp) :
    (minivmAirConstraints t col next progCtl progImm stateIn stateOut).length = 62 := by
  simp [minivmAirConstraints, miniVmGrpA, miniVmGrpB, miniVmGrpC, miniVmGrpD, miniVmGrpE]

private theorem grpA_zero {t col next progCtl progImm stateIn stateOut}
    (h : ∀ c ∈ minivmAirConstraints t col next progCtl progImm stateIn stateOut, c = 0) :
    ∀ c ∈ miniVmGrpA col, c = 0 := fun c hc => by
  apply h; unfold minivmAirConstraints
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; exact hc

private theorem grpB_zero {t col next progCtl progImm stateIn stateOut}
    (h : ∀ c ∈ minivmAirConstraints t col next progCtl progImm stateIn stateOut, c = 0) :
    ∀ c ∈ miniVmGrpB col progCtl progImm, c = 0 := fun c hc => by
  apply h; unfold minivmAirConstraints
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_right; exact hc

private theorem grpC_zero {t col next progCtl progImm stateIn stateOut}
    (h : ∀ c ∈ minivmAirConstraints t col next progCtl progImm stateIn stateOut, c = 0) :
    ∀ c ∈ miniVmGrpC col, c = 0 := fun c hc => by
  apply h; unfold minivmAirConstraints
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right; exact hc

private theorem grpD_zero {t col next progCtl progImm stateIn stateOut}
    (h : ∀ c ∈ minivmAirConstraints t col next progCtl progImm stateIn stateOut, c = 0) :
    ∀ c ∈ miniVmGrpD t col next, c = 0 := fun c hc => by
  apply h; unfold minivmAirConstraints
  apply List.mem_append_left; apply List.mem_append_right; exact hc

private theorem grpE_zero {t col next progCtl progImm stateIn stateOut}
    (h : ∀ c ∈ minivmAirConstraints t col next progCtl progImm stateIn stateOut, c = 0) :
    ∀ c ∈ miniVmGrpE t col stateIn stateOut, c = 0 := fun c hc => by
  apply h; unfold minivmAirConstraints
  apply List.mem_append_right; exact hc

/-- Complete `EVAL_AIR` Horner evaluation on row `t` (`r_6 = 0` active witness half). -/
def evalMinivmAir (t : Fin 64) (col : Fin 32 → Fp) (next : Fin 11 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp)
    (stateIn stateOut : Fin 4 → Fp) (alpha : Fp) : Fp :=
  horner alpha (minivmAirConstraints t col next progCtl progImm stateIn stateOut)

/-- Cyclic next-row slice `next_k(t) = tr ((t + 1) mod 64) k` for `k < 11` (induced by `EVAL_SHIFT_T`). -/
def nextRow (tr : Fin 64 → Fin 32 → Fp) (t : Fin 64) : Fin 11 → Fp :=
  fun k => tr ⟨(t.val + 1) % 64, Nat.mod_lt _ (by decide)⟩ ⟨k.val, by omega⟩

/-- Full 62-constraint satisfaction predicate across all 64 active execution rows `t ∈ {0..63}`. -/
def MiniVmAirSatisfied (tr : Fin 64 → Fin 32 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp)
    (stateIn stateOut : Fin 4 → Fp) : Prop :=
  ∀ t : Fin 64, ∀ c ∈ minivmAirConstraints t (tr t) (nextRow tr t) progCtl progImm stateIn stateOut, c = 0

theorem evalMinivmAir_zero_of_satisfied (tr : Fin 64 → Fin 32 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp) (stateIn stateOut : Fin 4 → Fp)
    (hsat : MiniVmAirSatisfied tr progCtl progImm stateIn stateOut) (t : Fin 64) (alpha : Fp) :
    evalMinivmAir t (tr t) (nextRow tr t) progCtl progImm stateIn stateOut alpha = 0 :=
  horner_all_zero alpha _ (hsat t)

/-! ## 3. Selector & Bit-Decomposition Lemmas for `minivm-v2` -/

private theorem isFirst_eval (t : Fin 64) :
    (List.range 6).foldl (fun acc i => acc * (1 - ((natToBools 6 t.val).map ofBool).getD i 0)) 1 =
      if t.val = 0 then 1 else 0 := by
  have ht : t.val < 64 := t.isLt
  have hbit : ∀ i < 6, ((natToBools 6 t.val).map ofBool).getD i 0 =
      ofBool ((t.val / 2 ^ i) % 2 == 1) := by
    intro i hi
    simp only [natToBools, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
               List.getElem?_range hi, Option.map_some, Option.getD_some, Function.comp_def]
  have hstep : ∀ n ≤ 6,
      (List.range n).foldl (fun acc i => acc * (1 - ((natToBools 6 t.val).map ofBool).getD i 0)) 1 =
        if t.val % 2 ^ n = 0 then 1 else 0 := by
    intro n hn
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
          hbit n (by omega)]
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have hpos : 0 < 2 ^ n := Nat.one_le_pow n 2 (by decide)
      by_cases hlow : t.val % 2 ^ n = 0
      · rw [if_pos hlow, one_mul]
        have hdiv : t.val = 2 ^ n * (t.val / 2 ^ n) := by
          have := Nat.div_add_mod t.val (2 ^ n); omega
        by_cases hpar : (t.val / 2 ^ n) % 2 = 0
        · have hmod : t.val % 2 ^ (n + 1) = 0 := by
            rw [hpow, hdiv]
            have hq : t.val / 2 ^ n = 2 * ((t.val / 2 ^ n) / 2) := by omega
            rw [hq, ← Nat.mul_assoc, Nat.mul_mod_right]
          simp [hpar, hmod, ofBool, sub_zero]
        · have hpar1 : (t.val / 2 ^ n) % 2 = 1 := by omega
          have hmod : t.val % 2 ^ (n + 1) ≠ 0 := by
            intro hm
            rw [hpow, hdiv] at hm
            have hdvd : 2 ^ n * 2 ∣ 2 ^ n * (t.val / 2 ^ n) := Nat.dvd_of_mod_eq_zero hm
            rcases hdvd with ⟨q, hq⟩
            rw [Nat.mul_assoc] at hq
            have : t.val / 2 ^ n = 2 * q := Nat.eq_of_mul_eq_mul_left hpos hq
            omega
          simp [hpar1, hmod, ofBool, sub_self]
      · rw [if_neg hlow, zero_mul]
        have hmod : t.val % 2 ^ (n + 1) ≠ 0 := by
          intro hm
          rw [hpow] at hm
          have hdvd : 2 ^ n ∣ t.val := Nat.dvd_trans (Nat.dvd_mul_right (2 ^ n) 2) (Nat.dvd_of_mod_eq_zero hm)
          exact hlow (Nat.mod_eq_zero_of_dvd hdvd)
        rw [if_neg hmod]
  simpa [Nat.mod_eq_of_lt ht] using hstep 6 (Nat.le_refl 6)

private theorem isLast_eval (t : Fin 64) :
    (List.range 6).foldl (fun acc i => acc * ((natToBools 6 t.val).map ofBool).getD i 0) 1 =
      if t.val = 63 then 1 else 0 := by
  have ht : t.val < 64 := t.isLt
  have hbit : ∀ i < 6, ((natToBools 6 t.val).map ofBool).getD i 0 =
      ofBool ((t.val / 2 ^ i) % 2 == 1) := by
    intro i hi
    simp only [natToBools, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
               List.getElem?_range hi, Option.map_some, Option.getD_some, Function.comp_def]
  have hstep : ∀ n ≤ 6,
      (List.range n).foldl (fun acc i => acc * ((natToBools 6 t.val).map ofBool).getD i 0) 1 =
        if t.val % 2 ^ n = 2 ^ n - 1 then 1 else 0 := by
    intro n hn
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
          hbit n (by omega)]
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      have hpos : 0 < 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hdivmod : t.val % (2 ^ n * 2) = t.val % 2 ^ n + 2 ^ n * ((t.val / 2 ^ n) % 2) := by
        have h1 := Nat.div_add_mod t.val (2 ^ n)
        have h2 := Nat.div_add_mod (t.val / 2 ^ n) 2
        have h3 := Nat.div_add_mod t.val (2 ^ n * 2)
        have hdiv : t.val / (2 ^ n * 2) = (t.val / 2 ^ n) / 2 := (Nat.div_div_eq_div_mul ..).symm
        rw [hdiv] at h3
        have hlt1 : t.val % 2 ^ n < 2 ^ n := Nat.mod_lt t.val hpos
        have hlt2 : (t.val / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hsum : 2 ^ n * (t.val / 2 ^ n) = (2 ^ n * 2) * ((t.val / 2 ^ n) / 2) + 2 ^ n * ((t.val / 2 ^ n) % 2) := by
          calc 2 ^ n * (t.val / 2 ^ n)
              = 2 ^ n * (2 * ((t.val / 2 ^ n) / 2) + (t.val / 2 ^ n) % 2) := congrArg (2 ^ n * ·) h2.symm
            _ = 2 ^ n * (2 * ((t.val / 2 ^ n) / 2)) + 2 ^ n * ((t.val / 2 ^ n) % 2) := Nat.mul_add ..
            _ = (2 ^ n * 2) * ((t.val / 2 ^ n) / 2) + 2 ^ n * ((t.val / 2 ^ n) % 2) := by rw [← Nat.mul_assoc]
        omega
      by_cases hlow : t.val % 2 ^ n = 2 ^ n - 1
      · rw [if_pos hlow, one_mul]
        by_cases hpar : (t.val / 2 ^ n) % 2 = 1
        · have hmod : t.val % 2 ^ (n + 1) = 2 ^ (n + 1) - 1 := by
            rw [hpow, hdivmod, hlow, hpar]; omega
          simp [hpar, hmod, ofBool]
        · have hpar0 : (t.val / 2 ^ n) % 2 = 0 := by omega
          have hmod : t.val % 2 ^ (n + 1) ≠ 2 ^ (n + 1) - 1 := by
            rw [hpow, hdivmod, hlow, hpar0]; omega
          simp [hpar0, hmod, ofBool]
      · rw [if_neg hlow, zero_mul]
        have hlt1 : t.val % 2 ^ n < 2 ^ n := Nat.mod_lt t.val hpos
        have hlt2 : (t.val / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hmod : t.val % 2 ^ (n + 1) ≠ 2 ^ (n + 1) - 1 := by
          rw [hpow, hdivmod]
          cases hq : (t.val / 2 ^ n) % 2 with
          | zero => omega
          | succ m =>
            have hm0 : m = 0 := by omega
            subst hm0; omega
        rw [if_neg hmod]
  simpa [Nat.mod_eq_of_lt ht] using hstep 6 (Nat.le_refl 6)

/-- Helper to read the `i`-th element of a list `cs` when `∀ c ∈ cs, c = 0`. -/
private theorem getElem_zero_of_all {cs : List Fp} (h : ∀ c ∈ cs, c = 0) (i : Nat) (hi : i < cs.length) :
    cs[i]'hi = 0 :=
  h (cs[i]'hi) (List.getElem_mem hi)

/-- Slice `(List.finRange 32).map col` into a concrete list of `k` elements starting at `off`. -/
private theorem colL_drop_take_5 (col : Fin 32 → Fp) :
    (((List.finRange 32).map col).drop 11).take 5 =
      [col ⟨11, by decide⟩, col ⟨12, by decide⟩, col ⟨13, by decide⟩,
       col ⟨14, by decide⟩, col ⟨15, by decide⟩] := rfl

private theorem colL_drop_take_4 (col : Fin 32 → Fp) :
    (((List.finRange 32).map col).drop 16).take 4 =
      [col ⟨16, by decide⟩, col ⟨17, by decide⟩, col ⟨18, by decide⟩, col ⟨19, by decide⟩] := rfl

private theorem colL_drop_take_3_dst (col : Fin 32 → Fp) :
    (((List.finRange 32).map col).drop 20).take 3 =
      [col ⟨20, by decide⟩, col ⟨21, by decide⟩, col ⟨22, by decide⟩] := rfl

private theorem colL_drop_take_3_src (col : Fin 32 → Fp) :
    (((List.finRange 32).map col).drop 23).take 3 =
      [col ⟨23, by decide⟩, col ⟨24, by decide⟩, col ⟨25, by decide⟩] := rfl

private theorem colL_take_8 (col : Fin 32 → Fp) :
    ((List.finRange 32).map col).take 8 =
      [col ⟨0, by decide⟩, col ⟨1, by decide⟩, col ⟨2, by decide⟩, col ⟨3, by decide⟩,
       col ⟨4, by decide⟩, col ⟨5, by decide⟩, col ⟨6, by decide⟩, col ⟨7, by decide⟩] := rfl

private theorem colL_getD (col : Fin 32 → Fp) (i : Nat) (hi : i < 32) :
    ((List.finRange 32).map col).getD i 0 = col ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

private theorem ofBool_bits5_val (b0 b1 b2 b3 b4 : Bool) :
    ofBool b0 + ofBool b1 * Fp.ofNat 2 + ofBool b2 * Fp.ofNat 4 +
      ofBool b3 * Fp.ofNat 8 + ofBool b4 * Fp.ofNat 16 =
    Fp.ofNat (boolsToNat [b0, b1, b2, b3, b4]) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

private theorem ofBool_bits4_val (b0 b1 b2 b3 : Bool) :
    (ofBool b0 + ofBool b1 * Fp.ofNat 2) +
      (ofBool b2 * Fp.ofNat 4 + ofBool b3 * Fp.ofNat 8) =
    Fp.ofNat (boolsToNat [b0, b1, b2, b3]) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem ofBool_bits3_val (b0 b1 b2 : Bool) :
    (ofBool b0 + ofBool b1 * Fp.ofNat 2) + ofBool b2 * Fp.ofNat 4 =
    Fp.ofNat (boolsToNat [b0, b1, b2]) := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

private theorem op_le_12_of_forbidden (b0 b1 b2 b3 : Bool)
    (h1 : (ofBool b3 * ofBool b2) * ofBool b0 = 0)
    (h2 : (ofBool b3 * ofBool b2) * ofBool b1 = 0) :
    boolsToNat [b0, b1, b2, b3] ≤ 12 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [boolsToNat, ofBool, one_mul, mul_one, zero_mul, mul_zero] at h1 h2 ⊢ <;>
    first | exact absurd h1 one_ne_zero | exact absurd h2 one_ne_zero

/-! ## 4. Unconditional Soundness of the 62 Constraints (`AIR ⇒ G1AirRun`) -/

/-- Decoded row invariant extracted from the 62 constraints at any single row `t : Fin 64`. -/
private structure DecodedRow (col : Fin 32 → Fp) where
  haltedB : Bool
  pcB0 : Bool
  pcB1 : Bool
  pcB2 : Bool
  pcB3 : Bool
  pcB4 : Bool
  opB0 : Bool
  opB1 : Bool
  opB2 : Bool
  opB3 : Bool
  dstB0 : Bool
  dstB1 : Bool
  dstB2 : Bool
  srcB0 : Bool
  srcB1 : Bool
  srcB2 : Bool
  isZeroB : Bool
  hHalted : col ⟨10, by decide⟩ = ofBool haltedB
  hPc0 : col ⟨11, by decide⟩ = ofBool pcB0
  hPc1 : col ⟨12, by decide⟩ = ofBool pcB1
  hPc2 : col ⟨13, by decide⟩ = ofBool pcB2
  hPc3 : col ⟨14, by decide⟩ = ofBool pcB3
  hPc4 : col ⟨15, by decide⟩ = ofBool pcB4
  hOp0 : col ⟨16, by decide⟩ = ofBool opB0
  hOp1 : col ⟨17, by decide⟩ = ofBool opB1
  hOp2 : col ⟨18, by decide⟩ = ofBool opB2
  hOp3 : col ⟨19, by decide⟩ = ofBool opB3
  hDst0 : col ⟨20, by decide⟩ = ofBool dstB0
  hDst1 : col ⟨21, by decide⟩ = ofBool dstB1
  hDst2 : col ⟨22, by decide⟩ = ofBool dstB2
  hSrc0 : col ⟨23, by decide⟩ = ofBool srcB0
  hSrc1 : col ⟨24, by decide⟩ = ofBool srcB1
  hSrc2 : col ⟨25, by decide⟩ = ofBool srcB2
  hIsZero : col ⟨31, by decide⟩ = ofBool isZeroB

private def DecodedRow.pcNat {col} (d : DecodedRow col) : Nat :=
  boolsToNat [d.pcB0, d.pcB1, d.pcB2, d.pcB3, d.pcB4]

private def DecodedRow.opNat {col} (d : DecodedRow col) : Nat :=
  boolsToNat [d.opB0, d.opB1, d.opB2, d.opB3]

private def DecodedRow.dstNat {col} (d : DecodedRow col) : Nat :=
  boolsToNat [d.dstB0, d.dstB1, d.dstB2]

private def DecodedRow.srcNat {col} (d : DecodedRow col) : Nat :=
  boolsToNat [d.srcB0, d.srcB1, d.srcB2]

private theorem DecodedRow.pcNat_lt {col} (d : DecodedRow col) : d.pcNat < 32 :=
  boolsToNat_lt [d.pcB0, d.pcB1, d.pcB2, d.pcB3, d.pcB4]

private theorem DecodedRow.opNat_lt {col} (d : DecodedRow col) : d.opNat < 16 :=
  boolsToNat_lt [d.opB0, d.opB1, d.opB2, d.opB3]

private theorem DecodedRow.dstNat_lt {col} (d : DecodedRow col) : d.dstNat < 8 :=
  boolsToNat_lt [d.dstB0, d.dstB1, d.dstB2]

private theorem DecodedRow.srcNat_lt {col} (d : DecodedRow col) : d.srcNat < 8 :=
  boolsToNat_lt [d.srcB0, d.srcB1, d.srcB2]

/-- Extract the architectural `G1State` directly from row `t` of the trace. -/
def rowToState (row : Fin 32 → Fp) : G1State where
  regs   := fun k => row ⟨k.val, by omega⟩
  pc     := (row ⟨8, by decide⟩).val
  clk    := (row ⟨9, by decide⟩).val
  halted := (row ⟨10, by decide⟩) == 1

/-- Extract `DecodedRow` from Group A constraints at row `t`. -/
private theorem decode_row_from_grpA (col : Fin 32 → Fp)
    (hA : ∀ c ∈ miniVmGrpA col, c = 0) :
    Nonempty (DecodedRow col) := by
  have hb : ∀ (idx : Nat) (hidx : idx < 15),
      col ⟨11 + idx, by omega⟩ * (col ⟨11 + idx, by omega⟩ - 1) = 0 := by
    intro idx hidx
    apply hA; unfold miniVmGrpA
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, ?_⟩
    rw [colL_getD col (11 + idx) (by omega)]
  have hHalted0 : col ⟨10, by decide⟩ * (col ⟨10, by decide⟩ - 1) = 0 := by
    apply hA; unfold miniVmGrpA
    apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_cons_self ..
  have hIsZero0 : col ⟨31, by decide⟩ * (col ⟨31, by decide⟩ - 1) = 0 := by
    apply hA; unfold miniVmGrpA
    apply List.mem_append_right
    exact List.mem_cons_self ..
  obtain ⟨haltedB, hHalted⟩ := eq_ofBool_of_bool_chk hHalted0
  obtain ⟨pcB0, hPc0⟩ := eq_ofBool_of_bool_chk (hb 0 (by decide))
  obtain ⟨pcB1, hPc1⟩ := eq_ofBool_of_bool_chk (hb 1 (by decide))
  obtain ⟨pcB2, hPc2⟩ := eq_ofBool_of_bool_chk (hb 2 (by decide))
  obtain ⟨pcB3, hPc3⟩ := eq_ofBool_of_bool_chk (hb 3 (by decide))
  obtain ⟨pcB4, hPc4⟩ := eq_ofBool_of_bool_chk (hb 4 (by decide))
  obtain ⟨opB0, hOp0⟩ := eq_ofBool_of_bool_chk (hb 5 (by decide))
  obtain ⟨opB1, hOp1⟩ := eq_ofBool_of_bool_chk (hb 6 (by decide))
  obtain ⟨opB2, hOp2⟩ := eq_ofBool_of_bool_chk (hb 7 (by decide))
  obtain ⟨opB3, hOp3⟩ := eq_ofBool_of_bool_chk (hb 8 (by decide))
  obtain ⟨dstB0, hDst0⟩ := eq_ofBool_of_bool_chk (hb 9 (by decide))
  obtain ⟨dstB1, hDst1⟩ := eq_ofBool_of_bool_chk (hb 10 (by decide))
  obtain ⟨dstB2, hDst2⟩ := eq_ofBool_of_bool_chk (hb 11 (by decide))
  obtain ⟨srcB0, hSrc0⟩ := eq_ofBool_of_bool_chk (hb 12 (by decide))
  obtain ⟨srcB1, hSrc1⟩ := eq_ofBool_of_bool_chk (hb 13 (by decide))
  obtain ⟨srcB2, hSrc2⟩ := eq_ofBool_of_bool_chk (hb 14 (by decide))
  obtain ⟨isZeroB, hIsZero⟩ := eq_ofBool_of_bool_chk hIsZero0
  exact ⟨⟨haltedB, pcB0, pcB1, pcB2, pcB3, pcB4, opB0, opB1, opB2, opB3,
          dstB0, dstB1, dstB2, srcB0, srcB1, srcB2, isZeroB,
          hHalted, hPc0, hPc1, hPc2, hPc3, hPc4, hOp0, hOp1, hOp2, hOp3,
          hDst0, hDst1, hDst2, hSrc0, hSrc1, hSrc2, hIsZero⟩⟩

/-- If `valSrc - 4 * res ∈ {0, 1, 2, 3}` in `Fp` AND `4 * res.val + 3 < P` (equivalently `res.val < (P - 1) / 4`),
    then `res = floor(valSrc / 4)`!
    (Note: `4 * res.val < P` alone is NOT sufficient because `res = Q = (P - 1) / 4` satisfies `4 * Q = P - 1 < P`
    yet wraps around for `d ∈ {1, 2, 3}` — as exhibited in `shr2_wraparound_counterexample`!) -/
theorem shr2_exact_of_no_wrap {valSrc res : Fp}
    (hrem : let d := valSrc - Fp.ofNat 4 * res; d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3)
    (hnowrap : 4 * res.val + 3 < P) :
    res = Fp.ofNat (valSrc.val / 4) := by
  dsimp only at hrem
  have hd_lt : (valSrc - Fp.ofNat 4 * res).val < 4 := by
    rcases hrem with h | h | h | h <;> rw [h] <;> decide
  have hsum : Fp.ofNat 4 * res + (valSrc - Fp.ofNat 4 * res) = valSrc := by
    rw [add_comm, sub_add_cancel]
  have hmul : (Fp.ofNat 4 * res).val = 4 * res.val := by
    simp only [mul_val, ofNat_eq_of_lt (by decide : 4 < P)]
    exact Nat.mod_eq_of_lt (by omega)
  have hltP : 4 * res.val + (valSrc - Fp.ofNat 4 * res).val < P := by omega
  have hnat : 4 * res.val + (valSrc - Fp.ofNat 4 * res).val = valSrc.val := by
    have hv := congrArg Fp.val hsum
    simp only [add_val, hmul, Nat.mod_eq_of_lt hltP] at hv
    exact hv
  ext
  rw [ofNat_eq_of_lt (by have := valSrc.lt; omega)]
  omega

/-- Key single-row decoding & transition extraction from the 62 constraints
    (parameterized by `exactShr2`: `false` = unconditional `G1AirRun`; `true` = full `G1Run` when the
    caller supplies exact floor division on `SHR2` rows). -/
private theorem single_row_sound
    (exactShr2 : Bool)
    (t : Fin 64) (col : Fin 32 → Fp) (next : Fin 11 → Fp)
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp)
    (hrow : ∀ c ∈ minivmAirConstraints t col next
              (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut, c = 0)
    (hshr : exactShr2 = true →
      ∀ hpc : (col ⟨8, by decide⟩).val < 32,
        (prog ⟨(col ⟨8, by decide⟩).val, hpc⟩).op = OP_SHR2 →
        (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD 11 0 = 1 →
        (let d := col ⟨28, by decide⟩ - Fp.ofNat 4 * col ⟨29, by decide⟩; d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) →
        col ⟨29, by decide⟩ = Fp.ofNat ((col ⟨28, by decide⟩).val / 4)) :
    ∃ hpc : (col ⟨8, by decide⟩).val < 32,
      let ins := prog ⟨(col ⟨8, by decide⟩).val, hpc⟩
      -- Boundary facts
      (t.val = 0 → rowToState col = g1InitState stateIn) ∧
      (t.val = 63 → ins.op = OP_HALT ∧ ∀ k : Fin 4, col ⟨k.val, by omega⟩ = stateOut k) ∧
      -- Step fact (for t < 63)
      (t.val < 63 →
        (col ⟨9, by decide⟩).val < 63 →
        ∃ w : Option Fp,
          G1StepRel exactShr2 prog (rowToState col)
            { regs := fun k => next ⟨k.val, by omega⟩,
              pc := (next ⟨8, by decide⟩).val,
              clk := (next ⟨9, by decide⟩).val,
              halted := next ⟨10, by decide⟩ == 1 } w) := by
  let progCtl := fun k : Fin 32 => (prog k).ctlWord
  let progImm := fun k : Fin 32 => (prog k).imm
  have hA := grpA_zero hrow
  have hB := grpB_zero hrow
  have hC := grpC_zero hrow
  have hD := grpD_zero hrow
  have hE := grpE_zero hrow
  obtain ⟨d⟩ := decode_row_from_grpA col hA
  -- Unpack `isPc`, `isOp`, `isDst`, `isSrc` via `expandEqBits_ofBool_getD`
  have hIsPc_eq : expandEqBits ((((List.finRange 32).map col).drop 11).take 5) =
      expandEqBits ([d.pcB0, d.pcB1, d.pcB2, d.pcB3, d.pcB4].map ofBool) := by
    rw [colL_drop_take_5, d.hPc0, d.hPc1, d.hPc2, d.hPc3, d.hPc4]; rfl
  have hIsOp_eq : expandEqBits ((((List.finRange 32).map col).drop 16).take 4) =
      expandEqBits ([d.opB0, d.opB1, d.opB2, d.opB3].map ofBool) := by
    rw [colL_drop_take_4, d.hOp0, d.hOp1, d.hOp2, d.hOp3]; rfl
  have hIsDst_eq : expandEqBits ((((List.finRange 32).map col).drop 20).take 3) =
      expandEqBits ([d.dstB0, d.dstB1, d.dstB2].map ofBool) := by
    rw [colL_drop_take_3_dst, d.hDst0, d.hDst1, d.hDst2]; rfl
  have hIsSrc_eq : expandEqBits ((((List.finRange 32).map col).drop 23).take 3) =
      expandEqBits ([d.srcB0, d.srcB1, d.srcB2].map ofBool) := by
    rw [colL_drop_take_3_src, d.hSrc0, d.hSrc1, d.hSrc2]; rfl
  have hIsPc_getD : ∀ k < 32,
      (expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 =
        if k = d.pcNat then 1 else 0 := fun k hk => by
    rw [hIsPc_eq]; exact expandEqBits_ofBool_getD _ k (by simpa using hk)
  have hIsOp_getD : ∀ k < 16,
      (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD k 0 =
        if k = d.opNat then 1 else 0 := fun k hk => by
    rw [hIsOp_eq]; exact expandEqBits_ofBool_getD _ k (by simpa using hk)
  have hIsDst_getD : ∀ k < 8,
      (expandEqBits ((((List.finRange 32).map col).drop 20).take 3)).getD k 0 =
        if k = d.dstNat then 1 else 0 := fun k hk => by
    rw [hIsDst_eq]; exact expandEqBits_ofBool_getD _ k (by simpa using hk)
  -- Evaluate `progCtlV`, `progImmV`, `muxDst`, `muxSrc`
  have hProgCtlV :
      sumRange 32 (fun k =>
        (expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 *
          if h : k < 32 then Fp.ofNat (progCtl ⟨k, h⟩) else 0) =
      Fp.ofNat (progCtl ⟨d.pcNat, d.pcNat_lt⟩) := by
    rw [sumRange_congr (n := 32) fun k hk => by rw [hIsPc_getD k hk]]
    simpa [d.pcNat_lt] using sumRange_indicator 32 d.pcNat d.pcNat_lt
      (fun k => if h : k < 32 then Fp.ofNat (progCtl ⟨k, h⟩) else 0)
  have hProgImmV :
      sumRange 32 (fun k =>
        (expandEqBits ((((List.finRange 32).map col).drop 11).take 5)).getD k 0 *
          if h : k < 32 then progImm ⟨k, h⟩ else 0) =
      progImm ⟨d.pcNat, d.pcNat_lt⟩ := by
    rw [sumRange_congr (n := 32) fun k hk => by rw [hIsPc_getD k hk]]
    simpa [d.pcNat_lt] using sumRange_indicator 32 d.pcNat d.pcNat_lt
      (fun k => if h : k < 32 then progImm ⟨k, h⟩ else 0)
  have hMuxDst :
      dot (expandEqBits ((((List.finRange 32).map col).drop 20).take 3))
          (((List.finRange 32).map col).take 8) = col ⟨d.dstNat, by have := d.dstNat_lt; omega⟩ := by
    rw [hIsDst_eq]
    have hdot := dot_expandEqBits_ofBool [d.dstB0, d.dstB1, d.dstB2]
      (((List.finRange 32).map col).take 8) (by simp)
    rw [hdot, colL_take_8]
    have h8 : d.dstNat = 0 ∨ d.dstNat = 1 ∨ d.dstNat = 2 ∨ d.dstNat = 3 ∨
              d.dstNat = 4 ∨ d.dstNat = 5 ∨ d.dstNat = 6 ∨ d.dstNat = 7 := by have := d.dstNat_lt; omega
    rcases h8 with h | h | h | h | h | h | h | h <;> (simp only [DecodedRow.dstNat] at h ⊢; simp only [h]; rfl)
  have hMuxSrc :
      dot (expandEqBits ((((List.finRange 32).map col).drop 23).take 3))
          (((List.finRange 32).map col).take 8) = col ⟨d.srcNat, by have := d.srcNat_lt; omega⟩ := by
    rw [hIsSrc_eq]
    have hdot := dot_expandEqBits_ofBool [d.srcB0, d.srcB1, d.srcB2]
      (((List.finRange 32).map col).take 8) (by simp)
    rw [hdot, colL_take_8]
    have h8 : d.srcNat = 0 ∨ d.srcNat = 1 ∨ d.srcNat = 2 ∨ d.srcNat = 3 ∨
              d.srcNat = 4 ∨ d.srcNat = 5 ∨ d.srcNat = 6 ∨ d.srcNat = 7 := by have := d.srcNat_lt; omega
    rcases h8 with h | h | h | h | h | h | h | h <;> (simp only [DecodedRow.srcNat] at h ⊢; simp only [h]; rfl)
  -- Extract Group B constraints
  let grpB_list : List Fp :=
    [ (col ⟨19, by decide⟩ * col ⟨18, by decide⟩) * col ⟨16, by decide⟩,
      (col ⟨19, by decide⟩ * col ⟨18, by decide⟩) * col ⟨17, by decide⟩,
      col ⟨8, by decide⟩ - (col ⟨11, by decide⟩ + col ⟨12, by decide⟩ * Fp.ofNat 2 +
        col ⟨13, by decide⟩ * Fp.ofNat 4 + col ⟨14, by decide⟩ * Fp.ofNat 8 +
        col ⟨15, by decide⟩ * Fp.ofNat 16),
      ((col ⟨16, by decide⟩ + col ⟨17, by decide⟩ * Fp.ofNat 2) +
        (col ⟨18, by decide⟩ * Fp.ofNat 4 + col ⟨19, by decide⟩ * Fp.ofNat 8)) +
        (((col ⟨20, by decide⟩ + col ⟨21, by decide⟩ * Fp.ofNat 2) + col ⟨22, by decide⟩ * Fp.ofNat 4) * Fp.ofNat 16 +
         ((col ⟨23, by decide⟩ + col ⟨24, by decide⟩ * Fp.ofNat 2) + col ⟨25, by decide⟩ * Fp.ofNat 4) * Fp.ofNat 128) -
        Fp.ofNat (progCtl ⟨d.pcNat, d.pcNat_lt⟩),
      col ⟨26, by decide⟩ - progImm ⟨d.pcNat, d.pcNat_lt⟩,
      col ⟨27, by decide⟩ - col ⟨d.dstNat, by have := d.dstNat_lt; omega⟩,
      col ⟨28, by decide⟩ - col ⟨d.srcNat, by have := d.srcNat_lt; omega⟩ ]
  have hGrpB : ∀ x ∈ grpB_list, x = 0 := by
    intro x hx
    have hBeq : miniVmGrpB col (fun k => (prog k).ctlWord) (fun k => (prog k).imm) = grpB_list := by
      unfold miniVmGrpB grpB_list; dsimp only
      rw [hProgCtlV, hProgImmV, hMuxDst, hMuxSrc]
    exact hB x (hBeq.symm ▸ hx)
  have hB0 : (col ⟨19, by decide⟩ * col ⟨18, by decide⟩) * col ⟨16, by decide⟩ = 0 :=
    hGrpB _ (List.mem_cons_self ..)
  have hB1 : (col ⟨19, by decide⟩ * col ⟨18, by decide⟩) * col ⟨17, by decide⟩ = 0 :=
    hGrpB _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hB2 : col ⟨8, by decide⟩ = Fp.ofNat d.pcNat := by
    have h := sub_eq_zero.mp (hGrpB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    rw [d.hPc0, d.hPc1, d.hPc2, d.hPc3, d.hPc4, ofBool_bits5_val] at h
    exact h
  have hOpLe12 : d.opNat ≤ 12 := by
    rw [d.hOp0, d.hOp2, d.hOp3] at hB0
    rw [d.hOp1, d.hOp2, d.hOp3] at hB1
    exact op_le_12_of_forbidden d.opB0 d.opB1 d.opB2 d.opB3 hB0 hB1
  have hPcVal : (col ⟨8, by decide⟩).val = d.pcNat := by
    have hltP : d.pcNat < P := by
      have := d.pcNat_lt
      have hP : P = 18446744069414584321 := rfl
      omega
    rw [hB2, ofNat_eq_of_lt hltP]
  have hPcLt : (col ⟨8, by decide⟩).val < 32 := by rw [hPcVal]; exact d.pcNat_lt
  have hCtlEq : d.opNat + 16 * d.dstNat + 128 * d.srcNat = (prog ⟨d.pcNat, d.pcNat_lt⟩).ctlWord := by
    have h := sub_eq_zero.mp (hGrpB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rw [d.hOp0, d.hOp1, d.hOp2, d.hOp3, d.hDst0, d.hDst1, d.hDst2, d.hSrc0, d.hSrc1, d.hSrc2,
        ofBool_bits4_val, ofBool_bits3_val, ofBool_bits3_val] at h
    have hcombine : Fp.ofNat d.opNat + (Fp.ofNat d.dstNat * Fp.ofNat 16 + Fp.ofNat d.srcNat * Fp.ofNat 128) =
        Fp.ofNat (d.opNat + 16 * d.dstNat + 128 * d.srcNat) := by
      rw [← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add, Nat.mul_comm d.dstNat 16,
          Nat.mul_comm d.srcNat 128, Nat.add_assoc]
    change Fp.ofNat d.opNat + (Fp.ofNat d.dstNat * Fp.ofNat 16 + Fp.ofNat d.srcNat * Fp.ofNat 128) = _ at h
    rw [hcombine] at h
    have hlt1 : d.opNat + 16 * d.dstNat + 128 * d.srcNat < P := by
      have := d.dstNat_lt; have := d.srcNat_lt
      have hP : P = 18446744069414584321 := rfl
      omega
    have hlt2 : (prog ⟨d.pcNat, d.pcNat_lt⟩).ctlWord < P :=
      ctlWord_lt_P _ (hprog ⟨d.pcNat, d.pcNat_lt⟩)
    have hv := congrArg Fp.val h
    simp only [ofNat_eq_of_lt hlt1, ofNat_eq_of_lt hlt2, progCtl] at hv
    exact hv
  have hInsValid := hprog ⟨d.pcNat, d.pcNat_lt⟩
  have hDec := decodeCtlWord_ctlWord (prog ⟨d.pcNat, d.pcNat_lt⟩) hInsValid
  have hOpEq : (prog ⟨d.pcNat, d.pcNat_lt⟩).op = d.opNat := by
    have h1 := congrArg Prod.fst hDec
    rw [← hCtlEq] at h1
    simp only [decodeCtlWord] at h1
    have := d.dstNat_lt; have := d.srcNat_lt; omega
  have hDstEq : (prog ⟨d.pcNat, d.pcNat_lt⟩).dst = d.dstNat := by
    have h1 := congrArg (fun p => p.2.1) hDec
    rw [← hCtlEq] at h1
    simp only [decodeCtlWord] at h1
    have := d.dstNat_lt; have := d.srcNat_lt; omega
  have hSrcEq : (prog ⟨d.pcNat, d.pcNat_lt⟩).src = d.srcNat := by
    have h1 := congrArg (fun p => p.2.2) hDec
    rw [← hCtlEq] at h1
    simp only [decodeCtlWord] at h1
    have := d.dstNat_lt; have := d.srcNat_lt; omega
  have hImmEq : col ⟨26, by decide⟩ = (prog ⟨d.pcNat, d.pcNat_lt⟩).imm :=
    sub_eq_zero.mp (hGrpB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  have hValDstEq : col ⟨27, by decide⟩ = col ⟨d.dstNat, by have := d.dstNat_lt; omega⟩ :=
    sub_eq_zero.mp (hGrpB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
  have hValSrcEq : col ⟨28, by decide⟩ = col ⟨d.srcNat, by have := d.srcNat_lt; omega⟩ :=
    sub_eq_zero.mp (hGrpB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  -- Rewrite index `⟨(col ⟨8, _⟩).val, hPcLt⟩ = ⟨d.pcNat, d.pcNat_lt⟩`
  have hFinPc : (⟨(col ⟨8, by decide⟩).val, hPcLt⟩ : Fin 32) = ⟨d.pcNat, d.pcNat_lt⟩ := Fin.ext hPcVal
  -- Extract Group C constraints directly from `miniVmGrpC`
  have hGrpC_halted : col ⟨10, by decide⟩ * (1 - (if 0 = d.opNat then 1 else 0)) = 0 := by
    have h : col ⟨10, by decide⟩ * (1 - (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD 0 0) = 0 := by
      apply hC; unfold miniVmGrpC; exact List.mem_cons_self ..
    simpa only [hIsOp_getD 0 (by decide)] using h
  have hGrpC_alu :
      ((if 0 = d.opNat then (1 : Fp) else 0) + (if 8 = d.opNat then 1 else 0) + (if 10 = d.opNat then 1 else 0)) *
        (col ⟨29, by decide⟩ - col ⟨27, by decide⟩) +
      (if 1 = d.opNat then 1 else 0) * ((col ⟨29, by decide⟩ - col ⟨27, by decide⟩) - col ⟨28, by decide⟩) +
      (if 2 = d.opNat then 1 else 0) * ((col ⟨29, by decide⟩ - col ⟨27, by decide⟩) + col ⟨28, by decide⟩) +
      (if 3 = d.opNat then 1 else 0) * (col ⟨29, by decide⟩ - col ⟨27, by decide⟩ * col ⟨28, by decide⟩) +
      (if 4 = d.opNat then 1 else 0) * ((col ⟨29, by decide⟩ - col ⟨27, by decide⟩) - col ⟨26, by decide⟩) +
      (if 5 = d.opNat then 1 else 0) * (col ⟨29, by decide⟩ - col ⟨28, by decide⟩) +
      (if 6 = d.opNat then 1 else 0) * (col ⟨29, by decide⟩ - col ⟨26, by decide⟩) +
      (if 7 = d.opNat then 1 else 0) * (col ⟨29, by decide⟩ - col ⟨31, by decide⟩) +
      (if 12 = d.opNat then 1 else 0) * ((col ⟨29, by decide⟩ - (col ⟨30, by decide⟩ * col ⟨30, by decide⟩) *
        (col ⟨27, by decide⟩ + col ⟨28, by decide⟩ + col ⟨26, by decide⟩)) - col ⟨27, by decide⟩) = 0 := by
    have h := hC _ (by unfold miniVmGrpC; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simpa only [hIsOp_getD 0 (by decide), hIsOp_getD 1 (by decide), hIsOp_getD 2 (by decide),
                hIsOp_getD 3 (by decide), hIsOp_getD 4 (by decide), hIsOp_getD 5 (by decide),
                hIsOp_getD 6 (by decide), hIsOp_getD 7 (by decide), hIsOp_getD 8 (by decide),
                hIsOp_getD 10 (by decide), hIsOp_getD 12 (by decide)] using h
  have hGrpC_z1 :
      (((if 7 = d.opNat then (1 : Fp) else 0) + (if 8 = d.opNat then 1 else 0)) * col ⟨28, by decide⟩) * col ⟨31, by decide⟩ = 0 := by
    have h := hC _ (by unfold miniVmGrpC; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simpa only [hIsOp_getD 7 (by decide), hIsOp_getD 8 (by decide)] using h
  have hGrpC_z2 :
      ((if 7 = d.opNat then (1 : Fp) else 0) + (if 8 = d.opNat then 1 else 0)) *
        (col ⟨28, by decide⟩ * col ⟨30, by decide⟩ - (1 - col ⟨31, by decide⟩)) = 0 := by
    have h := hC _ (by unfold miniVmGrpC; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    simpa only [hIsOp_getD 7 (by decide), hIsOp_getD 8 (by decide)] using h
  have hGrpC_assertZ : (if 10 = d.opNat then (1 : Fp) else 0) * col ⟨28, by decide⟩ = 0 := by
    have h := hC _ (by
      unfold miniVmGrpC
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    simpa only [hIsOp_getD 10 (by decide)] using h
  have hGrpC_shr1 :
      (if 11 = d.opNat then (1 : Fp) else 0) *
        (col ⟨30, by decide⟩ - (col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4) *
          ((col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4) - 1)) = 0 := by
    have h := hC _ (by
      unfold miniVmGrpC
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
    simpa only [hIsOp_getD 11 (by decide)] using h
  have hGrpC_shr2 :
      (((if 11 = d.opNat then (1 : Fp) else 0) * col ⟨30, by decide⟩) *
        ((col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4) - Fp.ofNat 2)) *
        ((col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4) - Fp.ofNat 3) = 0 := by
    have h := hC _ (by
      unfold miniVmGrpC
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
    simpa only [hIsOp_getD 11 (by decide)] using h
  have hGrpC_mix :
      (if 12 = d.opNat then (1 : Fp) else 0) *
        (col ⟨30, by decide⟩ - ((col ⟨27, by decide⟩ + col ⟨28, by decide⟩ + col ⟨26, by decide⟩) *
          (col ⟨27, by decide⟩ + col ⟨28, by decide⟩ + col ⟨26, by decide⟩)) *
          (col ⟨27, by decide⟩ + col ⟨28, by decide⟩ + col ⟨26, by decide⟩)) = 0 := by
    have h := hC _ (by
      unfold miniVmGrpC
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
    simpa only [hIsOp_getD 12 (by decide)] using h
  -- Extract Group E boundary constraints
  have hFirst_eval := isFirst_eval t
  have hLast_eval := isLast_eval t
  refine ⟨hPcLt, ?_, ?_, ?_⟩
  · -- `t.val = 0 → rowToState col = g1InitState stateIn`
    intro ht0
    have hF1 : (List.range 6).foldl (fun acc i => acc * (1 - ((natToBools 6 t.val).map ofBool).getD i 0)) 1 = 1 := by
      rw [hFirst_eval, if_pos ht0]
    have hE_in : ∀ k : Fin 4, col ⟨k.val, by omega⟩ = stateIn k := by
      intro k
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)
      rw [hF1, one_mul] at h; exact sub_eq_zero.mp h
    have hE_hi : ∀ k : Fin 4, col ⟨4 + k.val, by omega⟩ = 0 := by
      intro k
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)
      rwa [hF1, one_mul] at h
    have hE_pc : col ⟨8, by decide⟩ = 0 := by
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_cons_self ..)
      rwa [hF1, one_mul] at h
    have hE_clk : col ⟨9, by decide⟩ = 0 := by
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rwa [hF1, one_mul] at h
    have hE_halted : col ⟨10, by decide⟩ = 0 := by
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rwa [hF1, one_mul] at h
    unfold rowToState g1InitState
    congr 1
    · funext k
      by_cases hk : k.val < 4
      · simp only [hk, dite_true]; exact hE_in ⟨k.val, hk⟩
      · simp only [hk, dite_false]
        have hklt : k.val < 8 := k.isLt
        have hidx : (⟨k.val, by omega⟩ : Fin 32) = ⟨4 + (k.val - 4), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hidx]; exact hE_hi ⟨k.val - 4, by omega⟩
    · rw [hE_pc]; rfl
    · rw [hE_clk]; rfl
    · rw [hE_halted]; decide
  · -- `t.val = 63 → ins.op = OP_HALT ∧ r0..r3 = stateOut`
    intro ht63
    have hL1 : (List.range 6).foldl (fun acc i => acc * ((natToBools 6 t.val).map ofBool).getD i 0) 1 = 1 := by
      rw [hLast_eval, if_pos ht63]
    have hLastHalt : (1 : Fp) * (1 - (if 0 = d.opNat then 1 else 0)) = 0 := by
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_right; exact List.mem_cons_self ..)
      rwa [hL1, hIsOp_getD 0 (by decide)] at h
    rw [one_mul, sub_eq_zero] at hLastHalt
    have hOp0 : d.opNat = 0 := by
      by_cases h0 : 0 = d.opNat
      · exact h0.symm
      · rw [if_neg h0] at hLastHalt; exact absurd hLastHalt one_ne_zero
    constructor
    · rw [hFinPc, hOpEq, hOp0]; rfl
    · intro k
      have h := hE _ (by
        unfold miniVmGrpE
        apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)
      rw [hL1, one_mul] at h; exact sub_eq_zero.mp h
  · -- `t.val < 63 → G1StepRel exactShr2 ...`
    intro ht63 hclkLt
    have hNL1 : 1 - (List.range 6).foldl (fun acc i => acc * ((natToBools 6 t.val).map ofBool).getD i 0) 1 = 1 := by
      rw [hLast_eval, if_neg (by omega), sub_zero]
    -- Group D register, pc, clk, halted next-row equalities
    have hD_reg : ∀ k : Fin 8,
        next ⟨k.val, by omega⟩ = col ⟨k.val, by omega⟩ + (if k.val = d.dstNat then 1 else 0) * (col ⟨29, by decide⟩ - col ⟨k.val, by omega⟩) := by
      intro k
      have h := hD _ (by
        unfold miniVmGrpD
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)
      dsimp only at h
      rw [hNL1, one_mul, hIsDst_getD k.val k.isLt] at h
      exact sub_eq_zero.mp h
    have hD_pc : next ⟨8, by decide⟩ =
        ((col ⟨8, by decide⟩ + 1) - (if 0 = d.opNat then 1 else 0)) +
        ((if 8 = d.opNat then 1 else 0) * (1 - col ⟨31, by decide⟩)) * (col ⟨26, by decide⟩ - (col ⟨8, by decide⟩ + 1)) := by
      have h := hD _ (by
        unfold miniVmGrpD
        apply List.mem_append_right; exact List.mem_cons_self ..)
      rw [hNL1, one_mul, hIsOp_getD 0 (by decide), hIsOp_getD 8 (by decide)] at h
      exact sub_eq_zero.mp h
    have hD_clk : next ⟨9, by decide⟩ = col ⟨9, by decide⟩ + 1 := by
      have h := hD _ (by
        unfold miniVmGrpD
        apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rw [hNL1, one_mul] at h; exact sub_eq_zero.mp h
    have hD_halted : next ⟨10, by decide⟩ = if 0 = d.opNat then 1 else 0 := by
      have h := hD _ (by
        unfold miniVmGrpD
        apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rw [hNL1, one_mul, hIsOp_getD 0 (by decide)] at h; exact sub_eq_zero.mp h
    -- Zero-check characterization when `op ∈ {7, 8}`
    have hIsZeroSpec : (d.opNat = 7 ∨ d.opNat = 8) →
        col ⟨31, by decide⟩ = if col ⟨28, by decide⟩ = 0 then 1 else 0 := by
      intro hop78
      have hzop1 : (if 7 = d.opNat then (1 : Fp) else 0) + (if 8 = d.opNat then 1 else 0) = 1 := by
        rcases hop78 with h7 | h8
        · rw [h7]; simp [add_zero]
        · rw [h8]; simp [zero_add]
      rw [hzop1, one_mul] at hGrpC_z1 hGrpC_z2
      by_cases hvs : col ⟨28, by decide⟩ = 0
      · rw [if_pos hvs]
        rw [hvs, zero_mul] at hGrpC_z2
        have h1 : (1 : Fp) - col ⟨31, by decide⟩ = 0 := by
          have := sub_eq_zero.mp hGrpC_z2
          exact this.symm
        exact (sub_eq_zero.mp h1).symm
      · rw [if_neg hvs]
        rcases mul_eq_zero.mp hGrpC_z1 with h0 | hz0
        · exact absurd h0 hvs
        · exact hz0
    -- Witness for `WIT` (`op = 9`) vs `none`
    refine ⟨if d.opNat = 9 then some (col ⟨29, by decide⟩) else none, ?_⟩
    refine ⟨hPcLt, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rowToState]; rw [hFinPc]; exact hInsValid
    · intro hhalt
      have h1 : col ⟨10, by decide⟩ = 1 := by
        simp only [rowToState] at hhalt
        exact beq_iff_eq.mp hhalt
      rw [h1, one_mul, sub_eq_zero] at hGrpC_halted
      by_cases h0 : 0 = d.opNat
      · simp only [rowToState]; rw [hFinPc, hOpEq, ← h0]; rfl
      · rw [if_neg h0] at hGrpC_halted; exact absurd hGrpC_halted one_ne_zero
    · simp only [rowToState]; rw [hFinPc, hDstEq]; exact d.dstNat_lt
    · simp only [rowToState]; rw [hFinPc, hSrcEq]; exact d.srcNat_lt
    · refine ⟨col ⟨29, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
      · -- ALU + witness semantics across all 13 valid opcodes `0..12`
        have hInsEq : prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩ = prog ⟨d.pcNat, d.pcNat_lt⟩ := congrArg prog hFinPc
        have hOp' : (prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩).op = d.opNat := by rw [hInsEq, hOpEq]
        have hDst' : (prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩).dst = d.dstNat := by rw [hInsEq, hDstEq]
        have hSrc' : (prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩).src = d.srcNat := by rw [hInsEq, hSrcEq]
        have hImm' : (prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩).imm = col ⟨26, by decide⟩ := by rw [hInsEq, ← hImmEq]
        have hDstCol : (rowToState col).regs ⟨(prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩).dst, by rw [hDst']; exact d.dstNat_lt⟩ =
            col ⟨27, by decide⟩ := by
          unfold rowToState; dsimp only; rw [hValDstEq]; congr 1; exact Fin.ext hDst'
        have hSrcCol : (rowToState col).regs ⟨(prog ⟨(col ⟨8, by decide⟩).val, hPcLt⟩).src, by rw [hSrc']; exact d.srcNat_lt⟩ =
            col ⟨28, by decide⟩ := by
          unfold rowToState; dsimp only; rw [hValSrcEq]; congr 1; exact Fin.ext hSrc'
        dsimp only
        have hPcRow : (rowToState col).pc = (col ⟨8, by decide⟩).val := rfl
        simp only [hPcRow]
        simp only [hOp', hImm', hDstCol, hSrcCol]
        have h13 : d.opNat = 0 ∨ d.opNat = 1 ∨ d.opNat = 2 ∨ d.opNat = 3 ∨ d.opNat = 4 ∨
                   d.opNat = 5 ∨ d.opNat = 6 ∨ d.opNat = 7 ∨ d.opNat = 8 ∨ d.opNat = 9 ∨
                   d.opNat = 10 ∨ d.opNat = 11 ∨ d.opNat = 12 := by omega
        rcases h13 with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          simp only [h] at hGrpC_alu hGrpC_assertZ hGrpC_shr1 hGrpC_shr2 hGrpC_mix ⊢
        · -- 0: HALT
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          exact ⟨sub_eq_zero.mp hGrpC_alu, trivial⟩
        · -- 1: ADD
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          have h1 := sub_eq_zero.mp hGrpC_alu
          have h2 : col ⟨29, by decide⟩ = col ⟨27, by decide⟩ + col ⟨28, by decide⟩ := by
            have := congrArg (· + col ⟨27, by decide⟩) h1
            dsimp only at this
            rw [sub_add_cancel, add_comm] at this; exact this
          exact ⟨h2, trivial⟩
        · -- 2: SUB
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          have h1 : col ⟨29, by decide⟩ - col ⟨27, by decide⟩ + col ⟨28, by decide⟩ = 0 := hGrpC_alu
          have h2 : col ⟨29, by decide⟩ = col ⟨27, by decide⟩ - col ⟨28, by decide⟩ := by
            have h3 := congrArg (· - col ⟨28, by decide⟩) h1
            dsimp only at h3
            rw [add_sub_cancel] at h3
            have h4 := congrArg (· + col ⟨27, by decide⟩) h3
            dsimp only at h4
            rw [sub_add_cancel, sub_add_eq_add_sub, zero_add] at h4
            exact h4
          exact ⟨h2, trivial⟩
        · -- 3: MUL
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          exact ⟨sub_eq_zero.mp hGrpC_alu, trivial⟩
        · -- 4: ADDI
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          have h1 := sub_eq_zero.mp hGrpC_alu
          have h2 := congrArg (· + col ⟨27, by decide⟩) h1
          dsimp only at h2
          rw [sub_add_cancel, add_comm] at h2
          exact ⟨h2, trivial⟩
        · -- 5: MOV
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          exact ⟨sub_eq_zero.mp hGrpC_alu, trivial⟩
        · -- 6: MOVI
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          exact ⟨sub_eq_zero.mp hGrpC_alu, trivial⟩
        · -- 7: EQZ
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          exact ⟨(sub_eq_zero.mp hGrpC_alu).trans (hIsZeroSpec (Or.inl h)), trivial⟩
        · -- 8: JNZ
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu ⊢
          exact ⟨sub_eq_zero.mp hGrpC_alu, trivial⟩
        · -- 9: WIT
          simp
        · -- 10: ASSERT_Z
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu hGrpC_assertZ ⊢
          exact ⟨sub_eq_zero.mp hGrpC_alu, hGrpC_assertZ, trivial⟩
        · -- 11: SHR2
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_shr1 hGrpC_shr2 ⊢
          have haux := sub_eq_zero.mp hGrpC_shr1
          rw [haux] at hGrpC_shr2
          have hrem := (shr2_rem_constraint_iff (col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4)).mp hGrpC_shr2
          rw [mul_comm (col ⟨29, by decide⟩) (Fp.ofNat 4)] at hrem
          cases exactShr2 with
          | false => exact ⟨hrem, trivial⟩
          | true =>
            exact ⟨hshr rfl hPcLt (by rw [hFinPc, hOpEq, h]; rfl)
              (by rw [hIsOp_getD 11 (by decide), h]; rfl) hrem, trivial⟩
        · -- 12: MIX
          simp only [ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hGrpC_alu hGrpC_mix ⊢
          have haux := sub_eq_zero.mp hGrpC_mix
          have h1 := sub_eq_zero.mp hGrpC_alu
          have h2 : col ⟨29, by decide⟩ =
              (col ⟨30, by decide⟩ * col ⟨30, by decide⟩) *
                (col ⟨27, by decide⟩ + col ⟨28, by decide⟩ + col ⟨26, by decide⟩) + col ⟨27, by decide⟩ := by
            have := congrArg (· + ((col ⟨30, by decide⟩ * col ⟨30, by decide⟩) *
                (col ⟨27, by decide⟩ + col ⟨28, by decide⟩ + col ⟨26, by decide⟩))) h1
            dsimp only at this
            rw [sub_add_cancel, add_comm] at this; exact this
          rw [h2, haux]
          exact ⟨rfl, trivial⟩
      · -- Next registers
        funext k
        simp only [updateReg, rowToState, hFinPc, hDstEq]
        rw [hD_reg k]
        by_cases hk : k.val = d.dstNat
        · rw [if_pos hk, if_pos hk, one_mul, add_comm, sub_add_cancel]
        · rw [if_neg hk, if_neg hk, zero_mul, add_zero]
      · -- Next pc
        simp only [hFinPc, hOpEq, hSrcEq, rowToState, OP_HALT, OP_JNZ]
        rw [← hImmEq, ← hValSrcEq, hD_pc]
        by_cases hop0 : d.opNat = 0
        · have h0 : 0 = d.opNat := hop0.symm
          have h8 : 8 ≠ d.opNat := by omega
          rw [if_pos h0, if_neg h8, if_pos hop0, zero_mul, zero_mul, add_zero, add_sub_cancel]
        · have h0 : 0 ≠ d.opNat := fun h => hop0 h.symm
          rw [if_neg h0, sub_zero, if_neg hop0]
          by_cases hop8 : d.opNat = 8
          · have h8 : 8 = d.opNat := hop8.symm
            rw [if_pos h8, one_mul, hIsZeroSpec (Or.inr hop8)]
            by_cases hvs : col ⟨28, by decide⟩ = 0
            · rw [if_pos hvs, sub_self, zero_mul, add_zero, if_neg (fun ⟨_, h⟩ => h hvs)]
              have hlt33 : (col ⟨8, by decide⟩).val + 1 < P := by
                have hP : P = 18446744069414584321 := rfl; omega
              simp only [add_val, one_val, Nat.mod_eq_of_lt hlt33]
            · rw [if_neg hvs, sub_zero, one_mul, add_comm, sub_add_cancel, if_pos ⟨hop8, hvs⟩]
          · have h8 : 8 ≠ d.opNat := fun h => hop8 h.symm
            rw [if_neg h8, zero_mul, zero_mul, add_zero, if_neg (fun ⟨h, _⟩ => hop8 h)]
            have hlt33 : (col ⟨8, by decide⟩).val + 1 < P := by
              have hP : P = 18446744069414584321 := rfl; omega
            simp only [add_val, one_val, Nat.mod_eq_of_lt hlt33]
      · -- Next clk
        simp only [rowToState, hD_clk, add_val, one_val]
        have hlt : (col ⟨9, by decide⟩).val + 1 < P := by
          have hP : P = 18446744069414584321 := rfl; omega
        exact Nat.mod_eq_of_lt hlt
      · -- Next halted
        simp only [rowToState]
        rw [hFinPc]
        simp only [hOpEq, OP_HALT, hD_halted]
        by_cases h0 : d.opNat = 0
        · rw [if_pos h0.symm, h0]; decide
        · rw [if_neg (fun h => h0 h.symm), show (d.opNat == 0) = false from beq_false_of_ne h0]; decide

/-- **Unconditional Layer 3 Soundness Theorem for `minivm-v2` (`AIR ⇒ G1AirRun`):**
    Any 64×32 Goldilocks trace satisfying all 62 `minivm-v2` `EVAL_AIR` constraints for a canonical
    `G1` program `prog` and public boundaries `(stateIn, stateOut)` induces a valid 64-cycle
    `G1AirRun` execution (exact `SPEC.md` §3 on 12/13 opcodes, field congruence `(valSrc - 4*res) ∈ {0,1,2,3}`
    on `SHR2`). -/
theorem air_satisfies_implies_g1_air_run
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp)
    (tr : Fin 64 → Fin 32 → Fp)
    (hsat : MiniVmAirSatisfied tr (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut) :
    ∃ wits : List Fp, G1AirRun prog stateIn stateOut wits := by
  have hsingle := fun t : Fin 64 =>
    single_row_sound false t (tr t) (nextRow tr t) prog hprog stateIn stateOut (hsat t) (fun h => absurd h (by decide))
  have hclk : ∀ t : Fin 64, (tr t ⟨9, by decide⟩).val = t.val := by
    intro ⟨t, ht⟩
    induction t with
    | zero =>
      obtain ⟨_, h0, _, _⟩ := hsingle ⟨0, by decide⟩
      exact congrArg G1State.clk (h0 rfl)
    | succ t ih =>
      have ht63 : t < 63 := by omega
      have hprev : (tr ⟨t, by omega⟩ ⟨9, by decide⟩).val = t := ih (by omega)
      obtain ⟨_, _, _, hstep⟩ := hsingle ⟨t, by omega⟩
      obtain ⟨w, hw⟩ := hstep ht63 (by rw [hprev]; exact ht63)
      rcases hw with ⟨_, _, _, _, _, _, _, _, _, hclk', _⟩
      simp only [nextRow, show (t + 1) % 64 = t + 1 by omega, rowToState] at hclk'
      rw [hclk', hprev]
  have hstepAll : ∀ t : Fin 63,
      ∃ w : Option Fp,
        G1StepRel false prog (rowToState (tr ⟨t.val, by omega⟩))
          (rowToState (tr ⟨t.val + 1, by omega⟩)) w := by
    intro t
    obtain ⟨_, _, _, hstep⟩ := hsingle ⟨t.val, by omega⟩
    have hclk_t : (tr ⟨t.val, by omega⟩ ⟨9, by decide⟩).val < 63 := by
      rw [hclk ⟨t.val, by omega⟩]; exact t.isLt
    obtain ⟨w, hw⟩ := hstep t.isLt hclk_t
    refine ⟨w, ?_⟩
    have hmod : (t.val + 1) % 64 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hnxtEq :
        ({ regs := fun k => nextRow tr ⟨t.val, by omega⟩ ⟨k.val, by omega⟩,
           pc := (nextRow tr ⟨t.val, by omega⟩ ⟨8, by decide⟩).val,
           clk := (nextRow tr ⟨t.val, by omega⟩ ⟨9, by decide⟩).val,
           halted := nextRow tr ⟨t.val, by omega⟩ ⟨10, by decide⟩ == 1 } : G1State) =
        rowToState (tr ⟨t.val + 1, by omega⟩) := by
      simp only [nextRow, rowToState, hmod]
    rwa [hnxtEq] at hw
  let stepWit : Fin 63 → Option Fp := fun t => Classical.choose (hstepAll t)
  refine ⟨(List.finRange 63).filterMap stepWit, fun t => rowToState (tr t), stepWit, ?_, ?_, ?_, ?_, rfl⟩
  · obtain ⟨_, h0, _, _⟩ := hsingle ⟨0, by decide⟩; exact h0 rfl
  · intro t; exact Classical.choose_spec (hstepAll t)
  · obtain ⟨hpc, _, h63, _⟩ := hsingle ⟨63, by decide⟩; exact ⟨hpc, hprog _, (h63 rfl).1⟩
  · obtain ⟨_, _, h63, _⟩ := hsingle ⟨63, by decide⟩; exact (h63 rfl).2

/-- **No-wraparound predicate on `SHR2` rows:** on every cycle executing `SHR2`,
    `4 * res.val + 3 < P` (equivalently `res.val < (P - 1) / 4 = 4611686017353646080`). -/
def NoShr2Wraparound (prog : G1Prog) (tr : Fin 64 → Fin 32 → Fp) : Prop :=
  ∀ t : Fin 63, ∀ hpc : (tr ⟨t.val, by omega⟩ ⟨8, by decide⟩).val < 32,
    (prog ⟨(tr ⟨t.val, by omega⟩ ⟨8, by decide⟩).val, hpc⟩).op = OP_SHR2 →
    4 * (tr ⟨t.val, by omega⟩ ⟨29, by decide⟩).val + 3 < P

/-- Exact floor division on every `SHR2` row, given the selector and the field congruence that the 62
    constraints enforce there. -/
def Shr2RowsExact (prog : G1Prog) (tr : Fin 64 → Fin 32 → Fp) : Prop :=
  ∀ t : Fin 63, ∀ hpc : (tr ⟨t.val, by omega⟩ ⟨8, by decide⟩).val < 32,
    (prog ⟨(tr ⟨t.val, by omega⟩ ⟨8, by decide⟩).val, hpc⟩).op = OP_SHR2 →
    (expandEqBits ((((List.finRange 32).map (tr ⟨t.val, by omega⟩)).drop 16).take 4)).getD 11 0 = 1 →
    (let d := tr ⟨t.val, by omega⟩ ⟨28, by decide⟩ - Fp.ofNat 4 * tr ⟨t.val, by omega⟩ ⟨29, by decide⟩
     d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) →
    tr ⟨t.val, by omega⟩ ⟨29, by decide⟩ = Fp.ofNat ((tr ⟨t.val, by omega⟩ ⟨28, by decide⟩).val / 4)

/-- **`AIR ⇒ G1Run` when every `SHR2` row is exact.** -/
theorem air_satisfies_implies_g1_valid_of_exact
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp)
    (tr : Fin 64 → Fin 32 → Fp)
    (hsat : MiniVmAirSatisfied tr (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut)
    (hexact : Shr2RowsExact prog tr) :
    ∃ wits : List Fp, G1Run prog stateIn stateOut wits := by
  have hsingle0 := fun t : Fin 64 =>
    single_row_sound false t (tr t) (nextRow tr t) prog hprog stateIn stateOut (hsat t) (fun h => absurd h (by decide))
  have hsingleT := fun t : Fin 63 =>
    single_row_sound true ⟨t.val, by omega⟩ (tr ⟨t.val, by omega⟩) (nextRow tr ⟨t.val, by omega⟩)
      prog hprog stateIn stateOut (hsat ⟨t.val, by omega⟩) (fun _ hpc hop hsel hrem => hexact t hpc hop hsel hrem)
  have hclk : ∀ t : Fin 64, (tr t ⟨9, by decide⟩).val = t.val := by
    intro ⟨t, ht⟩
    induction t with
    | zero =>
      obtain ⟨_, h0, _, _⟩ := hsingle0 ⟨0, by decide⟩
      exact congrArg G1State.clk (h0 rfl)
    | succ t ih =>
      have ht63 : t < 63 := by omega
      have hprev : (tr ⟨t, by omega⟩ ⟨9, by decide⟩).val = t := ih (by omega)
      obtain ⟨_, _, _, hstep⟩ := hsingle0 ⟨t, by omega⟩
      obtain ⟨w, hw⟩ := hstep ht63 (by rw [hprev]; exact ht63)
      rcases hw with ⟨_, _, _, _, _, _, _, _, _, hclk', _⟩
      simp only [nextRow, show (t + 1) % 64 = t + 1 by omega, rowToState] at hclk'
      rw [hclk', hprev]
  have hstepAll : ∀ t : Fin 63,
      ∃ w : Option Fp,
        G1StepRel true prog (rowToState (tr ⟨t.val, by omega⟩))
          (rowToState (tr ⟨t.val + 1, by omega⟩)) w := by
    intro t
    obtain ⟨_, _, _, hstep⟩ := hsingleT t
    obtain ⟨w, hw⟩ := hstep t.isLt (by rw [hclk ⟨t.val, by omega⟩]; exact t.isLt)
    refine ⟨w, ?_⟩
    have hmod : (t.val + 1) % 64 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hnxtEq :
        ({ regs := fun k => nextRow tr ⟨t.val, by omega⟩ ⟨k.val, by omega⟩,
           pc := (nextRow tr ⟨t.val, by omega⟩ ⟨8, by decide⟩).val,
           clk := (nextRow tr ⟨t.val, by omega⟩ ⟨9, by decide⟩).val,
           halted := nextRow tr ⟨t.val, by omega⟩ ⟨10, by decide⟩ == 1 } : G1State) =
        rowToState (tr ⟨t.val + 1, by omega⟩) := by
      simp only [nextRow, rowToState, hmod]
    rwa [hnxtEq] at hw
  let stepWit : Fin 63 → Option Fp := fun t => Classical.choose (hstepAll t)
  refine ⟨(List.finRange 63).filterMap stepWit, fun t => rowToState (tr t), stepWit, ?_, ?_, ?_, ?_, rfl⟩
  · obtain ⟨_, h0, _, _⟩ := hsingle0 ⟨0, by decide⟩; exact h0 rfl
  · intro t; exact Classical.choose_spec (hstepAll t)
  · obtain ⟨hpc, _, h63, _⟩ := hsingle0 ⟨63, by decide⟩; exact ⟨hpc, hprog _, (h63 rfl).1⟩
  · obtain ⟨_, _, h63, _⟩ := hsingle0 ⟨63, by decide⟩; exact (h63 rfl).2

/-- **Full `G1` Soundness (`AIR ⇒ G1Run`) under `NoShr2Wraparound`.** -/
theorem air_satisfies_implies_g1_valid
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp)
    (tr : Fin 64 → Fin 32 → Fp)
    (hsat : MiniVmAirSatisfied tr (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut)
    (hnowrap : NoShr2Wraparound prog tr) :
    ∃ wits : List Fp, G1Run prog stateIn stateOut wits :=
  air_satisfies_implies_g1_valid_of_exact prog hprog stateIn stateOut tr hsat
    (fun t hpc hop _ hrem => shr2_exact_of_no_wrap hrem (hnowrap t hpc hop))

/-- **Unconditional Full `G1` Soundness for any `SHR2`-free program**
    (e.g., `fibonacci_loop`, `hash_preimage_chain`). -/
theorem air_satisfies_implies_g1_valid_of_no_shr2
    (prog : G1Prog) (hprog : G1ProgValid prog) (hnoShr2 : ∀ k : Fin 32, (prog k).op ≠ OP_SHR2)
    (stateIn stateOut : Fin 4 → Fp)
    (tr : Fin 64 → Fin 32 → Fp)
    (hsat : MiniVmAirSatisfied tr (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut) :
    ∃ wits : List Fp, G1Run prog stateIn stateOut wits :=
  air_satisfies_implies_g1_valid prog hprog stateIn stateOut tr hsat
    (fun _ _hpc hop => absurd hop (hnoShr2 _))

/-! ## 5. Exact `SHR2` Mod-`p` Wrap-Around Soundness Gap & Backwards Range-Check Theorem -/

/-- Quarter-modulus constant `Q = (P - 1) / 4 = 2^62 - 2^30 = 4611686017353646080`
    satisfying `4 * Q = P - 1 ≡ -1 (mod P)`. -/
def shr2WrapQ : Fp := Fp.ofNat 4611686017353646080

/-- Multiplicative inverse of `4` modulo `P`: `4⁻¹ = 3 * Q + 1 = 13835058052060938241`. -/
def inv4 : Fp := Fp.ofNat 13835058052060938241

theorem four_mul_inv4 : Fp.ofNat 4 * inv4 = 1 := by decide
theorem four_mul_shr2WrapQ : Fp.ofNat 4 * shr2WrapQ = Fp.ofNat (P - 1) := by decide

/-- **4-Way Ambiguity Theorem for `SHR2` Constraints C5 & C6:**
    For EVERY `valSrc : Fp`, all 4 distinct values `res_d = (valSrc - d) * 4⁻¹` (`d ∈ {0, 1, 2, 3}`)
    satisfy the `minivm-v2` `SHR2` constraints `(valSrc - 4 * res) ∈ {0, 1, 2, 3}`. -/
theorem shr2_four_solutions (valSrc : Fp) :
    let r0 := valSrc * inv4
    let r1 := (valSrc - 1) * inv4
    let r2 := (valSrc - Fp.ofNat 2) * inv4
    let r3 := (valSrc - Fp.ofNat 3) * inv4
    (r0 ≠ r1 ∧ r0 ≠ r2 ∧ r0 ≠ r3 ∧ r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3) ∧
    ∀ res ∈ [r0, r1, r2, r3],
      let d := valSrc - res * Fp.ofNat 4
      let aux := d * (d - 1)
      (aux * (d - Fp.ofNat 2)) * (d - Fp.ofNat 3) = 0 := by
  dsimp only
  have hneq : ∀ a b : Fp, a ≠ b → (valSrc - a) * inv4 ≠ (valSrc - b) * inv4 := by
    intro a b hab heq
    have hm := congrArg (· * Fp.ofNat 4) heq
    dsimp only at hm
    rw [mul_assoc, mul_assoc, mul_comm inv4 (Fp.ofNat 4), four_mul_inv4, mul_one, mul_one] at hm
    have hs := congrArg (valSrc - ·) hm
    dsimp only at hs
    have hsub : ∀ x : Fp, valSrc - (valSrc - x) = x := fun x => by
      have h : (valSrc - (valSrc - x)) + (valSrc - x) = x + (valSrc - x) := by
        rw [sub_add_cancel, add_comm, sub_add_cancel]
      have h2 := congrArg (· - (valSrc - x)) h
      dsimp only at h2
      rw [add_sub_cancel, add_sub_cancel] at h2
      exact h2
    rw [hsub, hsub] at hs
    exact hab hs
  have h00 : valSrc * inv4 = (valSrc - 0) * inv4 := by rw [sub_zero]
  constructor
  · rw [h00]
    refine ⟨hneq 0 1 (by decide), hneq 0 (Fp.ofNat 2) (by decide), hneq 0 (Fp.ofNat 3) (by decide),
            hneq 1 (Fp.ofNat 2) (by decide), hneq 1 (Fp.ofNat 3) (by decide),
            hneq (Fp.ofNat 2) (Fp.ofNat 3) (by decide)⟩
  · intro res hmem
    have hsol : ∀ k : Fp, (k = 0 ∨ k = 1 ∨ k = Fp.ofNat 2 ∨ k = Fp.ofNat 3) →
        let r := (valSrc - k) * inv4
        let d := valSrc - r * Fp.ofNat 4
        ((d * (d - 1)) * (d - Fp.ofNat 2)) * (d - Fp.ofNat 3) = 0 := by
      intro k hk
      dsimp only
      have hd : valSrc - ((valSrc - k) * inv4) * Fp.ofNat 4 = k := by
        rw [mul_assoc, mul_comm inv4 (Fp.ofNat 4), four_mul_inv4, mul_one]
        have h : (valSrc - (valSrc - k)) + (valSrc - k) = k + (valSrc - k) := by
          rw [sub_add_cancel, add_comm, sub_add_cancel]
        have h2 := congrArg (· - (valSrc - k)) h
        dsimp only at h2
        rw [add_sub_cancel, add_sub_cancel] at h2
        exact h2
      rw [hd]
      exact (shr2_rem_constraint_iff k).mpr hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · simpa [sub_zero] using hsol 0 (Or.inl rfl)
    · exact hsol 1 (Or.inr (Or.inl rfl))
    · exact hsol (Fp.ofNat 2) (Or.inr (Or.inr (Or.inl rfl)))
    · exact hsol (Fp.ofNat 3) (Or.inr (Or.inr (Or.inr rfl)))

/-- Concrete counterexample program: `0: SHR2 r0, r1; 1..31: HALT`. -/
def cexProg : G1Prog := fun k =>
  if k.val = 0 then ⟨OP_SHR2, 0, 1, 0⟩ else ⟨OP_HALT, 0, 0, 0⟩

theorem cexProg_valid : G1ProgValid cexProg := by
  intro k; unfold cexProg; split <;> exact ⟨by decide, by decide, by decide⟩

/-- Counterexample public input: `stateIn = [0, 0, 0, 0]`. -/
def cexStateIn : Fin 4 → Fp := fun _ => 0

/-- Forged public output: `stateOut = [4611686017353646080, 0, 0, 0]` (`r0 = Q = (P - 1) / 4 ≠ 0`). -/
def cexStateOut : Fin 4 → Fp := fun k => if k.val = 0 then shr2WrapQ else 0

/-- Concrete 64×32 witness trace forging `SHR2 r0, r1` on `r1 = 0` to `r0 = Q` (`d = 1, aux = 0`). -/
def cexTrace : Fin 64 → Fin 32 → Fp := fun t c =>
  if t.val = 0 then
    match c.val with
    | 16 => 1 | 17 => 1 | 19 => 1       -- op = 11 = 1 + 2 + 8 (SHR2)
    | 23 => 1                           -- src = 1
    | 29 => shr2WrapQ                   -- forged res = Q (with valSrc = 0 → d = 1, aux = 0)
    | _  => 0
  else
    match c.val with
    | 0  => shr2WrapQ                   -- r0 = Q (forged!)
    | 8  => 1                           -- pc = 1
    | 9  => Fp.ofNat t.val              -- clk = t
    | 10 => if t.val = 1 then 0 else 1  -- halted = 0 at t=1, 1 for t >= 2
    | 11 => 1                           -- pc0 = 1 (pc = 1)
    | 27 => shr2WrapQ                   -- valDst = r0 = Q
    | 28 => shr2WrapQ                   -- valSrc = r0 = Q
    | 29 => shr2WrapQ                   -- res = valDst = Q (HALT)
    | _  => 0

/-- **Constructive Proof of the `minivm-v2` `SHR2` Mod-`p` Wrap-Around Soundness Gap:**
    1. `cexProg` is a valid canonical `G1` program (`[SHR2 r0 r1, HALT]`).
    2. `cexTrace` satisfies ALL 62 `minivm-v2` AIR constraints at EVERY row `t ∈ {0..63}`
       for `stateIn = [0, 0, 0, 0]` and forged `stateOut = [4611686017353646080, 0, 0, 0]`.
    3. NO witness stream `wits` can ever make the normative `G1` machine (`G1Run`) produce
       `cexStateOut` from `cexStateIn`! -/
theorem shr2_wraparound_counterexample :
    G1ProgValid cexProg ∧
    MiniVmAirSatisfied cexTrace (fun k => (cexProg k).ctlWord) (fun k => (cexProg k).imm)
      cexStateIn cexStateOut ∧
    (∀ wits : List Fp, ¬ G1Run cexProg cexStateIn cexStateOut wits) := by
  refine ⟨cexProg_valid, ?_, ?_⟩
  · -- Part 1: Verify all 62 constraints = 0 for all 64 rows `t : Fin 64`
    intro t c hc
    have h0 : (t.val = 0) ∨ (t.val = 1) ∨ (2 ≤ t.val ∧ t.val < 63) ∨ (t.val = 63) := by omega
    have hF := isFirst_eval t
    have hL := isLast_eval t
    rcases h0 with ht0 | ht1 | ⟨ht2, ht63⟩ | ht63
    · -- t = 0: direct kernel check on concrete row 0 & row 1
      have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
      subst hteq
      have hall : (minivmAirConstraints ⟨0, by decide⟩ (cexTrace ⟨0, by decide⟩)
          (nextRow cexTrace ⟨0, by decide⟩) (fun k => (cexProg k).ctlWord)
          (fun k => (cexProg k).imm) cexStateIn cexStateOut).all (· == 0) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
    · -- t = 1: direct kernel check on concrete row 1 & row 2
      have hteq : t = ⟨1, by decide⟩ := Fin.ext ht1
      subst hteq
      have hall : (minivmAirConstraints ⟨1, by decide⟩ (cexTrace ⟨1, by decide⟩)
          (nextRow cexTrace ⟨1, by decide⟩) (fun k => (cexProg k).ctlWord)
          (fun k => (cexProg k).imm) cexStateIn cexStateOut).all (· == 0) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
    · -- 2 ≤ t < 63: `isFirst = 0`, `isLast = 0`, `notLast = 1`; all rows identical up to `clk = t`!
      have hall2 : (minivmAirConstraints ⟨2, by decide⟩ (cexTrace ⟨2, by decide⟩)
          (nextRow cexTrace ⟨2, by decide⟩) (fun k => (cexProg k).ctlWord)
          (fun k => (cexProg k).imm) cexStateIn cexStateOut).all (· == 0) = true := by decide
      have hrow2 : ∀ x ∈ minivmAirConstraints ⟨2, by decide⟩ (cexTrace ⟨2, by decide⟩)
          (nextRow cexTrace ⟨2, by decide⟩) (fun k => (cexProg k).ctlWord)
          (fun k => (cexProg k).imm) cexStateIn cexStateOut, x = 0 :=
        fun x hx => beq_iff_eq.mp (List.all_eq_true.mp hall2 x hx)
      have hA2 := grpA_zero hrow2
      have hB2 := grpB_zero hrow2
      have hC2 := grpC_zero hrow2
      have hD2 := grpD_zero hrow2
      have hcol_ne9 : ∀ j : Fin 32, j.val ≠ 9 → cexTrace t j = cexTrace ⟨2, by decide⟩ j := by
        intro j hj
        unfold cexTrace
        simp only [show t.val ≠ 0 by omega, show t.val ≠ 1 by omega, show ¬ ((2 : Nat) = 0) by decide,
                   show ¬ ((2 : Nat) = 1) by decide, ite_false]
        have hjlt := j.isLt
        match h : j.val with
        | 9 => exact absurd h hj
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
        | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
        | _ + 32 => omega
      have hnxt_ne9 : ∀ j : Fin 11, j.val ≠ 9 → nextRow cexTrace t j = nextRow cexTrace ⟨2, by decide⟩ j := by
        intro j hj
        have hmod : (t.val + 1) % 64 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        unfold nextRow cexTrace
        simp only [hmod, show t.val + 1 ≠ 0 by omega, show t.val + 1 ≠ 1 by omega,
                   show (2 + 1) % 64 = 3 by decide, show ¬ ((3 : Nat) = 0) by decide,
                   show ¬ ((3 : Nat) = 1) by decide, ite_false]
        have hjlt := j.isLt
        match h : j.val with
        | 9 => exact absurd h hj
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 => rfl
        | _ + 11 => omega
      have hcol9 : cexTrace t ⟨9, by decide⟩ = Fp.ofNat t.val := by
        unfold cexTrace; simp only [show t.val ≠ 0 by omega, ite_false]
      have hnxt9 : nextRow cexTrace t ⟨9, by decide⟩ = Fp.ofNat (t.val + 1) := by
        have hmod : (t.val + 1) % 64 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
        unfold nextRow cexTrace; simp only [hmod, show t.val + 1 ≠ 0 by omega, ite_false]
      have htake8 : (((List.finRange 32).map (cexTrace t)).take 8) =
          (((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).take 8) := by
        rw [colL_take_8, colL_take_8]
        simp only [hcol_ne9 ⟨0, by decide⟩ (by decide), hcol_ne9 ⟨1, by decide⟩ (by decide),
                   hcol_ne9 ⟨2, by decide⟩ (by decide), hcol_ne9 ⟨3, by decide⟩ (by decide),
                   hcol_ne9 ⟨4, by decide⟩ (by decide), hcol_ne9 ⟨5, by decide⟩ (by decide),
                   hcol_ne9 ⟨6, by decide⟩ (by decide), hcol_ne9 ⟨7, by decide⟩ (by decide)]
      have hD11_5 : (((List.finRange 32).map (cexTrace t)).drop 11).take 5 =
          (((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).drop 11).take 5 := by
        rw [colL_drop_take_5, colL_drop_take_5]
        simp only [hcol_ne9 ⟨11, by decide⟩ (by decide), hcol_ne9 ⟨12, by decide⟩ (by decide),
                   hcol_ne9 ⟨13, by decide⟩ (by decide), hcol_ne9 ⟨14, by decide⟩ (by decide),
                   hcol_ne9 ⟨15, by decide⟩ (by decide)]
      have hD16_4 : (((List.finRange 32).map (cexTrace t)).drop 16).take 4 =
          (((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).drop 16).take 4 := by
        rw [colL_drop_take_4, colL_drop_take_4]
        simp only [hcol_ne9 ⟨16, by decide⟩ (by decide), hcol_ne9 ⟨17, by decide⟩ (by decide),
                   hcol_ne9 ⟨18, by decide⟩ (by decide), hcol_ne9 ⟨19, by decide⟩ (by decide)]
      have hD20_3 : (((List.finRange 32).map (cexTrace t)).drop 20).take 3 =
          (((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).drop 20).take 3 := by
        rw [colL_drop_take_3_dst, colL_drop_take_3_dst]
        simp only [hcol_ne9 ⟨20, by decide⟩ (by decide), hcol_ne9 ⟨21, by decide⟩ (by decide),
                   hcol_ne9 ⟨22, by decide⟩ (by decide)]
      have hD23_3 : (((List.finRange 32).map (cexTrace t)).drop 23).take 3 =
          (((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).drop 23).take 3 := by
        rw [colL_drop_take_3_src, colL_drop_take_3_src]
        simp only [hcol_ne9 ⟨23, by decide⟩ (by decide), hcol_ne9 ⟨24, by decide⟩ (by decide),
                   hcol_ne9 ⟨25, by decide⟩ (by decide)]
      have hL2 : (List.range 6).foldl (fun acc i => acc * ((natToBools 6 2).map ofBool).getD i 0) 1 = 0 := by decide
      have hclkStep : (1 : Fp) * (Fp.ofNat (t.val + 1) - (Fp.ofNat t.val + 1)) = 0 := by
        rw [one_mul, ofNat_add, show Fp.ofNat 1 = 1 from rfl, sub_self]
      unfold minivmAirConstraints at hc
      simp only [List.mem_append] at hc
      rcases hc with ((((hcA | hcB) | hcC) | hcD) | hcE)
      · -- Group A
        have hAeq : miniVmGrpA (cexTrace t) = miniVmGrpA (cexTrace ⟨2, by decide⟩) := by
          unfold miniVmGrpA; dsimp only
          rw [hcol_ne9 ⟨10, by decide⟩ (by decide), hcol_ne9 ⟨31, by decide⟩ (by decide)]
          have hmid :
              (List.range 15).map (fun i => ((List.finRange 32).map (cexTrace t)).getD (11 + i) 0 *
                (((List.finRange 32).map (cexTrace t)).getD (11 + i) 0 - 1)) =
              (List.range 15).map (fun i => ((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).getD (11 + i) 0 *
                (((List.finRange 32).map (cexTrace ⟨2, by decide⟩)).getD (11 + i) 0 - 1)) := by
            apply List.map_congr_left; intro i hi
            have hi' := List.mem_range.mp hi
            rw [colL_getD _ (11 + i) (by omega), colL_getD _ (11 + i) (by omega),
                hcol_ne9 ⟨11 + i, by omega⟩ (by dsimp only; omega)]
          rw [hmid]
        rw [hAeq] at hcA; exact hA2 c hcA
      · -- Group B
        have hBeq : miniVmGrpB (cexTrace t) (fun k => (cexProg k).ctlWord) (fun k => (cexProg k).imm) =
            miniVmGrpB (cexTrace ⟨2, by decide⟩) (fun k => (cexProg k).ctlWord) (fun k => (cexProg k).imm) := by
          unfold miniVmGrpB; dsimp only
          simp only [hD11_5, hD20_3, hD23_3, htake8,
                     hcol_ne9 ⟨8, by decide⟩ (by decide), hcol_ne9 ⟨11, by decide⟩ (by decide),
                     hcol_ne9 ⟨12, by decide⟩ (by decide), hcol_ne9 ⟨13, by decide⟩ (by decide),
                     hcol_ne9 ⟨14, by decide⟩ (by decide), hcol_ne9 ⟨15, by decide⟩ (by decide),
                     hcol_ne9 ⟨16, by decide⟩ (by decide), hcol_ne9 ⟨17, by decide⟩ (by decide),
                     hcol_ne9 ⟨18, by decide⟩ (by decide), hcol_ne9 ⟨19, by decide⟩ (by decide),
                     hcol_ne9 ⟨20, by decide⟩ (by decide), hcol_ne9 ⟨21, by decide⟩ (by decide),
                     hcol_ne9 ⟨22, by decide⟩ (by decide), hcol_ne9 ⟨23, by decide⟩ (by decide),
                     hcol_ne9 ⟨24, by decide⟩ (by decide), hcol_ne9 ⟨25, by decide⟩ (by decide),
                     hcol_ne9 ⟨26, by decide⟩ (by decide), hcol_ne9 ⟨27, by decide⟩ (by decide),
                     hcol_ne9 ⟨28, by decide⟩ (by decide)]
        rw [hBeq] at hcB; exact hB2 c hcB
      · -- Group C
        have hCeq : miniVmGrpC (cexTrace t) = miniVmGrpC (cexTrace ⟨2, by decide⟩) := by
          unfold miniVmGrpC; dsimp only
          simp only [hD16_4, hcol_ne9 ⟨10, by decide⟩ (by decide), hcol_ne9 ⟨26, by decide⟩ (by decide),
                     hcol_ne9 ⟨27, by decide⟩ (by decide), hcol_ne9 ⟨28, by decide⟩ (by decide),
                     hcol_ne9 ⟨29, by decide⟩ (by decide), hcol_ne9 ⟨30, by decide⟩ (by decide),
                     hcol_ne9 ⟨31, by decide⟩ (by decide)]
        rw [hCeq] at hcC; exact hC2 c hcC
      · -- Group D
        unfold miniVmGrpD at hcD; dsimp only at hcD
        rw [hL, if_neg (by omega), sub_zero] at hcD
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcD
        rcases hcD with hcReg | hcPc | hcClk | hcHalt
        · rcases List.mem_map.mp hcReg with ⟨k, hk, rfl⟩
          have hklt := k.isLt
          rw [hD20_3, hcol_ne9 ⟨k.val, by omega⟩ (by dsimp only; omega), hcol_ne9 ⟨29, by decide⟩ (by decide),
              hnxt_ne9 ⟨k.val, by omega⟩ (by dsimp only; omega)]
          apply hD2; unfold miniVmGrpD; dsimp only; rw [hL2, sub_zero]
          apply List.mem_append_left; exact List.mem_map.mpr ⟨k, hk, rfl⟩
        · subst hcPc
          rw [hD16_4, hcol_ne9 ⟨8, by decide⟩ (by decide), hcol_ne9 ⟨26, by decide⟩ (by decide),
              hcol_ne9 ⟨31, by decide⟩ (by decide), hnxt_ne9 ⟨8, by decide⟩ (by decide)]
          apply hD2; unfold miniVmGrpD; dsimp only; rw [hL2, sub_zero]
          apply List.mem_append_right; exact List.mem_cons_self ..
        · subst hcClk; rw [hcol9, hnxt9]; exact hclkStep
        · subst hcHalt
          rw [hD16_4, hnxt_ne9 ⟨10, by decide⟩ (by decide)]
          apply hD2; unfold miniVmGrpD; dsimp only; rw [hL2, sub_zero]
          apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · -- Group E: both `isFirst = 0` and `isLast = 0`, so every element is `0 * _ = 0`!
        unfold miniVmGrpE at hcE; dsimp only at hcE
        rw [hF, hL, if_neg (by omega), if_neg (by omega)] at hcE
        simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hcE
        rcases hcE with ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl⟩) | rfl) <;>
          exact zero_mul _
    · -- t = 63: direct kernel check on concrete row 63 & row 0
      have hteq : t = ⟨63, by decide⟩ := Fin.ext ht63
      subst hteq
      have hall : (minivmAirConstraints ⟨63, by decide⟩ (cexTrace ⟨63, by decide⟩)
          (nextRow cexTrace ⟨63, by decide⟩) (fun k => (cexProg k).ctlWord)
          (fun k => (cexProg k).imm) cexStateIn cexStateOut).all (· == 0) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hall c hc)
  · -- Part 2: Prove NO `G1Run` can produce `cexStateOut` from `cexStateIn`!
    intro wits ⟨s, stepWit, hinit, hsteps, _, hout, _⟩
    -- At step 0: `s 0` has `pc = 0`, `regs = 0`, executes `SHR2 r0, r1` with `exactShr2 = true` → `r0 = floor(0/4) = 0`, `pc = 1`
    have h0 := hsteps ⟨0, by decide⟩
    rw [hinit] at h0
    rcases h0 with ⟨_, _, _, _, _, res0, halu0, hregs1, hpc1, _, hhalt1⟩
    simp only [g1InitState, cexProg, cexStateIn, ite_true, ite_false, OP_SHR2, OP_HALT, OP_JNZ] at halu0 hregs1 hpc1 hhalt1
    have hres0 : res0 = 0 := by simpa [show Fp.ofNat ((0 : Fp).val / 4) = 0 by decide] using halu0.1
    have hr0_1 : (s ⟨1, by decide⟩).regs ⟨0, by decide⟩ = 0 := by
      rw [hregs1, updateReg, if_pos rfl, hres0]
    have hpc_1 : (s ⟨1, by decide⟩).pc = 1 := hpc1
    -- For all `k ∈ [1, 63]`: `pc = 1` executes `HALT`, keeping `pc = 1` and `r0 = 0`!
    have hinv : ∀ k (hk : k < 64), 1 ≤ k →
        (s ⟨k, hk⟩).pc = 1 ∧ (s ⟨k, hk⟩).regs ⟨0, by decide⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hk h1
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨hpc_1, hr0_1⟩
        · obtain ⟨hpck, hr0k⟩ := ih (by omega) (by omega)
          have hsk := hsteps ⟨k, by omega⟩
          rcases hsk with ⟨hpclt, _, _, _, _, resk, haluk, hregsk, hpck', _, _⟩
          have hprog1 : cexProg ⟨(s ⟨k, by omega⟩).pc, hpclt⟩ = ⟨OP_HALT, 0, 0, 0⟩ := by
            simp [cexProg, hpck]
          simp only [hprog1, OP_HALT] at haluk hregsk hpck'
          refine ⟨hpck'.trans hpck, ?_⟩
          rw [hregsk, updateReg, if_pos rfl, haluk.1, hr0k]
    have hr0_63 := (hinv 63 (by decide) (by decide)).2
    have hout0 := hout ⟨0, by decide⟩
    rw [hr0_63] at hout0
    exact absurd hout0 (by decide : (0 : Fp) ≠ cexStateOut ⟨0, by decide⟩)

/-- **Backwards Range-Check Soundness Theorem for `SHR2` Chains (`k ≤ 31`):**
    If a sequence `x : Fin (k + 1) → Fp` with `k ≤ 31` satisfies:
    1. `x k = 0` (enforced by `ASSERT_Z` at the end of the range-check loop), and
    2. For every `i < k`, `(x i - 4 * x (i+1)) ∈ {0, 1, 2, 3}` in `Fp` (the `minivm-v2` `SHR2` constraints),
    then at EVERY step `i < k`:
    - `4 * (x (i+1)).val < P` (ZERO mod-`p` wrap-around is possible!),
    - `x (i+1) = Fp.ofNat ((x i).val / 4)` (exact floor division!), AND
    - `(x 0).val < 4 ^ k` (the range check is 100% sound!).

    In particular, `rollup_transfer` (`k = 5` and `k = 4`) and `escrow_settle` (`k = 5`) are
    100% mathematically sound against `SHR2` wrap-around! -/
theorem shr2_chain_to_zero_no_wraparound :
    ∀ (k : Nat), k ≤ 31 → ∀ (x : Fin (k + 1) → Fp),
      x ⟨k, Nat.lt_succ_self k⟩ = 0 →
      (∀ i : Fin k,
        let d := x ⟨i.val, by omega⟩ - Fp.ofNat 4 * x ⟨i.val + 1, by omega⟩
        d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) →
      (x ⟨0, Nat.zero_lt_succ k⟩).val < 4 ^ k ∧
      ∀ i : Fin k,
        4 * (x ⟨i.val + 1, by omega⟩).val + 3 < P ∧
        x ⟨i.val + 1, by omega⟩ = Fp.ofNat ((x ⟨i.val, by omega⟩).val / 4) := by
  intro k
  induction k with
  | zero =>
    intro _ x hx0 _
    exact ⟨by rw [hx0]; decide, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk x hxk hsteps
    let xTail : Fin (k + 1) → Fp := fun j => x ⟨j.val + 1, by omega⟩
    have htail := ih (by omega) xTail hxk (fun i => hsteps ⟨i.val + 1, by omega⟩)
    obtain ⟨h1_lt, htail_steps⟩ := htail
    dsimp only [xTail] at h1_lt
    have h4pow : 4 ^ (k + 1) < P := by
      have hle : 4 ^ (k + 1) ≤ 4 ^ 31 := Nat.pow_le_pow_right (by decide) hk
      have h31 : 4 ^ 31 < P := by decide
      omega
    have h1_lt' : (x ⟨1, by omega⟩).val < 4 ^ k := h1_lt
    have h2 : 4 * 4 ^ k = 4 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4mul : 4 * (x ⟨1, by omega⟩).val + 3 < 4 ^ (k + 1) := by
      have h1 : 4 * (x ⟨1, by omega⟩).val + 3 < 4 * 4 ^ k := by omega
      rwa [h2] at h1
    have hnowrap0 : 4 * (x ⟨1, by omega⟩).val + 3 < P := by omega
    have hrem0 := hsteps ⟨0, Nat.zero_lt_succ k⟩
    have hexact0 := shr2_exact_of_no_wrap hrem0 hnowrap0
    -- Also prove `(x 0).val < 4 ^ (k + 1)`
    have hd0_lt : (x ⟨0, by omega⟩ - Fp.ofNat 4 * x ⟨1, by omega⟩).val < 4 := by
      rcases hrem0 with h | h | h | h <;> rw [h] <;> decide
    have hsum0 : Fp.ofNat 4 * x ⟨1, by omega⟩ + (x ⟨0, by omega⟩ - Fp.ofNat 4 * x ⟨1, by omega⟩) = x ⟨0, by omega⟩ := by
      rw [add_comm, sub_add_cancel]
    have hmul0 : (Fp.ofNat 4 * x ⟨1, by omega⟩).val = 4 * (x ⟨1, by omega⟩).val := by
      simp only [mul_val, ofNat_eq_of_lt (by decide : 4 < P)]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt_pow : 4 * (x ⟨1, by omega⟩).val + (x ⟨0, by omega⟩ - Fp.ofNat 4 * x ⟨1, by omega⟩).val < 4 ^ (k + 1) := by
      omega
    have hx0_eq : (x ⟨0, by omega⟩).val =
        4 * (x ⟨1, by omega⟩).val + (x ⟨0, by omega⟩ - Fp.ofNat 4 * x ⟨1, by omega⟩).val := by
      have hltP : 4 * (x ⟨1, by omega⟩).val + (x ⟨0, by omega⟩ - Fp.ofNat 4 * x ⟨1, by omega⟩).val < P := by omega
      have hv := congrArg Fp.val hsum0
      simp only [add_val, hmul0, Nat.mod_eq_of_lt hltP] at hv
      exact hv.symm
    refine ⟨by omega, fun i => ?_⟩
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hi0
      subst hi; exact ⟨hnowrap0, hexact0⟩
    · have hj : i.val - 1 < k := by have := i.isLt; omega
      have hfin1 : (⟨(i.val - 1) + 1, by omega⟩ : Fin (k + 2)) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hfin2 : (⟨(i.val - 1) + 1 + 1, by omega⟩ : Fin (k + 2)) = ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hts := htail_steps ⟨i.val - 1, hj⟩
      dsimp only [xTail] at hts
      rw [hfin1, hfin2] at hts
      exact hts

/-! ## 6. Completeness Theorem (`G1 ⇒ AIR`) -/

/-- Build a single 32-column trace row from an architectural state `st`, instruction `ins`, and result `res`. -/
def buildMiniVmRow (st : G1State) (ins : G1Instr) (res : Fp) : Fin 32 → Fp :=
  let valDst := st.regs ⟨ins.dst % 8, Nat.mod_lt _ (by decide)⟩
  let valSrc := st.regs ⟨ins.src % 8, Nat.mod_lt _ (by decide)⟩
  let imm := ins.imm
  let isZop := ins.op == OP_EQZ || ins.op == OP_JNZ
  let isZero : Fp := if isZop && (valSrc == 0) then 1 else 0
  let aux : Fp :=
    if isZop then (if valSrc == 0 then 0 else valSrc.inv)
    else if ins.op == OP_SHR2 then
      let d := valSrc - res * Fp.ofNat 4
      d * (d - 1)
    else if ins.op == OP_MIX then
      let t := valDst + valSrc + imm
      (t * t) * t
    else 0
  let pcBs  := natToBools 5 st.pc
  let opBs  := natToBools 4 ins.op
  let dstBs := natToBools 3 ins.dst
  let srcBs := natToBools 3 ins.src
  fun c =>
    if h : c.val < 8 then st.regs ⟨c.val, h⟩
    else match c.val with
    | 8  => Fp.ofNat st.pc
    | 9  => Fp.ofNat st.clk
    | 10 => ofBool st.halted
    | 11 => ofBool (pcBs.getD 0 false)
    | 12 => ofBool (pcBs.getD 1 false)
    | 13 => ofBool (pcBs.getD 2 false)
    | 14 => ofBool (pcBs.getD 3 false)
    | 15 => ofBool (pcBs.getD 4 false)
    | 16 => ofBool (opBs.getD 0 false)
    | 17 => ofBool (opBs.getD 1 false)
    | 18 => ofBool (opBs.getD 2 false)
    | 19 => ofBool (opBs.getD 3 false)
    | 20 => ofBool (dstBs.getD 0 false)
    | 21 => ofBool (dstBs.getD 1 false)
    | 22 => ofBool (dstBs.getD 2 false)
    | 23 => ofBool (srcBs.getD 0 false)
    | 24 => ofBool (srcBs.getD 1 false)
    | 25 => ofBool (srcBs.getD 2 false)
    | 26 => imm
    | 27 => valDst
    | 28 => valSrc
    | 29 => res
    | 30 => aux
    | 31 => isZero
    | _  => 0

private theorem natToBools5_list (n : Nat) :
    [(natToBools 5 n).getD 0 false, (natToBools 5 n).getD 1 false,
     (natToBools 5 n).getD 2 false, (natToBools 5 n).getD 3 false,
     (natToBools 5 n).getD 4 false] = natToBools 5 n := rfl

private theorem natToBools4_list (n : Nat) :
    [(natToBools 4 n).getD 0 false, (natToBools 4 n).getD 1 false,
     (natToBools 4 n).getD 2 false, (natToBools 4 n).getD 3 false] = natToBools 4 n := rfl

private theorem natToBools3_list (n : Nat) :
    [(natToBools 3 n).getD 0 false, (natToBools 3 n).getD 1 false,
     (natToBools 3 n).getD 2 false] = natToBools 3 n := rfl

-- 1-line projection lemmas for `buildMiniVmRow` (prevents unfolding during completeness)
private theorem buildRow_reg (st : G1State) (ins : G1Instr) (res : Fp) (k : Fin 8) :
    buildMiniVmRow st ins res ⟨k.val, by omega⟩ = st.regs k := by
  unfold buildMiniVmRow; dsimp only; simp only [k.isLt, dite_true]

private theorem buildRow_valDst (st : G1State) (ins : G1Instr) (res : Fp) (hd : ins.dst < 8) :
    buildMiniVmRow st ins res ⟨27, by decide⟩ = st.regs ⟨ins.dst, hd⟩ := by
  unfold buildMiniVmRow; dsimp only
  simp only [show ¬ (27 < 8) by decide, dite_false]
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt hd)

private theorem buildRow_valSrc (st : G1State) (ins : G1Instr) (res : Fp) (hs : ins.src < 8) :
    buildMiniVmRow st ins res ⟨28, by decide⟩ = st.regs ⟨ins.src, hs⟩ := by
  unfold buildMiniVmRow; dsimp only
  simp only [show ¬ (28 < 8) by decide, dite_false]
  congr 1; exact Fin.ext (Nat.mod_eq_of_lt hs)

private theorem buildRow_isZero (st : G1State) (ins : G1Instr) (res : Fp) (hs : ins.src < 8) :
    buildMiniVmRow st ins res ⟨31, by decide⟩ =
      if ((ins.op == OP_EQZ || ins.op == OP_JNZ) && (st.regs ⟨ins.src, hs⟩ == 0)) then 1 else 0 := by
  unfold buildMiniVmRow; dsimp only
  simp only [show ¬ (31 < 8) by decide, dite_false]
  have hfin : (⟨ins.src % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨ins.src, hs⟩ := Fin.ext (Nat.mod_eq_of_lt hs)
  rw [hfin]

private theorem buildRow_aux (st : G1State) (ins : G1Instr) (res : Fp) (hd : ins.dst < 8) (hs : ins.src < 8) :
    buildMiniVmRow st ins res ⟨30, by decide⟩ =
      if (ins.op == OP_EQZ || ins.op == OP_JNZ) then
        (if st.regs ⟨ins.src, hs⟩ == 0 then 0 else (st.regs ⟨ins.src, hs⟩).inv)
      else if ins.op == OP_SHR2 then
        let d := st.regs ⟨ins.src, hs⟩ - res * Fp.ofNat 4
        d * (d - 1)
      else if ins.op == OP_MIX then
        let t := st.regs ⟨ins.dst, hd⟩ + st.regs ⟨ins.src, hs⟩ + ins.imm
        (t * t) * t
      else 0 := by
  unfold buildMiniVmRow; dsimp only
  simp only [show ¬ (30 < 8) by decide, dite_false]
  have hfd : (⟨ins.dst % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨ins.dst, hd⟩ := Fin.ext (Nat.mod_eq_of_lt hd)
  have hfs : (⟨ins.src % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨ins.src, hs⟩ := Fin.ext (Nat.mod_eq_of_lt hs)
  rw [hfd, hfs]

/-- **Completeness for `minivm-v2`, with the `SHR2` value of the trace:** the trace of the theorem
    `g1_exec_satisfies_air` below also holds `floor(valSrc / 4)` in `res` on every `SHR2` row. -/
theorem g1_exec_satisfies_air_exact
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp) (wits : List Fp)
    (hrun : G1Run prog stateIn stateOut wits) :
    ∃ tr : Fin 64 → Fin 32 → Fp, ∀ t : Fin 64,
      (∀ c ∈ minivmAirConstraints t (tr t) (nextRow tr t) (fun k => (prog k).ctlWord)
        (fun k => (prog k).imm) stateIn stateOut, c = 0) ∧
      ((expandEqBits ((((List.finRange 32).map (tr t)).drop 16).take 4)).getD 11 0 = 1 →
        tr t ⟨29, by decide⟩ = Fp.ofNat ((tr t ⟨28, by decide⟩).val / 4)) := by
  rcases hrun with ⟨s, stepWit, hinit, hsteps, ⟨hpc63, hval63, hop63⟩, hout, _⟩
  have hpcAll : ∀ t : Fin 64, (s t).pc < 32 := fun t => by
    by_cases h : t.val < 63
    · exact (hsteps ⟨t.val, h⟩).1
    · have : t = ⟨63, by decide⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
      subst this; exact hpc63
  let resAt : Fin 64 → Fp := fun t =>
    if h : t.val < 63 then
      Classical.choose (hsteps ⟨t.val, h⟩).2.2.2.2.2
    else
      let ins := prog ⟨(s t).pc, hpcAll t⟩
      (s t).regs ⟨ins.dst % 8, Nat.mod_lt _ (by decide)⟩
  let tr : Fin 64 → Fin 32 → Fp := fun t =>
    buildMiniVmRow (s t) (prog ⟨(s t).pc, hpcAll t⟩) (resAt t)
  refine ⟨tr, fun t => ?_⟩
  let ins := prog ⟨(s t).pc, hpcAll t⟩
  have hinsValid : ins.valid := hprog ⟨(s t).pc, hpcAll t⟩
  rcases hinsValid with ⟨hopLe, hdstLt, hsrcLt⟩
  have hpcLt : (s t).pc < 32 := hpcAll t
  have hhalted63 : (s t).halted = true → ins.op = OP_HALT := by
    intro hh
    by_cases h : t.val < 63
    · exact (hsteps ⟨t.val, h⟩).2.2.1 hh
    · have ht63 : t = ⟨63, by decide⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
      subst ht63; exact hop63
  -- Bit-vector equalities for `buildMiniVmRow`
  have hIsPc_eq : expandEqBits ((((List.finRange 32).map (tr t)).drop 11).take 5) =
      expandEqBits ((natToBools 5 (s t).pc).map ofBool) := by
    rw [colL_drop_take_5]; rw [← natToBools5_list]; rfl
  have hIsOp_eq : expandEqBits ((((List.finRange 32).map (tr t)).drop 16).take 4) =
      expandEqBits ((natToBools 4 ins.op).map ofBool) := by
    rw [colL_drop_take_4]; rw [← natToBools4_list]; rfl
  have hIsDst_eq : expandEqBits ((((List.finRange 32).map (tr t)).drop 20).take 3) =
      expandEqBits ((natToBools 3 ins.dst).map ofBool) := by
    rw [colL_drop_take_3_dst]; rw [← natToBools3_list]; rfl
  have hIsSrc_eq : expandEqBits ((((List.finRange 32).map (tr t)).drop 23).take 3) =
      expandEqBits ((natToBools 3 ins.src).map ofBool) := by
    rw [colL_drop_take_3_src]; rw [← natToBools3_list]; rfl
  have hIsPc_getD : ∀ k < 32,
      (expandEqBits ((((List.finRange 32).map (tr t)).drop 11).take 5)).getD k 0 =
        if k = (s t).pc then 1 else 0 := fun k hk => by
    rw [hIsPc_eq, expandEqBits_ofBool_getD _ k (by simpa [natToBools_length] using hk),
        boolsToNat_natToBools 5 _ hpcLt]
  have hIsOp_getD : ∀ k < 16,
      (expandEqBits ((((List.finRange 32).map (tr t)).drop 16).take 4)).getD k 0 =
        if k = ins.op then 1 else 0 := fun k hk => by
    rw [hIsOp_eq, expandEqBits_ofBool_getD _ k (by simpa [natToBools_length] using hk),
        boolsToNat_natToBools 4 _ (by omega)]
  have hIsDst_getD : ∀ k < 8,
      (expandEqBits ((((List.finRange 32).map (tr t)).drop 20).take 3)).getD k 0 =
        if k = ins.dst then 1 else 0 := fun k hk => by
    rw [hIsDst_eq, expandEqBits_ofBool_getD _ k (by simpa [natToBools_length] using hk),
        boolsToNat_natToBools 3 _ hdstLt]
  have hIsSrc_getD : ∀ k < 8,
      (expandEqBits ((((List.finRange 32).map (tr t)).drop 23).take 3)).getD k 0 =
        if k = ins.src then 1 else 0 := fun k hk => by
    rw [hIsSrc_eq, expandEqBits_ofBool_getD _ k (by simpa [natToBools_length] using hk),
        boolsToNat_natToBools 3 _ hsrcLt]
  have hProgCtlV :
      sumRange 32 (fun k =>
        (expandEqBits ((((List.finRange 32).map (tr t)).drop 11).take 5)).getD k 0 *
          if h : k < 32 then Fp.ofNat (prog ⟨k, h⟩).ctlWord else 0) =
      Fp.ofNat ins.ctlWord := by
    rw [sumRange_congr fun k hk => by rw [hIsPc_getD k hk]]
    simpa [hpcLt] using sumRange_indicator 32 (s t).pc hpcLt
      (fun k => if h : k < 32 then Fp.ofNat (prog ⟨k, h⟩).ctlWord else 0)
  have hProgImmV :
      sumRange 32 (fun k =>
        (expandEqBits ((((List.finRange 32).map (tr t)).drop 11).take 5)).getD k 0 *
          if h : k < 32 then (prog ⟨k, h⟩).imm else 0) =
      ins.imm := by
    rw [sumRange_congr fun k hk => by rw [hIsPc_getD k hk]]
    simpa [hpcLt] using sumRange_indicator 32 (s t).pc hpcLt
      (fun k => if h : k < 32 then (prog ⟨k, h⟩).imm else 0)
  have hMuxDst :
      dot (expandEqBits ((((List.finRange 32).map (tr t)).drop 20).take 3))
          (((List.finRange 32).map (tr t)).take 8) = (s t).regs ⟨ins.dst, hdstLt⟩ := by
    rw [hIsDst_eq, dot_expandEqBits_ofBool _ _ (by simp [natToBools_length]),
        boolsToNat_natToBools 3 _ hdstLt, colL_take_8]
    match hd : ins.dst, hdstLt with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  have hMuxSrc :
      dot (expandEqBits ((((List.finRange 32).map (tr t)).drop 23).take 3))
          (((List.finRange 32).map (tr t)).take 8) = (s t).regs ⟨ins.src, hsrcLt⟩ := by
    rw [hIsSrc_eq, dot_expandEqBits_ofBool _ _ (by simp [natToBools_length]),
        boolsToNat_natToBools 3 _ hsrcLt, colL_take_8]
    match hs : ins.src, hsrcLt with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  -- Clean projection equalities on `tr t`
  have hValDst_cell : tr t ⟨27, by decide⟩ = (s t).regs ⟨ins.dst, hdstLt⟩ :=
    buildRow_valDst (s t) ins (resAt t) hdstLt
  have hValSrc_cell : tr t ⟨28, by decide⟩ = (s t).regs ⟨ins.src, hsrcLt⟩ :=
    buildRow_valSrc (s t) ins (resAt t) hsrcLt
  have hIsZero_cell : tr t ⟨31, by decide⟩ =
      if ((ins.op == OP_EQZ || ins.op == OP_JNZ) && ((s t).regs ⟨ins.src, hsrcLt⟩ == 0)) then 1 else 0 :=
    buildRow_isZero (s t) ins (resAt t) hsrcLt
  have hAux_cell : tr t ⟨30, by decide⟩ =
      if (ins.op == OP_EQZ || ins.op == OP_JNZ) then
        (if (s t).regs ⟨ins.src, hsrcLt⟩ == 0 then 0 else ((s t).regs ⟨ins.src, hsrcLt⟩).inv)
      else if ins.op == OP_SHR2 then
        let d := (s t).regs ⟨ins.src, hsrcLt⟩ - resAt t * Fp.ofNat 4
        d * (d - 1)
      else if ins.op == OP_MIX then
        let tM := (s t).regs ⟨ins.dst, hdstLt⟩ + (s t).regs ⟨ins.src, hsrcLt⟩ + ins.imm
        (tM * tM) * tM
      else 0 :=
    buildRow_aux (s t) ins (resAt t) hdstLt hsrcLt
  -- Extract step specification for `resAt t`
  have hAluSpec :
      let valDst := (s t).regs ⟨ins.dst, hdstLt⟩
      let valSrc := (s t).regs ⟨ins.src, hsrcLt⟩
      let res := resAt t
      match ins.op with
      | 0  => res = valDst
      | 1  => res = valDst + valSrc
      | 2  => res = valDst - valSrc
      | 3  => res = valDst * valSrc
      | 4  => res = valDst + ins.imm
      | 5  => res = valSrc
      | 6  => res = ins.imm
      | 7  => res = (if valSrc = 0 then 1 else 0)
      | 8  => res = valDst
      | 9  => True
      | 10 => res = valDst ∧ valSrc = 0
      | 11 => res = Fp.ofNat (valSrc.val / 4)
      | 12 => res = Fp.sbox7 (valDst + valSrc + ins.imm) + valDst
      | _  => False := by
    by_cases ht63 : t.val < 63
    · cases t with
      | mk tv htv =>
        dsimp only at ht63 ⊢
        have hres_eq : resAt ⟨tv, htv⟩ = Classical.choose (hsteps ⟨tv, ht63⟩).2.2.2.2.2 := by
          dsimp only [resAt]; simp only [ht63, dite_true]
        rw [hres_eq]
        rcases Classical.choose_spec (hsteps ⟨tv, ht63⟩).2.2.2.2.2 with ⟨halu, _, _, _, _⟩
        dsimp only [ins] at halu hopLe ⊢
        have h13 : (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 0 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 1 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 2 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 3 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 4 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 5 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 6 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 7 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 8 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 9 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 10 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 11 ∨
                   (prog ⟨(s ⟨tv, htv⟩).pc, hpcAll ⟨tv, htv⟩⟩).op = 12 := by omega
        rcases h13 with h | h | h | h | h | h | h | h | h | h | h | h | h
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
        · simp only [h]
        · simp only [h] at halu ⊢; exact ⟨halu.1, halu.2.1⟩
        · simp only [h, ite_true] at halu ⊢; exact halu.1
        · simp only [h] at halu ⊢; exact halu.1
    · have ht_eq : t = ⟨63, by decide⟩ := Fin.ext (by dsimp only; have := t.isLt; omega)
      subst ht_eq
      dsimp only [resAt]
      simp only [Nat.lt_irrefl, dite_false]
      have hop0 : ins.op = 0 := hop63
      rw [hop0]; dsimp only
      congr 1; exact Fin.ext (Nat.mod_eq_of_lt hdstLt)
  refine ⟨?_, ?_⟩
  rotate_left
  · intro hsel
    rw [hIsOp_getD 11 (by decide)] at hsel
    have h11 : ins.op = 11 := by
      by_cases h : 11 = ins.op
      · exact h.symm
      · rw [if_neg h] at hsel; exact absurd hsel.symm one_ne_zero
    rw [hValSrc_cell]
    simp only [h11] at hAluSpec; exact hAluSpec
  intro c hc
  -- Split across Groups A, B, C, D, E
  unfold minivmAirConstraints at hc
  simp only [List.mem_append] at hc
  rcases hc with ((((hcA | hcB) | hcC) | hcD) | hcE)
  · -- Group A (17 boolean checks)
    unfold miniVmGrpA at hcA; dsimp only at hcA
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcA
    rcases hcA with (rfl | ⟨i, hi, rfl⟩) | rfl
    · exact ofBool_bool _
    · have hi' : i < 15 := List.mem_range.mp hi
      rw [colL_getD _ (11 + i) (by omega)]
      have h15 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                 i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
      rcases h15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ofBool_bool _
    · rw [hIsZero_cell]
      split <;> decide
  · -- Group B (7 constraints)
    unfold miniVmGrpB at hcB; dsimp only at hcB
    simp only [hProgCtlV, hProgImmV, hMuxDst, hMuxSrc, List.mem_cons, List.not_mem_nil, or_false] at hcB
    rcases hcB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- op3 * op2 * op0 = 0 (since op ≤ 12)
      change (ofBool ((natToBools 4 ins.op).getD 3 false) * ofBool ((natToBools 4 ins.op).getD 2 false)) *
        ofBool ((natToBools 4 ins.op).getD 0 false) = 0
      have h13 : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2 ∨ ins.op = 3 ∨ ins.op = 4 ∨
                 ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨ ins.op = 8 ∨ ins.op = 9 ∨
                 ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 := by omega
      rcases h13 with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    · -- op3 * op2 * op1 = 0 (since op ≤ 12)
      change (ofBool ((natToBools 4 ins.op).getD 3 false) * ofBool ((natToBools 4 ins.op).getD 2 false)) *
        ofBool ((natToBools 4 ins.op).getD 1 false) = 0
      have h13 : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2 ∨ ins.op = 3 ∨ ins.op = 4 ∨
                 ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨ ins.op = 8 ∨ ins.op = 9 ∨
                 ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 := by omega
      rcases h13 with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    · -- pc - pcBits = 0
      change Fp.ofNat (s t).pc -
        (ofBool ((natToBools 5 (s t).pc).getD 0 false) +
         ofBool ((natToBools 5 (s t).pc).getD 1 false) * Fp.ofNat 2 +
         ofBool ((natToBools 5 (s t).pc).getD 2 false) * Fp.ofNat 4 +
         ofBool ((natToBools 5 (s t).pc).getD 3 false) * Fp.ofNat 8 +
         ofBool ((natToBools 5 (s t).pc).getD 4 false) * Fp.ofNat 16) = 0
      rw [ofBool_bits5_val, natToBools5_list, boolsToNat_natToBools 5 _ hpcLt, sub_self]
    · -- ctlWord - progCtlV = 0
      change ((ofBool ((natToBools 4 ins.op).getD 0 false) + ofBool ((natToBools 4 ins.op).getD 1 false) * Fp.ofNat 2) +
              (ofBool ((natToBools 4 ins.op).getD 2 false) * Fp.ofNat 4 + ofBool ((natToBools 4 ins.op).getD 3 false) * Fp.ofNat 8)) +
             (((ofBool ((natToBools 3 ins.dst).getD 0 false) + ofBool ((natToBools 3 ins.dst).getD 1 false) * Fp.ofNat 2) +
               ofBool ((natToBools 3 ins.dst).getD 2 false) * Fp.ofNat 4) * Fp.ofNat 16 +
              ((ofBool ((natToBools 3 ins.src).getD 0 false) + ofBool ((natToBools 3 ins.src).getD 1 false) * Fp.ofNat 2) +
               ofBool ((natToBools 3 ins.src).getD 2 false) * Fp.ofNat 4) * Fp.ofNat 128) -
             Fp.ofNat ins.ctlWord = 0
      rw [ofBool_bits4_val, ofBool_bits3_val, ofBool_bits3_val,
          natToBools4_list, natToBools3_list, natToBools3_list,
          boolsToNat_natToBools 4 _ (by omega), boolsToNat_natToBools 3 _ hdstLt,
          boolsToNat_natToBools 3 _ hsrcLt,
          ← ofNat_mul, ← ofNat_mul, ← ofNat_add, ← ofNat_add,
          Nat.mul_comm ins.dst 16, Nat.mul_comm ins.src 128, ← Nat.add_assoc]
      exact sub_self _
    · -- imm - progImmV = 0
      exact sub_self _
    · -- valDst - muxDst = 0
      rw [hValDst_cell, sub_self]
    · -- valSrc - muxSrc = 0
      rw [hValSrc_cell, sub_self]
  · -- Group C (11 constraints)
    unfold miniVmGrpC at hcC; dsimp only at hcC
    simp only [hIsOp_getD 0 (by decide), hIsOp_getD 1 (by decide), hIsOp_getD 2 (by decide),
               hIsOp_getD 3 (by decide), hIsOp_getD 4 (by decide), hIsOp_getD 5 (by decide),
               hIsOp_getD 6 (by decide), hIsOp_getD 7 (by decide), hIsOp_getD 8 (by decide),
               hIsOp_getD 10 (by decide), hIsOp_getD 11 (by decide), hIsOp_getD 12 (by decide),
               List.mem_cons, List.not_mem_nil, or_false] at hcC
    rcases hcC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- C0: halted * (1 - isOp[0]) = 0
      cases hh : (s t).halted
      · change ofBool (s t).halted * _ = 0
        rw [hh]; exact zero_mul _
      · have h0 : 0 = ins.op := (hhalted63 hh).symm
        rw [if_pos h0, sub_self, mul_zero]
    · -- C1: aluRes = 0
      rw [hValDst_cell, hValSrc_cell]
      have himm : tr t ⟨26, by decide⟩ = ins.imm := rfl
      have hres : tr t ⟨29, by decide⟩ = resAt t := rfl
      rw [himm, hres]
      have h13 : ins.op = 0 ∨ ins.op = 1 ∨ ins.op = 2 ∨ ins.op = 3 ∨ ins.op = 4 ∨
                 ins.op = 5 ∨ ins.op = 6 ∨ ins.op = 7 ∨ ins.op = 8 ∨ ins.op = 9 ∨
                 ins.op = 10 ∨ ins.op = 11 ∨ ins.op = 12 := by omega
      rcases h13 with h | h | h | h | h | h | h | h | h | h | h | h | h
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, add_comm, add_sub_cancel, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, sub_sub, sub_add_eq_add_sub, add_comm ((s t).regs ⟨ins.src, hsrcLt⟩), sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, add_comm, add_sub_cancel, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hIsZero_cell, hAluSpec]
        simp only [h, OP_EQZ, beq_self_eq_true, Bool.true_or, Bool.true_and]
        by_cases hvs : (s t).regs ⟨ins.src, hsrcLt⟩ = 0 <;> simp [hvs, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAluSpec.1, sub_self]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero]
      · simp only [h, ite_true, ite_false, Nat.reduceEqDiff, zero_mul, one_mul, zero_add, add_zero] at hAluSpec ⊢
        rw [hAux_cell, hAluSpec]
        simp only [h, OP_EQZ, OP_JNZ, OP_SHR2, OP_MIX, show ((12 == 7) || (12 == 8)) = false by decide,
                   show (12 == 11) = false by decide, show (12 == 12) = true by decide,
                   Bool.false_eq_true, ite_false, ite_true, cube_sq_mul_eq_sbox7, add_comm, add_sub_cancel, sub_self]
    · -- C2: (isZop * valSrc) * isZero = 0
      rw [hValSrc_cell, hIsZero_cell]
      by_cases hz : ins.op = 7 ∨ ins.op = 8
      · by_cases hvs : (s t).regs ⟨ins.src, hsrcLt⟩ = 0
        · rw [hvs, mul_zero, zero_mul]
        · simp [hvs, mul_zero]
      · have h7 : 7 ≠ ins.op := fun h => hz (Or.inl h.symm)
        have h8 : 8 ≠ ins.op := fun h => hz (Or.inr h.symm)
        rw [if_neg h7, if_neg h8, add_zero, zero_mul, zero_mul]
    · -- C3: isZop * (valSrc * aux - (1 - isZero)) = 0
      rw [hValSrc_cell, hAux_cell, hIsZero_cell]
      by_cases hz : ins.op = 7 ∨ ins.op = 8
      · have hizop : (ins.op == OP_EQZ || ins.op == OP_JNZ) = true := by
          rcases hz with h | h <;> simp [h, OP_EQZ, OP_JNZ]
        by_cases hvs : (s t).regs ⟨ins.src, hsrcLt⟩ = 0
        · simp only [hizop, hvs, beq_self_eq_true, Bool.true_and, ite_true, zero_mul, sub_self, mul_zero]
        · simp only [hizop, show ((s t).regs ⟨ins.src, hsrcLt⟩ == 0) = false from beq_false_of_ne hvs,
                     Bool.and_false, Bool.false_eq_true, ite_true, ite_false, sub_zero,
                     mul_inv_cancel hvs, sub_self, mul_zero]
      · have h7 : 7 ≠ ins.op := fun h => hz (Or.inl h.symm)
        have h8 : 8 ≠ ins.op := fun h => hz (Or.inr h.symm)
        rw [if_neg h7, if_neg h8, add_zero, zero_mul]
    · -- C4: isOp[10] * valSrc = 0
      by_cases h10 : 10 = ins.op
      · rw [if_pos h10, one_mul, hValSrc_cell]
        have h10' : ins.op = 10 := h10.symm
        simp only [h10'] at hAluSpec; exact hAluSpec.2
      · rw [if_neg h10, zero_mul]
    · -- C5: isOp[11] * (aux - dShr * (dShr - 1)) = 0
      by_cases h11 : 11 = ins.op
      · have h11' : ins.op = 11 := h11.symm
        rw [hAux_cell, hValSrc_cell]
        have hres : tr t ⟨29, by decide⟩ = resAt t := rfl
        rw [hres]
        simp only [h11', OP_EQZ, OP_JNZ, OP_SHR2, show ((11 == 7) || (11 == 8)) = false by decide,
                   beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, sub_self, mul_zero]
      · rw [if_neg h11, zero_mul]
    · -- C6: ((isOp[11] * aux) * (dShr - 2)) * (dShr - 3) = 0
      by_cases h11 : 11 = ins.op
      · have h11' : ins.op = 11 := h11.symm
        rw [if_pos h11, one_mul, hAux_cell, hValSrc_cell]
        have hres : tr t ⟨29, by decide⟩ = resAt t := rfl
        rw [hres]
        simp only [h11', OP_EQZ, OP_JNZ, OP_SHR2, show ((11 == 7) || (11 == 8)) = false by decide,
                   beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
        have hresVal : resAt t = Fp.ofNat (((s t).regs ⟨ins.src, hsrcLt⟩).val / 4) := by
          simp only [h11'] at hAluSpec; exact hAluSpec
        rw [hresVal]
        let v := (s t).regs ⟨ins.src, hsrcLt⟩
        have hd_eq : v - Fp.ofNat (v.val / 4) * Fp.ofNat 4 = Fp.ofNat (v.val % 4) := by
          have hadd : Fp.ofNat (v.val / 4) * Fp.ofNat 4 + Fp.ofNat (v.val % 4) = v := by
            rw [← ofNat_mul, ← ofNat_add, Nat.mul_comm, Nat.div_add_mod, ofNat_val_eq]
          have := congrArg (· - Fp.ofNat (v.val / 4) * Fp.ofNat 4) hadd
          dsimp only at this
          rw [add_comm, add_sub_cancel] at this
          exact this.symm
        rw [hd_eq]
        have hrem4 : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
        apply (shr2_rem_constraint_iff _).mpr
        rcases hrem4 with hr | hr | hr | hr <;> rw [hr]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [if_neg h11, zero_mul, zero_mul, zero_mul]
    · -- C7: isOp[12] * (aux - t3) = 0
      by_cases h12 : 12 = ins.op
      · have h12' : ins.op = 12 := h12.symm
        rw [hAux_cell, hValDst_cell, hValSrc_cell]
        have himm : tr t ⟨26, by decide⟩ = ins.imm := rfl
        rw [himm]
        simp only [h12', OP_EQZ, OP_JNZ, OP_SHR2, OP_MIX, show ((12 == 7) || (12 == 8)) = false by decide,
                   show (12 == 11) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                   ite_false, ite_true, sub_self, mul_zero]
      · rw [if_neg h12, zero_mul]
    · -- C8: (1 - usesAux) * aux = 0
      by_cases hu : ins.op = 7 ∨ ins.op = 8 ∨ ins.op = 11 ∨ ins.op = 12
      · have hsum : ((if 7 = ins.op then (1 : Fp) else 0) + (if 8 = ins.op then 1 else 0)) +
            (if 11 = ins.op then 1 else 0) + (if 12 = ins.op then 1 else 0) = 1 := by
          rcases hu with h | h | h | h <;> rw [h] <;> decide
        rw [hsum, sub_self, zero_mul]
      · rw [hAux_cell]
        have h7 : ins.op ≠ 7 := fun h => hu (Or.inl h)
        have h8 : ins.op ≠ 8 := fun h => hu (Or.inr (Or.inl h))
        have h11 : ins.op ≠ 11 := fun h => hu (Or.inr (Or.inr (Or.inl h)))
        have h12 : ins.op ≠ 12 := fun h => hu (Or.inr (Or.inr (Or.inr h)))
        simp only [OP_EQZ, OP_JNZ, OP_SHR2, OP_MIX, beq_false_of_ne h7, beq_false_of_ne h8,
                   beq_false_of_ne h11, beq_false_of_ne h12, Bool.or_self, Bool.false_eq_true,
                   ite_false, mul_zero]
    · -- C9: (1 - isZop) * isZero = 0
      by_cases hz : ins.op = 7 ∨ ins.op = 8
      · have hsum : (if 7 = ins.op then (1 : Fp) else 0) + (if 8 = ins.op then 1 else 0) = 1 := by
          rcases hz with h | h <;> rw [h] <;> decide
        rw [hsum, sub_self, zero_mul]
      · rw [hIsZero_cell]
        have h7 : ins.op ≠ 7 := fun h => hz (Or.inl h)
        have h8 : ins.op ≠ 8 := fun h => hz (Or.inr h)
        simp only [OP_EQZ, OP_JNZ, beq_false_of_ne h7, beq_false_of_ne h8, Bool.or_self,
                   Bool.false_and, Bool.false_eq_true, ite_false, mul_zero]
    · -- C10: isZero * aux = 0
      rw [hIsZero_cell, hAux_cell]
      by_cases hz : (ins.op == OP_EQZ || ins.op == OP_JNZ) && ((s t).regs ⟨ins.src, hsrcLt⟩ == 0)
      · rcases Bool.and_eq_true_iff.mp hz with ⟨h1, h2⟩
        simp only [h1, h2, Bool.and_self, ite_true, mul_zero]
      · simp only [hz, Bool.false_eq_true, ite_false, zero_mul]
  · -- Group D (11 transition constraints, gated by `notLast`)
    unfold miniVmGrpD at hcD; dsimp only at hcD
    rw [isLast_eval t] at hcD
    by_cases ht63 : t.val = 63
    · rw [if_pos ht63, sub_self] at hcD
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hcD
      rcases hcD with ⟨_, _, rfl⟩ | rfl | rfl | rfl <;> exact zero_mul _
    · rw [if_neg ht63, sub_zero] at hcD
      have htLt : t.val < 63 := by have := t.isLt; omega
      have hmod : (t.val + 1) % 64 = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hsp := Classical.choose_spec (hsteps ⟨t.val, htLt⟩).2.2.2.2.2
      have hres_eq : resAt t = Classical.choose (hsteps ⟨t.val, htLt⟩).2.2.2.2.2 := by
        dsimp only [resAt]; simp only [htLt, dite_true]
      rcases hsp with ⟨_, hregs', hpc', hclk', hhalt'⟩
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hcD
      rcases hcD with ⟨k, _, rfl⟩ | rfl | rfl | rfl
      · -- Register transition `k < 8`
        rw [one_mul, hIsDst_getD k.val k.isLt]
        have hnxtk : nextRow tr t ⟨k.val, by omega⟩ = (s ⟨t.val + 1, by omega⟩).regs k := by
          unfold nextRow; simp only [hmod]; exact buildRow_reg _ _ _ k
        have hcolk : tr t ⟨k.val, by omega⟩ = (s t).regs k := buildRow_reg _ _ _ k
        have hres : tr t ⟨29, by decide⟩ = resAt t := rfl
        have hregs'' : (s ⟨t.val + 1, by omega⟩).regs = updateReg (s t).regs ins.dst (resAt t) := by
          cases t with
          | mk tv htv => rw [hres_eq]; exact hregs'
        rw [hnxtk, hcolk, hres, hregs'', updateReg]
        by_cases hk : k.val = ins.dst
        · rw [if_pos hk, if_pos hk, one_mul, add_comm, sub_add_cancel, sub_self]
        · rw [if_neg hk, if_neg hk, zero_mul, add_zero, sub_self]
      · -- PC transition
        rw [one_mul, hIsOp_getD 0 (by decide), hIsOp_getD 8 (by decide), hIsZero_cell]
        have hnxtPc : nextRow tr t ⟨8, by decide⟩ = Fp.ofNat (s ⟨t.val + 1, by omega⟩).pc := by
          unfold nextRow; simp only [hmod]; rfl
        have hcolPc : tr t ⟨8, by decide⟩ = Fp.ofNat (s t).pc := rfl
        have hcolImm : tr t ⟨26, by decide⟩ = ins.imm := rfl
        have hpc'' : (s ⟨t.val + 1, by omega⟩).pc =
            if ins.op = OP_HALT then (s t).pc
            else if ins.op = OP_JNZ ∧ (s t).regs ⟨ins.src, hsrcLt⟩ ≠ 0 then ins.imm.val
            else (s t).pc + 1 := by
          cases t with
          | mk tv htv => exact hpc'
        rw [hnxtPc, hcolPc, hcolImm, hpc'']
        by_cases hop0 : ins.op = OP_HALT
        · have h0 : 0 = ins.op := hop0.symm
          have h8 : 8 ≠ ins.op := by rw [hop0]; decide
          rw [if_pos hop0, if_pos h0, if_neg h8, add_sub_cancel, zero_mul, zero_mul, add_zero, sub_self]
        · have h0 : 0 ≠ ins.op := fun h => hop0 h.symm
          rw [if_neg hop0, if_neg h0, sub_zero]
          by_cases hop8 : ins.op = OP_JNZ
          · have h8 : 8 = ins.op := hop8.symm
            rw [if_pos h8, one_mul]
            have hizop : (ins.op == OP_EQZ || ins.op == OP_JNZ) = true := by simp [hop8, OP_JNZ]
            by_cases hvs : (s t).regs ⟨ins.src, hsrcLt⟩ = 0
            · rw [if_neg (fun ⟨_, h⟩ => h hvs)]
              simp only [hizop, hvs, beq_self_eq_true, Bool.true_and, ite_true, sub_self, zero_mul, add_zero,
                         ofNat_add, show Fp.ofNat 1 = 1 from rfl, sub_self]
            · rw [if_pos ⟨hop8, hvs⟩]
              simp only [hizop, show ((s t).regs ⟨ins.src, hsrcLt⟩ == 0) = false from beq_false_of_ne hvs,
                         Bool.and_false, Bool.false_eq_true, ite_false, sub_zero, one_mul, ofNat_val_eq]
              rw [add_comm (Fp.ofNat (s t).pc + 1), sub_add_cancel, sub_self]
          · have h8 : 8 ≠ ins.op := fun h => hop8 h.symm
            rw [if_neg h8, zero_mul, zero_mul, add_zero, if_neg (fun ⟨h, _⟩ => hop8 h),
                ofNat_add, show Fp.ofNat 1 = 1 from rfl, sub_self]
      · -- CLK transition
        rw [one_mul]
        have hnxtClk : nextRow tr t ⟨9, by decide⟩ = Fp.ofNat (s ⟨t.val + 1, by omega⟩).clk := by
          unfold nextRow; simp only [hmod]; rfl
        have hcolClk : tr t ⟨9, by decide⟩ = Fp.ofNat (s t).clk := rfl
        rw [hnxtClk, hcolClk, hclk', ofNat_add, show Fp.ofNat 1 = 1 from rfl, sub_self]
      · -- HALTED transition
        rw [one_mul, hIsOp_getD 0 (by decide)]
        have hnxtH : nextRow tr t ⟨10, by decide⟩ = ofBool (s ⟨t.val + 1, by omega⟩).halted := by
          unfold nextRow; simp only [hmod]; rfl
        have hhalt'' : (s ⟨t.val + 1, by omega⟩).halted = (ins.op == OP_HALT) := hhalt'
        rw [hnxtH, hhalt'']
        by_cases h0 : ins.op = OP_HALT
        · have h0' : 0 = ins.op := h0.symm
          rw [if_pos h0', h0]; simp only [OP_HALT, beq_self_eq_true, ofBool, ite_true, sub_self]
        · have h0' : 0 ≠ ins.op := fun h => h0 h.symm
          rw [if_neg h0', show (ins.op == OP_HALT) = false from beq_false_of_ne h0]
          simp only [ofBool, Bool.false_eq_true, ite_false, sub_self]
  · -- Group E (16 boundary constraints)
    unfold miniVmGrpE at hcE; dsimp only at hcE
    rw [isFirst_eval t, isLast_eval t] at hcE
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hcE
    rcases hcE with ((((⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨k, _, rfl⟩) | rfl)
    · -- isFirst * (r_k - stateIn_k)
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
        subst hteq
        rw [if_pos rfl, one_mul]
        dsimp only [tr]
        rw [buildRow_reg _ _ _ ⟨k.val, by omega⟩, hinit]
        simp [g1InitState, k.isLt, sub_self]
      · rw [if_neg ht0, zero_mul]
    · -- isFirst * r_{4+k}
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
        subst hteq
        rw [if_pos rfl, one_mul]
        dsimp only [tr]
        rw [buildRow_reg _ _ _ ⟨4 + k.val, by omega⟩, hinit]
        simp [g1InitState, show ¬ (4 + k.val < 4) by omega]
      · rw [if_neg ht0, zero_mul]
    · -- isFirst * pc
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
        subst hteq
        change (if (0 : Nat) = 0 then (1 : Fp) else 0) * Fp.ofNat (s ⟨0, by decide⟩).pc = 0
        rw [hinit]; simp only [g1InitState]; decide
      · rw [if_neg ht0, zero_mul]
    · -- isFirst * clk
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
        subst hteq
        change (if (0 : Nat) = 0 then (1 : Fp) else 0) * Fp.ofNat (s ⟨0, by decide⟩).clk = 0
        rw [hinit]; simp only [g1InitState]; decide
      · rw [if_neg ht0, zero_mul]
    · -- isFirst * halted
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by decide⟩ := Fin.ext ht0
        subst hteq
        change (if (0 : Nat) = 0 then (1 : Fp) else 0) * ofBool (s ⟨0, by decide⟩).halted = 0
        rw [hinit]; simp [g1InitState, ofBool, mul_zero]
      · rw [if_neg ht0, zero_mul]
    · -- isLast * (r_k - stateOut_k)
      by_cases ht63 : t.val = 63
      · have hteq : t = ⟨63, by decide⟩ := Fin.ext ht63
        subst hteq
        rw [if_pos rfl, one_mul]
        dsimp only [tr]
        rw [buildRow_reg _ _ _ ⟨k.val, by omega⟩, hout k, sub_self]
      · rw [if_neg ht63, zero_mul]
    · -- isLast * (1 - isOp[0])
      by_cases ht63 : t.val = 63
      · have hteq : t = ⟨63, by decide⟩ := Fin.ext ht63
        subst hteq
        have hop0 : 0 = ins.op := hop63.symm
        rw [if_pos rfl, one_mul, hIsOp_getD 0 (by decide), if_pos hop0, sub_self]
      · rw [if_neg ht63, zero_mul]

/-- **Completeness Theorem for `minivm-v2` (`G1 ⇒ AIR`):**
    For ANY canonical `G1` program `prog`, `stateIn`, `stateOut`, and witness stream `wits` with
    `G1Run prog stateIn stateOut wits`, there exists a 64×32 Goldilocks trace satisfying ALL 62
    `minivm-v2` AIR constraints on every row `t ∈ {0..63}`! -/
theorem g1_exec_satisfies_air
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp) (wits : List Fp)
    (hrun : G1Run prog stateIn stateOut wits) :
    ∃ tr : Fin 64 → Fin 32 → Fp,
      MiniVmAirSatisfied tr (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut := by
  obtain ⟨tr, h⟩ := g1_exec_satisfies_air_exact prog hprog stateIn stateOut wits hrun
  exact ⟨tr, fun t => (h t).1⟩

end Air.MiniVmG1
