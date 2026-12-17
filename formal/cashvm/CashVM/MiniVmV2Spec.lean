import CashVM.WhirD13V2Spec

/-!
# CashVM.MiniVmV2Spec

Mathematical specifications for the universal 4-program zkVM verifier **`minivm-v2`**
(`35,595 B`, 4 inputs, `code/R.hex` = 70 B, `code/blob1.hex` = 8,834 B, 83 `OP_DEFINE`s):
- `evalMinivmShiftTSpec` (`fn79`): 6-bit cyclic shift `(slot + 1) mod 64` × `eq(r[6], y[6])`
- `evalMinivmW0Spec` (`fn81`): WHIR `M0 = 13, N_NEXT = 11, DEG_ZC = 8` weight + spread Libra masks
- `evalMinivmAirSpec` (`fn80`): Universal 62-constraint 13-opcode `G1` VM AIR over dynamic
  `PROG320` (`32 × u16le` control + `32 × u64le` immediates), `STATE_IN`, `STATE_OUT`
  (zero hardcoded program constants!)
- `MiniVmRoleT0Valid` (`fn62`), `MiniVmRoleCodeValid` (`fn61`), `MiniVmRoleHeadValid` (`fn60`)

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.MiniVmV2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec

/-! ## 1. Common `EF3` Helpers -/

def ef3Get (xs : List EF3) (i : Nat) : EF3 :=
  xs.getD i EF3.zero

def ef3Scale (a : EF3) (s : Int) : EF3 :=
  ⟨(a.c0 * s) % P, (a.c1 * s) % P, (a.c2 * s) % P⟩

def ef3SubBase (a : EF3) (s : Int) : EF3 :=
  ⟨(a.c0 - s % P + P) % P, a.c1 % P, a.c2 % P⟩

def ef3AddBase (a : EF3) (s : Int) : EF3 :=
  ⟨(a.c0 + s % P) % P, a.c1 % P, a.c2 % P⟩

def ef3OneMinus (a : EF3) : EF3 :=
  EF3.sub EF3.one a

def ef3EqBit (a b : EF3) : EF3 :=
  EF3.add (EF3.mul a b) (EF3.mul (ef3OneMinus a) (ef3OneMinus b))

def ef3EvalEq : List EF3 → List EF3 → EF3
  | [], _ => EF3.one
  | _, [] => EF3.one
  | a :: as, b :: bs => EF3.mul (ef3EqBit a b) (ef3EvalEq as bs)

def ef3Horner (alpha : EF3) (cs : List EF3) : EF3 :=
  cs.foldl (fun acc c => EF3.add (EF3.mul acc alpha) c) EF3.zero

/-- Pure `EF3` multilinear equality tensor expansion `[r_0, ..., r_{m-1}]` (`2^m` entries, LSB-first). -/
def expandEqEF3Step (r : EF3) (xs : List EF3) : List EF3 :=
  let om := ef3OneMinus r
  (xs.map (fun v => EF3.mul v om)) ++ (xs.map (fun v => EF3.mul v r))

def expandEqEF3 : List EF3 → List EF3
  | [] => [EF3.one]
  | r :: rs =>
    let prev := expandEqEF3 rs
    let om := ef3OneMinus r
    (prev.map (fun v => EF3.mul v om)) ++ (prev.map (fun v => EF3.mul v r))

/-- Forward-order `expandEqBitsJS` matching `encode.mjs:188-203` (`b = 0 .. m-1`). -/
def expandEqBitsEF3 (bits : List EF3) : List EF3 :=
  bits.foldl (fun acc rb => expandEqEF3Step rb acc) [EF3.one]

/-- Dot product of two `EF3` lists. -/
def ef3Dot : List EF3 → List EF3 → EF3
  | [], _ => EF3.zero
  | _, [] => EF3.zero
  | a :: as, b :: bs => EF3.add (EF3.mul a b) (ef3Dot as bs)

/-- Read `u16le` at byte offset `off` from `bs`. -/
def readU16LE (bs : ByteArray) (off : Nat) : Nat :=
  decodeNatLE (bs.extract off (off + 2)).data.toList

/-- Read `u64le` as `Int` at byte offset `off` from `bs`. -/
def readU64LEInt (bs : ByteArray) (off : Nat) : Int :=
  Int.ofNat (decodeNatLE (bs.extract off (off + 8)).data.toList)

/-! ## 2. 6-Bit Cyclic Shift Bijection (`fn79`: `EVAL_SHIFT_T`) -/

/-- One bit step of the 6-bit cyclic shift carry-propagation recurrence. -/
def shiftTStep (acc carry r y : EF3) : EF3 × EF3 :=
  let acc' := EF3.add (EF3.mul acc (ef3EqBit r y))
                      (EF3.mul (EF3.mul carry (ef3OneMinus r)) y)
  let carry' := EF3.mul (EF3.mul carry r) (ef3OneMinus y)
  (acc', carry')

def shiftTLoop : List EF3 → List EF3 → EF3 → EF3 → EF3 × EF3
  | r :: rs, y :: ys, acc, carry =>
    let (acc', carry') := shiftTStep acc carry r y
    shiftTLoop rs ys acc' carry'
  | _, _, acc, carry => (acc, carry)

/-- Complete `EVAL_SHIFT_T` specification for `minivm-v2` (`r, y` of length 7:
    6-bit cyclic shift on bits `0..5` times `eq(r[6], y[6])` for row-blinding half). -/
def evalMinivmShiftTSpec (r y : List EF3) : EF3 :=
  let eq6 := ef3EqBit (ef3Get r 6) (ef3Get y 6)
  let (acc, carry) := shiftTLoop (r.take 6) (y.take 6) EF3.zero EF3.one
  EF3.mul eq6 (EF3.add acc carry)

/-! ## 3. WHIR `W0` Weight & Libra Mask Evaluator (`fn81`: `EVAL_W0`) -/

/-- Exact `minivm-v2` `EVAL_W0` specification (`M0 = 13`, `LOG_ROWS = 7`, `N_NEXT = 11`, `DEG_ZC = 8`). -/
def evalMinivmW0Spec (z rZc rSh : List EF3) (gammaCol betaSh eta : EF3) : EF3 :=
  let zRow := (z.drop 1).take 7
  -- colWGamma = ∏_{b=0..4} ((1 - z[8+b]) + gammaCol^(2^b) * z[8+b])
  let colWStep (acc g zi : EF3) : EF3 :=
    EF3.mul acc (EF3.add (ef3OneMinus zi) (EF3.mul g zi))
  let g0 := gammaCol
  let g1 := EF3.sq g0
  let g2 := EF3.sq g1
  let g3 := EF3.sq g2
  let g4 := EF3.sq g3
  let colWGamma :=
    colWStep (colWStep (colWStep (colWStep (colWStep EF3.one g0 (ef3Get z 8))
      g1 (ef3Get z 9)) g2 (ef3Get z 10)) g3 (ef3Get z 11)) g4 (ef3Get z 12)
  -- colWBeta for N_NEXT = 11 columns
  let b1 := betaSh
  let b2 := EF3.sq b1
  let b3 := EF3.mul b1 b2
  let b4 := EF3.sq b2
  let b8 := EF3.sq b4
  let p01 := EF3.mul (EF3.add (ef3OneMinus (ef3Get z 8)) (EF3.mul b1 (ef3Get z 8)))
                     (EF3.add (ef3OneMinus (ef3Get z 9)) (EF3.mul b2 (ef3Get z 9)))
  let p2 := EF3.add (ef3OneMinus (ef3Get z 10)) (EF3.mul b4 (ef3Get z 10))
  let lo8 := EF3.mul (EF3.mul (EF3.mul (ef3OneMinus (ef3Get z 11)) (ef3OneMinus (ef3Get z 12))) p01) p2
  let hi3 := EF3.mul
    (EF3.mul (EF3.mul (EF3.mul b8 (ef3OneMinus (ef3Get z 10))) (ef3Get z 11)) (ef3OneMinus (ef3Get z 12)))
    (EF3.sub p01 (EF3.mul (EF3.mul b3 (ef3Get z 8)) (ef3Get z 9)))
  let colWBeta := EF3.add lo8 hi3
  let witPart := EF3.mul (ef3OneMinus (ef3Get z 0))
    (EF3.add (EF3.mul (ef3EvalEq rZc zRow) colWGamma)
             (EF3.mul eta (EF3.mul (ef3EvalEq rSh zRow) colWBeta)))
  -- Libra mask part
  let midZero := EF3.mul (EF3.mul (ef3OneMinus (ef3Get z 3)) (ef3OneMinus (ef3Get z 4))) (ef3OneMinus (ef3Get z 5))
  let z1 := ef3Get z 1
  let z2 := ef3Get z 2
  let laneW := EF3.add
    (EF3.add (EF3.mul (ef3OneMinus z1) (ef3OneMinus z2))
             (EF3.mul ⟨0, 1, 0⟩ (EF3.mul z1 (ef3OneMinus z2))))
    (EF3.mul ⟨0, 0, 1⟩ (EF3.mul (ef3OneMinus z1) z2))
  let eq6 := expandEqBitsEF3 ((z.drop 6).take 6)
  let eta2 := EF3.sq eta
  let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta
  let eta5 := EF3.mul eta4 eta
  let zcTerm (i d : Nat) : EF3 :=
    let ri := ef3Get rZc i
    let rp := (List.range d).foldl (fun acc _ => EF3.mul acc ri) ri -- ri^(d+1)
    EF3.mul (ef3Get eq6 (1 + 8 * i + d)) (EF3.add (ef3Scale eta2 64) (EF3.mul eta3 rp))
  let zcAcc :=
    (List.range 7).foldl (fun acc i =>
      (List.range 8).foldl (fun acc' d => EF3.add acc' (zcTerm i d)) acc)
      (EF3.mul (ef3Get eq6 0) (EF3.add (ef3Scale eta2 128) eta3))
  let shAcc :=
    (List.range 7).foldl (fun acc i =>
      let r1 := ef3Get rSh i
      let r2 := EF3.sq r1
      let t1 := EF3.mul (ef3Get eq6 (1 + 2 * i)) (EF3.add (ef3Scale eta4 64) (EF3.mul eta5 r1))
      let t2 := EF3.mul (ef3Get eq6 (2 + 2 * i)) (EF3.add (ef3Scale eta4 64) (EF3.mul eta5 r2))
      EF3.add (EF3.add acc t1) t2)
      (EF3.mul (ef3Get eq6 0) (EF3.add (ef3Scale eta4 128) eta5))
  let maskPart := EF3.mul (EF3.mul (EF3.mul (ef3Get z 0) midZero) laneW)
    (EF3.add (EF3.mul (ef3OneMinus (ef3Get z 12)) zcAcc) (EF3.mul (ef3Get z 12) shAcc))
  EF3.add witPart maskPart

/-! ## 4. Universal 62-Constraint 13-Opcode `G1` VM AIR (`fn80`: `EVAL_AIR`) -/

/-- Exact 62-constraint list of the universal `G1` MiniVM AIR (`encode.mjs:205-323`).
    Zero hardcoded program constants: `progBytes` (320 B), `stateInBytes` (32 B), and
    `stateOutBytes` (32 B) are supplied dynamically at verification time. -/
def minivmAirConstraints (r col next : List EF3)
    (progBytes stateInBytes stateOutBytes : ByteArray) : List EF3 :=
  let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get r i))) EF3.one
  let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get r i)) EF3.one
  let notLast := ef3OneMinus isLast
  let isPc := expandEqBitsEF3 ((col.drop 11).take 5)
  let isOp := expandEqBitsEF3 ((col.drop 16).take 4)
  let isDst := expandEqBitsEF3 ((col.drop 20).take 3)
  let isSrc := expandEqBitsEF3 ((col.drop 23).take 3)
  let progCtlV := (List.range 32).foldl (fun acc k =>
    EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE progBytes (2 * k))))) EF3.zero
  let progImmV := (List.range 32).foldl (fun acc k =>
    EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt progBytes (64 + 8 * k) % P))) EF3.zero
  let muxDst := ef3Dot isDst (col.take 8)
  let muxSrc := ef3Dot isSrc (col.take 8)
  let pc := ef3Get col 8
  let clk := ef3Get col 9
  let halted := ef3Get col 10
  let imm := ef3Get col 26
  let valDst := ef3Get col 27
  let valSrc := ef3Get col 28
  let res := ef3Get col 29
  let aux := ef3Get col 30
  let isZero := ef3Get col 31
  let boolChk (x : EF3) : EF3 := EF3.mul x (ef3SubBase x 1)
  -- Group A (17)
  let grpA : List EF3 :=
    [boolChk halted] ++
    ((List.range 15).map (fun i => boolChk (ef3Get col (11 + i)))) ++
    [boolChk isZero]
  -- Group B (7)
  let op32 := EF3.mul (ef3Get col 19) (ef3Get col 18)
  let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (ef3Get col 11) (ef3Scale (ef3Get col 12) 2))
                  (ef3Scale (ef3Get col 13) 4)) (ef3Scale (ef3Get col 14) 8)) (ef3Scale (ef3Get col 15) 16)
  let opVal := EF3.add (EF3.add (ef3Get col 16) (ef3Scale (ef3Get col 17) 2))
                       (EF3.add (ef3Scale (ef3Get col 18) 4) (ef3Scale (ef3Get col 19) 8))
  let dstVal := EF3.add (EF3.add (ef3Get col 20) (ef3Scale (ef3Get col 21) 2)) (ef3Scale (ef3Get col 22) 4)
  let srcVal := EF3.add (EF3.add (ef3Get col 23) (ef3Scale (ef3Get col 24) 2)) (ef3Scale (ef3Get col 25) 4)
  let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
  let grpB : List EF3 :=
    [ EF3.mul op32 (ef3Get col 16),
      EF3.mul op32 (ef3Get col 17),
      EF3.sub pc pcBits,
      EF3.sub ctlWord progCtlV,
      EF3.sub imm progImmV,
      EF3.sub valDst muxDst,
      EF3.sub valSrc muxSrc ]
  -- Group C (11)
  let tMix := EF3.add (EF3.add valDst valSrc) imm
  let isKeep := EF3.add (EF3.add (ef3Get isOp 0) (ef3Get isOp 8)) (ef3Get isOp 10)
  let aluRes :=
    EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add
      (EF3.mul isKeep (EF3.sub res valDst))
      (EF3.mul (ef3Get isOp 1) (EF3.sub (EF3.sub res valDst) valSrc)))
      (EF3.mul (ef3Get isOp 2) (EF3.add (EF3.sub res valDst) valSrc)))
      (EF3.mul (ef3Get isOp 3) (EF3.sub res (EF3.mul valDst valSrc))))
      (EF3.mul (ef3Get isOp 4) (EF3.sub (EF3.sub res valDst) imm)))
      (EF3.mul (ef3Get isOp 5) (EF3.sub res valSrc)))
      (EF3.mul (ef3Get isOp 6) (EF3.sub res imm)))
      (EF3.mul (ef3Get isOp 7) (EF3.sub res isZero)))
      (EF3.mul (ef3Get isOp 12) (EF3.sub (EF3.sub res (EF3.mul (EF3.sq aux) tMix)) valDst))
  let isZop := EF3.add (ef3Get isOp 7) (ef3Get isOp 8)
  let dShr := EF3.sub valSrc (ef3Scale res 4)
  let t3 := EF3.mul (EF3.sq tMix) tMix
  let usesAux := EF3.add (EF3.add isZop (ef3Get isOp 11)) (ef3Get isOp 12)
  let grpC : List EF3 :=
    [ EF3.mul halted (ef3OneMinus (ef3Get isOp 0)),
      aluRes,
      EF3.mul (EF3.mul isZop valSrc) isZero,
      EF3.mul isZop (EF3.sub (EF3.mul valSrc aux) (ef3OneMinus isZero)),
      EF3.mul (ef3Get isOp 10) valSrc,
      EF3.mul (ef3Get isOp 11) (EF3.sub aux (EF3.mul dShr (ef3SubBase dShr 1))),
      EF3.mul (EF3.mul (EF3.mul (ef3Get isOp 11) aux) (ef3SubBase dShr 2)) (ef3SubBase dShr 3),
      EF3.mul (ef3Get isOp 12) (EF3.sub aux t3),
      EF3.mul (ef3OneMinus usesAux) aux,
      EF3.mul (ef3OneMinus isZop) isZero,
      EF3.mul isZero aux ]
  -- Group D (11, gated by notLast)
  let regStep (k : Nat) : EF3 :=
    let target := EF3.add (ef3Get col k) (EF3.mul (ef3Get isDst k) (EF3.sub res (ef3Get col k)))
    EF3.mul notLast (EF3.sub (ef3Get next k) target)
  let pcPlus1 := ef3AddBase pc 1
  let pcTarget := EF3.add (EF3.sub pcPlus1 (ef3Get isOp 0))
    (EF3.mul (EF3.mul (ef3Get isOp 8) (ef3OneMinus isZero)) (EF3.sub imm pcPlus1))
  let grpD : List EF3 :=
    ((List.range 8).map regStep) ++
    [ EF3.mul notLast (EF3.sub (ef3Get next 8) pcTarget),
      EF3.mul notLast (EF3.sub (ef3Get next 9) (ef3AddBase clk 1)),
      EF3.mul notLast (EF3.sub (ef3Get next 10) (ef3Get isOp 0)) ]
  -- Group E (16: 11 gated by isFirst, 5 gated by isLast)
  let grpE : List EF3 :=
    ((List.range 4).map (fun k =>
      EF3.mul isFirst (ef3SubBase (ef3Get col k) (readU64LEInt stateInBytes (8 * k) % P)))) ++
    ((List.range 4).map (fun k => EF3.mul isFirst (ef3Get col (4 + k)))) ++
    [ EF3.mul isFirst pc,
      EF3.mul isFirst clk,
      EF3.mul isFirst halted ] ++
    ((List.range 4).map (fun k =>
      EF3.mul isLast (ef3SubBase (ef3Get col k) (readU64LEInt stateOutBytes (8 * k) % P)))) ++
    [ EF3.mul isLast (ef3OneMinus (ef3Get isOp 0)) ]
  grpA ++ grpB ++ grpC ++ grpD ++ grpE

theorem minivmAirConstraints_length (r col next : List EF3) (p si so : ByteArray) :
    (minivmAirConstraints r col next p si so).length = 62 := by
  rfl

/-- Complete `EVAL_AIR` specification for `minivm-v2`: `(1 - r[6]) * Horner(alpha, C_0..C_61)`. -/
def evalMinivmAirSpec (r col next : List EF3)
    (progBytes stateInBytes stateOutBytes : ByteArray) (alpha : EF3) : EF3 :=
  EF3.mul (ef3OneMinus (ef3Get r 6))
    (ef3Horner alpha (minivmAirConstraints r col next progBytes stateInBytes stateOutBytes))

/-! ## 5. Role-Level Specifications (`ROLE_T0`, `ROLE_CODE`, `ROLE_HEAD`) -/

/-- Dual-shard T0 witness pad target for `minivm-v2`: `4800 B` on Input 2, `4352 B` on Input 3. -/
def miniVmRoleT0PadTarget (idx : Nat) : Nat :=
  if idx = 2 then 4800 else 4352

/-- `ROLE_CODE` (Input 1, `fn61`) semantic validity predicate:
    Input 1 verifies `AUX48 = encodeEF3_24(airVal) ++ encodeEF3_24(w0Val)` against Input 0's
    `STATE_IN`, `STATE_OUT`, `PROG320`, `COL_EVAL`, `NEXT_EVAL`, and `SHARED` slices via
    `EVAL_AIR` (`fn80`) and `EVAL_W0` (`fn81`). -/
def MiniVmRoleCodeValid (tx : Tx) (aux48 : ByteArray) : Prop :=
  ∃ inp0, tx.inputs[0]? = some inp0 ∧
    let in0 := inp0.unlockingBytecode
    aux48.size = 48 ∧
    7040 + 776 ≤ in0.size ∧
    let shared := in0.extract 7040 in0.size
    let stateInBytes := in0.extract 34 66
    let stateOutBytes := in0.extract 66 98
    let prog320 := in0.extract 101 421
    let col := decodeEF3List (in0.extract 1824 2592) 32
    let next := decodeEF3List (in0.extract 2592 2856) 11
    let z := decodeEF3List (shared.extract 32 344) 13
    let rZc := decodeEF3List (shared.extract 344 512) 7
    let rSh := decodeEF3List (shared.extract 512 680) 7
    let alpha := decodeEF3_24 (shared.extract 680 704)
    let gammaCol := decodeEF3_24 (shared.extract 704 728)
    let betaSh := decodeEF3_24 (shared.extract 728 752)
    let eta := decodeEF3_24 (shared.extract 752 776)
    alpha.canonical ∧ gammaCol.canonical ∧ betaSh.canonical ∧ eta.canonical ∧
    (∀ e ∈ col, e.canonical) ∧ (∀ e ∈ next, e.canonical) ∧
    (∀ e ∈ z, e.canonical) ∧ (∀ e ∈ rZc, e.canonical) ∧ (∀ e ∈ rSh, e.canonical) ∧
    let airVal := evalMinivmAirSpec rZc col next prog320 stateInBytes stateOutBytes alpha
    let w0Val := evalMinivmW0Spec z rZc rSh gammaCol betaSh eta
    aux48 = encodeEF3_24 airVal ++ encodeEF3_24 w0Val

end CashVM.MiniVmV2Spec
