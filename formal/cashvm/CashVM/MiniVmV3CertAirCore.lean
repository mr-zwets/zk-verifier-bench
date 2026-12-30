import CashVM.MiniVmV3CertAirHelpers

/-!
# CashVM.MiniVmV3CertAirCore

Core specifications, fast chunk-indexing lemmas (`mv3Fn83_op_c0..c24`), pure algebraic
& Hoare-step helpers, and direct certification of the **70-byte `ROLE_HEAD` (`fn87`)
22-digit-check loop** (`mv3FnBody_87.extract 361 431`, 47 ops) for shipped `minivm-v3/code/blob1.hex`.

Together with `CashVM.MiniVmV3CertAir` (`cert_mv3_fn83_EVAL_AIR`, 985 ops, constraints `0..61`),
this certifies the **exact 84-constraint Horner polynomial** (`minivmV3AirConstraintsEF3`)
evaluated by shipped `minivm-v3` on-chain bytecode.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 0: Exact 84-Constraint `minivm-v3` AIR Specification in `EF3` -/

/-- `(7^22 - 1) / 2 mod P = 1954910524291494024` (embedded 8-byte LE constant in `EVAL_AIR`). -/
def mv3ShrHalf7ModP : Int := 1954910524291494024

/-- `Q - 7^22 = 701864968770658031` (`SHR_WB`, embedded 8-byte LE constant in `EVAL_AIR`). -/
def mv3ShrWB : Int := 701864968770658031

/-- Base-7 Horner accumulation `x_0 + 7 * (x_1 + 7 * (...))` in `EF3`. -/
def digitHornerEF3 (xs : List EF3) : EF3 :=
  xs.foldr (fun x acc => EF3.add (EF3.scale acc 7) x) EF3.zero

/-- `SHR2` quotient expression in `EF3`:
    `digitHornerEF3 dig + ((7^22 - 1)/2 mod P) + isZero * (aux + SHR_WB)`. -/
def shrQuotEF3 (digL : List EF3) (aux isZero : EF3) : EF3 :=
  EF3.add (ef3AddBase (digitHornerEF3 digL) mv3ShrHalf7ModP)
    (EF3.mul isZero (ef3AddBase aux mv3ShrWB))

/-- Single digit-range polynomial `x * ((x * (x^2 - 7))^2 - 36)` in `EF3`
    (vanishes iff `x ∈ {-3, -2, -1, 0, 1, 2, 3}` in `F_p`). -/
def digitChkEF3 (x : EF3) : EF3 :=
  let y := EF3.mul (ef3SubBase (EF3.mul x x) 7) x
  EF3.mul x (ef3SubBase (EF3.mul y y) 36)

/-- **Exact 62-constraint `EVAL_AIR` list (`mv3FnBody_83`, constraints `0..61`)**:
    Groups A (17), B (7), C_v3 (11, with exact `SHR2` range/quotient link), D (11, gated by `notLast`),
    E1 (11, gated by `isFirst`), E2 (5, gated by `isLast`). -/
def minivmV3Air62ConstraintsEF3 (rL colL digL nextL : List EF3)
    (prog320 stateIn stateOut : ByteArray) : List EF3 :=
  let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get rL i))) EF3.one
  let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
  let notLast := ef3OneMinus isLast
  let isPc := expandEqBitsEF3 ((colL.drop 11).take 5)
  let progCtlV := (List.range 32).foldl
    (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k))))) EF3.zero
  let progImmV := (List.range 32).foldl
    (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P))) EF3.zero
  let isOp := expandEqBitsEF3 ((colL.drop 16).take 4)
  let isDst := expandEqBitsEF3 ((colL.drop 20).take 3)
  let isSrc := expandEqBitsEF3 ((colL.drop 23).take 3)
  let muxDst := ef3Dot isDst (colL.take 8)
  let muxSrc := ef3Dot isSrc (colL.take 8)
  let halted := ef3Get colL 10
  let imm := ef3Get colL 26
  let valDst := ef3Get colL 27
  let valSrc := ef3Get colL 28
  let res := ef3Get colL 29
  let aux := ef3Get colL 30
  let isZero := ef3Get colL 31
  let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (ef3Get colL 11) (ef3Scale (ef3Get colL 12) 2))
                  (ef3Scale (ef3Get colL 13) 4)) (ef3Scale (ef3Get colL 14) 8)) (ef3Scale (ef3Get colL 15) 16)
  let opVal := EF3.add (EF3.add (ef3Get colL 16) (ef3Scale (ef3Get colL 17) 2))
                  (EF3.add (ef3Scale (ef3Get colL 18) 4) (ef3Scale (ef3Get colL 19) 8))
  let dstVal := EF3.add (EF3.add (ef3Get colL 20) (ef3Scale (ef3Get colL 21) 2)) (ef3Scale (ef3Get colL 22) 4)
  let srcVal := EF3.add (EF3.add (ef3Get colL 23) (ef3Scale (ef3Get colL 24) 2)) (ef3Scale (ef3Get colL 25) 4)
  let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
  let op32 := EF3.mul (ef3Get colL 19) (ef3Get colL 18)
  let isKeep := EF3.add (EF3.add (ef3Get isOp 0) (ef3Get isOp 8)) (ef3Get isOp 10)
  let tMix := EF3.add (EF3.add valDst valSrc) imm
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
  let uShr := ef3SubBase dShr 2
  let t3 := EF3.mul (EF3.sq tMix) tMix
  let grpA : List EF3 :=
    (List.range 16).map (fun i => EF3.mul (ef3Get colL (10 + i)) (ef3SubBase (ef3Get colL (10 + i)) 1)) ++
    [EF3.mul isZero (ef3SubBase isZero 1)]
  let grpB : List EF3 :=
    [ EF3.mul op32 (ef3Get colL 16), EF3.mul op32 (ef3Get colL 17),
      EF3.sub (ef3Get colL 8) pcBits, EF3.sub ctlWord progCtlV, EF3.sub imm progImmV,
      EF3.sub valDst muxDst, EF3.sub valSrc muxSrc ]
  let grpC : List EF3 :=
    [ EF3.mul halted (ef3OneMinus (ef3Get isOp 0)),
      aluRes,
      EF3.mul (EF3.mul isZop valSrc) isZero,
      EF3.mul isZop (EF3.sub (EF3.mul valSrc aux) (ef3OneMinus isZero)),
      EF3.mul (ef3Get isOp 10) valSrc,
      EF3.mul (ef3Get isOp 11) (EF3.add (ef3Scale aux 6) (EF3.mul uShr (ef3SubBase (EF3.sq uShr) 1))),
      EF3.mul (EF3.mul (ef3Get isOp 11) aux) dShr,
      EF3.mul (ef3Get isOp 12) (EF3.sub aux t3),
      EF3.mul (ef3OneMinus (EF3.add (EF3.add isZop (ef3Get isOp 11)) (ef3Get isOp 12))) aux,
      EF3.mul (ef3OneMinus (EF3.add isZop (ef3Get isOp 11))) isZero,
      EF3.mul (ef3Get isOp 11) (EF3.sub res (shrQuotEF3 digL aux isZero)) ]
  let grpD : List EF3 :=
    ((List.range 8).map (fun k =>
        let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDst k) (EF3.sub res (ef3Get colL k)))
        EF3.sub (ef3Get nextL k) target) ++
     [ EF3.sub (ef3Get nextL 8)
         (EF3.add (EF3.sub (ef3AddBase (ef3Get colL 8) 1) (ef3Get isOp 0))
           (EF3.mul (EF3.mul (ef3Get isOp 8) (ef3OneMinus isZero)) (EF3.sub imm (ef3AddBase (ef3Get colL 8) 1)))),
       EF3.sub (ef3Get nextL 9) (ef3AddBase (ef3Get colL 9) 1),
       EF3.sub (ef3Get nextL 10) (ef3Get isOp 0) ]).map (EF3.mul notLast)
  let grpE : List EF3 :=
    ((List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateIn (8 * k) % P)) ++
     (List.range 7).map (fun i => ef3Get colL (4 + i))).map (EF3.mul isFirst)
  let grpF : List EF3 :=
    ((List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateOut (8 * k) % P)) ++
     [ef3OneMinus (ef3Get isOp 0)]).map (EF3.mul isLast)
  grpA ++ grpB ++ grpC ++ grpD ++ grpE ++ grpF

/-- **Full 84-constraint `minivm-v3` AIR list**: `62` constraints from `EVAL_AIR` (`mv3FnBody_83`)
    followed by `22` digit-range constraints from `ROLE_HEAD` (`mv3FnBody_87.extract 361 431`). -/
def minivmV3Air84ConstraintsEF3 (rL colL digL nextL : List EF3)
    (prog320 stateIn stateOut : ByteArray) : List EF3 :=
  minivmV3Air62ConstraintsEF3 rL colL digL nextL prog320 stateIn stateOut ++
  (List.range 22).map (fun i => digitChkEF3 (ef3Get digL i))

/-- Exact 62-constraint Horner evaluation produced by `mv3FnBody_83` (`EVAL_AIR`). -/
def evalMinivmV3Air62Spec (rL colL digL nextL : List EF3)
    (prog320 stateIn stateOut : ByteArray) (alpha : EF3) : EF3 :=
  ef3Horner alpha (minivmV3Air62ConstraintsEF3 rL colL digL nextL prog320 stateIn stateOut)

/-- Exact 84-constraint Horner evaluation produced by `EVAL_AIR` (`mv3FnBody_83`) composed with
    the `ROLE_HEAD` 22-digit-check loop (`mv3FnBody_87.extract 361 431`). -/
def evalMinivmV3Air84Spec (rL colL digL nextL : List EF3)
    (prog320 stateIn stateOut : ByteArray) (alpha : EF3) : EF3 :=
  ef3Horner alpha (minivmV3Air84ConstraintsEF3 rL colL digL nextL prog320 stateIn stateOut)

/-! ## Section 1: Fast Chunk Indexing Lemmas for `mv3FnOps_83` (985 ops) -/

theorem mv3Fn83_op_c0 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c0[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_0]; omega)]
  unfold mv3Fn_83__t1_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_0]; omega)]
  unfold mv3Fn_83__t0_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c0]; omega)]; rfl

theorem mv3Fn83_op_c1 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[40 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c1[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_0]; omega)]
  unfold mv3Fn_83__t1_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_0]; omega)]
  unfold mv3Fn_83__t0_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c0]; omega)]
  simp only [mv3Fn_83__sz_c0, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c2 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[80 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c2[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_0]; omega)]
  unfold mv3Fn_83__t1_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_0]; omega)]
  simp only [mv3Fn_83__sz_t0_0, show 80 + i - 80 = 0 + i by omega]
  unfold mv3Fn_83__t0_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c3 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[120 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c3[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_0]; omega)]
  unfold mv3Fn_83__t1_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_0]; omega)]
  simp only [mv3Fn_83__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_83__t0_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c2]; omega)]
  simp only [mv3Fn_83__sz_c2, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c4 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[160 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c4[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_0]; omega)]
  simp only [mv3Fn_83__sz_t1_0, show 160 + i - 160 = 0 + i by omega]
  unfold mv3Fn_83__t1_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_2]; omega)]
  unfold mv3Fn_83__t0_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c5 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[200 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c5[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_0]; omega)]
  simp only [mv3Fn_83__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_83__t1_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_2]; omega)]
  unfold mv3Fn_83__t0_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c4]; omega)]
  simp only [mv3Fn_83__sz_c4, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c6 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[240 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c6[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_0]; omega)]
  simp only [mv3Fn_83__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_83__t1_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_2]; omega)]
  simp only [mv3Fn_83__sz_t0_2, show 80 + i - 80 = 0 + i by omega]
  unfold mv3Fn_83__t0_3
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c6]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c7 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[280 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c7[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_0]; omega)]
  unfold mv3Fn_83__t2_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_0]; omega)]
  simp only [mv3Fn_83__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_83__t1_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_2]; omega)]
  simp only [mv3Fn_83__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_83__t0_3
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c6]; omega)]
  simp only [mv3Fn_83__sz_c6, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c8 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[320 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c8[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 320 + i - 320 = 0 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_2]; omega)]
  unfold mv3Fn_83__t1_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_4]; omega)]
  unfold mv3Fn_83__t0_4
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c8]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c9 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[360 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c9[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 360 + i - 320 = 40 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_2]; omega)]
  unfold mv3Fn_83__t1_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_4]; omega)]
  unfold mv3Fn_83__t0_4
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c8]; omega)]
  simp only [mv3Fn_83__sz_c8, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c10 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[400 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c10[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 400 + i - 320 = 80 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_2]; omega)]
  unfold mv3Fn_83__t1_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_4]; omega)]
  simp only [mv3Fn_83__sz_t0_4, show 80 + i - 80 = 0 + i by omega]
  unfold mv3Fn_83__t0_5
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c10]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c11 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[440 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c11[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 440 + i - 320 = 120 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_2]; omega)]
  unfold mv3Fn_83__t1_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_4]; omega)]
  simp only [mv3Fn_83__sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_83__t0_5
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c10]; omega)]
  simp only [mv3Fn_83__sz_c10, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c12 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[480 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c12[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 480 + i - 320 = 160 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_2]; omega)]
  simp only [mv3Fn_83__sz_t1_2, show 160 + i - 160 = 0 + i by omega]
  unfold mv3Fn_83__t1_3
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_6]; omega)]
  unfold mv3Fn_83__t0_6
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c12]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c13 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[520 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c13[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 520 + i - 320 = 200 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_2]; omega)]
  simp only [mv3Fn_83__sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_83__t1_3
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_6]; omega)]
  unfold mv3Fn_83__t0_6
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c12]; omega)]
  simp only [mv3Fn_83__sz_c12, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c14 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[560 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c14[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 560 + i - 320 = 240 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_2]; omega)]
  simp only [mv3Fn_83__sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_83__t1_3
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_6]; omega)]
  simp only [mv3Fn_83__sz_t0_6, show 80 + i - 80 = 0 + i by omega]
  unfold mv3Fn_83__t0_7
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c14]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c15 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[600 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c15[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t3_0]; omega)]
  unfold mv3Fn_83__t3_0
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_0]; omega)]
  simp only [mv3Fn_83__sz_t2_0, show 600 + i - 320 = 280 + i by omega]
  unfold mv3Fn_83__t2_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_2]; omega)]
  simp only [mv3Fn_83__sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_83__t1_3
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_6]; omega)]
  simp only [mv3Fn_83__sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_83__t0_7
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c14]; omega)]
  simp only [mv3Fn_83__sz_c14, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c16 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[640 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c16[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 640 + i - 640 = 0 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_4]; omega)]
  unfold mv3Fn_83__t1_4
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_8]; omega)]
  unfold mv3Fn_83__t0_8
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c16]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c17 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[680 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c17[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 680 + i - 640 = 40 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_4]; omega)]
  unfold mv3Fn_83__t1_4
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_8]; omega)]
  unfold mv3Fn_83__t0_8
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c16]; omega)]
  simp only [mv3Fn_83__sz_c16, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c18 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[720 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c18[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 720 + i - 640 = 80 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_4]; omega)]
  unfold mv3Fn_83__t1_4
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_8]; omega)]
  simp only [mv3Fn_83__sz_t0_8, show 80 + i - 80 = 0 + i by omega]
  unfold mv3Fn_83__t0_9
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c18]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c19 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[760 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c19[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 760 + i - 640 = 120 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t1_4]; omega)]
  unfold mv3Fn_83__t1_4
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_8]; omega)]
  simp only [mv3Fn_83__sz_t0_8, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_83__t0_9
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c18]; omega)]
  simp only [mv3Fn_83__sz_c18, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c20 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[800 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c20[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 800 + i - 640 = 160 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_4]; omega)]
  simp only [mv3Fn_83__sz_t1_4, show 160 + i - 160 = 0 + i by omega]
  unfold mv3Fn_83__t1_5
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_10]; omega)]
  unfold mv3Fn_83__t0_10
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c20]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c21 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[840 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c21[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 840 + i - 640 = 200 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_4]; omega)]
  simp only [mv3Fn_83__sz_t1_4, show 200 + i - 160 = 40 + i by omega]
  unfold mv3Fn_83__t1_5
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t0_10]; omega)]
  unfold mv3Fn_83__t0_10
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c20]; omega)]
  simp only [mv3Fn_83__sz_c20, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c22 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[880 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c22[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 880 + i - 640 = 240 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_4]; omega)]
  simp only [mv3Fn_83__sz_t1_4, show 240 + i - 160 = 80 + i by omega]
  unfold mv3Fn_83__t1_5
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_10]; omega)]
  simp only [mv3Fn_83__sz_t0_10, show 80 + i - 80 = 0 + i by omega]
  unfold mv3Fn_83__t0_11
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_c22]; omega)]
  simp only [Nat.zero_add]; rfl

theorem mv3Fn83_op_c23 (i : Nat) (hi : i < 40) :
    mv3FnOps_83[920 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c23[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 920 + i - 640 = 280 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_left (by rw [mv3Fn_83__sz_t2_2]; omega)]
  unfold mv3Fn_83__t2_2
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t1_4]; omega)]
  simp only [mv3Fn_83__sz_t1_4, show 280 + i - 160 = 120 + i by omega]
  unfold mv3Fn_83__t1_5
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t0_10]; omega)]
  simp only [mv3Fn_83__sz_t0_10, show 120 + i - 80 = 40 + i by omega]
  unfold mv3Fn_83__t0_11
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_c22]; omega)]
  simp only [mv3Fn_83__sz_c22, show 40 + i - 40 = i by omega]; rfl

theorem mv3Fn83_op_c24 (i : Nat) (hi : i < 25) :
    mv3FnOps_83[960 + i]'(by rw [mv3FnOps_83_size]; omega) = mv3Fn_83__c24[i]'hi := by
  unfold mv3FnOps_83
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t3_0]; omega)]
  simp only [mv3Fn_83__sz_t3_0, show 960 + i - 640 = 320 + i by omega]
  unfold mv3Fn_83__t3_1
  rw [Array.getElem_append_right (by rw [mv3Fn_83__sz_t2_2]; omega)]
  simp only [mv3Fn_83__sz_t2_2, show 320 + i - 320 = i by omega]; rfl

/-! ## Section 2: Byte-Encoding & Pure Algebraic Helpers -/

theorem mv3_air_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_4P2_lt_16 : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
theorem mv3_air_4P2_lt_17 : 4 * PNat ^ 2 < 256 ^ 17 := by decide
theorem mv3_air_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) := mv3_b19_eq
theorem mv3_air_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_21 : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_22 : ByteArray.mk #[0x16] = encodeScriptNum (Int.ofNat 22) := mv3_b22_eq
theorem mv3_air_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) := mv3_b24_eq
theorem mv3_air_enc_25 : ByteArray.mk #[0x19] = encodeScriptNum (Int.ofNat 25) := mv3_b25_eq
theorem mv3_air_enc_28 : ByteArray.mk #[0x1c] = encodeScriptNum (Int.ofNat 28) := mv3_b28_eq
theorem mv3_air_enc_29 : ByteArray.mk #[0x1d] = encodeScriptNum (Int.ofNat 29) :=
  (encodeScriptNum_of_pos_bytes 29 [0x1d] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_30 : ByteArray.mk #[0x1e] = encodeScriptNum (Int.ofNat 30) :=
  (encodeScriptNum_of_pos_bytes 30 [0x1e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_31 : ByteArray.mk #[0x1f] = encodeScriptNum (Int.ofNat 31) :=
  (encodeScriptNum_of_pos_bytes 31 [0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_34 : ByteArray.mk #[0x22] = encodeScriptNum (Int.ofNat 34) :=
  (encodeScriptNum_of_pos_bytes 34 [0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_38 : ByteArray.mk #[0x26] = encodeScriptNum (Int.ofNat 38) :=
  (encodeScriptNum_of_pos_bytes 38 [0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) := mv3_b96_eq
theorem mv3_air_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_240 : ByteArray.mk #[0xf0, 0x00] = encodeScriptNum (Int.ofNat 240) :=
  (encodeScriptNum_of_pos_bytes 240 [0xf0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) := mv3_b264_eq
theorem mv3_air_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_408 : ByteArray.mk #[0x98, 0x01] = encodeScriptNum (Int.ofNat 408) :=
  (encodeScriptNum_of_pos_bytes 408 [0x98, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_432 : ByteArray.mk #[0xb0, 0x01] = encodeScriptNum (Int.ofNat 432) := mv3_b432_eq
theorem mv3_air_enc_456 : ByteArray.mk #[0xc8, 0x01] = encodeScriptNum (Int.ofNat 456) := mv3_b456_eq
theorem mv3_air_enc_480 : ByteArray.mk #[0xe0, 0x01] = encodeScriptNum (Int.ofNat 480) :=
  (encodeScriptNum_of_pos_bytes 480 [0xe0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_552 : ByteArray.mk #[0x28, 0x02] = encodeScriptNum (Int.ofNat 552) :=
  (encodeScriptNum_of_pos_bytes 552 [0x28, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_624 : ByteArray.mk #[0x70, 0x02] = encodeScriptNum (Int.ofNat 624) :=
  (encodeScriptNum_of_pos_bytes 624 [0x70, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_648 : ByteArray.mk #[0x88, 0x02] = encodeScriptNum (Int.ofNat 648) := mv3_b648_eq
theorem mv3_air_enc_672 : ByteArray.mk #[0xa0, 0x02] = encodeScriptNum (Int.ofNat 672) := mv3_b672_eq
theorem mv3_air_enc_696 : ByteArray.mk #[0xb8, 0x02] = encodeScriptNum (Int.ofNat 696) := mv3_b696_eq
theorem mv3_air_enc_720 : ByteArray.mk #[0xd0, 0x02] = encodeScriptNum (Int.ofNat 720) :=
  (encodeScriptNum_of_pos_bytes 720 [0xd0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_air_enc_744 : ByteArray.mk #[0xe8, 0x02] = encodeScriptNum (Int.ofNat 744) :=
  (encodeScriptNum_of_pos_bytes 744 [0xe8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_pMinus1_eq :
    ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 1) :=
  (encodeScriptNum_of_pos_bytes (PNat - 1) [0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_pMinus2_eq :
    ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 2) :=
  (encodeScriptNum_of_pos_bytes (PNat - 2) [0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_pMinus7_eq :
    ByteArray.mk #[0xfa, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 7) :=
  (encodeScriptNum_of_pos_bytes (PNat - 7) [0xfa, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_pMinus36_eq :
    ByteArray.mk #[0xdd, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 36) :=
  (encodeScriptNum_of_pos_bytes (PNat - 36) [0xdd, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_half7_eq :
    ByteArray.mk #[0x88, 0x30, 0x11, 0xa8, 0xc3, 0x3c, 0x21, 0x1b] = encodeScriptNum mv3ShrHalf7ModP :=
  (encodeScriptNum_of_pos_bytes 1954910524291494024 [0x88, 0x30, 0x11, 0xa8, 0xc3, 0x3c, 0x21, 0x1b] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_shrWB_eq :
    ByteArray.mk #[0xef, 0x9e, 0xdd, 0x6f, 0x78, 0x86, 0xbd, 0x09] = encodeScriptNum mv3ShrWB :=
  (encodeScriptNum_of_pos_bytes 701864968770658031 [0xef, 0x9e, 0xdd, 0x6f, 0x78, 0x86, 0xbd, 0x09] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_air_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem mv3_air_ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv3_air_ef3SubBase_canon (a : EF3) (s : Int) : (ef3SubBase a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv3_air_ef3AddBase_canon (a : EF3) (s : Int) : (ef3AddBase a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv3_air_unpack17_canon (w : Int) : (unpack17 w).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem mv3_air_packedBound_zero : PackedBound (4 * PNat ^ 2) 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

theorem mv3_air_packedBound_one : PackedBound 1 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

theorem mv3_air_unpack17_zero : unpack17 0 = EF3.zero := by
  have h := unpack17_of_packed (x0 := 0) (x1 := 0) (x2 := 0) (by decide) (by decide) (by decide)
  simpa [EF3.zero] using h

theorem mv3_air_ba_extract_full (bs : ByteArray) (n : Nat) (h : bs.size = n) :
    bs.extract 0 n = bs := by
  apply ba_ext; rw [ba_data_extract bs 0 n (by omega)]
  apply Array.ext
  · simp [Array.size_extract]; change min n bs.size = bs.size; omega
  · intro k hk1 hk2; rw [Array.getElem_extract]; simp only [Nat.zero_add]

theorem mv3_air_decodeEF3List_getD (bs : ByteArray) (n i : Nat) (hi : i < n) :
    (decodeEF3List bs n).getD i EF3.zero = decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1))) := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [decodeEF3List, List.getD_eq_getElem?_getD]
    by_cases hlt : i < m
    · rw [List.getElem?_append_left (by rw [mv2_decodeEF3List_length]; exact hlt)]; exact ih hlt
    · have heq : i = m := by omega
      subst heq
      rw [List.getElem?_append_right (by rw [mv2_decodeEF3List_length]; exact Nat.le_refl _),
          mv2_decodeEF3List_length, Nat.sub_self]; rfl

theorem mv3_air_ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  cases a; dsimp only [EF3.add, EF3.zero, fAdd, EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.zero_add, Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2,
             Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

theorem mv3_air_ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  unfold EF3.add fAdd; simp only [EF3.zero, Int.add_zero]
  cases a; dsimp only [EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

theorem mv3_air_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [Int.add_comm]

theorem mv3_air_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  cases a; cases b; cases c; unfold EF3.add fAdd
  congr 1 <;> simp only [Int.add_emod_emod, Int.emod_add_emod, Int.add_assoc]

theorem mv3_air_ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  unfold EF3.mul; congr 1
  · apply congrArg (· % P)
    rw [Int.mul_comm b0 a0, Int.mul_comm b1 a2, Int.mul_comm b2 a1, Int.add_comm (a2 * b1) (a1 * b2)]
  · apply congrArg (· % P)
    rw [Int.mul_comm b0 a1, Int.mul_comm b1 a0, Int.mul_comm b2 a2, Int.add_comm (a1 * b0) (a0 * b1)]
  · apply congrArg (· % P)
    have h3 : ∀ u v w : Int, u + v + w = w + v + u := fun u v w => by omega
    rw [Int.mul_comm b0 a2, Int.mul_comm b1 a1, Int.mul_comm b2 a0]; exact h3 _ _ _

theorem mv3_air_ef3_mul_one (a : EF3) (ha : a.canonical) : EF3.mul a EF3.one = a := by
  cases a; unfold EF3.mul EF3.one; dsimp only [EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add,
             Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2,
             Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

theorem mv3_air_ef3_one_mul (a : EF3) (ha : a.canonical) : EF3.mul EF3.one a = a := by
  rw [mv3_air_ef3_mul_comm]; exact mv3_air_ef3_mul_one a ha

theorem mv3_air_ef3_mul_zero (a : EF3) : EF3.mul a EF3.zero = EF3.zero := by
  cases a; unfold EF3.mul EF3.zero; simp

theorem mv3_air_ef3_zero_mul (a : EF3) : EF3.mul EF3.zero a = EF3.zero := by
  rw [mv3_air_ef3_mul_comm]; exact mv3_air_ef3_mul_zero a

theorem mv3_air_int_add_mod_l (x y : Int) : (x % P + y) % P = (x + y) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
theorem mv3_air_int_add_mod_r (x y : Int) : (x + y % P) % P = (x + y) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
theorem mv3_air_int_mul_mod_l (x y : Int) : (x % P * y) % P = (x * y) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
theorem mv3_air_int_mul_mod_r (x y : Int) : (x * (y % P)) % P = (x * y) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
theorem mv3_air_int_add_mod_congr {x1 x2 y1 y2 : Int} (h1 : x1 % P = y1 % P) (h2 : x2 % P = y2 % P) :
    (x1 + x2) % P = (y1 + y2) % P := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]
theorem mv3_air_int_mul7_mod_congr {x y : Int} (h : x % P = y % P) :
    (7 * x) % P = (7 * y) % P := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

theorem mv3_air_ef3_mul_add (a b c : EF3) : EF3.mul a (EF3.add b c) = EF3.add (EF3.mul a b) (EF3.mul a c) := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  cases c with | mk c0 c1 c2 =>
  unfold EF3.mul EF3.add fAdd
  have stripM : ∀ u v : Int, (u % P + v % P) % P = (u + v) % P := fun u v => by
    rw [mv3_air_int_add_mod_l, mv3_air_int_add_mod_r]
  congr 1
  · rw [stripM]
    refine (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _)
      (mv3_air_int_mul7_mod_congr (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _) (mv3_air_int_mul_mod_r _ _)))).trans ?_
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega
  · rw [stripM]
    refine (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _) (mv3_air_int_mul_mod_r _ _))
      (mv3_air_int_mul7_mod_congr (mv3_air_int_mul_mod_r _ _))).trans ?_
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega
  · rw [stripM]
    refine (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _) (mv3_air_int_mul_mod_r _ _))
      (mv3_air_int_mul_mod_r _ _)).trans ?_
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega

theorem mv3_air_ef3_add_mul (a b c : EF3) : EF3.mul (EF3.add a b) c = EF3.add (EF3.mul a c) (EF3.mul b c) := by
  rw [mv3_air_ef3_mul_comm, mv3_air_ef3_mul_add, mv3_air_ef3_mul_comm c a, mv3_air_ef3_mul_comm c b]

theorem mv3_air_ef3_mul_assoc (a b c : EF3) : EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  cases c with | mk c0 c1 c2 =>
  unfold EF3.mul
  have hc7 : ∀ u v : Int, u * (7 * v) = 7 * (u * v) := fun u v => by
    rw [← Int.mul_assoc, Int.mul_comm u 7, Int.mul_assoc]
  have hc7' : ∀ u v : Int, (7 * u) * v = 7 * (u * v) := fun u v => Int.mul_assoc 7 u v
  congr 1
  · refine (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _)
      (mv3_air_int_mul7_mod_congr (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _) (mv3_air_int_mul_mod_l _ _)))).trans ?_
    refine Eq.trans ?_ (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _)
      (mv3_air_int_mul7_mod_congr (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _) (mv3_air_int_mul_mod_r _ _)))).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega
  · refine (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _) (mv3_air_int_mul_mod_l _ _))
      (mv3_air_int_mul7_mod_congr (mv3_air_int_mul_mod_l _ _))).trans ?_
    refine Eq.trans ?_ (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _) (mv3_air_int_mul_mod_r _ _))
      (mv3_air_int_mul7_mod_congr (mv3_air_int_mul_mod_r _ _))).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega
  · refine (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _) (mv3_air_int_mul_mod_l _ _))
      (mv3_air_int_mul_mod_l _ _)).trans ?_
    refine Eq.trans ?_ (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_r _ _) (mv3_air_int_mul_mod_r _ _))
      (mv3_air_int_mul_mod_r _ _)).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega

theorem mv3_air_foldl_ef3_add_rev {α : Type} (f : α → EF3) (hf : ∀ x, (f x).canonical) :
    ∀ (xs : List α), xs.reverse.foldl (fun a x => EF3.add a (f x)) EF3.zero =
      xs.foldl (fun a x => EF3.add a (f x)) EF3.zero := by
  have hshift : ∀ (l : List α) (acc : EF3), acc.canonical →
      l.foldl (fun a x => EF3.add a (f x)) acc = EF3.add acc (l.foldl (fun a x => EF3.add a (f x)) EF3.zero) := by
    intro l; induction l with
    | nil => intro acc ha; simp only [List.foldl_nil]; rw [mv3_air_ef3_add_zero _ ha]
    | cons x xs ih =>
      intro acc ha; simp only [List.foldl_cons]
      rw [ih _ (mv2_ef3_add_canon _ _), ih _ (mv2_ef3_add_canon _ _), mv3_air_ef3_zero_add _ (hf x), mv3_air_ef3_add_assoc]
  intro xs; induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, mv3_air_ef3_zero_add _ (hf x), hshift xs (f x) (hf x), mv3_air_ef3_add_comm]

/-! ### Packed Horner Accumulator Abstraction (`airAccStep`) -/

noncomputable def airAccStep (alpha c : EF3) (acc : Int) : Int :=
  mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 c

theorem airAccStep_bound {alpha c : EF3} {acc : Int}
    (ha : alpha.canonical) (hc : c.canonical) (_hacc : PackedBound (4 * PNat ^ 2) acc) :
    PackedBound (4 * PNat ^ 2) (airAccStep alpha c acc) := by
  have h1 := mv2_mulCol17Pk_packedBound alpha (unpack17 acc) ha (mv3_air_unpack17_canon acc)
  have h2 := pack17_packedBound c hc
  refine packedBound_mono (by decide : 3 * PNat * PNat + PNat ≤ 4 * PNat ^ 2) (mv2_packedBound_add h1 h2)

theorem airAccStep_unpack {alpha c : EF3} {acc : Int}
    (ha : alpha.canonical) (hc : c.canonical) :
    unpack17 (airAccStep alpha c acc) = EF3.add (EF3.mul alpha (unpack17 acc)) c := by
  have h1 := mv2_mulCol17Pk_packedBound alpha (unpack17 acc) ha (mv3_air_unpack17_canon acc)
  have h2 := pack17_packedBound c hc
  have h17 : 3 * PNat * PNat + PNat < 256 ^ 17 := by decide
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hxe⟩ := h1
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hye⟩ := h2
  have hsum : airAccStep alpha c acc =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    unfold airAccStep; rw [hxe, hye]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]; omega
  have hu1 : unpack17 (mulCol17Pk (colsk alpha) (unpack17 acc)) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hxe]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hu2 : unpack17 (pack17 c) = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
    rw [hye]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega)]
  rw [← unpack17_mulCol17Pk alpha (unpack17 acc) ha (mv3_air_unpack17_canon acc),
      ← unpack17_pack17 c hc, hu1, hu2]
  unfold EF3.add fAdd
  congr 1 <;> simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_emod_emod, Int.emod_add_emod]

theorem mv3_air_ef3Horner_foldl (alpha : EF3) (ha : alpha.canonical) (cs : List EF3)
    (hcs : ∀ c ∈ cs, c.canonical) :
    ∀ (acc : Int), PackedBound (4 * PNat ^ 2) acc →
      PackedBound (4 * PNat ^ 2) (cs.foldl (fun a c => airAccStep alpha c a) acc) ∧
      unpack17 (cs.foldl (fun a c => airAccStep alpha c a) acc) =
        cs.foldl (fun a c => EF3.add (EF3.mul a alpha) c) (unpack17 acc) := by
  induction cs with
  | nil => intro acc hacc; exact ⟨hacc, rfl⟩
  | cons c tl ih =>
    intro acc hacc
    have hc := hcs c (List.Mem.head _)
    have hstepB := airAccStep_bound ha hc hacc
    have ⟨hB, hU⟩ := ih (fun x hx => hcs x (List.Mem.tail _ hx)) (airAccStep alpha c acc) hstepB
    refine ⟨hB, ?_⟩
    simp only [List.foldl_cons] at hU ⊢
    rw [hU, airAccStep_unpack ha hc, mv3_air_ef3_mul_comm alpha (unpack17 acc)]

def airEf3Pow (alpha : EF3) : Nat → EF3
  | 0 => EF3.one
  | n + 1 => EF3.mul (airEf3Pow alpha n) alpha

theorem mv3_air_ef3Horner_shift (alpha : EF3) (ha : alpha.canonical) :
    ∀ (cs : List EF3) (init : EF3), init.canonical →
      cs.foldl (fun a c => EF3.add (EF3.mul a alpha) c) init =
        EF3.add (EF3.mul init (airEf3Pow alpha cs.length)) (ef3Horner alpha cs) := by
  have hpow : ∀ n, EF3.mul alpha (airEf3Pow alpha n) = airEf3Pow alpha (n + 1) := by
    intro n; induction n with
    | zero => simp only [airEf3Pow, mv3_air_ef3_mul_one _ ha, mv3_air_ef3_one_mul _ ha]
    | succ m ihm =>
      change EF3.mul alpha (EF3.mul (airEf3Pow alpha m) alpha) = EF3.mul (airEf3Pow alpha (m + 1)) alpha
      rw [← mv3_air_ef3_mul_assoc, ihm]
  intro cs; induction cs with
  | nil =>
    intro init hi
    simp only [List.foldl_nil, List.length_nil, airEf3Pow, ef3Horner, mv3_air_ef3_mul_one _ hi, mv3_air_ef3_add_zero _ hi]
  | cons c tl ih =>
    intro init hi
    simp only [ef3Horner, List.foldl_cons, List.length_cons]
    rw [ih _ (mv2_ef3_add_canon _ _), ih _ (mv2_ef3_add_canon _ _)]
    rw [mv3_air_ef3_zero_mul, mv3_air_ef3_add_mul, mv3_air_ef3_add_mul, mv3_air_ef3_zero_mul,
        mv3_air_ef3_zero_add _ (mv2_ef3_mul_canon _ _), mv3_air_ef3_mul_assoc, hpow tl.length, mv3_air_ef3_add_assoc]

theorem mv3_air_ef3Horner_append (alpha : EF3) (ha : alpha.canonical) (xs ys : List EF3) :
    ef3Horner alpha (xs ++ ys) =
      EF3.add (EF3.mul (ef3Horner alpha xs) (airEf3Pow alpha ys.length)) (ef3Horner alpha ys) := by
  have hxsC : (ef3Horner alpha xs).canonical := by
    have hgen : ∀ (l : List EF3) (acc : EF3), acc.canonical → (l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc).canonical := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons _ tl ih => intro acc _; exact ih _ (mv2_ef3_add_canon _ _)
    exact hgen xs EF3.zero mv2_ef3_zero_canon
  unfold ef3Horner; rw [List.foldl_append]
  exact mv3_air_ef3Horner_shift alpha ha ys _ hxsC

theorem mv3_air_ef3Horner_gated (alpha g : EF3) (cs : List EF3) :
    ef3Horner alpha (cs.map (EF3.mul g)) = EF3.mul (ef3Horner alpha cs) g := by
  have hgen : ∀ (l : List EF3) (acc : EF3),
      (l.map (EF3.mul g)).foldl (fun a c => EF3.add (EF3.mul a alpha) c) (EF3.mul acc g) =
        EF3.mul (l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc) g := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons c tl ih =>
      intro acc; simp only [List.map_cons, List.foldl_cons]
      have hstep : EF3.add (EF3.mul (EF3.mul acc g) alpha) (EF3.mul g c) =
                   EF3.mul (EF3.add (EF3.mul acc alpha) c) g := by
        rw [mv3_air_ef3_add_mul, mv3_air_ef3_mul_comm g c, mv3_air_ef3_mul_assoc, mv3_air_ef3_mul_comm g alpha, ← mv3_air_ef3_mul_assoc]
      rw [hstep]; exact ih _
  unfold ef3Horner
  have hz : EF3.zero = EF3.mul EF3.zero g := (mv3_air_ef3_zero_mul g).symm
  rw [← hgen cs EF3.zero, ← hz]

theorem mv3_air_pow5 (alpha : EF3) (ha : alpha.canonical) :
    EF3.mul (EF3.sq (EF3.sq alpha)) alpha = airEf3Pow alpha 5 := by
  simp only [airEf3Pow, EF3.sq, mv3_air_ef3_one_mul _ ha, mv3_air_ef3_mul_assoc]

theorem mv3_air_pow11 (alpha : EF3) (ha : alpha.canonical) :
    EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha = airEf3Pow alpha 11 := by
  simp only [airEf3Pow, EF3.sq, mv3_air_ef3_one_mul _ ha, mv3_air_ef3_mul_assoc]

/-! ### `expandEqBitsEF3` ↔ `eqTensorEF3` & `expandEqBytesSpec` & Weighted Sum Bounds -/

theorem mv3_air_ef3_sub_eq_add_neg (x y : EF3) (hx : x.canonical) :
    EF3.mul (ef3OneMinus y) x = EF3.sub x (EF3.mul y x) := by
  cases x with | mk x0 x1 x2 =>
  cases y with | mk y0 y1 y2 =>
  unfold ef3OneMinus EF3.one EF3.sub fSub EF3.mul
  dsimp only [EF3.canonical, FpCanon] at hx ⊢
  have h2 : ∀ a : Int, ((a + P) % P) = a % P := fun a => by
    rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
  have hsub : ∀ u v : Int, (u - v % P + P) % P = (u - v) % P := fun u v => by
    rw [h2, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  congr 1
  · rw [hsub]
    refine (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _)
      (mv3_air_int_mul7_mod_congr (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _) (mv3_air_int_mul_mod_l _ _)))).trans ?_
    rw [show (1 - y0 + P) * x0 + 7 * ((0 - y1 + P) * x2 + (0 - y2 + P) * x1) =
             (x0 - (y0 * x0 + 7 * (y1 * x2 + y2 * x1))) + P * (x0 + 7 * (x2 + x1)) by
        have hc7P : ∀ u : Int, P * (7 * u) = 7 * (P * u) := fun u => by rw [← Int.mul_assoc, Int.mul_comm P 7, Int.mul_assoc]
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul, hc7P]; omega]
    rw [Int.add_mul_emod_self_left]
  · rw [hsub]
    refine (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _) (mv3_air_int_mul_mod_l _ _))
      (mv3_air_int_mul7_mod_congr (mv3_air_int_mul_mod_l _ _))).trans ?_
    rw [show (1 - y0 + P) * x1 + (0 - y1 + P) * x0 + 7 * ((0 - y2 + P) * x2) =
             (x1 - (y0 * x1 + y1 * x0 + 7 * (y2 * x2))) + P * (x1 + x0 + 7 * x2) by
        have hc7P : ∀ u : Int, P * (7 * u) = 7 * (P * u) := fun u => by rw [← Int.mul_assoc, Int.mul_comm P 7, Int.mul_assoc]
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul, hc7P]; omega]
    rw [Int.add_mul_emod_self_left]
  · rw [hsub]
    refine (mv3_air_int_add_mod_congr
      (mv3_air_int_add_mod_congr (mv3_air_int_mul_mod_l _ _) (mv3_air_int_mul_mod_l _ _))
      (mv3_air_int_mul_mod_l _ _)).trans ?_
    rw [show (1 - y0 + P) * x2 + (0 - y1 + P) * x1 + (0 - y2 + P) * x0 =
             (x2 - (y0 * x2 + y1 * x1 + y2 * x0)) + P * (x2 + x1 + x0) by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul]
        rw [Int.mul_comm P x2, Int.mul_comm P x1, Int.mul_comm P x0]; omega]
    rw [Int.add_mul_emod_self_left]

def airInterleaveEq (r : EF3) : List EF3 → List EF3
  | [] => []
  | v :: vs => EF3.mul (ef3OneMinus r) v :: EF3.mul r v :: airInterleaveEq r vs

theorem mv3_air_interleave_rev (r : EF3) (xs : List EF3) (hxs : ∀ x ∈ xs, x.canonical) :
    (airInterleaveEq r xs).reverse = eqTensorStepEF3 r xs.reverse := by
  have happ : ∀ a b, eqTensorStepEF3 r (a ++ b) = eqTensorStepEF3 r a ++ eqTensorStepEF3 r b := by
    intro a; induction a with
    | nil => intro _; rfl
    | cons u us iha => intro b; simp only [List.cons_append, eqTensorStepEF3, iha b]
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hx := hxs x (List.Mem.head _)
    simp only [airInterleaveEq, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, happ, eqTensorStepEF3,
               ih (fun u hu => hxs u (List.Mem.tail _ hu))]
    rw [mv3_air_ef3_sub_eq_add_neg x r hx]

theorem mv3_air_interleave_step_comm (r0 r : EF3) (xs : List EF3) :
    airInterleaveEq r0 (expandEqEF3Step r xs) = expandEqEF3Step r (airInterleaveEq r0 xs) := by
  have happ : ∀ a b, airInterleaveEq r0 (a ++ b) = airInterleaveEq r0 a ++ airInterleaveEq r0 b := by
    intro a; induction a with
    | nil => intro _; rfl
    | cons u us iha => intro b; simp only [List.cons_append, airInterleaveEq, iha b]
  have hmap : ∀ (s : EF3) (l : List EF3),
      airInterleaveEq r0 (l.map (fun v => EF3.mul v s)) = (airInterleaveEq r0 l).map (fun v => EF3.mul v s) := by
    intro s l; induction l with
    | nil => rfl
    | cons v vs ihl =>
      simp only [List.map_cons, airInterleaveEq, ihl, mv3_air_ef3_mul_assoc]
  unfold expandEqEF3Step; rw [happ, hmap, hmap]

theorem mv3_air_expandEqBits_canon (rs : List EF3) :
    ∀ x ∈ expandEqBitsEF3 rs, x.canonical := by
  have hgen : ∀ (l acc : List EF3), (∀ x ∈ acc, x.canonical) →
      ∀ x ∈ l.foldl (fun a r => expandEqEF3Step r a) acc, x.canonical := by
    intro l; induction l with
    | nil => intro acc hacc x hx; exact hacc x hx
    | cons r tl ih =>
      intro acc _ x hx
      apply ih (expandEqEF3Step r acc) ?_ x hx
      intro u hu; unfold expandEqEF3Step at hu
      simp only [List.mem_append, List.mem_map] at hu
      rcases hu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact mv2_ef3_mul_canon _ _
  exact hgen rs [EF3.one] (fun x hx => by simp at hx; subst hx; exact mv3_air_ef3_one_canon)

theorem mv3_air_expandEqBits_length (rs : List EF3) :
    (expandEqBitsEF3 rs).length = 2 ^ rs.length := by
  have hgen : ∀ (l acc : List EF3),
      (l.foldl (fun a r => expandEqEF3Step r a) acc).length = acc.length * 2 ^ l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons r tl ih =>
      intro acc; simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
      rw [ih]; unfold expandEqEF3Step
      simp only [List.length_append, List.length_map]
      rw [← Nat.two_mul, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_comm 2]
  unfold expandEqBitsEF3; rw [hgen]; simp

theorem mv3_air_eqTensor_eq_reverse_expandEqBits (rs : List EF3) (hne : rs ≠ [])
    (hcan : ∀ r ∈ rs, r.canonical) :
    eqTensorEF3 rs = (expandEqBitsEF3 rs).reverse := by
  have hfoldInter : ∀ (r0 : EF3) (tl acc : List EF3),
      tl.foldl (fun a r => expandEqEF3Step r a) (airInterleaveEq r0 acc) =
      airInterleaveEq r0 (tl.foldl (fun a r => expandEqEF3Step r a) acc) := by
    intro r0 tl; induction tl with
    | nil => intro acc; rfl
    | cons r rest ih =>
      intro acc; simp only [List.foldl_cons, ← mv3_air_interleave_step_comm]; exact ih _
  have hcons : ∀ (r0 : EF3) (tl : List EF3), r0.canonical →
      expandEqBitsEF3 (r0 :: tl) = airInterleaveEq r0 (expandEqBitsEF3 tl) := by
    intro r0 tl hr0
    unfold expandEqBitsEF3; simp only [List.foldl_cons]
    have hbase : expandEqEF3Step r0 [EF3.one] = airInterleaveEq r0 [EF3.one] := by
      have h1mC : (ef3OneMinus r0).canonical := mv2_ef3_sub_canon _ _
      unfold expandEqEF3Step airInterleaveEq; dsimp only
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, airInterleaveEq,
                 mv3_air_ef3_one_mul _ h1mC, mv3_air_ef3_mul_one _ h1mC,
                 mv3_air_ef3_one_mul _ hr0, mv3_air_ef3_mul_one _ hr0]
    rw [hbase, hfoldInter]
  have hroundsApp : ∀ (l1 l2 ws : List EF3),
      eqTensorRoundsEF3 (l1 ++ l2) ws = eqTensorRoundsEF3 l2 (eqTensorRoundsEF3 l1 ws) := by
    intro l1; induction l1 with
    | nil => intro _ _; rfl
    | cons a as ih => intro l2 ws; simp only [List.cons_append, eqTensorRoundsEF3]; exact ih l2 _
  induction rs with
  | nil => contradiction
  | cons r0 tl ih =>
    have hr0 := hcan r0 (List.Mem.head _)
    cases tl with
    | nil =>
      unfold eqTensorEF3 expandEqBitsEF3 expandEqEF3Step eqTensorRoundsEF3
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
                 List.map_cons, List.map_nil, List.cons_append, mv3_air_ef3_one_mul _ hr0,
                 mv3_air_ef3_one_mul _ (mv2_ef3_sub_canon _ _), ef3OneMinus]
    | cons r1 tl' =>
      have htlNe : r1 :: tl' ≠ [] := List.cons_ne_nil _ _
      have htlC : ∀ x ∈ r1 :: tl', x.canonical := fun x hx => hcan x (List.Mem.tail _ hx)
      have hrec := ih htlNe htlC
      rw [hcons r0 (r1 :: tl') hr0, mv3_air_interleave_rev r0 _ (mv3_air_expandEqBits_canon _), ← hrec]
      unfold eqTensorEF3
      cases hrev : (r1 :: tl').reverse with
      | nil => exact absurd (congrArg List.length hrev) (by simp)
      | cons rLast rPrev =>
        simp only [List.reverse_cons, hrev, List.cons_append, hroundsApp, eqTensorRoundsEF3]

theorem mv3_air_expandEqSpec_map (rs : List EF3) (h1 : 1 ≤ rs.length) (h2 : rs.length ≤ 8)
    (hcan : ∀ r ∈ rs, r.canonical) :
    (expandEqSpec rs).length = 2 ^ rs.length ∧
    (expandEqSpec rs).map unpack17 = (expandEqBitsEF3 rs).reverse := by
  have ⟨hl, _⟩ := mv2_expandEqSpec_props rs (by omega) hcan
  refine ⟨hl, ?_⟩
  rw [← mv3_air_eqTensor_eq_reverse_expandEqBits rs (by intro h; rw [h] at h1; simp at h1) hcan]
  have hpackSub : ∀ (a0 a1 a2 : Nat) (b : EF3), b.canonical →
      Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) - pack17 b + P_PACKED =
      Int.ofNat ((a0 + PNat - b.c0.toNat) + 256 ^ 17 * ((a1 + PNat - b.c1.toNat) + 256 ^ 17 * (a2 + PNat - b.c2.toNat))) := by
    intro a0 a1 a2 b hb
    have h0 := fpCanon_toNat_lt hb.1; have h1' := fpCanon_toNat_lt hb.2.1; have h2' := fpCanon_toNat_lt hb.2.2
    have he0 := ofNat_toNat_eq hb.1.1; have he1 := ofNat_toNat_eq hb.2.1.1; have he2 := ofNat_toNat_eq hb.2.2.1
    have hP : (P : Int) = Int.ofNat PNat := rfl
    have h136 : B136 = Int.ofNat (256 ^ 17) := by decide
    have h272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by decide
    have hsub : ∀ {u v : Nat}, v ≤ u → (↑(u - v) : Int) = ↑u - ↑v := fun h => by
      have := Int.ofNat_sub h; simpa only [Int.ofNat_eq_natCast] using this
    unfold pack17 P_PACKED; rw [h136, h272, hP]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at he0 he1 he2 ⊢
    rw [hsub (by omega), hsub (by omega), hsub (by omega)]
    simp only [Int.natCast_add, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_comm b.c1, Int.mul_comm (↑PNat : Int), Int.mul_comm b.c2, Int.mul_comm (↑PNat : Int) (_ * _)]
    simp only [Int.mul_assoc]; omega
  have hstep : ∀ (r : EF3) (M : Nat) (hM : M ≤ 42 * PNat) (ws acc : List Int),
      (∀ w ∈ ws, PackedBound M w) → (∀ w ∈ acc, PackedBound (M + PNat) w) →
      (expandEqStep r ws acc).map unpack17 =
        acc.reverse.map unpack17 ++ eqTensorStepEF3 r (ws.map unpack17) := by
    intro r M hM ws; induction ws with
    | nil => intro acc _ _; simp [expandEqStep, eqTensorStepEF3]
    | cons w tl ih =>
      intro acc hws hacc
      have hwB := hws w (List.Mem.head _)
      have hprodC := mv2_ef3_mul_canon r (unpack17 w)
      have hprodB := pack17_packedBound _ hprodC
      have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
        have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
        refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat, a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat,
                a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat, by omega, by omega, by omega, ?_⟩
        have h := hpackSub a0 a1 a2 _ hprodC; rwa [← hwe] at h
      have hacc' : ∀ u ∈ (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: acc,
          PackedBound (M + PNat) u := by
        intro u hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hr
        · exact hcompB
        · exact packedBound_mono (by omega) hprodB
        · exact hacc u hr
      simp only [expandEqStep]
      rw [ih _ (fun u hu => hws u (List.Mem.tail _ hu)) hacc']
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                 List.cons_append, List.nil_append, eqTensorStepEF3]
      congr 1; congr 1
      · exact unpack17_pack17 _ hprodC
      · congr 1
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
        have hM42 : M + PNat < 256 ^ 17 := by
          have : 43 * PNat < 256 ^ 17 := by decide
          omega
        have hb0 := hprodC.1; have hb1 := hprodC.2.1; have hb2 := hprodC.2.2
        have hp0 := fpCanon_toNat_lt hb0; have hp1 := fpCanon_toNat_lt hb1; have hp2 := fpCanon_toNat_lt hb2
        have huw : unpack17 w = ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
          rw [hwe]; exact unpack17_of_packed (by omega) (by omega) (by omega)
        have hce : w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED =
            Int.ofNat ((a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat) +
              256 ^ 17 * ((a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat) +
                256 ^ 17 * (a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat))) := by
          have h := hpackSub a0 a1 a2 _ hprodC; rwa [← hwe] at h
        have hsub : ∀ (a : Nat) (b : Int), FpCanon b →
            Int.ofNat (a + PNat - b.toNat) % P = (Int.ofNat a % P - b + P) % P := fun a b hb => by
          have hbt := fpCanon_toNat_lt hb; have hbe := ofNat_toNat_eq hb.1
          have hP : (P : Int) = Int.ofNat PNat := rfl
          have heq : Int.ofNat (a + PNat - b.toNat) = Int.ofNat a - b + P := by
            have hs := Int.ofNat_sub (show b.toNat ≤ a + PNat by omega)
            simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hs hbe hP ⊢; omega
          rw [heq]; simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
        have h0 := hsub a0 _ hb0; have h1' := hsub a1 _ hb1; have h2' := hsub a2 _ hb2
        rw [hce, unpack17_of_packed (by omega) (by omega) (by omega)]
        unfold EF3.sub fSub; rw [h0, h1', h2', huw]
  have hrounds : ∀ (l : List EF3) (M : Nat) (ws : List Int),
      M + l.length * PNat ≤ 42 * PNat → (∀ w ∈ ws, PackedBound M w) →
      (expandEqRounds l ws).map unpack17 = eqTensorRoundsEF3 l (ws.map unpack17) := by
    intro l; induction l with
    | nil => intro _ _ _ _; rfl
    | cons r tl ih =>
      intro M ws hM hws
      simp only [expandEqRounds, eqTensorRoundsEF3]
      have hst := hstep r M (by omega) ws [] hws (fun _ h => by cases h)
      simp only [List.reverse_nil, List.map_nil, List.nil_append] at hst
      have hws' : ∀ u ∈ expandEqStep r ws [], PackedBound (M + PNat) u := by
        have hgen : ∀ (xs acc : List Int), (∀ w ∈ xs, PackedBound M w) → (∀ w ∈ acc, PackedBound (M + PNat) w) →
            ∀ u ∈ expandEqStep r xs acc, PackedBound (M + PNat) u := by
          intro xs; induction xs with
          | nil => intro acc _ hacc u hu; exact hacc u (List.mem_reverse.mp hu)
          | cons w xs' ihx =>
            intro acc hxs hacc
            have hwB := hxs w (List.Mem.head _)
            have hprodC := mv2_ef3_mul_canon r (unpack17 w)
            have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
              obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
              have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
              refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat, a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat,
                      a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat, by omega, by omega, by omega, ?_⟩
              have h := hpackSub a0 a1 a2 _ hprodC; rwa [← hwe] at h
            apply ihx _ (fun u hu => hxs u (List.Mem.tail _ hu))
            intro u hu; simp only [List.mem_cons] at hu
            rcases hu with rfl | rfl | hr
            · exact hcompB
            · exact packedBound_mono (by omega) (pack17_packedBound _ hprodC)
            · exact hacc u hr
        exact hgen ws [] hws (fun _ h => by cases h)
      have hMnext : M + PNat + tl.length * PNat ≤ 42 * PNat := by
        simp only [List.length_cons] at hM; rw [Nat.add_mul, Nat.one_mul] at hM; omega
      rw [ih (M + PNat) _ hMnext hws', hst]
  cases hrev : rs.reverse with
  | nil => have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at h0; omega
  | cons rLast rPrev =>
    have hLastC : rLast.canonical := hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
    have hPrevLen : rPrev.length + 1 = rs.length := by
      have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons] at h0; omega
    unfold expandEqSpec eqTensorEF3; rw [hrev]
    have heqLast : P_PACKED + 1 - pack17 rLast =
        Int.ofNat ((1 + PNat - rLast.c0.toNat) + 256 ^ 17 * ((0 + PNat - rLast.c1.toNat) + 256 ^ 17 * (0 + PNat - rLast.c2.toNat))) := by
      have h := hpackSub 1 0 0 rLast hLastC
      have hlhs : Int.ofNat (1 + 256 ^ 17 * (0 + 256 ^ 17 * 0)) - pack17 rLast + P_PACKED = P_PACKED + 1 - pack17 rLast := by
        change (1 : Int) - pack17 rLast + P_PACKED = P_PACKED + 1 - pack17 rLast; omega
      rw [← hlhs]; exact h
    have hv0B : PackedBound (2 * PNat) (P_PACKED + 1 - pack17 rLast) := by
      have h0 := fpCanon_toNat_lt hLastC.1; have h1' := fpCanon_toNat_lt hLastC.2.1; have h2' := fpCanon_toNat_lt hLastC.2.2
      have hPpos : 1 < PNat := by decide
      exact ⟨1 + PNat - rLast.c0.toNat, 0 + PNat - rLast.c1.toNat, 0 + PNat - rLast.c2.toNat, by omega, by omega, by omega, heqLast⟩
    have hinitB : ∀ w ∈ [pack17 rLast, P_PACKED + 1 - pack17 rLast], PackedBound (2 * PNat) w := by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact packedBound_mono (by omega) (pack17_packedBound _ hLastC)
      · exact hv0B
    have hM0 : 2 * PNat + rPrev.length * PNat ≤ 42 * PNat := by
      have hle : 2 + rPrev.length ≤ 42 := by omega
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right PNat hle
    rw [hrounds rPrev (2 * PNat) _ hM0 hinitB]
    congr 1; simp only [List.map_cons, List.map_nil]
    congr 1
    · exact unpack17_pack17 _ hLastC
    · congr 1
      have h0 := fpCanon_toNat_lt hLastC.1; have h1' := fpCanon_toNat_lt hLastC.2.1; have h2' := fpCanon_toNat_lt hLastC.2.2
      have h2p : 2 * PNat < 256 ^ 17 := by decide
      rw [heqLast, unpack17_of_packed (by omega) (by omega) (by omega)]
      unfold EF3.sub EF3.one fSub
      have he0 := ofNat_toNat_eq hLastC.1.1; have he1 := ofNat_toNat_eq hLastC.2.1.1; have he2 := ofNat_toNat_eq hLastC.2.2.1
      have hP : (P : Int) = Int.ofNat PNat := rfl
      have hs0 := Int.ofNat_sub (show rLast.c0.toNat ≤ 1 + PNat by omega)
      have hs1 := Int.ofNat_sub (show rLast.c1.toNat ≤ 0 + PNat by omega)
      have hs2 := Int.ofNat_sub (show rLast.c2.toNat ≤ 0 + PNat by omega)
      have g0 : Int.ofNat (1 + PNat - rLast.c0.toNat) = 1 - rLast.c0 + P := by simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hs0 he0 hP ⊢; omega
      have g1 : Int.ofNat (0 + PNat - rLast.c1.toNat) = 0 - rLast.c1 + P := by simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hs1 he1 hP ⊢; omega
      have g2 : Int.ofNat (0 + PNat - rLast.c2.toNat) = 0 - rLast.c2 + P := by simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hs2 he2 hP ⊢; omega
      rw [g0, g1, g2]

theorem mv3_air_list_sum_append : ∀ l1 l2 : List Nat, (l1 ++ l2).sum = l1.sum + l2.sum
  | [], l2 => by simp
  | x :: xs, l2 => by simp only [List.cons_append, List.sum_cons, mv3_air_list_sum_append xs l2]; omega

theorem mv3_air_range_succ_cons : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | k + 1 => by
    conv => lhs; rw [List.range_succ, mv3_air_range_succ_cons k]
    conv => rhs; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rfl

/-- Tight sum-of-bounds invariant for `expandEqSpec` on 5 bits: `Σ bounds ≤ 62 * PNat + 2`,
    ensuring `accImm = Σ w_i * imm_i` fits strictly inside `128 * 256^16`! -/
theorem mv3_air_expandEqSpec_sumBound5 (rs : List EF3) (hlen : rs.length = 5)
    (hcan : ∀ r ∈ rs, r.canonical) :
    ∃ bs : List Nat, bs.length = 32 ∧ bs.sum ≤ 62 * PNat + 2 ∧
      ∀ i < 32, PackedBound (bs.getD i 0) ((expandEqSpec rs).getD i 0) := by
  have hpackSub : ∀ (a0 a1 a2 : Nat) (b : EF3), b.canonical →
      Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) - pack17 b + P_PACKED =
      Int.ofNat ((a0 + PNat - b.c0.toNat) + 256 ^ 17 * ((a1 + PNat - b.c1.toNat) + 256 ^ 17 * (a2 + PNat - b.c2.toNat))) := by
    intro a0 a1 a2 b hb
    have h0 := fpCanon_toNat_lt hb.1; have h1' := fpCanon_toNat_lt hb.2.1; have h2' := fpCanon_toNat_lt hb.2.2
    have he0 := ofNat_toNat_eq hb.1.1; have he1 := ofNat_toNat_eq hb.2.1.1; have he2 := ofNat_toNat_eq hb.2.2.1
    have hP : (P : Int) = Int.ofNat PNat := rfl
    have h136 : B136 = Int.ofNat (256 ^ 17) := by decide
    have h272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by decide
    have hsub : ∀ {u v : Nat}, v ≤ u → (↑(u - v) : Int) = ↑u - ↑v := fun h => by
      have := Int.ofNat_sub h; simpa only [Int.ofNat_eq_natCast] using this
    unfold pack17 P_PACKED; rw [h136, h272, hP]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at he0 he1 he2 ⊢
    rw [hsub (by omega), hsub (by omega), hsub (by omega)]
    simp only [Int.natCast_add, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc]
    rw [Int.mul_comm b.c1, Int.mul_comm (↑PNat : Int), Int.mul_comm b.c2, Int.mul_comm (↑PNat : Int) (_ * _)]
    simp only [Int.mul_assoc]; omega
  have hstep : ∀ (r : EF3) (ws : List Int) (bs : List Nat) (accW : List Int) (accB : List Nat),
      bs.length = ws.length → accB.length = accW.length →
      (∀ i < ws.length, PackedBound (bs.getD i 0) (ws.getD i 0)) →
      (∀ i < accW.length, PackedBound (accB.getD i 0) (accW.getD i 0)) →
      ∃ bs' : List Nat, bs'.length = (expandEqStep r ws accW).length ∧
        bs'.sum = accB.sum + bs.sum + 2 * ws.length * PNat ∧
        ∀ i < (expandEqStep r ws accW).length, PackedBound (bs'.getD i 0) ((expandEqStep r ws accW).getD i 0) := by
    intro r ws; induction ws with
    | nil =>
      intro bs accW accB hbs haccLen _ hacc
      cases bs with
      | cons _ _ => simp at hbs
      | nil =>
        refine ⟨accB.reverse, ?_, ?_, ?_⟩
        · simp [expandEqStep, haccLen]
        · have hsumApp : ∀ l1 l2 : List Nat, (l1 ++ l2).sum = l1.sum + l2.sum := by
            intro l1; induction l1 with
            | nil => intro l2; simp
            | cons x xs ihx => intro l2; simp only [List.cons_append, List.sum_cons, ihx]; omega
          have hsumRev : ∀ l : List Nat, l.reverse.sum = l.sum := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ihx => simp only [List.reverse_cons, hsumApp, List.sum_cons, List.sum_nil, ihx]; omega
          simp [expandEqStep, hsumRev]
        · intro i hi; simp only [expandEqStep, List.length_reverse] at hi ⊢
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp [haccLen]; exact hi),
              List.getElem?_eq_getElem (by simp; exact hi)]
          simp only [Option.getD_some, List.getElem_reverse]
          have hget := hacc (accW.length - 1 - i) (by omega)
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hget
          simpa [haccLen] using hget
    | cons w tl ih =>
      intro bs accW accB hbs haccLen hws hacc
      cases bs with
      | nil => simp at hbs
      | cons b btl =>
        have hwB : PackedBound b w := by simpa using hws 0 (by simp)
        have hprodC := mv2_ef3_mul_canon r (unpack17 w)
        have hprodB := pack17_packedBound _ hprodC
        have hcompB : PackedBound (b + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
          obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
          have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
          refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat, a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat,
                  a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat, by omega, by omega, by omega, ?_⟩
          have h := hpackSub a0 a1 a2 _ hprodC; rwa [← hwe] at h
        have hacc' : ∀ i < ((w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: accW).length,
            PackedBound (((b + PNat) :: PNat :: accB).getD i 0)
                        (((w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: accW).getD i 0) := by
          intro i hi; cases i with
          | zero => exact hcompB
          | succ j => cases j with
            | zero => exact hprodB
            | succ k => exact hacc k (by simp at hi; omega)
        have ⟨bs', hlen', hsum', hbd'⟩ := ih btl _ ((b + PNat) :: PNat :: accB)
          (by simp at hbs; omega) (by simp [haccLen]) (fun i hi => hws (i + 1) (by simp; omega)) hacc'
        refine ⟨bs', hlen', ?_, hbd'⟩
        simp only [List.sum_cons, List.length_cons] at hsum' ⊢
        have hmul : 2 * (tl.length + 1) * PNat = 2 * tl.length * PNat + 2 * PNat := by
          rw [Nat.mul_add, Nat.add_mul]
        omega
  have hrounds : ∀ (l : List EF3) (ws : List Int) (bs : List Nat),
      bs.length = ws.length → (∀ i < ws.length, PackedBound (bs.getD i 0) (ws.getD i 0)) →
      ∃ bs' : List Nat, bs'.length = (expandEqRounds l ws).length ∧
        (expandEqRounds l ws).length = ws.length * 2 ^ l.length ∧
        bs'.sum = bs.sum + 2 * ws.length * (2 ^ l.length - 1) * PNat ∧
        ∀ i < (expandEqRounds l ws).length, PackedBound (bs'.getD i 0) ((expandEqRounds l ws).getD i 0) := by
    intro l; induction l with
    | nil =>
      intro ws bs hbs hbd; exact ⟨bs, hbs, by simp [expandEqRounds], by simp, hbd⟩
    | cons r tl ih =>
      intro ws bs hbs hbd
      have hstepLen : (expandEqStep r ws []).length = 2 * ws.length := by
        have hgen : ∀ (xs acc : List Int), (expandEqStep r xs acc).length = acc.length + 2 * xs.length := by
          intro xs; induction xs with
          | nil => intro acc; simp [expandEqStep]
          | cons _ xtl ihx => intro acc; simp only [expandEqStep, ihx, List.length_cons]; omega
        simpa using hgen ws []
      have ⟨bs1, hbs1Len, hbs1Sum, hbs1Bd⟩ := hstep r ws bs [] [] hbs rfl hbd (fun _ h => by simp at h)
      have ⟨bs2, hbs2Len, hbs2WLen, hbs2Sum, hbs2Bd⟩ := ih (expandEqStep r ws []) bs1 hbs1Len hbs1Bd
      refine ⟨bs2, hbs2Len, ?_, ?_, hbs2Bd⟩
      · simp only [expandEqRounds, List.length_cons, Nat.pow_succ]; rw [hbs2WLen, hstepLen]
        rw [Nat.mul_comm 2 ws.length, Nat.mul_assoc, Nat.mul_comm 2]
      · simp only [List.sum_nil, Nat.zero_add] at hbs1Sum
        simp only [List.length_cons, Nat.pow_succ]
        rw [hbs2Sum, hbs1Sum, hstepLen]
        have hpow : 1 ≤ 2 ^ tl.length := Nat.one_le_pow _ _ (by decide)
        have h1 : 2 * (2 * ws.length) * (2 ^ tl.length - 1) + 2 * ws.length =
                  2 * ws.length * (2 ^ tl.length * 2 - 1) := by
          have hsub : 2 ^ tl.length * 2 - 1 = 2 * (2 ^ tl.length - 1) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 (2 * ws.length), Nat.mul_assoc (2 * ws.length) 2]
        rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_comm (2 * ws.length), h1]
  cases hrev : rs.reverse with
  | nil => have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at h0; omega
  | cons rLast rPrev =>
    have hLastC : rLast.canonical := hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
    have hPrevLen : rPrev.length = 4 := by
      have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons] at h0; omega
    unfold expandEqSpec; rw [hrev]
    have heqLast : P_PACKED + 1 - pack17 rLast =
        Int.ofNat ((1 + PNat - rLast.c0.toNat) + 256 ^ 17 * ((0 + PNat - rLast.c1.toNat) + 256 ^ 17 * (0 + PNat - rLast.c2.toNat))) := by
      have h := hpackSub 1 0 0 rLast hLastC
      have hlhs : Int.ofNat (1 + 256 ^ 17 * (0 + 256 ^ 17 * 0)) - pack17 rLast + P_PACKED = P_PACKED + 1 - pack17 rLast := by
        change (1 : Int) - pack17 rLast + P_PACKED = P_PACKED + 1 - pack17 rLast; omega
      rw [← hlhs]; exact h
    have hv0B : PackedBound (PNat + 2) (P_PACKED + 1 - pack17 rLast) := by
      have h0 := fpCanon_toNat_lt hLastC.1; have h1' := fpCanon_toNat_lt hLastC.2.1; have h2' := fpCanon_toNat_lt hLastC.2.2
      exact ⟨1 + PNat - rLast.c0.toNat, 0 + PNat - rLast.c1.toNat, 0 + PNat - rLast.c2.toNat, by omega, by omega, by omega, heqLast⟩
    have hinit : ∀ i < [pack17 rLast, P_PACKED + 1 - pack17 rLast].length,
        PackedBound ([PNat, PNat + 2].getD i 0) ([pack17 rLast, P_PACKED + 1 - pack17 rLast].getD i 0) := by
      intro i hi; cases i with
      | zero => exact pack17_packedBound _ hLastC
      | succ j => cases j with
        | zero => exact hv0B
        | succ _ => simp at hi; omega
    have ⟨bs, hbsLen, hwLen, hbsSum, hbsBd⟩ := hrounds rPrev [pack17 rLast, P_PACKED + 1 - pack17 rLast] [PNat, PNat + 2] rfl hinit
    rw [hPrevLen] at hwLen hbsSum
    have hw32 : (expandEqRounds rPrev [pack17 rLast, P_PACKED + 1 - pack17 rLast]).length = 32 := by simpa using hwLen
    refine ⟨bs, by omega, ?_, fun i hi => hbsBd i (by omega)⟩
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hbsSum
    omega

theorem mv3_air_expandEqBytes_props (rs : List EF3) (h1 : 2 ≤ rs.length) (h2 : rs.length ≤ 8)
    (hcan : ∀ r ∈ rs, r.canonical) :
    let buf := expandEqBytesSpec rs
    let eq := expandEqBitsEF3 rs
    buf.size = 24 * 2 ^ rs.length ∧
    (∀ i < 2 ^ rs.length, decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))) = eq.getD i EF3.zero) ∧
    (∀ i < 2 ^ rs.length, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    decodeEF3List buf (2 ^ rs.length) = eq := by
  have ⟨hLen, hMap⟩ := mv3_air_expandEqSpec_map rs (by omega) h2 hcan
  have haccConcat : ∀ (ws : List Int) (acc : ByteArray),
      expandEqBytesAcc ws acc = concatBytes ((ws.map unpack17).reverse.map encodeEF3_24) ++ acc := by
    have hEmpL : ∀ (a : ByteArray), ByteArray.empty ++ a = a := fun a => by
      apply ba_ext; rw [ba_data_append]; change #[] ++ a.data = a.data; simp
    have hEmpR : ∀ (a : ByteArray), a ++ ByteArray.empty = a := fun a => by
      apply ba_ext; rw [ba_data_append]; change a.data ++ #[] = a.data; simp
    intro ws; induction ws with
    | nil => intro acc; simp only [expandEqBytesAcc, List.map_nil, List.reverse_nil, concatBytes]; exact (hEmpL acc).symm
    | cons w tl ih =>
      intro acc; simp only [expandEqBytesAcc, ih, List.map_cons, List.reverse_cons, List.map_append, List.map_nil]
      have hcatApp : ∀ l1 l2, concatBytes (l1 ++ l2) = concatBytes l1 ++ concatBytes l2 := by
        intro l1; induction l1 with
        | nil => intro l2; simp only [List.nil_append, concatBytes]; exact (hEmpL _).symm
        | cons x xs ihc =>
          intro l2; simp only [List.cons_append, concatBytes, ihc]
          apply ba_ext; simp only [ba_data_append, Array.append_assoc]
      rw [hcatApp]; simp only [concatBytes, hEmpR]
      apply ba_ext; simp only [ba_data_append, Array.append_assoc]
  have hbufEq : expandEqBytesSpec rs = concatBytes ((expandEqBitsEF3 rs).map encodeEF3_24) := by
    unfold expandEqBytesSpec; rw [haccConcat, hMap, List.reverse_reverse]
    apply ba_ext; rw [ba_data_append]; change _ ++ #[] = _; simp
  have hcatSz : ∀ (es : List EF3), (concatBytes (es.map encodeEF3_24)).size = 24 * es.length := by
    intro es; induction es with
    | nil => rfl
    | cons e tl ih => simp only [List.map_cons, concatBytes, mv2_ba_size_append, encodeEF3_24_size, ih, List.length_cons]; omega
  have hcatExt : ∀ (es : List EF3) (i : Nat), i < es.length → (∀ e ∈ es, e.canonical) →
      decodeEF3_24 ((concatBytes (es.map encodeEF3_24)).extract (24 * i) (24 * (i + 1))) = es.getD i EF3.zero := by
    intro es; induction es with
    | nil => intro _ hi; simp at hi
    | cons e tl ih =>
      intro i hi hes
      cases i with
      | zero =>
        simp only [List.map_cons, concatBytes, Nat.mul_zero, Nat.zero_add, Nat.mul_one, List.getD_cons_zero]
        rw [mv2_ba_extract_append_left _ _ (encodeEF3_24_size e), decodeEF3_24_encodeEF3_24 e (hes e (List.Mem.head _))]
      | succ j =>
        simp only [List.map_cons, concatBytes, List.getD_cons_succ]
        have hex := ba_extract_extract (encodeEF3_24 e ++ concatBytes (tl.map encodeEF3_24))
          24 (24 + 24 * tl.length) (24 * j) 24 (by omega) (by simp at hi; omega)
        rw [show 24 + 24 * j = 24 * (j + 1) by omega, show 24 * (j + 1) + 24 = 24 * (j + 1 + 1) by omega,
            show 24 * j + 24 = 24 * (j + 1) by omega] at hex
        rw [← hex, show 24 + 24 * tl.length = (encodeEF3_24 e ++ concatBytes (tl.map encodeEF3_24)).size by
          rw [mv2_ba_size_append, encodeEF3_24_size, hcatSz],
          mv2_ba_extract_append_right _ _ (encodeEF3_24_size e)]
        exact ih j (by simp at hi; omega) (fun x hx => hes x (List.Mem.tail _ hx))
  have heqLen := mv3_air_expandEqBits_length rs
  have heqCan := mv3_air_expandEqBits_canon rs
  have hsz : (expandEqBytesSpec rs).size = 24 * 2 ^ rs.length := by rw [hbufEq, hcatSz, heqLen]
  have hext : ∀ i < 2 ^ rs.length, decodeEF3_24 ((expandEqBytesSpec rs).extract (24 * i) (24 * (i + 1))) = (expandEqBitsEF3 rs).getD i EF3.zero :=
    fun i hi => by rw [hbufEq]; exact hcatExt _ i (by omega) heqCan
  have hcanOut : ∀ i < 2 ^ rs.length, (decodeEF3_24 ((expandEqBytesSpec rs).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hext i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact heqCan _ (List.getElem_mem _)
  refine ⟨hsz, hext, hcanOut, ?_⟩
  apply List.ext_getElem
  · rw [mv2_decodeEF3List_length, heqLen]
  · intro i h1' h2'
    have hi : i < 2 ^ rs.length := by rw [mv2_decodeEF3List_length] at h1'; exact h1'
    have hg1 := mv3_air_decodeEF3List_getD (expandEqBytesSpec rs) (2 ^ rs.length) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1'] at hg1
    have hg2 := hext i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2'] at hg2
    exact hg1.trans hg2

theorem mv3_air_hornerBit2_5 (c11 c12 c13 c14 c15 : EF3)
    (h11 : c11.canonical) (h12 : c12.canonical) (h13 : c13.canonical) (h14 : c14.canonical) (h15 : c15.canonical) :
    hornerBit2Spec [c11, c12, c13, c14, c15] =
    EF3.add (EF3.add (EF3.add (EF3.add c11 (ef3Scale c12 2)) (ef3Scale c13 4)) (ef3Scale c14 8)) (ef3Scale c15 16) := by
  cases c11 with | mk a0 a1 a2 =>
  cases c12 with | mk b0 b1 b2 =>
  cases c13 with | mk c0 c1 c2 =>
  cases c14 with | mk d0 d1 d2 =>
  cases c15 with | mk e0 e1 e2 =>
  simp only [hornerBit2Spec, hornerBit2Aux, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
             EF3.add, EF3.zero, EF3.scale, fAdd, fMul, ef3Scale]
  congr 1 <;>
    (simp only [Int.zero_mul, Int.zero_add, Int.zero_emod, Int.add_emod_emod, Int.emod_add_emod,
                mv3_air_int_mul_mod_l, mv3_air_int_mul_mod_r, Int.mul_add, Int.add_mul];
     apply congrArg (· % P); omega)

theorem mv3_air_hornerBit2_10 (c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 : EF3) :
    hornerBit2Spec [c16, c17, c18, c19, c20, c21, c22, c23, c24, c25] =
    let opVal := EF3.add (EF3.add c16 (ef3Scale c17 2)) (EF3.add (ef3Scale c18 4) (ef3Scale c19 8))
    let dstVal := EF3.add (EF3.add c20 (ef3Scale c21 2)) (ef3Scale c22 4)
    let srcVal := EF3.add (EF3.add c23 (ef3Scale c24 2)) (ef3Scale c25 4)
    EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128)) := by
  cases c16; cases c17; cases c18; cases c19; cases c20; cases c21; cases c22; cases c23; cases c24; cases c25
  simp only [hornerBit2Spec, hornerBit2Aux, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
             EF3.add, EF3.zero, EF3.scale, fAdd, fMul, ef3Scale]
  congr 1 <;>
    (simp only [Int.zero_mul, Int.zero_add, Int.zero_emod, Int.add_emod_emod, Int.emod_add_emod,
                mv3_air_int_mul_mod_l, mv3_air_int_mul_mod_r, Int.mul_add, Int.add_mul];
     apply congrArg (· % P); omega)

/-! ### Hoare Wrappers for `fn80` Invokes & Inline Patterns -/



/-! ## Section 3: Hoare-Step Wrappers for `mv3` AIR Macros & Unreduced Inline Ops -/

theorem mv3_air_rt_accStep {ops ip cs alpha c acc rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hlk77 : fnLookup fn (encodeScriptNum (Int.ofNat 11)) = some mv3FnBody_77)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (ha : alpha.canonical) (hc : c.canonical) (hacc : PackedBound (4 * PNat ^ 2) acc)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (airAccStep alpha c acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 46 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 11) ::
                 encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
                 encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩ := hacc
  have h4lt : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [haccEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hresB := airAccStep_bound ha hc ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩
  apply rt_invoke cert_mv3_fn77_ACC_STEP hact hip hop hlk77 decode_mv3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, rest, ha, hc, by omega, by omega, by omega,
     by rw [← hu]; exact packedBound_fitsNum (by decide) hresB, by rw [← haccEq], rfl⟩
  rw [← hu]; exact hnext

theorem mv3_air_rt_unpkSk {ops ip cs w M rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hlk58 : fnLookup fn (encodeScriptNum (Int.ofNat 7)) = some mv3FnBody_58)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hw : PackedBound M w) (hM : M ≤ 128 * 256 ^ 16 := by decide)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 :: encodeScriptNum (unpack17 w).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 19 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 7) :: encodeScriptNum w :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hw
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 w = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  apply rt_invoke cert_mv3_fn58_UNPK_SK hact hip hop hlk58 decode_mv3FnBody_58
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, by omega, by omega, by omega, by rw [← hwEq], rfl⟩
  rw [hu] at hnext; exact hnext

theorem mv3_air_inline_add1 {ops ip cs a rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hlk24 : fnLookup fn (ByteArray.mk #[0x26]) = some mv3FnBody_24)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opRot)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opSmallInt 1)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 1) (ByteArray.mk #[0x26]))
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opInvoke)
    (ha : a.canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 4, codeSep := cs,
        stack := encodeScriptNum (ef3AddBase a 1).c2 :: encodeScriptNum (ef3AddBase a 1).c1 :: encodeScriptNum (ef3AddBase a 1).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (9 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hfeq : ef3AddBase a 1 = ⟨Int.tmod (a.c0 + Int.ofNat 1) P, a.c1, a.c2⟩ := by
    unfold ef3AddBase
    have htm : Int.tmod (a.c0 + Int.ofNat 1) P = (a.c0 + 1 % P) % P := by
      rw [show (Int.ofNat 1 : Int) = 1 from rfl, Int.tmod_eq_emod_of_nonneg (by have := ha.1.1; omega)]; rfl
    rw [htm, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]
  have hfSum : FitsNum (a.c0 + Int.ofNat 1) := by
    rw [show (Int.ofNat 1 : Int) = 1 from rfl]
    exact fitsNum_of_nonneg_lt (bound := P + 2) (by have := ha.1.1; omega) (by have := ha.1.2; omega) (by decide)
  have hfMod : FitsNum (Int.tmod (a.c0 + Int.ofNat 1) P) := by
    rw [show (Int.ofNat 1 : Int) = 1 from rfl, Int.tmod_eq_emod_of_nonneg (by have := ha.1.1; omega)]
    exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 5 + cost)))) (by omega)
  apply rt_rot hact h0 hop0
  apply rt_smallInt 1 hact h1 hop1
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact h2 hop2 (by decide) (by decide)
  apply rt_invoke cert_mv3_fn24_ADD_MOD_P_ROT2 hact h3 hop3 hlk24 decode_mv3FnBody_24
    ⟨hcfg, rfl, rfl, rfl, a.c0, Int.ofNat 1, encodeScriptNum a.c2, encodeScriptNum a.c1, rest,
     fitsNum_canon ha.1, fitsNum_small 1 (by decide), hfSum, hfMod, rfl, rfl⟩
  rw [hfeq] at hnext; exact hnext

theorem mv3_air_inline_sub2 {ops ip cs a rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hlk24 : fnLookup fn (ByteArray.mk #[0x26]) = some mv3FnBody_24)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opRot)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .push (.direct 9) (ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]))
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 1) (ByteArray.mk #[0x26]))
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opInvoke)
    (ha : a.canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 4, codeSep := cs,
        stack := encodeScriptNum (ef3SubBase a 2).c2 :: encodeScriptNum (ef3SubBase a 2).c1 :: encodeScriptNum (ef3SubBase a 2).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (9 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hP2 : (2 : Int) < P := by decide
  have hfeq : ef3SubBase a 2 = ⟨Int.tmod (a.c0 + (P - 2)) P, a.c1, a.c2⟩ := by
    unfold ef3SubBase
    have htm : Int.tmod (a.c0 + (P - 2)) P = (a.c0 - 2 % P + P) % P := by
      rw [Int.tmod_eq_emod_of_nonneg (by have := ha.1.1; omega)]
      have : (2 : Int) % P = 2 := by decide
      rw [this]; congr 1; omega
    rw [htm, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]
  have hfP2 : FitsNum (P - 2) := fitsNum_of_nonneg_lt (bound := P) (by omega) (by omega) (by decide)
  have hfSum : FitsNum (a.c0 + (P - 2)) :=
    fitsNum_of_nonneg_lt (bound := P + P) (by have := ha.1.1; omega) (by have := ha.1.2; omega) (by decide)
  have hfMod : FitsNum (Int.tmod (a.c0 + (P - 2)) P) := by
    rw [Int.tmod_eq_emod_of_nonneg (by have := ha.1.1; omega)]
    exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 5 + cost)))) (by omega)
  apply rt_rot hact h0 hop0
  apply rt_push (.direct 9) (ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]) hcfg hact h1 hop1 (by decide) (by decide)
  rw [mv3_air_pMinus2_eq]
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact h2 hop2 (by decide) (by decide)
  apply rt_invoke cert_mv3_fn24_ADD_MOD_P_ROT2 hact h3 hop3 hlk24 decode_mv3FnBody_24
    ⟨hcfg, rfl, rfl, rfl, a.c0, P - 2, encodeScriptNum a.c2, encodeScriptNum a.c1, rest,
     fitsNum_canon ha.1, hfP2, hfSum, hfMod, rfl, rfl⟩
  rw [hfeq] at hnext; exact hnext

/-- Inline `rot; push C; add; rot; rot; 1; invoke MULE` (7 ops, cost 53) for unreduced `b.c0 + C < 2P`. -/
theorem mv3_air_inline_addBase_mule {ops ip cs} {a b : EF3} {C : Nat} {encC : ByteArray} {pt : PushKind}
    {rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn) (hact : executionIsActive ctrl = true)
    (hlk35 : fnLookup fn (encodeScriptNum (Int.ofNat 1)) = some mv3FnBody_35)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opRot)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .push pt encC)
    (hpt : isMinimalPush pt encC = true) (hszC : encC.data.size ≤ 10000)
    (hencC : encC = encodeScriptNum (Int.ofNat C)) (hC : C < PNat)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .opAdd)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opRot)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opRot)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opSmallInt 1)
    (h6 : ip + 6 < ops.size) (hop6 : ops[ip + 6]'h6 = .opInvoke)
    (ha : a.canonical) (hb : b.canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 7, codeSep := cs,
        stack := encodeScriptNum (EF3.mul a (ef3AddBase b (Int.ofNat C))).c2 ::
                 encodeScriptNum (EF3.mul a (ef3AddBase b (Int.ofNat C))).c1 ::
                 encodeScriptNum (EF3.mul a (ef3AddBase b (Int.ofNat C))).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (53 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have ha0 : a.c0.toNat < 2 * PNat := by have := fpCanon_toNat_lt ha.1; omega
  have ha1 : a.c1.toNat < 2 * PNat := by have := fpCanon_toNat_lt ha.2.1; omega
  have ha2 : a.c2.toNat < 2 * PNat := by have := fpCanon_toNat_lt ha.2.2; omega
  have hb0 : b.c0.toNat + C < 2 * PNat := by have := fpCanon_toNat_lt hb.1; omega
  have hb1 : b.c1.toNat < 2 * PNat := by have := fpCanon_toNat_lt hb.2.1; omega
  have hb2 : b.c2.toNat < 2 * PNat := by have := fpCanon_toNat_lt hb.2.2; omega
  have hClt : Int.ofNat C < P := by change Int.ofNat C < Int.ofNat PNat; exact Int.ofNat_lt.mpr hC
  have hfC : FitsNum (Int.ofNat C) :=
    fitsNum_of_nonneg_lt (bound := P) (Int.natCast_nonneg C) hClt (by decide)
  have hfSum : FitsNum (b.c0 + Int.ofNat C) :=
    fitsNum_of_nonneg_lt (bound := 2 * P)
      (Int.add_nonneg hb.1.1 (Int.natCast_nonneg C))
      (by have := hb.1.2; omega) (by decide)
  have hsumEq : b.c0 + Int.ofNat C = Int.ofNat (b.c0.toNat + C) := by
    rw [← ofNat_toNat_eq hb.1.1]; rfl
  have haEq : (⟨Int.ofNat a.c0.toNat % P, Int.ofNat a.c1.toNat % P, Int.ofNat a.c2.toNat % P⟩ : EF3) = a := by
    cases a; dsimp only [EF3.canonical, FpCanon] at ha ⊢
    rw [ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1,
        Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]
  have hbEq : (⟨Int.ofNat (b.c0.toNat + C) % P, Int.ofNat b.c1.toNat % P, Int.ofNat b.c2.toNat % P⟩ : EF3) = ef3AddBase b (Int.ofNat C) := by
    unfold ef3AddBase
    have hcMod : Int.ofNat C % P = Int.ofNat C := by
      have hP : P = Int.ofNat PNat := by decide
      exact Int.emod_eq_of_lt (Int.natCast_nonneg C) (by rw [hP]; exact Int.ofNat_lt.mpr hC)
    rw [ofNat_toNat_eq hb.2.1.1, ofNat_toNat_eq hb.2.2.1, hcMod, ← hsumEq]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + cost))))))) (by omega)
  apply rt_rot hact h0 hop0
  apply rt_push pt encC hcfg hact h1 hop1 hpt hszC
  rw [hencC]
  apply rt_add hcfg hact h2 hop2 (fitsNum_canon hb.1) hfC hfSum
  rw [hsumEq]
  apply rt_rot hact h3 hop3
  apply rt_rot hact h4 hop4
  apply rt_smallInt 1 hact h5 hop5
  apply rt_invoke cert_mv3_fn35_MULE_unred hact h6 hop6 hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, a.c0.toNat, a.c1.toNat, a.c2.toNat, b.c0.toNat + C, b.c1.toNat, b.c2.toNat, rest,
     ha0, ha1, ha2, hb0, hb1, hb2,
     by rw [ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1,
            ofNat_toNat_eq hb.2.1.1, ofNat_toNat_eq hb.2.2.1],
     by rw [haEq, hbEq]⟩
  exact hnext

theorem mv3_air_ef3AddBase_pMinus1 (a : EF3) : ef3AddBase a (Int.ofNat (PNat - 1)) = ef3SubBase a 1 := by
  unfold ef3AddBase ef3SubBase; congr 1
  have h1 : Int.ofNat (PNat - 1) % P = P - 1 := by decide
  have h2 : (1 : Int) % P = 1 := by decide
  rw [h1, h2]; congr 1; omega

/-! ## Section 4: Exact 70-Byte `ROLE_HEAD` 22-Digit-Check Loop (`mv3FnBody_87.extract 361 431`) -/

/-- Exact deployed 70-byte slice of `mv3FnBody_87` (`ROLE_HEAD`, bytes `361..431`) that checks
    all 22 `SHR2` base-7 digits `dig[0..21]` canonical `< P` via `CUPK`, evaluates
    `d_i = x_i * ((x_i * (x_i^2 - 7))^2 - 36)` and folds them into the 84-constraint Horner sum. -/
def mv3DigitLoop_bytes : ByteArray := mv3FnBody_87.extract 361 431

def mv3DigitLoop_ops : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opDup, .opToAltStack, .opDup, .opDup, .opSmallInt 3, .opInvoke, .push (.direct 9) (ByteArray.mk #[0xfa, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opOver, .opSmallInt 3, .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .push (.direct 9) (ByteArray.mk #[0xdd, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opMul, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opAdd, .opSwap, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke]

set_option maxRecDepth 40000 in
theorem decode_mv3DigitLoop : decodeBytecode mv3DigitLoop_bytes = some mv3DigitLoop_ops :=
  decode_of_list_eq mv3DigitLoop_bytes mv3DigitLoop_ops (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

theorem mv3DigitLoop_ops_size : mv3DigitLoop_ops.size = 47 := rfl

private theorem digit_pack_add_const {x : EF3} {C : Nat} (hx : x.canonical) (hC : C < PNat) :
    PackedBound (2 * PNat) (pack17 x + Int.ofNat C) ∧
    unpack17 (pack17 x + Int.ofNat C) = ef3AddBase x (Int.ofNat C) := by
  have hx0 := fpCanon_toNat_lt hx.1
  have hx1 := fpCanon_toNat_lt hx.2.1
  have hx2 := fpCanon_toNat_lt hx.2.2
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hpk : pack17 x + Int.ofNat C =
      Int.ofNat ((x.c0.toNat + C) + 256 ^ 17 * (x.c1.toNat + 256 ^ 17 * x.c2.toNat)) := by
    unfold pack17
    rw [hB1, hB2, ← ofNat_toNat_eq hx.1.1, ← ofNat_toNat_eq hx.2.1.1, ← ofNat_toNat_eq hx.2.2.1]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    rw [Int.mul_add, Int.mul_comm (x.c1.toNat : Int), Int.mul_comm (x.c2.toNat : Int), Int.mul_assoc]
    omega
  refine ⟨⟨x.c0.toNat + C, x.c1.toNat, x.c2.toNat, by omega, by omega, by omega, hpk⟩, ?_⟩
  have h2P : 2 * PNat < 256 ^ 17 := by decide
  rw [hpk, unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold ef3AddBase
  have hcMod : Int.ofNat C % P = Int.ofNat C := by
    have hP : P = Int.ofNat PNat := by decide
    exact Int.emod_eq_of_lt (Int.natCast_nonneg C) (by rw [hP]; exact Int.ofNat_lt.mpr hC)
  rw [hcMod, ofNat_toNat_eq hx.2.1.1, ofNat_toNat_eq hx.2.2.1]
  have hsum : Int.ofNat (x.c0.toNat + C) = x.c0 + Int.ofNat C := by
    rw [← ofNat_toNat_eq hx.1.1]; rfl
  rw [hsum]

private theorem ef3AddBase_pMinus7 (a : EF3) : ef3AddBase a (Int.ofNat (PNat - 7)) = ef3SubBase a 7 := by
  unfold ef3AddBase ef3SubBase; congr 1
  have h1 : Int.ofNat (PNat - 7) % P = P - 7 := by decide
  have h2 : (7 : Int) % P = 7 := by decide
  rw [h1, h2]; congr 1; omega

private theorem ef3AddBase_pMinus36 (a : EF3) : ef3AddBase a (Int.ofNat (PNat - 36)) = ef3SubBase a 36 := by
  unfold ef3AddBase ef3SubBase; congr 1
  have h1 : Int.ofNat (PNat - 36) % P = P - 36 := by decide
  have h2 : (36 : Int) % P = 36 := by decide
  rw [h1, h2]; congr 1; omega

private theorem digit_add_lanes (m0 m1 m2 r0 r1 r2 : Nat) :
    Int.ofNat (m0 + 256 ^ 17 * (m1 + 256 ^ 17 * m2)) + Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) =
    Int.ofNat ((m0 + r0) + 256 ^ 17 * ((m1 + r1) + 256 ^ 17 * (m2 + r2))) := by
  change Int.ofNat ((m0 + 256 ^ 17 * (m1 + 256 ^ 17 * m2)) + (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) = _
  congr 1; generalize 256 ^ 17 = B; simp only [Nat.mul_add]; omega

private theorem digit_unpack17_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hsum : M1 + M2 < 256 ^ 17) :
    unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  obtain ⟨m0, m1, m2, hm0, hm1, hm2, rfl⟩ := hu
  obtain ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩ := hv
  rw [digit_add_lanes, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd
  congr 1 <;> simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_emod, Int.emod_emod]

private theorem digit_fitsNum_lo_hi85 {lo hi : Nat} (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
  have h1 : lo < 256 ^ 51 := Nat.lt_trans hlo (by
    rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256)))
  have h2 : hi + 1 ≤ 128 * 256 ^ 33 := by omega
  have hm : 256 ^ 51 * (hi + 1) ≤ 256 ^ 51 * (128 * 256 ^ 33) := Nat.mul_le_mul_left (256 ^ 51) h2
  have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
    rw [Nat.mul_left_comm, ← Nat.pow_add]
    rw [show 256 ^ 85 = 256 * 256 ^ 84 by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256))
  rw [Nat.mul_add, Nat.mul_one] at hm
  have hlt85 : lo + 256 ^ 51 * hi < 256 ^ 85 := by omega
  exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) hlt85

set_option maxHeartbeats 800000 in
private theorem digitLoop_iter (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alpha : EF3) (halpha : alpha.canonical)
    (rest : List ByteArray) :
    ∀ (n : Nat) (rem : ByteArray) (acc : Int) (altCur : List ByteArray),
      1 ≤ n → n ≤ 22 → rem.size = 24 * n →
      (∀ i < n, (decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1)))).canonical) →
      PackedBound (63 * PNat ^ 2) acc →
      ∃ (accOut : Int),
        PackedBound (63 * PNat ^ 2) accOut ∧
        unpack17 accOut =
          ((decodeEF3List rem n).map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) (unpack17 acc) ∧
        RunsTo (211 * n)
          { ops := mv3DigitLoop_ops, ip := 4, codeSep := cs,
            stack := rem :: encodeScriptNum acc ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                     encodeScriptNum (colsk alpha).1 :: rest,
            altStack := altCur, controlStack := .loop 3 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3DigitLoop_ops, ip := 44, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accOut ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                     encodeScriptNum (colsk alpha).1 :: rest,
            altStack := ((decodeEF3List rem n).reverse.map (fun x => encodeScriptNum (pack17 x))) ++ altCur,
            controlStack := ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 3 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk68 := mv3FnLookup_of_hasTable htbl mv3FnLookup_68
  have hlk36 := mv3_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk70 := mv3FnLookup_of_hasTable htbl mv3FnLookup_70
  have hlk53 := mv3_lk_small htbl 10 0x0a mv3FnBody_53 (mv3_enc_small 10 (by decide) (by decide)) mv3FnLookup_53
  intro n
  induction n with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro rem acc altCur _ hm hremSz hremC haccB
    let xBs := rem.extract 0 24
    let remTail := rem.extract 24 rem.size
    have hxBsSz : xBs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have htailSz : remTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega), hremSz]; omega
    let x := decodeEF3_24 xBs
    have hxC : x.canonical := hremC 0 (by omega)
    have hxpB : PackedBound (2 * PNat) (pack17 x) := packedBound_mono (by omega) (pack17_packedBound x hxC)
    have hxpF : FitsNum (pack17 x) := packedBound_fitsNum (M := 2 * PNat) (by decide) hxpB
    let x2 := EF3.mul x x
    have hx2C : x2.canonical := mv2_ef3_mul_canon _ _
    have hx2pkB : PackedBound PNat (pack17 x2) := pack17_packedBound x2 hx2C
    have ⟨hx2m7B, hx2m7U⟩ := digit_pack_add_const hx2C (C := PNat - 7) (by decide)
    rw [ef3AddBase_pMinus7] at hx2m7U
    have hx2m7F : FitsNum (pack17 x2 + Int.ofNat (PNat - 7)) := packedBound_fitsNum (M := 2 * PNat) (by decide) hx2m7B
    have hP7F : FitsNum (P - 7) := fitsNum_of_nonneg_lt (bound := P) (by decide) (by decide) (by decide)
    have hP36F : FitsNum (P - 36) := fitsNum_of_nonneg_lt (bound := P) (by decide) (by decide) (by decide)
    have hP7eq : P - 7 = Int.ofNat (PNat - 7) := by decide
    have hP36eq : P - 36 = Int.ofNat (PNat - 36) := by decide
    let y := EF3.mul (ef3SubBase x2 7) x
    have hyC : y.canonical := mv2_ef3_mul_canon _ _
    have hyEq : EF3.mul (unpack17 (pack17 x2 + Int.ofNat (PNat - 7))) (unpack17 (pack17 x)) = y := by
      rw [hx2m7U, unpack17_pack17 _ hxC]
    let y2 := EF3.mul y y
    have hy2C : y2.canonical := mv2_ef3_mul_canon _ _
    have hy2pkB : PackedBound PNat (pack17 y2) := pack17_packedBound y2 hy2C
    have ⟨hy2m36B, hy2m36U⟩ := digit_pack_add_const hy2C (C := PNat - 36) (by decide)
    rw [ef3AddBase_pMinus36] at hy2m36U
    have hy2m36F : FitsNum (pack17 y2 + Int.ofNat (PNat - 36)) := packedBound_fitsNum (M := 2 * PNat) (by decide) hy2m36B
    -- Raw Kronecker product `pack17 x * (pack17 y2 + (P - 36))` folded by `FOLD17`
    have ⟨a0, a1, a2, ha0, ha1, ha2, hxpEq⟩ := hxpB
    have ⟨b0, b1, b2, hb0, hb1, hb2, hy2mEq⟩ := hy2m36B
    have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩ :=
      mule_fold85_algebra_2P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
    let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
    let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
    let hi := s3 + 256 ^ 17 * s4
    let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
    let dPk : Int := Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))
    have hdPkB : PackedBound (60 * PNat ^ 2) dPk := ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
    have hdPkF : FitsNum dPk := packedBound_fitsNum (M := 60 * PNat ^ 2) (by decide) hdPkB
    have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := digit_fitsNum_lo_hi85 hlo hhi
    have h2P17 : 2 * PNat < 256 ^ 17 := by decide
    have h60_17 : 60 * PNat ^ 2 < 256 ^ 17 := by decide
    have hdUnp : unpack17 dPk = digitChkEF3 x := by
      dsimp only [dPk, digitChkEF3]
      rw [unpack17_of_packed (by omega) (by omega) (by omega), hc0, hc1, hc2]
      have hua : (⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ : EF3) = x := by
        rw [← unpack17_of_packed (by omega) (by omega) (by omega), ← hxpEq, unpack17_pack17 _ hxC]
      have hub : (⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ : EF3) = ef3SubBase (EF3.mul y y) 36 := by
        rw [← unpack17_of_packed (by omega) (by omega) (by omega), ← hy2mEq, hy2m36U]
      rw [hua, hub]
    -- Unpack `acc` and accumulate `mulCol17Pk (colsk alpha) (unpack17 acc) + dPk`
    obtain ⟨u0, u1, u2, hu0, hu1, hu2, haccEq⟩ := haccB
    have h63lt : 63 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have haccUnp : unpack17 acc = ⟨Int.ofNat u0 % P, Int.ofNat u1 % P, Int.ofNat u2 % P⟩ := by
      rw [haccEq]; exact unpack17_of_packed (Nat.lt_trans (Nat.lt_trans hu0 h63lt) h17) (Nat.lt_trans (Nat.lt_trans hu1 h63lt) h17) (Nat.lt_trans (Nat.lt_trans hu2 h63lt) h17)
    have haccUnpC : (unpack17 acc).canonical := mv3_air_unpack17_canon acc
    let mulAcc := mulCol17Pk (colsk alpha) (unpack17 acc)
    have hmulAccB : PackedBound (3 * PNat ^ 2) mulAcc := mv2_mulCol17Pk_packedBound alpha _ halpha haccUnpC
    have hmulAccF : FitsNum mulAcc := packedBound_fitsNum (M := 3 * PNat ^ 2) (by decide) hmulAccB
    let acc' := mulAcc + dPk
    have hacc'B : PackedBound (63 * PNat ^ 2) acc' := by
      have hadd := mv2_packedBound_add hmulAccB hdPkB
      exact packedBound_mono (by omega) hadd
    have hacc'F : FitsNum acc' := packedBound_fitsNum (M := 63 * PNat ^ 2) (by decide) hacc'B
    have hacc'U : unpack17 acc' = EF3.add (EF3.mul (unpack17 acc) alpha) (digitChkEF3 x) := by
      have h1 : unpack17 (mulAcc + dPk) = EF3.add (unpack17 mulAcc) (unpack17 dPk) :=
        digit_unpack17_add hmulAccB hdPkB (by decide)
      rw [h1, hdUnp, unpack17_mulCol17Pk alpha (unpack17 acc) halpha haccUnpC, mv3_air_ef3_mul_comm]
    have hBody : RunsTo 210
        { ops := mv3DigitLoop_ops, ip := 4, codeSep := cs,
          stack := rem :: encodeScriptNum acc ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := altCur, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3DigitLoop_ops, ip := 43, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                   remTail :: encodeScriptNum acc' ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := encodeScriptNum (pack17 x) :: altCur,
          controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+32+(1+(1+(1+(1+(1+(1+34+(1+(1+(1+(1+(1+34+(1+(1+(1+34+(1+(1+(1+(1+(1+10+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+27+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide); rw [mv3_b24_eq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by omega)) (by omega)
      apply rt_swap hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv3_fn68_CUPK hact1 (by decide) rfl hlk68 decode_mv3FnBody_68
        ⟨hcfg, htbl, rfl, rfl, rfl, xBs, _, hxBsSz, hxC, rfl, rfl⟩
      apply rt_dup hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_dup hact1 (by decide) rfl
      apply rt_dup hact1 (by decide) rfl
      apply rt_smallInt 3 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn36_MULE_PK hact1 (by decide) rfl hlk36 decode_mv3FnBody_36
        ⟨hcfg, rfl, rfl, rfl, x, x, _, hxC, hxC, rfl, rfl⟩
      apply rt_push (.direct 9) _ hcfg hact1 (by decide) rfl (by decide) (by decide); rw [mv3_air_pMinus7_eq, hP7eq]
      apply rt_add hcfg hact1 (by decide) rfl (packedBound_fitsNum (M := PNat) (by decide) hx2pkB) (by rw [← hP7eq]; exact hP7F) hx2m7F
      apply rt_over hact1 (by decide) rfl
      apply rt_smallInt 3 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact1 (by decide) rfl hlk36 decode_mv3FnBody_36
        ⟨hcfg, rfl, rfl, rfl, pack17 x2 + Int.ofNat (PNat - 7), pack17 x, _, hx2m7B, hxpB, rfl, by rw [hyEq]⟩
      apply rt_dup hact1 (by decide) rfl
      apply rt_smallInt 3 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn36_MULE_PK hact1 (by decide) rfl hlk36 decode_mv3FnBody_36
        ⟨hcfg, rfl, rfl, rfl, y, y, _, hyC, hyC, rfl, rfl⟩
      apply rt_push (.direct 9) _ hcfg hact1 (by decide) rfl (by decide) (by decide); rw [mv3_air_pMinus36_eq, hP36eq]
      apply rt_add hcfg hact1 (by decide) rfl (packedBound_fitsNum (M := PNat) (by decide) hy2pkB) (by rw [← hP36eq]; exact hP36F) hy2m36F
      apply rt_mul hcfg hact1 (by decide) rfl hxpF hy2m36F (by rw [hxpEq, hy2mEq, hprod]; exact hprodFits)
      rw [hxpEq, hy2mEq, hprod]
      apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv3_fn70_FOLD17 hact1 (by decide) rfl hlk70 decode_mv3FnBody_70
        ⟨hcfg, rfl, rfl, rfl, lo, hi, _, hlo, hhi, by rw [hfold]; exact hdPkF, rfl, by rw [hfold]⟩
      apply rt_rot hact1 (by decide) rfl
      apply rt_smallInt 5 hact1 (by decide) rfl
      apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 5 hact1 (by decide) rfl
      apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 5 hact1 (by decide) rfl
      apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 5 (by decide)) rfl
      apply rt_smallInt 3 hact1 (by decide) rfl
      apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) rfl
      apply rt_smallInt 10 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn53_MUL_COL17_PK hact1 (by decide) rfl hlk53 decode_mv3FnBody_53
        ⟨hcfg, rfl, rfl, rfl, alpha, u0, u1, u2, _, halpha, Nat.lt_trans hu0 h63lt, Nat.lt_trans hu1 h63lt, Nat.lt_trans hu2 h63lt,
         by rw [← haccEq], by rw [← haccUnp]⟩
      apply rt_add hcfg hact1 (by decide) rfl hdPkF hmulAccF (by rw [Int.add_comm]; exact hacc'F)
      rw [Int.add_comm]
      apply rt_swap hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      have htailSz' : remTail.data.size = 24 * m := htailSz
      rw [htailSz']
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega))
      exact runsTo_refl _
    have hdecHead : decodeEF3List rem (m + 1) = x :: decodeEF3List remTail m := by
      apply List.ext_getElem
      · simp [mv2_decodeEF3List_length]
      · intro i h1 h2
        have hi : i < m + 1 := by rw [mv2_decodeEF3List_length] at h1; exact h1
        have hg := mv3_air_decodeEF3List_getD rem (m + 1) i hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hg
        simp only [Option.getD_some] at hg; rw [hg]
        cases i with
        | zero => rfl
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hg2 := mv3_air_decodeEF3List_getD remTail m j (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mv2_decodeEF3List_length]; omega)] at hg2
          simp only [Option.getD_some] at hg2; rw [hg2]
          have hex := ba_extract_extract rem 24 rem.size (24 * j) 24 (by omega) (by omega)
          dsimp only [remTail]
          rw [show 24 * (j + 1) = 24 * j + 24 by omega, hex,
              show 24 * j + 24 = 24 + 24 * j by omega,
              show 24 * (j + 1 + 1) = 24 + 24 * j + 24 by omega]
    cases m with
    | zero =>
      have htailE : remTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change remTail.size = 0; rw [htailSz]
        · intro i hi; change i < remTail.size at hi; omega
      have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
      rw [hcond, htailE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv3DigitLoop_ops, ip := 43, codeSep := cs,
          stack := encodeScriptNum 1 :: ByteArray.empty :: encodeScriptNum acc' ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := encodeScriptNum (pack17 x) :: altCur, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      refine ⟨acc', hacc'B, ?_, ?_⟩
      · rw [hdecHead]; simp only [decodeEF3List, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]; exact hacc'U
      · rw [hdecHead]; simp only [decodeEF3List, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
        exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3DigitLoop_ops, ip := 43, codeSep := cs,
          stack := encodeScriptNum 0 :: remTail :: encodeScriptNum acc' ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: rest,
          altStack := encodeScriptNum (pack17 x) :: altCur, controlStack := .loop 3 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        3 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have htailC : ∀ i < m' + 1, (decodeEF3_24 (remTail.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract rem 24 rem.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [remTail]; rw [hex]; exact hremC (i + 1) (by omega)
      obtain ⟨accOut, haccOutB, haccOutU, hRec⟩ :=
        ih remTail acc' (encodeScriptNum (pack17 x) :: altCur) (by omega) (by omega) htailSz htailC hacc'B
      refine ⟨accOut, haccOutB, ?_, ?_⟩
      · rw [hdecHead, List.map_cons, List.foldl_cons, ← hacc'U]; exact haccOutU
      · rw [hdecHead, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

set_option maxHeartbeats 800000 in
/-- **Certified Shipped `ROLE_HEAD` 22-Digit-Check Loop (`mv3FnBody_87.extract 361 431`, 70 B, 47 ops):**
    Checks `airV` and all 22 `SHR2` digits `dig[0..21]` canonical `< P` via `CUPK`, evaluates
    all 22 degree-7 digit-range checks `d_i = x_i * ((x_i * (x_i^2 - 7))^2 - 36)`, folds them
    onto `airV` by `alpha`, and returns exact canonical `pack17 (ef3Horner alpha (cs_62 ++ digChks_22))`! -/
theorem cert_mv3_digitLoop :
    FnSpec mv3DigitLoop_ops (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 4704 ∧ fnOut = fn ∧
      ∃ (alpha airV : EF3) (dig : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ airV.canonical ∧ dig.size = 528 ∧
        (∀ i < 22, (decodeEF3_24 (dig.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let digL := decodeEF3List dig 22
        let res := (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) airV
        sin = encodeEF3_24 airV :: dig ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: rest ∧
        sout = encodeScriptNum (pack17 res) ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: rest ∧
        altOut = (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, alpha, airV, dig, rest, halpha, hairV, hdigSz, hdigC, hsin, hsout, halt⟩ cs ctrl hact
  rw [hcost, hfn, hsin, hsout, halt]
  clear hcost hfn hsin hsout halt
  have hlk68 := mv3FnLookup_of_hasTable htbl mv3FnLookup_68
  have hlk54 := mv3FnLookup_of_hasTable htbl mv3FnLookup_54
  have hairSz : (encodeEF3_24 airV).size = 24 := encodeEF3_24_size airV
  have hdecAir : decodeEF3_24 (encodeEF3_24 airV) = airV := decodeEF3_24_encodeEF3_24 airV hairV
  have hPre : RunsTo 36
      { ops := mv3DigitLoop_ops, ip := 0, codeSep := cs,
        stack := encodeEF3_24 airV :: dig ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3DigitLoop_ops, ip := 4, codeSep := cs,
        stack := dig :: encodeScriptNum (pack17 airV) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := alt, controlStack := .loop 3 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 32 + (1 + 1))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn68_CUPK hact (by decide) rfl hlk68 decode_mv3FnBody_68
      ⟨hcfg, htbl, rfl, rfl, rfl, encodeEF3_24 airV, _, hairSz, by rw [hdecAir]; exact hairV, rfl, by rw [hdecAir]⟩
    apply rt_swap hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hairB : PackedBound (63 * PNat ^ 2) (pack17 airV) :=
    packedBound_mono (by decide) (pack17_packedBound airV hairV)
  obtain ⟨accOut, haccOutB, haccOutU, hLoop⟩ :=
    digitLoop_iter tx idx cfg fn hcfg htbl cs ctrl hact alpha halpha rest 22 dig (pack17 airV) alt
      (by decide) (by decide) hdigSz hdigC hairB
  rw [unpack17_pack17 _ hairV] at haccOutU
  generalize decodeEF3List dig 22 = digL at haccOutU hLoop ⊢
  obtain ⟨u0, u1, u2, hu0, hu1, hu2, haccOutEq⟩ := haccOutB
  have h63lt : 63 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hresEq : (⟨Int.ofNat u0 % P, Int.ofNat u1 % P, Int.ofNat u2 % P⟩ : EF3) =
      (digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) airV := by
    rw [← unpack17_of_packed (Nat.lt_trans (Nat.lt_trans hu0 h63lt) h17) (Nat.lt_trans (Nat.lt_trans hu1 h63lt) h17) (Nat.lt_trans (Nat.lt_trans hu2 h63lt) h17), ← haccOutEq, haccOutU]
  have hPost : RunsTo 26
      { ops := mv3DigitLoop_ops, ip := 44, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum accOut ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3DigitLoop_ops, ip := mv3DigitLoop_ops.size, codeSep := cs,
        stack := encodeScriptNum (pack17 ((digL.map digitChkEF3).foldl (fun a c => EF3.add (EF3.mul a alpha) c) airV)) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: rest,
        altStack := (digL.reverse.map (fun x => encodeScriptNum (pack17 x))) ++ alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 23 + 0))) (by decide)
    apply rt_drop hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn54_CANON17 hact (by decide) rfl hlk54 decode_mv3FnBody_54
      ⟨hcfg, rfl, rfl, rfl, u0, u1, u2, _, Nat.lt_trans hu0 h63lt, Nat.lt_trans hu1 h63lt, Nat.lt_trans hu2 h63lt, by rw [← haccOutEq], by rw [hresEq]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

end CashVM.MiniVmV3Cert
