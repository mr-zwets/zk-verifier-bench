import CashVM.HoareStep
import CashVM.WhirD13V2Spec
import CashVM.WhirD13V2CertEqMle

/-!
# CashVM.WhirD13V2CertW0

Direct zero-`sorry` Lean 4 bytecode certification of:
- `114` (`EVAL_W0`, 570 B, 455 ops, 4 loops, 0 ifs) — WHIR `M_0 = 13` analytic weight &
  block-spread Libra mask polynomial evaluation `W_0(z)` over `F_{p³}`.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

set_option maxRecDepth 2000

namespace CashVM.WhirD13V2Spec

open CashVM
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert

/-! ## Mathematical Specification of `EVAL_W0` (`fn 114`) -/

/-- Single column-weight multiplicative update `((1 - z) + g·z) · acc = (1 + z·(g - 1)) · acc`. -/
def colwStepEF3 (acc g z : EF3) : EF3 :=
  EF3.mul (EF3.addBase (EF3.mul z (EF3.sub g EF3.one)) 1) acc

/-- Pure `EF3` multilinear equality evaluation `∏_{i} eq(a_i, b_i)` over two lists. -/
def evalEqListEF3 : List EF3 → List EF3 → EF3
  | a :: as, b :: bs =>
    (as.zip bs).foldl (fun acc p => EF3.mul acc (EF3.eqFactor p.1 p.2)) (EF3.eqFactor a b)
  | _, _ => EF3.one

/-- Pure `EF3` single-variable equality tensor expansion step (MSB-last stack order). -/
def eqTensorStepEF3 (r : EF3) : List EF3 → List EF3
  | [] => []
  | w :: ws => EF3.mul r w :: EF3.sub w (EF3.mul r w) :: eqTensorStepEF3 r ws

/-- Pure `EF3` multi-variable equality tensor expansion rounds. -/
def eqTensorRoundsEF3 : List EF3 → List EF3 → List EF3
  | [], ws => ws
  | r :: rs, ws => eqTensorRoundsEF3 rs (eqTensorStepEF3 r ws)

/-- Pure `EF3` equality tensor `eq(·, rs)` in MSB-last order (`eq[63 - j] = eq(j, rs)` for `k = 6`). -/
def eqTensorEF3 (rs : List EF3) : List EF3 :=
  match rs.reverse with
  | [] => [EF3.one]
  | rLast :: rPrev => eqTensorRoundsEF3 rPrev [rLast, EF3.sub EF3.one rLast]

/-- Pure `EF3` mathematical specification of WHIR `W_0(z)` (`M_0 = 13`, 32-column witness +
    block-spread degree-8 zerocheck & degree-2 shift Libra masks):
    - `z`: 13-element evaluation point `[z_0, ..., z_12]`
    - `rZc`: 7-element zerocheck row point `[r_0, ..., r_6]`
    - `rSh`: 7-element shift row point `[rp_0, ..., rp_6]`
    - `gamma`, `beta`, `eta`: column & batching challenges in `F_{p³}`. -/
def evalW0Spec (z rZc rSh : List EF3) (gamma beta eta : EF3) : EF3 :=
  let getZ i := z.getD i EF3.zero
  let getR i := rZc.getD i EF3.zero
  let getRp i := rSh.getD i EF3.zero
  -- 1. Witness column-weight `colWGamma` (5 bits `z_8..z_12`)
  let cG1 := colwStepEF3 EF3.one gamma (getZ 8);    let g1 := EF3.sq gamma
  let cG2 := colwStepEF3 cG1 g1 (getZ 9);           let g2 := EF3.sq g1
  let cG3 := colwStepEF3 cG2 g2 (getZ 10);          let g3 := EF3.sq g2
  let cG4 := colwStepEF3 cG3 g3 (getZ 11);          let g4 := EF3.sq g3
  let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
  let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
  let termA := EF3.mul colWGamma (evalEqListEF3 rZc zRow)
  -- 2. Shift column-weight `colWBeta` (12 columns: `lo8` + `hi4`) & combined witness term `witVal`
  let cB1 := colwStepEF3 EF3.one beta (getZ 8);     let b1 := EF3.sq beta
  let cB2 := colwStepEF3 cB1 b1 (getZ 9);           let b2 := EF3.sq b1
  let b3 := EF3.sq b2
  let hi4 := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (getZ 12)
  let lo8 := EF3.mul (EF3.mul (colwStepEF3 EF3.one b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
  let colWBeta := EF3.mul cB2 (EF3.add lo8 hi4)
  let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 rSh zRow)) eta
  let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
  -- 3. 6-variable equality tensor `eq6` on `z[6..12)` (`e j = eq(j, z[6..12))`)
  let eq6 := eqTensorEF3 [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  let e j := eq6.getD (63 - j) EF3.zero
  let eq0 := e 0
  let sumZc := EF3.oneMinus
    (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
  let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (e (i + 1))) EF3.zero
  let dotSh := (List.range 7).foldl
    (fun acc j =>
      let rj := getRp j
      EF3.add acc (EF3.mul rj (EF3.add (EF3.mul rj (e (2 * j + 2))) (e (2 * j + 1)))))
    EF3.zero
  let dotZc := (List.range 7).foldl
    (fun acc j =>
      let rj := getR j
      let poly := [8, 7, 6, 5, 4, 3, 2, 1].foldl
        (fun h d => EF3.add (EF3.mul rj h) (e (8 * j + d))) EF3.zero
      EF3.add acc (EF3.mul rj poly))
    EF3.zero
  -- 4. Powers `eta^2..eta^5` and combined Libra mask term
  let eta2 := EF3.sq eta
  let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta
  let eta5 := EF3.mul eta4 eta
  let zcMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2)
    (EF3.mul (EF3.add eq0 dotZc) eta3)
  let shMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4)
    (EF3.mul (EF3.add eq0 dotSh) eta5)
  let libraCore := EF3.add (EF3.mul zcMask (EF3.oneMinus (getZ 12))) (EF3.mul shMask (getZ 12))
  let libraScaled := EF3.mul
    (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4)))
      (EF3.oneMinus (getZ 5)))
    (getZ 0)
  -- 5. Cubic extension basis spread `laneW(z_1, z_2) = (1-z_1)(1-z_2) + w·z_1(1-z_2) + w²·(1-z_1)z_2`
  let u := EF3.oneMinus (getZ 1)
  let v := EF3.oneMinus (getZ 2)
  let uv := EF3.mul u v
  let laneW := EF3.add uv
    (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.sub v uv)) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
  EF3.add (EF3.mul libraScaled laneW) witVal

end CashVM.WhirD13V2Spec

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

/-! ## Section 1: Chunked Opcode Definitions, `decode_v2FnBody_114`, and O(1) Chunk Indexing -/

private def v2Fn114_c0 : Array Opcode :=
  #[
    .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 5, .opSmallInt 3, .opInvoke,
    .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 11,
    .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 11, .opPick,
    .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]),
    .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 16,
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .op2Drop, .opDrop, .opSmallInt 7,
    .opPick, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke
  ]
private def v2Fn114_b0 : List UInt8 :=
  [
    0x51, 0x00, 0x00, 0x55, 0x53, 0x8a, 0x5b, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x1b, 0x8a, 0x5b, 0x79,
    0x02, 0xd8, 0x00, 0x01, 0x1b, 0x8a, 0x5b, 0x79, 0x02, 0xf0, 0x00, 0x01, 0x1b, 0x8a, 0x5b, 0x79,
    0x02, 0x08, 0x01, 0x01, 0x1b, 0x8a, 0x5b, 0x79, 0x02, 0x20, 0x01, 0x60, 0x8a, 0x01, 0x45, 0x8a,
    0x6d, 0x75, 0x57, 0x79, 0x59, 0x79, 0x01, 0x18, 0x01, 0x23, 0x8a, 0x01, 0x35, 0x8a, 0x00, 0x8a
  ]

private def v2Fn114_c1 : Array Opcode :=
  #[
    .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 7, .opSmallInt 3, .opInvoke,
    .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 14,
    .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x15]),
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 11, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 11, .opInvoke, .opToAltStack,
    .opToAltStack, .opToAltStack
  ]
private def v2Fn114_b1 : List UInt8 :=
  [
    0x51, 0x00, 0x00, 0x57, 0x53, 0x8a, 0x5e, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x1b, 0x8a, 0x5e, 0x79,
    0x02, 0xd8, 0x00, 0x01, 0x1b, 0x8a, 0x01, 0x12, 0x8a, 0x01, 0x1e, 0x8a, 0x01, 0x11, 0x79, 0x02,
    0xf0, 0x00, 0x01, 0x15, 0x8a, 0x01, 0x11, 0x79, 0x02, 0x08, 0x01, 0x5b, 0x8a, 0x01, 0x11, 0x79,
    0x02, 0x20, 0x01, 0x5b, 0x8a, 0x6b, 0x6b, 0x6b
  ]

private def v2Fn114_c2 : Array Opcode :=
  #[
    .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]),
    .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke,
    .op2Drop, .opDrop, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x15]),
    .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke,
    .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty,
    .opInvoke
  ]
private def v2Fn114_b2 : List UInt8 :=
  [
    0x51, 0x00, 0x00, 0x01, 0x2b, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xf0, 0x00, 0x60, 0x8a, 0x01, 0x45,
    0x8a, 0x6d, 0x75, 0x5e, 0x79, 0x02, 0x08, 0x01, 0x01, 0x15, 0x8a, 0x5e, 0x79, 0x02, 0x20, 0x01,
    0x01, 0x15, 0x8a, 0x6c, 0x6c, 0x6c, 0x51, 0x8a, 0x00, 0x8a
  ]

private def v2Fn114_c3 : Array Opcode :=
  #[
    .opSmallInt 9, .opPick, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x23]),
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6,
    .opSmallInt 15, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opSmallInt 3,
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2,
    .opInvoke
  ]
private def v2Fn114_b3 : List UInt8 :=
  [
    0x59, 0x79, 0x5c, 0x79, 0x01, 0x18, 0x01, 0x23, 0x8a, 0x01, 0x35, 0x8a, 0x00, 0x8a, 0x56, 0x5f,
    0x8a, 0x51, 0x8a, 0x58, 0x53, 0x8a, 0x01, 0x18, 0x8a, 0x00, 0x8a, 0x52, 0x8a
  ]

private def v2Fn114_c4 : Array Opcode :=
  #[
    .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]),
    .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opAdd, .opAdd,
    .opAdd, .opAdd, .opAdd, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick,
    .opAdd, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opSmallInt 2,
    .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 4, .opInvoke,
    .opSmallInt 2, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x37])
  ]
private def v2Fn114_b4 : List UInt8 :=
  [
    0x56, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x01, 0x33, 0x8a, 0x93,
    0x93, 0x93, 0x93, 0x93, 0x93, 0x01, 0x39, 0x79, 0x93, 0x54, 0x8a, 0x01, 0x18, 0x8a, 0x52, 0x8a,
    0x6b, 0x01, 0x38, 0x79, 0x54, 0x8a, 0x52, 0x8a, 0x6b, 0x01, 0x37, 0x79, 0x01, 0x37
  ]

private def v2Fn114_c5 : Array Opcode :=
  #[
    .opBegin, .opDup, .op1Add, .opPick, .opRot, .opAdd,
    .opSwap, .op1Sub, .opDup, .push (.direct 1) (ByteArray.mk #[0x2a]), .opNumEqual, .opUntil,
    .opDrop, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack,
    .opSmallInt 14, .opBegin, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSwap, .op1Sub,
    .opDup, .opNot, .opUntil, .opDrop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4c]),
    .opPick
  ]
private def v2Fn114_b5 : List UInt8 :=
  [
    0x65, 0x76, 0x8b, 0x79, 0x7b, 0x93, 0x7c, 0x8c, 0x76, 0x01, 0x2a, 0x9c, 0x66, 0x75, 0x54, 0x8a,
    0x52, 0x8a, 0x6b, 0x5e, 0x65, 0x01, 0x38, 0x79, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x00, 0x01,
    0x4c, 0x79
  ]

private def v2Fn114_c6 : Array Opcode :=
  #[
    .opBegin, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .opUntil,
    .opDrop, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack,
    .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opBegin, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .opUntil, .opDrop, .opSmallInt 4, .opInvoke,
    .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opInvoke, .opFromAltStack,
    .opFromAltStack, .opFromAltStack, .opFromAltStack
  ]
private def v2Fn114_b6 : List UInt8 :=
  [
    0x65, 0x01, 0x50, 0x8a, 0x01, 0x47, 0x8a, 0x66, 0x75, 0x54, 0x8a, 0x52, 0x8a, 0x6b, 0x00, 0x01,
    0x3f, 0x79, 0x65, 0x01, 0x50, 0x8a, 0x01, 0x1d, 0x8a, 0x01, 0x1d, 0x8a, 0x01, 0x1d, 0x8a, 0x01,
    0x1d, 0x8a, 0x01, 0x1d, 0x8a, 0x01, 0x1d, 0x8a, 0x01, 0x47, 0x8a, 0x66, 0x75, 0x54, 0x8a, 0x53,
    0x7a, 0x75, 0x52, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c
  ]

private def v2Fn114_c7 : Array Opcode :=
  #[
    .opSmallInt 6, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]),
    .opInvoke, .opSmallInt 9, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke,
    .opSmallInt 9, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 9,
    .opSmallInt 15, .opInvoke, .opSmallInt 2, .opInvoke, .opFromAltStack, .opSwap,
    .opCat, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap,
    .opCat
  ]
private def v2Fn114_b7 : List UInt8 :=
  [
    0x56, 0x53, 0x8a, 0x01, 0x1e, 0x8a, 0x01, 0x24, 0x8a, 0x59, 0x5f, 0x8a, 0x01, 0x24, 0x8a, 0x59,
    0x5f, 0x8a, 0x01, 0x24, 0x8a, 0x59, 0x5f, 0x8a, 0x52, 0x8a, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e,
    0x6c, 0x7c, 0x7e
  ]

private def v2Fn114_c8 : Array Opcode :=
  #[
    .opSmallInt 2, .opSmallInt 3, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke,
    .opSmallInt 4, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke,
    .opSmallInt 1, .opInvoke, .opSmallInt 3, .opSmallInt 15, .opInvoke, .opSmallInt 5,
    .opSmallInt 3, .opInvoke, .opSmallInt 11, .opSmallInt 3, .opInvoke, .opSmallInt 1,
    .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 11, .opInvoke,
    .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x15]),
    .opInvoke
  ]
private def v2Fn114_b8 : List UInt8 :=
  [
    0x52, 0x53, 0x8a, 0x02, 0x80, 0x00, 0x01, 0x1f, 0x8a, 0x54, 0x53, 0x8a, 0x01, 0x40, 0x01, 0x1f,
    0x8a, 0x51, 0x8a, 0x53, 0x5f, 0x8a, 0x55, 0x53, 0x8a, 0x5b, 0x53, 0x8a, 0x51, 0x8a, 0x56, 0x79,
    0x01, 0x18, 0x5b, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x02, 0x20, 0x01, 0x01, 0x15, 0x8a
  ]

private def v2Fn114_c9 : Array Opcode :=
  #[
    .opSmallInt 5, .opSmallInt 3, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke,
    .opSmallInt 9, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke,
    .opSmallInt 1, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 11,
    .opInvoke, .opSmallInt 8, .opSmallInt 3, .opInvoke, .opSmallInt 13, .opSmallInt 3,
    .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke,
    .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 11,
    .opInvoke, .opSmallInt 1, .opInvoke
  ]
private def v2Fn114_b9 : List UInt8 :=
  [
    0x55, 0x53, 0x8a, 0x02, 0x80, 0x00, 0x01, 0x1f, 0x8a, 0x59, 0x53, 0x8a, 0x01, 0x40, 0x01, 0x1f,
    0x8a, 0x51, 0x8a, 0x56, 0x79, 0x01, 0x30, 0x5b, 0x8a, 0x58, 0x53, 0x8a, 0x5d, 0x53, 0x8a, 0x51,
    0x8a, 0x59, 0x01, 0x19, 0x8a, 0x51, 0x8a, 0x01, 0x12, 0x79, 0x02, 0x20, 0x01, 0x5b, 0x8a, 0x51,
    0x8a
  ]

private def v2Fn114_c10 : Array Opcode :=
  #[
    .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 15,
    .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 15, .opPick,
    .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 15, .opSmallInt 15, .opInvoke,
    .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]),
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 16, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke,
    .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick,
    .opSmallInt 8, .opInvoke
  ]
private def v2Fn114_b10 : List UInt8 :=
  [
    0x5f, 0x79, 0x01, 0x48, 0x01, 0x15, 0x8a, 0x5f, 0x79, 0x01, 0x60, 0x01, 0x15, 0x8a, 0x5f, 0x79,
    0x01, 0x78, 0x01, 0x15, 0x8a, 0x5f, 0x5f, 0x8a, 0x5f, 0x79, 0x01, 0x18, 0x60, 0x8a, 0x01, 0x18,
    0x8a, 0x01, 0x12, 0x79, 0x01, 0x30, 0x60, 0x8a, 0x01, 0x18, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55,
    0x79, 0x01, 0x25, 0x8a, 0x01, 0x2b, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x58, 0x8a
  ]

private def v2Fn114_c11 : Array Opcode :=
  #[
    .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opRot, .opRot, .opSmallInt 8, .opRoll,
    .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opPick,
    .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opSwap,
    .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty,
    .opInvoke, .opSmallInt 9, .opSmallInt 3, .opInvoke, .opSmallInt 1, .opInvoke,
    .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opDrop,
    .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack
  ]
private def v2Fn114_b11 : List UInt8 :=
  [
    0x01, 0x22, 0x8a, 0x7b, 0x7b, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x79, 0x58, 0x79, 0x58,
    0x79, 0x58, 0x8a, 0x01, 0x22, 0x8a, 0x7c, 0x01, 0x22, 0x8a, 0x7c, 0x7b, 0x51, 0x8a, 0x51, 0x8a,
    0x00, 0x8a, 0x59, 0x53, 0x8a, 0x51, 0x8a, 0x6b, 0x6b, 0x6b, 0x01, 0x3a, 0x8a, 0x75, 0x75, 0x6c,
    0x6c, 0x6c
  ]


private def v2Fn114_p01 : Array Opcode := v2Fn114_c0 ++ v2Fn114_c1
private def v2Fn114_p23 : Array Opcode := v2Fn114_c2 ++ v2Fn114_c3
private def v2Fn114_p45 : Array Opcode := v2Fn114_c4 ++ v2Fn114_c5
private def v2Fn114_p67 : Array Opcode := v2Fn114_c6 ++ v2Fn114_c7
private def v2Fn114_p89 : Array Opcode := v2Fn114_c8 ++ v2Fn114_c9
private def v2Fn114_p1011 : Array Opcode := v2Fn114_c10 ++ v2Fn114_c11
private def v2Fn114_q0 : Array Opcode := v2Fn114_p01 ++ v2Fn114_p23
private def v2Fn114_q1 : Array Opcode := v2Fn114_p45 ++ v2Fn114_p67
private def v2Fn114_q2 : Array Opcode := v2Fn114_p89 ++ v2Fn114_p1011
private def v2Fn114_q01 : Array Opcode := v2Fn114_q0 ++ v2Fn114_q1

def v2FnOps_114 : Array Opcode := v2Fn114_q01 ++ v2Fn114_q2

private def v2Fn114_bChunks : List (List UInt8) :=
  [v2Fn114_b0, v2Fn114_b1, v2Fn114_b2, v2Fn114_b3, v2Fn114_b4, v2Fn114_b5,
   v2Fn114_b6, v2Fn114_b7, v2Fn114_b8, v2Fn114_b9, v2Fn114_b10, v2Fn114_b11]

private def v2Fn114_oChunks : List (Array Opcode) :=
  [v2Fn114_c0, v2Fn114_c1, v2Fn114_c2, v2Fn114_c3, v2Fn114_c4, v2Fn114_c5,
   v2Fn114_c6, v2Fn114_c7, v2Fn114_c8, v2Fn114_c9, v2Fn114_c10, v2Fn114_c11]

set_option maxRecDepth 2000 in
theorem decode_v2FnBody_114 : decodeBytecode v2FnBody_114 = some v2FnOps_114 := by
  refine decode_of_chunks_eq v2FnBody_114 v2FnOps_114 v2Fn114_bChunks v2Fn114_oChunks
    (by decide)
    (by simp [v2FnOps_114, v2Fn114_q01, v2Fn114_q0, v2Fn114_q1, v2Fn114_q2,
              v2Fn114_p01, v2Fn114_p23, v2Fn114_p45, v2Fn114_p67, v2Fn114_p89, v2Fn114_p1011,
              v2Fn114_oChunks, Array.toList_append])
    ⟨rfl, fun i h1 h2 => ?_⟩
    ?_
  · have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
              i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
      simp [v2Fn114_bChunks] at h1; omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (by decide : v2Fn114_b0 = (v2Fn114_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b1 = (v2Fn114_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b2 = (v2Fn114_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b3 = (v2Fn114_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b4 = (v2Fn114_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b5 = (v2Fn114_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b6 = (v2Fn114_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b7 = (v2Fn114_c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b8 = (v2Fn114_c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b9 = (v2Fn114_c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b10 = (v2Fn114_c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    · exact (by decide : v2Fn114_b11 = (v2Fn114_c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
  · intro o ho
    simp only [v2Fn114_oChunks, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

theorem v2FnLookup_114 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x72]) = some v2FnBody_114 := rfl

private theorem v2FnLookup_35' : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x23]) = some v2FnBody_35 := rfl
private theorem v2FnLookup_58' : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3a]) = some v2FnBody_58 := rfl

private theorem sz_p01 : v2Fn114_p01.size = 84 := by simp [v2Fn114_p01, Array.size_append]; decide
private theorem sz_p23 : v2Fn114_p23.size = 56 := by simp [v2Fn114_p23, Array.size_append]; decide
private theorem sz_p45 : v2Fn114_p45.size = 67 := by simp [v2Fn114_p45, Array.size_append]; decide
private theorem sz_p67 : v2Fn114_p67.size = 76 := by simp [v2Fn114_p67, Array.size_append]; decide
private theorem sz_p89 : v2Fn114_p89.size = 76 := by simp [v2Fn114_p89, Array.size_append]; decide
private theorem sz_p1011 : v2Fn114_p1011.size = 96 := by simp [v2Fn114_p1011, Array.size_append]; decide
private theorem sz_q0 : v2Fn114_q0.size = 140 := by simp [v2Fn114_q0, Array.size_append, sz_p01, sz_p23]
private theorem sz_q1 : v2Fn114_q1.size = 143 := by simp [v2Fn114_q1, Array.size_append, sz_p45, sz_p67]
private theorem sz_q2 : v2Fn114_q2.size = 172 := by simp [v2Fn114_q2, Array.size_append, sz_p89, sz_p1011]
private theorem sz_q01 : v2Fn114_q01.size = 283 := by simp [v2Fn114_q01, Array.size_append, sz_q0, sz_q1]
private theorem v2FnOps_114_size : v2FnOps_114.size = 455 := by
  simp [v2FnOps_114, Array.size_append, sz_q01, sz_q2]

private theorem op_c0 (i : Nat) (hi : i < 46) :
    v2FnOps_114[i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c0[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_left (by rw [sz_q0]; omega)]
  unfold v2Fn114_q0
  rw [Array.getElem_append_left (by rw [sz_p01]; omega)]
  unfold v2Fn114_p01
  rw [Array.getElem_append_left (by change i < 46; omega)]; rfl

private theorem op_c1 (i : Nat) (hi : i < 38) :
    v2FnOps_114[46 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c1[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_left (by rw [sz_q0]; omega)]
  unfold v2Fn114_q0
  rw [Array.getElem_append_left (by rw [sz_p01]; omega)]
  unfold v2Fn114_p01
  rw [Array.getElem_append_right (by change 46 ≤ 46 + i; omega)]
  simp only [show v2Fn114_c0.size = 46 from rfl, Nat.add_sub_cancel_left]; rfl

private theorem op_c2 (i : Nat) (hi : i < 31) :
    v2FnOps_114[84 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c2[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_left (by rw [sz_q0]; omega)]
  unfold v2Fn114_q0
  rw [Array.getElem_append_right (by rw [sz_p01]; omega)]
  simp only [sz_p01, Nat.add_sub_cancel_left]
  unfold v2Fn114_p23
  rw [Array.getElem_append_left (by change i < 31; omega)]; rfl

private theorem op_c3 (i : Nat) (hi : i < 25) :
    v2FnOps_114[115 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c3[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_left (by rw [sz_q0]; omega)]
  unfold v2Fn114_q0
  rw [Array.getElem_append_right (by rw [sz_p01]; omega)]
  simp only [sz_p01, show 115 + i - 84 = 31 + i by omega]
  unfold v2Fn114_p23
  rw [Array.getElem_append_right (by change 31 ≤ 31 + i; omega)]
  simp only [show v2Fn114_c2.size = 31 from rfl, Nat.add_sub_cancel_left]; rfl

private theorem op_c4 (i : Nat) (hi : i < 36) :
    v2FnOps_114[140 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c4[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_right (by rw [sz_q0]; omega)]
  simp only [sz_q0, Nat.add_sub_cancel_left]
  unfold v2Fn114_q1
  rw [Array.getElem_append_left (by rw [sz_p45]; omega)]
  unfold v2Fn114_p45
  rw [Array.getElem_append_left (by change i < 36; omega)]; rfl

private theorem op_c5 (i : Nat) (hi : i < 31) :
    v2FnOps_114[176 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c5[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_right (by rw [sz_q0]; omega)]
  simp only [sz_q0, show 176 + i - 140 = 36 + i by omega]
  unfold v2Fn114_q1
  rw [Array.getElem_append_left (by rw [sz_p45]; omega)]
  unfold v2Fn114_p45
  rw [Array.getElem_append_right (by change 36 ≤ 36 + i; omega)]
  simp only [show v2Fn114_c4.size = 36 from rfl, Nat.add_sub_cancel_left]; rfl

private theorem op_c6 (i : Nat) (hi : i < 45) :
    v2FnOps_114[207 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c6[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_right (by rw [sz_q0]; omega)]
  simp only [sz_q0, show 207 + i - 140 = 67 + i by omega]
  unfold v2Fn114_q1
  rw [Array.getElem_append_right (by rw [sz_p45]; omega)]
  simp only [sz_p45, Nat.add_sub_cancel_left]
  unfold v2Fn114_p67
  rw [Array.getElem_append_left (by change i < 45; omega)]; rfl

private theorem op_c7 (i : Nat) (hi : i < 31) :
    v2FnOps_114[252 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c7[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_left (by rw [sz_q01]; omega)]
  unfold v2Fn114_q01
  rw [Array.getElem_append_right (by rw [sz_q0]; omega)]
  simp only [sz_q0, show 252 + i - 140 = 112 + i by omega]
  unfold v2Fn114_q1
  rw [Array.getElem_append_right (by rw [sz_p45]; omega)]
  simp only [sz_p45, show 112 + i - 67 = 45 + i by omega]
  unfold v2Fn114_p67
  rw [Array.getElem_append_right (by change 45 ≤ 45 + i; omega)]
  simp only [show v2Fn114_c6.size = 45 from rfl, Nat.add_sub_cancel_left]; rfl

private theorem op_c8 (i : Nat) (hi : i < 37) :
    v2FnOps_114[283 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c8[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_right (by rw [sz_q01]; omega)]
  simp only [sz_q01, Nat.add_sub_cancel_left]
  unfold v2Fn114_q2
  rw [Array.getElem_append_left (by rw [sz_p89]; omega)]
  unfold v2Fn114_p89
  rw [Array.getElem_append_left (by change i < 37; omega)]; rfl

private theorem op_c9 (i : Nat) (hi : i < 39) :
    v2FnOps_114[320 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c9[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_right (by rw [sz_q01]; omega)]
  simp only [sz_q01, show 320 + i - 283 = 37 + i by omega]
  unfold v2Fn114_q2
  rw [Array.getElem_append_left (by rw [sz_p89]; omega)]
  unfold v2Fn114_p89
  rw [Array.getElem_append_right (by change 37 ≤ 37 + i; omega)]
  simp only [show v2Fn114_c8.size = 37 from rfl, Nat.add_sub_cancel_left]; rfl

private theorem op_c10 (i : Nat) (hi : i < 50) :
    v2FnOps_114[359 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c10[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_right (by rw [sz_q01]; omega)]
  simp only [sz_q01, show 359 + i - 283 = 76 + i by omega]
  unfold v2Fn114_q2
  rw [Array.getElem_append_right (by rw [sz_p89]; omega)]
  simp only [sz_p89, Nat.add_sub_cancel_left]
  unfold v2Fn114_p1011
  rw [Array.getElem_append_left (by change i < 50; omega)]; rfl

private theorem op_c11 (i : Nat) (hi : i < 46) :
    v2FnOps_114[409 + i]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c11[i]'hi := by
  unfold v2FnOps_114
  rw [Array.getElem_append_right (by rw [sz_q01]; omega)]
  simp only [sz_q01, show 409 + i - 283 = 126 + i by omega]
  unfold v2Fn114_q2
  rw [Array.getElem_append_right (by rw [sz_p89]; omega)]
  simp only [sz_p89, show 126 + i - 76 = 50 + i by omega]
  unfold v2Fn114_p1011
  rw [Array.getElem_append_right (by change 50 ≤ 50 + i; omega)]
  simp only [show v2Fn114_c10.size = 50 from rfl, Nat.add_sub_cancel_left]; rfl

/-! ## Section 2: Pure Algebraic, Packed Kronecker, and ByteArray Helpers -/

private theorem ef3_zero_canon : EF3.zero.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [EF3.scale, fMul, P] <;>
    first | exact Int.emod_nonneg _ pGoldilocks_ne_zero | exact Int.emod_lt_of_pos _ pGoldilocks_pos

private theorem ef3_addBase_canon (a : EF3) (s : Int) : (EF3.addBase a s).canonical := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [EF3.addBase, fAdd, P] <;>
    first | exact Int.emod_nonneg _ pGoldilocks_ne_zero | exact Int.emod_lt_of_pos _ pGoldilocks_pos

private theorem colwStepEF3_canon (acc g z : EF3) : (colwStepEF3 acc g z).canonical :=
  EF3.mul_canonical _ _

private theorem ef3_oneMinus_canon (a : EF3) : (EF3.oneMinus a).canonical :=
  EF3.sub_canonical EF3.one a

private theorem ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; congr 1 <;> rw [Int.add_comm]

private theorem ef3_add_assoc (a b c : EF3) :
    EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd; dsimp only
  congr 1 <;>
  · rw [Int.add_emod (_ % P), Int.emod_emod, ← Int.add_emod,
        Int.add_emod _ (_ % P), Int.emod_emod, ← Int.add_emod, Int.add_assoc]

private theorem ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  cases a with | mk c0 c1 c2 =>
  unfold EF3.add EF3.zero fAdd; dsimp only
  simp only [Int.add_zero]
  congr 1
  · exact Int.emod_eq_of_lt ha.1.1 ha.1.2
  · exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
  · exact Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2

private theorem ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  rw [ef3_add_comm, ef3_add_zero a ha]

private theorem ef3_mul_w_eq (e : EF3) (he : e.canonical) :
    (⟨(e.c2 * 7) % P, e.c0, e.c1⟩ : EF3) = EF3.mul ⟨0, 1, 0⟩ e := by
  unfold EF3.mul; dsimp only
  congr 1
  · rw [Int.zero_mul, Int.zero_add, Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_comm]
  · rw [Int.zero_mul, Int.zero_add, Int.one_mul, Int.zero_mul, Int.mul_zero, Int.add_zero]
    exact (Int.emod_eq_of_lt he.1.1 he.1.2).symm
  · rw [Int.zero_mul, Int.zero_add, Int.one_mul, Int.zero_mul, Int.add_zero]
    exact (Int.emod_eq_of_lt he.2.1.1 he.2.1.2).symm

private theorem ef3_mul_w2_eq (e : EF3) (he : e.canonical) :
    (⟨(e.c1 * 7) % P, (e.c2 * 7) % P, e.c0⟩ : EF3) = EF3.mul ⟨0, 0, 1⟩ e := by
  unfold EF3.mul; dsimp only
  congr 1
  · rw [Int.zero_mul, Int.zero_add, Int.zero_mul, Int.one_mul, Int.zero_add, Int.mul_comm]
  · rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_comm]
  · rw [Int.zero_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.one_mul]
    exact (Int.emod_eq_of_lt he.1.1 he.1.2).symm

private theorem foldl_ef3_add_init {α : Type} (f : α → EF3) (hf : ∀ x, (f x).canonical)
    (xs : List α) (init : EF3) (hi : init.canonical) :
    xs.foldl (fun acc x => EF3.add acc (f x)) init =
      EF3.add init (xs.foldl (fun acc x => EF3.add acc (f x)) EF3.zero) := by
  induction xs generalizing init with
  | nil => simp [ef3_add_zero init hi]
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rw [ih (EF3.add init (f x)) (EF3.add_canonical _ _),
        ih (EF3.add EF3.zero (f x)) (EF3.add_canonical _ _),
        ef3_zero_add (f x) (hf x), ef3_add_assoc]

private theorem foldl_ef3_add_rev {α : Type} (f : α → EF3) (hf : ∀ x, (f x).canonical)
    (xs : List α) :
    xs.reverse.foldl (fun acc x => EF3.add acc (f x)) EF3.zero =
      xs.foldl (fun acc x => EF3.add acc (f x)) EF3.zero := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
               ef3_zero_add (f x) (hf x)]
    rw [ih, foldl_ef3_add_init f hf tl (f x) (hf x), ef3_add_comm]

private theorem unpack17_canon (w : Int) : (unpack17 w).canonical := by
  unfold unpack17
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    first | exact Int.emod_nonneg _ pGoldilocks_ne_zero | exact Int.emod_lt_of_pos _ pGoldilocks_pos

private theorem packedBound_zero : PackedBound 1 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

private theorem unpack17_zero : unpack17 0 = EF3.zero := by
  unfold unpack17 EF3.zero; decide

private theorem packedBound_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hM : M1 + M2 ≤ 128 * 256 ^ 16) :
    PackedBound (M1 + M2) (u + v) ∧ unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hsum : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) +
              Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
              Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    simp only [Int.ofNat_eq_natCast, ← Int.natCast_add]
    congr 1
    simp only [Nat.mul_add]; omega
  refine ⟨⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, hsum⟩, ?_⟩
  rw [hsum,
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  congr 1 <;>
  · simp only [Int.ofNat_eq_natCast, Int.natCast_add]
    rw [Int.add_emod]

private theorem packedBound_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) b) := by
  let w1n := ((7 * a.c1) % P).toNat
  let w2n := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (PNat - 1) * v ≤ (PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (PNat - 1) * (PNat - 1) < PNat * PNat := by decide
    omega
  let t0 := b.c0.toNat * a.c0.toNat + b.c1.toNat * w2n + b.c2.toNat * w1n
  let t1 := b.c0.toNat * a.c1.toNat + b.c1.toNat * a.c0.toNat + b.c2.toNat * w2n
  let t2 := b.c0.toNat * a.c2.toNat + b.c1.toNat * a.c1.toNat + b.c2.toNat * a.c0.toNat
  have h3p : 3 * PNat * PNat = PNat * PNat + PNat * PNat + PNat * PNat := by
    rw [Nat.mul_assoc]; omega
  have ht0 : t0 < 3 * PNat * PNat := by
    have h1 := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.1)
    have h2 := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt hw2)
    have h3 := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw1)
    dsimp only [t0, w1n, w2n]; omega
  have ht1 : t1 < 3 * PNat * PNat := by
    have h1 := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.1)
    have h2 := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.1)
    have h3 := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt hw2)
    dsimp only [t1, w2n]; omega
  have ht2 : t2 < 3 * PNat * PNat := by
    have h1 := hml _ _ (fpCanon_toNat_lt hb.1) (fpCanon_toNat_lt ha.2.2)
    have h2 := hml _ _ (fpCanon_toNat_lt hb.2.1) (fpCanon_toNat_lt ha.2.1)
    have h3 := hml _ _ (fpCanon_toNat_lt hb.2.2) (fpCanon_toNat_lt ha.1)
    dsimp only [t2]; omega
  refine ⟨t0, t1, t2, ht0, ht1, ht2, ?_⟩
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  unfold mulCol17Pk colsk; dsimp only [t0, t1, t2, w1n, w2n]
  rw [hB1, hB2]
  conv => lhs; rw [← ofNat_toNat_eq hw1.1, ← ofNat_toNat_eq hw2.1]
  generalize ((7 * a.c1) % P).toNat = u1
  generalize ((7 * a.c2) % P).toNat = u2
  conv => lhs; rw [← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
    ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1]
  simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, ← Int.natCast_add]
  congr 1
  generalize (256 ^ 17 : Nat) = B
  have hnat : ∀ (a0 a1 a2 b0 b1 b2 v1 v2 : Nat),
      b0 * (a0 + a1 * B + a2 * (B * B)) + b1 * (v2 + a0 * B + a1 * (B * B)) +
        b2 * (v1 + v2 * B + a0 * (B * B)) =
      (b0 * a0 + b1 * v2 + b2 * v1) +
        B * ((b0 * a1 + b1 * a0 + b2 * v2) + B * (b0 * a2 + b1 * a1 + b2 * a0)) := by
    intro a0 a1 a2 b0 b1 b2 v1 v2
    have c1 : ∀ x y : Nat, x * (y * B) = B * (x * y) := fun x y => by rw [← Nat.mul_assoc, Nat.mul_comm]
    have c2 : ∀ x y : Nat, x * (y * (B * B)) = B * (B * (x * y)) := fun x y => by
      rw [← Nat.mul_assoc, Nat.mul_comm _ (B * B), Nat.mul_assoc]
    simp only [Nat.mul_add]
    rw [c1 b0 a1, c2 b0 a2, c1 b1 a0, c2 b1 a1, c1 b2 v2, c2 b2 a0]
    omega
  exact hnat a.c0.toNat a.c1.toNat a.c2.toNat b.c0.toNat b.c1.toNat b.c2.toNat u1 u2

private theorem unpack17_sub_add_P {M : Nat} {w : Int} {p : EF3}
    (hw : PackedBound M w) (hp : p.canonical) (hM : M + PNat ≤ 128 * 256 ^ 16) :
    PackedBound (M + PNat) (w - pack17 p + P_PACKED) ∧
    unpack17 (w - pack17 p + P_PACKED) = EF3.sub (unpack17 w) p := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hp0 := fpCanon_toNat_lt hp.1
  have hp1 := fpCanon_toNat_lt hp.2.1
  have hp2 := fpCanon_toNat_lt hp.2.2
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hPeq : P = Int.ofNat PNat := by decide
  have heq : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) - pack17 p + P_PACKED =
      Int.ofNat ((x0 + PNat - p.c0.toNat) + 256 ^ 17 * ((x1 + PNat - p.c1.toNat) + 256 ^ 17 * (x2 + PNat - p.c2.toNat))) := by
    unfold pack17 P_PACKED
    rw [hB1, hB2, hPeq, ← ofNat_toNat_eq hp.1.1, ← ofNat_toNat_eq hp.2.1.1, ← ofNat_toNat_eq hp.2.2.1]
    have hnat : ∀ (B a0 a1 a2 b0 b1 b2 q : Nat), b0 ≤ q → b1 ≤ q → b2 ≤ q →
        (a0 + B * (a1 + B * a2)) + (q + q * B + q * (B * B)) =
        (b0 + b1 * B + b2 * (B * B)) + ((a0 + q - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2))) := by
      intro B a0 a1 a2 b0 b1 b2 q hb0 hb1 hb2
      have e1 : b1 + (a1 + q - b1) = a1 + q := by omega
      have e2 : b2 + (a2 + q - b2) = a2 + q := by omega
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have c1 : B * a1 = a1 * B := Nat.mul_comm _ _
      have c2 : B * (B * a2) = a2 * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      have c3 : B * (a1 + q - b1) = (a1 + q - b1) * B := Nat.mul_comm _ _
      have c4 : B * (B * (a2 + q - b2)) = (a2 + q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      rw [c1, c2, c3, c4]
      have g1 : b1 * B + (a1 + q - b1) * B = a1 * B + q * B := by rw [← Nat.add_mul, e1, Nat.add_mul]
      have g2 : b2 * (B * B) + (a2 + q - b2) * (B * B) = a2 * (B * B) + q * (B * B) := by rw [← Nat.add_mul, e2, Nat.add_mul]
      omega
    have hc := congrArg Int.ofNat (hnat (256 ^ 17) x0 x1 x2 p.c0.toNat p.c1.toNat p.c2.toNat PNat (by omega) (by omega) (by omega))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hc ⊢
    omega
  refine ⟨⟨x0 + PNat - p.c0.toNat, x1 + PNat - p.c1.toNat, x2 + PNat - p.c2.toNat, by omega, by omega, by omega, heq⟩, ?_⟩
  rw [heq,
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.sub fSub; dsimp only
  have hsub : ∀ (a : Nat) (b : Int), FpCanon b →
      Int.ofNat (a + PNat - b.toNat) % P = (Int.ofNat a % P - b + P) % P := by
    intro a b hb
    have hbN := fpCanon_toNat_lt hb
    have h1 : Int.ofNat (a + PNat - b.toNat) = Int.ofNat a - b + P := by
      rw [hPeq, ← ofNat_toNat_eq hb.1]; simp only [Int.ofNat_eq_natCast]; omega
    rw [h1]
    have h2 : (Int.ofNat a - b + P) % P = (Int.ofNat a + (P - b)) % P := by congr 1; omega
    have h3 : (Int.ofNat a % P - b + P) % P = (Int.ofNat a % P + (P - b)) % P := by congr 1; omega
    rw [h2, h3, Int.add_emod (Int.ofNat a % P), Int.emod_emod, ← Int.add_emod]
  rw [hsub x0 p.c0 hp.1, hsub x1 p.c1 hp.2.1, hsub x2 p.c2 hp.2.2]

private theorem expandEqStep_unpack (r : EF3) (M : Nat) (ws acc : List Int)
    (hM : M + PNat ≤ 128 * 256 ^ 16)
    (hws : ∀ w ∈ ws, PackedBound M w) :
    (expandEqStep r ws acc).map unpack17 =
      acc.reverse.map unpack17 ++ eqTensorStepEF3 r (ws.map unpack17) := by
  induction ws generalizing acc with
  | nil => simp [expandEqStep, eqTensorStepEF3]
  | cons w tl ih =>
    simp only [expandEqStep, eqTensorStepEF3, List.map_cons]
    rw [ih _ (fun u hu => hws u (List.Mem.tail _ hu))]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    have hw := hws w (List.Mem.head _)
    have hpC : (EF3.mul r (unpack17 w)).canonical := EF3.mul_canonical _ _
    have h1 : unpack17 (pack17 (EF3.mul r (unpack17 w))) = EF3.mul r (unpack17 w) :=
      unpack17_pack17 _ hpC
    have h2 : unpack17 (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) =
              EF3.sub (unpack17 w) (EF3.mul r (unpack17 w)) :=
      (unpack17_sub_add_P hw hpC hM).2
    rw [h1, h2]

private theorem expandEqStep_bound (r : EF3) (M : Nat) (ws acc : List Int)
    (hM : M + PNat ≤ 128 * 256 ^ 16)
    (hws : ∀ w ∈ ws, PackedBound M w) (hacc : ∀ w ∈ acc, PackedBound (M + PNat) w) :
    (expandEqStep r ws acc).length = 2 * ws.length + acc.length ∧
    (∀ w ∈ expandEqStep r ws acc, PackedBound (M + PNat) w) := by
  induction ws generalizing acc with
  | nil =>
    refine ⟨by simp [expandEqStep], fun w hw => by
      simp only [expandEqStep, List.mem_reverse] at hw; exact hacc w hw⟩
  | cons w tl ih =>
    simp only [expandEqStep, List.length_cons]
    have hw := hws w (List.Mem.head _)
    have hpC : (EF3.mul r (unpack17 w)).canonical := EF3.mul_canonical _ _
    have hprodB : PackedBound (M + PNat) (pack17 (EF3.mul r (unpack17 w))) :=
      packedBound_mono (by omega) (pack17_packedBound _ hpC)
    have hcompB := (unpack17_sub_add_P hw hpC hM).1
    have hacc' : ∀ u ∈ (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: acc,
        PackedBound (M + PNat) u := by
      intro u hu
      cases hu with
      | head => exact hcompB
      | tail _ hu1 =>
        cases hu1 with
        | head => exact hprodB
        | tail _ hu2 => exact hacc u hu2
    have ⟨hlen, hbd⟩ := ih _ (fun u hu => hws u (List.Mem.tail _ hu)) hacc'
    exact ⟨by simp [List.length_cons] at hlen; omega, hbd⟩

private theorem expandEqRounds_props (rs : List EF3) (ws : List Int) (M : Nat)
    (hM : M + rs.length * PNat ≤ 128 * 256 ^ 16)
    (hws : ∀ w ∈ ws, PackedBound M w) :
    (expandEqRounds rs ws).length = ws.length * 2 ^ rs.length ∧
    (∀ w ∈ expandEqRounds rs ws, PackedBound (M + rs.length * PNat) w) ∧
    (expandEqRounds rs ws).map unpack17 = eqTensorRoundsEF3 rs (ws.map unpack17) := by
  induction rs generalizing ws M with
  | nil =>
    refine ⟨by simp [expandEqRounds], ?_, by simp [expandEqRounds, eqTensorRoundsEF3]⟩
    simpa [expandEqRounds] using hws
  | cons r tl ih =>
    simp only [expandEqRounds, eqTensorRoundsEF3, List.length_cons] at hM ⊢
    have hstep : (tl.length + 1) * PNat = tl.length * PNat + PNat := Nat.succ_mul _ _
    have hM1 : M + PNat ≤ 128 * 256 ^ 16 := by omega
    have ⟨hlen1, hbd1⟩ := expandEqStep_bound r M ws [] hM1 hws (by intro _ h; cases h)
    have hunp1 := expandEqStep_unpack r M ws [] hM1 hws
    simp only [List.reverse_nil, List.map_nil, List.nil_append] at hunp1
    have hM2 : (M + PNat) + tl.length * PNat ≤ 128 * 256 ^ 16 := by omega
    have ⟨hlen2, hbd2, hunp2⟩ := ih (expandEqStep r ws []) (M + PNat) hM2 hbd1
    refine ⟨?_, ?_, ?_⟩
    · rw [hlen2, hlen1, List.length_nil, Nat.add_zero, Nat.pow_succ]
      rw [Nat.mul_comm 2 ws.length, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tl.length)]
    · intro w hw
      have h := hbd2 w hw
      have heq : M + PNat + tl.length * PNat = M + (tl.length + 1) * PNat := by
        rw [Nat.succ_mul]; omega
      rw [heq] at h; exact h
    · rw [hunp2, hunp1]

private theorem expandEqSpec_eq6 (rs : List EF3) (hlen : rs.length = 6)
    (hcan : ∀ r ∈ rs, r.canonical) :
    (expandEqSpec rs).length = 64 ∧
    (∀ w ∈ expandEqSpec rs, PackedBound (7 * PNat) w) ∧
    (expandEqSpec rs).map unpack17 = eqTensorEF3 rs := by
  unfold expandEqSpec eqTensorEF3
  cases hrev : rs.reverse with
  | nil =>
    have := congrArg List.length hrev
    simp [hlen] at this
  | cons rLast rPrev =>
    have hprevLen : rPrev.length = 5 := by
      have := congrArg List.length hrev
      simp [hlen] at this; omega
    have hrLastC : rLast.canonical := hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
    have h1C : EF3.one.canonical := ef3_one_canon
    have hv1B : PackedBound (2 * PNat) (pack17 rLast) :=
      packedBound_mono (by omega) (pack17_packedBound rLast hrLastC)
    have hv0Eq : P_PACKED + 1 - pack17 rLast = pack17 EF3.one - pack17 rLast + P_PACKED := by
      unfold pack17 EF3.one; simp; omega
    have hv0P := unpack17_sub_add_P (pack17_packedBound EF3.one h1C) hrLastC (by decide)
    have hv0B : PackedBound (2 * PNat) (P_PACKED + 1 - pack17 rLast) := by
      rw [hv0Eq]; exact packedBound_mono (by omega) hv0P.1
    have hpairB : ∀ u ∈ [pack17 rLast, P_PACKED + 1 - pack17 rLast], PackedBound (2 * PNat) u := by
      intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl; exact hv1B; exact hv0B
    have h7lt : 2 * PNat + rPrev.length * PNat ≤ 128 * 256 ^ 16 := by rw [hprevLen]; decide
    have ⟨hl, hb, hu⟩ := expandEqRounds_props rPrev [pack17 rLast, P_PACKED + 1 - pack17 rLast] (2 * PNat) h7lt hpairB
    refine ⟨by rw [hl, hprevLen]; simp only [List.length_cons, List.length_nil], ?_, ?_⟩
    · intro w hw
      have h := hb w hw
      rw [hprevLen] at h
      exact packedBound_mono (by omega) h
    · rw [hu]
      have hmap : ([pack17 rLast, P_PACKED + 1 - pack17 rLast]).map unpack17 = [rLast, EF3.sub EF3.one rLast] := by
        simp only [List.map_cons, List.map_nil, unpack17_pack17 rLast hrLastC]
        rw [hv0Eq, hv0P.2, unpack17_pack17 EF3.one h1C]
      rw [hmap]

private theorem ba_size_append_w0 (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size; rw [ba_data_append, Array.size_append]

private theorem ba_extract_full (b : ByteArray) (n : Nat) (h : b.size = n) :
    b.extract 0 n = b := by
  apply ba_ext
  rw [ba_data_extract b 0 n (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
  have : b.data.toList.length = n := h
  rw [← this, List.take_length]

private theorem ba_extract_append_left_w0 (a b : ByteArray) : (a ++ b).extract 0 a.size = a := by
  apply ba_ext; rw [ba_data_extract _ 0 a.size (Nat.zero_le _)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append,
             List.drop_zero, Nat.sub_zero]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.take_left]

private theorem ba_extract_append_right_w0 (a b : ByteArray) : (a ++ b).extract a.size (a ++ b).size = b := by
  have hle : a.size ≤ (a ++ b).size := by rw [ba_size_append_w0]; omega
  apply ba_ext; rw [ba_data_extract _ a.size (a ++ b).size hle]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, ba_data_append, Array.toList_append]
  have hlen : a.size = a.data.toList.length := rfl; rw [hlen, List.drop_left]
  apply List.take_of_length_le
  have : (a ++ b).size = a.size + b.size := ba_size_append_w0 a b
  change b.size ≤ (a ++ b).size - a.size; omega

private theorem ba_extract_concat4 (a b c d : ByteArray)
    (ha : a.size = 24) (hb : b.size = 24) (hc : c.size = 24) (hd : d.size = 24) :
    let blob := a ++ (b ++ (c ++ d))
    blob.size = 96 ∧
    blob.extract 0 24 = a ∧ blob.extract 24 48 = b ∧
    blob.extract 48 72 = c ∧ blob.extract 72 96 = d := by
  dsimp only
  have hs3 : (c ++ d).size = 48 := by rw [ba_size_append_w0, hc, hd]
  have hs2 : (b ++ (c ++ d)).size = 72 := by rw [ba_size_append_w0, hb, hs3]
  have hs1 : (a ++ (b ++ (c ++ d))).size = 96 := by rw [ba_size_append_w0, ha, hs2]
  have hla : a.data.toList.length = 24 := ha
  have hlb : b.data.toList.length = 24 := hb
  have hlc : c.data.toList.length = 24 := hc
  have hld : d.data.toList.length = 24 := hd
  have hlist : (a ++ (b ++ (c ++ d))).data.toList =
      a.data.toList ++ b.data.toList ++ c.data.toList ++ d.data.toList := by
    simp only [ba_data_append, Array.toList_append, List.append_assoc]
  have hex : ∀ (s e : Nat) (hle : s ≤ e),
      ((a ++ (b ++ (c ++ d))).extract s e).data.toList =
        ((a.data.toList ++ b.data.toList ++ c.data.toList ++ d.data.toList).drop s).take (e - s) := by
    intro s e hle
    rw [ba_data_extract _ s e hle, Array.toList_extract, List.extract_eq_take_drop, hlist]
  refine ⟨hs1, ?_, ?_, ?_, ?_⟩
  · apply ba_ext; apply Array.toList_inj.mp
    rw [hex 0 24 (by decide), List.drop_zero, Nat.sub_zero, List.append_assoc, List.append_assoc]
    rw [← hla, List.take_left]
  · apply ba_ext; apply Array.toList_inj.mp
    rw [hex 24 48 (by decide), show 48 - 24 = 24 from rfl, List.append_assoc, List.append_assoc]
    have hd1 : (a.data.toList ++ (b.data.toList ++ (c.data.toList ++ d.data.toList))).drop 24 =
        b.data.toList ++ (c.data.toList ++ d.data.toList) := by rw [← hla]; exact List.drop_left
    rw [hd1, ← hlb, List.take_left]
  · apply ba_ext; apply Array.toList_inj.mp
    rw [hex 48 72 (by decide), show 72 - 48 = 24 from rfl, List.append_assoc,
        show 48 = (a.data.toList ++ b.data.toList).length by simp [hla, hlb],
        List.drop_left, ← hlc, List.take_left]
  · apply ba_ext; apply Array.toList_inj.mp
    rw [hex 72 96 (by decide), show 96 - 72 = 24 from rfl,
        show 72 = (a.data.toList ++ b.data.toList ++ c.data.toList).length by simp [hla, hlb, hlc],
        List.drop_left, ← hld, List.take_length]

private theorem decodeEF3List_len_w0 (bs : ByteArray) (k : Nat) : (decodeEF3List bs k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [decodeEF3List, ih]

private theorem decodeEF3List_getD (bs : ByteArray) (k i : Nat) (hi : i < k) :
    (decodeEF3List bs k).getD i EF3.zero = decodeEF3_24 (bs.extract (24 * i) (24 * (i + 1))) := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [decodeEF3List]
    have hlen := decodeEF3List_len_w0 bs m
    by_cases him : i < m
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < (decodeEF3List bs m).length)]
      exact ih him
    · have heq : i = m := by omega
      subst heq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (decodeEF3List bs i).length ≤ i),
                 hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem ba_append_extract_adj (bs : ByteArray) (a b c : Nat)
    (hab : a ≤ b) (hbc : b ≤ c) (_hc : c ≤ bs.size) :
    bs.extract a b ++ bs.extract b c = bs.extract a c := by
  apply ba_ext
  rw [ba_data_append, ba_data_extract bs a b (by omega), ba_data_extract bs b c (by omega),
      ba_data_extract bs a c (by omega)]
  apply Array.toList_inj.mp
  simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  have h1 : bs.data.toList.drop b = (bs.data.toList.drop a).drop (b - a) := by
    rw [List.drop_drop, show a + (b - a) = b by omega]
  rw [h1, ← List.take_add]
  congr 1; omega

private theorem ba_append_empty_r (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply ba_ext; rw [ba_data_append]
  change b.data ++ #[] = b.data; exact Array.append_empty

private theorem concatBytes_slices7 (bs : ByteArray) (hsz : bs.size = 168) :
    concatBytes [bs.extract 0 24, bs.extract 24 48, bs.extract 48 72, bs.extract 72 96,
                 bs.extract 96 120, bs.extract 120 144, bs.extract 144 168] = bs := by
  simp only [concatBytes]
  rw [ba_append_empty_r]
  rw [ba_append_extract_adj bs 120 144 168 (by decide) (by decide) (by omega)]
  rw [ba_append_extract_adj bs 96 120 168 (by decide) (by decide) (by omega)]
  rw [ba_append_extract_adj bs 72 96 168 (by decide) (by decide) (by omega)]
  rw [ba_append_extract_adj bs 48 72 168 (by decide) (by decide) (by omega)]
  rw [ba_append_extract_adj bs 24 48 168 (by decide) (by decide) (by omega)]
  rw [ba_append_extract_adj bs 0 24 168 (by decide) (by decide) (by omega)]
  exact ba_extract_full bs 168 hsz

private theorem decodeEF3List_7_eq (bs : ByteArray) :
    decodeEF3List bs 7 =
      [decodeEF3_24 (bs.extract 0 24), decodeEF3_24 (bs.extract 24 48),
       decodeEF3_24 (bs.extract 48 72), decodeEF3_24 (bs.extract 72 96),
       decodeEF3_24 (bs.extract 96 120), decodeEF3_24 (bs.extract 120 144),
       decodeEF3_24 (bs.extract 144 168)] := by
  rfl

private theorem eqFoldSpec_7_eq (a b : ByteArray) :
    let p0 := (a.extract 0 24, b.extract 0 24)
    let ps := [(a.extract 24 48, b.extract 24 48), (a.extract 48 72, b.extract 48 72),
               (a.extract 72 96, b.extract 72 96), (a.extract 96 120, b.extract 96 120),
               (a.extract 120 144, b.extract 120 144), (a.extract 144 168, b.extract 144 168)]
    eqFoldSpec (EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)) ps =
      evalEqListEF3 (decodeEF3List a 7) (decodeEF3List b 7) := by
  rfl

private theorem enc_17 : encodeScriptNum (Int.ofNat 17) = ByteArray.mk #[0x11] :=
  encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_18 : encodeScriptNum (Int.ofNat 18) = ByteArray.mk #[0x12] :=
  encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_24 : encodeScriptNum (Int.ofNat 24) = ByteArray.mk #[0x18] :=
  encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_42 : encodeScriptNum (Int.ofNat 42) = ByteArray.mk #[0x2a] :=
  encodeScriptNum_of_pos_bytes 42 [0x2a] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_48 : encodeScriptNum (Int.ofNat 48) = ByteArray.mk #[0x30] :=
  encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_55 : encodeScriptNum (Int.ofNat 55) = ByteArray.mk #[0x37] :=
  encodeScriptNum_of_pos_bytes 55 [0x37] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_56 : encodeScriptNum (Int.ofNat 56) = ByteArray.mk #[0x38] :=
  encodeScriptNum_of_pos_bytes 56 [0x38] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_57 : encodeScriptNum (Int.ofNat 57) = ByteArray.mk #[0x39] :=
  encodeScriptNum_of_pos_bytes 57 [0x39] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_63 : encodeScriptNum (Int.ofNat 63) = ByteArray.mk #[0x3f] :=
  encodeScriptNum_of_pos_bytes 63 [0x3f] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_64 : encodeScriptNum (Int.ofNat 64) = ByteArray.mk #[0x40] :=
  encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_72 : encodeScriptNum (Int.ofNat 72) = ByteArray.mk #[0x48] :=
  encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_76 : encodeScriptNum (Int.ofNat 76) = ByteArray.mk #[0x4c] :=
  encodeScriptNum_of_pos_bytes 76 [0x4c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_96 : encodeScriptNum (Int.ofNat 96) = ByteArray.mk #[0x60] :=
  encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_120 : encodeScriptNum (Int.ofNat 120) = ByteArray.mk #[0x78] :=
  encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_128 : encodeScriptNum (Int.ofNat 128) = ByteArray.mk #[0x80, 0x00] :=
  encodeScriptNum_of_pos_bytes 128 [0x80] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_144 : encodeScriptNum (Int.ofNat 144) = ByteArray.mk #[0x90, 0x00] :=
  encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_192 : encodeScriptNum (Int.ofNat 192) = ByteArray.mk #[0xc0, 0x00] :=
  encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_216 : encodeScriptNum (Int.ofNat 216) = ByteArray.mk #[0xd8, 0x00] :=
  encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_240 : encodeScriptNum (Int.ofNat 240) = ByteArray.mk #[0xf0, 0x00] :=
  encodeScriptNum_of_pos_bytes 240 [0xf0] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_264 : encodeScriptNum (Int.ofNat 264) = ByteArray.mk #[0x08, 0x01] :=
  encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem enc_288 : encodeScriptNum (Int.ofNat 288) = ByteArray.mk #[0x20, 0x01] :=
  encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rt_unpkSk_bound {ops ip cs w r alt ctrl fn tx idx cfg c stEnd M}
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hip1 : ip < ops.size) (hop1 : ops[ip]'hip1 = .opSmallInt 4)
    (hip2 : ip + 1 < ops.size) (hop2 : ops[ip + 1]'hip2 = .opInvoke)
    (hM : M ≤ 128 * 256 ^ 16) (hw : PackedBound M w)
    (hnext : RunsTo c { ops, ip := ip + 2, codeSep := cs,
                        stack := encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 ::
                                 encodeScriptNum (unpack17 w).c0 :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (21 + c) { ops, ip, codeSep := cs, stack := encodeScriptNum w :: r,
                      altStack := alt, controlStack := ctrl, fnTable := fn,
                      tx, inputIndex := idx, cfg, error := none } stEnd := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rw [unpack17_of_packed (by omega) (by omega) (by omega)] at hnext
  apply rt_cast_cost (c1 := 1 + (1 + 19 + c)) (by omega)
  apply rt_smallInt 4 hact hip1 hop1
  apply rt_invoke cert_v2_fn4_UNPK_SK hact hip2 hop2 (v2FnLookup_of_hasTable htbl v2FnLookup_4) decode_v2FnBody_4
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, r, by omega, by omega, by omega, rfl, rfl⟩
  exact hnext

private theorem extract_slice_24 (z : ByteArray) (off i : Nat) (hi : i < 7) :
    (z.extract off (off + 168)).extract (24 * i) (24 * (i + 1)) = z.extract (off + 24 * i) (off + 24 * (i + 1)) := by
  have h := ba_extract_extract z off (off + 168) (24 * i) 24 (by omega) (by omega)
  have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
  have ha2 : off + 24 * i + 24 = off + 24 * (i + 1) := by omega
  rw [ha1, ha2] at h; exact h

private theorem decodeEF3List_zRow (z : ByteArray) :
    decodeEF3List (z.extract 24 192) 7 =
      [(decodeEF3List z 13).getD 1 EF3.zero, (decodeEF3List z 13).getD 2 EF3.zero,
       (decodeEF3List z 13).getD 3 EF3.zero, (decodeEF3List z 13).getD 4 EF3.zero,
       (decodeEF3List z 13).getD 5 EF3.zero, (decodeEF3List z 13).getD 6 EF3.zero,
       (decodeEF3List z 13).getD 7 EF3.zero] := by
  rw [decodeEF3List_7_eq]
  rw [decodeEF3List_getD z 13 1 (by decide), decodeEF3List_getD z 13 2 (by decide),
      decodeEF3List_getD z 13 3 (by decide), decodeEF3List_getD z 13 4 (by decide),
      decodeEF3List_getD z 13 5 (by decide), decodeEF3List_getD z 13 6 (by decide),
      decodeEF3List_getD z 13 7 (by decide)]
  have h0 := ba_extract_extract z 24 192 0 24 (by decide) (by decide)
  have h1 := ba_extract_extract z 24 192 24 24 (by decide) (by decide)
  have h2 := ba_extract_extract z 24 192 48 24 (by decide) (by decide)
  have h3 := ba_extract_extract z 24 192 72 24 (by decide) (by decide)
  have h4 := ba_extract_extract z 24 192 96 24 (by decide) (by decide)
  have h5 := ba_extract_extract z 24 192 120 24 (by decide) (by decide)
  have h6 := ba_extract_extract z 24 192 144 24 (by decide) (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6]

private theorem rt_invoke_eq7 {ops ip cs a b rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fn) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (haSz : a.size = 168) (hbSz : b.size = 168)
    (haC : ∀ i < 7, (decodeEF3_24 (a.extract (24 * i) (24 * (i + 1)))).canonical)
    (hbC : ∀ i < 7, (decodeEF3_24 (b.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (evalEqListEF3 (decodeEF3List a 7) (decodeEF3List b 7)).c2 ::
                                 encodeScriptNum (evalEqListEF3 (decodeEF3List a 7) (decodeEF3List b 7)).c1 ::
                                 encodeScriptNum (evalEqListEF3 (decodeEF3List a 7) (decodeEF3List b 7)).c0 :: rest,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1436 + c) { ops, ip, codeSep := cs, stack := ByteArray.mk #[0x35] :: b :: a :: rest,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd := by
  let p0 : ByteArray × ByteArray := (a.extract 0 24, b.extract 0 24)
  let ps : List (ByteArray × ByteArray) :=
    [(a.extract 24 48, b.extract 24 48), (a.extract 48 72, b.extract 48 72),
     (a.extract 72 96, b.extract 72 96), (a.extract 96 120, b.extract 96 120),
     (a.extract 120 144, b.extract 120 144), (a.extract 144 168, b.extract 144 168)]
  have hca : concatBytes (p0.1 :: ps.map Prod.fst) = a := concatBytes_slices7 a haSz
  have hcb : concatBytes (p0.2 :: ps.map Prod.snd) = b := concatBytes_slices7 b hbSz
  have heq : eqFoldSpec (EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)) ps =
             evalEqListEF3 (decodeEF3List a 7) (decodeEF3List b 7) := eqFoldSpec_7_eq a b
  have hs24 : ∀ (x : ByteArray) (s : Nat), x.size = 168 → s + 24 ≤ 168 → (x.extract s (s + 24)).size = 24 :=
    fun x s hx hle => by rw [ba_size_extract x s (s + 24) (by omega), hx]; omega
  apply rt_cast_cost (c1 := 1 + 1435 + c) (by omega)
  apply rt_invoke cert_v2_fn53_EQ_FOLD_LOOP hact hip hop
    (v2FnLookup_of_hasTable htbl v2FnLookup_53) decode_v2FnBody_53
    ⟨hcfg, htbl, rfl, rfl, p0, ps, rest, by simp [ps], by simp [ps],
     hs24 a 0 haSz (by decide), hs24 b 0 hbSz (by decide),
     haC 0 (by decide), hbC 0 (by decide),
     by intro p hp; simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
        · exact ⟨hs24 a 24 haSz (by decide), hs24 b 24 hbSz (by decide), haC 1 (by decide), hbC 1 (by decide)⟩
        · exact ⟨hs24 a 48 haSz (by decide), hs24 b 48 hbSz (by decide), haC 2 (by decide), hbC 2 (by decide)⟩
        · exact ⟨hs24 a 72 haSz (by decide), hs24 b 72 hbSz (by decide), haC 3 (by decide), hbC 3 (by decide)⟩
        · exact ⟨hs24 a 96 haSz (by decide), hs24 b 96 hbSz (by decide), haC 4 (by decide), hbC 4 (by decide)⟩
        · exact ⟨hs24 a 120 haSz (by decide), hs24 b 120 hbSz (by decide), haC 5 (by decide), hbC 5 (by decide)⟩
        · exact ⟨hs24 a 144 haSz (by decide), hs24 b 144 hbSz (by decide), haC 6 (by decide), hbC 6 (by decide)⟩,
     by simp [ps], by rw [hca, hcb], by rw [heq]⟩
  exact hnext

private theorem ef3_eqList7_canon (a b : List EF3) (ha : a.length = 7) (hb : b.length = 7) :
    (evalEqListEF3 a b).canonical := by
  match a, b with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: [], b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: [] =>
    unfold evalEqListEF3
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    exact EF3.mul_canonical _ _

/-! ## Section 3: Phase & Loop Lemmas for `v2FnBody_114` (`EVAL_W0`) -/

private theorem rt_cast {c1 c2 : Nat} {st1 st2 : VmState} (h : RunsTo c1 st1 st2) (heq : c1 = c2) :
    RunsTo c2 st1 st2 :=
  heq ▸ h

private theorem fn114_phase1_p1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312) (hgmSz : gm.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hgmC : (decodeEF3_24 gm).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let gamma := decodeEF3_24 gm
    let cG1 := colwStepEF3 EF3.one gamma (getZ 8); let g1 := EF3.sq gamma
    let cG2 := colwStepEF3 cG1 g1 (getZ 9);        let g2 := EF3.sq g1
    let cG3 := colwStepEF3 cG2 g2 (getZ 10);       let g3 := EF3.sq g2
    let cG4 := colwStepEF3 cG3 g3 (getZ 11);       let g4 := EF3.sq g3
    RunsTo 965
      { ops := v2FnOps_114, ip := 0, codeSep := cs,
        stack := et :: bt :: gm :: rp :: r :: z :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 26, codeSep := cs,
        stack := encodeScriptNum g4.c2 :: encodeScriptNum g4.c1 :: encodeScriptNum g4.c0 ::
                 encodeScriptNum cG4.c2 :: encodeScriptNum cG4.c1 :: encodeScriptNum cG4.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk27 := v2FnLookup_of_hasTable htbl v2FnLookup_27
  have hf11 := fitsNum_small 11 (by decide)
  have hgmEx : gm.extract 0 24 = gm := ba_extract_full gm 24 hgmSz
  have hz8 : (decodeEF3List z 13).getD 8 EF3.zero = decodeEF3_24 (z.extract 192 216) := decodeEF3List_getD z 13 8 (by decide)
  have hz9 : (decodeEF3List z 13).getD 9 EF3.zero = decodeEF3_24 (z.extract 216 240) := decodeEF3List_getD z 13 9 (by decide)
  have hz10 : (decodeEF3List z 13).getD 10 EF3.zero = decodeEF3_24 (z.extract 240 264) := decodeEF3List_getD z 13 10 (by decide)
  have hz11 : (decodeEF3List z 13).getD 11 EF3.zero = decodeEF3_24 (z.extract 264 288) := decodeEF3List_getD z 13 11 (by decide)
  rw [hz8, hz9, hz10, hz11]
  have hop : ∀ (k : Nat) (hk : k < 46), v2FnOps_114[k]'(by rw [v2FnOps_114_size]; omega) = v2Fn114_c0[k]'hk := op_c0
  exact rt_cast (by
    apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) hlk3 decode_v2FnBody_3
      ⟨hcfg, htbl, rfl, rfl, rfl, 5, gm, _, fitsNum_small 5 (by decide), rfl, by omega, rfl, rfl⟩
    rw [hgmEx]
    apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl) hf11 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_192]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn27_GET_EF_COLW_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) hlk27 decode_v2FnBody_27
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, EF3.one, decodeEF3_24 gm, _, fitsNum_small 192 (by decide), by omega, ef3_one_canon, hgmC, hzC 8 (by decide), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl) hf11 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_216]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn27_GET_EF_COLW_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) hlk27 decode_v2FnBody_27
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 216, _, _, _, fitsNum_small 216 (by decide), by omega, colwStepEF3_canon _ _ _, EF3.sq_canonical _, hzC 9 (by decide), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) hf11 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_240]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn27_GET_EF_COLW_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) hlk27 decode_v2FnBody_27
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, _, _, _, fitsNum_small 240 (by decide), by omega, colwStepEF3_canon _ _ _, EF3.sq_canonical _, hzC 10 (by decide), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) hf11 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_264]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn27_GET_EF_COLW_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl) hlk27 decode_v2FnBody_27
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, _, _, fitsNum_small 264 (by decide), by omega, colwStepEF3_canon _ _ _, EF3.sq_canonical _, hzC 11 (by decide), rfl, rfl⟩
    exact runsTo_refl _) (by decide)

private theorem fn114_phase1_p2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (cG4 g4 : EF3) (hcG4 : cG4.canonical) (hg4 : g4.canonical)
    (hzSz : z.size = 312) (hrSz : r.size = 168)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
    let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
    let termA := EF3.mul colWGamma (evalEqListEF3 (decodeEF3List r 7) zRow)
    RunsTo 1687
      { ops := v2FnOps_114, ip := 26, codeSep := cs,
        stack := encodeScriptNum g4.c2 :: encodeScriptNum g4.c1 :: encodeScriptNum g4.c0 ::
                 encodeScriptNum cG4.c2 :: encodeScriptNum cG4.c1 :: encodeScriptNum cG4.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 46, codeSep := cs,
        stack := encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk16 := v2FnLookup_of_hasTable htbl v2FnLookup_16
  have hlk69 := v2FnLookup_of_hasTable htbl v2FnLookup_69
  have hlk35 := v2FnLookup_of_hasTable htbl v2FnLookup_35'
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hz12 : (decodeEF3List z 13).getD 12 EF3.zero = decodeEF3_24 (z.extract 288 312) := decodeEF3List_getD z 13 12 (by decide)
  have hzRowEq := decodeEF3List_zRow z
  rw [hz12, ← hzRowEq]
  have hzRowSz : (z.extract 24 192).size = 168 := by rw [ba_size_extract z 24 192 (by decide), hzSz]; decide
  have hzRowC : ∀ i < 7, (decodeEF3_24 ((z.extract 24 192).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := extract_slice_24 z 24 i hi
    rw [show 24 + 168 = 192 from rfl] at h
    rw [h, show 24 + 24 * i = 24 * (i + 1) by omega, show 24 + 24 * (i + 1) = 24 * (i + 1 + 1) by omega]
    exact hzC (i + 1) (by omega)
  have hop := op_c0
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1436 + (1 + (1 + 46 + 0)))))))))))))))))))) (by decide)
  apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl)
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) (fitsNum_small 11 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_288]
  apply rt_smallInt 16 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn16_GET_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) hlk16 decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x45]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn69_COLW_STEP hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl) hlk69 decode_v2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, cG4, g4, _, _, hcG4, hg4, hzC 12 (by decide), rfl, rfl⟩
  apply rt_2drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl)
  apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl)
  apply rt_smallInt 7 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl)
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl) (fitsNum_small 7 (by decide)) rfl
  apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 37 (by decide)]; rfl)
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 38 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 39 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_24]
  apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 40 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn35_SLICE_168 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 41 (by decide)]; rfl) hlk35 decode_v2FnBody_35
    ⟨hcfg, rfl, rfl, rfl, 24, z, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 42 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke_eq7 hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 43 (by decide)]; rfl) hrSz hzRowSz hrC hzRowC
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 44 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 45 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, _, _, _, colwStepEF3_canon _ _ _,
     ef3_eqList7_canon _ _ (decodeEF3List_len_w0 r 7) (decodeEF3List_len_w0 _ 7), rfl, rfl⟩
  exact runsTo_refl _

private theorem fn114_phase2a_p1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (termA : EF3)
    (et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312) (hbtSz : bt.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hbtC : (decodeEF3_24 bt).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let beta := decodeEF3_24 bt
    let cB1 := colwStepEF3 EF3.one beta (getZ 8); let b1 := EF3.sq beta
    let cB2 := colwStepEF3 cB1 b1 (getZ 9);       let b2 := EF3.sq b1
    let b3 := EF3.sq b2
    RunsTo 552
      { ops := v2FnOps_114, ip := 46, codeSep := cs,
        stack := encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 66, codeSep := cs,
        stack := encodeScriptNum b3.c2 :: encodeScriptNum b3.c1 :: encodeScriptNum b3.c0 ::
                 encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 ::
                 encodeScriptNum cB2.c2 :: encodeScriptNum cB2.c1 :: encodeScriptNum cB2.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk27 := v2FnLookup_of_hasTable htbl v2FnLookup_27
  have hlk18 := v2FnLookup_of_hasTable htbl v2FnLookup_18
  have hlk30 := v2FnLookup_of_hasTable htbl v2FnLookup_30
  have hbtEx : bt.extract 0 24 = bt := ba_extract_full bt 24 hbtSz
  have hz8 : (decodeEF3List z 13).getD 8 EF3.zero = decodeEF3_24 (z.extract 192 216) := decodeEF3List_getD z 13 8 (by decide)
  have hz9 : (decodeEF3List z 13).getD 9 EF3.zero = decodeEF3_24 (z.extract 216 240) := decodeEF3List_getD z 13 9 (by decide)
  rw [hz8, hz9]
  have hf14 := fitsNum_small 14 (by decide)
  have hop := op_c1
  exact rt_cast (by
    apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) (by decide) (by decide)
    apply rt_smallInt 7 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) hlk3 decode_v2FnBody_3
      ⟨hcfg, htbl, rfl, rfl, rfl, 7, bt, _, fitsNum_small 7 (by decide), rfl, by omega, rfl, rfl⟩
    rw [hbtEx]
    apply rt_smallInt 14 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl) hf14 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_192]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn27_GET_EF_COLW_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) hlk27 decode_v2FnBody_27
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, EF3.one, decodeEF3_24 bt, _, fitsNum_small 192 (by decide), by omega, ef3_one_canon, hbtC, hzC 8 (by decide), rfl, rfl⟩
    apply rt_smallInt 14 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl) hf14 rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_216]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn27_GET_EF_COLW_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) hlk27 decode_v2FnBody_27
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 216, _, _, _, fitsNum_small 216 (by decide), by omega, colwStepEF3_canon _ _ _, EF3.sq_canonical _, hzC 9 (by decide), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn18_DUP3_TOP hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) hlk18 decode_v2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn30_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) hlk30 decode_v2FnBody_30
      ⟨hcfg, htbl, rfl, rfl, rfl, _, _, EF3.sq_canonical _, rfl, rfl⟩
    exact runsTo_refl _) (by decide)

private theorem fn114_phase2a_p2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (b3 b2 cB2 termA : EF3) (hb3 : b3.canonical)
    (et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let hi4 := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (getZ 12)
    RunsTo 292
      { ops := v2FnOps_114, ip := 66, codeSep := cs,
        stack := encodeScriptNum b3.c2 :: encodeScriptNum b3.c1 :: encodeScriptNum b3.c0 ::
                 encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 ::
                 encodeScriptNum cB2.c2 :: encodeScriptNum cB2.c1 :: encodeScriptNum cB2.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 84, codeSep := cs,
        stack := encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 ::
                 encodeScriptNum cB2.c2 :: encodeScriptNum cB2.c1 :: encodeScriptNum cB2.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := encodeScriptNum hi4.c0 :: encodeScriptNum hi4.c1 :: encodeScriptNum hi4.c2 :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk21 := v2FnLookup_of_hasTable htbl v2FnLookup_21
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hz10 : (decodeEF3List z 13).getD 10 EF3.zero = decodeEF3_24 (z.extract 240 264) := decodeEF3List_getD z 13 10 (by decide)
  have hz11 : (decodeEF3List z 13).getD 11 EF3.zero = decodeEF3_24 (z.extract 264 288) := decodeEF3List_getD z 13 11 (by decide)
  have hz12 : (decodeEF3List z 13).getD 12 EF3.zero = decodeEF3_24 (z.extract 288 312) := decodeEF3List_getD z 13 12 (by decide)
  rw [hz10, hz11, hz12]
  have hf17 := fitsNum_small 17 (by decide)
  have hop := op_c1
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 112 + (1 + (1 + (1 + (1 + (1 + 81 + (1 + (1 + (1 + (1 + (1 + 81 + (1 + (1 + (1 + 0)))))))))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_17]
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) hf17 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_240]
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) hlk21 decode_v2FnBody_21
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, b3, _, fitsNum_small 240 (by decide), by omega, hb3, hzC 10 (by decide), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_17]
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) hf17 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_264]
  apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) hlk11 decode_v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, _, fitsNum_small 264 (by decide), by omega, EF3.mul_canonical _ _, hzC 11 (by decide), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_17]
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) hf17 rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_288]
  apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl) hlk11 decode_v2FnBody_11
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, _, fitsNum_small 288 (by decide), by omega, EF3.mul_canonical _ _, hzC 12 (by decide), rfl, rfl⟩
  apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl)
  apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl)
  apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 37 (by decide)]; rfl)
  exact runsTo_refl _

private theorem fn114_phase2b_p1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (b2 cB2 termA : EF3) (hb2 : b2.canonical)
    (et bt gm rp r z : ByteArray) (rest alt' : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let lo8a := EF3.mul (colwStepEF3 EF3.one b2 (getZ 10)) (EF3.oneMinus (getZ 11))
    RunsTo 318
      { ops := v2FnOps_114, ip := 84, codeSep := cs,
        stack := encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 ::
                 encodeScriptNum cB2.c2 :: encodeScriptNum cB2.c1 :: encodeScriptNum cB2.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt', controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 103, codeSep := cs,
        stack := encodeScriptNum lo8a.c2 :: encodeScriptNum lo8a.c1 :: encodeScriptNum lo8a.c0 ::
                 encodeScriptNum cB2.c2 :: encodeScriptNum cB2.c1 :: encodeScriptNum cB2.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt', controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk43 := v2FnLookup_of_hasTable htbl v2FnLookup_43
  have hlk16 := v2FnLookup_of_hasTable htbl v2FnLookup_16
  have hlk69 := v2FnLookup_of_hasTable htbl v2FnLookup_69
  have hlk21 := v2FnLookup_of_hasTable htbl v2FnLookup_21
  have hz10 : (decodeEF3List z 13).getD 10 EF3.zero = decodeEF3_24 (z.extract 240 264) := decodeEF3List_getD z 13 10 (by decide)
  have hz11 : (decodeEF3List z 13).getD 11 EF3.zero = decodeEF3_24 (z.extract 264 288) := decodeEF3List_getD z 13 11 (by decide)
  rw [hz10, hz11]
  have hop := op_c2
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 6 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 112 + 0))))))))))))))))))) (by decide)
  apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn43_ROLL5_3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) hlk43 decode_v2FnBody_43
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_17]
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl) (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_240]
  apply rt_smallInt 16 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn16_GET_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) hlk16 decode_v2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, _, fitsNum_small 240 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x45]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn69_COLW_STEP hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) hlk69 decode_v2FnBody_69
    ⟨hcfg, htbl, rfl, rfl, rfl, EF3.one, b2, _, _, ef3_one_canon, hb2, hzC 10 (by decide), rfl, rfl⟩
  apply rt_2drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
  apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl)
  apply rt_smallInt 14 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl)
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) (fitsNum_small 14 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_264]
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) hlk21 decode_v2FnBody_21
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, _, fitsNum_small 264 (by decide), by omega, colwStepEF3_canon _ _ _, hzC 11 (by decide), rfl, rfl⟩
  exact runsTo_refl _

private theorem fn114_phase2b_p2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (lo8a hi4 cB2 termA : EF3)
    (hlo8a : lo8a.canonical) (hhi4 : hi4.canonical) (hcB2 : cB2.canonical)
    (et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let lo8 := EF3.mul lo8a (EF3.oneMinus (getZ 12))
    let colWBeta := EF3.mul cB2 (EF3.add lo8 hi4)
    RunsTo 186
      { ops := v2FnOps_114, ip := 103, codeSep := cs,
        stack := encodeScriptNum lo8a.c2 :: encodeScriptNum lo8a.c1 :: encodeScriptNum lo8a.c0 ::
                 encodeScriptNum cB2.c2 :: encodeScriptNum cB2.c1 :: encodeScriptNum cB2.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := encodeScriptNum hi4.c0 :: encodeScriptNum hi4.c1 :: encodeScriptNum hi4.c2 :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 115, codeSep := cs,
        stack := encodeScriptNum colWBeta.c2 :: encodeScriptNum colWBeta.c1 :: encodeScriptNum colWBeta.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk21 := v2FnLookup_of_hasTable htbl v2FnLookup_21
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hz12 : (decodeEF3List z 13).getD 12 EF3.zero = decodeEF3_24 (z.extract 288 312) := decodeEF3List_getD z 13 12 (by decide)
  rw [hz12]
  have hop := op_c2
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 112 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + 46 + 0)))))))))))) (by decide)
  apply rt_smallInt 14 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl)
  apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) (fitsNum_small 14 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) (by decide) (by decide)
  rw [← enc_288]
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl) hlk21 decode_v2FnBody_21
    ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, lo8a, _, fitsNum_small 288 (by decide), by omega, hlo8a, hzC 12 (by decide), rfl, rfl⟩
  apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl)
  apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl)
  apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl)
  apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl)
  apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl) hlk1 decode_v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, _, hi4, _, EF3.mul_canonical _ _, hhi4, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) (by decide) (by decide)
  apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) hlk0 decode_v2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, cB2, _, _, hcB2, EF3.add_canonical _ _, rfl, rfl⟩
  exact runsTo_refl _

private theorem fn114_phase2c (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (colWBeta termA : EF3)
    (hcolWB : colWBeta.canonical) (htermA : termA.canonical)
    (et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312) (hrpSz : rp.size = 168) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetC : (decodeEF3_24 et).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
    let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 (decodeEF3List rp 7) zRow)) (decodeEF3_24 et)
    let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
    RunsTo 1742
      { ops := v2FnOps_114, ip := 115, codeSep := cs,
        stack := encodeScriptNum colWBeta.c2 :: encodeScriptNum colWBeta.c1 :: encodeScriptNum colWBeta.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 140, codeSep := cs,
        stack := encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk35 := v2FnLookup_of_hasTable htbl v2FnLookup_35'
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk24 := v2FnLookup_of_hasTable htbl v2FnLookup_24
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hz0 : (decodeEF3List z 13).getD 0 EF3.zero = decodeEF3_24 (z.extract 0 24) := decodeEF3List_getD z 13 0 (by decide)
  have hetEx : et.extract 0 24 = et := ba_extract_full et 24 hetSz
  have hzRowEq := decodeEF3List_zRow z
  rw [hz0, ← hzRowEq]
  have hzRowSz : (z.extract 24 192).size = 168 := by rw [ba_size_extract z 24 192 (by decide), hzSz]; decide
  have hzRowC : ∀ i < 7, (decodeEF3_24 ((z.extract 24 192).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := extract_slice_24 z 24 i hi
    rw [show 24 + 168 = 192 from rfl] at h
    rw [h, show 24 + 24 * i = 24 * (i + 1) by omega, show 24 + 24 * (i + 1) = 24 * (i + 1 + 1) by omega]
    exact hzC (i + 1) (by omega)
  have hop := op_c3
  let eqVal := evalEqListEF3 (decodeEF3List rp 7) (decodeEF3List (z.extract 24 192) 7)
  let tB0 := EF3.mul colWBeta eqVal
  have hA : RunsTo 1497
      { ops := v2FnOps_114, ip := 115, codeSep := cs,
        stack := encodeScriptNum colWBeta.c2 :: encodeScriptNum colWBeta.c1 :: encodeScriptNum colWBeta.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 126, codeSep := cs,
        stack := encodeScriptNum tB0.c2 :: encodeScriptNum tB0.c1 :: encodeScriptNum tB0.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1436 + (1 + (1 + 46 + 0))))))))))) (by decide)
    apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 12 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl)
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_24]
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn35_SLICE_168 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl) hlk35 decode_v2FnBody_35
      ⟨hcfg, rfl, rfl, rfl, 24, z, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke_eq7 hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) hrpSz hzRowSz hrpC hzRowC
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, colWBeta, eqVal, _, hcolWB,
       ef3_eqList7_canon _ _ (decodeEF3List_len_w0 rp 7) (decodeEF3List_len_w0 _ 7), rfl, rfl⟩
    exact runsTo_refl _
  have hB : RunsTo 245
      { ops := v2FnOps_114, ip := 126, codeSep := cs,
        stack := encodeScriptNum tB0.c2 :: encodeScriptNum tB0.c1 :: encodeScriptNum tB0.c0 ::
                 encodeScriptNum termA.c2 :: encodeScriptNum termA.c1 :: encodeScriptNum termA.c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 140, codeSep := cs,
        stack := encodeEF3_24 (EF3.mul (EF3.add termA (EF3.mul tB0 (decodeEF3_24 et))) (EF3.oneMinus (decodeEF3_24 (z.extract 0 24)))) ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 85 + (1 + (1 + 16 + (1 + (1 + (1 + 35 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + 20 + 0)))))))))))))) (by decide)
    apply rt_smallInt 6 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl)
    apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn15_PICK0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) hlk15 decode_v2FnBody_15
      ⟨hcfg, htbl, rfl, rfl, rfl, 6, et, tB0, _, fitsNum_small 6 (by decide), EF3.mul_canonical _ _, rfl, by omega, by rw [hetEx]; exact hetC, rfl, rfl⟩
    rw [hetEx]
    apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) hlk1 decode_v2FnBody_1
      ⟨hcfg, rfl, rfl, rfl, termA, _, _, htermA, EF3.mul_canonical _ _, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl)
    apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) hlk3 decode_v2FnBody_3
      ⟨hcfg, htbl, rfl, rfl, rfl, 8, z, _, fitsNum_small 8 (by decide), rfl, by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn24_ONE_M hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) hlk24 decode_v2FnBody_24
      ⟨hcfg, htbl, rfl, rfl, rfl, _, _, hzC 0 (by decide), rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) hlk0 decode_v2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, _, _, _, EF3.add_canonical _ _, ef3_oneMinus_canon _, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, _, _, EF3.mul_canonical _ _, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem ef3_mul_zero (a : EF3) : EF3.mul a EF3.zero = EF3.zero := by
  unfold EF3.mul EF3.zero; simp

private theorem eqTensorStepEF3_canon (r : EF3) (ws : List EF3) :
    ∀ e ∈ eqTensorStepEF3 r ws, e.canonical := by
  induction ws with
  | nil => intro _ h; cases h
  | cons w tl ih =>
    intro e he
    simp only [eqTensorStepEF3, List.mem_cons] at he
    rcases he with rfl | rfl | htl
    · exact EF3.mul_canonical _ _
    · exact EF3.sub_canonical _ _
    · exact ih e htl

private theorem eqTensorRoundsEF3_canon (rs ws : List EF3) (hws : ∀ e ∈ ws, e.canonical) :
    ∀ e ∈ eqTensorRoundsEF3 rs ws, e.canonical := by
  induction rs generalizing ws with
  | nil => exact hws
  | cons r tl ih => exact ih _ (eqTensorStepEF3_canon r ws)

private theorem eqTensorEF3_canon (rs : List EF3) (hcan : ∀ r ∈ rs, r.canonical) :
    ∀ e ∈ eqTensorEF3 rs, e.canonical := by
  unfold eqTensorEF3
  cases hrev : rs.reverse with
  | nil =>
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact ef3_one_canon
  | cons rLast rPrev =>
    apply eqTensorRoundsEF3_canon
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he
    · rw [he]; exact hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
    · rw [he]; exact EF3.sub_canonical _ _

private theorem eq6_getD_canon (rs : List EF3) (hcan : ∀ r ∈ rs, r.canonical) (i : Nat) :
    ((eqTensorEF3 rs).getD i EF3.zero).canonical := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : (eqTensorEF3 rs)[i]? with
  | none => exact ef3_zero_canon
  | some e => exact eqTensorEF3_canon rs hcan e (List.mem_of_getElem? h)

private theorem list_getElem?_map_append {α β : Type} (f : α → β) (xs : List α) (ys : List β) (i : Nat)
    (hi : i < xs.length) :
    (xs.map f ++ ys)[i]? = some (f (xs.getD i (xs[i]'hi))) := by
  rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]

private theorem ws_getD_bound (ws : List Int) (M : Nat) (hbd : ∀ w ∈ ws, PackedBound M w)
    (i : Nat) (hi : i < ws.length) : PackedBound M (ws.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hbd (ws[i]'hi) (List.getElem_mem hi)

private theorem ws_getD_unpack (ws : List Int) (eq6 : List EF3) (hmap : ws.map unpack17 = eq6)
    (i : Nat) (hi : i < ws.length) :
    unpack17 (ws.getD i 0) = eq6.getD i EF3.zero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [List.getD_eq_getElem?_getD, ← hmap, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]

private theorem ws_drop_eq_cons (ws : List Int) (k : Nat) (hk : k < ws.length) :
    ws.drop k = ws.getD k 0 :: ws.drop (k + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.drop_eq_getElem_cons hk

private theorem ws_drop_getElem? (ws : List Int) (d i : Nat) (h : d + i < ws.length) :
    ((ws.drop d).map encodeScriptNum)[i]? = some (encodeScriptNum (ws.getD (d + i) 0)) := by
  rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem h, Option.map_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem decodeEF3List_zMid (z : ByteArray) :
    decodeEF3List (z.extract 144 288) 6 =
      [(decodeEF3List z 13).getD 6 EF3.zero, (decodeEF3List z 13).getD 7 EF3.zero,
       (decodeEF3List z 13).getD 8 EF3.zero, (decodeEF3List z 13).getD 9 EF3.zero,
       (decodeEF3List z 13).getD 10 EF3.zero, (decodeEF3List z 13).getD 11 EF3.zero] := by
  change [decodeEF3_24 ((z.extract 144 288).extract 0 24),
          decodeEF3_24 ((z.extract 144 288).extract 24 48),
          decodeEF3_24 ((z.extract 144 288).extract 48 72),
          decodeEF3_24 ((z.extract 144 288).extract 72 96),
          decodeEF3_24 ((z.extract 144 288).extract 96 120),
          decodeEF3_24 ((z.extract 144 288).extract 120 144)] = _
  rw [decodeEF3List_getD z 13 6 (by decide), decodeEF3List_getD z 13 7 (by decide),
      decodeEF3List_getD z 13 8 (by decide), decodeEF3List_getD z 13 9 (by decide),
      decodeEF3List_getD z 13 10 (by decide), decodeEF3List_getD z 13 11 (by decide)]
  have h0 := ba_extract_extract z 144 288 0 24 (by decide) (by decide)
  have h1 := ba_extract_extract z 144 288 24 24 (by decide) (by decide)
  have h2 := ba_extract_extract z 144 288 48 24 (by decide) (by decide)
  have h3 := ba_extract_extract z 144 288 72 24 (by decide) (by decide)
  have h4 := ba_extract_extract z 144 288 96 24 (by decide) (by decide)
  have h5 := ba_extract_extract z 144 288 120 24 (by decide) (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5]

private theorem fn114_phase3a_p2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (s8v w62 w63 : Int) (e63 : EF3) (tailW alt : List ByteArray)
    (hs8Bd : PackedBound (56 * PNat) s8v) (hw63Bd : PackedBound (7 * PNat) w63)
    (he63c : e63.canonical) (hu63 : unpack17 w63 = e63)
    (hp63 : tailW[56]? = some (encodeScriptNum w63))
    (hp62 : tailW[55]? = some (encodeScriptNum w62)) :
    RunsTo 124
      { ops := v2FnOps_114, ip := 159, codeSep := cs,
        stack := encodeScriptNum s8v :: tailW,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 176, codeSep := cs,
        stack := encodeScriptNum 55 :: encodeScriptNum w62 :: tailW,
        altStack := encodeEF3_24 e63 :: encodeEF3_24 (EF3.oneMinus (unpack17 s8v)) :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk24 := v2FnLookup_of_hasTable htbl v2FnLookup_24
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hop := op_c4
  exact rt_cast (by
    apply rt_unpkSk_bound hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl)
      (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) (by decide) hs8Bd
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn24_ONE_M hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) hlk24 decode_v2FnBody_24
      ⟨hcfg, htbl, rfl, rfl, rfl, unpack17 s8v, _, unpack17_canon s8v, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, EF3.sub EF3.one (unpack17 s8v), _, ef3_oneMinus_canon _, rfl, rfl⟩
    apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_56]
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) (fitsNum_small 56 (by decide)) hp63
    apply rt_unpkSk_bound hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl)
      (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) (by decide) hw63Bd
    rw [hu63]
    apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl)
    apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) hlk2 decode_v2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, e63, _, he63c, rfl, rfl⟩
    apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_55]
    apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl) (fitsNum_small 55 (by decide)) hp62
    apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl) (by decide) (by decide)
    rw [← enc_55]
    exact runsTo_refl _) (by decide)

private theorem fn114_phase3a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
    let ws := expandEqSpec rs
    let eq6 := eqTensorEF3 rs
    let e j := eq6.getD (63 - j) EF3.zero
    let sumZc := EF3.oneMinus
      (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
    let eq0 := e 0
    RunsTo 5715
      { ops := v2FnOps_114, ip := 140, codeSep := cs,
        stack := wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 176, codeSep := cs,
        stack := encodeScriptNum 55 :: encodeScriptNum (ws.getD 62 0) ::
                 ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk51 := v2FnLookup_of_hasTable htbl v2FnLookup_51
  have hlk24 := v2FnLookup_of_hasTable htbl v2FnLookup_24
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let getZ := fun i => (decodeEF3List z 13).getD i EF3.zero
  let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  let ws := expandEqSpec rs
  let eq6 := eqTensorEF3 rs
  have hrsC : ∀ x ∈ rs, x.canonical := by
    intro x hx; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [getZ]
    · rw [decodeEF3List_getD z 13 6 (by decide)]; exact hzC 6 (by decide)
    · rw [decodeEF3List_getD z 13 7 (by decide)]; exact hzC 7 (by decide)
    · rw [decodeEF3List_getD z 13 8 (by decide)]; exact hzC 8 (by decide)
    · rw [decodeEF3List_getD z 13 9 (by decide)]; exact hzC 9 (by decide)
    · rw [decodeEF3List_getD z 13 10 (by decide)]; exact hzC 10 (by decide)
    · rw [decodeEF3List_getD z 13 11 (by decide)]; exact hzC 11 (by decide)
  have ⟨hwsLen, hwsBd, hwsMap⟩ := expandEqSpec_eq6 rs rfl hrsC
  change ws.length = 64 at hwsLen
  change ∀ w ∈ ws, PackedBound (7 * PNat) w at hwsBd
  change ws.map unpack17 = eq6 at hwsMap
  have hzMidEq : (z.extract 144 312).extract 0 144 = z.extract 144 288 := by
    have h := ba_extract_extract z 144 312 0 144 (by decide) (by decide)
    simpa only [Nat.add_zero] using h
  have hzMidSz : (z.extract 144 288).size = 144 := by rw [ba_size_extract z 144 288 (by decide), hzSz]; decide
  have hzMidC : ∀ i < 6, (decodeEF3_24 ((z.extract 144 288).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract z 144 288 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 144 + 24 * i = 24 * (6 + i) by omega,
        show 24 * (6 + i) + 24 = 24 * (6 + i + 1) by omega] at h
    rw [h]; exact hzC (6 + i) (by omega)
  have hdecMid : decodeEF3List (z.extract 144 288) 6 = rs := decodeEF3List_zMid z
  -- Unroll first 7 elements of ws
  have hwsSplit : ws = ws.getD 0 0 :: ws.getD 1 0 :: ws.getD 2 0 :: ws.getD 3 0 ::
      ws.getD 4 0 :: ws.getD 5 0 :: ws.getD 6 0 :: ws.drop 7 := by
    have h0 := ws_drop_eq_cons ws 0 (by omega)
    have h1 := ws_drop_eq_cons ws 1 (by omega)
    have h2 := ws_drop_eq_cons ws 2 (by omega)
    have h3 := ws_drop_eq_cons ws 3 (by omega)
    have h4 := ws_drop_eq_cons ws 4 (by omega)
    have h5 := ws_drop_eq_cons ws 5 (by omega)
    have h6 := ws_drop_eq_cons ws 6 (by omega)
    simp only [List.drop_zero] at h0
    conv => lhs; rw [h0, h1, h2, h3, h4, h5, h6]
  have h6c : (eq6.getD 6 EF3.zero).canonical := eq6_getD_canon rs hrsC 6
  have h63c : (eq6.getD 63 EF3.zero).canonical := eq6_getD_canon rs hrsC 63
  have hb : ∀ i < 64, PackedBound (7 * PNat) (ws.getD i 0) := fun i hi => ws_getD_bound ws _ hwsBd i (by omega)
  have hu : ∀ i < 64, unpack17 (ws.getD i 0) = eq6.getD i EF3.zero := fun i hi => ws_getD_unpack ws eq6 hwsMap i (by omega)
  have hfit7 : ∀ i < 64, FitsNum (ws.getD i 0) := fun i hi => packedBound_fitsNum (by decide) (hb i hi)
  have ha1 := packedBound_add (hb 1 (by decide)) (hb 0 (by decide)) (by decide)
  have ha2 := packedBound_add (hb 2 (by decide)) ha1.1 (by decide)
  have ha3 := packedBound_add (hb 3 (by decide)) ha2.1 (by decide)
  have ha4 := packedBound_add (hb 4 (by decide)) ha3.1 (by decide)
  have ha5 := packedBound_add (hb 5 (by decide)) ha4.1 (by decide)
  have ha6 := packedBound_add (hb 6 (by decide)) ha5.1 (by decide)
  have ha7 := packedBound_add ha6.1 (hb 63 (by decide)) (by decide)
  let s7 := ws.getD 6 0 + (ws.getD 5 0 + (ws.getD 4 0 + (ws.getD 3 0 + (ws.getD 2 0 + (ws.getD 1 0 + ws.getD 0 0)))))
  let s8 := s7 + ws.getD 63 0
  have hunpS8 : unpack17 s8 =
      EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (eq6.getD (63 - j) EF3.zero)) EF3.zero)
        (eq6.getD 63 EF3.zero) := by
    have hfold : [57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (eq6.getD (63 - j) EF3.zero)) EF3.zero =
        EF3.add (eq6.getD 6 EF3.zero) (EF3.add (eq6.getD 5 EF3.zero) (EF3.add (eq6.getD 4 EF3.zero)
          (EF3.add (eq6.getD 3 EF3.zero) (EF3.add (eq6.getD 2 EF3.zero) (EF3.add (eq6.getD 1 EF3.zero) (eq6.getD 0 EF3.zero)))))) := by
      simp only [List.foldl_cons, List.foldl_nil, show 63 - 57 = 6 from rfl, show 63 - 58 = 5 from rfl,
                 show 63 - 59 = 4 from rfl, show 63 - 60 = 3 from rfl, show 63 - 61 = 2 from rfl,
                 show 63 - 62 = 1 from rfl, show 63 - 63 = 0 from rfl]
      rw [ef3_zero_add _ h6c]
      simp only [ef3_add_assoc]
    rw [hfold, ha7.2, ha6.2, ha5.2, ha4.2, ha3.2, ha2.2, ha1.2,
        hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide),
        hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 63 (by decide)]
  have hpick63 : (encodeScriptNum s7 :: ((ws.drop 7).map encodeScriptNum ++ frame7))[57]? =
      some (encodeScriptNum (ws.getD 63 0)) := by
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp [hwsLen])]
    exact ws_drop_getElem? ws 7 56 (by omega)
  have hpick63b : ((ws.drop 7).map encodeScriptNum ++ frame7)[56]? = some (encodeScriptNum (ws.getD 63 0)) := by
    rw [List.getElem?_append_left (by simp [hwsLen])]
    exact ws_drop_getElem? ws 7 56 (by omega)
  have hpick62 : ((ws.drop 7).map encodeScriptNum ++ frame7)[55]? = some (encodeScriptNum (ws.getD 62 0)) := by
    rw [List.getElem?_append_left (by simp [hwsLen])]
    exact ws_drop_getElem? ws 7 55 (by omega)
  have hop := op_c4
  have hP1 : RunsTo 5591
      { ops := v2FnOps_114, ip := 140, codeSep := cs, stack := frame7,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 159, codeSep := cs,
        stack := encodeScriptNum s8 :: ((ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 6 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_144]
      apply rt_split hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (fitsNum_small 144 (by decide)) (by omega)
      rw [hzSz]
      apply rt_nip hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl)
      apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_144]
      apply rt_split hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl) (fitsNum_small 144 (by decide))
        (by rw [ba_size_extract z 144 312 (by decide), hzSz]; decide)
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl)
      rw [hzMidEq]
      apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn51_EXPAND_EQ hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) hlk51 decode_v2FnBody_51
        ⟨hcfg, htbl, rfl, rfl, 6, z.extract 144 288, frame7, by decide, by decide, hzMidSz, hzMidC, rfl, rfl, rfl⟩
      rw [hdecMid]; change RunsTo _ { ops := v2FnOps_114, ip := 150, codeSep := cs, stack := ws.map encodeScriptNum ++ frame7, altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
      rw [hwsSplit]; simp only [List.map_cons, List.cons_append]
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) (hfit7 1 (by decide)) (hfit7 0 (by decide)) (packedBound_fitsNum (by decide) ha1.1)
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) (hfit7 2 (by decide)) (packedBound_fitsNum (by decide) ha1.1) (packedBound_fitsNum (by decide) ha2.1)
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl) (hfit7 3 (by decide)) (packedBound_fitsNum (by decide) ha2.1) (packedBound_fitsNum (by decide) ha3.1)
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) (hfit7 4 (by decide)) (packedBound_fitsNum (by decide) ha3.1) (packedBound_fitsNum (by decide) ha4.1)
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) (hfit7 5 (by decide)) (packedBound_fitsNum (by decide) ha4.1) (packedBound_fitsNum (by decide) ha5.1)
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) (hfit7 6 (by decide)) (packedBound_fitsNum (by decide) ha5.1) (packedBound_fitsNum (by decide) ha6.1)
      apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_57]
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) (fitsNum_small 57 (by decide)) hpick63
      apply rt_add hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) (packedBound_fitsNum (by decide) ha6.1) (hfit7 63 (by decide)) (packedBound_fitsNum (by decide) ha7.1)
      exact runsTo_refl _) (by decide)
  have hP2 := fn114_phase3a_p2 tx idx cfg fnOut hcfg htbl cs ctrl hact
    s8 (ws.getD 62 0) (ws.getD 63 0) (eq6.getD 63 EF3.zero)
    ((ws.drop 7).map encodeScriptNum ++ frame7) alt ha7.1 (hb 63 (by decide)) h63c (hu 63 (by decide)) hpick63b hpick62
  rw [hunpS8] at hP2
  exact rt_cast_cost (by decide) (runsTo_trans hP1 hP2)

private def sumShRem (eq6 : List EF3) : Nat → EF3 → EF3
  | 0, acc => acc
  | k + 1, acc => sumShRem eq6 k (EF3.add acc (eq6.getD (49 + k) EF3.zero))

private theorem sumShRem_13_eq (eq6 : List EF3) (hcan : ∀ i, (eq6.getD i EF3.zero).canonical) :
    sumShRem eq6 13 (eq6.getD 62 EF3.zero) =
      (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero := by
  simp only [sumShRem, List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
             List.cons_append, List.foldl_cons, List.foldl_nil]
  rw [ef3_zero_add _ (hcan 62)]

private theorem fn114_loop1_sumSh (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (tailStk alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6)
    (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical) :
    let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero
    RunsTo 189
      { ops := v2FnOps_114, ip := 176, codeSep := cs,
        stack := encodeScriptNum 55 :: encodeScriptNum (ws.getD 62 0) ::
                 ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 194, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ tailStk,
        altStack := encodeEF3_24 sumSh :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hact1 : executionIsActive (.loop 176 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop := op_c5
  have hLoop : ∀ (k : Nat) (acc : Int),
      1 ≤ k → k ≤ 13 → PackedBound (7 * (14 - k) * PNat) acc →
      ∃ accFin : Int,
        PackedBound (98 * PNat) accFin ∧
        unpack17 accFin = sumShRem eq6 k (unpack17 acc) ∧
        RunsTo (11 * k)
          { ops := v2FnOps_114, ip := 177, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (42 + k)) :: encodeScriptNum acc ::
                     ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 176 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 188, codeSep := cs,
            stack := encodeScriptNum 42 :: encodeScriptNum accFin ::
                     ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let wCur := ws.getD (49 + m) 0
      have hwBd : PackedBound (7 * PNat) wCur := ws_getD_bound ws _ hwsBd (49 + m) (by omega)
      have hwUnp : unpack17 wCur = eq6.getD (49 + m) EF3.zero := ws_getD_unpack ws eq6 hwsMap (49 + m) (by omega)
      have hMle : 7 * PNat + 7 * (14 - (m + 1)) * PNat ≤ 128 * 256 ^ 16 := by
        have h1 : 7 * PNat + 7 * (14 - (m + 1)) * PNat ≤ 98 * PNat := by
          have : 7 * (14 - (m + 1)) ≤ 91 := by omega
          have h2 : 7 * (14 - (m + 1)) * PNat ≤ 91 * PNat := Nat.mul_le_mul_right PNat this
          omega
        have h98 : 98 * PNat ≤ 128 * 256 ^ 16 := by decide
        omega
      have hsum := packedBound_add hwBd haccBd hMle
      have hacc'Bd : PackedBound (7 * (14 - m) * PNat) (wCur + acc) := by
        refine packedBound_mono ?_ hsum.1
        have hmul : 7 * (14 - m) * PNat = 7 * PNat + 7 * (14 - (m + 1)) * PNat := by
          have : 7 * (14 - m) = 7 + 7 * (14 - (m + 1)) := by omega
          rw [this, Nat.add_mul]
        omega
      have hpick : (encodeScriptNum (Int.ofNat (42 + (m + 1))) :: encodeScriptNum acc ::
          ((ws.drop 7).map encodeScriptNum ++ tailStk))[42 + (m + 1) + 1]? = some (encodeScriptNum wCur) := by
        have hi : 42 + (m + 1) + 1 = (42 + m) + 1 + 1 := by omega
        rw [hi, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_append_left (by simp [hwsLen]; omega)]
        simpa only [show 7 + (42 + m) = 49 + m by omega] using ws_drop_getElem? ws 7 (42 + m) (by omega)
      have h1add : Int.ofNat (42 + (m + 1)) + 1 = Int.ofNat (42 + (m + 1) + 1) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have h1sub : Int.ofNat (42 + (m + 1)) - 1 = Int.ofNat (42 + m) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hBody : RunsTo 10
          { ops := v2FnOps_114, ip := 177, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (42 + (m + 1))) :: encodeScriptNum acc ::
                     ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 176 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 187, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat (42 + m) = Int.ofNat 42)) ::
                     encodeScriptNum (Int.ofNat (42 + m)) :: encodeScriptNum (wCur + acc) ::
                     ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 176 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        exact rt_cast (by
          apply rt_dup hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl)
          apply rt_1add hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl)
            (fitsNum_small _ (by omega)) (by rw [h1add]; exact fitsNum_small _ (by omega))
          rw [h1add]
          apply rt_pick hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl)
            (fitsNum_small _ (by omega)) hpick
          apply rt_rot hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl)
          apply rt_add hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl)
            (packedBound_fitsNum (by decide) hwBd) (packedBound_fitsNum (by omega) haccBd)
            (packedBound_fitsNum (by omega) hsum.1)
          apply rt_swap hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
          apply rt_1sub hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl)
            (fitsNum_small _ (by omega)) (by rw [h1sub]; exact fitsNum_small _ (by omega))
          rw [h1sub]
          apply rt_dup hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl)
          apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) (by decide) (by decide)
          rw [← enc_42]
          apply rt_numEq hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl)
            (fitsNum_small _ (by omega)) (fitsNum_small 42 (by decide))
          exact runsTo_refl _) (by decide)
      cases m with
      | zero =>
        have hdec : decide (Int.ofNat (42 + 0) = Int.ofNat 42) = true := by decide
        rw [hdec] at hBody
        refine ⟨wCur + acc, by simpa using hacc'Bd, ?_, ?_⟩
        · simp only [sumShRem, hsum.2, hwUnp, ef3_add_comm]
        · refine rt_cast_cost (c1 := 10 + 1) (by decide) (runsTo_trans hBody ?_)
          exact runsTo_until_exit _ 176 ctrl (encodeBool true) _ rfl hact
            (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) rfl rfl (by decide)
      | succ m' =>
        have hdec : decide (Int.ofNat (42 + (m' + 1)) = Int.ofNat 42) = false :=
          decide_eq_false (by simp only [Int.ofNat_eq_natCast]; omega)
        rw [hdec] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (wCur + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, ?_⟩
        · rw [hFinUnp]; simp only [sumShRem, hsum.2, hwUnp, ef3_add_comm]
        · refine rt_cast_cost (c1 := 10 + 1 + 11 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)
          exact runsTo_until_continue _ 176 ctrl (encodeBool false) _ rfl hact
            (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) rfl rfl (by decide)
  have hBegin : RunsTo 1
      { ops := v2FnOps_114, ip := 176, codeSep := cs,
        stack := encodeScriptNum 55 :: encodeScriptNum (ws.getD 62 0) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 177, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (42 + 13)) :: encodeScriptNum (ws.getD 62 0) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := .loop 176 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } :=
    runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 13 (ws.getD 62 0) (by decide) (by decide)
    (by simpa using ws_getD_bound ws _ hwsBd 62 (by omega))
  have hFinEq : unpack17 accFin =
      (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero := by
    rw [hFinUnp, ws_getD_unpack ws eq6 hwsMap 62 (by omega), sumShRem_13_eq eq6 hcanEq]
  have hPost : RunsTo 45
      { ops := v2FnOps_114, ip := 188, codeSep := cs,
        stack := encodeScriptNum 42 :: encodeScriptNum accFin :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 194, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ tailStk,
        altStack := encodeEF3_24 (unpack17 accFin) :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
      apply rt_unpkSk_bound hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl)
        (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) (by decide) hFinBd
      apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, unpack17_canon accFin, rfl, rfl⟩
      apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl)
      exact runsTo_refl _) (by decide)
  rw [hFinEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

private theorem encodeNotInt_nat_w0 (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem fn114_loop2_copy14 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ws : List Int) (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hwsLen : ws.length = 64) :
    let ws14 := (ws.drop 49).take 14
    RunsTo 104
      { ops := v2FnOps_114, ip := 194, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 207, codeSep := cs,
        stack := rp :: encodeScriptNum 0 ::
                 (ws14.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  have hact1 : executionIsActive (.loop 195 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop := op_c5
  have hLoop : ∀ (k : Nat) (copied : List Int),
      1 ≤ k → k ≤ 14 → copied = (ws.drop (49 + k)).take (14 - k) →
      RunsTo (7 * k)
        { ops := v2FnOps_114, ip := 196, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
          altStack := alt, controlStack := .loop 195 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_114, ip := 203, codeSep := cs,
          stack := encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
          altStack := alt, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro copied _ hm hcop
      have hcopLen : copied.length = 14 - (m + 1) := by rw [hcop, List.length_take, List.length_drop, hwsLen]; omega
      have hpick : (encodeScriptNum (Int.ofNat (m + 1)) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7))[56]? =
          some (encodeScriptNum (ws.getD (49 + m) 0)) := by
        rw [List.getElem?_cons_succ, List.append_assoc,
            List.getElem?_append_right (by simp [hcopLen]; omega)]
        have hi : 55 - (copied.map encodeScriptNum).length = 42 + m := by simp [hcopLen]; omega
        rw [hi, List.getElem?_append_left (by simp [hwsLen]; omega)]
        simpa only [show 7 + (42 + m) = 49 + m by omega] using ws_drop_getElem? ws 7 (42 + m) (by omega)
      have hnextCop : ws.getD (49 + m) 0 :: copied = (ws.drop (49 + m)).take (14 - m) := by
        rw [hcop]
        have hd := ws_drop_eq_cons ws (49 + m) (by omega)
        rw [show 49 + m + 1 = 49 + (m + 1) by omega] at hd
        rw [hd, show 14 - m = (14 - (m + 1)) + 1 by omega, List.take_succ_cons]
      have h1sub : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_natCast]; omega
      have hBody : RunsTo 6
          { ops := v2FnOps_114, ip := 196, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (m + 1)) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
            altStack := alt, controlStack := .loop 195 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 202, codeSep := cs,
            stack := encodeBool (m == 0) :: encodeScriptNum (Int.ofNat m) ::
                     (((ws.drop (49 + m)).take (14 - m)).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
            altStack := alt, controlStack := .loop 195 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        exact rt_cast (by
          apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) (by decide) (by decide)
          rw [← enc_56]
          apply rt_pick hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) (fitsNum_small 56 (by decide)) hpick
          apply rt_swap hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl)
          apply rt_1sub hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
            (fitsNum_small (m + 1) (by omega)) (by rw [h1sub]; exact fitsNum_small m (by omega))
          rw [h1sub]
          apply rt_dup hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl)
          apply rt_not hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl) (fitsNum_small m (by omega))
          rw [encodeNotInt_nat_w0 m, ← hnextCop]; simp only [List.map_cons, List.cons_append]
          exact runsTo_refl _) (by decide)
      cases m with
      | zero =>
        refine rt_cast_cost (c1 := 6 + 1) (by decide) (runsTo_trans hBody ?_)
        exact runsTo_until_exit _ 195 ctrl (encodeBool true) _ rfl hact
          (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) rfl rfl (by decide)
      | succ m' =>
        have hrec := ih ((ws.drop (49 + (m' + 1))).take (14 - (m' + 1))) (by omega) (by omega) rfl
        refine rt_cast_cost (c1 := 6 + 1 + 7 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hrec)
        exact runsTo_until_continue _ 195 ctrl (encodeBool false) _ rfl hact
          (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) rfl rfl (by decide)
  have hPre : RunsTo 2
      { ops := v2FnOps_114, ip := 194, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ frame7,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 196, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 14) :: ([].map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := .loop 195 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_smallInt 14 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl)
  have hMain := hLoop 14 [] (by decide) (by decide) (by simp)
  have hpickRp : (encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7))[76]? = some rp := by
    change ((((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum) ++ frame7)[75]? = some rp
    have hl1 : (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum).length = 71 := by
      simp [hwsLen]
    rw [List.getElem?_append_right (by omega), hl1]; rfl
  have hPost : RunsTo 4
      { ops := v2FnOps_114, ip := 203, codeSep := cs,
        stack := encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 207, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl) (by decide) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x4c]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_76]
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) (fitsNum_small 76 (by decide)) hpickRp
      exact runsTo_refl _) (by decide)
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain) hPost)

private def dotShTerm (rSh eq6 : List EF3) (j : Nat) : EF3 :=
  let rj := rSh.getD j EF3.zero
  EF3.mul rj (EF3.add (EF3.mul rj (eq6.getD (63 - (2 * j + 2)) EF3.zero)) (eq6.getD (63 - (2 * j + 1)) EF3.zero))

private theorem fn114_loop3_dotSh (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6)
    (hrpSz : rp.size = 168)
    (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) :
    let ws14 := (ws.drop 49).take 14
    let rSh := decodeEF3List rp 7
    let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (dotShTerm rSh eq6 j)) EF3.zero
    RunsTo 1323
      { ops := v2FnOps_114, ip := 207, codeSep := cs,
        stack := rp :: encodeScriptNum 0 ::
                 (ws14.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 222, codeSep := cs,
        stack := r :: encodeScriptNum 0 ::
                 ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 dotSh :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let tail57 := (ws.drop 7).map encodeScriptNum ++ frame7
  let rSh := decodeEF3List rp 7
  have hlk80 := v2FnLookup_of_hasTable htbl v2FnLookup_80
  have hlk71 := v2FnLookup_of_hasTable htbl v2FnLookup_71
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hact1 : executionIsActive (.loop 207 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop := op_c6
  have hLoop : ∀ (k : Nat) (acc : Int),
      1 ≤ k → k ≤ 7 → PackedBound (1 + (7 - k) * (3 * PNat * PNat)) acc →
      ∃ accFin : Int,
        PackedBound (1 + 7 * (3 * PNat * PNat)) accFin ∧
        unpack17 accFin = (List.range k).reverse.foldl (fun a j => EF3.add a (dotShTerm rSh eq6 j)) (unpack17 acc) ∧
        RunsTo (182 * k)
          { ops := v2FnOps_114, ip := 208, codeSep := cs,
            stack := rp.extract 0 (24 * k) :: encodeScriptNum acc ::
                     (((ws.drop (63 - 2 * k)).take (2 * k)).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 207 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 213, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accFin :: tail57,
            altStack := alt, controlStack := ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let rpCur := rp.extract 0 (24 * (m + 1))
      have hrpCurSz : rpCur.size = 24 * (m + 1) := by rw [ba_size_extract rp 0 (24 * (m + 1)) (by omega), hrpSz]; omega
      have hpreEq : rpCur.extract 0 (rpCur.size - 24) = rp.extract 0 (24 * m) := by
        rw [hrpCurSz, show 24 * (m + 1) - 24 = 24 * m by omega]
        simpa only [Nat.zero_add] using ba_extract_extract rp 0 (24 * (m + 1)) 0 (24 * m) (by omega) (by omega)
      have htailEq : rpCur.extract (rpCur.size - 24) rpCur.size = rp.extract (24 * m) (24 * (m + 1)) := by
        rw [hrpCurSz, show 24 * (m + 1) - 24 = 24 * m by omega]
        have h := ba_extract_extract rp 0 (24 * (m + 1)) (24 * m) 24 (by omega) (by omega)
        simpa only [Nat.zero_add, show 24 * m + 24 = 24 * (m + 1) by omega] using h
      let a := decodeEF3_24 (rp.extract (24 * m) (24 * (m + 1)))
      have haC : a.canonical := hrpC m (by omega)
      have haEq : a = rSh.getD m EF3.zero := (decodeEF3List_getD rp 7 m (by omega)).symm
      let idx0 := 63 - 2 * (m + 1)
      let w0 := ws.getD idx0 0
      let w1 := ws.getD (idx0 + 1) 0
      have hw0Bd : PackedBound (7 * PNat) w0 := ws_getD_bound ws _ hwsBd idx0 (by omega)
      have hw1Bd : PackedBound (7 * PNat) w1 := ws_getD_bound ws _ hwsBd (idx0 + 1) (by omega)
      have htakeEq : (ws.drop idx0).take (2 * (m + 1)) = w0 :: w1 :: (ws.drop (63 - 2 * m)).take (2 * m) := by
        have hd0 := ws_drop_eq_cons ws idx0 (by omega)
        have hd1 := ws_drop_eq_cons ws (idx0 + 1) (by omega)
        rw [hd0, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.take_succ_cons,
            hd1, List.take_succ_cons, show idx0 + 1 + 1 = 63 - 2 * m by omega]
      rcases hw0Bd with ⟨x0, x1, x2, hx0, hx1, hx2, hw0Eq⟩
      have h7lt : 7 * PNat < 128 * 256 ^ 16 := by decide
      have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      let u0 := unpack17 w0
      have hu0Eq : u0 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
        dsimp only [u0]; rw [hw0Eq, unpack17_of_packed (by omega) (by omega) (by omega)]
      let prod1 := mulCol17Pk (colsk a) u0
      have hp1Bd : PackedBound (3 * PNat * PNat) prod1 := packedBound_mulCol17Pk a u0 haC (unpack17_canon w0)
      have hmidP := packedBound_add hp1Bd hw1Bd (by decide)
      let mid := prod1 + w1
      rcases hmidP.1 with ⟨y0, y1, y2, hy0, hy1, hy2, hmidEq⟩
      have hmidLt : 3 * PNat * PNat + 7 * PNat < 128 * 256 ^ 16 := by decide
      let uMid := unpack17 mid
      have huMidEq : uMid = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
        dsimp only [uMid, mid]; rw [hmidEq, unpack17_of_packed (by omega) (by omega) (by omega)]
      let prod2 := mulCol17Pk (colsk a) uMid
      have hp2Bd : PackedBound (3 * PNat * PNat) prod2 := packedBound_mulCol17Pk a uMid haC (unpack17_canon mid)
      have haccMle : 3 * PNat * PNat + (1 + (7 - (m + 1)) * (3 * PNat * PNat)) ≤ 128 * 256 ^ 16 := by
        have h1 : 1 + 7 * (3 * PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
        have h2 : (7 - (m + 1)) * (3 * PNat * PNat) ≤ 6 * (3 * PNat * PNat) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hacc'P := packedBound_add hp2Bd haccBd haccMle
      have hacc'Bd : PackedBound (1 + (7 - m) * (3 * PNat * PNat)) (prod2 + acc) := by
        refine packedBound_mono ?_ hacc'P.1
        have : (7 - m) * (3 * PNat * PNat) = 3 * PNat * PNat + (7 - (m + 1)) * (3 * PNat * PNat) := by
          rw [show 7 - m = 1 + (7 - (m + 1)) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hunpAcc' : unpack17 (prod2 + acc) = EF3.add (unpack17 acc) (dotShTerm rSh eq6 m) := by
        rw [hacc'P.2, ef3_add_comm, unpack17_mulCol17Pk a uMid haC (unpack17_canon mid)]
        dsimp only [uMid, mid]; rw [hmidP.2]
        dsimp only [prod1]; rw [unpack17_mulCol17Pk a u0 haC (unpack17_canon w0)]
        dsimp only [u0, w0, w1, dotShTerm]
        rw [ws_getD_unpack ws eq6 hwsMap idx0 (by omega),
            ws_getD_unpack ws eq6 hwsMap (idx0 + 1) (by omega), haEq,
            show idx0 + 1 = 63 - (2 * m + 1) by omega, show idx0 = 63 - (2 * m + 2) by omega]
      have hBody : RunsTo 181
          { ops := v2FnOps_114, ip := 208, codeSep := cs,
            stack := rpCur :: encodeScriptNum acc ::
                     (((ws.drop idx0).take (2 * (m + 1))).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 207 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 212, codeSep := cs,
            stack := encodeBool ((rp.extract 0 (24 * m)).size == 0) :: rp.extract 0 (24 * m) ::
                     encodeScriptNum (prod2 + acc) :: (((ws.drop (63 - 2 * m)).take (2 * m)).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 207 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [htakeEq]; simp only [List.map_cons, List.cons_append]
        exact rt_cast (by
          apply rt_push (.direct 1) (ByteArray.mk #[0x50]) hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) (by decide) (by decide)
          apply rt_invoke cert_v2_fn80_POP24_UNP_COLSK_DUP3 hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) hlk80 decode_v2FnBody_80
            ⟨hcfg, htbl, rfl, rfl, rpCur, encodeScriptNum acc, _, by omega, by omega, by rw [htailEq]; exact haC, rfl, rfl, rfl⟩
          rw [htailEq, hpreEq]
          apply rt_push (.direct 1) (ByteArray.mk #[0x47]) hcfg hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (by decide) (by decide)
          apply rt_invoke cert_v2_fn71_COL17_ACCUM_2X_ALT hact1 (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) hlk71 decode_v2FnBody_71
            ⟨hcfg, htbl, rfl, rfl, 6, a, a, x0, x1, x2, y0, y1, y2, w1, acc, rp.extract 0 (24 * m),
             _, ((ws.drop (63 - 2 * m)).take (2 * m)).map encodeScriptNum ++ tail57, alt, fitsNum_small 6 (by decide), haC, haC,
             by omega, by omega, by omega, by omega, by omega, by omega,
             packedBound_fitsNum (by decide) hw1Bd, packedBound_fitsNum (by omega) haccBd,
             by rw [ba_size_extract rp 0 (24 * m) (by omega), hrpSz]; omega,
             by dsimp only [u0, mid, prod1] at hu0Eq hmidEq; rw [← hu0Eq]; exact hmidEq,
             packedBound_fitsNum (M := 3 * PNat * PNat + 7 * PNat) (by decide) (by dsimp only [mid, prod1] at hmidEq; rw [← hmidEq]; exact hmidP.1),
             packedBound_fitsNum (M := 3 * PNat * PNat + (1 + (7 - (m + 1)) * (3 * PNat * PNat))) (by omega) (by dsimp only [uMid] at huMidEq; rw [← huMidEq]; exact hacc'P.1),
             by rw [hw0Eq]; rfl, rfl, rfl, by dsimp only [uMid] at huMidEq; rw [← huMidEq], rfl⟩
          exact runsTo_refl _) (by decide)
      cases m with
      | zero =>
        have hemp : rp.extract 0 (24 * 0) = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (rp.extract 0 0).size = 0; rw [ba_size_extract rp 0 0 (by decide)]; omega
          · intro i hi; change i < (rp.extract 0 0).size at hi; rw [ba_size_extract rp 0 0 (by decide)] at hi; omega
        rw [hemp] at hBody
        refine ⟨prod2 + acc, by simpa using hacc'Bd, ?_, ?_⟩
        · simp only [show List.range 1 = [0] from rfl, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
          exact hunpAcc'
        · refine rt_cast_cost (c1 := 181 + 1) (by decide) (runsTo_trans hBody ?_)
          exact runsTo_until_exit _ 207 ctrl (encodeBool true) _ rfl hact
            (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) rfl rfl (by decide)
      | succ m' =>
        have hsz : (rp.extract 0 (24 * (m' + 1))).size = 24 * (m' + 1) := by
          rw [ba_size_extract rp 0 (24 * (m' + 1)) (by omega), hrpSz]; omega
        have hbeq : ((rp.extract 0 (24 * (m' + 1))).size == 0) = false := by rw [hsz]; simp [BEq.beq]
        rw [hbeq] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (prod2 + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, ?_⟩
        · rw [hFinUnp, hunpAcc']
          simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
                     List.nil_append, List.cons_append, List.foldl_cons]
        · refine rt_cast_cost (c1 := 181 + 1 + 182 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)
          exact runsTo_until_continue _ 207 ctrl (encodeBool false) _ rfl hact
            (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) rfl rfl (by decide)
  have hBegin : RunsTo 1
      { ops := v2FnOps_114, ip := 207, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ tail57),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 208, codeSep := cs,
        stack := rp.extract 0 (24 * 7) :: encodeScriptNum 0 :: (((ws.drop (63 - 2 * 7)).take (2 * 7)).map encodeScriptNum ++ tail57),
        altStack := alt, controlStack := .loop 207 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show rp.extract 0 (24 * 7) = rp from ba_extract_full rp 168 hrpSz]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 7 0 (by decide) (by decide) (by simpa using packedBound_zero)
  have hFinEq : unpack17 accFin = (List.range 7).foldl (fun a j => EF3.add a (dotShTerm rSh eq6 j)) EF3.zero := by
    rw [hFinUnp, unpack17_zero]
    exact foldl_ef3_add_rev (dotShTerm rSh eq6) (fun _ => EF3.mul_canonical _ _) (List.range 7)
  have hpickR : (encodeScriptNum 0 :: tail57)[63]? = some r := by
    change ((ws.drop 7).map encodeScriptNum ++ frame7)[62]? = some r
    rw [List.getElem?_append_right (by simp [hwsLen])]
    have : 62 - ((ws.drop 7).map encodeScriptNum).length = 5 := by simp [hwsLen]
    rw [this]; rfl
  have hPost : RunsTo 48
      { ops := v2FnOps_114, ip := 213, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum accFin :: tail57,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 222, codeSep := cs,
        stack := r :: encodeScriptNum 0 :: tail57,
        altStack := encodeEF3_24 (unpack17 accFin) :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
      apply rt_unpkSk_bound hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl)
        (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) (by decide) hFinBd
      apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, unpack17_canon accFin, rfl, rfl⟩
      apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl)
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl) (by decide) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_63]
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) (fitsNum_small 63 (by decide)) hpickR
      exact runsTo_refl _) (by decide)
  rw [hFinEq] at hPost
  rw [List.append_assoc]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

private def dotZcTerm (rZc eq6 : List EF3) (j : Nat) : EF3 :=
  let rj := rZc.getD j EF3.zero
  let poly := [8, 7, 6, 5, 4, 3, 2, 1].foldl
    (fun h d => EF3.add (EF3.mul rj h) (eq6.getD (63 - (8 * j + d)) EF3.zero)) EF3.zero
  EF3.mul rj poly

private theorem fn114_loop4_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rCur : ByteArray) (acc w0 w1 w2 w3 w4 w5 w6 w7 : Int) (Macc : Nat)
    (tailStk alt : List ByteArray)
    (hge24 : 24 ≤ rCur.size) (hle10k : rCur.size ≤ 10000)
    (haC : (decodeEF3_24 (rCur.extract (rCur.size - 24) rCur.size)).canonical)
    (hMacc : Macc + 3 * PNat * PNat ≤ 128 * 256 ^ 16) (haccBd : PackedBound Macc acc)
    (hw0 : PackedBound (7 * PNat) w0) (hw1 : PackedBound (7 * PNat) w1)
    (hw2 : PackedBound (7 * PNat) w2) (hw3 : PackedBound (7 * PNat) w3)
    (hw4 : PackedBound (7 * PNat) w4) (hw5 : PackedBound (7 * PNat) w5)
    (hw6 : PackedBound (7 * PNat) w6) (hw7 : PackedBound (7 * PNat) w7) :
    let a := decodeEF3_24 (rCur.extract (rCur.size - 24) rCur.size)
    let rPre := rCur.extract 0 (rCur.size - 24)
    let e0 := unpack17 w0; let e1 := unpack17 w1; let e2 := unpack17 w2; let e3 := unpack17 w3
    let e4 := unpack17 w4; let e5 := unpack17 w5; let e6 := unpack17 w6; let e7 := unpack17 w7
    let p1 := EF3.add (EF3.mul a e0) e1
    let p2 := EF3.add (EF3.mul a p1) e2
    let p3 := EF3.add (EF3.mul a p2) e3
    let p4 := EF3.add (EF3.mul a p3) e4
    let p5 := EF3.add (EF3.mul a p4) e5
    let p6 := EF3.add (EF3.mul a p5) e6
    let p7 := EF3.add (EF3.mul a p6) e7
    ∃ acc' : Int,
      PackedBound (Macc + 3 * PNat * PNat) acc' ∧
      unpack17 acc' = EF3.add (unpack17 acc) (EF3.mul a p7) ∧
      RunsTo 433
        { ops := v2FnOps_114, ip := 223, codeSep := cs,
          stack := rCur :: encodeScriptNum acc ::
                   encodeScriptNum w0 :: encodeScriptNum w1 :: encodeScriptNum w2 :: encodeScriptNum w3 ::
                   encodeScriptNum w4 :: encodeScriptNum w5 :: encodeScriptNum w6 :: encodeScriptNum w7 :: tailStk,
          altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_114, ip := 239, codeSep := cs,
          stack := encodeBool (rPre.size == 0) :: rPre :: encodeScriptNum acc' :: tailStk,
          altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let a := decodeEF3_24 (rCur.extract (rCur.size - 24) rCur.size)
  let rPre := rCur.extract 0 (rCur.size - 24)
  have hlk80 := v2FnLookup_of_hasTable htbl v2FnLookup_80
  have hlk29 := v2FnLookup_of_hasTable htbl v2FnLookup_29
  have hlk71 := v2FnLookup_of_hasTable htbl v2FnLookup_71
  have h7lt : 7 * PNat < 128 * 256 ^ 16 := by decide
  have hMlt : 3 * PNat * PNat + 7 * PNat < 128 * 256 ^ 16 := by decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hstep : ∀ (v w : Int) (Mv : Nat), Mv ≤ 3 * PNat * PNat + 7 * PNat →
      PackedBound Mv v → PackedBound (7 * PNat) w →
      ∃ x0 x1 x2 : Nat,
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        v = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) ∧
        let prod := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        PackedBound (3 * PNat * PNat + 7 * PNat) (prod + w) ∧
        unpack17 (prod + w) = EF3.add (EF3.mul a (unpack17 v)) (unpack17 w) := by
    intro v w Mv hMv hv hw
    rcases hv with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
    have hunp : unpack17 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) =
        ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ :=
      unpack17_of_packed (by omega) (by omega) (by omega)
    have hpBd := packedBound_mulCol17Pk a ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ haC
      (by rw [← hunp]; exact unpack17_canon _)
    have hadd := packedBound_add hpBd hw (by decide)
    refine ⟨x0, x1, x2, by omega, by omega, by omega, rfl, hadd.1, ?_⟩
    rw [hadd.2, unpack17_mulCol17Pk a _ haC (by rw [← hunp]; exact unpack17_canon _), ← hunp]
  have ⟨x0_0, x1_0, x2_0, h0_0, h1_0, h2_0, heq0, hb1, hu1⟩ := hstep w0 w1 (7 * PNat) (by decide) hw0 hw1
  let h1 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_0 % P, Int.ofNat x1_0 % P, Int.ofNat x2_0 % P⟩ + w1
  have ⟨x0_1, x1_1, x2_1, h0_1, h1_1, h2_1, heq1, hb2, hu2⟩ := hstep h1 w2 _ (Nat.le_refl _) hb1 hw2
  let h2 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_1 % P, Int.ofNat x1_1 % P, Int.ofNat x2_1 % P⟩ + w2
  have ⟨x0_2, x1_2, x2_2, h0_2, h1_2, h2_2, heq2, hb3, hu3⟩ := hstep h2 w3 _ (Nat.le_refl _) hb2 hw3
  let h3 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_2 % P, Int.ofNat x1_2 % P, Int.ofNat x2_2 % P⟩ + w3
  have ⟨x0_3, x1_3, x2_3, h0_3, h1_3, h2_3, heq3, hb4, hu4⟩ := hstep h3 w4 _ (Nat.le_refl _) hb3 hw4
  let h4 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_3 % P, Int.ofNat x1_3 % P, Int.ofNat x2_3 % P⟩ + w4
  have ⟨x0_4, x1_4, x2_4, h0_4, h1_4, h2_4, heq4, hb5, hu5⟩ := hstep h4 w5 _ (Nat.le_refl _) hb4 hw5
  let h5 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_4 % P, Int.ofNat x1_4 % P, Int.ofNat x2_4 % P⟩ + w5
  have ⟨x0_5, x1_5, x2_5, h0_5, h1_5, h2_5, heq5, hb6, hu6⟩ := hstep h5 w6 _ (Nat.le_refl _) hb5 hw6
  let h6 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_5 % P, Int.ofNat x1_5 % P, Int.ofNat x2_5 % P⟩ + w6
  have ⟨x0_6, x1_6, x2_6, h0_6, h1_6, h2_6, heq6, hb7, hu7⟩ := hstep h6 w7 _ (Nat.le_refl _) hb6 hw7
  let h7 := mulCol17Pk (colsk a) ⟨Int.ofNat x0_6 % P, Int.ofNat x1_6 % P, Int.ofNat x2_6 % P⟩ + w7
  rcases hb7 with ⟨y0, y1, y2, hy0, hy1, hy2, heq7⟩
  have hu7b : unpack17 h7 = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
    dsimp only [h7]; rw [heq7, unpack17_of_packed (by omega) (by omega) (by omega)]
  let prodF := mulCol17Pk (colsk a) ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩
  have hpFBd := packedBound_mulCol17Pk a ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ haC (by rw [← hu7b]; exact unpack17_canon _)
  have hacc'P := packedBound_add hpFBd haccBd (by omega)
  have hacc'Bd : PackedBound (Macc + 3 * PNat * PNat) (prodF + acc) := packedBound_mono (by omega) hacc'P.1
  let e0 := unpack17 w0; let e1 := unpack17 w1; let e2 := unpack17 w2; let e3 := unpack17 w3
  let e4 := unpack17 w4; let e5 := unpack17 w5; let e6 := unpack17 w6; let e7 := unpack17 w7
  let p1 := EF3.add (EF3.mul a e0) e1
  let p2 := EF3.add (EF3.mul a p1) e2
  let p3 := EF3.add (EF3.mul a p2) e3
  let p4 := EF3.add (EF3.mul a p3) e4
  let p5 := EF3.add (EF3.mul a p4) e5
  let p6 := EF3.add (EF3.mul a p5) e6
  let p7 := EF3.add (EF3.mul a p6) e7
  have hunpF : unpack17 (prodF + acc) = EF3.add (unpack17 acc) (EF3.mul a p7) := by
    rw [hacc'P.2, ef3_add_comm]
    dsimp only [prodF, p7, p6, p5, p4, p3, p2, p1, e7, e6, e5, e4, e3, e2, e1, e0]
    rw [unpack17_mulCol17Pk a _ haC (by rw [← hu7b]; exact unpack17_canon _), ← hu7b,
        hu7, hu6, hu5, hu4, hu3, hu2, hu1]
  have hop := op_c6
  refine ⟨prodF + acc, hacc'Bd, hunpF, ?_⟩
  exact rt_cast (by
    apply rt_push (.direct 1) (ByteArray.mk #[0x50]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn80_POP24_UNP_COLSK_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) hlk80 decode_v2FnBody_80
      ⟨hcfg, htbl, rfl, rfl, rCur, encodeScriptNum acc, _, hge24, hle10k, haC, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn29_COL17_ACCUM_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) hlk29 decode_v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, rfl, 6, a, x0_0, x1_0, x2_0, w1, _, fitsNum_small 6 (by decide), haC, h0_0, h1_0, h2_0,
       packedBound_fitsNum (by decide) hw1, packedBound_fitsNum (by decide) hb1,
       encodeScriptNum (colsk a).1, encodeScriptNum (colsk a).2.1, encodeScriptNum (colsk a).2.2, _, by rw [heq0]; rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn29_COL17_ACCUM_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) hlk29 decode_v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, rfl, 3, a, x0_1, x1_1, x2_1, w2, _, fitsNum_small 3 (by decide), haC, h0_1, h1_1, h2_1,
       packedBound_fitsNum (by decide) hw2, packedBound_fitsNum (by decide) hb2,
       encodeScriptNum (colsk a).1, encodeScriptNum (colsk a).2.1, encodeScriptNum (colsk a).2.2, _, by dsimp only [h1] at heq1; rw [heq1]; rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn29_COL17_ACCUM_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl) hlk29 decode_v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, rfl, 3, a, x0_2, x1_2, x2_2, w3, _, fitsNum_small 3 (by decide), haC, h0_2, h1_2, h2_2,
       packedBound_fitsNum (by decide) hw3, packedBound_fitsNum (by decide) hb3,
       encodeScriptNum (colsk a).1, encodeScriptNum (colsk a).2.1, encodeScriptNum (colsk a).2.2, _, by dsimp only [h2] at heq2; rw [heq2]; rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn29_COL17_ACCUM_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl) hlk29 decode_v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, rfl, 3, a, x0_3, x1_3, x2_3, w4, _, fitsNum_small 3 (by decide), haC, h0_3, h1_3, h2_3,
       packedBound_fitsNum (by decide) hw4, packedBound_fitsNum (by decide) hb4,
       encodeScriptNum (colsk a).1, encodeScriptNum (colsk a).2.1, encodeScriptNum (colsk a).2.2, _, by dsimp only [h3] at heq3; rw [heq3]; rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn29_COL17_ACCUM_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) hlk29 decode_v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, rfl, 3, a, x0_4, x1_4, x2_4, w5, _, fitsNum_small 3 (by decide), haC, h0_4, h1_4, h2_4,
       packedBound_fitsNum (by decide) hw5, packedBound_fitsNum (by decide) hb5,
       encodeScriptNum (colsk a).1, encodeScriptNum (colsk a).2.1, encodeScriptNum (colsk a).2.2, _, by dsimp only [h4] at heq4; rw [heq4]; rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn29_COL17_ACCUM_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) hlk29 decode_v2FnBody_29
      ⟨hcfg, htbl, rfl, rfl, rfl, 3, a, x0_5, x1_5, x2_5, w6, _, fitsNum_small 3 (by decide), haC, h0_5, h1_5, h2_5,
       packedBound_fitsNum (by decide) hw6, packedBound_fitsNum (by decide) hb6,
       encodeScriptNum (colsk a).1, encodeScriptNum (colsk a).2.1, encodeScriptNum (colsk a).2.2, _, by dsimp only [h5] at heq5; rw [heq5]; rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x47]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) (by decide) (by decide)
    apply rt_invoke cert_v2_fn71_COL17_ACCUM_2X_ALT hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) hlk71 decode_v2FnBody_71
      ⟨hcfg, htbl, rfl, rfl, 3, a, a, x0_6, x1_6, x2_6, y0, y1, y2, w7, acc, rPre,
       _, tailStk, alt, fitsNum_small 3 (by decide), haC, haC,
       h0_6, h1_6, h2_6, by omega, by omega, by omega,
       packedBound_fitsNum (by decide) hw7, packedBound_fitsNum (by omega) haccBd,
       by rw [ba_size_extract rCur 0 (rCur.size - 24) (by omega)]; omega,
       heq7, packedBound_fitsNum (M := 3 * PNat * PNat + 7 * PNat) (by decide) (by rw [← heq7]; exact ⟨y0, y1, y2, hy0, hy1, hy2, heq7⟩),
       packedBound_fitsNum (by omega) hacc'P.1,
       by dsimp only [h6] at heq6; rw [heq6]; rfl, rfl, rfl, rfl, rfl⟩
    exact runsTo_refl _) (by decide)

private theorem fn114_loop4_dotZc (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (wit et bt gm rp r z aDotSh aSumSh aEq0 aSumZc : ByteArray) (rest alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6)
    (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical)
    (hrSz : r.size = 168)
    (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) :
    let rZc := decodeEF3List r 7
    let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (dotZcTerm rZc eq6 j)) EF3.zero
    RunsTo 3090
      { ops := v2FnOps_114, ip := 222, codeSep := cs,
        stack := r :: encodeScriptNum 0 ::
                 ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := aDotSh :: aSumSh :: aEq0 :: aSumZc :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 252, codeSep := cs,
        stack := aSumZc :: aEq0 :: aSumSh :: aDotSh :: encodeEF3_24 dotZc ::
                 wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let alt4 := aDotSh :: aSumSh :: aEq0 :: aSumZc :: alt
  let rZc := decodeEF3List r 7
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hact1 : executionIsActive (.loop 222 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hop := op_c6
  have hLoop : ∀ (k : Nat) (acc : Int),
      1 ≤ k → k ≤ 7 → PackedBound (1 + (7 - k) * (3 * PNat * PNat)) acc →
      ∃ accFin : Int,
        PackedBound (1 + 7 * (3 * PNat * PNat)) accFin ∧
        unpack17 accFin = (List.range k).reverse.foldl (fun a j => EF3.add a (dotZcTerm rZc eq6 j)) (unpack17 acc) ∧
        RunsTo (434 * k)
          { ops := v2FnOps_114, ip := 223, codeSep := cs,
            stack := r.extract 0 (24 * k) :: encodeScriptNum acc ::
                     ((ws.drop (63 - 8 * k)).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 222 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 240, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accFin :: encodeScriptNum (ws.getD 63 0) :: frame7,
            altStack := alt4, controlStack := ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let rCur := r.extract 0 (24 * (m + 1))
      have hrCurSz : rCur.size = 24 * (m + 1) := by rw [ba_size_extract r 0 (24 * (m + 1)) (by omega), hrSz]; omega
      have hpreEq : rCur.extract 0 (rCur.size - 24) = r.extract 0 (24 * m) := by
        rw [hrCurSz, show 24 * (m + 1) - 24 = 24 * m by omega]
        simpa only [Nat.zero_add] using ba_extract_extract r 0 (24 * (m + 1)) 0 (24 * m) (by omega) (by omega)
      have htailEq : rCur.extract (rCur.size - 24) rCur.size = r.extract (24 * m) (24 * (m + 1)) := by
        rw [hrCurSz, show 24 * (m + 1) - 24 = 24 * m by omega]
        have h := ba_extract_extract r 0 (24 * (m + 1)) (24 * m) 24 (by omega) (by omega)
        simpa only [Nat.zero_add, show 24 * m + 24 = 24 * (m + 1) by omega] using h
      let i0 := 63 - 8 * (m + 1)
      have hdrop8 : ws.drop i0 =
          ws.getD i0 0 :: ws.getD (i0 + 1) 0 :: ws.getD (i0 + 2) 0 :: ws.getD (i0 + 3) 0 ::
          ws.getD (i0 + 4) 0 :: ws.getD (i0 + 5) 0 :: ws.getD (i0 + 6) 0 :: ws.getD (i0 + 7) 0 ::
          ws.drop (63 - 8 * m) := by
        have d0 := ws_drop_eq_cons ws i0 (by omega)
        have d1 := ws_drop_eq_cons ws (i0 + 1) (by omega)
        have d2 := ws_drop_eq_cons ws (i0 + 2) (by omega)
        have d3 := ws_drop_eq_cons ws (i0 + 3) (by omega)
        have d4 := ws_drop_eq_cons ws (i0 + 4) (by omega)
        have d5 := ws_drop_eq_cons ws (i0 + 5) (by omega)
        have d6 := ws_drop_eq_cons ws (i0 + 6) (by omega)
        have d7 := ws_drop_eq_cons ws (i0 + 7) (by omega)
        rw [d0, d1, d2, d3, d4, d5, d6, d7, show i0 + 7 + 1 = 63 - 8 * m by omega]
      have hMle : (1 + (7 - (m + 1)) * (3 * PNat * PNat)) + 3 * PNat * PNat ≤ 128 * 256 ^ 16 := by
        have h1 : 1 + 7 * (3 * PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
        have h2 : (7 - (m + 1)) * (3 * PNat * PNat) ≤ 6 * (3 * PNat * PNat) := Nat.mul_le_mul_right _ (by omega)
        omega
      have ⟨acc', hacc'Raw, hacc'Unp, hStep⟩ := fn114_loop4_step tx idx cfg fnOut hcfg htbl cs (.loop 222 false :: ctrl) hact1
        rCur acc (ws.getD i0 0) (ws.getD (i0 + 1) 0) (ws.getD (i0 + 2) 0) (ws.getD (i0 + 3) 0)
        (ws.getD (i0 + 4) 0) (ws.getD (i0 + 5) 0) (ws.getD (i0 + 6) 0) (ws.getD (i0 + 7) 0)
        (1 + (7 - (m + 1)) * (3 * PNat * PNat)) ((ws.drop (63 - 8 * m)).map encodeScriptNum ++ frame7) alt4
        (by omega) (by omega) (by rw [htailEq]; exact hrC m (by omega)) hMle haccBd
        (ws_getD_bound ws _ hwsBd i0 (by omega)) (ws_getD_bound ws _ hwsBd (i0 + 1) (by omega))
        (ws_getD_bound ws _ hwsBd (i0 + 2) (by omega)) (ws_getD_bound ws _ hwsBd (i0 + 3) (by omega))
        (ws_getD_bound ws _ hwsBd (i0 + 4) (by omega)) (ws_getD_bound ws _ hwsBd (i0 + 5) (by omega))
        (ws_getD_bound ws _ hwsBd (i0 + 6) (by omega)) (ws_getD_bound ws _ hwsBd (i0 + 7) (by omega))
      rw [hpreEq] at hStep
      have hacc'Bd : PackedBound (1 + (7 - m) * (3 * PNat * PNat)) acc' := by
        refine packedBound_mono ?_ hacc'Raw
        have : (7 - m) * (3 * PNat * PNat) = (7 - (m + 1)) * (3 * PNat * PNat) + 3 * PNat * PNat := by
          rw [show 7 - m = (7 - (m + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hTermEq : unpack17 acc' = EF3.add (unpack17 acc) (dotZcTerm rZc eq6 m) := by
        rw [hacc'Unp, htailEq]
        have haEq : decodeEF3_24 (r.extract (24 * m) (24 * (m + 1))) = rZc.getD m EF3.zero :=
          (decodeEF3List_getD r 7 m (by omega)).symm
        rw [haEq,
            ws_getD_unpack ws eq6 hwsMap i0 (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 1) (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 2) (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 3) (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 4) (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 5) (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 6) (by omega),
            ws_getD_unpack ws eq6 hwsMap (i0 + 7) (by omega)]
        unfold dotZcTerm
        simp only [List.foldl_cons, List.foldl_nil, ef3_mul_zero,
                   ef3_zero_add _ (hcanEq _)]
        rw [show i0 + 7 = 63 - (8 * m + 1) by omega,
            show i0 + 6 = 63 - (8 * m + 2) by omega,
            show i0 + 5 = 63 - (8 * m + 3) by omega,
            show i0 + 4 = 63 - (8 * m + 4) by omega,
            show i0 + 3 = 63 - (8 * m + 5) by omega,
            show i0 + 2 = 63 - (8 * m + 6) by omega,
            show i0 + 1 = 63 - (8 * m + 7) by omega,
            show i0 = 63 - (8 * m + 8) by omega]
      have hStep' : RunsTo 433
          { ops := v2FnOps_114, ip := 223, codeSep := cs,
            stack := rCur :: encodeScriptNum acc :: ((ws.drop i0).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 222 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_114, ip := 239, codeSep := cs,
            stack := encodeBool ((r.extract 0 (24 * m)).size == 0) :: r.extract 0 (24 * m) ::
                     encodeScriptNum acc' :: ((ws.drop (63 - 8 * m)).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 222 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [hdrop8]; simpa only [List.map_cons, List.cons_append] using hStep
      cases m with
      | zero =>
        have hemp : r.extract 0 (24 * 0) = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (r.extract 0 0).size = 0; rw [ba_size_extract r 0 0 (by decide)]; omega
          · intro i hi; change i < (r.extract 0 0).size at hi; rw [ba_size_extract r 0 0 (by decide)] at hi; omega
        have hd63 : ws.drop 63 = [ws.getD 63 0] := by
          rw [ws_drop_eq_cons ws 63 (by omega), List.drop_of_length_le (by omega)]
        rw [hemp, show 63 - 8 * 0 = 63 from rfl, hd63] at hStep'
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hStep'
        refine ⟨acc', by simpa using hacc'Bd, ?_, ?_⟩
        · simp only [show List.range 1 = [0] from rfl, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]
          exact hTermEq
        · refine rt_cast_cost (c1 := 433 + 1) (by decide) (runsTo_trans hStep' ?_)
          exact runsTo_until_exit _ 222 ctrl (encodeBool true) _ rfl hact
            (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl) rfl rfl (by decide)
      | succ m' =>
        have hsz : (r.extract 0 (24 * (m' + 1))).size = 24 * (m' + 1) := by
          rw [ba_size_extract r 0 (24 * (m' + 1)) (by omega), hrSz]; omega
        have hbeq : ((r.extract 0 (24 * (m' + 1))).size == 0) = false := by rw [hsz]; simp [BEq.beq]
        rw [hbeq] at hStep'
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih acc' (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, ?_⟩
        · rw [hFinUnp, hTermEq]
          simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
                     List.nil_append, List.cons_append, List.foldl_cons]
        · refine rt_cast_cost (c1 := 433 + 1 + 434 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hStep' ?_) hRec)
          exact runsTo_until_continue _ 222 ctrl (encodeBool false) _ rfl hact
            (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl) rfl rfl (by decide)
  have hBegin : RunsTo 1
      { ops := v2FnOps_114, ip := 222, codeSep := cs,
        stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 223, codeSep := cs,
        stack := r.extract 0 (24 * 7) :: encodeScriptNum 0 :: ((ws.drop (63 - 8 * 7)).map encodeScriptNum ++ frame7),
        altStack := alt4, controlStack := .loop 222 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show r.extract 0 (24 * 7) = r from ba_extract_full r 168 hrSz]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl)
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 7 0 (by decide) (by decide) (by simpa using packedBound_zero)
  have hFinEq : unpack17 accFin = (List.range 7).foldl (fun a j => EF3.add a (dotZcTerm rZc eq6 j)) EF3.zero := by
    rw [hFinUnp, unpack17_zero]
    exact foldl_ef3_add_rev (dotZcTerm rZc eq6) (fun _ => EF3.mul_canonical _ _) (List.range 7)
  have hPost : RunsTo 51
      { ops := v2FnOps_114, ip := 240, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum accFin :: encodeScriptNum (ws.getD 63 0) :: frame7,
        altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 252, codeSep := cs,
        stack := aSumZc :: aEq0 :: aSumSh :: aDotSh :: encodeEF3_24 (unpack17 accFin) :: frame7,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl)
      apply rt_unpkSk_bound hcfg htbl hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl)
        (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl) (by decide) hFinBd
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl)
      apply rt_roll hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 37 (by decide)]; rfl) (fitsNum_small 3 (by decide)) rfl
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 38 (by decide)]; rfl)
      apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 39 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 40 (by decide)]; rfl) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, unpack17_canon accFin, rfl, rfl⟩
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 41 (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 42 (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 43 (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 44 (by decide)]; rfl)
      exact runsTo_refl _) (by decide)
  rw [hFinEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

private theorem fn114_phase4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (aSumZc aEq0 aSumSh aDotSh aDotZc wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hetSz : et.size = 24) (hetC : (decodeEF3_24 et).canonical) :
    let eta := decodeEF3_24 et
    let eta2 := EF3.sq eta
    let eta3 := EF3.mul eta2 eta
    let eta4 := EF3.mul eta3 eta
    let eta5 := EF3.mul eta4 eta
    let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
    RunsTo 473
      { ops := v2FnOps_114, ip := 252, codeSep := cs,
        stack := aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 283, codeSep := cs,
        stack := etas :: aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk30 := v2FnLookup_of_hasTable htbl v2FnLookup_30
  have hlk36 := v2FnLookup_of_hasTable htbl v2FnLookup_36
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have hlk2 := v2FnLookup_of_hasTable htbl v2FnLookup_2
  have hetEx : et.extract 0 24 = et := ba_extract_full et 24 hetSz
  let frame12 := aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let eta := decodeEF3_24 et
  let eta2 := EF3.sq eta
  let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta
  let eta5 := EF3.mul eta4 eta
  have hop := op_c7
  have hA : RunsTo 354
      { ops := v2FnOps_114, ip := 252, codeSep := cs, stack := frame12,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 269, codeSep := cs,
        stack := encodeScriptNum eta4.c2 :: encodeScriptNum eta4.c1 :: encodeScriptNum eta4.c0 :: frame12,
        altStack := encodeEF3_24 eta4 :: encodeEF3_24 eta3 :: encodeEF3_24 eta2 :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 6 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 6, et, frame12, fitsNum_small 6 (by decide), rfl, by omega, rfl, rfl⟩
      rw [hetEx]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn30_SQE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) hlk30 decode_v2FnBody_30
        ⟨hcfg, htbl, rfl, rfl, rfl, eta, frame12, hetC, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn36_DUP3_PK_ALT hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl) hlk36 decode_v2FnBody_36
        ⟨hcfg, htbl, rfl, rfl, eta2, frame12, EF3.sq_canonical _, rfl, rfl, rfl⟩
      apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl)
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, et, eta2, frame12, fitsNum_small 9 (by decide), EF3.sq_canonical _, rfl, by omega, by rw [hetEx]; exact hetC, rfl, rfl⟩
      rw [hetEx]
      apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn36_DUP3_PK_ALT hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) hlk36 decode_v2FnBody_36
        ⟨hcfg, htbl, rfl, rfl, eta3, frame12, EF3.mul_canonical _ _, rfl, rfl, rfl⟩
      apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, et, eta3, frame12, fitsNum_small 9 (by decide), EF3.mul_canonical _ _, rfl, by omega, by rw [hetEx]; exact hetC, rfl, rfl⟩
      rw [hetEx]
      apply rt_push (.direct 1) (ByteArray.mk #[0x24]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn36_DUP3_PK_ALT hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) hlk36 decode_v2FnBody_36
        ⟨hcfg, htbl, rfl, rfl, eta4, frame12, EF3.mul_canonical _ _, rfl, rfl, rfl⟩
      exact runsTo_refl _) (by decide)
  have hB : RunsTo 119
      { ops := v2FnOps_114, ip := 269, codeSep := cs,
        stack := encodeScriptNum eta4.c2 :: encodeScriptNum eta4.c1 :: encodeScriptNum eta4.c0 :: frame12,
        altStack := encodeEF3_24 eta4 :: encodeEF3_24 eta3 :: encodeEF3_24 eta2 :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 283, codeSep := cs,
        stack := (encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))) :: frame12,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hs45 : (encodeEF3_24 eta4 ++ encodeEF3_24 eta5).size = 48 := by
      rw [ba_size_append_w0, encodeEF3_24_size, encodeEF3_24_size]
    have hs345 : (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)).size = 72 := by
      rw [ba_size_append_w0, encodeEF3_24_size, hs45]
    have hs2345 : (encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))).size = 96 := by
      rw [ba_size_append_w0, encodeEF3_24_size, hs345]
    exact rt_cast (by
      apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl)
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, et, eta4, frame12, fitsNum_small 9 (by decide), EF3.mul_canonical _ _, rfl, by omega, by rw [hetEx]; exact hetC, rfl, rfl⟩
      rw [hetEx]
      apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn2_PK_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) hlk2 decode_v2FnBody_2
        ⟨hcfg, rfl, rfl, rfl, eta5, frame12, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl)
      apply rt_swap hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
      apply rt_cat hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) (by change (encodeEF3_24 eta4 ++ encodeEF3_24 eta5).size ≤ 10000; omega)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl)
      apply rt_swap hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl)
      apply rt_cat hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) (by change (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)).size ≤ 10000; omega)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl)
      apply rt_swap hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl)
      apply rt_cat hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) (by change (encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))).size ≤ 10000; omega)
      exact runsTo_refl _) (by decide)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn114_phase5a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (sumZc eq0 sumSh dotSh dotZc eta2 eta3 eta4 eta5 : EF3)
    (hsumZc : sumZc.canonical) (heq0 : eq0.canonical) (hdotZc : dotZc.canonical)
    (heta2 : eta2.canonical) (heta3 : eta3.canonical)
    (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
    let frame13 := etas :: encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh ::
      encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
    let zcMask := EF3.add
      (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2)
      (EF3.mul (EF3.add eq0 dotZc) eta3)
    let zcPart := EF3.mul zcMask (EF3.oneMinus ((decodeEF3List z 13).getD 12 EF3.zero))
    RunsTo 533
      { ops := v2FnOps_114, ip := 283, codeSep := cs, stack := frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 320, codeSep := cs,
        stack := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk31 := v2FnLookup_of_hasTable htbl v2FnLookup_31
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk21 := v2FnLookup_of_hasTable htbl v2FnLookup_21
  let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
  let frame13 := etas :: encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh ::
    encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
  have ⟨hetasSz, hetas0, hetas1, _, _⟩ := ba_extract_concat4 (encodeEF3_24 eta2) (encodeEF3_24 eta3)
    (encodeEF3_24 eta4) (encodeEF3_24 eta5) (encodeEF3_24_size _) (encodeEF3_24_size _) (encodeEF3_24_size _) (encodeEF3_24_size _)
  change etas.size = 96 at hetasSz
  have hdecEq0 : decodeEF3_24 ((encodeEF3_24 eq0).extract 0 24) = eq0 := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 eq0 heq0]
  have hdecSumZc : decodeEF3_24 ((encodeEF3_24 sumZc).extract 0 24) = sumZc := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 sumZc hsumZc]
  have hdecDotZc : decodeEF3_24 ((encodeEF3_24 dotZc).extract 0 24) = dotZc := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 dotZc hdotZc]
  have hdecEta2 : decodeEF3_24 (etas.extract 0 24) = eta2 := by
    rw [hetas0, decodeEF3_24_encodeEF3_24 eta2 heta2]
  have hdecEta3 : decodeEF3_24 (etas.extract 24 48) = eta3 := by
    rw [hetas1, decodeEF3_24_encodeEF3_24 eta3 heta3]
  have hz12 : (decodeEF3List z 13).getD 12 EF3.zero = decodeEF3_24 (z.extract 288 312) := decodeEF3List_getD z 13 12 (by decide)
  rw [hz12]
  have hop := op_c8
  let t1 := EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2
  have hA : RunsTo 218
      { ops := v2FnOps_114, ip := 283, codeSep := cs, stack := frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 300, codeSep := cs,
        stack := encodeScriptNum t1.c2 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 2 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 2, encodeEF3_24 eq0, frame13, fitsNum_small 2 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecEq0]
      apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_128]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn31_MULF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) hlk31 decode_v2FnBody_31
        ⟨hcfg, rfl, rfl, rfl, eq0, 128, frame13, heq0, ⟨by decide, by decide⟩, rfl, rfl⟩
      apply rt_smallInt 4 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 4, encodeEF3_24 sumZc, _, fitsNum_small 4 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecSumZc]
      apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_64]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn31_MULF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) hlk31 decode_v2FnBody_31
        ⟨hcfg, rfl, rfl, rfl, sumZc, 64, _, hsumZc, ⟨by decide, by decide⟩, rfl, rfl⟩
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, _, _, frame13, ef3_scale_canon _ _, ef3_scale_canon _ _, rfl, rfl⟩
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl)
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 3, etas, _, frame13, fitsNum_small 3 (by decide), EF3.add_canonical _ _, rfl, by omega, by rw [hdecEta2]; exact heta2, rfl, rfl⟩
      rw [hdecEta2]
      exact runsTo_refl _) (by decide)
  have hB : RunsTo 315
      { ops := v2FnOps_114, ip := 300, codeSep := cs,
        stack := encodeScriptNum t1.c2 :: encodeScriptNum t1.c1 :: encodeScriptNum t1.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 320, codeSep := cs,
        stack := encodeScriptNum (EF3.mul (EF3.add t1 (EF3.mul (EF3.add eq0 dotZc) eta3)) (EF3.oneMinus (decodeEF3_24 (z.extract 288 312)))).c2 ::
                 encodeScriptNum (EF3.mul (EF3.add t1 (EF3.mul (EF3.add eq0 dotZc) eta3)) (EF3.oneMinus (decodeEF3_24 (z.extract 288 312)))).c1 ::
                 encodeScriptNum (EF3.mul (EF3.add t1 (EF3.mul (EF3.add eq0 dotZc) eta3)) (EF3.oneMinus (decodeEF3_24 (z.extract 288 312)))).c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 5, encodeEF3_24 eq0, _, fitsNum_small 5 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecEq0]
      apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 11, encodeEF3_24 dotZc, _, fitsNum_small 11 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecDotZc]
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, eq0, dotZc, _, heq0, hdotZc, rfl, rfl⟩
      apply rt_smallInt 6 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_24]
      apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, etas, 24, _, _, fitsNum_small 24 (by decide), by omega, EF3.add_canonical _ _, by rw [hdecEta3]; exact heta3, rfl, rfl⟩
      rw [hdecEta3]
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, t1, _, frame13, EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl) (fitsNum_small 15 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_288]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl) hlk21 decode_v2FnBody_21
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, frame13, fitsNum_small 288 (by decide), by omega, EF3.add_canonical _ _, hzC 12 (by decide), rfl, rfl⟩
      exact runsTo_refl _) (by decide)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn114_phase5b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (zcPart sumZc eq0 sumSh dotSh dotZc eta2 eta3 eta4 eta5 : EF3)
    (hzcPart : zcPart.canonical) (heq0 : eq0.canonical) (hsumSh : sumSh.canonical) (hdotSh : dotSh.canonical)
    (heta4 : eta4.canonical) (heta5 : eta5.canonical)
    (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
    let frame13 := etas :: encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh ::
      encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
    let shMask := EF3.add
      (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4)
      (EF3.mul (EF3.add eq0 dotSh) eta5)
    let libraCore := EF3.add zcPart (EF3.mul shMask ((decodeEF3List z 13).getD 12 EF3.zero))
    RunsTo 520
      { ops := v2FnOps_114, ip := 320, codeSep := cs,
        stack := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 359, codeSep := cs,
        stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk31 := v2FnLookup_of_hasTable htbl v2FnLookup_31
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk11 := v2FnLookup_of_hasTable htbl v2FnLookup_11
  have hlk25 := v2FnLookup_of_hasTable htbl v2FnLookup_25
  let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
  let frame13 := etas :: encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh ::
    encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let zcStk := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: frame13
  have ⟨hetasSz, _, _, hetas2, hetas3⟩ := ba_extract_concat4 (encodeEF3_24 eta2) (encodeEF3_24 eta3)
    (encodeEF3_24 eta4) (encodeEF3_24 eta5) (encodeEF3_24_size _) (encodeEF3_24_size _) (encodeEF3_24_size _) (encodeEF3_24_size _)
  change etas.size = 96 at hetasSz
  have hdecEq0 : decodeEF3_24 ((encodeEF3_24 eq0).extract 0 24) = eq0 := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 eq0 heq0]
  have hdecSumSh : decodeEF3_24 ((encodeEF3_24 sumSh).extract 0 24) = sumSh := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 sumSh hsumSh]
  have hdecDotSh : decodeEF3_24 ((encodeEF3_24 dotSh).extract 0 24) = dotSh := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 dotSh hdotSh]
  have hdecEta4 : decodeEF3_24 (etas.extract 48 72) = eta4 := by
    rw [hetas2, decodeEF3_24_encodeEF3_24 eta4 heta4]
  have hdecEta5 : decodeEF3_24 (etas.extract 72 96) = eta5 := by
    rw [hetas3, decodeEF3_24_encodeEF3_24 eta5 heta5]
  have hz12 : (decodeEF3List z 13).getD 12 EF3.zero = decodeEF3_24 (z.extract 288 312) := decodeEF3List_getD z 13 12 (by decide)
  rw [hz12]
  have hop := op_c9
  let s1 := EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4
  have hA : RunsTo 216
      { ops := v2FnOps_114, ip := 320, codeSep := cs, stack := zcStk,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 339, codeSep := cs,
        stack := encodeScriptNum s1.c2 :: encodeScriptNum s1.c1 :: encodeScriptNum s1.c0 :: zcStk,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 5, encodeEF3_24 eq0, zcStk, fitsNum_small 5 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecEq0]
      apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_128]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn31_MULF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) hlk31 decode_v2FnBody_31
        ⟨hcfg, rfl, rfl, rfl, eq0, 128, zcStk, heq0, ⟨by decide, by decide⟩, rfl, rfl⟩
      apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, encodeEF3_24 sumSh, _, fitsNum_small 9 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecSumSh]
      apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_64]
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn31_MULF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) hlk31 decode_v2FnBody_31
        ⟨hcfg, rfl, rfl, rfl, sumSh, 64, _, hsumSh, ⟨by decide, by decide⟩, rfl, rfl⟩
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, _, _, zcStk, ef3_scale_canon _ _, ef3_scale_canon _ _, rfl, rfl⟩
      apply rt_smallInt 6 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) (fitsNum_small 6 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_48]
      apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, etas, 48, _, zcStk, fitsNum_small 48 (by decide), by omega, EF3.add_canonical _ _, by rw [hdecEta4]; exact heta4, rfl, rfl⟩
      rw [hdecEta4]
      exact runsTo_refl _) (by decide)
  have hB : RunsTo 304
      { ops := v2FnOps_114, ip := 339, codeSep := cs,
        stack := encodeScriptNum s1.c2 :: encodeScriptNum s1.c1 :: encodeScriptNum s1.c0 :: zcStk,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 359, codeSep := cs,
        stack := encodeScriptNum (EF3.add zcPart (EF3.mul (EF3.add s1 (EF3.mul (EF3.add eq0 dotSh) eta5)) (decodeEF3_24 (z.extract 288 312)))).c2 ::
                 encodeScriptNum (EF3.add zcPart (EF3.mul (EF3.add s1 (EF3.mul (EF3.add eq0 dotSh) eta5)) (decodeEF3_24 (z.extract 288 312)))).c1 ::
                 encodeScriptNum (EF3.add zcPart (EF3.mul (EF3.add s1 (EF3.mul (EF3.add eq0 dotSh) eta5)) (decodeEF3_24 (z.extract 288 312)))).c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 8, encodeEF3_24 eq0, _, fitsNum_small 8 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecEq0]
      apply rt_smallInt 13 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 13, encodeEF3_24 dotSh, _, fitsNum_small 13 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecDotSh]
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, eq0, dotSh, _, heq0, hdotSh, rfl, rfl⟩
      apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn25_PICK_OFF72_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) hlk25 decode_v2FnBody_25
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, etas, _, _, fitsNum_small 9 (by decide), EF3.add_canonical _ _, rfl, by omega, by rw [hdecEta5]; exact heta5, rfl, rfl⟩
      rw [hdecEta5]
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, s1, _, zcStk, EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_18]
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl) (fitsNum_small 18 (by decide)) rfl
      apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_288]
      apply rt_smallInt 11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn11_GET_EF_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl) hlk11 decode_v2FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, zcStk, fitsNum_small 288 (by decide), by omega, EF3.add_canonical _ _, hzC 12 (by decide), rfl, rfl⟩
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 37 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 38 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, zcPart, _, frame13, hzcPart, EF3.mul_canonical _ _, rfl, rfl⟩
      exact runsTo_refl _) (by decide)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn114_phase6a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (libraCore : EF3) (hcore : libraCore.canonical)
    (etas aSumZc aEq0 aSumSh aDotSh aDotZc wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let frame13 := etas :: aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
    let libraScaled := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4)))
      (EF3.oneMinus (getZ 5))) (getZ 0)
    let u := EF3.oneMinus (getZ 1)
    let v := EF3.oneMinus (getZ 2)
    let uv := EF3.mul u v
    let d1 := EF3.sub v uv
    RunsTo 675
      { ops := v2FnOps_114, ip := 359, codeSep := cs,
        stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 409, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum libraScaled.c2 :: encodeScriptNum libraScaled.c1 :: encodeScriptNum libraScaled.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk21 := v2FnLookup_of_hasTable htbl v2FnLookup_21
  have hlk15 := v2FnLookup_of_hasTable htbl v2FnLookup_15
  have hlk16 := v2FnLookup_of_hasTable htbl v2FnLookup_16
  have hlk24 := v2FnLookup_of_hasTable htbl v2FnLookup_24
  have hlk37 := v2FnLookup_of_hasTable htbl v2FnLookup_37
  have hlk43 := v2FnLookup_of_hasTable htbl v2FnLookup_43
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  let frame13 := etas :: aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest
  have hz0 : (decodeEF3List z 13).getD 0 EF3.zero = decodeEF3_24 (z.extract 0 24) := decodeEF3List_getD z 13 0 (by decide)
  have hz1 : (decodeEF3List z 13).getD 1 EF3.zero = decodeEF3_24 (z.extract 24 48) := decodeEF3List_getD z 13 1 (by decide)
  have hz2 : (decodeEF3List z 13).getD 2 EF3.zero = decodeEF3_24 (z.extract 48 72) := decodeEF3List_getD z 13 2 (by decide)
  have hz3 : (decodeEF3List z 13).getD 3 EF3.zero = decodeEF3_24 (z.extract 72 96) := decodeEF3List_getD z 13 3 (by decide)
  have hz4 : (decodeEF3List z 13).getD 4 EF3.zero = decodeEF3_24 (z.extract 96 120) := decodeEF3List_getD z 13 4 (by decide)
  have hz5 : (decodeEF3List z 13).getD 5 EF3.zero = decodeEF3_24 (z.extract 120 144) := decodeEF3List_getD z 13 5 (by decide)
  rw [hz0, hz1, hz2, hz3, hz4, hz5]
  let z0 := decodeEF3_24 (z.extract 0 24)
  let z1 := decodeEF3_24 (z.extract 24 48)
  let z2 := decodeEF3_24 (z.extract 48 72)
  let z3 := decodeEF3_24 (z.extract 72 96)
  let z4 := decodeEF3_24 (z.extract 96 120)
  let z5 := decodeEF3_24 (z.extract 120 144)
  let ls := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus z3)) (EF3.oneMinus z4)) (EF3.oneMinus z5)) z0
  let u := EF3.oneMinus z1
  let v := EF3.oneMinus z2
  let uv := EF3.mul u v
  let d1 := EF3.sub v uv
  have hf5 := fitsNum_small 5 (by decide)
  have hf15 := fitsNum_small 15 (by decide)
  have hop := op_c10
  have hA : RunsTo 506
      { ops := v2FnOps_114, ip := 359, codeSep := cs,
        stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 384, codeSep := cs,
        stack := encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) hf15 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_72]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl) hlk21 decode_v2FnBody_21
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 72, libraCore, frame13, fitsNum_small 72 (by decide), by omega, hcore, hzC 3 (by decide), rfl, rfl⟩
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl) hf15 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_96]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) hlk21 decode_v2FnBody_21
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 96, _, frame13, fitsNum_small 96 (by decide), by omega, EF3.mul_canonical _ _, hzC 4 (by decide), rfl, rfl⟩
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) hf15 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_120]
      apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn21_GET_ONE_M_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl) hlk21 decode_v2FnBody_21
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 120, _, frame13, fitsNum_small 120 (by decide), by omega, EF3.mul_canonical _ _, hzC 5 (by decide), rfl, rfl⟩
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl)
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn15_PICK0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) hlk15 decode_v2FnBody_15
        ⟨hcfg, htbl, rfl, rfl, rfl, 15, z, _, frame13, hf15, EF3.mul_canonical _ _, rfl, by omega, hzC 0 (by decide), rfl, rfl⟩
      apply rt_smallInt 15 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) hf15 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_24]
      apply rt_smallInt 16 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn16_GET_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) hlk16 decode_v2FnBody_16
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 24, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn24_ONE_M hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl) hlk24 decode_v2FnBody_24
        ⟨hcfg, htbl, rfl, rfl, rfl, z1, _, hzC 1 (by decide), rfl, rfl⟩
      exact runsTo_refl _) (by decide)
  have hB : RunsTo 169
      { ops := v2FnOps_114, ip := 384, codeSep := cs,
        stack := encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 409, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_18]
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) (fitsNum_small 18 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl) (by decide) (by decide)
      rw [← enc_48]
      apply rt_smallInt 16 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn16_GET_EF hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) hlk16 decode_v2FnBody_16
        ⟨hcfg, htbl, rfl, rfl, rfl, z, 48, _, fitsNum_small 48 (by decide), by omega, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn24_ONE_M hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl) hlk24 decode_v2FnBody_24
        ⟨hcfg, htbl, rfl, rfl, rfl, z2, _, hzC 2 (by decide), rfl, rfl⟩
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl) hf5 rfl
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl) hf5 rfl
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 37 (by decide)]; rfl) hf5 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 38 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn37_MULE_DUP3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 39 (by decide)]; rfl) hlk37 decode_v2FnBody_37
        ⟨hcfg, htbl, rfl, rfl, rfl, v, u, _, ef3_oneMinus_canon _, ef3_oneMinus_canon _, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 40 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn43_ROLL5_3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 41 (by decide)]; rfl) hlk43 decode_v2FnBody_43
        ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 42 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 43 (by decide)]; rfl) hf5 rfl
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 44 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 45 (by decide)]; rfl) hf5 rfl
      apply rt_smallInt 5 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 46 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 47 (by decide)]; rfl) hf5 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 48 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 49 (by decide)]; rfl) hlk8 decode_v2FnBody_8
        ⟨hcfg, rfl, rfl, rfl, v, uv, _, ef3_oneMinus_canon _, EF3.mul_canonical _ _, rfl, rfl⟩
      exact runsTo_refl _) (by decide)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

private theorem fn114_phase6b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (d1 uv u ls witVal : EF3)
    (hd1 : d1.canonical) (huv : uv.canonical) (hu : u.canonical) (hls : ls.canonical) (hwit : witVal.canonical)
    (etas aSumZc aEq0 aSumSh aDotSh aDotZc et bt gm rp r z : ByteArray) (rest alt : List ByteArray) :
    let frame13 := etas :: aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc ::
      encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest
    let laneW := EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
    let res := EF3.add (EF3.mul ls laneW) witVal
    RunsTo 228
      { ops := v2FnOps_114, ip := 409, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 455, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk34 := v2FnLookup_of_hasTable htbl v2FnLookup_34
  have hlk8 := v2FnLookup_of_hasTable htbl v2FnLookup_8
  have hlk1 := v2FnLookup_of_hasTable htbl v2FnLookup_1
  have hlk0 := v2FnLookup_of_hasTable htbl v2FnLookup_0
  have hlk3 := v2FnLookup_of_hasTable htbl v2FnLookup_3
  have hlk58 := v2FnLookup_of_hasTable htbl v2FnLookup_58'
  let frame13 := etas :: aSumZc :: aEq0 :: aSumSh :: aDotSh :: aDotZc ::
    encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest
  let d2 := EF3.sub u uv
  let wD1 := EF3.mul ⟨0, 1, 0⟩ d1
  let w2D2 := EF3.mul ⟨0, 0, 1⟩ d2
  let laneW := EF3.add uv (EF3.add wD1 w2D2)
  let res := EF3.add (EF3.mul ls laneW) witVal
  have hwD1Eq : (⟨(d1.c2 * 7) % P, d1.c0, d1.c1⟩ : EF3) = wD1 := ef3_mul_w_eq d1 hd1
  have hw2D2Eq : (⟨(d2.c1 * 7) % P, (d2.c2 * 7) % P, d2.c0⟩ : EF3) = w2D2 := ef3_mul_w2_eq d2 (EF3.sub_canonical u uv)
  have hdecWit : decodeEF3_24 ((encodeEF3_24 witVal).extract 0 24) = witVal := by
    rw [ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 witVal hwit]
  have hf8 := fitsNum_small 8 (by decide)
  have hop := op_c11
  have hA : RunsTo 67
      { ops := v2FnOps_114, ip := 409, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 434, codeSep := cs,
        stack := encodeScriptNum w2D2.c2 :: encodeScriptNum w2D2.c1 :: encodeScriptNum w2D2.c0 ::
                 encodeScriptNum wD1.c2 :: encodeScriptNum wD1.c1 :: encodeScriptNum wD1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 0 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn34_MUL7_MOD_P hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 1 (by decide)]; rfl) hlk34 decode_v2FnBody_34
        ⟨hcfg, htbl, rfl, rfl, rfl, d1.c2, _, hd1.2.2, rfl, rfl⟩
      apply rt_rot hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 2 (by decide)]; rfl)
      apply rt_rot hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 3 (by decide)]; rfl)
      have hc1 : d1.c1 = wD1.c2 := congrArg EF3.c2 hwD1Eq
      have hc0 : d1.c0 = wD1.c1 := congrArg EF3.c1 hwD1Eq
      have hc2 : (d1.c2 * 7) % P = wD1.c0 := congrArg EF3.c0 hwD1Eq
      rw [hc1, hc0, hc2]
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 4 (by decide)]; rfl)
      apply rt_roll hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 5 (by decide)]; rfl) hf8 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 6 (by decide)]; rfl)
      apply rt_roll hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 7 (by decide)]; rfl) hf8 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 8 (by decide)]; rfl)
      apply rt_roll hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 9 (by decide)]; rfl) hf8 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 10 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 11 (by decide)]; rfl) hf8 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 12 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 13 (by decide)]; rfl) hf8 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 14 (by decide)]; rfl)
      apply rt_pick hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 15 (by decide)]; rfl) hf8 rfl
      apply rt_smallInt 8 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 16 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn8_SUBE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 17 (by decide)]; rfl) hlk8 decode_v2FnBody_8
        ⟨hcfg, rfl, rfl, rfl, u, uv, _, hu, huv, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 18 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn34_MUL7_MOD_P hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 19 (by decide)]; rfl) hlk34 decode_v2FnBody_34
        ⟨hcfg, htbl, rfl, rfl, rfl, d2.c2, _, (EF3.sub_canonical u uv).2.2, rfl, rfl⟩
      apply rt_swap hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 20 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 21 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn34_MUL7_MOD_P hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 22 (by decide)]; rfl) hlk34 decode_v2FnBody_34
        ⟨hcfg, htbl, rfl, rfl, rfl, d2.c1, _, (EF3.sub_canonical u uv).2.1, rfl, rfl⟩
      apply rt_swap hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 23 (by decide)]; rfl)
      apply rt_rot hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 24 (by decide)]; rfl)
      have kd2 : d2.c0 = w2D2.c2 := congrArg EF3.c2 hw2D2Eq
      have kd1 : (d2.c2 * 7) % P = w2D2.c1 := congrArg EF3.c1 hw2D2Eq
      have kd0 : (d2.c1 * 7) % P = w2D2.c0 := congrArg EF3.c0 hw2D2Eq
      rw [kd2, kd1, kd0]
      exact runsTo_refl _) (by decide)
  have hB : RunsTo 161
      { ops := v2FnOps_114, ip := 434, codeSep := cs,
        stack := encodeScriptNum w2D2.c2 :: encodeScriptNum w2D2.c1 :: encodeScriptNum w2D2.c0 ::
                 encodeScriptNum wD1.c2 :: encodeScriptNum wD1.c1 :: encodeScriptNum wD1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum ls.c2 :: encodeScriptNum ls.c1 :: encodeScriptNum ls.c0 :: frame13,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 455, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    exact rt_cast (by
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 25 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 26 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, wD1, w2D2, _, EF3.mul_canonical _ _, EF3.mul_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 27 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 28 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, uv, EF3.add wD1 w2D2, _, huv, EF3.add_canonical _ _, rfl, rfl⟩
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 29 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn0_MULE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 30 (by decide)]; rfl) hlk0 decode_v2FnBody_0
        ⟨hcfg, htbl, rfl, rfl, rfl, ls, laneW, frame13, hls, EF3.add_canonical _ _, rfl, rfl⟩
      apply rt_smallInt 9 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 31 (by decide)]; rfl)
      apply rt_smallInt 3 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 32 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn3_PICK_GET_EF0 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 33 (by decide)]; rfl) hlk3 decode_v2FnBody_3
        ⟨hcfg, htbl, rfl, rfl, rfl, 9, encodeEF3_24 witVal, _, fitsNum_small 9 (by decide), rfl, by rw [encodeEF3_24_size]; decide, rfl, rfl⟩
      rw [hdecWit]
      apply rt_smallInt 1 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 34 (by decide)]; rfl)
      apply rt_invoke cert_v2_fn1_ADDE hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 35 (by decide)]; rfl) hlk1 decode_v2FnBody_1
        ⟨hcfg, rfl, rfl, rfl, EF3.mul ls laneW, witVal, frame13, EF3.mul_canonical _ _, hwit, rfl, rfl⟩
      apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 36 (by decide)]; rfl)
      apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 37 (by decide)]; rfl)
      apply rt_toAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 38 (by decide)]; rfl)
      apply rt_push (.direct 1) (ByteArray.mk #[0x3a]) hcfg hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 39 (by decide)]; rfl) (by decide) (by decide)
      apply rt_invoke cert_v2_fn58_DROP_11 hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 40 (by decide)]; rfl) hlk58 decode_v2FnBody_58
        ⟨rfl, rfl, rfl, etas, aSumZc, aEq0, aSumSh, aDotSh, aDotZc, encodeEF3_24 witVal, et, bt, gm, rp, rfl⟩
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 41 (by decide)]; rfl)
      apply rt_drop hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 42 (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 43 (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 44 (by decide)]; rfl)
      apply rt_fromAlt hact (by rw [v2FnOps_114_size]; omega) (by rw [hop 45 (by decide)]; rfl)
      exact runsTo_refl _) (by decide)
  exact rt_cast_cost (by decide) (runsTo_trans hA hB)

/-! ## Section 4: Master Certification Theorem for `v2FnBody_114` (`EVAL_W0`) -/

private theorem sumSh_canon (eq6 : List EF3) :
    ((List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero).canonical := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
             List.cons_append, List.foldl_cons, List.foldl_nil]
  exact EF3.add_canonical _ _

private theorem dotSh_canon (rSh eq6 : List EF3) :
    ((List.range 7).foldl (fun acc j => EF3.add acc (dotShTerm rSh eq6 j)) EF3.zero).canonical := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
             List.cons_append, List.foldl_cons, List.foldl_nil]
  exact EF3.add_canonical _ _

private theorem dotZc_canon (rZc eq6 : List EF3) :
    ((List.range 7).foldl (fun acc j => EF3.add acc (dotZcTerm rZc eq6 j)) EF3.zero).canonical := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
             List.cons_append, List.foldl_cons, List.foldl_nil]
  exact EF3.add_canonical _ _

private def evalW0FromEq6 (z rZc rSh : List EF3) (eta witVal : EF3) (eq6 : List EF3) : EF3 :=
  let getZ i := z.getD i EF3.zero
  let e j := eq6.getD (63 - j) EF3.zero
  let eq0 := e 0
  let sumZc := EF3.oneMinus
    (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
  let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (e (i + 1))) EF3.zero
  let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (dotShTerm rSh eq6 j)) EF3.zero
  let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (dotZcTerm rZc eq6 j)) EF3.zero
  let eta2 := EF3.sq eta
  let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta
  let eta5 := EF3.mul eta4 eta
  let zcMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2)
    (EF3.mul (EF3.add eq0 dotZc) eta3)
  let shMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4)
    (EF3.mul (EF3.add eq0 dotSh) eta5)
  let libraCore := EF3.add (EF3.mul zcMask (EF3.oneMinus (getZ 12))) (EF3.mul shMask (getZ 12))
  let libraScaled := EF3.mul
    (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4)))
      (EF3.oneMinus (getZ 5)))
    (getZ 0)
  let u := EF3.oneMinus (getZ 1)
  let v := EF3.oneMinus (getZ 2)
  let uv := EF3.mul u v
  let laneW := EF3.add uv
    (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.sub v uv)) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
  EF3.add (EF3.mul libraScaled laneW) witVal

private theorem fn114_phases12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312) (hrSz : r.size = 168) (hrpSz : rp.size = 168)
    (hgmSz : gm.size = 24) (hbtSz : bt.size = 24) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical)
    (hgmC : (decodeEF3_24 gm).canonical) (hbtC : (decodeEF3_24 bt).canonical) (hetC : (decodeEF3_24 et).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
    let cG1 := colwStepEF3 EF3.one gamma (getZ 8); let g1 := EF3.sq gamma
    let cG2 := colwStepEF3 cG1 g1 (getZ 9);        let g2 := EF3.sq g1
    let cG3 := colwStepEF3 cG2 g2 (getZ 10);       let g3 := EF3.sq g2
    let cG4 := colwStepEF3 cG3 g3 (getZ 11);       let g4 := EF3.sq g3
    let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
    let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
    let termA := EF3.mul colWGamma (evalEqListEF3 (decodeEF3List r 7) zRow)
    let cB1 := colwStepEF3 EF3.one beta (getZ 8);  let b1 := EF3.sq beta
    let cB2 := colwStepEF3 cB1 b1 (getZ 9);        let b2 := EF3.sq b1
    let b3 := EF3.sq b2
    let hi4 := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (getZ 12)
    let lo8 := EF3.mul (EF3.mul (colwStepEF3 EF3.one b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
    let colWBeta := EF3.mul cB2 (EF3.add lo8 hi4)
    let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta
    let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
    RunsTo 5742
      { ops := v2FnOps_114, ip := 0, codeSep := cs,
        stack := et :: bt :: gm :: rp :: r :: z :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 140, codeSep := cs,
        stack := encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let getZ := fun i => (decodeEF3List z 13).getD i EF3.zero
  let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
  let cG1 := colwStepEF3 EF3.one gamma (getZ 8); let g1 := EF3.sq gamma
  let cG2 := colwStepEF3 cG1 g1 (getZ 9);        let g2 := EF3.sq g1
  let cG3 := colwStepEF3 cG2 g2 (getZ 10);       let g3 := EF3.sq g2
  let cG4 := colwStepEF3 cG3 g3 (getZ 11);       let g4 := EF3.sq g3
  let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
  let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
  let termA := EF3.mul colWGamma (evalEqListEF3 (decodeEF3List r 7) zRow)
  let cB1 := colwStepEF3 EF3.one beta (getZ 8);  let b1 := EF3.sq beta
  let cB2 := colwStepEF3 cB1 b1 (getZ 9);        let b2 := EF3.sq b1
  let b3 := EF3.sq b2
  let hi4 := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (getZ 12)
  let lo8a := EF3.mul (colwStepEF3 EF3.one b2 (getZ 10)) (EF3.oneMinus (getZ 11))
  let lo8 := EF3.mul lo8a (EF3.oneMinus (getZ 12))
  let colWBeta := EF3.mul cB2 (EF3.add lo8 hi4)
  have h1a := fn114_phase1_p1 tx idx cfg fnOut hcfg htbl cs ctrl hact et bt gm rp r z rest altOut hzSz hgmSz hzC hgmC
  have h1b := fn114_phase1_p2 tx idx cfg fnOut hcfg htbl cs ctrl hact et bt gm rp r z rest altOut
    cG4 g4 (colwStepEF3_canon _ _ _) (EF3.sq_canonical _) hzSz hrSz hzC hrC
  have h2a1 := fn114_phase2a_p1 tx idx cfg fnOut hcfg htbl cs ctrl hact termA et bt gm rp r z rest altOut hzSz hbtSz hzC hbtC
  have h2a2 := fn114_phase2a_p2 tx idx cfg fnOut hcfg htbl cs ctrl hact b3 b2 cB2 termA (EF3.sq_canonical _) et bt gm rp r z rest altOut hzSz hzC
  have h2b1 := fn114_phase2b_p1 tx idx cfg fnOut hcfg htbl cs ctrl hact b2 cB2 termA (EF3.sq_canonical _) et bt gm rp r z rest
    (encodeScriptNum hi4.c0 :: encodeScriptNum hi4.c1 :: encodeScriptNum hi4.c2 :: altOut) hzSz hzC
  have h2b2 := fn114_phase2b_p2 tx idx cfg fnOut hcfg htbl cs ctrl hact lo8a hi4 cB2 termA
    (EF3.mul_canonical _ _) (EF3.mul_canonical _ _) (colwStepEF3_canon _ _ _) et bt gm rp r z rest altOut hzSz hzC
  have h2c := fn114_phase2c tx idx cfg fnOut hcfg htbl cs ctrl hact colWBeta termA
    (EF3.mul_canonical _ _) (EF3.mul_canonical _ _) et bt gm rp r z rest altOut hzSz hrpSz hetSz hzC hrpC hetC
  exact rt_cast_cost (by decide)
    (runsTo_trans (runsTo_trans h1a h1b)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h2a1 h2a2) h2b1) h2b2) h2c))

private theorem fn114_phases3b_to_6b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (ws : List Int) (eq6 : List EF3) (witVal : EF3) (hwit : witVal.canonical)
    (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6)
    (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical)
    (hzSz : z.size = 312) (hrSz : r.size = 168) (hrpSz : rp.size = 168) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetC : (decodeEF3_24 et).canonical) :
    let e j := eq6.getD (63 - j) EF3.zero
    let eq0 := e 0
    let sumZc := EF3.oneMinus
      (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
    let res := evalW0FromEq6 (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
      (decodeEF3_24 et) witVal eq6
    RunsTo 7135
      { ops := v2FnOps_114, ip := 176, codeSep := cs,
        stack := encodeScriptNum 55 :: encodeScriptNum (ws.getD 62 0) ::
                 ((ws.drop 7).map encodeScriptNum ++ encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_114, ip := 455, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let getZ := fun i => (decodeEF3List z 13).getD i EF3.zero
  let eta := decodeEF3_24 et
  let wit := encodeEF3_24 witVal
  let e j := eq6.getD (63 - j) EF3.zero
  let eq0 := e 0
  let sumZc := EF3.oneMinus
    (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
  let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero
  let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (dotShTerm (decodeEF3List rp 7) eq6 j)) EF3.zero
  let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (dotZcTerm (decodeEF3List r 7) eq6 j)) EF3.zero
  let eta2 := EF3.sq eta
  let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta
  let eta5 := EF3.mul eta4 eta
  let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
  let zcMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2)
    (EF3.mul (EF3.add eq0 dotZc) eta3)
  let zcPart := EF3.mul zcMask (EF3.oneMinus (getZ 12))
  let shMask := EF3.add
    (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4)
    (EF3.mul (EF3.add eq0 dotSh) eta5)
  let libraCore := EF3.add zcPart (EF3.mul shMask (getZ 12))
  let libraScaled := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4)))
    (EF3.oneMinus (getZ 5))) (getZ 0)
  let u := EF3.oneMinus (getZ 1)
  let v := EF3.oneMinus (getZ 2)
  let uv := EF3.mul u v
  let d1 := EF3.sub v uv
  have h3b1 := fn114_loop1_sumSh tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6
    (wit :: et :: bt :: gm :: rp :: r :: z :: rest) (encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut) hwsLen hwsBd hwsMap hcanEq
  have h3b2 := fn114_loop2_copy14 tx idx cfg fnOut hcfg cs ctrl hact ws wit et bt gm rp r z rest
    (encodeEF3_24 sumSh :: encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut) hwsLen
  have h3c1 := fn114_loop3_dotSh tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6 wit et bt gm rp r z rest
    (encodeEF3_24 sumSh :: encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut)
    hwsLen hwsBd hwsMap hrpSz hrpC
  have h3c2 := fn114_loop4_dotZc tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6 wit et bt gm rp r z
    (encodeEF3_24 dotSh) (encodeEF3_24 sumSh) (encodeEF3_24 eq0) (encodeEF3_24 sumZc) rest altOut
    hwsLen hwsBd hwsMap hcanEq hrSz hrC
  have h4 := fn114_phase4 tx idx cfg fnOut hcfg htbl cs ctrl hact
    (encodeEF3_24 sumZc) (encodeEF3_24 eq0) (encodeEF3_24 sumSh) (encodeEF3_24 dotSh) (encodeEF3_24 dotZc)
    wit et bt gm rp r z rest altOut hetSz hetC
  have h5a := fn114_phase5a tx idx cfg fnOut hcfg htbl cs ctrl hact sumZc eq0 sumSh dotSh dotZc eta2 eta3 eta4 eta5
    (ef3_oneMinus_canon _) (hcanEq 63) (dotZc_canon _ _) (EF3.sq_canonical _) (EF3.mul_canonical _ _)
    wit et bt gm rp r z rest altOut hzSz hzC
  have h5b := fn114_phase5b tx idx cfg fnOut hcfg htbl cs ctrl hact zcPart sumZc eq0 sumSh dotSh dotZc eta2 eta3 eta4 eta5
    (EF3.mul_canonical _ _) (hcanEq 63) (sumSh_canon _) (dotSh_canon _ _) (EF3.mul_canonical _ _) (EF3.mul_canonical _ _)
    wit et bt gm rp r z rest altOut hzSz hzC
  have h6a := fn114_phase6a tx idx cfg fnOut hcfg htbl cs ctrl hact libraCore (EF3.add_canonical _ _)
    etas (encodeEF3_24 sumZc) (encodeEF3_24 eq0) (encodeEF3_24 sumSh) (encodeEF3_24 dotSh) (encodeEF3_24 dotZc)
    wit et bt gm rp r z rest altOut hzSz hzC
  have h6b := fn114_phase6b tx idx cfg fnOut hcfg htbl cs ctrl hact d1 uv u libraScaled witVal
    (EF3.sub_canonical _ _) (EF3.mul_canonical _ _) (ef3_oneMinus_canon _)
    (EF3.mul_canonical _ _) hwit
    etas (encodeEF3_24 sumZc) (encodeEF3_24 eq0) (encodeEF3_24 sumSh) (encodeEF3_24 dotSh) (encodeEF3_24 dotZc)
    et bt gm rp r z rest altOut
  have h3bc := runsTo_trans (runsTo_trans (runsTo_trans h3b1 h3b2) h3c1) h3c2
  have h456 := runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h4 h5a) h5b) h6a) h6b
  exact rt_cast_cost (by decide) (runsTo_trans h3bc h456)

private theorem evalW0Spec_eq_fromEq6 (z rZc rSh : List EF3) (gamma beta eta : EF3) :
    let getZ i := z.getD i EF3.zero
    let cG1 := colwStepEF3 EF3.one gamma (getZ 8); let g1 := EF3.sq gamma
    let cG2 := colwStepEF3 cG1 g1 (getZ 9);        let g2 := EF3.sq g1
    let cG3 := colwStepEF3 cG2 g2 (getZ 10);       let g3 := EF3.sq g2
    let cG4 := colwStepEF3 cG3 g3 (getZ 11);       let g4 := EF3.sq g3
    let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
    let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
    let termA := EF3.mul colWGamma (evalEqListEF3 rZc zRow)
    let cB1 := colwStepEF3 EF3.one beta (getZ 8);  let b1 := EF3.sq beta
    let cB2 := colwStepEF3 cB1 b1 (getZ 9);        let b2 := EF3.sq b1
    let b3 := EF3.sq b2
    let hi4 := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (getZ 12)
    let lo8 := EF3.mul (EF3.mul (colwStepEF3 EF3.one b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
    let colWBeta := EF3.mul cB2 (EF3.add lo8 hi4)
    let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 rSh zRow)) eta
    let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
    let eq6 := eqTensorEF3 [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
    evalW0FromEq6 z rZc rSh eta witVal eq6 = evalW0Spec z rZc rSh gamma beta eta := rfl

/-- **Certified `v2FnBody_114` (`EVAL_W0`, 570 B, 455 ops, 4 loops, 0 ifs):**
    on canonical inputs `[eta(24B), beta(24B), gamma(24B), rp(168B), r(168B), z(312B)]`,
    evaluates the exact WHIR `M_0 = 13` analytic weight & block-spread Libra mask polynomial
    `evalW0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7) (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)`
    in `F_{p³}` at exact VM cost `18,592`! -/
theorem cert_v2_fn114_EVAL_W0 :
    FnSpec v2FnOps_114 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ cost = 18592 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (z r rp gm bt et : ByteArray) (rest : List ByteArray),
        z.size = 312 ∧ r.size = 168 ∧ rp.size = 168 ∧
        gm.size = 24 ∧ bt.size = 24 ∧ et.size = 24 ∧
        (∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (decodeEF3_24 gm).canonical ∧ (decodeEF3_24 bt).canonical ∧ (decodeEF3_24 et).canonical ∧
        let res := evalW0Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
          (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
        sin = et :: bt :: gm :: rp :: r :: z :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, z, r, rp, gm, bt, et, rest,
     hzSz, hrSz, hrpSz, hgmSz, hbtSz, hetSz, hzC, hrC, hrpC, hgmC, hbtC, hetC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let getZ := fun i => (decodeEF3List z 13).getD i EF3.zero
  let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  have hrsC : ∀ x ∈ rs, x.canonical := by
    intro x hx; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [getZ]
    · rw [decodeEF3List_getD z 13 6 (by decide)]; exact hzC 6 (by decide)
    · rw [decodeEF3List_getD z 13 7 (by decide)]; exact hzC 7 (by decide)
    · rw [decodeEF3List_getD z 13 8 (by decide)]; exact hzC 8 (by decide)
    · rw [decodeEF3List_getD z 13 9 (by decide)]; exact hzC 9 (by decide)
    · rw [decodeEF3List_getD z 13 10 (by decide)]; exact hzC 10 (by decide)
    · rw [decodeEF3List_getD z 13 11 (by decide)]; exact hzC 11 (by decide)
  have ⟨hwsLen, hwsBd, hwsMap⟩ := expandEqSpec_eq6 rs rfl hrsC
  have hcanEq : ∀ i, ((eqTensorEF3 rs).getD i EF3.zero).canonical := eq6_getD_canon rs hrsC
  have h12 := fn114_phases12 tx idx cfg fnOut hcfg htbl cs ctrl hact et bt gm rp r z rest altOut
    hzSz hrSz hrpSz hgmSz hbtSz hetSz hzC hrC hrpC hgmC hbtC hetC
  let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
  let cG1 := colwStepEF3 EF3.one gamma (getZ 8); let g1 := EF3.sq gamma
  let cG2 := colwStepEF3 cG1 g1 (getZ 9);        let g2 := EF3.sq g1
  let cG3 := colwStepEF3 cG2 g2 (getZ 10);       let g3 := EF3.sq g2
  let cG4 := colwStepEF3 cG3 g3 (getZ 11);       let g4 := EF3.sq g3
  let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
  let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
  let termA := EF3.mul colWGamma (evalEqListEF3 (decodeEF3List r 7) zRow)
  let cB1 := colwStepEF3 EF3.one beta (getZ 8);  let b1 := EF3.sq beta
  let cB2 := colwStepEF3 cB1 b1 (getZ 9);        let b2 := EF3.sq b1
  let b3 := EF3.sq b2
  let hi4 := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (getZ 12)
  let lo8 := EF3.mul (EF3.mul (colwStepEF3 EF3.one b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
  let colWBeta := EF3.mul cB2 (EF3.add lo8 hi4)
  let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta
  let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
  have h3a := fn114_phase3a tx idx cfg fnOut hcfg htbl cs ctrl hact (encodeEF3_24 witVal) et bt gm rp r z rest altOut hzSz hzC
  have h3b6b := fn114_phases3b_to_6b tx idx cfg fnOut hcfg htbl cs ctrl hact
    (expandEqSpec rs) (eqTensorEF3 rs) witVal (EF3.mul_canonical _ _)
    et bt gm rp r z rest altOut hwsLen hwsBd hwsMap hcanEq hzSz hrSz hrpSz hetSz hzC hrC hrpC hetC
  rw [v2FnOps_114_size, ← evalW0Spec_eq_fromEq6 (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
        (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans h12 h3a) h3b6b)

end CashVM.WhirD13V2Cert
