import CashVM.MiniVmV2CertEqShift
import CashVM.WhirD13V2CertW0

/-!
# CashVM.MiniVmV2CertW0

Direct zero-`sorry` Lean 4 bytecode certification of shipped `mv2FnBody_81`
(`EVAL_W0`, 906 B, 789 ops, 4 loops, 0 branches) extracted from
`minivm-v2/code/blob1.hex` — WHIR `M_0 = 13, N_NEXT = 11, DEG_ZC = 8` analytic
column/row weight & block-spread Libra mask polynomial evaluation `W_0(z)` over `F_{p³}`.

Advances direct certification from `79 / 83` to **`80 / 83`**!
**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV2Spec

open CashVM CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert CashVM.WhirD13V2Spec

/-- Pure `EF3` mathematical specification of `minivm-v2` WHIR `W_0(z)`
    (`M_0 = 13`, 32 witness columns, `N_NEXT = 11` shifted columns,
    degree-8 zerocheck & degree-2 shift block-spread Libra masks). -/
def evalMinivmW0V2Spec (z rZc rSh : List EF3) (gamma beta eta : EF3) : EF3 :=
  let getZ i := z.getD i EF3.zero
  let getR i := rZc.getD i EF3.zero
  let getRp i := rSh.getD i EF3.zero
  -- 1. Witness column-weight `colWGamma` (32 columns, 5 bits `z_8..z_12`)
  let cG1 := colwStepEF3 EF3.one gamma (getZ 8);    let g1 := EF3.sq gamma
  let cG2 := colwStepEF3 cG1 g1 (getZ 9);           let g2 := EF3.sq g1
  let cG3 := colwStepEF3 cG2 g2 (getZ 10);          let g3 := EF3.sq g2
  let cG4 := colwStepEF3 cG3 g3 (getZ 11);          let g4 := EF3.sq g3
  let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
  let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
  let termA := EF3.mul colWGamma (evalEqListEF3 rZc zRow)
  -- 2. Shift column-weight `colWBeta` (`N_NEXT = 11`: `lo8` + `hi3`) & combined `witVal`
  let cB1 := colwStepEF3 EF3.one beta (getZ 8);     let b1 := EF3.sq beta
  let cB2 := colwStepEF3 cB1 b1 (getZ 9);           let b2 := EF3.sq b1
  let lo8 := EF3.mul (EF3.mul (colwStepEF3 cB2 b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
  let b3 := EF3.sq b2
  let hiCoeff := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))
  let b3z89 := EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)
  let hi3 := EF3.mul hiCoeff (EF3.sub cB2 b3z89)
  let colWBeta := EF3.add hi3 lo8
  let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 rSh zRow)) eta
  let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
  -- 3. 6-variable equality tensor `eq6` on `z[6..12)`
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
  -- 5. Cubic extension basis spread `laneW(z_1, z_2)`
  let u := EF3.oneMinus (getZ 1)
  let v := EF3.oneMinus (getZ 2)
  let uv := EF3.mul u v
  let laneW := EF3.add uv
    (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.sub v uv)) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
  EF3.add (EF3.mul libraScaled laneW) witVal

end CashVM.MiniVmV2Spec

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Section 1: Balanced-Tree Chunked Decode & O(log N) Indexing (`mv2FnBody_81`, 789 ops) -/

private def mv2Fn81_c0 : Array Opcode := #[
  .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14])]
private def mv2Fn81_b0 : List UInt8 := [0x51, 0x00, 0x00, 0x55, 0x79, 0x00, 0x00, 0x8a, 0x5b, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x5d, 0x8a, 0x5b, 0x79, 0x02, 0xd8, 0x00, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x5d, 0x8a, 0x5b, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x5d, 0x8a, 0x5b, 0x79, 0x02, 0x08, 0x01, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x5d, 0x8a, 0x5b, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x01, 0x14]
private def mv2Fn81_c1 : Array Opcode := #[
  .opInvoke, .op2Drop, .opDrop, .opSmallInt 7, .opPick, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5]
private def mv2Fn81_b1 : List UInt8 := [0x8a, 0x6d, 0x75, 0x57, 0x79, 0x59, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x01, 0x27, 0x8a, 0x51, 0x8a, 0x51, 0x00, 0x00, 0x57, 0x79, 0x00, 0x00, 0x8a, 0x5e, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x5d, 0x8a, 0x5e, 0x79, 0x02, 0xd8, 0x00, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x5d, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55]
private def mv2Fn81_c2 : Array Opcode := #[
  .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .op2Drop, .opDrop, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 13, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty]
private def mv2Fn81_b2 : List UInt8 := [0x79, 0x55, 0x79, 0x55, 0x79, 0x01, 0x14, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x01, 0x14, 0x8a, 0x6d, 0x75, 0x01, 0x11, 0x79, 0x02, 0x08, 0x01, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x01, 0x11, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x6b, 0x6b, 0x6b, 0x5d, 0x8a, 0x5e, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5e, 0x79, 0x02, 0x08, 0x01, 0x00]
private def mv2Fn81_c3 : Array Opcode := #[
  .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1]
private def mv2Fn81_b3 : List UInt8 := [0x8a, 0x51, 0x8a, 0x5e, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x5a, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x5d, 0x8a, 0x51, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xd8, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x55, 0x8a, 0x51]
private def mv2Fn81_c4 : Array Opcode := #[
  .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .opInvoke, .opSmallInt 9, .opPick, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke]
private def mv2Fn81_b4 : List UInt8 := [0x8a, 0x6c, 0x6c, 0x6c, 0x52, 0x8a, 0x59, 0x79, 0x5c, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x01, 0x27, 0x8a, 0x51, 0x8a, 0x56, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x58, 0x79, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x53, 0x8a, 0x56, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x01, 0x23, 0x8a]
private def mv2Fn81_c5 : Array Opcode := #[
  .opAdd, .opAdd, .opAdd, .opAdd, .opAdd, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opAdd, .opSmallInt 9, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opBegin, .opDup, .op1Add, .opPick, .opRot, .opAdd, .opSwap, .op1Sub, .opDup, .push (.direct 1) (ByteArray.mk #[0x2a]), .opNumEqual, .opUntil, .opDrop, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 14, .opBegin, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSwap, .op1Sub]
private def mv2Fn81_b5 : List UInt8 := [0x93, 0x93, 0x93, 0x93, 0x93, 0x93, 0x01, 0x39, 0x79, 0x93, 0x59, 0x8a, 0x56, 0x8a, 0x53, 0x8a, 0x6b, 0x01, 0x38, 0x79, 0x59, 0x8a, 0x53, 0x8a, 0x6b, 0x01, 0x37, 0x79, 0x01, 0x37, 0x65, 0x76, 0x8b, 0x79, 0x7b, 0x93, 0x7c, 0x8c, 0x76, 0x01, 0x2a, 0x9c, 0x66, 0x75, 0x59, 0x8a, 0x53, 0x8a, 0x6b, 0x5e, 0x65, 0x01, 0x38, 0x79, 0x7c, 0x8c]
private def mv2Fn81_c6 : Array Opcode := #[
  .opDup, .opNot, .opUntil, .opDrop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 16, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 11, .opInvoke, .opFromAltStack, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick]
private def mv2Fn81_b6 : List UInt8 := [0x76, 0x91, 0x66, 0x75, 0x00, 0x01, 0x4c, 0x79, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x7c, 0x6b, 0x54, 0x8a, 0x60, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x5b, 0x8a, 0x6c, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x59, 0x8a, 0x53, 0x8a, 0x6b, 0x00, 0x01, 0x3f, 0x79]
private def mv2Fn81_c7 : Array Opcode := #[
  .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 16, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4]
private def mv2Fn81_b7 : List UInt8 := [0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x7c, 0x6b, 0x54, 0x8a, 0x60, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5b, 0x8a, 0x54]
private def mv2Fn81_c8 : Array Opcode := #[
  .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11]
private def mv2Fn81_b8 : List UInt8 := [0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5b, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5b]
private def mv2Fn81_c9 : Array Opcode := #[
  .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 11, .opInvoke, .opFromAltStack, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 3, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2]
private def mv2Fn81_b9 : List UInt8 := [0x8a, 0x54, 0x7a, 0x93, 0x5b, 0x8a, 0x6c, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x59, 0x8a, 0x53, 0x7a, 0x75, 0x53, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x56, 0x79, 0x00, 0x00, 0x8a, 0x5d, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x53, 0x8a, 0x6b, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x79, 0x52]
private def mv2Fn81_c10 : Array Opcode := #[
  .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap, .opCat, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 4, .opPick]
private def mv2Fn81_b10 : List UInt8 := [0x79, 0x52, 0x79, 0x53, 0x8a, 0x6b, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x53, 0x8a, 0x6b, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x53, 0x8a, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e, 0x52, 0x79, 0x00, 0x00, 0x8a, 0x02, 0x80, 0x00, 0x01, 0x12, 0x8a, 0x54, 0x79]
private def mv2Fn81_c11 : Array Opcode := #[
  .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 11, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke]
private def mv2Fn81_b11 : List UInt8 := [0x00, 0x00, 0x8a, 0x01, 0x40, 0x01, 0x12, 0x8a, 0x52, 0x8a, 0x53, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x55, 0x79, 0x00, 0x00, 0x8a, 0x5b, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x56, 0x79, 0x01, 0x18, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5f, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x55, 0x79, 0x00, 0x00, 0x8a]
private def mv2Fn81_c12 : Array Opcode := #[
  .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 13, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke]
private def mv2Fn81_b12 : List UInt8 := [0x02, 0x80, 0x00, 0x01, 0x12, 0x8a, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x01, 0x40, 0x01, 0x12, 0x8a, 0x52, 0x8a, 0x56, 0x79, 0x01, 0x30, 0x00, 0x8a, 0x51, 0x8a, 0x58, 0x79, 0x00, 0x00, 0x8a, 0x5d, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x59, 0x79, 0x01, 0x48, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x12, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a]
private def mv2Fn81_c13 : Array Opcode := #[
  .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 5, .opPick]
private def mv2Fn81_b13 : List UInt8 := [0x5f, 0x79, 0x01, 0x48, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x01, 0x60, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x01, 0x78, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x01, 0x18, 0x00, 0x8a, 0x56, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x30, 0x00, 0x8a, 0x56, 0x8a, 0x55, 0x79]
private def mv2Fn81_c14 : Array Opcode := #[
  .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opInvoke, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opRot, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 5, .opInvoke, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
private def mv2Fn81_b14 : List UInt8 := [0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x51, 0x8a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x8a, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7b, 0x7b, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x55, 0x8a, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97]
private def mv2Fn81_c15 : Array Opcode := #[
  .opSwap, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opRot, .opSmallInt 2, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv2Fn81_b15 : List UInt8 := [0x7c, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x7b, 0x52, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x6b, 0x6b, 0x6b, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x6c]
private def mv2Fn81_t0_0 : Array Opcode := mv2Fn81_c0 ++ mv2Fn81_c1
private def mv2Fn81_t0_1 : Array Opcode := mv2Fn81_c2 ++ mv2Fn81_c3
private def mv2Fn81_t0_2 : Array Opcode := mv2Fn81_c4 ++ mv2Fn81_c5
private def mv2Fn81_t0_3 : Array Opcode := mv2Fn81_c6 ++ mv2Fn81_c7
private def mv2Fn81_t0_4 : Array Opcode := mv2Fn81_c8 ++ mv2Fn81_c9
private def mv2Fn81_t0_5 : Array Opcode := mv2Fn81_c10 ++ mv2Fn81_c11
private def mv2Fn81_t0_6 : Array Opcode := mv2Fn81_c12 ++ mv2Fn81_c13
private def mv2Fn81_t0_7 : Array Opcode := mv2Fn81_c14 ++ mv2Fn81_c15
private def mv2Fn81_t1_0 : Array Opcode := mv2Fn81_t0_0 ++ mv2Fn81_t0_1
private def mv2Fn81_t1_1 : Array Opcode := mv2Fn81_t0_2 ++ mv2Fn81_t0_3
private def mv2Fn81_t1_2 : Array Opcode := mv2Fn81_t0_4 ++ mv2Fn81_t0_5
private def mv2Fn81_t1_3 : Array Opcode := mv2Fn81_t0_6 ++ mv2Fn81_t0_7
private def mv2Fn81_t2_0 : Array Opcode := mv2Fn81_t1_0 ++ mv2Fn81_t1_1
private def mv2Fn81_t2_1 : Array Opcode := mv2Fn81_t1_2 ++ mv2Fn81_t1_3
def mv2FnOps_81 : Array Opcode := mv2Fn81_t2_0 ++ mv2Fn81_t2_1

set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_81 : decodeBytecode mv2FnBody_81 = some mv2FnOps_81 := by
  apply decode_of_chunks_eq mv2FnBody_81 mv2FnOps_81
    [mv2Fn81_b0, mv2Fn81_b1, mv2Fn81_b2, mv2Fn81_b3, mv2Fn81_b4, mv2Fn81_b5, mv2Fn81_b6, mv2Fn81_b7, mv2Fn81_b8, mv2Fn81_b9, mv2Fn81_b10, mv2Fn81_b11, mv2Fn81_b12, mv2Fn81_b13, mv2Fn81_b14, mv2Fn81_b15]
    [mv2Fn81_c0, mv2Fn81_c1, mv2Fn81_c2, mv2Fn81_c3, mv2Fn81_c4, mv2Fn81_c5, mv2Fn81_c6, mv2Fn81_c7, mv2Fn81_c8, mv2Fn81_c9, mv2Fn81_c10, mv2Fn81_c11, mv2Fn81_c12, mv2Fn81_c13, mv2Fn81_c14, mv2Fn81_c15]
  · decide
  · simp only [mv2Fn81_t0_0, mv2Fn81_t0_1, mv2Fn81_t0_2, mv2Fn81_t0_3, mv2Fn81_t0_4, mv2Fn81_t0_5, mv2Fn81_t0_6, mv2Fn81_t0_7, mv2Fn81_t1_0, mv2Fn81_t1_1, mv2Fn81_t1_2, mv2Fn81_t1_3, mv2Fn81_t2_0, mv2Fn81_t2_1, mv2FnOps_81, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mv2Fn81_sz_c0 : mv2Fn81_c0.size = 50 := rfl
private theorem mv2Fn81_sz_c1 : mv2Fn81_c1.size = 50 := rfl
private theorem mv2Fn81_sz_c2 : mv2Fn81_c2.size = 50 := rfl
private theorem mv2Fn81_sz_c3 : mv2Fn81_c3.size = 50 := rfl
private theorem mv2Fn81_sz_c4 : mv2Fn81_c4.size = 50 := rfl
private theorem mv2Fn81_sz_c5 : mv2Fn81_c5.size = 50 := rfl
private theorem mv2Fn81_sz_c6 : mv2Fn81_c6.size = 50 := rfl
private theorem mv2Fn81_sz_c7 : mv2Fn81_c7.size = 50 := rfl
private theorem mv2Fn81_sz_c8 : mv2Fn81_c8.size = 50 := rfl
private theorem mv2Fn81_sz_c9 : mv2Fn81_c9.size = 50 := rfl
private theorem mv2Fn81_sz_c10 : mv2Fn81_c10.size = 50 := rfl
private theorem mv2Fn81_sz_c11 : mv2Fn81_c11.size = 50 := rfl
private theorem mv2Fn81_sz_c12 : mv2Fn81_c12.size = 50 := rfl
private theorem mv2Fn81_sz_c13 : mv2Fn81_c13.size = 50 := rfl
private theorem mv2Fn81_sz_c14 : mv2Fn81_c14.size = 50 := rfl
private theorem mv2Fn81_sz_c15 : mv2Fn81_c15.size = 39 := rfl
private theorem mv2Fn81_sz_mv2Fn81_t0_0 : mv2Fn81_t0_0.size = 100 := by simp [mv2Fn81_t0_0, Array.size_append, mv2Fn81_sz_c0, mv2Fn81_sz_c1]
private theorem mv2Fn81_sz_mv2Fn81_t0_1 : mv2Fn81_t0_1.size = 100 := by simp [mv2Fn81_t0_1, Array.size_append, mv2Fn81_sz_c2, mv2Fn81_sz_c3]
private theorem mv2Fn81_sz_mv2Fn81_t0_2 : mv2Fn81_t0_2.size = 100 := by simp [mv2Fn81_t0_2, Array.size_append, mv2Fn81_sz_c4, mv2Fn81_sz_c5]
private theorem mv2Fn81_sz_mv2Fn81_t0_3 : mv2Fn81_t0_3.size = 100 := by simp [mv2Fn81_t0_3, Array.size_append, mv2Fn81_sz_c6, mv2Fn81_sz_c7]
private theorem mv2Fn81_sz_mv2Fn81_t0_4 : mv2Fn81_t0_4.size = 100 := by simp [mv2Fn81_t0_4, Array.size_append, mv2Fn81_sz_c8, mv2Fn81_sz_c9]
private theorem mv2Fn81_sz_mv2Fn81_t0_5 : mv2Fn81_t0_5.size = 100 := by simp [mv2Fn81_t0_5, Array.size_append, mv2Fn81_sz_c10, mv2Fn81_sz_c11]
private theorem mv2Fn81_sz_mv2Fn81_t0_6 : mv2Fn81_t0_6.size = 100 := by simp [mv2Fn81_t0_6, Array.size_append, mv2Fn81_sz_c12, mv2Fn81_sz_c13]
private theorem mv2Fn81_sz_mv2Fn81_t0_7 : mv2Fn81_t0_7.size = 89 := by simp [mv2Fn81_t0_7, Array.size_append, mv2Fn81_sz_c14, mv2Fn81_sz_c15]
private theorem mv2Fn81_sz_mv2Fn81_t1_0 : mv2Fn81_t1_0.size = 200 := by simp [mv2Fn81_t1_0, Array.size_append, mv2Fn81_sz_mv2Fn81_t0_0, mv2Fn81_sz_mv2Fn81_t0_1]
private theorem mv2Fn81_sz_mv2Fn81_t1_1 : mv2Fn81_t1_1.size = 200 := by simp [mv2Fn81_t1_1, Array.size_append, mv2Fn81_sz_mv2Fn81_t0_2, mv2Fn81_sz_mv2Fn81_t0_3]
private theorem mv2Fn81_sz_mv2Fn81_t1_2 : mv2Fn81_t1_2.size = 200 := by simp [mv2Fn81_t1_2, Array.size_append, mv2Fn81_sz_mv2Fn81_t0_4, mv2Fn81_sz_mv2Fn81_t0_5]
private theorem mv2Fn81_sz_mv2Fn81_t1_3 : mv2Fn81_t1_3.size = 189 := by simp [mv2Fn81_t1_3, Array.size_append, mv2Fn81_sz_mv2Fn81_t0_6, mv2Fn81_sz_mv2Fn81_t0_7]
private theorem mv2Fn81_sz_mv2Fn81_t2_0 : mv2Fn81_t2_0.size = 400 := by simp [mv2Fn81_t2_0, Array.size_append, mv2Fn81_sz_mv2Fn81_t1_0, mv2Fn81_sz_mv2Fn81_t1_1]
private theorem mv2Fn81_sz_mv2Fn81_t2_1 : mv2Fn81_t2_1.size = 389 := by simp [mv2Fn81_t2_1, Array.size_append, mv2Fn81_sz_mv2Fn81_t1_2, mv2Fn81_sz_mv2Fn81_t1_3]
private theorem mv2FnOps_81_size : mv2FnOps_81.size = 789 := by simp [mv2FnOps_81, Array.size_append, mv2Fn81_sz_mv2Fn81_t2_0, mv2Fn81_sz_mv2Fn81_t2_1]

private theorem mv2Fn81_op_c0 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c0[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  unfold mv2Fn81_t1_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_0]; omega)]
  unfold mv2Fn81_t0_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c0]; omega)]
private theorem mv2Fn81_op_c1 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[50 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c1[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  unfold mv2Fn81_t1_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_0]; omega)]
  unfold mv2Fn81_t0_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c0]; omega)]
  simp only [mv2Fn81_sz_c0, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c2 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[100 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c2[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  unfold mv2Fn81_t1_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_0, show 100 + i - 100 = i by omega]
  unfold mv2Fn81_t0_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c2]; omega)]
private theorem mv2Fn81_op_c3 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[150 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c3[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  unfold mv2Fn81_t1_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_0, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn81_t0_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c2]; omega)]
  simp only [mv2Fn81_sz_c2, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c4 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[200 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c4[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_0, show 200 + i - 200 = i by omega]
  unfold mv2Fn81_t1_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_2]; omega)]
  unfold mv2Fn81_t0_2
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c4]; omega)]
private theorem mv2Fn81_op_c5 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[250 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c5[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_0, show 250 + i - 200 = 50 + i by omega]
  unfold mv2Fn81_t1_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_2]; omega)]
  unfold mv2Fn81_t0_2
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c4]; omega)]
  simp only [mv2Fn81_sz_c4, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c6 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[300 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c6[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_0, show 300 + i - 200 = 100 + i by omega]
  unfold mv2Fn81_t1_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_2]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_2, show 100 + i - 100 = i by omega]
  unfold mv2Fn81_t0_3
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c6]; omega)]
private theorem mv2Fn81_op_c7 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[350 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c7[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  unfold mv2Fn81_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_0, show 350 + i - 200 = 150 + i by omega]
  unfold mv2Fn81_t1_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_2]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_2, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn81_t0_3
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c6]; omega)]
  simp only [mv2Fn81_sz_c6, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c8 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[400 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c8[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 400 + i - 400 = i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  unfold mv2Fn81_t1_2
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_4]; omega)]
  unfold mv2Fn81_t0_4
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c8]; omega)]
private theorem mv2Fn81_op_c9 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[450 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c9[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 450 + i - 400 = 50 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  unfold mv2Fn81_t1_2
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_4]; omega)]
  unfold mv2Fn81_t0_4
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c8]; omega)]
  simp only [mv2Fn81_sz_c8, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c10 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[500 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c10[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 500 + i - 400 = 100 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  unfold mv2Fn81_t1_2
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_4]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_4, show 100 + i - 100 = i by omega]
  unfold mv2Fn81_t0_5
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c10]; omega)]
private theorem mv2Fn81_op_c11 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[550 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c11[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 550 + i - 400 = 150 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  unfold mv2Fn81_t1_2
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_4]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_4, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn81_t0_5
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c10]; omega)]
  simp only [mv2Fn81_sz_c10, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c12 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[600 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c12[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 600 + i - 400 = 200 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_2, show 200 + i - 200 = i by omega]
  unfold mv2Fn81_t1_3
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_6]; omega)]
  unfold mv2Fn81_t0_6
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c12]; omega)]
private theorem mv2Fn81_op_c13 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[650 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c13[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 650 + i - 400 = 250 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_2, show 250 + i - 200 = 50 + i by omega]
  unfold mv2Fn81_t1_3
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_mv2Fn81_t0_6]; omega)]
  unfold mv2Fn81_t0_6
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c12]; omega)]
  simp only [mv2Fn81_sz_c12, show 50 + i - 50 = i by omega]
private theorem mv2Fn81_op_c14 (i : Nat) (hi : i < 50) :
    mv2FnOps_81[700 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c14[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 700 + i - 400 = 300 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_2, show 300 + i - 200 = 100 + i by omega]
  unfold mv2Fn81_t1_3
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_6]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_6, show 100 + i - 100 = i by omega]
  unfold mv2Fn81_t0_7
  rw [Array.getElem_append_left (by rw [mv2Fn81_sz_c14]; omega)]
private theorem mv2Fn81_op_c15 (i : Nat) (hi : i < 39) :
    mv2FnOps_81[750 + i]'(by rw [mv2FnOps_81_size]; omega) = mv2Fn81_c15[i]'hi := by
  unfold mv2FnOps_81
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t2_0]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t2_0, show 750 + i - 400 = 350 + i by omega]
  unfold mv2Fn81_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t1_2]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t1_2, show 350 + i - 200 = 150 + i by omega]
  unfold mv2Fn81_t1_3
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_mv2Fn81_t0_6]; omega)]
  simp only [mv2Fn81_sz_mv2Fn81_t0_6, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn81_t0_7
  rw [Array.getElem_append_right (by rw [mv2Fn81_sz_c14]; omega)]
  simp only [mv2Fn81_sz_c14, show 50 + i - 50 = i by omega]


/-! ## Section 2: Compact Helpers & Algebraic Lemmas -/

private theorem w0_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_42 : ByteArray.mk #[0x2a] = encodeScriptNum (Int.ofNat 42) :=
  (encodeScriptNum_of_pos_bytes 42 [0x2a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_55 : ByteArray.mk #[0x37] = encodeScriptNum (Int.ofNat 55) :=
  (encodeScriptNum_of_pos_bytes 55 [0x37] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_56 : ByteArray.mk #[0x38] = encodeScriptNum (Int.ofNat 56) :=
  (encodeScriptNum_of_pos_bytes 56 [0x38] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_57 : ByteArray.mk #[0x39] = encodeScriptNum (Int.ofNat 57) :=
  (encodeScriptNum_of_pos_bytes 57 [0x39] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_63 : ByteArray.mk #[0x3f] = encodeScriptNum (Int.ofNat 63) :=
  (encodeScriptNum_of_pos_bytes 63 [0x3f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_76 : ByteArray.mk #[0x4c] = encodeScriptNum (Int.ofNat 76) :=
  (encodeScriptNum_of_pos_bytes 76 [0x4c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_240 : ByteArray.mk #[0xf0, 0x00] = encodeScriptNum (Int.ofNat 240) :=
  (encodeScriptNum_of_pos_bytes 240 [0xf0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_128 : ByteArray.mk #[0x80, 0x00] = encodeScriptNum (Int.ofNat 128) :=
  (encodeScriptNum_of_pos_bytes 128 [0x80] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem w0_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem w0_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem w0_ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem w0_evalEq_canon (as bs : List EF3) : (evalEqListEF3 as bs).canonical := by
  cases as with
  | nil => exact w0_ef3_one_canon
  | cons a atail =>
    cases bs with
    | nil => exact w0_ef3_one_canon
    | cons b btail =>
      unfold evalEqListEF3
      have hgen : ∀ (ps : List (EF3 × EF3)) (acc : EF3), acc.canonical →
          (ps.foldl (fun x p => EF3.mul x (EF3.eqFactor p.1 p.2)) acc).canonical := by
        intro ps; induction ps with
        | nil => intro acc h; exact h
        | cons p tl ih => intro acc _; exact ih _ (mv2_ef3_mul_canon _ _)
      exact hgen _ _ (mv2_ef3_add_canon _ _)

private theorem w0_ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  cases a; dsimp only [EF3.add, EF3.zero, fAdd, EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.zero_add, Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2,
             Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem w0_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [Int.add_comm]

private theorem w0_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  cases a; cases b; cases c; unfold EF3.add fAdd
  congr 1 <;> simp only [Int.add_emod_emod, Int.emod_add_emod, Int.add_assoc]

private theorem w0_foldl_ef3_add_rev {α : Type} (f : α → EF3) (hf : ∀ x, (f x).canonical) :
    ∀ (xs : List α), xs.reverse.foldl (fun a x => EF3.add a (f x)) EF3.zero =
      xs.foldl (fun a x => EF3.add a (f x)) EF3.zero := by
  have hshift : ∀ (l : List α) (acc : EF3), acc.canonical →
      l.foldl (fun a x => EF3.add a (f x)) acc = EF3.add acc (l.foldl (fun a x => EF3.add a (f x)) EF3.zero) := by
    intro l; induction l with
    | nil => intro acc ha; simp only [List.foldl_nil]; rw [w0_ef3_add_comm, w0_ef3_zero_add _ ha]
    | cons x xs ih =>
      intro acc ha; simp only [List.foldl_cons]
      rw [ih _ (mv2_ef3_add_canon _ _), ih _ (mv2_ef3_add_canon _ _), w0_ef3_zero_add _ (hf x), w0_ef3_add_assoc]
  intro xs; induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, w0_ef3_zero_add _ (hf x), hshift xs (f x) (hf x), w0_ef3_add_comm]

private theorem w0_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (h1 : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (h2 : fnLookup miniVmV2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [h1]; exact mv2FnLookup_of_hasTable htbl h2

private theorem w0_enc_small : ∀ (n : Nat), 1 ≤ n → n ≤ 16 →
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n]
  | 1, _, _ => encodeScriptNum_of_pos_bytes 1 [0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2, _, _ => encodeScriptNum_of_pos_bytes 2 [0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 3, _, _ => encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 4, _, _ => encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 5, _, _ => encodeScriptNum_of_pos_bytes 5 [0x05] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 6, _, _ => encodeScriptNum_of_pos_bytes 6 [0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 7, _, _ => encodeScriptNum_of_pos_bytes 7 [0x07] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 8, _, _ => encodeScriptNum_of_pos_bytes 8 [0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 9, _, _ => encodeScriptNum_of_pos_bytes 9 [0x09] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 10, _, _ => encodeScriptNum_of_pos_bytes 10 [0x0a] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 11, _, _ => encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 12, _, _ => encodeScriptNum_of_pos_bytes 12 [0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 13, _, _ => encodeScriptNum_of_pos_bytes 13 [0x0d] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 14, _, _ => encodeScriptNum_of_pos_bytes 14 [0x0e] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 15, _, _ => encodeScriptNum_of_pos_bytes 15 [0x0f] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 16, _, _ => encodeScriptNum_of_pos_bytes 16 [0x10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  | 0, h1, _ => by omega
  | _ + 17, _, h2 => by omega

private theorem w0_getZ (z : ByteArray) (i : Nat) (_hzSz : z.size = 312) (hi : i < 13 := by decide) :
    decodeEF3_24 (z.extract (24 * i) (24 * i + 24)) = (decodeEF3List z 13).getD i EF3.zero := by
  rw [show 24 * i + 24 = 24 * (i + 1) by omega]
  have hgen : ∀ n, i < n → (decodeEF3List z n).getD i EF3.zero = decodeEF3_24 (z.extract (24 * i) (24 * (i + 1))) := by
    intro n; induction n with
    | zero => omega
    | succ m ih =>
      intro him
      simp only [decodeEF3List, List.getD_eq_getElem?_getD]
      by_cases hlt : i < m
      · rw [List.getElem?_append_left (by rw [mv2_decodeEF3List_length]; exact hlt)]
        exact ih hlt
      · have heq : i = m := by omega
        subst heq
        rw [List.getElem?_append_right (by rw [mv2_decodeEF3List_length]; exact Nat.le_refl _),
            mv2_decodeEF3List_length, Nat.sub_self]; rfl
  exact (hgen 13 hi).symm

private theorem w0_decodeEF3List_getD (bs : ByteArray) (n i : Nat) (hi : i < n) :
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

private theorem w0_ba_extract_full (bs : ByteArray) (n : Nat) (h : bs.size = n) :
    bs.extract 0 n = bs := by
  apply ba_ext
  rw [ba_data_extract bs 0 n (by omega)]
  apply Array.ext
  · simp [Array.size_extract]; change min n bs.size = bs.size; omega
  · intro k hk1 hk2
    rw [Array.getElem_extract]; simp only [Nat.zero_add]

private theorem w0_unpack17_canon (w : Int) : (unpack17 w).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem w0_packedBound_zero : PackedBound 1 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

private theorem w0_unpack17_zero : unpack17 0 = EF3.zero := by
  have h := unpack17_of_packed (x0 := 0) (x1 := 0) (x2 := 0) (by decide) (by decide) (by decide)
  simpa [EF3.zero] using h

private theorem w0_pGoldilocksBytes_eq : pGoldilocksBytes = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes PNat [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem w0_fitsNum_P : FitsNum P :=
  fitsNum_of_nonneg_lt (bound := P + 1) (by decide) (by decide) (by decide)

private theorem w0_int_sub {a b : Nat} (h : b ≤ a) : (↑(a - b) : Int) = ↑a - ↑b := by
  have := Int.ofNat_sub h; simpa only [Int.ofNat_eq_coe] using this

private theorem w0_pack_sub_add (a0 a1 a2 b0 b1 b2 : Nat)
    (h0 : b0 ≤ a0 + PNat) (h1 : b1 ≤ a1 + PNat) (h2 : b2 ≤ a2 + PNat) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) -
    pack17 ⟨Int.ofNat b0, Int.ofNat b1, Int.ofNat b2⟩ + P_PACKED =
    Int.ofNat ((a0 + PNat - b0) + 256 ^ 17 * ((a1 + PNat - b1) + 256 ^ 17 * (a2 + PNat - b2))) := by
  have hP : (P : Int) = Int.ofNat PNat := rfl
  have h136 : B136 = Int.ofNat (256 ^ 17) := by decide
  have h272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by decide
  unfold pack17 P_PACKED; rw [h136, h272, hP]
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]
  rw [w0_int_sub h0, w0_int_sub h1, w0_int_sub h2]
  simp only [Int.natCast_add, Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc]
  rw [Int.mul_comm (↑b1 : Int), Int.mul_comm (↑PNat : Int),
      Int.mul_comm (↑b2 : Int), Int.mul_comm (↑PNat : Int) (_ * _)]
  simp only [Int.mul_assoc]
  omega

private theorem w0_pack_sub_add_ef (a0 a1 a2 : Nat) (b : EF3) (hb : b.canonical) :
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) - pack17 b + P_PACKED =
    Int.ofNat ((a0 + PNat - b.c0.toNat) + 256 ^ 17 * ((a1 + PNat - b.c1.toNat) + 256 ^ 17 * (a2 + PNat - b.c2.toNat))) := by
  have h0 := fpCanon_toNat_lt hb.1; have h1 := fpCanon_toNat_lt hb.2.1; have h2 := fpCanon_toNat_lt hb.2.2
  have he : b = ⟨Int.ofNat b.c0.toNat, Int.ofNat b.c1.toNat, Int.ofNat b.c2.toNat⟩ := by
    cases b; dsimp only at hb ⊢
    rw [ofNat_toNat_eq hb.1.1, ofNat_toNat_eq hb.2.1.1, ofNat_toNat_eq hb.2.2.1]
  have hmain := w0_pack_sub_add a0 a1 a2 b.c0.toNat b.c1.toNat b.c2.toNat (by omega) (by omega) (by omega)
  rwa [← he] at hmain

private theorem w0_cat_sz (a b : ByteArray) (h : a.size + b.size ≤ 10000) : (a ++ b).data.size ≤ 10000 := by
  change (a ++ b).size ≤ 10000; rw [mv2_ba_size_append]; exact h

private theorem w0_packedBound_add_unp {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hM : M1 + M2 ≤ 128 * 256 ^ 16) :
    PackedBound (M1 + M2) (u + v) ∧ unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hsum : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) +
              Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
              Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]; omega
  refine ⟨⟨x0 + y0, x1 + y1, x2 + y2, by omega, by omega, by omega, hsum⟩, ?_⟩
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd
  congr 1 <;> simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.add_emod_emod, Int.emod_add_emod]

private theorem w0_concat7 (bs : ByteArray) (hsz : bs.size = 168) :
    bs = concatBytes [bs.extract 0 24, bs.extract 24 48, bs.extract 48 72, bs.extract 72 96,
                      bs.extract 96 120, bs.extract 120 144, bs.extract 144 168] := by
  have he : ∀ (a b c : Nat), a ≤ b → b ≤ c → c ≤ bs.size →
      bs.extract a b ++ bs.extract b c = bs.extract a c := fun a b c h1 h2 h3 => by
    apply ba_ext
    rw [ba_data_append, ba_data_extract bs a b h1, ba_data_extract bs b c h2, ba_data_extract bs a c (by omega)]
    apply Array.ext
    · simp only [Array.size_append, Array.size_extract]; change min b bs.size - a + (min c bs.size - b) = min c bs.size - a; omega
    · intro k hk1 hk2
      have hszb : (bs.data.extract a b).size = b - a := by
        rw [Array.size_extract]; change min b bs.size - a = b - a; omega
      by_cases hlt : k < (bs.data.extract a b).size
      · rw [Array.getElem_append_left hlt, Array.getElem_extract, Array.getElem_extract]
      · rw [Array.getElem_append_right (by omega), Array.getElem_extract, Array.getElem_extract]
        congr 1; omega
  have hemp : ∀ x : ByteArray, x ++ ByteArray.empty = x := fun x => by
    apply ba_ext; rw [ba_data_append]; exact Array.append_empty
  simp only [concatBytes, hemp]
  rw [he 120 144 168 (by decide) (by decide) (by omega),
      he 96 120 168 (by decide) (by decide) (by omega),
      he 72 96 168 (by decide) (by decide) (by omega),
      he 48 72 168 (by decide) (by decide) (by omega),
      he 24 48 168 (by decide) (by decide) (by omega),
      he 0 24 168 (by decide) (by decide) (by omega)]
  exact (w0_ba_extract_full bs 168 hsz).symm

private theorem w0_inline_mulW {ops ip cs a rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 7)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opMul)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 9) pGoldilocksBytes)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opMod)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opRot)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opRot)
    (ha : a.canonical)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 6, codeSep := cs,
        stack := encodeScriptNum (EF3.mul ⟨0, 1, 0⟩ a).c2 ::
                 encodeScriptNum (EF3.mul ⟨0, 1, 0⟩ a).c1 ::
                 encodeScriptNum (EF3.mul ⟨0, 1, 0⟩ a).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (6 + c)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hmul : a.c2 * 7 = 7 * a.c2 := Int.mul_comm _ _
  have hfc2 : FitsNum a.c2 := fitsNum_canon ha.2.2
  have hf7 : FitsNum (Int.ofNat 7) := fitsNum_small 7 (by decide)
  have hfprod : FitsNum (a.c2 * Int.ofNat 7) :=
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg ha.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
  have htmod : Int.tmod (a.c2 * Int.ofNat 7) P = (7 * a.c2) % P := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.2.1 (by decide)), Int.mul_comm]; rfl
  have hfeq : EF3.mul ⟨0, 1, 0⟩ a = ⟨(7 * a.c2) % P, a.c0, a.c1⟩ := by
    unfold EF3.mul
    have h0' : (0 * a.c0 + 7 * (1 * a.c2 + 0 * a.c1)) % P = (7 * a.c2) % P := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
    have h1' : (0 * a.c1 + 1 * a.c0 + 7 * (0 * a.c2)) % P = a.c0 := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero, Int.mul_zero]
      exact Int.emod_eq_of_lt ha.1.1 ha.1.2
    have h2' : (0 * a.c2 + 1 * a.c1 + 0 * a.c0) % P = a.c1 := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
      exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
    rw [h0', h1', h2']
  have hfmod : FitsNum (Int.tmod (a.c2 * Int.ofNat 7) P) := by
    rw [htmod]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + c)))))) (by omega)
  apply rt_smallInt 7 hact h0 hop0
  apply rt_mul hcfg hact h1 hop1 hfc2 hf7 hfprod
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h2 hop2 (by decide) (by decide)
  rw [w0_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h3 hop3 hfprod w0_fitsNum_P pGoldilocks_ne_zero hfmod
  rw [htmod]
  apply rt_rot hact h4 hop4
  apply rt_rot hact h5 hop5
  rw [hfeq] at hnext
  exact hnext

private theorem w0_inline_mulW2 {ops ip cs a rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 7)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opMul)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 9) pGoldilocksBytes)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opMod)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opSwap)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opSmallInt 7)
    (h6 : ip + 6 < ops.size) (hop6 : ops[ip + 6]'h6 = .opMul)
    (h7 : ip + 7 < ops.size) (hop7 : ops[ip + 7]'h7 = .push (.direct 9) pGoldilocksBytes)
    (h8 : ip + 8 < ops.size) (hop8 : ops[ip + 8]'h8 = .opMod)
    (h9 : ip + 9 < ops.size) (hop9 : ops[ip + 9]'h9 = .opSwap)
    (h10 : ip + 10 < ops.size) (hop10 : ops[ip + 10]'h10 = .opRot)
    (ha : a.canonical)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 11, codeSep := cs,
        stack := encodeScriptNum (EF3.mul ⟨0, 0, 1⟩ a).c2 ::
                 encodeScriptNum (EF3.mul ⟨0, 0, 1⟩ a).c1 ::
                 encodeScriptNum (EF3.mul ⟨0, 0, 1⟩ a).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (11 + c)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hfc2 : FitsNum a.c2 := fitsNum_canon ha.2.2
  have hfc1 : FitsNum a.c1 := fitsNum_canon ha.2.1
  have hf7 : FitsNum (Int.ofNat 7) := fitsNum_small 7 (by decide)
  have hfprod2 : FitsNum (a.c2 * Int.ofNat 7) :=
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg ha.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.2.2 (by decide)) (by decide)
  have hfprod1 : FitsNum (a.c1 * Int.ofNat 7) :=
    fitsNum_of_nonneg_lt (bound := P * 7) (Int.mul_nonneg ha.2.1.1 (by decide))
      (Int.mul_lt_mul_of_pos_right ha.2.1.2 (by decide)) (by decide)
  have htmod2 : Int.tmod (a.c2 * Int.ofNat 7) P = (7 * a.c2) % P := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.2.1 (by decide)), Int.mul_comm]; rfl
  have htmod1 : Int.tmod (a.c1 * Int.ofNat 7) P = (7 * a.c1) % P := by
    rw [Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.2.1.1 (by decide)), Int.mul_comm]; rfl
  have hfeq : EF3.mul ⟨0, 0, 1⟩ a = ⟨(7 * a.c1) % P, (7 * a.c2) % P, a.c0⟩ := by
    unfold EF3.mul
    have h0' : (0 * a.c0 + 7 * (0 * a.c2 + 1 * a.c1)) % P = (7 * a.c1) % P := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
    have h1' : (0 * a.c1 + 0 * a.c0 + 7 * (1 * a.c2)) % P = (7 * a.c2) % P := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
    have h2' : (0 * a.c2 + 0 * a.c1 + 1 * a.c0) % P = a.c0 := by
      simp only [Int.zero_mul, Int.one_mul, Int.zero_add]
      exact Int.emod_eq_of_lt ha.1.1 ha.1.2
    rw [h0', h1', h2']
  have hfmod2 : FitsNum (Int.tmod (a.c2 * Int.ofNat 7) P) := by
    rw [htmod2]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hfmod1 : FitsNum (Int.tmod (a.c1 * Int.ofNat 7) P) := by
    rw [htmod1]; exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + c))))))))))) (by omega)
  apply rt_smallInt 7 hact h0 hop0
  apply rt_mul hcfg hact h1 hop1 hfc2 hf7 hfprod2
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h2 hop2 (by decide) (by decide)
  rw [w0_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h3 hop3 hfprod2 w0_fitsNum_P pGoldilocks_ne_zero hfmod2
  rw [htmod2]
  apply rt_swap hact h4 hop4
  apply rt_smallInt 7 hact h5 hop5
  apply rt_mul hcfg hact h6 hop6 hfc1 hf7 hfprod1
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h7 hop7 (by decide) (by decide)
  rw [w0_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h8 hop8 hfprod1 w0_fitsNum_P pGoldilocks_ne_zero hfmod1
  rw [htmod1]
  apply rt_swap hact h9 hop9
  apply rt_rot hact h10 hop10
  rw [hfeq] at hnext
  exact hnext

private theorem w0_expandEqSpec_eq6 (rs : List EF3) (hlen : rs.length = 6)
    (hcan : ∀ r ∈ rs, r.canonical) :
    (expandEqSpec rs).length = 64 ∧
    (∀ w ∈ expandEqSpec rs, PackedBound (7 * PNat) w) ∧
    (expandEqSpec rs).map unpack17 = eqTensorEF3 rs := by
  have ⟨hl, hb⟩ := mv2_expandEqSpec_props rs (by omega) hcan
  rw [hlen] at hl hb
  refine ⟨hl, hb, ?_⟩
  have hstep : ∀ (r : EF3) (hr : r.canonical) (M : Nat) (hM : M ≤ 42 * PNat) (ws acc : List Int),
      (∀ w ∈ ws, PackedBound M w) → (∀ w ∈ acc, PackedBound (M + PNat) w) →
      (expandEqStep r ws acc).map unpack17 =
        acc.reverse.map unpack17 ++ eqTensorStepEF3 r (ws.map unpack17) := by
    intro r hr M hM ws
    induction ws with
    | nil => intro acc _ _; simp [expandEqStep, eqTensorStepEF3]
    | cons w tl ih =>
      intro acc hws hacc
      have hwB := hws w (List.Mem.head _)
      have hprodC := mv2_ef3_mul_canon r (unpack17 w)
      have hprodB : PackedBound PNat (pack17 (EF3.mul r (unpack17 w))) := pack17_packedBound _ hprodC
      have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
        have hlt42 : 42 * PNat < 256 ^ 17 := by decide
        have hlt1 : PNat < 256 ^ 17 := by decide
        have hb0 := hprodC.1; have hb1 := hprodC.2.1; have hb2 := hprodC.2.2
        have hp0 : (EF3.mul r (unpack17 w)).c0.toNat < PNat := fpCanon_toNat_lt hb0
        have hp1 : (EF3.mul r (unpack17 w)).c1.toNat < PNat := fpCanon_toNat_lt hb1
        have hp2 : (EF3.mul r (unpack17 w)).c2.toNat < PNat := fpCanon_toNat_lt hb2
        refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat,
                a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat,
                a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat,
                by omega, by omega, by omega, ?_⟩
        have h := w0_pack_sub_add_ef a0 a1 a2 _ hprodC; rwa [← hwe] at h
      have hacc' : ∀ u ∈ (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: acc,
          PackedBound (M + PNat) u := by
        intro u hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hrest
        · exact hcompB
        · exact packedBound_mono (by omega) hprodB
        · exact hacc u hrest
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
        have hltM : M < 256 ^ 17 := by omega
        have hb0 := hprodC.1; have hb1 := hprodC.2.1; have hb2 := hprodC.2.2
        have hp0 : (EF3.mul r (unpack17 w)).c0.toNat < PNat := fpCanon_toNat_lt hb0
        have hp1 : (EF3.mul r (unpack17 w)).c1.toNat < PNat := fpCanon_toNat_lt hb1
        have hp2 : (EF3.mul r (unpack17 w)).c2.toNat < PNat := fpCanon_toNat_lt hb2
        have huw : unpack17 w = ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ := by
          rw [hwe]; exact unpack17_of_packed (by omega) (by omega) (by omega)
        have hce : w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED =
            Int.ofNat ((a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat) +
              256 ^ 17 * ((a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat) +
                256 ^ 17 * (a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat))) := by
          have h := w0_pack_sub_add_ef a0 a1 a2 _ hprodC; rwa [← hwe] at h
        have hsub : ∀ (a : Nat) (b : Int), FpCanon b →
            Int.ofNat (a + PNat - b.toNat) % P = (Int.ofNat a % P - b + P) % P := fun a b hb => by
          have hbt := fpCanon_toNat_lt hb; have hbe := ofNat_toNat_eq hb.1
          have hP : (P : Int) = Int.ofNat PNat := rfl
          have heq : Int.ofNat (a + PNat - b.toNat) = Int.ofNat a - b + P := by
            simp only [Int.ofNat_eq_coe] at hbe hP ⊢
            rw [w0_int_sub (by omega), Int.natCast_add]; omega
          rw [heq]; simp only [Int.add_emod, Int.sub_emod, Int.emod_emod]
        have h0 := hsub a0 _ hb0; have h1 := hsub a1 _ hb1; have h2 := hsub a2 _ hb2
        rw [hce, unpack17_of_packed (by omega) (by omega) (by omega)]
        unfold EF3.sub fSub
        rw [h0, h1, h2, huw]
  have hrounds : ∀ (l : List EF3) (M : Nat) (ws : List Int),
      (∀ r ∈ l, r.canonical) → M + l.length * PNat ≤ 42 * PNat → (∀ w ∈ ws, PackedBound M w) →
      (expandEqRounds l ws).map unpack17 = eqTensorRoundsEF3 l (ws.map unpack17) := by
    intro l; induction l with
    | nil => intro _ _ _ _ _; rfl
    | cons r tl ih =>
      intro M ws hl hM hws
      have hr := hl r (List.Mem.head _)
      simp only [expandEqRounds, eqTensorRoundsEF3]
      have hMle : M ≤ 42 * PNat := by omega
      have hst := hstep r hr M hMle ws [] hws (fun _ h => by cases h)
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
            have hprodB : PackedBound PNat (pack17 (EF3.mul r (unpack17 w))) := pack17_packedBound _ hprodC
            have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) := by
              obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hwB
              have hp0 := fpCanon_toNat_lt hprodC.1; have hp1 := fpCanon_toNat_lt hprodC.2.1; have hp2 := fpCanon_toNat_lt hprodC.2.2
              refine ⟨a0 + PNat - (EF3.mul r (unpack17 w)).c0.toNat,
                      a1 + PNat - (EF3.mul r (unpack17 w)).c1.toNat,
                      a2 + PNat - (EF3.mul r (unpack17 w)).c2.toNat, by omega, by omega, by omega, ?_⟩
              have h := w0_pack_sub_add_ef a0 a1 a2 _ hprodC; rwa [← hwe] at h
            apply ihx _ (fun u hu => hxs u (List.Mem.tail _ hu))
            intro u hu; simp only [List.mem_cons] at hu
            rcases hu with rfl | rfl | hrest
            · exact hcompB
            · exact packedBound_mono (by omega) hprodB
            · exact hacc u hrest
        exact hgen ws [] hws (fun _ h => by cases h)
      have hMnext : M + PNat + tl.length * PNat ≤ 42 * PNat := by
        simp only [List.length_cons] at hM
        rw [Nat.add_mul, Nat.one_mul] at hM; omega
      rw [ih (M + PNat) _ (fun u hu => hl u (List.Mem.tail _ hu)) hMnext hws', hst]
  cases hrev : rs.reverse with
  | nil => have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at h0; omega
  | cons rLast rPrev =>
    have hLastC : rLast.canonical := hcan rLast (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
    have hPrevC : ∀ r ∈ rPrev, r.canonical := fun r hr =>
      hcan r (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.tail _ hr))
    have hPrevLen : rPrev.length = 5 := by
      have h0 := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons] at h0; omega
    unfold expandEqSpec eqTensorEF3; rw [hrev]
    have heqLast : P_PACKED + 1 - pack17 rLast =
        Int.ofNat ((1 + PNat - rLast.c0.toNat) + 256 ^ 17 * ((0 + PNat - rLast.c1.toNat) + 256 ^ 17 * (0 + PNat - rLast.c2.toNat))) := by
      have h1 := w0_pack_sub_add_ef 1 0 0 rLast hLastC
      have hlhs : Int.ofNat (1 + 256 ^ 17 * (0 + 256 ^ 17 * 0)) - pack17 rLast + P_PACKED = P_PACKED + 1 - pack17 rLast := by
        change (1 : Int) - pack17 rLast + P_PACKED = P_PACKED + 1 - pack17 rLast; omega
      rw [← hlhs]; exact h1
    have hv0B : PackedBound (2 * PNat) (P_PACKED + 1 - pack17 rLast) := by
      have h0 := fpCanon_toNat_lt hLastC.1; have h1 := fpCanon_toNat_lt hLastC.2.1; have h2 := fpCanon_toNat_lt hLastC.2.2
      have hPpos : 1 < PNat := by decide
      refine ⟨1 + PNat - rLast.c0.toNat, 0 + PNat - rLast.c1.toNat, 0 + PNat - rLast.c2.toNat, by omega, by omega, by omega, heqLast⟩
    have hinitB : ∀ w ∈ [pack17 rLast, P_PACKED + 1 - pack17 rLast], PackedBound (2 * PNat) w := by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact packedBound_mono (by omega) (pack17_packedBound _ hLastC)
      · exact hv0B
    rw [hrounds rPrev (2 * PNat) _ hPrevC (by rw [hPrevLen]; omega) hinitB]
    congr 1; simp only [List.map_cons, List.map_nil]
    congr 1
    · exact unpack17_pack17 _ hLastC
    · congr 1
      have h0 := fpCanon_toNat_lt hLastC.1; have h1 := fpCanon_toNat_lt hLastC.2.1; have h2 := fpCanon_toNat_lt hLastC.2.2
      have h2p : 2 * PNat < 256 ^ 17 := by decide
      rw [heqLast, unpack17_of_packed (by omega) (by omega) (by omega)]
      unfold EF3.sub EF3.one fSub
      have he0 := ofNat_toNat_eq hLastC.1.1; have he1 := ofNat_toNat_eq hLastC.2.1.1; have he2 := ofNat_toNat_eq hLastC.2.2.1
      have hP : (P : Int) = Int.ofNat PNat := rfl
      have g0 : Int.ofNat (1 + PNat - rLast.c0.toNat) = 1 - rLast.c0 + P := by simp only [Int.ofNat_eq_coe] at he0 hP ⊢; rw [w0_int_sub (by omega), Int.natCast_add]; omega
      have g1 : Int.ofNat (0 + PNat - rLast.c1.toNat) = 0 - rLast.c1 + P := by simp only [Int.ofNat_eq_coe] at he1 hP ⊢; rw [w0_int_sub (by omega), Int.natCast_add]; omega
      have g2 : Int.ofNat (0 + PNat - rLast.c2.toNat) = 0 - rLast.c2 + P := by simp only [Int.ofNat_eq_coe] at he2 hP ⊢; rw [w0_int_sub (by omega), Int.natCast_add]; omega
      rw [g0, g1, g2]

private theorem w0_eq6_getD_canon (rs : List EF3) (hcan : ∀ r ∈ rs, r.canonical) :
    ∀ i, ((eqTensorEF3 rs).getD i EF3.zero).canonical := by
  have hstepC : ∀ (r : EF3) (xs : List EF3), (∀ x ∈ xs, x.canonical) → ∀ x ∈ eqTensorStepEF3 r xs, x.canonical := by
    intro r xs; induction xs with
    | nil => intro _ _ hx; cases hx
    | cons a tl ih =>
      intro hxs x hx; simp only [eqTensorStepEF3, List.mem_cons] at hx
      rcases hx with rfl | rfl | hrest
      · exact mv2_ef3_mul_canon _ _
      · exact mv2_ef3_sub_canon _ _
      · exact ih (fun u hu => hxs u (List.Mem.tail _ hu)) x hrest
  have hroundsC : ∀ (l ws : List EF3), (∀ w ∈ ws, w.canonical) → ∀ w ∈ eqTensorRoundsEF3 l ws, w.canonical := by
    intro l; induction l with
    | nil => intro ws hws; exact hws
    | cons r tl ih => intro ws hws; exact ih _ (hstepC r ws hws)
  have hall : ∀ w ∈ eqTensorEF3 rs, w.canonical := by
    unfold eqTensorEF3; cases hrev : rs.reverse with
    | nil => intro w hw; simp at hw; subst hw; exact w0_ef3_one_canon
    | cons rLast rPrev =>
      apply hroundsC; intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hcan _ (List.mem_reverse.mp (by rw [hrev]; exact List.Mem.head _))
      · exact mv2_ef3_sub_canon _ _
  intro i; rw [List.getD_eq_getElem?_getD]
  cases hget : (eqTensorEF3 rs)[i]? with
  | none => exact mv2_ef3_zero_canon
  | some w => exact hall w (List.mem_of_getElem? hget)

private theorem w0_ws_getD_bound (ws : List Int) (M : Nat) (hbd : ∀ w ∈ ws, PackedBound M w)
    (i : Nat) (hi : i < ws.length) : PackedBound M (ws.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact hbd _ (List.getElem_mem hi)

private theorem w0_ws_getD_unpack (ws : List Int) (eq6 : List EF3) (hmap : ws.map unpack17 = eq6)
    (i : Nat) (hi : i < ws.length) : unpack17 (ws.getD i 0) = eq6.getD i EF3.zero := by
  rw [← hmap, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl

private theorem w0_ws_drop_getElem? (ws : List Int) (d k : Nat) (hi : d + k < ws.length) :
    ((ws.drop d).map encodeScriptNum)[k]? = some (encodeScriptNum (ws.getD (d + k) 0)) := by
  rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem w0_ws_drop_eq_cons (ws : List Int) (i : Nat) (hi : i < ws.length) :
    ws.drop i = ws.getD i 0 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem w0_unpkSk_bound {ops ip cs w rest alt ctrl fn tx idx cfg c stEnd M}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 9)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opInvoke)
    (hM : M ≤ 128 * 256 ^ 16) (hw : PackedBound M w)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 2, codeSep := cs,
        stack := encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 :: encodeScriptNum (unpack17 w).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (21 + c)
      { ops := ops, ip := ip, codeSep := cs, stack := encodeScriptNum w :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hlk9 := w0_lk_small htbl 9 0x09 mv2FnBody_9 (w0_enc_small 9 (by decide) (by decide)) mv2FnLookup_9
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hw
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunp : unpack17 w = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  apply rt_cast_cost (c1 := 1 + (1 + 19 + c)) (by omega)
  apply rt_smallInt 9 hact h0 hop0
  apply rt_invoke cert_mv2_fn9_UNPK_SK hact h1 hop1 hlk9 decode_mv2FnBody_9
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, by omega, by omega, by omega, by rw [← hwEq], rfl⟩
  rw [hunp] at hnext; exact hnext

private theorem w0_dotZc_hornerStep {ops ip cs a wCur wNext M rest alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (_htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk11 : fnLookup fn (encodeScriptNum (Int.ofNat 11)) = some mv2FnBody_11)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 3)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opPick)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .opSmallInt 3)
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opPick)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .opSmallInt 3)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opPick)
    (h6 : ip + 6 < ops.size) (hop6 : ops[ip + 6]'h6 = .opSmallInt 3)
    (h7 : ip + 7 < ops.size) (hop7 : ops[ip + 7]'h7 = .opRoll)
    (h8 : ip + 8 < ops.size) (hop8 : ops[ip + 8]'h8 = .opSmallInt 11)
    (h9 : ip + 9 < ops.size) (hop9 : ops[ip + 9]'h9 = .opInvoke)
    (h10 : ip + 10 < ops.size) (hop10 : ops[ip + 10]'h10 = .opSmallInt 4)
    (h11 : ip + 11 < ops.size) (hop11 : ops[ip + 11]'h11 = .opRoll)
    (h12 : ip + 12 < ops.size) (hop12 : ops[ip + 12]'h12 = .opAdd)
    (ha : a.canonical) (hM : M ≤ 128 * 256 ^ 16)
    (hwCur : PackedBound M wCur) (hwNext : PackedBound (7 * PNat) wNext)
    (hnext : RunsTo c
      { ops := ops, ip := ip + 13, codeSep := cs,
        stack := encodeScriptNum (mulCol17Pk (colsk a) (unpack17 wCur) + wNext) ::
                 encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (40 + c)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum wCur ::
                 encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 ::
                 encodeScriptNum wNext :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hwCur
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 wCur = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hpBd : PackedBound (3 * PNat * PNat) (mulCol17Pk (colsk a) (unpack17 wCur)) :=
    mv2_mulCol17Pk_packedBound a (unpack17 wCur) ha (w0_unpack17_canon wCur)
  have hsum := w0_packedBound_add_unp hpBd hwNext (by decide)
  have hf3 := fitsNum_small 3 (by decide)
  have hf4 := fitsNum_small 4 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + c))))))))))))) (by omega)
  apply rt_smallInt 3 hact h0 hop0
  apply rt_pick hcfg hact h1 hop1 hf3 rfl
  apply rt_smallInt 3 hact h2 hop2
  apply rt_pick hcfg hact h3 hop3 hf3 rfl
  apply rt_smallInt 3 hact h4 hop4
  apply rt_pick hcfg hact h5 hop5 hf3 rfl
  apply rt_smallInt 3 hact h6 hop6
  apply rt_roll hcfg hact h7 hop7 hf3 rfl
  apply rt_smallInt 11 hact h8 hop8
  apply rt_invoke cert_mv2_fn11_MUL_COL17_PK hact h9 hop9 hlk11 decode_mv2FnBody_11
    ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, _, ha, by omega, by omega, by omega, by rw [← hwEq], rfl⟩
  rw [← hu]
  apply rt_smallInt 4 hact h10 hop10
  apply rt_roll hcfg hact h11 hop11 hf4 rfl
  apply rt_add hcfg hact h12 hop12 (packedBound_fitsNum (by decide) hpBd)
    (packedBound_fitsNum (by decide) hwNext) (packedBound_fitsNum (by decide) hsum.1)
  exact hnext

/-! ## Section 3: Straight-Line Phases 1, 2a, 2b (`witVal`, ops 0..239) -/

set_option maxHeartbeats 800000 in
private theorem fn81_phases12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312) (hrSz : r.size = 168) (hrpSz : rp.size = 168)
    (hgmSz : gm.size = 24) (hbtSz : bt.size = 24) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical)
    (hgmC : (decodeEF3_24 gm).canonical) (hbtC : (decodeEF3_24 bt).canonical) (hetC : (decodeEF3_24 et).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
    let cG1 := colwStepEF3 EF3.one gamma (getZ 8);    let g1 := EF3.sq gamma
    let cG2 := colwStepEF3 cG1 g1 (getZ 9);           let g2 := EF3.sq g1
    let cG3 := colwStepEF3 cG2 g2 (getZ 10);          let g3 := EF3.sq g2
    let cG4 := colwStepEF3 cG3 g3 (getZ 11);          let g4 := EF3.sq g3
    let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
    let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
    let termA := EF3.mul colWGamma (evalEqListEF3 (decodeEF3List r 7) zRow)
    let cB1 := colwStepEF3 EF3.one beta (getZ 8);     let b1 := EF3.sq beta
    let cB2 := colwStepEF3 cB1 b1 (getZ 9);           let b2 := EF3.sq b1
    let lo8 := EF3.mul (EF3.mul (colwStepEF3 cB2 b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
    let b3 := EF3.sq b2
    let hiCoeff := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))
    let b3z89 := EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)
    let hi3 := EF3.mul hiCoeff (EF3.sub cB2 b3z89)
    let colWBeta := EF3.add hi3 lo8
    let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta
    let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
    RunsTo 6061
      { ops := mv2FnOps_81, ip := 0, codeSep := cs, stack := et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 240, codeSep := cs, stack := encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := w0_lk_small htbl 1 0x01 mv2FnBody_1 (w0_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := w0_lk_small htbl 2 0x02 mv2FnBody_2 (w0_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk3 := w0_lk_small htbl 3 0x03 mv2FnBody_3 (w0_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk5 := w0_lk_small htbl 5 0x05 mv2FnBody_5 (w0_enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk6 := w0_lk_small htbl 6 0x06 mv2FnBody_6 (w0_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk13 := w0_lk_small htbl 13 0x0d mv2FnBody_13 (w0_enc_small 13 (by decide) (by decide)) mv2FnLookup_13
  have hlk20 := mv2FnLookup_of_hasTable htbl mv2FnLookup_20
  have hlk39 := mv2FnLookup_of_hasTable htbl mv2FnLookup_39
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
  let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
  have hgetZC : ∀ i < 13, (getZ i).canonical := fun i hi => by
    dsimp only [getZ]; rw [w0_decodeEF3List_getD z 13 i hi]; exact hzC i hi
  have hzTailSz : (z.extract 24 312).size = 288 := by rw [ba_size_extract z 24 312 (by omega), hzSz]; decide
  have hzRowEq : (z.extract 24 312).extract 0 168 = z.extract 24 192 := by
    have h := ba_extract_extract z 24 312 0 168 (by decide) (by omega)
    simpa only [Nat.add_zero] using h
  have hzRowSz : (z.extract 24 192).size = 168 := by rw [ba_size_extract z 24 192 (by omega), hzSz]; decide
  have hzSub : ∀ k < 7, (z.extract 24 192).extract (24 * k) (24 * (k + 1)) = z.extract (24 * (k + 1)) (24 * (k + 2)) := fun k hk => by
    have h := ba_extract_extract z 24 192 (24 * k) 24 (by omega) (by omega)
    rw [show 24 * k + 24 = 24 * (k + 1) by omega, show 24 + 24 * k = 24 * (k + 1) by omega,
        show 24 * (k + 1) + 24 = 24 * (k + 2) by omega] at h; exact h
  have hzRowConcat : z.extract 24 192 = concatBytes [z.extract 24 48, z.extract 48 72, z.extract 72 96,
      z.extract 96 120, z.extract 120 144, z.extract 144 168, z.extract 168 192] := by
    have h := w0_concat7 (z.extract 24 192) hzRowSz
    rw [hzSub 0 (by decide), hzSub 1 (by decide), hzSub 2 (by decide), hzSub 3 (by decide),
        hzSub 4 (by decide), hzSub 5 (by decide), hzSub 6 (by decide)] at h; exact h
  have hrConcat := w0_concat7 r hrSz
  have hrpConcat := w0_concat7 rp hrpSz
  have hz1Sz : (z.extract 24 48).size = 24 := by rw [ba_size_extract z 24 48 (by omega), hzSz]; decide
  have hr0Sz : (r.extract 0 24).size = 24 := by rw [ba_size_extract r 0 24 (by omega), hrSz]; decide
  have hrp0Sz : (rp.extract 0 24).size = 24 := by rw [ba_size_extract rp 0 24 (by omega), hrpSz]; decide
  have hz1C : (decodeEF3_24 (z.extract 24 48)).canonical := hzC 1 (by decide)
  have hr0C : (decodeEF3_24 (r.extract 0 24)).canonical := hrC 0 (by decide)
  have hrp0C : (decodeEF3_24 (rp.extract 0 24)).canonical := hrpC 0 (by decide)
  let psR := [(r.extract 24 48, z.extract 48 72), (r.extract 48 72, z.extract 72 96),
      (r.extract 72 96, z.extract 96 120), (r.extract 96 120, z.extract 120 144),
      (r.extract 120 144, z.extract 144 168), (r.extract 144 168, z.extract 168 192)]
  let psRp := [(rp.extract 24 48, z.extract 48 72), (rp.extract 48 72, z.extract 72 96),
      (rp.extract 72 96, z.extract 96 120), (rp.extract 96 120, z.extract 120 144),
      (rp.extract 120 144, z.extract 144 168), (rp.extract 144 168, z.extract 168 192)]
  have hpsR : ∀ p ∈ psR,
      p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical := by
    intro p hp; simp only [psR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by rw [ba_size_extract r 24 48 (by omega), hrSz]; decide, by rw [ba_size_extract z 48 72 (by omega), hzSz]; decide, hrC 1 (by decide), hzC 2 (by decide)⟩
    · exact ⟨by rw [ba_size_extract r 48 72 (by omega), hrSz]; decide, by rw [ba_size_extract z 72 96 (by omega), hzSz]; decide, hrC 2 (by decide), hzC 3 (by decide)⟩
    · exact ⟨by rw [ba_size_extract r 72 96 (by omega), hrSz]; decide, by rw [ba_size_extract z 96 120 (by omega), hzSz]; decide, hrC 3 (by decide), hzC 4 (by decide)⟩
    · exact ⟨by rw [ba_size_extract r 96 120 (by omega), hrSz]; decide, by rw [ba_size_extract z 120 144 (by omega), hzSz]; decide, hrC 4 (by decide), hzC 5 (by decide)⟩
    · exact ⟨by rw [ba_size_extract r 120 144 (by omega), hrSz]; decide, by rw [ba_size_extract z 144 168 (by omega), hzSz]; decide, hrC 5 (by decide), hzC 6 (by decide)⟩
    · exact ⟨by rw [ba_size_extract r 144 168 (by omega), hrSz]; decide, by rw [ba_size_extract z 168 192 (by omega), hzSz]; decide, hrC 6 (by decide), hzC 7 (by decide)⟩
  have hpsRp : ∀ p ∈ psRp,
      p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical := by
    intro p hp; simp only [psRp, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by rw [ba_size_extract rp 24 48 (by omega), hrpSz]; decide, by rw [ba_size_extract z 48 72 (by omega), hzSz]; decide, hrpC 1 (by decide), hzC 2 (by decide)⟩
    · exact ⟨by rw [ba_size_extract rp 48 72 (by omega), hrpSz]; decide, by rw [ba_size_extract z 72 96 (by omega), hzSz]; decide, hrpC 2 (by decide), hzC 3 (by decide)⟩
    · exact ⟨by rw [ba_size_extract rp 72 96 (by omega), hrpSz]; decide, by rw [ba_size_extract z 96 120 (by omega), hzSz]; decide, hrpC 3 (by decide), hzC 4 (by decide)⟩
    · exact ⟨by rw [ba_size_extract rp 96 120 (by omega), hrpSz]; decide, by rw [ba_size_extract z 120 144 (by omega), hzSz]; decide, hrpC 4 (by decide), hzC 5 (by decide)⟩
    · exact ⟨by rw [ba_size_extract rp 120 144 (by omega), hrpSz]; decide, by rw [ba_size_extract z 144 168 (by omega), hzSz]; decide, hrpC 5 (by decide), hzC 6 (by decide)⟩
    · exact ⟨by rw [ba_size_extract rp 144 168 (by omega), hrpSz]; decide, by rw [ba_size_extract z 168 192 (by omega), hzSz]; decide, hrpC 6 (by decide), hzC 7 (by decide)⟩
  have heqR : eqFoldSpec (EF3.eqFactor (decodeEF3_24 (r.extract 0 24)) (decodeEF3_24 (z.extract 24 48))) psR =
      evalEqListEF3 (decodeEF3List r 7) zRow := by
    dsimp only [psR, zRow, getZ]
    rw [w0_decodeEF3List_getD z 13 1 (by decide), w0_decodeEF3List_getD z 13 2 (by decide),
        w0_decodeEF3List_getD z 13 3 (by decide), w0_decodeEF3List_getD z 13 4 (by decide),
        w0_decodeEF3List_getD z 13 5 (by decide), w0_decodeEF3List_getD z 13 6 (by decide),
        w0_decodeEF3List_getD z 13 7 (by decide)]
    simp only [decodeEF3List, eqFoldSpec, evalEqListEF3, List.nil_append, List.cons_append,
               List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.reduceAdd, Nat.reduceMul]
  have heqRp : eqFoldSpec (EF3.eqFactor (decodeEF3_24 (rp.extract 0 24)) (decodeEF3_24 (z.extract 24 48))) psRp =
      evalEqListEF3 (decodeEF3List rp 7) zRow := by
    dsimp only [psRp, zRow, getZ]
    rw [w0_decodeEF3List_getD z 13 1 (by decide), w0_decodeEF3List_getD z 13 2 (by decide),
        w0_decodeEF3List_getD z 13 3 (by decide), w0_decodeEF3List_getD z 13 4 (by decide),
        w0_decodeEF3List_getD z 13 5 (by decide), w0_decodeEF3List_getD z 13 6 (by decide),
        w0_decodeEF3List_getD z 13 7 (by decide)]
    simp only [decodeEF3List, eqFoldSpec, evalEqListEF3, List.nil_append, List.cons_append,
               List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.reduceAdd, Nat.reduceMul]
  have hP1 : RunsTo 2640
      { ops := mv2FnOps_81, ip := 0, codeSep := cs, stack := et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 67, codeSep := cs,
        stack := encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c2 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c1 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1435 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 0 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 1 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 2 (by decide)) (by decide) (by decide)
    rw [show encodeScriptNum (Int.ofNat 1) = encodeScriptNum EF3.one.c0 from rfl, show ByteArray.empty = encodeScriptNum EF3.one.c1 from rfl]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 4 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 5 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 7 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, gm, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full gm 24 hgmSz]
    apply rt_smallInt 11 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 9 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 10 (by decide)) (by decide) (by decide)
    rw [w0_enc_192]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 12 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 8 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 14 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.one, gamma, (getZ 8), _, w0_ef3_one_canon, hgmC, (hgetZC 8 (by decide)), rfl, rfl⟩
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 15 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 16 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, gamma, _, hgmC, rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 17 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 18 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 19 (by decide)) (by decide) (by decide)
    rw [w0_enc_216]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 20 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 21 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 216, _, fitsNum_small 216 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 9 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 22 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 23 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 EF3.one gamma (getZ 8)), (EF3.sq gamma), (getZ 9), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), (hgetZC 9 (by decide)), rfl, rfl⟩
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 24 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 25 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq gamma), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 26 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 27 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 28 (by decide)) (by decide) (by decide)
    rw [w0_enc_240]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 29 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 30 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, _, fitsNum_small 240 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 10 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 32 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)), (EF3.sq (EF3.sq gamma)), (getZ 10), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), (hgetZC 10 (by decide)), rfl, rfl⟩
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 33 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 34 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq gamma)), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 35 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 36 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 37 (by decide)) (by decide) (by decide)
    rw [w0_enc_264]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 38 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 39 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, fitsNum_small 264 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 11 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 40 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 41 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)), (EF3.sq (EF3.sq (EF3.sq gamma))), (getZ 11), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), (hgetZC 11 (by decide)), rfl, rfl⟩
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 42 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 43 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq (EF3.sq gamma))), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 44 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 45 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 46 (by decide)) (by decide) (by decide)
    rw [w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 47 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 48 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 12 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c0 49 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 0 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)), (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))), (getZ 12), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_2drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 1 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 2 (by decide))
    apply rt_smallInt 7 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 4 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 5 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 6 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 7 (by decide)) (by decide) (by decide)
    rw [w0_enc_24]
    apply rt_split hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 8 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    rw [hzSz]
    apply rt_nip hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 9 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 10 (by decide)) (by decide) (by decide)
    rw [w0_enc_168]
    apply rt_split hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 11 (by decide)) (fitsNum_small 168 (by decide)) (by rw [hzTailSz]; decide)
    rw [hzRowEq]
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 12 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x27]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 13 (by decide)) (by decide) (by decide)
    rw [hrConcat, hzRowConcat]
    apply rt_invoke cert_mv2_fn39_EQ_FOLD_LOOP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 14 (by decide)) hlk39 decode_mv2FnBody_39
      ⟨hcfg, htbl, rfl, rfl, (r.extract 0 24, z.extract 24 48), psR, _, by simp [psR], by simp [psR], hr0Sz, hz1Sz, hr0C, hz1C, hpsR, by simp [psR], rfl, rfl⟩
    rw [← hrConcat, heqR]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 15 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 16 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)), (evalEqListEF3 (decodeEF3List r 7) zRow), _, (mv2_ef3_mul_canon _ _), (w0_evalEq_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP2a : RunsTo 1293
      { ops := mv2FnOps_81, ip := 67, codeSep := cs,
        stack := encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c2 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c1 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 168, codeSep := cs,
        stack := encodeScriptNum (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)).c2 :: encodeScriptNum (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)).c1 :: encodeScriptNum (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)).c0 ::
                 encodeScriptNum (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))).c2 :: encodeScriptNum (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))).c1 :: encodeScriptNum (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))).c0 ::
                 encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c2 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c1 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := encodeScriptNum (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))).c0 :: encodeScriptNum (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))).c1 :: encodeScriptNum (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))).c2 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 150 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 17 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 18 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 19 (by decide)) (by decide) (by decide)
    rw [show encodeScriptNum (Int.ofNat 1) = encodeScriptNum EF3.one.c0 from rfl, show ByteArray.empty = encodeScriptNum EF3.one.c1 from rfl]
    apply rt_smallInt 7 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 21 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 22 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 24 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, bt, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full bt 24 hbtSz]
    apply rt_smallInt 14 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 25 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 26 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 27 (by decide)) (by decide) (by decide)
    rw [w0_enc_192]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 28 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 29 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 8 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 31 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.one, beta, (getZ 8), _, w0_ef3_one_canon, hbtC, (hgetZC 8 (by decide)), rfl, rfl⟩
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 32 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 33 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, beta, _, hbtC, rfl, rfl⟩
    apply rt_smallInt 14 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 34 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 35 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 36 (by decide)) (by decide) (by decide)
    rw [w0_enc_216]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 37 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 38 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 216, _, fitsNum_small 216 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 9 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 40 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 EF3.one beta (getZ 8)), (EF3.sq beta), (getZ 9), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), (hgetZC 9 (by decide)), rfl, rfl⟩
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 41 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 42 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq beta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 43 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 44 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 45 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 46 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 47 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 48 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c1 49 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 0 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 2 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 4 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 5 (by decide)) (by decide) (by decide)
    rw [w0_enc_20]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 6 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 7 (by decide)) (by decide) (by decide)
    rw [w0_enc_240]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 8 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 9 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, _, fitsNum_small 240 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 10 hzSz]
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn20_COLW_STEP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 11 (by decide)) hlk20 decode_mv2FnBody_20
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)), (EF3.sq (EF3.sq beta)), (getZ 10), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), (hgetZC 10 (by decide)), rfl, rfl⟩
    apply rt_2drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 12 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 13 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 14 (by decide)) (by decide) (by decide)
    rw [w0_enc_17]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 15 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 16 (by decide)) (by decide) (by decide)
    rw [w0_enc_264]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 18 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, fitsNum_small 264 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 11 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 19 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 20 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 11), _, (hgetZC 11 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 21 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 22 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)), (EF3.oneMinus (getZ 11)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 23 (by decide)) (by decide) (by decide)
    rw [w0_enc_17]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 24 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 25 (by decide)) (by decide) (by decide)
    rw [w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 27 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 12 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 28 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 29 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 12), _, (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 30 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 31 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))), (EF3.oneMinus (getZ 12)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 32 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 33 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 34 (by decide))
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 35 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 36 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq beta)), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 14 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 37 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 38 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 39 (by decide)) (by decide) (by decide)
    rw [w0_enc_240]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 40 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 41 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 240, _, fitsNum_small 240 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 10 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 42 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 43 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 10), _, (hgetZC 10 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 44 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 45 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq (EF3.sq beta))), (EF3.oneMinus (getZ 10)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 14 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 46 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 47 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 48 (by decide)) (by decide) (by decide)
    rw [w0_enc_264]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c2 49 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 0 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 264, _, fitsNum_small 264 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 11 hzSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 1 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 2 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))), (getZ 11), _, (mv2_ef3_mul_canon _ _), (hgetZC 11 (by decide)), rfl, rfl⟩
    apply rt_smallInt 14 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 4 (by decide)) (fitsNum_small 14 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 5 (by decide)) (by decide) (by decide)
    rw [w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 7 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 12 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 8 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 9 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 12), _, (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 10 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 11 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)), (EF3.oneMinus (getZ 12)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 12 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 13 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 14 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 15 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 16 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 17 (by decide)) (fitsNum_small 5 (by decide)) rfl
    exact runsTo_refl _
  have hP2b : RunsTo 2128
      { ops := mv2FnOps_81, ip := 168, codeSep := cs,
        stack := encodeScriptNum (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)).c2 :: encodeScriptNum (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)).c1 :: encodeScriptNum (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)).c0 ::
                 encodeScriptNum (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))).c2 :: encodeScriptNum (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))).c1 :: encodeScriptNum (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))).c0 ::
                 encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c2 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c1 :: encodeScriptNum (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)).c0 ::
                 et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := encodeScriptNum (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))).c0 :: encodeScriptNum (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))).c1 :: encodeScriptNum (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))).c2 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 240, codeSep := cs,
        stack := (encodeEF3_24 (EF3.mul (EF3.add (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)) (EF3.mul (EF3.mul (EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))) (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12)))) (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta)) (EF3.oneMinus (getZ 0)))) :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1435 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + 20 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 10 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 19 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 20 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 22 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, bt, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full bt 24 hbtSz]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 23 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 24 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 25 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 26 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 28 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 29 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 30 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, beta, _, hbtC, rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 31 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 32 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, beta, (EF3.sq beta), _, hbtC, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 33 (by decide)) (by decide) (by decide)
    rw [w0_enc_17]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 34 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 35 (by decide)) (by decide) (by decide)
    rw [w0_enc_192]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 37 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 8 hzSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 38 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 39 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul beta (EF3.sq beta)), (getZ 8), _, (mv2_ef3_mul_canon _ _), (hgetZC 8 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 40 (by decide)) (by decide) (by decide)
    rw [w0_enc_17]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 41 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 42 (by decide)) (by decide) (by decide)
    rw [w0_enc_216]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 43 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 44 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 216, _, fitsNum_small 216 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 9 hzSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 45 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 46 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)), (getZ 9), _, (mv2_ef3_mul_canon _ _), (hgetZC 9 (by decide)), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 47 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 48 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)), (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c3 49 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 0 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))), (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9))), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 1 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 2 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 3 (by decide))
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 4 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 5 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))), (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 7 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 12 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 9 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 10 (by decide)) (by decide) (by decide)
    rw [w0_enc_24]
    apply rt_split hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 11 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    rw [hzSz]
    apply rt_nip hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 12 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 13 (by decide)) (by decide) (by decide)
    rw [w0_enc_168]
    apply rt_split hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 14 (by decide)) (fitsNum_small 168 (by decide)) (by rw [hzTailSz]; decide)
    rw [hzRowEq]
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 15 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x27]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 16 (by decide)) (by decide) (by decide)
    rw [hrpConcat, hzRowConcat]
    apply rt_invoke cert_mv2_fn39_EQ_FOLD_LOOP hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 17 (by decide)) hlk39 decode_mv2FnBody_39
      ⟨hcfg, htbl, rfl, rfl, (rp.extract 0 24, z.extract 24 48), psRp, _, by simp [psRp], by simp [psRp], hrp0Sz, hz1Sz, hrp0C, hz1C, hpsRp, by simp [psRp], rfl, rfl⟩
    rw [← hrpConcat, heqRp]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 18 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 19 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))) (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12)))), (evalEqListEF3 (decodeEF3List rp 7) zRow), _, (mv2_ef3_add_canon _ _), (w0_evalEq_canon _ _), rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 21 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 22 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 24 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 25 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 26 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))) (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12)))) (evalEqListEF3 (decodeEF3List rp 7) zRow)), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 27 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 28 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)), (EF3.mul (EF3.mul (EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))) (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12)))) (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 29 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 30 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 31 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 32 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 33 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 0 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 34 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 35 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 0), _, (hgetZC 0 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 36 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 37 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)) (EF3.mul (EF3.mul (EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))) (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12)))) (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta)), (EF3.oneMinus (getZ 0)), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 38 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 39 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one gamma (getZ 8)) (EF3.sq gamma) (getZ 9)) (EF3.sq (EF3.sq gamma)) (getZ 10)) (EF3.sq (EF3.sq (EF3.sq gamma))) (getZ 11)) (EF3.sq (EF3.sq (EF3.sq (EF3.sq gamma)))) (getZ 12)) (evalEqListEF3 (decodeEF3List r 7) zRow)) (EF3.mul (EF3.mul (EF3.add (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq beta))) (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.sub (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)))) (EF3.mul (EF3.mul (colwStepEF3 (colwStepEF3 (colwStepEF3 EF3.one beta (getZ 8)) (EF3.sq beta) (getZ 9)) (EF3.sq (EF3.sq beta)) (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12)))) (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta)) (EF3.oneMinus (getZ 0))), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hP1 hP2a) hP2b)

/-! ## Section 4: `EXPAND_EQ` + 4 Loops (`sumZc`, `eq0`, `sumSh`, `copy14`, `dotSh`, `dotZc`, ops 240..473) -/

set_option maxHeartbeats 800000 in
private theorem fn81_phase3a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (wit et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
    let ws := expandEqSpec rs
    let eq6 := eqTensorEF3 rs
    let e j := eq6.getD (63 - j) EF3.zero
    let sumZc := EF3.oneMinus (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
    let eq0 := e 0
    RunsTo 5683
      { ops := mv2FnOps_81, ip := 240, codeSep := cs, stack := wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 276, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 55) :: encodeScriptNum (ws.getD 62 0) ::
                 ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := w0_lk_small htbl 3 0x03 mv2FnBody_3 (w0_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk6 := w0_lk_small htbl 6 0x06 mv2FnBody_6 (w0_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk35 := mv2FnLookup_of_hasTable htbl mv2FnLookup_35
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  have hrsC : ∀ x ∈ rs, x.canonical := by
    intro x hx; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [getZ] <;> rw [w0_decodeEF3List_getD z 13 _ (by decide)] <;> exact hzC _ (by decide)
  have ⟨hwsLen0, hwsBd, hwsMap⟩ := w0_expandEqSpec_eq6 rs rfl hrsC
  let ws := expandEqSpec rs; let eq6 := eqTensorEF3 rs
  have hwsLen : ws.length = 64 := hwsLen0
  have hzTailSz : (z.extract 144 312).size = 168 := by rw [ba_size_extract z 144 312 (by omega), hzSz]; decide
  have hzMidEq : (z.extract 144 312).extract 0 144 = z.extract 144 288 := by
    have h := ba_extract_extract z 144 312 0 144 (by decide) (by omega); simpa only [Nat.add_zero] using h
  have hzMidSz : (z.extract 144 288).size = 144 := by rw [ba_size_extract z 144 288 (by omega), hzSz]; decide
  have hzMidSub : ∀ i < 6, (z.extract 144 288).extract (24 * i) (24 * (i + 1)) = z.extract (24 * (6 + i)) (24 * (6 + i + 1)) := fun i hi => by
    have h := ba_extract_extract z 144 288 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 144 + 24 * i = 24 * (6 + i) by omega,
        show 24 * (6 + i) + 24 = 24 * (6 + i + 1) by omega] at h; exact h
  have hzMidC : ∀ i < 6, (decodeEF3_24 ((z.extract 144 288).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hzMidSub i hi]; exact hzC (6 + i) (by omega)
  have hdecMid : decodeEF3List (z.extract 144 288) 6 = rs := by
    simp only [decodeEF3List, rs, List.nil_append, List.cons_append]
    rw [hzMidSub 0 (by decide), hzMidSub 1 (by decide), hzMidSub 2 (by decide),
        hzMidSub 3 (by decide), hzMidSub 4 (by decide), hzMidSub 5 (by decide)]
    dsimp only [getZ]
    rw [w0_decodeEF3List_getD z 13 6 (by decide), w0_decodeEF3List_getD z 13 7 (by decide),
        w0_decodeEF3List_getD z 13 8 (by decide), w0_decodeEF3List_getD z 13 9 (by decide),
        w0_decodeEF3List_getD z 13 10 (by decide), w0_decodeEF3List_getD z 13 11 (by decide)]
  have hwsSplit : ws = ws.getD 0 0 :: ws.getD 1 0 :: ws.getD 2 0 :: ws.getD 3 0 :: ws.getD 4 0 :: ws.getD 5 0 :: ws.getD 6 0 :: ws.drop 7 := by
    have h0 := w0_ws_drop_eq_cons ws 0 (by omega); have h1 := w0_ws_drop_eq_cons ws 1 (by omega)
    have h2 := w0_ws_drop_eq_cons ws 2 (by omega); have h3 := w0_ws_drop_eq_cons ws 3 (by omega)
    have h4 := w0_ws_drop_eq_cons ws 4 (by omega); have h5 := w0_ws_drop_eq_cons ws 5 (by omega)
    have h6 := w0_ws_drop_eq_cons ws 6 (by omega)
    simp only [List.drop_zero, Nat.zero_add, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6
    exact h0.trans (congrArg _ (h1.trans (congrArg _ (h2.trans (congrArg _ (h3.trans (congrArg _ (h4.trans (congrArg _ (h5.trans (congrArg _ h6)))))))))))
  have hb : ∀ i < 64, PackedBound (7 * PNat) (ws.getD i 0) := fun i hi => w0_ws_getD_bound ws _ hwsBd i (by omega)
  have hu : ∀ i < 64, unpack17 (ws.getD i 0) = eq6.getD i EF3.zero := fun i hi => w0_ws_getD_unpack ws eq6 hwsMap i (by omega)
  have hfit7 : ∀ i < 64, FitsNum (ws.getD i 0) := fun i hi => packedBound_fitsNum (by decide) (hb i hi)
  have ha1 := w0_packedBound_add_unp (hb 1 (by decide)) (hb 0 (by decide)) (by decide)
  have ha2 := w0_packedBound_add_unp (hb 2 (by decide)) ha1.1 (by decide)
  have ha3 := w0_packedBound_add_unp (hb 3 (by decide)) ha2.1 (by decide)
  have ha4 := w0_packedBound_add_unp (hb 4 (by decide)) ha3.1 (by decide)
  have ha5 := w0_packedBound_add_unp (hb 5 (by decide)) ha4.1 (by decide)
  have ha6 := w0_packedBound_add_unp (hb 6 (by decide)) ha5.1 (by decide)
  have ha7 := w0_packedBound_add_unp ha6.1 (hb 63 (by decide)) (by decide)
  let s1 := ws.getD 1 0 + ws.getD 0 0; let s2 := ws.getD 2 0 + s1; let s3 := ws.getD 3 0 + s2
  let s4 := ws.getD 4 0 + s3; let s5 := ws.getD 5 0 + s4; let s6 := ws.getD 6 0 + s5; let s7 := s6 + ws.getD 63 0
  have hunpS7 : unpack17 s7 = EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (eq6.getD (63 - j) EF3.zero)) EF3.zero) (eq6.getD 63 EF3.zero) := by
    have hc0 := w0_eq6_getD_canon rs hrsC 0
    rw [← w0_foldl_ef3_add_rev (fun j => eq6.getD (63 - j) EF3.zero) (fun _ => w0_eq6_getD_canon rs hrsC _)]
    dsimp only [s7, s6, s5, s4, s3, s2, s1]
    rw [ha7.2, ha6.2, ha5.2, ha4.2, ha3.2, ha2.2, ha1.2,
        hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), hu 3 (by decide),
        hu 4 (by decide), hu 5 (by decide), hu 6 (by decide), hu 63 (by decide)]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
    rw [w0_ef3_zero_add _ hc0]
    apply congrArg (fun x => EF3.add x (eq6.getD 63 EF3.zero))
    rw [w0_ef3_add_comm (eq6.getD 1 EF3.zero), w0_ef3_add_comm (eq6.getD 2 EF3.zero),
        w0_ef3_add_comm (eq6.getD 3 EF3.zero), w0_ef3_add_comm (eq6.getD 4 EF3.zero),
        w0_ef3_add_comm (eq6.getD 5 EF3.zero), w0_ef3_add_comm (eq6.getD 6 EF3.zero)]
  have hpick63 : (encodeScriptNum s6 :: ((ws.drop 7).map encodeScriptNum ++ frame7))[57]? = some (encodeScriptNum (ws.getD 63 0)) := by
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp [hwsLen])]
    exact w0_ws_drop_getElem? ws 7 56 (by omega)
  have hpick63b : ((ws.drop 7).map encodeScriptNum ++ frame7)[56]? = some (encodeScriptNum (ws.getD 63 0)) := by
    rw [List.getElem?_append_left (by simp [hwsLen])]; exact w0_ws_drop_getElem? ws 7 56 (by omega)
  have hpick62 : ((ws.drop 7).map encodeScriptNum ++ frame7)[55]? = some (encodeScriptNum (ws.getD 62 0)) := by
    rw [List.getElem?_append_left (by simp [hwsLen])]; exact w0_ws_drop_getElem? ws 7 55 (by omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5540 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (21 + (1 + (1 + 29 + (1 + (1 + 20 + (1 + (1 + (1 + (21 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 40 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 41 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 42 (by decide)) (by decide) (by decide)
  rw [w0_enc_144]
  apply rt_split hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 43 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
  rw [hzSz]
  apply rt_nip hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 44 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 45 (by decide)) (by decide) (by decide)
  rw [w0_enc_144]
  apply rt_split hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 46 (by decide)) (fitsNum_small 144 (by decide)) (by rw [hzTailSz]; decide)
  apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 47 (by decide))
  rw [hzMidEq]
  apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 48 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn35_EXPAND_EQ hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c4 49 (by decide)) hlk35 decode_mv2FnBody_35
    ⟨hcfg, htbl, rfl, rfl, 6, z.extract 144 288, frame7, by decide, by decide, hzMidSz, hzMidC, rfl, rfl, rfl⟩
  rw [hdecMid]
  change RunsTo _ { ops := mv2FnOps_81, ip := 250, codeSep := cs, stack := ws.map encodeScriptNum ++ frame7, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } _
  rw [hwsSplit]; simp only [List.map_cons, List.cons_append]
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 0 (by decide)) (hfit7 1 (by decide)) (hfit7 0 (by decide)) (packedBound_fitsNum (by decide) ha1.1)
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 1 (by decide)) (hfit7 2 (by decide)) (packedBound_fitsNum (by decide) ha1.1) (packedBound_fitsNum (by decide) ha2.1)
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 2 (by decide)) (hfit7 3 (by decide)) (packedBound_fitsNum (by decide) ha2.1) (packedBound_fitsNum (by decide) ha3.1)
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 3 (by decide)) (hfit7 4 (by decide)) (packedBound_fitsNum (by decide) ha3.1) (packedBound_fitsNum (by decide) ha4.1)
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 4 (by decide)) (hfit7 5 (by decide)) (packedBound_fitsNum (by decide) ha4.1) (packedBound_fitsNum (by decide) ha5.1)
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 5 (by decide)) (hfit7 6 (by decide)) (packedBound_fitsNum (by decide) ha5.1) (packedBound_fitsNum (by decide) ha6.1)
  apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 6 (by decide)) (by decide) (by decide)
  rw [w0_enc_57]
  apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 7 (by decide)) (fitsNum_small 57 (by decide)) hpick63
  apply rt_add hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 8 (by decide)) (packedBound_fitsNum (by decide) ha6.1) (hfit7 63 (by decide)) (packedBound_fitsNum (by decide) ha7.1)
  apply w0_unpkSk_bound hcfg htbl hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 9 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 10 (by decide)) (by decide) ha7.1
  rw [hunpS7]
  apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 11 (by decide))
  apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 12 (by decide)) hlk6 decode_mv2FnBody_6
    ⟨hcfg, htbl, rfl, rfl, rfl, _, _, mv2_ef3_add_canon _ _, rfl, rfl⟩
  apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 13 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 14 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, _, _, mv2_ef3_sub_canon _ _, rfl, rfl⟩
  apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 15 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 16 (by decide)) (by decide) (by decide)
  rw [w0_enc_56]
  apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 17 (by decide)) (fitsNum_small 56 (by decide)) hpick63b
  apply w0_unpkSk_bound hcfg htbl hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 18 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 19 (by decide)) (by decide) (hb 63 (by decide))
  rw [hu 63 (by decide)]
  apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 20 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 21 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, _, _, w0_eq6_getD_canon rs hrsC 63, rfl, rfl⟩
  apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 22 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 23 (by decide)) (by decide) (by decide)
  rw [w0_enc_55]
  apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 24 (by decide)) (fitsNum_small 55 (by decide)) hpick62
  apply rt_push (.direct 1) (ByteArray.mk #[0x37]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 25 (by decide)) (by decide) (by decide)
  rw [w0_enc_55]
  exact runsTo_refl _

private def w0SumShRem (eq6 : List EF3) : Nat → EF3 → EF3
  | 0, acc => acc
  | k + 1, acc => w0SumShRem eq6 k (EF3.add acc (eq6.getD (49 + k) EF3.zero))

private theorem w0SumShRem_13 (eq6 : List EF3) (hcan : ∀ i, (eq6.getD i EF3.zero).canonical) :
    w0SumShRem eq6 13 (eq6.getD 62 EF3.zero) =
      (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero := by
  simp only [w0SumShRem, List.range_succ, List.range_zero, List.nil_append, List.append_assoc,
             List.cons_append, List.foldl_cons, List.foldl_nil]
  rw [w0_ef3_zero_add _ (hcan 62)]

private theorem fn81_loop1_sumSh (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (tailStk alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6) (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical) :
    let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero
    RunsTo 189
      { ops := mv2FnOps_81, ip := 276, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 55) :: encodeScriptNum (ws.getD 62 0) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 294, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ tailStk,
        altStack := encodeEF3_24 sumSh :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := w0_lk_small htbl 3 0x03 mv2FnBody_3 (w0_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hact1 : executionIsActive (.loop 276 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (acc : Int),
      1 ≤ k → k ≤ 13 → PackedBound (7 * (14 - k) * PNat) acc →
      ∃ accFin : Int, PackedBound (98 * PNat) accFin ∧ unpack17 accFin = w0SumShRem eq6 k (unpack17 acc) ∧
        RunsTo (11 * k)
          { ops := mv2FnOps_81, ip := 277, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (42 + k)) :: encodeScriptNum acc :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 276 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 288, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat 42) :: encodeScriptNum accFin :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let wCur := ws.getD (49 + m) 0
      have hwBd : PackedBound (7 * PNat) wCur := w0_ws_getD_bound ws _ hwsBd (49 + m) (by omega)
      have hwUnp : unpack17 wCur = eq6.getD (49 + m) EF3.zero := w0_ws_getD_unpack ws eq6 hwsMap (49 + m) (by omega)
      have hMle : 7 * PNat + 7 * (14 - (m + 1)) * PNat ≤ 128 * 256 ^ 16 := by
        have h1 : 7 * (14 - (m + 1)) * PNat ≤ 91 * PNat := Nat.mul_le_mul_right PNat (by omega)
        have h98 : 98 * PNat ≤ 128 * 256 ^ 16 := by decide
        omega
      have hsum := w0_packedBound_add_unp hwBd haccBd hMle
      have hacc'Bd : PackedBound (7 * (14 - m) * PNat) (wCur + acc) := by
        refine packedBound_mono ?_ hsum.1
        have hmul : 7 * (14 - m) * PNat = 7 * PNat + 7 * (14 - (m + 1)) * PNat := by
          rw [show 7 * (14 - m) = 7 + 7 * (14 - (m + 1)) by omega, Nat.add_mul]
        omega
      have hpick : (encodeScriptNum (Int.ofNat (42 + (m + 1))) :: encodeScriptNum acc :: ((ws.drop 7).map encodeScriptNum ++ tailStk))[42 + (m + 1) + 1]? = some (encodeScriptNum wCur) := by
        rw [show 42 + (m + 1) + 1 = (42 + m) + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_append_left (by simp [hwsLen]; omega)]
        simpa only [show 7 + (42 + m) = 49 + m by omega] using w0_ws_drop_getElem? ws 7 (42 + m) (by omega)
      have h1add : Int.ofNat (42 + (m + 1)) + 1 = Int.ofNat (42 + (m + 1) + 1) := by simp only [Int.ofNat_eq_coe]; omega
      have h1sub : Int.ofNat (42 + (m + 1)) - 1 = Int.ofNat (42 + m) := by simp only [Int.ofNat_eq_coe]; omega
      have hBody : RunsTo 10
          { ops := mv2FnOps_81, ip := 277, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (42 + (m + 1))) :: encodeScriptNum acc :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 276 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 287, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat (42 + m) = Int.ofNat 42)) ::
                     encodeScriptNum (Int.ofNat (42 + m)) :: encodeScriptNum (wCur + acc) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
            altStack := alt, controlStack := .loop 276 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) (by decide)
        apply rt_dup hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 27 (by decide))
        apply rt_1add hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 28 (by decide)) (fitsNum_small _ (by omega)) (by rw [h1add]; exact fitsNum_small _ (by omega))
        rw [h1add]
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 29 (by decide)) (fitsNum_small _ (by omega)) hpick
        apply rt_rot hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 30 (by decide))
        apply rt_add hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 31 (by decide)) (packedBound_fitsNum (by decide) hwBd)
          (packedBound_fitsNum (by omega) haccBd) (packedBound_fitsNum (by omega) hsum.1)
        apply rt_swap hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 32 (by decide))
        apply rt_1sub hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 33 (by decide)) (fitsNum_small _ (by omega)) (by rw [h1sub]; exact fitsNum_small _ (by omega))
        rw [h1sub]
        apply rt_dup hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 34 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 35 (by decide)) (by decide) (by decide)
        rw [w0_enc_42]
        apply rt_numEq hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 36 (by decide)) (fitsNum_small _ (by omega)) (fitsNum_small 42 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hdec : decide (Int.ofNat (42 + 0) = Int.ofNat 42) = true := by decide
        rw [hdec] at hBody
        refine ⟨wCur + acc, by simpa using hacc'Bd, ?_, rt_cast_cost (c1 := 10 + 1) (by decide) (runsTo_trans hBody ?_)⟩
        · simp only [w0SumShRem, hsum.2, hwUnp, w0_ef3_add_comm]
        · exact runsTo_until_exit _ 276 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 37 (by decide)) rfl rfl (by decide)
      | succ m' =>
        have hdec : decide (Int.ofNat (42 + (m' + 1)) = Int.ofNat 42) = false := decide_eq_false (by simp only [Int.ofNat_eq_coe]; omega)
        rw [hdec] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (wCur + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, rt_cast_cost (c1 := 10 + 1 + 11 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)⟩
        · rw [hFinUnp]; simp only [w0SumShRem, hsum.2, hwUnp, w0_ef3_add_comm]
        · exact runsTo_until_continue _ 276 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 37 (by decide)) rfl rfl (by decide)
  have hBegin := runsTo_begin
    { ops := mv2FnOps_81, ip := 276, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (42 + 13)) :: encodeScriptNum (ws.getD 62 0) :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
      altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 26 (by decide))
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 13 (ws.getD 62 0) (by decide) (by decide)
    (by simpa using w0_ws_getD_bound ws _ hwsBd 62 (by omega))
  have hFinEq : unpack17 accFin = (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero := by
    rw [hFinUnp, w0_ws_getD_unpack ws eq6 hwsMap 62 (by omega), w0SumShRem_13 eq6 hcanEq]
  have hPost : RunsTo 45
      { ops := mv2FnOps_81, ip := 288, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 42) :: encodeScriptNum accFin :: ((ws.drop 7).map encodeScriptNum ++ tailStk),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 294, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ tailStk,
        altStack := encodeEF3_24 (unpack17 accFin) :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (21 + (1 + (1 + 20 + (1 + 0))))) (by decide)
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 38 (by decide))
    apply w0_unpkSk_bound hcfg htbl hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 39 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 40 (by decide)) (by decide) hFinBd
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 41 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 42 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, w0_unpack17_canon accFin, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 43 (by decide))
    exact runsTo_refl _
  rw [hFinEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

private theorem fn81_loop2_copy14 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ws : List Int) (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray) (hwsLen : ws.length = 64) :
    let ws14 := (ws.drop 49).take 14
    RunsTo 104
      { ops := mv2FnOps_81, ip := 294, codeSep := cs,
        stack := (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 307, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (ws14.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  have hact1 : executionIsActive (.loop 295 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (copied : List Int), 1 ≤ k → k ≤ 14 → copied = (ws.drop (49 + k)).take (14 - k) →
      RunsTo (7 * k)
        { ops := mv2FnOps_81, ip := 296, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat k) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
          altStack := alt, controlStack := .loop 295 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_81, ip := 303, codeSep := cs,
          stack := encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
          altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro copied _ hm hcop
      have hcopLen : copied.length = 14 - (m + 1) := by rw [hcop, List.length_take, List.length_drop, hwsLen]; omega
      have hpick : (encodeScriptNum (Int.ofNat (m + 1)) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7))[56]? =
          some (encodeScriptNum (ws.getD (49 + m) 0)) := by
        rw [List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_right (by simp [hcopLen]; omega)]
        rw [show 55 - (copied.map encodeScriptNum).length = 42 + m by simp [hcopLen]; omega,
            List.getElem?_append_left (by simp [hwsLen]; omega)]
        simpa only [show 7 + (42 + m) = 49 + m by omega] using w0_ws_drop_getElem? ws 7 (42 + m) (by omega)
      have hnextCop : ws.getD (49 + m) 0 :: copied = (ws.drop (49 + m)).take (14 - m) := by
        rw [hcop]; have hd := w0_ws_drop_eq_cons ws (49 + m) (by omega)
        rw [show 49 + m + 1 = 49 + (m + 1) by omega] at hd
        rw [hd, show 14 - m = (14 - (m + 1)) + 1 by omega, List.take_succ_cons]
      have h1sub : Int.ofNat (m + 1) - 1 = Int.ofNat m := by simp only [Int.ofNat_eq_coe]; omega
      have hBody : RunsTo 6
          { ops := mv2FnOps_81, ip := 296, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (m + 1)) :: (copied.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
            altStack := alt, controlStack := .loop 295 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 302, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat m == 0) then 1 else 0) :: encodeScriptNum (Int.ofNat m) ::
                     (((ws.drop (49 + m)).take (14 - m)).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
            altStack := alt, controlStack := .loop 295 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 46 (by decide)) (by decide) (by decide)
        rw [w0_enc_56]
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 47 (by decide)) (fitsNum_small 56 (by decide)) hpick
        apply rt_swap hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 48 (by decide))
        apply rt_1sub hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 49 (by decide)) (fitsNum_small (m + 1) (by omega)) (by rw [h1sub]; exact fitsNum_small m (by omega))
        rw [h1sub]
        apply rt_dup hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 0 (by decide))
        apply rt_not hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 1 (by decide)) (fitsNum_small m (by omega))
        rw [← hnextCop]; simp only [List.map_cons, List.cons_append]
        exact runsTo_refl _
      cases m with
      | zero =>
        have hcond : (Int.ofNat 0 == 0) = true := rfl
        simp only [hcond, ↓reduceIte] at hBody
        exact rt_cast_cost (c1 := 6 + 1) (by decide) (runsTo_trans hBody
          (runsTo_until_exit _ 295 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 2 (by decide)) rfl rfl mv2_toBool_one))
      | succ m' =>
        have hcond : (Int.ofNat (m' + 1) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hrec := ih ((ws.drop (49 + (m' + 1))).take (14 - (m' + 1))) (by omega) (by omega) rfl
        exact rt_cast_cost (c1 := 6 + 1 + 7 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody
          (runsTo_until_continue _ 295 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 2 (by decide)) rfl rfl mv2_toBool_zero)) hrec)
  have hPre : RunsTo 2
      { ops := mv2FnOps_81, ip := 294, codeSep := cs, stack := (ws.drop 7).map encodeScriptNum ++ frame7,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 296, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 14) :: ([].map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := .loop 295 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_smallInt 14 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 44 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c5 45 (by decide))
  have hpickRp : (encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7))[76]? = some rp := by
    rw [List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_right (by simp [hwsLen])]
    rw [show 75 - (((ws.drop 49).take 14).map encodeScriptNum).length = 61 by simp [hwsLen],
        List.getElem?_append_right (by simp [hwsLen])]
    rw [show 61 - ((ws.drop 7).map encodeScriptNum).length = 4 by simp [hwsLen]]; rfl
  have hPost : RunsTo 4
      { ops := mv2FnOps_81, ip := 303, codeSep := cs,
        stack := encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 307, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 0)))) (by decide)
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 3 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 4 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x4c]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 5 (by decide)) (by decide) (by decide)
    rw [w0_enc_76]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 6 (by decide)) (fitsNum_small 76 (by decide)) hpickRp
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre (hLoop 14 [] (by decide) (by decide) (by simp))) hPost)

private def w0DotShTerm (rSh eq6 : List EF3) (j : Nat) : EF3 :=
  let rj := rSh.getD j EF3.zero
  EF3.mul rj (EF3.add (EF3.mul rj (eq6.getD (63 - (2 * j + 2)) EF3.zero)) (eq6.getD (63 - (2 * j + 1)) EF3.zero))

private theorem fn81_loop3_dotSh (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (wit et bt gm rp r z : ByteArray) (rest alt : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6)
    (hrpSz : rp.size = 168) (hrpC : ∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) :
    let ws14 := (ws.drop 49).take 14
    let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (w0DotShTerm (decodeEF3List rp 7) eq6 j)) EF3.zero
    RunsTo 1239
      { ops := mv2FnOps_81, ip := 307, codeSep := cs,
        stack := rp :: encodeScriptNum 0 :: (ws14.map encodeScriptNum ++ (ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 350, codeSep := cs,
        stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := encodeEF3_24 dotSh :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let tail57 := (ws.drop 7).map encodeScriptNum ++ frame7
  let rSh := decodeEF3List rp 7
  have hlk3 := w0_lk_small htbl 3 0x03 mv2FnBody_3 (w0_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk4 := w0_lk_small htbl 4 0x04 mv2FnBody_4 (w0_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk11 := w0_lk_small htbl 11 0x0b mv2FnBody_11 (w0_enc_small 11 (by decide) (by decide)) mv2FnLookup_11
  have hlk16 := w0_lk_small htbl 16 0x10 mv2FnBody_16 (w0_enc_small 16 (by decide) (by decide)) mv2FnLookup_16
  have hact1 : executionIsActive (.loop 307 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (acc : Int), 1 ≤ k → k ≤ 7 → PackedBound (1 + (7 - k) * (3 * PNat * PNat)) acc →
      ∃ accFin : Int, PackedBound (1 + 7 * (3 * PNat * PNat)) accFin ∧
        unpack17 accFin = (List.range k).reverse.foldl (fun a j => EF3.add a (w0DotShTerm rSh eq6 j)) (unpack17 acc) ∧
        RunsTo (170 * k)
          { ops := mv2FnOps_81, ip := 308, codeSep := cs,
            stack := rp.extract 0 (24 * k) :: encodeScriptNum acc :: (((ws.drop (63 - 2 * k)).take (2 * k)).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 307 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 341, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accFin :: tail57,
            altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let rpCur := rp.extract 0 (24 * (m + 1))
      have hrpCurSz : rpCur.size = 24 * (m + 1) := by rw [ba_size_extract rp 0 (24 * (m + 1)) (by omega), hrpSz]; omega
      have hpreEq : rpCur.extract 0 (24 * m) = rp.extract 0 (24 * m) := by
        simpa only [Nat.zero_add] using ba_extract_extract rp 0 (24 * (m + 1)) 0 (24 * m) (by omega) (by omega)
      have htailEq : rpCur.extract (24 * m) (24 * (m + 1)) = rp.extract (24 * m) (24 * (m + 1)) := by
        have h := ba_extract_extract rp 0 (24 * (m + 1)) (24 * m) 24 (by omega) (by omega)
        simpa only [Nat.zero_add, show 24 * m + 24 = 24 * (m + 1) by omega] using h
      let a := decodeEF3_24 (rp.extract (24 * m) (24 * (m + 1)))
      have haC : a.canonical := hrpC m (by omega)
      have haEq : a = rSh.getD m EF3.zero := (w0_decodeEF3List_getD rp 7 m (by omega)).symm
      let idx0 := 63 - 2 * (m + 1)
      let w0 := ws.getD idx0 0; let w1 := ws.getD (idx0 + 1) 0
      have hw0Bd : PackedBound (7 * PNat) w0 := w0_ws_getD_bound ws _ hwsBd idx0 (by omega)
      have hw1Bd : PackedBound (7 * PNat) w1 := w0_ws_getD_bound ws _ hwsBd (idx0 + 1) (by omega)
      have htakeEq : (ws.drop idx0).take (2 * (m + 1)) = w0 :: w1 :: (ws.drop (63 - 2 * m)).take (2 * m) := by
        have hd0 := w0_ws_drop_eq_cons ws idx0 (by omega); have hd1 := w0_ws_drop_eq_cons ws (idx0 + 1) (by omega)
        rw [hd0, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.take_succ_cons, hd1, List.take_succ_cons, show idx0 + 1 + 1 = 63 - 2 * m by omega]
      obtain ⟨x0, x1, x2, hx0, hx1, hx2, hw0Eq⟩ := hw0Bd
      have h7lt : 7 * PNat < 128 * 256 ^ 16 := by decide
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have hu0 : unpack17 w0 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
        rw [hw0Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      let prod1 := mulCol17Pk (colsk a) (unpack17 w0)
      have hp1Bd := mv2_mulCol17Pk_packedBound a (unpack17 w0) haC (w0_unpack17_canon w0)
      have hmidP := w0_packedBound_add_unp hp1Bd hw1Bd (by decide)
      let mid := prod1 + w1
      obtain ⟨y0, y1, y2, hy0, hy1, hy2, hmidEq⟩ := hmidP.1
      have hmidLt : 3 * PNat * PNat + 7 * PNat < 128 * 256 ^ 16 := by decide
      have huMid : unpack17 mid = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
        dsimp only [mid]; rw [hmidEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      let prod2 := mulCol17Pk (colsk a) (unpack17 mid)
      have hp2Bd := mv2_mulCol17Pk_packedBound a (unpack17 mid) haC (w0_unpack17_canon mid)
      have haccMle : 3 * PNat * PNat + (1 + (7 - (m + 1)) * (3 * PNat * PNat)) ≤ 128 * 256 ^ 16 := by
        have h1 : 1 + 7 * (3 * PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
        have h2 : (7 - (m + 1)) * (3 * PNat * PNat) ≤ 6 * (3 * PNat * PNat) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hacc'P := w0_packedBound_add_unp hp2Bd haccBd haccMle
      have hacc'Bd : PackedBound (1 + (7 - m) * (3 * PNat * PNat)) (prod2 + acc) := by
        refine packedBound_mono ?_ hacc'P.1
        have : (7 - m) * (3 * PNat * PNat) = 3 * PNat * PNat + (7 - (m + 1)) * (3 * PNat * PNat) := by
          rw [show 7 - m = 1 + (7 - (m + 1)) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hunpAcc' : unpack17 (prod2 + acc) = EF3.add (unpack17 acc) (w0DotShTerm rSh eq6 m) := by
        rw [hacc'P.2, w0_ef3_add_comm, unpack17_mulCol17Pk a (unpack17 mid) haC (w0_unpack17_canon mid)]
        rw [hmidP.2]
        rw [unpack17_mulCol17Pk a (unpack17 w0) haC (w0_unpack17_canon w0)]
        dsimp only [w0, w1, w0DotShTerm]
        rw [w0_ws_getD_unpack ws eq6 hwsMap idx0 (by omega), w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 1) (by omega),
            haEq, show idx0 + 1 = 63 - (2 * m + 1) by omega, show idx0 = 63 - (2 * m + 2) by omega]
      have hsub24 : Int.ofNat (rp.extract 0 (24 * (m + 1))).data.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
        change Int.ofNat rpCur.size - Int.ofNat 24 = Int.ofNat (24 * m); rw [hrpCurSz]; simp only [Int.ofNat_eq_coe]; omega
      have hremSz : (rp.extract 0 (24 * m)).data.size = 24 * m := by
        change (rp.extract 0 (24 * m)).size = 24 * m; rw [ba_size_extract rp 0 (24 * m) (by omega), hrpSz]; omega
      have hBody : RunsTo 169
          { ops := mv2FnOps_81, ip := 308, codeSep := cs,
            stack := rpCur :: encodeScriptNum acc :: (((ws.drop idx0).take (2 * (m + 1))).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 307 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 340, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) :: rp.extract 0 (24 * m) ::
                     encodeScriptNum (prod2 + acc) :: (((ws.drop (63 - 2 * m)).take (2 * m)).map encodeScriptNum ++ tail57),
            altStack := alt, controlStack := .loop 307 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [htakeEq]; simp only [List.map_cons, List.cons_append]
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 61 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))) (by decide)
        apply rt_size hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 8 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 9 (by decide)) (by decide) (by decide)
        rw [w0_enc_24]
        apply rt_sub hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 10 (by decide)) (fitsNum_small _ (by change rpCur.size < 256 ^ 10; omega)) (fitsNum_small 24 (by decide)) (by rw [hsub24]; exact fitsNum_small _ (by omega))
        rw [hsub24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 11 (by decide)) (fitsNum_small _ (by omega)) (by omega)
        rw [hrpCurSz, hpreEq, htailEq]
        apply rt_swap hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 12 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 13 (by decide))
        apply rt_swap hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 14 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 15 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 16 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 17 (by decide)) hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, rp.extract (24 * m) (24 * (m + 1)), _, by rw [ba_size_extract rp _ _ (by omega), hrpSz]; omega, rfl, rfl⟩
        apply rt_smallInt 16 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 18 (by decide))
        apply rt_invoke cert_mv2_fn16_COLSK hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 19 (by decide)) hlk16 decode_mv2FnBody_16
          ⟨hcfg, htbl, rfl, rfl, rfl, a, _, haC, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 20 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 21 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 22 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 23 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 24 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 25 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 6 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 26 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 27 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 11 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 28 (by decide))
        apply rt_invoke cert_mv2_fn11_MUL_COL17_PK hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 29 (by decide)) hlk11 decode_mv2FnBody_11
          ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, _, haC, by omega, by omega, by omega, by rw [← hw0Eq], rfl⟩
        rw [← hu0]
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 30 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 31 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 32 (by decide)) (packedBound_fitsNum (by decide) hp1Bd)
          (packedBound_fitsNum (by decide) hw1Bd) (packedBound_fitsNum (by decide) hmidP.1)
        apply rt_smallInt 11 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 33 (by decide))
        apply rt_invoke cert_mv2_fn11_MUL_COL17_PK hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 34 (by decide)) hlk11 decode_mv2FnBody_11
          ⟨hcfg, rfl, rfl, rfl, a, y0, y1, y2, _, haC, by omega, by omega, by omega, by rw [← hmidEq], rfl⟩
        rw [← huMid]
        apply rt_fromAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 35 (by decide))
        apply rt_add hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 36 (by decide)) (packedBound_fitsNum (by decide) hp2Bd)
          (packedBound_fitsNum (by omega) haccBd) (packedBound_fitsNum (by omega) hacc'P.1)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 37 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 38 (by decide))
        rw [hremSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 39 (by decide)) (fitsNum_small (24 * m) (by omega))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hemp : rp.extract 0 0 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (rp.extract 0 0).size = 0; rw [ba_size_extract rp 0 0 (by decide)]; omega
          · intro i hi; change i < (rp.extract 0 0).size at hi; rw [ba_size_extract rp 0 0 (by decide)] at hi; omega
        have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
        simp only [hcond, ↓reduceIte, Nat.mul_zero, hemp] at hBody
        refine ⟨prod2 + acc, by simpa using hacc'Bd, ?_, rt_cast_cost (c1 := 169 + 1) (by decide) (runsTo_trans hBody ?_)⟩
        · simp only [show List.range 1 = [0] from rfl, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]; exact hunpAcc'
        · exact runsTo_until_exit _ 307 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 40 (by decide)) rfl rfl mv2_toBool_one
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (prod2 + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, rt_cast_cost (c1 := 169 + 1 + 170 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)⟩
        · rw [hFinUnp, hunpAcc']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
        · exact runsTo_until_continue _ 307 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 40 (by decide)) rfl rfl mv2_toBool_zero
  have hBegin : RunsTo 1
      { ops := mv2FnOps_81, ip := 307, codeSep := cs, stack := rp :: encodeScriptNum 0 :: (((ws.drop 49).take 14).map encodeScriptNum ++ tail57),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 308, codeSep := cs, stack := rp.extract 0 (24 * 7) :: encodeScriptNum 0 :: (((ws.drop (63 - 2 * 7)).take (2 * 7)).map encodeScriptNum ++ tail57),
        altStack := alt, controlStack := .loop 307 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show rp.extract 0 (24 * 7) = rp from w0_ba_extract_full rp 168 hrpSz]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 7 (by decide))
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 7 0 (by decide) (by decide) (by simpa using w0_packedBound_zero)
  have hFinEq : unpack17 accFin = (List.range 7).foldl (fun a j => EF3.add a (w0DotShTerm rSh eq6 j)) EF3.zero := by
    rw [hFinUnp, w0_unpack17_zero]; exact w0_foldl_ef3_add_rev (w0DotShTerm rSh eq6) (fun _ => mv2_ef3_mul_canon _ _) (List.range 7)
  have hpickR : (encodeScriptNum 0 :: tail57)[63]? = some r := by
    change ((ws.drop 7).map encodeScriptNum ++ frame7)[62]? = some r
    rw [List.getElem?_append_right (by simp [hwsLen]), show 62 - ((ws.drop 7).map encodeScriptNum).length = 5 by simp [hwsLen]]; rfl
  have hPost : RunsTo 48
      { ops := mv2FnOps_81, ip := 341, codeSep := cs, stack := ByteArray.empty :: encodeScriptNum accFin :: tail57,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 350, codeSep := cs, stack := r :: encodeScriptNum 0 :: tail57,
        altStack := encodeEF3_24 (unpack17 accFin) :: alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (21 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + 0)))))))) (by decide)
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 41 (by decide))
    apply w0_unpkSk_bound hcfg htbl hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 42 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 43 (by decide)) (by decide) hFinBd
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 44 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 45 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, w0_unpack17_canon accFin, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 46 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 47 (by decide)) (by decide) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 48 (by decide)) (by decide) (by decide)
    rw [w0_enc_63]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c6 49 (by decide)) (fitsNum_small 63 (by decide)) hpickR
    exact runsTo_refl _
  rw [hFinEq] at hPost; rw [List.append_assoc]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

private def w0DotZcTerm (rZc eq6 : List EF3) (j : Nat) : EF3 :=
  let rj := rZc.getD j EF3.zero
  let poly := [8, 7, 6, 5, 4, 3, 2, 1].foldl (fun h d => EF3.add (EF3.mul rj h) (eq6.getD (63 - (8 * j + d)) EF3.zero)) EF3.zero
  EF3.mul rj poly

set_option maxHeartbeats 800000 in
private theorem fn81_loop4_dotZc (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ws : List Int) (eq6 : List EF3)
    (wit et bt gm rp r z dotShB sumShB eq0B sumZcB : ByteArray) (rest altOut : List ByteArray)
    (hwsLen : ws.length = 64) (hwsBd : ∀ w ∈ ws, PackedBound (7 * PNat) w)
    (hwsMap : ws.map unpack17 = eq6) (hcanEq : ∀ i, (eq6.getD i EF3.zero).canonical)
    (hrSz : r.size = 168) (hrC : ∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) :
    let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (w0DotZcTerm (decodeEF3List r 7) eq6 j)) EF3.zero
    RunsTo 2922
      { ops := mv2FnOps_81, ip := 350, codeSep := cs,
        stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ wit :: et :: bt :: gm :: rp :: r :: z :: rest),
        altStack := dotShB :: sumShB :: eq0B :: sumZcB :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 474, codeSep := cs,
        stack := sumZcB :: eq0B :: sumShB :: dotShB :: encodeEF3_24 dotZc :: wit :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let frame7 := wit :: et :: bt :: gm :: rp :: r :: z :: rest
  let alt4 := dotShB :: sumShB :: eq0B :: sumZcB :: altOut
  let rZc := decodeEF3List r 7
  have hlk3 := w0_lk_small htbl 3 0x03 mv2FnBody_3 (w0_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk4 := w0_lk_small htbl 4 0x04 mv2FnBody_4 (w0_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk11 := w0_lk_small htbl 11 0x0b mv2FnBody_11 (w0_enc_small 11 (by decide) (by decide)) mv2FnLookup_11
  have hlk16 := w0_lk_small htbl 16 0x10 mv2FnBody_16 (w0_enc_small 16 (by decide) (by decide)) mv2FnLookup_16
  have hact1 : executionIsActive (.loop 350 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hLoop : ∀ (k : Nat) (acc : Int), 1 ≤ k → k ≤ 7 → PackedBound (1 + (7 - k) * (3 * PNat * PNat)) acc →
      ∃ accFin : Int, PackedBound (1 + 7 * (3 * PNat * PNat)) accFin ∧
        unpack17 accFin = (List.range k).reverse.foldl (fun a j => EF3.add a (w0DotZcTerm rZc eq6 j)) (unpack17 acc) ∧
        RunsTo (410 * k)
          { ops := mv2FnOps_81, ip := 351, codeSep := cs,
            stack := r.extract 0 (24 * k) :: encodeScriptNum acc :: ((ws.drop (63 - 8 * k)).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 350 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 462, codeSep := cs,
            stack := ByteArray.empty :: encodeScriptNum accFin :: encodeScriptNum (ws.getD 63 0) :: frame7,
            altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro acc _ hm haccBd
      let rCur := r.extract 0 (24 * (m + 1))
      have hrCurSz : rCur.size = 24 * (m + 1) := by rw [ba_size_extract r 0 (24 * (m + 1)) (by omega), hrSz]; omega
      have hpreEq : rCur.extract 0 (24 * m) = r.extract 0 (24 * m) := by
        simpa only [Nat.zero_add] using ba_extract_extract r 0 (24 * (m + 1)) 0 (24 * m) (by omega) (by omega)
      have htailEq : rCur.extract (24 * m) (24 * (m + 1)) = r.extract (24 * m) (24 * (m + 1)) := by
        have h := ba_extract_extract r 0 (24 * (m + 1)) (24 * m) 24 (by omega) (by omega)
        simpa only [Nat.zero_add, show 24 * m + 24 = 24 * (m + 1) by omega] using h
      let a := decodeEF3_24 (r.extract (24 * m) (24 * (m + 1)))
      have haC : a.canonical := hrC m (by omega)
      have haEq : a = rZc.getD m EF3.zero := (w0_decodeEF3List_getD r 7 m (by omega)).symm
      let idx0 := 63 - 8 * (m + 1)
      let w0 := ws.getD idx0 0; let w1 := ws.getD (idx0 + 1) 0; let w2 := ws.getD (idx0 + 2) 0; let w3 := ws.getD (idx0 + 3) 0
      let w4 := ws.getD (idx0 + 4) 0; let w5 := ws.getD (idx0 + 5) 0; let w6 := ws.getD (idx0 + 6) 0; let w7 := ws.getD (idx0 + 7) 0
      have hwBd_0 : PackedBound (7 * PNat) w0 := w0_ws_getD_bound ws _ hwsBd idx0 (by omega)
      have hwBd_1 : PackedBound (7 * PNat) w1 := w0_ws_getD_bound ws _ hwsBd (idx0 + 1) (by omega)
      have hwBd_2 : PackedBound (7 * PNat) w2 := w0_ws_getD_bound ws _ hwsBd (idx0 + 2) (by omega)
      have hwBd_3 : PackedBound (7 * PNat) w3 := w0_ws_getD_bound ws _ hwsBd (idx0 + 3) (by omega)
      have hwBd_4 : PackedBound (7 * PNat) w4 := w0_ws_getD_bound ws _ hwsBd (idx0 + 4) (by omega)
      have hwBd_5 : PackedBound (7 * PNat) w5 := w0_ws_getD_bound ws _ hwsBd (idx0 + 5) (by omega)
      have hwBd_6 : PackedBound (7 * PNat) w6 := w0_ws_getD_bound ws _ hwsBd (idx0 + 6) (by omega)
      have hwBd_7 : PackedBound (7 * PNat) w7 := w0_ws_getD_bound ws _ hwsBd (idx0 + 7) (by omega)
      have hdropEq : ws.drop idx0 = w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: ws.drop (63 - 8 * m) := by
        have d0 := w0_ws_drop_eq_cons ws idx0 (by omega); have d1 := w0_ws_drop_eq_cons ws (idx0 + 1) (by omega)
        have d2 := w0_ws_drop_eq_cons ws (idx0 + 2) (by omega); have d3 := w0_ws_drop_eq_cons ws (idx0 + 3) (by omega)
        have d4 := w0_ws_drop_eq_cons ws (idx0 + 4) (by omega); have d5 := w0_ws_drop_eq_cons ws (idx0 + 5) (by omega)
        have d6 := w0_ws_drop_eq_cons ws (idx0 + 6) (by omega); have d7 := w0_ws_drop_eq_cons ws (idx0 + 7) (by omega)
        rw [d0, d1, d2, d3, d4, d5, d6, d7, show idx0 + 7 + 1 = 63 - 8 * m by omega]
      obtain ⟨x0, x1, x2, hx0, hx1, hx2, hw0Eq⟩ := hwBd_0
      have h7lt : 7 * PNat < 128 * 256 ^ 16 := by decide
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have hu0 : unpack17 w0 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
        rw [hw0Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      have hM1 : 3 * PNat * PNat + 7 * PNat ≤ 128 * 256 ^ 16 := by decide
      have hM2 := hM1; have hM3 := hM1; have hM4 := hM1; have hM5 := hM1; have hM6 := hM1
      let step := fun (cur nxt : Int) => mulCol17Pk (colsk a) (unpack17 cur) + nxt
      let v1 := step w0 w1; let v2 := step v1 w2; let v3 := step v2 w3; let v4 := step v3 w4
      let v5 := step v4 w5; let v6 := step v5 w6; let v7 := step v6 w7
      have hp_0 := mv2_mulCol17Pk_packedBound a (unpack17 w0) haC (w0_unpack17_canon w0)
      have hP1 := w0_packedBound_add_unp hp_0 hwBd_1 hM1; have hbd_1 := hP1.1
      have hp_1 := mv2_mulCol17Pk_packedBound a (unpack17 v1) haC (w0_unpack17_canon v1)
      have hP2 := w0_packedBound_add_unp hp_1 hwBd_2 hM1; have hbd_2 := hP2.1
      have hp_2 := mv2_mulCol17Pk_packedBound a (unpack17 v2) haC (w0_unpack17_canon v2)
      have hP3 := w0_packedBound_add_unp hp_2 hwBd_3 hM1; have hbd_3 := hP3.1
      have hp_3 := mv2_mulCol17Pk_packedBound a (unpack17 v3) haC (w0_unpack17_canon v3)
      have hP4 := w0_packedBound_add_unp hp_3 hwBd_4 hM1; have hbd_4 := hP4.1
      have hp_4 := mv2_mulCol17Pk_packedBound a (unpack17 v4) haC (w0_unpack17_canon v4)
      have hP5 := w0_packedBound_add_unp hp_4 hwBd_5 hM1; have hbd_5 := hP5.1
      have hp_5 := mv2_mulCol17Pk_packedBound a (unpack17 v5) haC (w0_unpack17_canon v5)
      have hP6 := w0_packedBound_add_unp hp_5 hwBd_6 hM1; have hbd_6 := hP6.1
      have hp_6 := mv2_mulCol17Pk_packedBound a (unpack17 v6) haC (w0_unpack17_canon v6)
      have hP7 := w0_packedBound_add_unp hp_6 hwBd_7 hM1; have hbd_7 := hP7.1
      obtain ⟨z0, z1, z2, hz0, hz1, hz2, hv7Eq⟩ := hbd_7
      have huv7 : unpack17 v7 = ⟨Int.ofNat z0 % P, Int.ofNat z1 % P, Int.ofNat z2 % P⟩ := by
        dsimp only [v7, step]; rw [hv7Eq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
      let prodF := mulCol17Pk (colsk a) (unpack17 v7)
      have hpF := mv2_mulCol17Pk_packedBound a (unpack17 v7) haC (w0_unpack17_canon v7)
      have haccMle : 3 * PNat * PNat + (1 + (7 - (m + 1)) * (3 * PNat * PNat)) ≤ 128 * 256 ^ 16 := by
        have h1 : 1 + 7 * (3 * PNat * PNat) ≤ 128 * 256 ^ 16 := by decide
        have h2 : (7 - (m + 1)) * (3 * PNat * PNat) ≤ 6 * (3 * PNat * PNat) := Nat.mul_le_mul_right _ (by omega)
        omega
      have hacc'P := w0_packedBound_add_unp hpF haccBd haccMle
      have hacc'Bd : PackedBound (1 + (7 - m) * (3 * PNat * PNat)) (prodF + acc) := by
        refine packedBound_mono ?_ hacc'P.1
        have : (7 - m) * (3 * PNat * PNat) = 3 * PNat * PNat + (7 - (m + 1)) * (3 * PNat * PNat) := by
          rw [show 7 - m = 1 + (7 - (m + 1)) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hunpAcc' : unpack17 (prodF + acc) = EF3.add (unpack17 acc) (w0DotZcTerm rZc eq6 m) := by
        rw [hacc'P.2, w0_ef3_add_comm]
        apply congrArg (EF3.add (unpack17 acc))
        dsimp only [prodF]; rw [unpack17_mulCol17Pk a (unpack17 v7) haC (w0_unpack17_canon v7)]
        dsimp only [v7, v6, v5, v4, v3, v2, v1, step]
        rw [hP7.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _),
            hP6.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _),
            hP5.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _),
            hP4.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _),
            hP3.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _),
            hP2.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _),
            hP1.2, unpack17_mulCol17Pk a _ haC (w0_unpack17_canon _)]
        dsimp only [w0, w1, w2, w3, w4, w5, w6, w7, w0DotZcTerm]
        simp only [List.foldl_cons, List.foldl_nil]
        rw [haEq, w0_ws_getD_unpack ws eq6 hwsMap idx0 (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 1) (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 2) (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 3) (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 4) (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 5) (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 6) (by omega),
            w0_ws_getD_unpack ws eq6 hwsMap (idx0 + 7) (by omega),
            show idx0 + 7 = 63 - (8 * m + 1) by omega, show idx0 + 6 = 63 - (8 * m + 2) by omega,
            show idx0 + 5 = 63 - (8 * m + 3) by omega, show idx0 + 4 = 63 - (8 * m + 4) by omega,
            show idx0 + 3 = 63 - (8 * m + 5) by omega, show idx0 + 2 = 63 - (8 * m + 6) by omega,
            show idx0 + 1 = 63 - (8 * m + 7) by omega, show idx0 = 63 - (8 * m + 8) by omega]
        have hm0 : EF3.mul (rZc.getD m EF3.zero) EF3.zero = EF3.zero := by
          unfold EF3.mul EF3.zero; simp
        rw [hm0, w0_ef3_zero_add _ (hcanEq _)]
      have hsub24 : Int.ofNat (r.extract 0 (24 * (m + 1))).data.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
        change Int.ofNat rCur.size - Int.ofNat 24 = Int.ofNat (24 * m); rw [hrCurSz]; simp only [Int.ofNat_eq_coe]; omega
      have hremSz : (r.extract 0 (24 * m)).data.size = 24 * m := by
        change (r.extract 0 (24 * m)).size = 24 * m; rw [ba_size_extract r 0 (24 * m) (by omega), hrSz]; omega
      have hBody : RunsTo 409
          { ops := mv2FnOps_81, ip := 351, codeSep := cs,
            stack := rCur :: encodeScriptNum acc :: ((ws.drop idx0).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 350 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_81, ip := 461, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) :: r.extract 0 (24 * m) ::
                     encodeScriptNum (prodF + acc) :: ((ws.drop (63 - 8 * m)).map encodeScriptNum ++ frame7),
            altStack := alt4, controlStack := .loop 350 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [hdropEq]; simp only [List.map_cons, List.cons_append]
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 61 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 27 + (1 + (1 + (1 + (40 + (40 + (40 + (40 + (40 + (40 + (1 + (1 + 27 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_size hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 1 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 2 (by decide)) (by decide) (by decide)
        rw [w0_enc_24]
        apply rt_sub hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 3 (by decide)) (fitsNum_small _ (by change rCur.size < 256 ^ 10; omega)) (fitsNum_small 24 (by decide)) (by rw [hsub24]; exact fitsNum_small _ (by omega))
        rw [hsub24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 4 (by decide)) (fitsNum_small _ (by omega)) (by omega)
        rw [hrCurSz, hpreEq, htailEq]
        apply rt_swap hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 5 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 6 (by decide))
        apply rt_swap hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 7 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 8 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 9 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 10 (by decide)) hlk4 decode_mv2FnBody_4
          ⟨hcfg, htbl, rfl, rfl, rfl, r.extract (24 * m) (24 * (m + 1)), _, by rw [ba_size_extract r _ _ (by omega), hrSz]; omega, rfl, rfl⟩
        apply rt_smallInt 16 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 11 (by decide))
        apply rt_invoke cert_mv2_fn16_COLSK hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 12 (by decide)) hlk16 decode_mv2FnBody_16
          ⟨hcfg, htbl, rfl, rfl, rfl, a, _, haC, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 13 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 14 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 15 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 16 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 17 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 18 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_smallInt 6 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 19 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 20 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 11 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 21 (by decide))
        apply rt_invoke cert_mv2_fn11_MUL_COL17_PK hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 22 (by decide)) hlk11 decode_mv2FnBody_11
          ⟨hcfg, rfl, rfl, rfl, a, x0, x1, x2, _, haC, by omega, by omega, by omega, by rw [← hw0Eq], rfl⟩
        rw [← hu0]
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 23 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 24 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 25 (by decide)) (packedBound_fitsNum (by decide) hp_0)
          (packedBound_fitsNum (by decide) hwBd_1) (packedBound_fitsNum (by decide) hbd_1)
        apply w0_dotZc_hornerStep hcfg htbl hact1 hlk11
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 26 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 27 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 28 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 29 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 30 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 31 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 32 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 33 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 34 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 35 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 36 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 37 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 38 (by decide))
          haC hM1 hbd_1 hwBd_2
        apply w0_dotZc_hornerStep hcfg htbl hact1 hlk11
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 39 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 40 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 41 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 42 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 43 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 44 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 45 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 46 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 47 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 48 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 49 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 0 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 1 (by decide))
          haC hM2 hbd_2 hwBd_3
        apply w0_dotZc_hornerStep hcfg htbl hact1 hlk11
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 2 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 3 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 4 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 5 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 6 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 7 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 8 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 9 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 10 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 11 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 12 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 13 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 14 (by decide))
          haC hM3 hbd_3 hwBd_4
        apply w0_dotZc_hornerStep hcfg htbl hact1 hlk11
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 15 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 16 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 17 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 18 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 19 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 20 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 21 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 22 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 23 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 24 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 25 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 26 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 27 (by decide))
          haC hM4 hbd_4 hwBd_5
        apply w0_dotZc_hornerStep hcfg htbl hact1 hlk11
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 28 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 29 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 30 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 31 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 32 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 33 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 34 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 35 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 36 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 37 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 38 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 39 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 40 (by decide))
          haC hM5 hbd_5 hwBd_6
        apply w0_dotZc_hornerStep hcfg htbl hact1 hlk11
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 41 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 42 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 43 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 44 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 45 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 46 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 47 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 48 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c8 49 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 0 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 1 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 2 (by decide))
          (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 3 (by decide))
          haC hM6 hbd_6 hwBd_7
        apply rt_smallInt 11 hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 4 (by decide))
        apply rt_invoke cert_mv2_fn11_MUL_COL17_PK hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 5 (by decide)) hlk11 decode_mv2FnBody_11
          ⟨hcfg, rfl, rfl, rfl, a, z0, z1, z2, _, haC, by omega, by omega, by omega, by rw [← hv7Eq], rfl⟩
        rw [← huv7]
        apply rt_fromAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 6 (by decide))
        apply rt_add hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 7 (by decide)) (packedBound_fitsNum (by decide) hpF)
          (packedBound_fitsNum (by omega) haccBd) (packedBound_fitsNum (by omega) hacc'P.1)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 8 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 9 (by decide))
        rw [hremSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 10 (by decide)) (fitsNum_small (24 * m) (by omega))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hemp : r.extract 0 0 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (r.extract 0 0).size = 0; rw [ba_size_extract r 0 0 (by decide)]; omega
          · intro i hi; change i < (r.extract 0 0).size at hi; rw [ba_size_extract r 0 0 (by decide)] at hi; omega
        have hdrop63 : ws.drop 63 = [ws.getD 63 0] := by
          have h := w0_ws_drop_eq_cons ws 63 (by omega); rw [h, List.drop_of_length_le (by omega)]
        have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
        simp only [hcond, ↓reduceIte, Nat.mul_zero, Nat.sub_zero, hemp, hdrop63, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hBody
        refine ⟨prodF + acc, by simpa using hacc'Bd, ?_, rt_cast_cost (c1 := 409 + 1) (by decide) (runsTo_trans hBody ?_)⟩
        · simp only [show List.range 1 = [0] from rfl, List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil]; exact hunpAcc'
        · exact runsTo_until_exit _ 350 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 11 (by decide)) rfl rfl mv2_toBool_one
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have ⟨accFin, hFinBd, hFinUnp, hRec⟩ := ih (prodF + acc) (by omega) (by omega) hacc'Bd
        refine ⟨accFin, hFinBd, ?_, rt_cast_cost (c1 := 409 + 1 + 410 * (m' + 1)) (by omega) (runsTo_trans (runsTo_trans hBody ?_) hRec)⟩
        · rw [hFinUnp, hunpAcc']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
        · exact runsTo_until_continue _ 350 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 11 (by decide)) rfl rfl mv2_toBool_zero
  have hBegin : RunsTo 1
      { ops := mv2FnOps_81, ip := 350, codeSep := cs, stack := r :: encodeScriptNum 0 :: ((ws.drop 7).map encodeScriptNum ++ frame7),
        altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 351, codeSep := cs, stack := r.extract 0 (24 * 7) :: encodeScriptNum 0 :: ((ws.drop (63 - 8 * 7)).map encodeScriptNum ++ frame7),
        altStack := alt4, controlStack := .loop 350 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show r.extract 0 (24 * 7) = r from w0_ba_extract_full r 168 hrSz]
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c7 0 (by decide))
  have ⟨accFin, hFinBd, hFinUnp, hMain⟩ := hLoop 7 0 (by decide) (by decide) (by simpa using w0_packedBound_zero)
  have hFinEq : unpack17 accFin = (List.range 7).foldl (fun a j => EF3.add a (w0DotZcTerm rZc eq6 j)) EF3.zero := by
    rw [hFinUnp, w0_unpack17_zero]; exact w0_foldl_ef3_add_rev (w0DotZcTerm rZc eq6) (fun _ => mv2_ef3_mul_canon _ _) (List.range 7)
  have hPost : RunsTo 51
      { ops := mv2FnOps_81, ip := 462, codeSep := cs, stack := ByteArray.empty :: encodeScriptNum accFin :: encodeScriptNum (ws.getD 63 0) :: frame7,
        altStack := alt4, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 474, codeSep := cs,
        stack := sumZcB :: eq0B :: sumShB :: dotShB :: encodeEF3_24 (unpack17 accFin) :: frame7,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (21 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 12 (by decide))
    apply w0_unpkSk_bound hcfg htbl hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 13 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 14 (by decide)) (by decide) hFinBd
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 15 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 16 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 17 (by decide))
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 18 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 19 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, unpack17 accFin, _, w0_unpack17_canon accFin, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 20 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 21 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 22 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 23 (by decide))
    exact runsTo_refl _
  rw [hFinEq] at hPost
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hBegin hMain) hPost)

/-! ## Section 5: Straight-Line Phases 4, 5a, 5b, 6a, 6b (ops 474..788) & Master `cert_mv2_fn81_EVAL_W0` -/

private theorem fn81_phases456 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (sumZc eq0 sumSh dotSh dotZc witVal : EF3)
    (hsumZcC : sumZc.canonical) (heq0C : eq0.canonical) (hsumShC : sumSh.canonical)
    (hdotShC : dotSh.canonical) (hdotZcC : dotZc.canonical) (hwitC : witVal.canonical)
    (et bt gm rp r z : ByteArray) (rest altOut : List ByteArray)
    (hzSz : z.size = 312) (hetSz : et.size = 24)
    (hzC : ∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetC : (decodeEF3_24 et).canonical) :
    let getZ i := (decodeEF3List z 13).getD i EF3.zero
    let eta := decodeEF3_24 et
    let eta2 := EF3.sq eta; let eta3 := EF3.mul eta2 eta; let eta4 := EF3.mul eta3 eta; let eta5 := EF3.mul eta4 eta
    let zcMask := EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2) (EF3.mul (EF3.add eq0 dotZc) eta3)
    let shMask := EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)
    let libraCore := EF3.add (EF3.mul zcMask (EF3.oneMinus (getZ 12))) (EF3.mul shMask (getZ 12))
    let libraScaled := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))) (getZ 0)
    let u := EF3.oneMinus (getZ 1); let v := EF3.oneMinus (getZ 2); let uv := EF3.mul u v
    let laneW := EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.sub v uv)) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))
    let res := EF3.add (EF3.mul libraScaled laneW) witVal
    RunsTo 2341
      { ops := mv2FnOps_81, ip := 474, codeSep := cs,
        stack := encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh :: encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 789, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := w0_lk_small htbl 1 0x01 mv2FnBody_1 (w0_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := w0_lk_small htbl 2 0x02 mv2FnBody_2 (w0_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk3 := w0_lk_small htbl 3 0x03 mv2FnBody_3 (w0_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk5 := w0_lk_small htbl 5 0x05 mv2FnBody_5 (w0_enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk6 := w0_lk_small htbl 6 0x06 mv2FnBody_6 (w0_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk13 := w0_lk_small htbl 13 0x0d mv2FnBody_13 (w0_enc_small 13 (by decide) (by decide)) mv2FnLookup_13
  have hlk18 := mv2FnLookup_of_hasTable htbl mv2FnLookup_18
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  have hgetZC : ∀ i < 13, (getZ i).canonical := fun i hi => by
    dsimp only [getZ]; rw [w0_decodeEF3List_getD z 13 i hi]; exact hzC i hi
  let eta := decodeEF3_24 et
  let eta2 := EF3.sq eta; let eta3 := EF3.mul eta2 eta; let eta4 := EF3.mul eta3 eta; let eta5 := EF3.mul eta4 eta
  have heta2C : eta2.canonical := mv2_ef3_mul_canon _ _
  have heta3C : eta3.canonical := mv2_ef3_mul_canon _ _
  have heta4C : eta4.canonical := mv2_ef3_mul_canon _ _
  have heta5C : eta5.canonical := mv2_ef3_mul_canon _ _
  let etas := encodeEF3_24 eta2 ++ (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5))
  have hetasSz : etas.size = 96 := by simp [etas, mv2_ba_size_append, encodeEF3_24_size]
  have hetas_0 : decodeEF3_24 (etas.extract 0 24) = eta2 := by
    rw [mv2_ba_extract_append_left _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta2C]
  have hetas_1 : decodeEF3_24 (etas.extract 24 48) = eta3 := by
    have h1 := ba_extract_extract etas 24 96 0 24 (by decide) (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd] at h1
    rw [← h1, show (96 : Nat) = etas.size from hetasSz.symm, mv2_ba_extract_append_right _ _ (encodeEF3_24_size _),
        mv2_ba_extract_append_left _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta3C]
  have hetas_2 : decodeEF3_24 (etas.extract 48 72) = eta4 := by
    have h1 := ba_extract_extract etas 24 96 24 24 (by decide) (by decide)
    simp only [Nat.reduceAdd] at h1
    rw [← h1, show (96 : Nat) = etas.size from hetasSz.symm, mv2_ba_extract_append_right _ _ (encodeEF3_24_size _)]
    have h2 := ba_extract_extract (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)) 24 72 0 24 (by decide) (by decide)
    simp only [Nat.add_zero, Nat.reduceAdd] at h2
    rw [← h2, show (72 : Nat) = (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)).size by simp [mv2_ba_size_append, encodeEF3_24_size],
        mv2_ba_extract_append_right _ _ (encodeEF3_24_size _), mv2_ba_extract_append_left _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta4C]
  have hetas_3 : decodeEF3_24 (etas.extract 72 96) = eta5 := by
    have h1 := ba_extract_extract etas 24 96 48 24 (by decide) (by decide)
    simp only [Nat.reduceAdd] at h1
    rw [← h1, show (96 : Nat) = etas.size from hetasSz.symm, mv2_ba_extract_append_right _ _ (encodeEF3_24_size _)]
    have h2 := ba_extract_extract (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)) 24 72 24 24 (by decide) (by decide)
    simp only [Nat.reduceAdd] at h2
    rw [← h2, show (72 : Nat) = (encodeEF3_24 eta3 ++ (encodeEF3_24 eta4 ++ encodeEF3_24 eta5)).size by simp [mv2_ba_size_append, encodeEF3_24_size],
        mv2_ba_extract_append_right _ _ (encodeEF3_24_size _)]
    rw [show (48 : Nat) = (encodeEF3_24 eta4 ++ encodeEF3_24 eta5).size by simp [mv2_ba_size_append, encodeEF3_24_size],
        mv2_ba_extract_append_right _ _ (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ heta5C]
  let zcPart := EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2) (EF3.mul (EF3.add eq0 dotZc) eta3)) (EF3.oneMinus (getZ 12))
  have hzcPartC : zcPart.canonical := mv2_ef3_mul_canon _ _
  let libraCore := EF3.add zcPart (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)) (getZ 12))
  have hlibraCoreC : libraCore.canonical := mv2_ef3_add_canon _ _
  let libraScaled := EF3.mul (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))) (getZ 0)
  have hlibraScaledC : libraScaled.canonical := mv2_ef3_mul_canon _ _
  let u := EF3.oneMinus (getZ 1); let v := EF3.oneMinus (getZ 2); let uv := EF3.mul u v; let d1 := EF3.sub v uv
  have huC : u.canonical := mv2_ef3_sub_canon _ _; have huvC : uv.canonical := mv2_ef3_mul_canon _ _; have hd1C : d1.canonical := mv2_ef3_sub_canon _ _
  let baseStk := encodeEF3_24 sumZc :: encodeEF3_24 eq0 :: encodeEF3_24 sumSh :: encodeEF3_24 dotSh :: encodeEF3_24 dotZc :: encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest
  have hP4 : RunsTo 447
      { ops := mv2FnOps_81, ip := 474, codeSep := cs, stack := baseStk, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 540, codeSep := cs, stack := etas :: baseStk, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 24 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 25 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 26 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 28 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 29 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 30 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, eta, _, hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 31 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 32 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 34 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 35 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 36 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 37 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 38 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.sq eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 39 (by decide))
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 40 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 41 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 42 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 43 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 44 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 45 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 46 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq eta), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 47 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 48 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c9 49 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 0 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 3 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 4 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.sq eta) eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 5 (by decide))
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 7 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 8 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 10 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 11 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 12 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.sq eta) eta), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 13 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 14 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 15 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 16 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 17 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 18 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 19 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 20 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq eta) eta) eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 21 (by decide))
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 22 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 23 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 24 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 25 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 26 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, et, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_ba_extract_full et 24 hetSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 27 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 28 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq eta) eta) eta), eta, _, (mv2_ef3_mul_canon _ _), hetC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 29 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 30 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.mul (EF3.sq eta) eta) eta) eta), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 31 (by decide))
    apply rt_swap hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 32 (by decide))
    apply rt_cat hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 33 (by decide)) (w0_cat_sz _ _ (by simp [mv2_ba_size_append, encodeEF3_24_size]))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 34 (by decide))
    apply rt_swap hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 35 (by decide))
    apply rt_cat hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 36 (by decide)) (w0_cat_sz _ _ (by simp [mv2_ba_size_append, encodeEF3_24_size]))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 37 (by decide))
    apply rt_swap hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 38 (by decide))
    apply rt_cat hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 39 (by decide)) (w0_cat_sz _ _ (by simp [mv2_ba_size_append, encodeEF3_24_size]))
    exact runsTo_refl _
  have hP5a : RunsTo 517
      { ops := mv2FnOps_81, ip := 540, codeSep := cs, stack := etas :: baseStk, altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 595, codeSep := cs, stack := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 40 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 41 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 42 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 43 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 44 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size eq0)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size eq0)), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 45 (by decide)) (by decide) (by decide)
    rw [w0_enc_128]
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 46 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn18_MULF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 47 (by decide)) hlk18 decode_mv2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, eq0, 128, _, heq0C, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 48 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c10 49 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 0 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 2 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 sumZc), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size sumZc)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size sumZc)), decodeEF3_24_encodeEF3_24 _ hsumZcC]
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 3 (by decide)) (by decide) (by decide)
    rw [w0_enc_64]
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 4 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn18_MULF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 5 (by decide)) hlk18 decode_mv2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, sumZc, 64, _, hsumZcC, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 6 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 7 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.scale eq0 128), (EF3.scale sumZc 64), _, (w0_ef3_scale_canon _ _), (w0_ef3_scale_canon _ _), rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 9 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 10 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 12 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 0, _, fitsNum_small 0 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_0]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 13 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 14 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)), eta2, _, (mv2_ef3_add_canon _ _), heta2C, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 15 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 16 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 17 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 18 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 19 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size eq0)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size eq0)), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_smallInt 11 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 21 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 22 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 24 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 dotZc), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size dotZc)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size dotZc)), decodeEF3_24_encodeEF3_24 _ hdotZcC]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 25 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 26 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, eq0, dotZc, _, heq0C, hdotZcC, rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 28 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 29 (by decide)) (by decide) (by decide)
    rw [w0_enc_24]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 31 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 24, _, fitsNum_small 24 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_1]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 32 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 33 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add eq0 dotZc), eta3, _, (mv2_ef3_add_canon _ _), heta3C, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 34 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 35 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2), (EF3.mul (EF3.add eq0 dotZc) eta3), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 36 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 37 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 38 (by decide)) (by decide) (by decide)
    rw [w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 40 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 12 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 41 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 42 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 12), _, (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 43 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 44 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumZc 64)) eta2) (EF3.mul (EF3.add eq0 dotZc) eta3)), (EF3.oneMinus (getZ 12)), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP5b : RunsTo 504
      { ops := mv2FnOps_81, ip := 595, codeSep := cs, stack := encodeScriptNum zcPart.c2 :: encodeScriptNum zcPart.c1 :: encodeScriptNum zcPart.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 650, codeSep := cs, stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 45 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 46 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 47 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 48 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c11 49 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size eq0)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size eq0)), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x00]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 0 (by decide)) (by decide) (by decide)
    rw [w0_enc_128]
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 1 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn18_MULF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 2 (by decide)) hlk18 decode_mv2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, eq0, 128, _, heq0C, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 3 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 4 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 5 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 7 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 sumSh), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size sumSh)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size sumSh)), decodeEF3_24_encodeEF3_24 _ hsumShC]
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 8 (by decide)) (by decide) (by decide)
    rw [w0_enc_64]
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn18_MULF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 10 (by decide)) hlk18 decode_mv2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, sumSh, 64, _, hsumShC, ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 11 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 12 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.scale eq0 128), (EF3.scale sumSh 64), _, (w0_ef3_scale_canon _ _), (w0_ef3_scale_canon _ _), rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 13 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 14 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 15 (by decide)) (by decide) (by decide)
    rw [w0_enc_48]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 17 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 48, _, fitsNum_small 48 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_2]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 18 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 19 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)), eta4, _, (mv2_ef3_add_canon _ _), heta4C, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 21 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 22 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 24 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 eq0), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size eq0)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size eq0)), decodeEF3_24_encodeEF3_24 _ heq0C]
    apply rt_smallInt 13 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 25 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 26 (by decide)) (fitsNum_small 13 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 27 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 28 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 29 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 dotSh), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size dotSh)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size dotSh)), decodeEF3_24_encodeEF3_24 _ hdotShC]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 30 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 31 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, eq0, dotSh, _, heq0C, hdotShC, rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 32 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 33 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 34 (by decide)) (by decide) (by decide)
    rw [w0_enc_72]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 35 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 36 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, etas, 72, _, fitsNum_small 72 (by decide), (by rw [hetasSz]; decide), rfl, rfl⟩
    rw [hetas_3]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 37 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 38 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add eq0 dotSh), eta5, _, (mv2_ef3_add_canon _ _), heta5C, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 39 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 40 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4), (EF3.mul (EF3.add eq0 dotSh) eta5), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 41 (by decide)) (by decide) (by decide)
    rw [w0_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 42 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 43 (by decide)) (by decide) (by decide)
    rw [w0_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 44 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 45 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 288, _, fitsNum_small 288 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 12 hzSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 46 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 47 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)), (getZ 12), _, (mv2_ef3_add_canon _ _), (hgetZC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 48 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c12 49 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, zcPart, (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.scale eq0 128) (EF3.scale sumSh 64)) eta4) (EF3.mul (EF3.add eq0 dotSh) eta5)) (getZ 12)), _, hzcPartC, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP6a : RunsTo 661
      { ops := mv2FnOps_81, ip := 650, codeSep := cs, stack := encodeScriptNum libraCore.c2 :: encodeScriptNum libraCore.c1 :: encodeScriptNum libraCore.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 726, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum libraScaled.c2 :: encodeScriptNum libraScaled.c1 :: encodeScriptNum libraScaled.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 15 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 0 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 1 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 2 (by decide)) (by decide) (by decide)
    rw [w0_enc_72]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 4 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 72, _, fitsNum_small 72 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 3 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 5 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 6 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 3), _, (hgetZC 3 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 7 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 8 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, libraCore, (EF3.oneMinus (getZ 3)), _, hlibraCoreC, (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 10 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 11 (by decide)) (by decide) (by decide)
    rw [w0_enc_96]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 13 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 96, _, fitsNum_small 96 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 4 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 14 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 15 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 4), _, (hgetZC 4 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 16 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 17 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul libraCore (EF3.oneMinus (getZ 3))), (EF3.oneMinus (getZ 4)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 19 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 20 (by decide)) (by decide) (by decide)
    rw [w0_enc_120]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 22 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 120, _, fitsNum_small 120 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 5 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 23 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 24 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 5), _, (hgetZC 5 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 25 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 26 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4))), (EF3.oneMinus (getZ 5)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 28 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 29 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 31 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 0, _, fitsNum_small 0 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 0 hzSz]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 32 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 33 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.mul libraCore (EF3.oneMinus (getZ 3))) (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))), (getZ 0), _, (mv2_ef3_mul_canon _ _), (hgetZC 0 (by decide)), rfl, rfl⟩
    apply rt_smallInt 15 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 34 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 35 (by decide)) (fitsNum_small 15 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 36 (by decide)) (by decide) (by decide)
    rw [w0_enc_24]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 37 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 38 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 24, _, fitsNum_small 24 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 1 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 39 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 40 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 1), _, (hgetZC 1 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 41 (by decide)) (by decide) (by decide)
    rw [w0_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 42 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 43 (by decide)) (by decide) (by decide)
    rw [w0_enc_48]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 44 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 45 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, z, 48, _, fitsNum_small 48 (by decide), (by omega), rfl, rfl⟩
    rw [w0_getZ z 2 hzSz]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 46 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 47 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getZ 2), _, (hgetZC 2 (by decide)), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 48 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c13 49 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 0 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 1 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 3 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 4 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 5 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 7 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 9 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 10 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 11 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.oneMinus (getZ 1)), (EF3.oneMinus (getZ 2)), _, (mv2_ef3_sub_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 12 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 13 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 14 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 15 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 16 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 17 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 19 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 20 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 21 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 22 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 23 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 24 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 25 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (EF3.oneMinus (getZ 2)), (EF3.mul (EF3.oneMinus (getZ 1)) (EF3.oneMinus (getZ 2))), _, (mv2_ef3_sub_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    exact runsTo_refl _
  have hP6b : RunsTo 212
      { ops := mv2FnOps_81, ip := 726, codeSep := cs,
        stack := encodeScriptNum d1.c2 :: encodeScriptNum d1.c1 :: encodeScriptNum d1.c0 ::
                 encodeScriptNum uv.c2 :: encodeScriptNum uv.c1 :: encodeScriptNum uv.c0 ::
                 encodeScriptNum u.c2 :: encodeScriptNum u.c1 :: encodeScriptNum u.c0 ::
                 encodeScriptNum libraScaled.c2 :: encodeScriptNum libraScaled.c1 :: encodeScriptNum libraScaled.c0 :: etas :: baseStk,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_81, ip := 789, codeSep := cs,
        stack := encodeScriptNum (EF3.add (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))) witVal).c2 :: encodeScriptNum (EF3.add (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))) witVal).c1 :: encodeScriptNum (EF3.add (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))) witVal).c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 6 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (11 + (1 + (1 + 16 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply w0_inline_mulW hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 26 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 27 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 28 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 29 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 30 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 31 (by decide)) hd1C
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 32 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 33 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 34 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 35 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 36 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 37 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 38 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 39 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 40 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 41 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 42 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 43 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 5 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 44 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 45 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, u, uv, _, huC, huvC, rfl, rfl⟩
    apply w0_inline_mulW2 hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 46 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 47 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 48 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c14 49 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 0 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 1 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 2 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 3 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 4 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 5 (by decide)) (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 6 (by decide)) (mv2_ef3_sub_canon _ _)
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 7 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 8 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul ⟨0, 1, 0⟩ d1), (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 9 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 10 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, uv, (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))), _, huvC, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 11 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 12 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, libraScaled, (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv)))), _, hlibraScaledC, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 9 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 13 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 14 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 15 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 17 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 witVal), 0, _, fitsNum_small 0 (by decide), (by rw [(encodeEF3_24_size witVal)]; decide), rfl, rfl⟩
    rw [w0_ba_extract_full _ 24 ((encodeEF3_24_size witVal)), decodeEF3_24_encodeEF3_24 _ hwitC]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 18 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 19 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul libraScaled (EF3.add uv (EF3.add (EF3.mul ⟨0, 1, 0⟩ d1) (EF3.mul ⟨0, 0, 1⟩ (EF3.sub u uv))))), witVal, _, (mv2_ef3_mul_canon _ _), hwitC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 20 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 21 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 22 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 23 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 24 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 25 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 26 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 27 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 28 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 29 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 30 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 31 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 32 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 33 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 34 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 35 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 36 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 37 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_81_size]; omega) (mv2Fn81_op_c15 38 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hP4 hP5a) hP5b) hP6a) hP6b)

/-- **Certified Shipped `mv2FnBody_81` (`EVAL_W0`, 906 B, 789 ops, 4 loops, 0 branches):**
    On canonical inputs `[eta(24B), beta(24B), gamma(24B), rp(168B), r(168B), z(312B)]`,
    evaluates the exact `minivm-v2` WHIR `M_0 = 13, N_NEXT = 11, DEG_ZC = 8` analytic weight &
    block-spread Libra mask polynomial `evalMinivmW0V2Spec` in `F_{p³}` at exact VM cost `18539`! -/
theorem cert_mv2_fn81_EVAL_W0 :
    FnSpec mv2FnOps_81 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 18539 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (z r rp gm bt et : ByteArray) (rest : List ByteArray),
        z.size = 312 ∧ r.size = 168 ∧ rp.size = 168 ∧
        gm.size = 24 ∧ bt.size = 24 ∧ et.size = 24 ∧
        (∀ i < 13, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (r.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (rp.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (decodeEF3_24 gm).canonical ∧ (decodeEF3_24 bt).canonical ∧ (decodeEF3_24 et).canonical ∧
        let res := evalMinivmW0V2Spec (decodeEF3List z 13) (decodeEF3List r 7) (decodeEF3List rp 7)
          (decodeEF3_24 gm) (decodeEF3_24 bt) (decodeEF3_24 et)
        sin = et :: bt :: gm :: rp :: r :: z :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, z, r, rp, gm, bt, et, rest,
     hzSz, hrSz, hrpSz, hgmSz, hbtSz, hetSz, hzC, hrC, hrpC, hgmC, hbtC, hetC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let getZ i := (decodeEF3List z 13).getD i EF3.zero
  let rs := [getZ 6, getZ 7, getZ 8, getZ 9, getZ 10, getZ 11]
  have hrsC : ∀ x ∈ rs, x.canonical := by
    intro x hx; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [getZ] <;> rw [w0_decodeEF3List_getD z 13 _ (by decide)] <;> exact hzC _ (by decide)
  have ⟨hwsLen, hwsBd, hwsMap⟩ := w0_expandEqSpec_eq6 rs rfl hrsC
  have hcanEq := w0_eq6_getD_canon rs hrsC
  have h12 := fn81_phases12 tx idx cfg fnOut hcfg htbl cs ctrl hact et bt gm rp r z rest altOut
    hzSz hrSz hrpSz hgmSz hbtSz hetSz hzC hrC hrpC hgmC hbtC hetC
  let gamma := decodeEF3_24 gm; let beta := decodeEF3_24 bt; let eta := decodeEF3_24 et
  let cG1 := colwStepEF3 EF3.one gamma (getZ 8);    let g1 := EF3.sq gamma
  let cG2 := colwStepEF3 cG1 g1 (getZ 9);           let g2 := EF3.sq g1
  let cG3 := colwStepEF3 cG2 g2 (getZ 10);          let g3 := EF3.sq g2
  let cG4 := colwStepEF3 cG3 g3 (getZ 11);          let g4 := EF3.sq g3
  let colWGamma := colwStepEF3 cG4 g4 (getZ 12)
  let zRow := [getZ 1, getZ 2, getZ 3, getZ 4, getZ 5, getZ 6, getZ 7]
  let termA := EF3.mul colWGamma (evalEqListEF3 (decodeEF3List r 7) zRow)
  let cB1 := colwStepEF3 EF3.one beta (getZ 8);     let b1 := EF3.sq beta
  let cB2 := colwStepEF3 cB1 b1 (getZ 9);           let b2 := EF3.sq b1
  let lo8 := EF3.mul (EF3.mul (colwStepEF3 cB2 b2 (getZ 10)) (EF3.oneMinus (getZ 11))) (EF3.oneMinus (getZ 12))
  let b3 := EF3.sq b2
  let hiCoeff := EF3.mul (EF3.mul (EF3.mul b3 (EF3.oneMinus (getZ 10))) (getZ 11)) (EF3.oneMinus (getZ 12))
  let b3z89 := EF3.mul (EF3.mul (EF3.mul beta (EF3.sq beta)) (getZ 8)) (getZ 9)
  let hi3 := EF3.mul hiCoeff (EF3.sub cB2 b3z89)
  let colWBeta := EF3.add hi3 lo8
  let termB := EF3.mul (EF3.mul colWBeta (evalEqListEF3 (decodeEF3List rp 7) zRow)) eta
  let witVal := EF3.mul (EF3.add termA termB) (EF3.oneMinus (getZ 0))
  let ws := expandEqSpec rs; let eq6 := eqTensorEF3 rs
  let e j := eq6.getD (63 - j) EF3.zero
  let sumZc := EF3.oneMinus (EF3.add ([57, 58, 59, 60, 61, 62, 63].foldl (fun acc j => EF3.add acc (e j)) EF3.zero) (e 0))
  let eq0 := e 0
  let sumSh := (List.range 14).foldl (fun acc i => EF3.add acc (eq6.getD (63 - (i + 1)) EF3.zero)) EF3.zero
  let dotSh := (List.range 7).foldl (fun acc j => EF3.add acc (w0DotShTerm (decodeEF3List rp 7) eq6 j)) EF3.zero
  let dotZc := (List.range 7).foldl (fun acc j => EF3.add acc (w0DotZcTerm (decodeEF3List r 7) eq6 j)) EF3.zero
  have hfoldC : ∀ (l : List Nat) (f : Nat → EF3), (∀ x, (f x).canonical) →
      (l.foldl (fun a x => EF3.add a (f x)) EF3.zero).canonical := fun l f _ => by
    have hgen : ∀ (xs : List Nat) (acc : EF3), acc.canonical → (xs.foldl (fun a x => EF3.add a (f x)) acc).canonical := by
      intro xs; induction xs with
      | nil => intro acc ha; exact ha
      | cons x tl ih => intro acc _; exact ih _ (mv2_ef3_add_canon _ _)
    exact hgen l EF3.zero mv2_ef3_zero_canon
  have h3a := fn81_phase3a tx idx cfg fnOut hcfg htbl cs ctrl hact (encodeEF3_24 witVal) et bt gm rp r z rest altOut hzSz hzC
  have h3b1 := fn81_loop1_sumSh tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6
    (encodeEF3_24 witVal :: et :: bt :: gm :: rp :: r :: z :: rest) (encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut)
    hwsLen hwsBd hwsMap hcanEq
  have h3b2 := fn81_loop2_copy14 tx idx cfg fnOut hcfg cs ctrl hact ws (encodeEF3_24 witVal) et bt gm rp r z rest
    (encodeEF3_24 sumSh :: encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut) hwsLen
  have h3c1 := fn81_loop3_dotSh tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6 (encodeEF3_24 witVal) et bt gm rp r z rest
    (encodeEF3_24 sumSh :: encodeEF3_24 eq0 :: encodeEF3_24 sumZc :: altOut) hwsLen hwsBd hwsMap hrpSz hrpC
  have h3c2 := fn81_loop4_dotZc tx idx cfg fnOut hcfg htbl cs ctrl hact ws eq6 (encodeEF3_24 witVal) et bt gm rp r z
    (encodeEF3_24 dotSh) (encodeEF3_24 sumSh) (encodeEF3_24 eq0) (encodeEF3_24 sumZc) rest altOut
    hwsLen hwsBd hwsMap hcanEq hrSz hrC
  have h456 := fn81_phases456 tx idx cfg fnOut hcfg htbl cs ctrl hact sumZc eq0 sumSh dotSh dotZc witVal
    (mv2_ef3_sub_canon _ _) (hcanEq 63) (hfoldC _ _ (fun _ => hcanEq _)) (hfoldC _ _ (fun _ => mv2_ef3_mul_canon _ _))
    (hfoldC _ _ (fun _ => mv2_ef3_mul_canon _ _)) (mv2_ef3_mul_canon _ _)
    et bt gm rp r z rest altOut hzSz hetSz hzC hetC
  rw [mv2FnOps_81_size]
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h12 h3a) h3b1) h3b2) h3c1) h3c2) h456)

end CashVM.MiniVmV2Cert
