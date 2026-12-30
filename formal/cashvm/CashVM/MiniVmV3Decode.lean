import CashVM.HoareStep
import CashVM.WhirD13Cert
import CashVM.MiniVmV3Bytes

/-!
# CashVM.MiniVmV3Decode

Pure-kernel `decodeBytecode` proofs for ALL **90 / 90** `OP_DEFINE` functions
(`mv3FnBody_0 .. mv3FnBody_89`) of shipped `minivm-v3/code/blob1.hex` —
**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Decode

set_option maxRecDepth 20000

open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes CashVM.MiniVmV3Bytes

theorem mv3_toList_all_of_array_all {α : Type} {p : α → Bool} {a : Array α}
    (h : a.all p = true) : a.toList.all p = true := by
  rw [List.all_eq_true]; intro x hx
  have hm : x ∈ a := Array.mem_toList_iff.mp hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
  exact Array.all_eq_true.mp h i hi

private theorem mv3_array_all_of_toList_all {α : Type} {p : α → Bool} {a : Array α}
    (h : a.toList.all p = true) : a.all p = true := by
  rw [Array.all_eq_true]; intro i hi
  exact List.all_eq_true.mp h (a[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

private theorem mv3_all_append {a b : List Opcode}
    (ha : a.all validOpEncoding = true) (hb : b.all validOpEncoding = true) :
    (a ++ b).all validOpEncoding = true := by
  rw [List.all_append, ha, hb]; rfl

private theorem mv3_enc_append {a b : List Opcode} {ba bb : List UInt8}
    (ha : (a.map (fun o => (encodeOpcode o).data.toList)).flatten = ba)
    (hb : (b.map (fun o => (encodeOpcode o).data.toList)).flatten = bb) :
    ((a ++ b).map (fun o => (encodeOpcode o).data.toList)).flatten = ba ++ bb := by
  rw [List.map_append, List.flatten_append, ha, hb]

private theorem decode_direct_small (body : ByteArray) (ops : Array Opcode)
    (h1 : body.data.toList = (ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (h2 : ops.toList.all validOpEncoding = true) :
    decodeBytecode body = some ops :=
  decode_of_list_eq body ops h1 (array_all_of_list_all h2)

def mv3FnOps_0 : Array Opcode := #[.push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x38, 0x10]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_0 : decodeBytecode mv3FnBody_0 = some mv3FnOps_0 :=
  decode_direct_small mv3FnBody_0 mv3FnOps_0 (by decide) (by decide)
theorem mv3FnOps_0_size : mv3FnOps_0.size = 8 := rfl
def mv3FnOps_1 : Array Opcode := #[.opBegin, .opSmallInt 8, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opDrop, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_1 : decodeBytecode mv3FnBody_1 = some mv3FnOps_1 :=
  decode_direct_small mv3FnBody_1 mv3FnOps_1 (by decide) (by decide)
theorem mv3FnOps_1_size : mv3FnOps_1.size = 11 := rfl
def mv3FnOps_2 : Array Opcode := #[.opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_2 : decodeBytecode mv3FnBody_2 = some mv3FnOps_2 :=
  decode_direct_small mv3FnBody_2 mv3FnOps_2 (by decide) (by decide)
theorem mv3FnOps_2_size : mv3FnOps_2.size = 9 := rfl
def mv3FnOps_3 : Array Opcode := #[.opSplit, .opSmallInt 6, .opRoll, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_3 : decodeBytecode mv3FnBody_3 = some mv3FnOps_3 :=
  decode_direct_small mv3FnBody_3 mv3FnOps_3 (by decide) (by decide)
theorem mv3FnOps_3_size : mv3FnOps_3.size = 7 := rfl
def mv3FnOps_4 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_4 : decodeBytecode mv3FnBody_4 = some mv3FnOps_4 :=
  decode_direct_small mv3FnBody_4 mv3FnOps_4 (by decide) (by decide)
theorem mv3FnOps_4_size : mv3FnOps_4.size = 8 := rfl
def mv3FnOps_5 : Array Opcode := #[.opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_5 : decodeBytecode mv3FnBody_5 = some mv3FnOps_5 :=
  decode_direct_small mv3FnBody_5 mv3FnOps_5 (by decide) (by decide)
theorem mv3FnOps_5_size : mv3FnOps_5.size = 11 := rfl
def mv3FnOps_6 : Array Opcode := #[.op2Drop, .opDrop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_6 : decodeBytecode mv3FnBody_6 = some mv3FnOps_6 :=
  decode_direct_small mv3FnBody_6 mv3FnOps_6 (by decide) (by decide)
theorem mv3FnOps_6_size : mv3FnOps_6.size = 14 := rfl
def mv3FnOps_7 : Array Opcode := #[.opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 5, .opRoll]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_7 : decodeBytecode mv3FnBody_7 = some mv3FnOps_7 :=
  decode_direct_small mv3FnBody_7 mv3FnOps_7 (by decide) (by decide)
theorem mv3FnOps_7_size : mv3FnOps_7.size = 14 := rfl
def mv3FnOps_8 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_8 : decodeBytecode mv3FnBody_8 = some mv3FnOps_8 :=
  decode_direct_small mv3FnBody_8 mv3FnOps_8 (by decide) (by decide)
theorem mv3FnOps_8_size : mv3FnOps_8.size = 5 := rfl
def mv3FnOps_9 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opRot, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_9 : decodeBytecode mv3FnBody_9 = some mv3FnOps_9 :=
  decode_direct_small mv3FnBody_9 mv3FnOps_9 (by decide) (by decide)
theorem mv3FnOps_9_size : mv3FnOps_9.size = 13 := rfl
def mv3FnOps_10 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_10 : decodeBytecode mv3FnBody_10 = some mv3FnOps_10 :=
  decode_direct_small mv3FnBody_10 mv3FnOps_10 (by decide) (by decide)
theorem mv3FnOps_10_size : mv3FnOps_10.size = 10 := rfl
def mv3FnOps_11 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 16, .opInvoke, .opToAltStack, .opSmallInt 16, .opInvoke, .opToAltStack, .opSmallInt 16, .opInvoke, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_11 : decodeBytecode mv3FnBody_11 = some mv3FnOps_11 :=
  decode_direct_small mv3FnBody_11 mv3FnOps_11 (by decide) (by decide)
theorem mv3FnOps_11_size : mv3FnOps_11.size = 14 := rfl
def mv3FnOps_12 : Array Opcode := #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_12 : decodeBytecode mv3FnBody_12 = some mv3FnOps_12 :=
  decode_direct_small mv3FnBody_12 mv3FnOps_12 (by decide) (by decide)
theorem mv3FnOps_12_size : mv3FnOps_12.size = 8 := rfl
def mv3FnOps_13 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_13 : decodeBytecode mv3FnBody_13 = some mv3FnOps_13 :=
  decode_direct_small mv3FnBody_13 mv3FnOps_13 (by decide) (by decide)
theorem mv3FnOps_13_size : mv3FnOps_13.size = 5 := rfl
def mv3FnOps_14 : Array Opcode := #[.opSmallInt 1, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x0a, 0x23]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_14 : decodeBytecode mv3FnBody_14 = some mv3FnOps_14 :=
  decode_direct_small mv3FnBody_14 mv3FnOps_14 (by decide) (by decide)
theorem mv3FnOps_14_size : mv3FnOps_14.size = 15 := rfl
def mv3FnOps_15 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_15 : decodeBytecode mv3FnBody_15 = some mv3FnOps_15 :=
  decode_direct_small mv3FnBody_15 mv3FnOps_15 (by decide) (by decide)
theorem mv3FnOps_15_size : mv3FnOps_15.size = 9 := rfl
def mv3FnOps_16 : Array Opcode := #[.opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_16 : decodeBytecode mv3FnBody_16 = some mv3FnOps_16 :=
  decode_direct_small mv3FnBody_16 mv3FnOps_16 (by decide) (by decide)
theorem mv3FnOps_16_size : mv3FnOps_16.size = 16 := rfl
def mv3FnOps_17 : Array Opcode := #[.push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x90, 0x1d]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4d]), .opEqualVerify, .opSmallInt 2, .opSplit, .opSwap, .opSmallInt 16, .opInvoke, .opOver, .opSize, .opNip, .opNumEqualVerify, .opDup]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_17 : decodeBytecode mv3FnBody_17 = some mv3FnOps_17 :=
  decode_direct_small mv3FnBody_17 mv3FnOps_17 (by decide) (by decide)
theorem mv3FnOps_17_size : mv3FnOps_17.size = 20 := rfl
def mv3FnOps_18 : Array Opcode := #[.opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_18 : decodeBytecode mv3FnBody_18 = some mv3FnOps_18 :=
  decode_direct_small mv3FnBody_18 mv3FnOps_18 (by decide) (by decide)
theorem mv3FnOps_18_size : mv3FnOps_18.size = 11 := rfl
def mv3FnOps_19 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_19 : decodeBytecode mv3FnBody_19 = some mv3FnOps_19 :=
  decode_direct_small mv3FnBody_19 mv3FnOps_19 (by decide) (by decide)
theorem mv3FnOps_19_size : mv3FnOps_19.size = 8 := rfl
def mv3FnOps_20 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_20 : decodeBytecode mv3FnBody_20 = some mv3FnOps_20 :=
  decode_direct_small mv3FnBody_20 mv3FnOps_20 (by decide) (by decide)
theorem mv3FnOps_20_size : mv3FnOps_20.size = 10 := rfl
def mv3FnOps_21 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_21 : decodeBytecode mv3FnBody_21 = some mv3FnOps_21 :=
  decode_direct_small mv3FnBody_21 mv3FnOps_21 (by decide) (by decide)
theorem mv3FnOps_21_size : mv3FnOps_21.size = 10 := rfl
def mv3FnOps_22 : Array Opcode := #[.opSplit, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 2, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_22 : decodeBytecode mv3FnBody_22 = some mv3FnOps_22 :=
  decode_direct_small mv3FnBody_22 mv3FnOps_22 (by decide) (by decide)
theorem mv3FnOps_22_size : mv3FnOps_22.size = 29 := rfl
def mv3FnOps_23 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_23 : decodeBytecode mv3FnBody_23 = some mv3FnOps_23 :=
  decode_direct_small mv3FnBody_23 mv3FnOps_23 (by decide) (by decide)
theorem mv3FnOps_23_size : mv3FnOps_23.size = 3 := rfl
def mv3FnOps_24 : Array Opcode := #[.opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opRot]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_24 : decodeBytecode mv3FnBody_24 = some mv3FnOps_24 :=
  decode_direct_small mv3FnBody_24 mv3FnOps_24 (by decide) (by decide)
theorem mv3FnOps_24_size : mv3FnOps_24.size = 5 := rfl
def mv3FnOps_25 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_25 : decodeBytecode mv3FnBody_25 = some mv3FnOps_25 :=
  decode_direct_small mv3FnBody_25 mv3FnOps_25 (by decide) (by decide)
theorem mv3FnOps_25_size : mv3FnOps_25.size = 1 := rfl
def mv3FnOps_26 : Array Opcode := #[.opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opOver, .opMul]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_26 : decodeBytecode mv3FnBody_26 = some mv3FnOps_26 :=
  decode_direct_small mv3FnBody_26 mv3FnOps_26 (by decide) (by decide)
theorem mv3FnOps_26_size : mv3FnOps_26.size = 9 := rfl
def mv3FnOps_27 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_27 : decodeBytecode mv3FnBody_27 = some mv3FnOps_27 :=
  decode_direct_small mv3FnBody_27 mv3FnOps_27 (by decide) (by decide)
theorem mv3FnOps_27_size : mv3FnOps_27.size = 5 := rfl
def mv3FnOps_28 : Array Opcode := #[.opDup, .opSmallInt 9, .opNum2Bin, .opRot, .opSwap, .opCat, .opSwap, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_28 : decodeBytecode mv3FnBody_28 = some mv3FnOps_28 :=
  decode_direct_small mv3FnBody_28 mv3FnOps_28 (by decide) (by decide)
theorem mv3FnOps_28_size : mv3FnOps_28.size = 11 := rfl
def mv3FnOps_29 : Array Opcode := #[.opPick, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .opFromAltStack, .opFromAltStack, .opSmallInt 8, .opSplit, .opToAltStack, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_29 : decodeBytecode mv3FnBody_29 = some mv3FnOps_29 :=
  decode_direct_small mv3FnBody_29 mv3FnOps_29 (by decide) (by decide)
theorem mv3FnOps_29_size : mv3FnOps_29.size = 40 := rfl
def mv3FnOps_30 : Array Opcode := #[.opSmallInt 11, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_30 : decodeBytecode mv3FnBody_30 = some mv3FnOps_30 :=
  decode_direct_small mv3FnBody_30 mv3FnOps_30 (by decide) (by decide)
theorem mv3FnOps_30_size : mv3FnOps_30.size = 14 := rfl
def mv3FnOps_31 : Array Opcode := #[.opOver, .opOver, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opOver, .opOver, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opOver, .opOver, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_31 : decodeBytecode mv3FnBody_31 = some mv3FnOps_31 :=
  decode_direct_small mv3FnBody_31 mv3FnOps_31 (by decide) (by decide)
theorem mv3FnOps_31_size : mv3FnOps_31.size = 15 := rfl
def mv3FnOps_32 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_32 : decodeBytecode mv3FnBody_32 = some mv3FnOps_32 :=
  decode_direct_small mv3FnBody_32 mv3FnOps_32 (by decide) (by decide)
theorem mv3FnOps_32_size : mv3FnOps_32.size = 9 := rfl
def mv3FnOps_33 : Array Opcode := #[.opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_33 : decodeBytecode mv3FnBody_33 = some mv3FnOps_33 :=
  decode_direct_small mv3FnBody_33 mv3FnOps_33 (by decide) (by decide)
theorem mv3FnOps_33_size : mv3FnOps_33.size = 16 := rfl
def mv3FnOps_34 : Array Opcode := #[.opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_34 : decodeBytecode mv3FnBody_34 = some mv3FnOps_34 :=
  decode_direct_small mv3FnBody_34 mv3FnOps_34 (by decide) (by decide)
theorem mv3FnOps_34_size : mv3FnOps_34.size = 3 := rfl
def mv3FnOps_35 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opFromAltStack, .opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_35 : decodeBytecode mv3FnBody_35 = some mv3FnOps_35 :=
  decode_direct_small mv3FnBody_35 mv3FnOps_35 (by decide) (by decide)
theorem mv3FnOps_35_size : mv3FnOps_35.size = 27 := rfl
def mv3FnOps_36 : Array Opcode := #[.opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_36 : decodeBytecode mv3FnBody_36 = some mv3FnOps_36 :=
  decode_direct_small mv3FnBody_36 mv3FnOps_36 (by decide) (by decide)
theorem mv3FnOps_36_size : mv3FnOps_36.size = 34 := rfl
def mv3FnOps_37 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_37 : decodeBytecode mv3FnBody_37 = some mv3FnOps_37 :=
  decode_direct_small mv3FnBody_37 mv3FnOps_37 (by decide) (by decide)
theorem mv3FnOps_37_size : mv3FnOps_37.size = 20 := rfl
def mv3FnOps_38 : Array Opcode := #[.opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opRot, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_38 : decodeBytecode mv3FnBody_38 = some mv3FnOps_38 :=
  decode_direct_small mv3FnBody_38 mv3FnOps_38 (by decide) (by decide)
theorem mv3FnOps_38_size : mv3FnOps_38.size = 16 := rfl
def mv3FnOps_39 : Array Opcode := #[.opSmallInt 3, .opRoll, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opRot, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_39 : decodeBytecode mv3FnBody_39 = some mv3FnOps_39 :=
  decode_direct_small mv3FnBody_39 mv3FnOps_39 (by decide) (by decide)
theorem mv3FnOps_39_size : mv3FnOps_39.size = 24 := rfl
def mv3FnOps_40 : Array Opcode := #[.opTuck, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opTuck, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_40 : decodeBytecode mv3FnBody_40 = some mv3FnOps_40 :=
  decode_direct_small mv3FnBody_40 mv3FnOps_40 (by decide) (by decide)
theorem mv3FnOps_40_size : mv3FnOps_40.size = 15 := rfl
def mv3FnOps_41 : Array Opcode := #[.opSmallInt 16, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opLessThan, .opVerify]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_41 : decodeBytecode mv3FnBody_41 = some mv3FnOps_41 :=
  decode_direct_small mv3FnBody_41 mv3FnOps_41 (by decide) (by decide)
theorem mv3FnOps_41_size : mv3FnOps_41.size = 7 := rfl
def mv3FnOps_42 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_42 : decodeBytecode mv3FnBody_42 = some mv3FnOps_42 :=
  decode_direct_small mv3FnBody_42 mv3FnOps_42 (by decide) (by decide)
theorem mv3FnOps_42_size : mv3FnOps_42.size = 24 := rfl
def mv3FnOps_43 : Array Opcode := #[.opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opCat, .opCat]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_43 : decodeBytecode mv3FnBody_43 = some mv3FnOps_43 :=
  decode_direct_small mv3FnBody_43 mv3FnOps_43 (by decide) (by decide)
theorem mv3FnOps_43_size : mv3FnOps_43.size = 20 := rfl
def mv3FnOps_44 : Array Opcode := #[.opToAltStack, .opBegin, .opSmallInt 1, .opSmallInt 9, .opNum2Bin, .opOver, .opSmallInt 3, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opRot, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_44 : decodeBytecode mv3FnBody_44 = some mv3FnOps_44 :=
  decode_direct_small mv3FnBody_44 mv3FnOps_44 (by decide) (by decide)
theorem mv3FnOps_44_size : mv3FnOps_44.size = 38 := rfl
def mv3Fn_45__c0 : Array Opcode := #[.opDup, .opSmallInt 16, .opRShiftNum, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 2, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opOver, .opSmallInt 12, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 8, .opRShiftNum]
private def mv3Fn_45__b0 : List UInt8 := [0x76, 0x60, 0x8e, 0x76, 0x53, 0x8d, 0x93, 0x52, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x78, 0x5c, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x54, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x58, 0x8e]
theorem mv3Fn_45__sz_c0 : mv3Fn_45__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_45__val_c0 : mv3Fn_45__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_45__enc_c0 : (mv3Fn_45__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_45__b0 := by decide
def mv3Fn_45__c1 : Array Opcode := #[.opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 5, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 4, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 6, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap]
private def mv3Fn_45__b1 : List UInt8 := [0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x55, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x54, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x56, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c]
theorem mv3Fn_45__sz_c1 : mv3Fn_45__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_45__val_c1 : mv3Fn_45__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_45__enc_c1 : (mv3Fn_45__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_45__b1 := by decide
def mv3Fn_45__c2 : Array Opcode := #[.opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 6, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
private def mv3Fn_45__b2 : List UInt8 := [0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x56, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97]
theorem mv3Fn_45__sz_c2 : mv3Fn_45__c2.size = 18 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_45__val_c2 : mv3Fn_45__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_45__enc_c2 : (mv3Fn_45__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_45__b2 := by decide
def mv3Fn_45__t0_0 : Array Opcode := mv3Fn_45__c0 ++ mv3Fn_45__c1
theorem mv3Fn_45__sz_t0_0 : mv3Fn_45__t0_0.size = 80 := by simp [mv3Fn_45__t0_0, mv3Fn_45__sz_c0, mv3Fn_45__sz_c1]
def mv3FnOps_45 : Array Opcode := mv3Fn_45__t0_0 ++ mv3Fn_45__c2
theorem mv3FnOps_45_size : mv3FnOps_45.size = 98 := by simp [mv3FnOps_45, mv3Fn_45__sz_t0_0, mv3Fn_45__sz_c2]
private theorem mv3Fn_45__toList_eq : mv3FnOps_45.toList = (mv3Fn_45__c0.toList ++ mv3Fn_45__c1.toList ++ mv3Fn_45__c2.toList) := by
  simp only [mv3FnOps_45, mv3Fn_45__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_45__body_eq : mv3FnBody_45.data.toList = [mv3Fn_45__b0, mv3Fn_45__b1, mv3Fn_45__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_45.data.toList] [] [mv3Fn_45__b0, mv3Fn_45__b1, mv3Fn_45__b2] (by decide)
  simpa using h
private theorem mv3Fn_45__val_all : mv3FnOps_45.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_45__c0.toList ++ mv3Fn_45__c1.toList ++ mv3Fn_45__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_45__val_c0, mv3_toList_all_of_array_all mv3Fn_45__val_c1, mv3_toList_all_of_array_all mv3Fn_45__val_c2, Bool.and_self]
  rw [mv3Fn_45__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_45__enc_all : (mv3FnOps_45.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_45__b0, mv3Fn_45__b1, mv3Fn_45__b2].flatten := by
  have he0 : ((mv3Fn_45__c0.toList ++ mv3Fn_45__c1.toList ++ mv3Fn_45__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_45__b0 ++ mv3Fn_45__b1 ++ mv3Fn_45__b2) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_45__enc_c0, mv3Fn_45__enc_c1, mv3Fn_45__enc_c2]
  rw [mv3Fn_45__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_45 : decodeBytecode mv3FnBody_45 = some mv3FnOps_45 := by
  have hval : mv3FnOps_45.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_45__val_all
  have henc : mv3FnBody_45.data.toList = (mv3FnOps_45.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_45__body_eq, mv3Fn_45__enc_all]
  exact decode_of_list_eq mv3FnBody_45 mv3FnOps_45 henc hval
def mv3FnOps_46 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSha256]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_46 : decodeBytecode mv3FnBody_46 = some mv3FnOps_46 :=
  decode_direct_small mv3FnBody_46 mv3FnOps_46 (by decide) (by decide)
theorem mv3FnOps_46_size : mv3FnOps_46.size = 6 := rfl
def mv3FnOps_47 : Array Opcode := #[.opBegin, .opSmallInt 1, .opCat, .opSha256, .opDup, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opFromAltStack, .opFromAltStack, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opDup, .opNot, .opIf, .op2Drop, .op2Drop, .push .op0 ByteArray.empty, .opEndIf, .opUntil]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_47 : decodeBytecode mv3FnBody_47 = some mv3FnOps_47 :=
  decode_direct_small mv3FnBody_47 mv3FnOps_47 (by decide) (by decide)
theorem mv3FnOps_47_size : mv3FnOps_47.size = 40 := rfl
def mv3FnOps_48 : Array Opcode := #[.opRot, .opSmallInt 3, .opCat, .opRot, .opCat, .opSha256, .opDup, .opSmallInt 4, .opSplit, .opDrop, .opSmallInt 16, .opInvoke, .opRot, .opLessThan, .opVerify]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_48 : decodeBytecode mv3FnBody_48 = some mv3FnOps_48 :=
  decode_direct_small mv3FnBody_48 mv3FnOps_48 (by decide) (by decide)
theorem mv3FnOps_48_size : mv3FnOps_48.size = 15 := rfl
def mv3Fn_49__c0 : Array Opcode := #[.op1Negate, .opToAltStack, .push .op0 ByteArray.empty, .opSwap, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opGreaterThan, .opIf, .opSize, .opSmallInt 6, .opRShiftNum, .opSmallInt 5, .opLShiftNum, .opSplit, .opElse, .opSize, .opIf, .opToAltStack, .opElse, .opDrop, .opEndIf, .opEndIf, .opSize, .opNot, .opUntil, .opDrop, .opOver, .op1Add, .opRot, .opRot, .push .op0 ByteArray.empty, .opBegin, .opSwap, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opSize, .opIf, .opDup, .opSmallInt 4]
private def mv3Fn_49__b0 : List UInt8 := [0x4f, 0x6b, 0x00, 0x7c, 0x65, 0x82, 0x02, 0x80, 0x01, 0xa0, 0x63, 0x82, 0x56, 0x8e, 0x55, 0x8d, 0x7f, 0x67, 0x82, 0x63, 0x6b, 0x67, 0x75, 0x68, 0x68, 0x82, 0x91, 0x66, 0x75, 0x78, 0x8b, 0x7b, 0x7b, 0x00, 0x65, 0x7c, 0x01, 0x24, 0x7f, 0x82, 0x63, 0x76, 0x54]
theorem mv3Fn_49__sz_c0 : mv3Fn_49__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c0 : mv3Fn_49__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c0 : (mv3Fn_49__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b0 := by decide
def mv3Fn_49__c1 : Array Opcode := #[.opSplit, .opDrop, .opRot, .opSmallInt 4, .opSplit, .opSwap, .opDup, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .opSmallInt 3, .opRoll, .opXor, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSwap, .opDup, .opSmallInt 16, .opRShiftNum, .opIf, .opSmallInt 16, .opRShiftNum, .opSwap, .opSmallInt 16, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 8, .opRShiftNum, .opIf, .opSmallInt 8, .opRShiftNum]
private def mv3Fn_49__b1 : List UInt8 := [0x7f, 0x75, 0x7b, 0x54, 0x7f, 0x7c, 0x76, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x53, 0x7a, 0x86, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x00, 0xa0, 0x69, 0x00, 0x7c, 0x76, 0x60, 0x8e, 0x63, 0x60, 0x8e, 0x7c, 0x60, 0x93, 0x7c, 0x68, 0x76, 0x58, 0x8e, 0x63, 0x58, 0x8e]
theorem mv3Fn_49__sz_c1 : mv3Fn_49__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c1 : mv3Fn_49__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c1 : (mv3Fn_49__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b1 := by decide
def mv3Fn_49__c2 : Array Opcode := #[.opSwap, .opSmallInt 8, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 4, .opRShiftNum, .opIf, .opSmallInt 4, .opRShiftNum, .opSwap, .opSmallInt 4, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 2, .opRShiftNum, .opIf, .opSmallInt 2, .opRShiftNum, .opSwap, .opSmallInt 2, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 1, .opRShiftNum, .opIf, .opSwap, .op1Add, .opSwap, .opEndIf, .opDrop, .opElse, .opSwap, .opSmallInt 4, .opSplit]
private def mv3Fn_49__b2 : List UInt8 := [0x7c, 0x58, 0x93, 0x7c, 0x68, 0x76, 0x54, 0x8e, 0x63, 0x54, 0x8e, 0x7c, 0x54, 0x93, 0x7c, 0x68, 0x76, 0x52, 0x8e, 0x63, 0x52, 0x8e, 0x7c, 0x52, 0x93, 0x7c, 0x68, 0x76, 0x51, 0x8e, 0x63, 0x7c, 0x8b, 0x7c, 0x68, 0x75, 0x67, 0x7c, 0x54, 0x7f]
theorem mv3Fn_49__sz_c2 : mv3Fn_49__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c2 : mv3Fn_49__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c2 : (mv3Fn_49__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b2 := by decide
def mv3Fn_49__c3 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 4, .opPick, .opEndIf, .push .op0 ByteArray.empty, .opRot, .opSmallInt 5, .opRoll, .opBegin, .opSize, .opSmallInt 4, .opPick, .opSmallInt 5, .opLShiftNum, .opLessThan, .opIf, .opFromAltStack, .opSize, .opSmallInt 1, .opGreaterThan, .opIf, .opCat, .push .op0 ByteArray.empty, .opElse, .opToAltStack, .opSmallInt 1, .opEndIf, .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opSmallInt 4, .opRoll, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick]
private def mv3Fn_49__b3 : List UInt8 := [0x7c, 0x01, 0x00, 0x7e, 0x81, 0x54, 0x79, 0x68, 0x00, 0x7b, 0x55, 0x7a, 0x65, 0x82, 0x54, 0x79, 0x55, 0x8d, 0x9f, 0x63, 0x6c, 0x82, 0x51, 0xa0, 0x63, 0x7e, 0x00, 0x67, 0x6b, 0x51, 0x68, 0x67, 0x51, 0x68, 0x66, 0x54, 0x7a, 0x54, 0x79, 0x54, 0x79]
theorem mv3Fn_49__sz_c3 : mv3Fn_49__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c3 : mv3Fn_49__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c3 : (mv3Fn_49__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b3 := by decide
def mv3Fn_49__c4 : Array Opcode := #[.opGreaterThan, .opIf, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 8, .opPick, .opMin, .opSmallInt 4, .opPick, .opSub, .opDup, .opIf, .opDup, .opSmallInt 5, .opRoll, .opAdd, .opSwap, .opDup, .opSmallInt 5, .opPick, .opSwap, .opRShiftNum, .opSwap, .opSmallInt 1, .opSwap, .opLShiftNum, .opDup, .opSmallInt 6, .opRoll, .opSwap, .opMod, .opAdd, .opSmallInt 3, .opRoll, .opSwap, .opSmallInt 4, .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20])]
private def mv3Fn_49__b4 : List UInt8 := [0xa0, 0x63, 0x65, 0x54, 0x79, 0x58, 0x79, 0xa3, 0x54, 0x79, 0x94, 0x76, 0x63, 0x76, 0x55, 0x7a, 0x93, 0x7c, 0x76, 0x55, 0x79, 0x7c, 0x8e, 0x7c, 0x51, 0x7c, 0x8d, 0x76, 0x56, 0x7a, 0x7c, 0x97, 0x93, 0x53, 0x7a, 0x7c, 0x54, 0x7a, 0x65, 0x01, 0x20]
theorem mv3Fn_49__sz_c4 : mv3Fn_49__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c4 : mv3Fn_49__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c4 : (mv3Fn_49__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b4 := by decide
def mv3Fn_49__c5 : Array Opcode := #[.opSplit, .opSmallInt 3, .opRoll, .opRot, .opSmallInt 3, .opPick, .opSmallInt 2, .opMod, .opIf, .opSwap, .opEndIf, .opCat, .opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opRot, .opOver, .op1Sub, .opNot, .opUntil, .opSwap, .opDrop, .opSwap, .opElse, .opDrop, .opEndIf, .opSmallInt 3, .opPick, .opSmallInt 8, .opPick, .opNumEqual, .opIf, .opSmallInt 7, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opSwap, .opCat]
private def mv3Fn_49__b5 : List UInt8 := [0x7f, 0x53, 0x7a, 0x7b, 0x53, 0x79, 0x52, 0x97, 0x63, 0x7c, 0x68, 0x7e, 0xa8, 0x7b, 0x51, 0x8e, 0x7b, 0x78, 0x8c, 0x91, 0x66, 0x7c, 0x75, 0x7c, 0x67, 0x75, 0x68, 0x53, 0x79, 0x58, 0x79, 0x9c, 0x63, 0x57, 0x7a, 0x75, 0x57, 0x7a, 0x7c, 0x7e]
theorem mv3Fn_49__sz_c5 : mv3Fn_49__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c5 : mv3Fn_49__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c5 : (mv3Fn_49__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b5 := by decide
def mv3Fn_49__c6 : Array Opcode := #[.opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opSmallInt 3, .opRoll, .op1Add, .opSwap, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opEndIf, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opNumEqual, .opUntil, .opEndIf, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 3, .opPick, .opSize, .opNip, .opIf, .opRot, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .push .op0 ByteArray.empty, .opElse]
private def mv3Fn_49__b6 : List UInt8 := [0xa8, 0x7b, 0x51, 0x8e, 0x53, 0x7a, 0x8b, 0x7c, 0x53, 0x7a, 0x53, 0x7a, 0x68, 0x54, 0x79, 0x54, 0x79, 0x9c, 0x66, 0x68, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x53, 0x79, 0x82, 0x77, 0x63, 0x7b, 0x54, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x00, 0x67]
theorem mv3Fn_49__sz_c6 : mv3Fn_49__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c6 : mv3Fn_49__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c6 : (mv3Fn_49__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b6 := by decide
def mv3Fn_49__c7 : Array Opcode := #[.opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .op1Add, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opSmallInt 1, .opEndIf, .opUntil, .opSwap, .opSize, .opNip, .opNot, .opVerify, .opFromAltStack, .op1Negate, .opNumEqualVerify, .opEqualVerify]
private def mv3Fn_49__b7 : List UInt8 := [0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x52, 0x7a, 0x8b, 0x53, 0x7a, 0x9d, 0x51, 0x68, 0x66, 0x7c, 0x82, 0x77, 0x91, 0x69, 0x6c, 0x4f, 0x9d, 0x88]
theorem mv3Fn_49__sz_c7 : mv3Fn_49__c7.size = 24 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__val_c7 : mv3Fn_49__c7.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_49__enc_c7 : (mv3Fn_49__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_49__b7 := by decide
def mv3Fn_49__t0_0 : Array Opcode := mv3Fn_49__c0 ++ mv3Fn_49__c1
theorem mv3Fn_49__sz_t0_0 : mv3Fn_49__t0_0.size = 80 := by simp [mv3Fn_49__t0_0, mv3Fn_49__sz_c0, mv3Fn_49__sz_c1]
def mv3Fn_49__t0_1 : Array Opcode := mv3Fn_49__c2 ++ mv3Fn_49__c3
theorem mv3Fn_49__sz_t0_1 : mv3Fn_49__t0_1.size = 80 := by simp [mv3Fn_49__t0_1, mv3Fn_49__sz_c2, mv3Fn_49__sz_c3]
def mv3Fn_49__t0_2 : Array Opcode := mv3Fn_49__c4 ++ mv3Fn_49__c5
theorem mv3Fn_49__sz_t0_2 : mv3Fn_49__t0_2.size = 80 := by simp [mv3Fn_49__t0_2, mv3Fn_49__sz_c4, mv3Fn_49__sz_c5]
def mv3Fn_49__t0_3 : Array Opcode := mv3Fn_49__c6 ++ mv3Fn_49__c7
theorem mv3Fn_49__sz_t0_3 : mv3Fn_49__t0_3.size = 64 := by simp [mv3Fn_49__t0_3, mv3Fn_49__sz_c6, mv3Fn_49__sz_c7]
def mv3Fn_49__t1_0 : Array Opcode := mv3Fn_49__t0_0 ++ mv3Fn_49__t0_1
theorem mv3Fn_49__sz_t1_0 : mv3Fn_49__t1_0.size = 160 := by simp [mv3Fn_49__t1_0, mv3Fn_49__sz_t0_0, mv3Fn_49__sz_t0_1]
def mv3Fn_49__t1_1 : Array Opcode := mv3Fn_49__t0_2 ++ mv3Fn_49__t0_3
theorem mv3Fn_49__sz_t1_1 : mv3Fn_49__t1_1.size = 144 := by simp [mv3Fn_49__t1_1, mv3Fn_49__sz_t0_2, mv3Fn_49__sz_t0_3]
def mv3FnOps_49 : Array Opcode := mv3Fn_49__t1_0 ++ mv3Fn_49__t1_1
theorem mv3FnOps_49_size : mv3FnOps_49.size = 304 := by simp [mv3FnOps_49, mv3Fn_49__sz_t1_0, mv3Fn_49__sz_t1_1]
private theorem mv3Fn_49__toList_eq : mv3FnOps_49.toList = (mv3Fn_49__c0.toList ++ mv3Fn_49__c1.toList ++ mv3Fn_49__c2.toList ++ mv3Fn_49__c3.toList ++ mv3Fn_49__c4.toList ++ mv3Fn_49__c5.toList ++ mv3Fn_49__c6.toList ++ mv3Fn_49__c7.toList) := by
  simp only [mv3FnOps_49, mv3Fn_49__t1_1, mv3Fn_49__t1_0, mv3Fn_49__t0_3, mv3Fn_49__t0_2, mv3Fn_49__t0_1, mv3Fn_49__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_49__body_eq : mv3FnBody_49.data.toList = [mv3Fn_49__b0, mv3Fn_49__b1, mv3Fn_49__b2, mv3Fn_49__b3, mv3Fn_49__b4, mv3Fn_49__b5, mv3Fn_49__b6, mv3Fn_49__b7].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_49.data.toList] [] [mv3Fn_49__b0, mv3Fn_49__b1, mv3Fn_49__b2, mv3Fn_49__b3, mv3Fn_49__b4, mv3Fn_49__b5, mv3Fn_49__b6, mv3Fn_49__b7] (by decide)
  simpa using h
private theorem mv3Fn_49__val_all : mv3FnOps_49.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_49__c0.toList ++ mv3Fn_49__c1.toList ++ mv3Fn_49__c2.toList ++ mv3Fn_49__c3.toList ++ mv3Fn_49__c4.toList ++ mv3Fn_49__c5.toList ++ mv3Fn_49__c6.toList ++ mv3Fn_49__c7.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_49__val_c0, mv3_toList_all_of_array_all mv3Fn_49__val_c1, mv3_toList_all_of_array_all mv3Fn_49__val_c2, mv3_toList_all_of_array_all mv3Fn_49__val_c3, mv3_toList_all_of_array_all mv3Fn_49__val_c4, mv3_toList_all_of_array_all mv3Fn_49__val_c5, mv3_toList_all_of_array_all mv3Fn_49__val_c6, mv3_toList_all_of_array_all mv3Fn_49__val_c7, Bool.and_self]
  rw [mv3Fn_49__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_49__enc_all : (mv3FnOps_49.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_49__b0, mv3Fn_49__b1, mv3Fn_49__b2, mv3Fn_49__b3, mv3Fn_49__b4, mv3Fn_49__b5, mv3Fn_49__b6, mv3Fn_49__b7].flatten := by
  have he0 : ((mv3Fn_49__c0.toList ++ mv3Fn_49__c1.toList ++ mv3Fn_49__c2.toList ++ mv3Fn_49__c3.toList ++ mv3Fn_49__c4.toList ++ mv3Fn_49__c5.toList ++ mv3Fn_49__c6.toList ++ mv3Fn_49__c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_49__b0 ++ mv3Fn_49__b1 ++ mv3Fn_49__b2 ++ mv3Fn_49__b3 ++ mv3Fn_49__b4 ++ mv3Fn_49__b5 ++ mv3Fn_49__b6 ++ mv3Fn_49__b7) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_49__enc_c0, mv3Fn_49__enc_c1, mv3Fn_49__enc_c2, mv3Fn_49__enc_c3, mv3Fn_49__enc_c4, mv3Fn_49__enc_c5, mv3Fn_49__enc_c6, mv3Fn_49__enc_c7]
  rw [mv3Fn_49__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_49 : decodeBytecode mv3FnBody_49 = some mv3FnOps_49 := by
  have hval : mv3FnOps_49.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_49__val_all
  have henc : mv3FnBody_49.data.toList = (mv3FnOps_49.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_49__body_eq, mv3Fn_49__enc_all]
  exact decode_of_list_eq mv3FnBody_49 mv3FnOps_49 henc hval
def mv3FnOps_50 : Array Opcode := #[.opDup, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 2, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .opToAltStack, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opOver, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opOver, .opAdd, .opToAltStack, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opSwap, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opAdd, .opFromAltStack, .opFromAltStack, .opSwap, .opRot]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_50 : decodeBytecode mv3FnBody_50 = some mv3FnOps_50 :=
  decode_direct_small mv3FnBody_50 mv3FnOps_50 (by decide) (by decide)
theorem mv3FnOps_50_size : mv3FnOps_50.size = 38 := rfl
def mv3FnOps_51 : Array Opcode := #[.op2Dup, .opAdd, .opToAltStack, .opSub, .push (.direct 51) (ByteArray.mk #[0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35]), .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opPick, .opMul, .opSwap, .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opPick, .opMul, .opAdd, .opSwap, .opBin2Num, .opRot, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opPick, .opMul, .opAdd, .opFromAltStack, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_51 : decodeBytecode mv3FnBody_51 = some mv3FnOps_51 :=
  decode_direct_small mv3FnBody_51 mv3FnOps_51 (by decide) (by decide)
theorem mv3FnOps_51_size : mv3FnOps_51.size = 44 := rfl
def mv3Fn_52__c0 : Array Opcode := #[.opSmallInt 16, .opSplit, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
private def mv3Fn_52__b0 : List UInt8 := [0x60, 0x7f, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81]
theorem mv3Fn_52__sz_c0 : mv3Fn_52__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_52__val_c0 : mv3Fn_52__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_52__enc_c0 : (mv3Fn_52__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_52__b0 := by decide
def mv3Fn_52__c1 : Array Opcode := #[.op2Dup, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 4, .opPick, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opToAltStack, .op2Dup]
private def mv3Fn_52__b1 : List UInt8 := [0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x54, 0x79, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x6b, 0x6e]
theorem mv3Fn_52__sz_c1 : mv3Fn_52__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_52__val_c1 : mv3Fn_52__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_52__enc_c1 : (mv3Fn_52__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_52__b1 := by decide
def mv3Fn_52__c2 : Array Opcode := #[.opAdd, .opRot, .opRot, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .opRot, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opPick, .opMul, .opAdd, .opFromAltStack, .opAdd]
private def mv3Fn_52__b2 : List UInt8 := [0x93, 0x7b, 0x7b, 0x7c, 0x94, 0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x7b, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x53, 0x79, 0x95, 0x93, 0x6c, 0x93]
theorem mv3Fn_52__sz_c2 : mv3Fn_52__c2.size = 17 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_52__val_c2 : mv3Fn_52__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_52__enc_c2 : (mv3Fn_52__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_52__b2 := by decide
def mv3Fn_52__t0_0 : Array Opcode := mv3Fn_52__c0 ++ mv3Fn_52__c1
theorem mv3Fn_52__sz_t0_0 : mv3Fn_52__t0_0.size = 80 := by simp [mv3Fn_52__t0_0, mv3Fn_52__sz_c0, mv3Fn_52__sz_c1]
def mv3FnOps_52 : Array Opcode := mv3Fn_52__t0_0 ++ mv3Fn_52__c2
theorem mv3FnOps_52_size : mv3FnOps_52.size = 97 := by simp [mv3FnOps_52, mv3Fn_52__sz_t0_0, mv3Fn_52__sz_c2]
private theorem mv3Fn_52__toList_eq : mv3FnOps_52.toList = (mv3Fn_52__c0.toList ++ mv3Fn_52__c1.toList ++ mv3Fn_52__c2.toList) := by
  simp only [mv3FnOps_52, mv3Fn_52__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_52__body_eq : mv3FnBody_52.data.toList = [mv3Fn_52__b0, mv3Fn_52__b1, mv3Fn_52__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_52.data.toList] [] [mv3Fn_52__b0, mv3Fn_52__b1, mv3Fn_52__b2] (by decide)
  simpa using h
private theorem mv3Fn_52__val_all : mv3FnOps_52.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_52__c0.toList ++ mv3Fn_52__c1.toList ++ mv3Fn_52__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_52__val_c0, mv3_toList_all_of_array_all mv3Fn_52__val_c1, mv3_toList_all_of_array_all mv3Fn_52__val_c2, Bool.and_self]
  rw [mv3Fn_52__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_52__enc_all : (mv3FnOps_52.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_52__b0, mv3Fn_52__b1, mv3Fn_52__b2].flatten := by
  have he0 : ((mv3Fn_52__c0.toList ++ mv3Fn_52__c1.toList ++ mv3Fn_52__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_52__b0 ++ mv3Fn_52__b1 ++ mv3Fn_52__b2) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_52__enc_c0, mv3Fn_52__enc_c1, mv3Fn_52__enc_c2]
  rw [mv3Fn_52__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_52 : decodeBytecode mv3FnBody_52 = some mv3FnOps_52 := by
  have hval : mv3FnOps_52.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_52__val_all
  have henc : mv3FnBody_52.data.toList = (mv3FnOps_52.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_52__body_eq, mv3Fn_52__enc_all]
  exact decode_of_list_eq mv3FnBody_52 mv3FnOps_52 henc hval
def mv3FnOps_53 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opMul, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opMul, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_53 : decodeBytecode mv3FnBody_53 = some mv3FnOps_53 :=
  decode_direct_small mv3FnBody_53 mv3FnOps_53 (by decide) (by decide)
theorem mv3FnOps_53_size : mv3FnOps_53.size = 27 := rfl
def mv3FnOps_54 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_54 : decodeBytecode mv3FnBody_54 = some mv3FnOps_54 :=
  decode_direct_small mv3FnBody_54 mv3FnOps_54 (by decide) (by decide)
theorem mv3FnOps_54_size : mv3FnOps_54.size = 23 := rfl
def mv3FnOps_55 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .opSmallInt 3, .opRoll, .opMul, .opSwap, .opBin2Num, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opSwap, .opBin2Num, .opRot, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_55 : decodeBytecode mv3FnBody_55 = some mv3FnOps_55 :=
  decode_direct_small mv3FnBody_55 mv3FnOps_55 (by decide) (by decide)
theorem mv3FnOps_55_size : mv3FnOps_55.size = 44 := rfl
def mv3FnOps_56 : Array Opcode := #[.push (.direct 43) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_56 : decodeBytecode mv3FnBody_56 = some mv3FnOps_56 :=
  decode_direct_small mv3FnBody_56 mv3FnOps_56 (by decide) (by decide)
theorem mv3FnOps_56_size : mv3FnOps_56.size = 1 := rfl
def mv3Fn_57__c0 : Array Opcode := #[.opSmallInt 1, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opDiv, .opLShiftNum, .opToAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .op1Negate, .opSwap, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd, .opDup, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSwap, .opBegin, .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke]
private def mv3Fn_57__b0 : List UInt8 := [0x51, 0x78, 0x82, 0x77, 0x01, 0x18, 0x96, 0x8d, 0x6b, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x4f, 0x7c, 0x01, 0x3b, 0x8a, 0x01, 0x18, 0x8a, 0x93, 0x76, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x7c, 0x65, 0x6c, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x4f, 0x6b, 0x01, 0x3b, 0x8a]
theorem mv3Fn_57__sz_c0 : mv3Fn_57__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_57__val_c0 : mv3Fn_57__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_57__enc_c0 : (mv3Fn_57__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_57__b0 := by decide
def mv3Fn_57__c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opBegin, .opSmallInt 3, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .opDup, .opToAltStack, .opSub, .opSmallInt 14, .opInvoke, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opRoll, .opDrop]
private def mv3Fn_57__b1 : List UInt8 := [0x01, 0x12, 0x8a, 0x65, 0x53, 0x7a, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x01, 0x4e, 0x8a, 0x76, 0x6b, 0x94, 0x5e, 0x8a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x38, 0x8a, 0x66, 0x6c, 0x75, 0x6c, 0x7a, 0x75]
theorem mv3Fn_57__sz_c1 : mv3Fn_57__c1.size = 35 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_57__val_c1 : mv3Fn_57__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_57__enc_c1 : (mv3Fn_57__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_57__b1 := by decide
def mv3FnOps_57 : Array Opcode := mv3Fn_57__c0 ++ mv3Fn_57__c1
theorem mv3FnOps_57_size : mv3FnOps_57.size = 75 := by simp [mv3FnOps_57, mv3Fn_57__sz_c0, mv3Fn_57__sz_c1]
private theorem mv3Fn_57__toList_eq : mv3FnOps_57.toList = (mv3Fn_57__c0.toList ++ mv3Fn_57__c1.toList) := by
  simp only [mv3FnOps_57, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_57__body_eq : mv3FnBody_57.data.toList = [mv3Fn_57__b0, mv3Fn_57__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_57.data.toList] [] [mv3Fn_57__b0, mv3Fn_57__b1] (by decide)
  simpa using h
private theorem mv3Fn_57__val_all : mv3FnOps_57.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_57__c0.toList ++ mv3Fn_57__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_57__val_c0, mv3_toList_all_of_array_all mv3Fn_57__val_c1, Bool.and_self]
  rw [mv3Fn_57__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_57__enc_all : (mv3FnOps_57.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_57__b0, mv3Fn_57__b1].flatten := by
  have he0 : ((mv3Fn_57__c0.toList ++ mv3Fn_57__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_57__b0 ++ mv3Fn_57__b1) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_57__enc_c0, mv3Fn_57__enc_c1]
  rw [mv3Fn_57__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_57 : decodeBytecode mv3FnBody_57 = some mv3FnOps_57 := by
  have hval : mv3FnOps_57.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_57__val_all
  have henc : mv3FnBody_57.data.toList = (mv3FnOps_57.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_57__body_eq, mv3Fn_57__enc_all]
  exact decode_of_list_eq mv3FnBody_57 mv3FnOps_57 henc hval
def mv3FnOps_58 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opRot]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_58 : decodeBytecode mv3FnBody_58 = some mv3FnOps_58 :=
  decode_direct_small mv3FnBody_58 mv3FnOps_58 (by decide) (by decide)
theorem mv3FnOps_58_size : mv3FnOps_58.size = 19 := rfl
def mv3Fn_59__c0 : Array Opcode := #[.opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 12, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x54]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5]
private def mv3Fn_59__b0 : List UInt8 := [0x6c, 0x01, 0x1c, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x1c, 0x79, 0x53, 0x79, 0x01, 0x3c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x5c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x54, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55]
theorem mv3Fn_59__sz_c0 : mv3Fn_59__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__val_c0 : mv3Fn_59__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__enc_c0 : (mv3Fn_59__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_59__b0 := by decide
def mv3Fn_59__c1 : Array Opcode := #[.opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll]
private def mv3Fn_59__b1 : List UInt8 := [0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x24, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a]
theorem mv3Fn_59__sz_c1 : mv3Fn_59__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__val_c1 : mv3Fn_59__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__enc_c1 : (mv3Fn_59__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_59__b1 := by decide
def mv3Fn_59__c2 : Array Opcode := #[.opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick]
private def mv3Fn_59__b2 : List UInt8 := [0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x11, 0x79]
theorem mv3Fn_59__sz_c2 : mv3Fn_59__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__val_c2 : mv3Fn_59__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__enc_c2 : (mv3Fn_59__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_59__b2 := by decide
def mv3Fn_59__c3 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll]
private def mv3Fn_59__b3 : List UInt8 := [0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a]
theorem mv3Fn_59__sz_c3 : mv3Fn_59__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__val_c3 : mv3Fn_59__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__enc_c3 : (mv3Fn_59__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_59__b3 := by decide
def mv3Fn_59__c4 : Array Opcode := #[.opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick]
private def mv3Fn_59__b4 : List UInt8 := [0x5d, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x79, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x53, 0x79]
theorem mv3Fn_59__sz_c4 : mv3Fn_59__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__val_c4 : mv3Fn_59__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__enc_c4 : (mv3Fn_59__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_59__b4 := by decide
def mv3Fn_59__c5 : Array Opcode := #[.opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
private def mv3Fn_59__b5 : List UInt8 := [0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5d, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
theorem mv3Fn_59__sz_c5 : mv3Fn_59__c5.size = 30 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__val_c5 : mv3Fn_59__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_59__enc_c5 : (mv3Fn_59__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_59__b5 := by decide
def mv3Fn_59__t0_0 : Array Opcode := mv3Fn_59__c0 ++ mv3Fn_59__c1
theorem mv3Fn_59__sz_t0_0 : mv3Fn_59__t0_0.size = 80 := by simp [mv3Fn_59__t0_0, mv3Fn_59__sz_c0, mv3Fn_59__sz_c1]
def mv3Fn_59__t0_1 : Array Opcode := mv3Fn_59__c2 ++ mv3Fn_59__c3
theorem mv3Fn_59__sz_t0_1 : mv3Fn_59__t0_1.size = 80 := by simp [mv3Fn_59__t0_1, mv3Fn_59__sz_c2, mv3Fn_59__sz_c3]
def mv3Fn_59__t0_2 : Array Opcode := mv3Fn_59__c4 ++ mv3Fn_59__c5
theorem mv3Fn_59__sz_t0_2 : mv3Fn_59__t0_2.size = 70 := by simp [mv3Fn_59__t0_2, mv3Fn_59__sz_c4, mv3Fn_59__sz_c5]
def mv3Fn_59__t1_0 : Array Opcode := mv3Fn_59__t0_0 ++ mv3Fn_59__t0_1
theorem mv3Fn_59__sz_t1_0 : mv3Fn_59__t1_0.size = 160 := by simp [mv3Fn_59__t1_0, mv3Fn_59__sz_t0_0, mv3Fn_59__sz_t0_1]
def mv3FnOps_59 : Array Opcode := mv3Fn_59__t1_0 ++ mv3Fn_59__t0_2
theorem mv3FnOps_59_size : mv3FnOps_59.size = 230 := by simp [mv3FnOps_59, mv3Fn_59__sz_t1_0, mv3Fn_59__sz_t0_2]
private theorem mv3Fn_59__toList_eq : mv3FnOps_59.toList = (mv3Fn_59__c0.toList ++ mv3Fn_59__c1.toList ++ mv3Fn_59__c2.toList ++ mv3Fn_59__c3.toList ++ mv3Fn_59__c4.toList ++ mv3Fn_59__c5.toList) := by
  simp only [mv3FnOps_59, mv3Fn_59__t1_0, mv3Fn_59__t0_2, mv3Fn_59__t0_1, mv3Fn_59__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_59__body_eq : mv3FnBody_59.data.toList = [mv3Fn_59__b0, mv3Fn_59__b1, mv3Fn_59__b2, mv3Fn_59__b3, mv3Fn_59__b4, mv3Fn_59__b5].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_59.data.toList] [] [mv3Fn_59__b0, mv3Fn_59__b1, mv3Fn_59__b2, mv3Fn_59__b3, mv3Fn_59__b4, mv3Fn_59__b5] (by decide)
  simpa using h
private theorem mv3Fn_59__val_all : mv3FnOps_59.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_59__c0.toList ++ mv3Fn_59__c1.toList ++ mv3Fn_59__c2.toList ++ mv3Fn_59__c3.toList ++ mv3Fn_59__c4.toList ++ mv3Fn_59__c5.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_59__val_c0, mv3_toList_all_of_array_all mv3Fn_59__val_c1, mv3_toList_all_of_array_all mv3Fn_59__val_c2, mv3_toList_all_of_array_all mv3Fn_59__val_c3, mv3_toList_all_of_array_all mv3Fn_59__val_c4, mv3_toList_all_of_array_all mv3Fn_59__val_c5, Bool.and_self]
  rw [mv3Fn_59__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_59__enc_all : (mv3FnOps_59.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_59__b0, mv3Fn_59__b1, mv3Fn_59__b2, mv3Fn_59__b3, mv3Fn_59__b4, mv3Fn_59__b5].flatten := by
  have he0 : ((mv3Fn_59__c0.toList ++ mv3Fn_59__c1.toList ++ mv3Fn_59__c2.toList ++ mv3Fn_59__c3.toList ++ mv3Fn_59__c4.toList ++ mv3Fn_59__c5.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_59__b0 ++ mv3Fn_59__b1 ++ mv3Fn_59__b2 ++ mv3Fn_59__b3 ++ mv3Fn_59__b4 ++ mv3Fn_59__b5) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_59__enc_c0, mv3Fn_59__enc_c1, mv3Fn_59__enc_c2, mv3Fn_59__enc_c3, mv3Fn_59__enc_c4, mv3Fn_59__enc_c5]
  rw [mv3Fn_59__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_59 : decodeBytecode mv3FnBody_59 = some mv3FnOps_59 := by
  have hval : mv3FnOps_59.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_59__val_all
  have henc : mv3FnBody_59.data.toList = (mv3FnOps_59.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_59__body_eq, mv3Fn_59__enc_all]
  exact decode_of_list_eq mv3FnBody_59 mv3FnOps_59 henc hval
def mv3Fn_60__c0 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 15, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke]
private def mv3Fn_60__b0 : List UInt8 := [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6b, 0x6b, 0x6b, 0x6b, 0x5f, 0x79, 0x95, 0x01, 0x19, 0x8a]
theorem mv3Fn_60__sz_c0 : mv3Fn_60__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c0 : mv3Fn_60__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c0 : (mv3Fn_60__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b0 := by decide
def mv3Fn_60__c1 : Array Opcode := #[.opSwap, .opSmallInt 16, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opSwap, .op2Dup, .opSmallInt 3, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20])]
private def mv3Fn_60__b1 : List UInt8 := [0x7c, 0x60, 0x79, 0x95, 0x01, 0x19, 0x8a, 0x7c, 0x6e, 0x53, 0x8a, 0x6b, 0x6b, 0x6b, 0x02, 0x80, 0x00, 0x7f, 0x02, 0x80, 0x00, 0x7f, 0x02, 0x80, 0x00, 0x7f, 0x53, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x56, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x59, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20]
theorem mv3Fn_60__sz_c1 : mv3Fn_60__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c1 : mv3Fn_60__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c1 : (mv3Fn_60__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b1 := by decide
def mv3Fn_60__c2 : Array Opcode := #[.opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x27]), .push (.direct 1) (ByteArray.mk #[0x57]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x7e]), .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opSmallInt 15, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 6, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x33]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x36]), .push (.direct 1) (ByteArray.mk #[0x7b])]
private def mv3Fn_60__b2 : List UInt8 := [0x7f, 0x01, 0x20, 0x7f, 0x5c, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x6c, 0x6c, 0x6c, 0x01, 0x4e, 0x01, 0x27, 0x01, 0x57, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x7e, 0x02, 0x9f, 0x00, 0x5f, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x56, 0x53, 0x01, 0x33, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x36, 0x01, 0x7b]
theorem mv3Fn_60__sz_c2 : mv3Fn_60__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c2 : mv3Fn_60__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c2 : (mv3Fn_60__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b2 := by decide
def mv3Fn_60__c3 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xab, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x75]), .push (.direct 2) (ByteArray.mk #[0xa5, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x5a]), .push (.direct 1) (ByteArray.mk #[0x2d]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x51]), .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x39]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4e])]
private def mv3Fn_60__b3 : List UInt8 := [0x02, 0xab, 0x00, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x2a, 0x01, 0x75, 0x02, 0xa5, 0x00, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x5a, 0x01, 0x2d, 0x01, 0x5d, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x02, 0xa2, 0x00, 0x01, 0x51, 0x02, 0x81, 0x00, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x12, 0x59, 0x01, 0x39, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x02, 0x9c, 0x00, 0x01, 0x4e]
theorem mv3Fn_60__sz_c3 : mv3Fn_60__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c3 : mv3Fn_60__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c3 : (mv3Fn_60__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b3 := by decide
def mv3Fn_60__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x7e]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 12, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x36]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .opSmallInt 12, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54])]
private def mv3Fn_60__b4 : List UInt8 := [0x01, 0x7e, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x5c, 0x56, 0x01, 0x36, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x54, 0x01, 0x2a, 0x01, 0x5a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x02, 0x84, 0x00, 0x02, 0xa2, 0x00, 0x01, 0x12, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x78, 0x02, 0x9c, 0x00, 0x5c, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x02, 0xa8, 0x00, 0x01, 0x54]
theorem mv3Fn_60__sz_c4 : mv3Fn_60__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c4 : mv3Fn_60__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c4 : (mv3Fn_60__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b4 := by decide
def mv3Fn_60__c5 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv3Fn_60__b5 : List UInt8 := [0x02, 0x84, 0x00, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x30, 0x01, 0x78, 0x02, 0xa8, 0x00, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x01, 0x60, 0x01, 0x30, 0x01, 0x60, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x6d, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c]
theorem mv3Fn_60__sz_c5 : mv3Fn_60__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c5 : mv3Fn_60__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c5 : (mv3Fn_60__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b5 := by decide
def mv3Fn_60__c6 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .opFromAltStack]
private def mv3Fn_60__b6 : List UInt8 := [0x01, 0x4f, 0x8a, 0x6c]
theorem mv3Fn_60__sz_c6 : mv3Fn_60__c6.size = 3 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__val_c6 : mv3Fn_60__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_60__enc_c6 : (mv3Fn_60__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_60__b6 := by decide
def mv3Fn_60__t0_0 : Array Opcode := mv3Fn_60__c0 ++ mv3Fn_60__c1
theorem mv3Fn_60__sz_t0_0 : mv3Fn_60__t0_0.size = 80 := by simp [mv3Fn_60__t0_0, mv3Fn_60__sz_c0, mv3Fn_60__sz_c1]
def mv3Fn_60__t0_1 : Array Opcode := mv3Fn_60__c2 ++ mv3Fn_60__c3
theorem mv3Fn_60__sz_t0_1 : mv3Fn_60__t0_1.size = 80 := by simp [mv3Fn_60__t0_1, mv3Fn_60__sz_c2, mv3Fn_60__sz_c3]
def mv3Fn_60__t0_2 : Array Opcode := mv3Fn_60__c4 ++ mv3Fn_60__c5
theorem mv3Fn_60__sz_t0_2 : mv3Fn_60__t0_2.size = 80 := by simp [mv3Fn_60__t0_2, mv3Fn_60__sz_c4, mv3Fn_60__sz_c5]
def mv3Fn_60__t1_0 : Array Opcode := mv3Fn_60__t0_0 ++ mv3Fn_60__t0_1
theorem mv3Fn_60__sz_t1_0 : mv3Fn_60__t1_0.size = 160 := by simp [mv3Fn_60__t1_0, mv3Fn_60__sz_t0_0, mv3Fn_60__sz_t0_1]
def mv3Fn_60__t1_1 : Array Opcode := mv3Fn_60__t0_2 ++ mv3Fn_60__c6
theorem mv3Fn_60__sz_t1_1 : mv3Fn_60__t1_1.size = 83 := by simp [mv3Fn_60__t1_1, mv3Fn_60__sz_t0_2, mv3Fn_60__sz_c6]
def mv3FnOps_60 : Array Opcode := mv3Fn_60__t1_0 ++ mv3Fn_60__t1_1
theorem mv3FnOps_60_size : mv3FnOps_60.size = 243 := by simp [mv3FnOps_60, mv3Fn_60__sz_t1_0, mv3Fn_60__sz_t1_1]
private theorem mv3Fn_60__toList_eq : mv3FnOps_60.toList = (mv3Fn_60__c0.toList ++ mv3Fn_60__c1.toList ++ mv3Fn_60__c2.toList ++ mv3Fn_60__c3.toList ++ mv3Fn_60__c4.toList ++ mv3Fn_60__c5.toList ++ mv3Fn_60__c6.toList) := by
  simp only [mv3FnOps_60, mv3Fn_60__t1_1, mv3Fn_60__t1_0, mv3Fn_60__t0_2, mv3Fn_60__t0_1, mv3Fn_60__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_60__body_eq : mv3FnBody_60.data.toList = [mv3Fn_60__b0, mv3Fn_60__b1, mv3Fn_60__b2, mv3Fn_60__b3, mv3Fn_60__b4, mv3Fn_60__b5, mv3Fn_60__b6].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_60.data.toList] [] [mv3Fn_60__b0, mv3Fn_60__b1, mv3Fn_60__b2, mv3Fn_60__b3, mv3Fn_60__b4, mv3Fn_60__b5, mv3Fn_60__b6] (by decide)
  simpa using h
private theorem mv3Fn_60__val_all : mv3FnOps_60.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_60__c0.toList ++ mv3Fn_60__c1.toList ++ mv3Fn_60__c2.toList ++ mv3Fn_60__c3.toList ++ mv3Fn_60__c4.toList ++ mv3Fn_60__c5.toList ++ mv3Fn_60__c6.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_60__val_c0, mv3_toList_all_of_array_all mv3Fn_60__val_c1, mv3_toList_all_of_array_all mv3Fn_60__val_c2, mv3_toList_all_of_array_all mv3Fn_60__val_c3, mv3_toList_all_of_array_all mv3Fn_60__val_c4, mv3_toList_all_of_array_all mv3Fn_60__val_c5, mv3_toList_all_of_array_all mv3Fn_60__val_c6, Bool.and_self]
  rw [mv3Fn_60__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_60__enc_all : (mv3FnOps_60.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_60__b0, mv3Fn_60__b1, mv3Fn_60__b2, mv3Fn_60__b3, mv3Fn_60__b4, mv3Fn_60__b5, mv3Fn_60__b6].flatten := by
  have he0 : ((mv3Fn_60__c0.toList ++ mv3Fn_60__c1.toList ++ mv3Fn_60__c2.toList ++ mv3Fn_60__c3.toList ++ mv3Fn_60__c4.toList ++ mv3Fn_60__c5.toList ++ mv3Fn_60__c6.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_60__b0 ++ mv3Fn_60__b1 ++ mv3Fn_60__b2 ++ mv3Fn_60__b3 ++ mv3Fn_60__b4 ++ mv3Fn_60__b5 ++ mv3Fn_60__b6) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_60__enc_c0, mv3Fn_60__enc_c1, mv3Fn_60__enc_c2, mv3Fn_60__enc_c3, mv3Fn_60__enc_c4, mv3Fn_60__enc_c5, mv3Fn_60__enc_c6]
  rw [mv3Fn_60__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_60 : decodeBytecode mv3FnBody_60 = some mv3FnOps_60 := by
  have hval : mv3FnOps_60.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_60__val_all
  have henc : mv3FnBody_60.data.toList = (mv3FnOps_60.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_60__body_eq, mv3Fn_60__enc_all]
  exact decode_of_list_eq mv3FnBody_60 mv3FnOps_60 henc hval
def mv3FnOps_61 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 4, .opToAltStack, .opBegin, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_61 : decodeBytecode mv3FnBody_61 = some mv3FnOps_61 :=
  decode_direct_small mv3FnBody_61 mv3FnOps_61 (by decide) (by decide)
theorem mv3FnOps_61_size : mv3FnOps_61.size = 50 := rfl
def mv3Fn_62__c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opDrop, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick]
private def mv3Fn_62__b0 : List UInt8 := [0x76, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x75, 0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79]
theorem mv3Fn_62__sz_c0 : mv3Fn_62__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c0 : mv3Fn_62__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c0 : (mv3Fn_62__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b0 := by decide
def mv3Fn_62__c1 : Array Opcode := #[.opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd]
private def mv3Fn_62__b1 : List UInt8 := [0x5d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93]
theorem mv3Fn_62__sz_c1 : mv3Fn_62__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c1 : mv3Fn_62__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c1 : (mv3Fn_62__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b1 := by decide
def mv3Fn_62__c2 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 15, .opPick]
private def mv3Fn_62__b2 : List UInt8 := [0x02, 0x8d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x01, 0x17, 0x8a, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79]
theorem mv3Fn_62__sz_c2 : mv3Fn_62__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c2 : mv3Fn_62__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c2 : (mv3Fn_62__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b2 := by decide
def mv3Fn_62__c3 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick]
private def mv3Fn_62__b3 : List UInt8 := [0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79]
theorem mv3Fn_62__sz_c3 : mv3Fn_62__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c3 : mv3Fn_62__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c3 : (mv3Fn_62__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b3 := by decide
def mv3Fn_62__c4 : Array Opcode := #[.opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd]
private def mv3Fn_62__b4 : List UInt8 := [0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x01, 0x17, 0x8a, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93]
theorem mv3Fn_62__sz_c4 : mv3Fn_62__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c4 : mv3Fn_62__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c4 : (mv3Fn_62__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b4 := by decide
def mv3Fn_62__c5 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick]
private def mv3Fn_62__b5 : List UInt8 := [0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79]
theorem mv3Fn_62__sz_c5 : mv3Fn_62__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c5 : mv3Fn_62__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c5 : (mv3Fn_62__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b5 := by decide
def mv3Fn_62__c6 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .push (.direct 1) (ByteArray.mk #[0x17])]
private def mv3Fn_62__b6 : List UInt8 := [0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x01, 0x17]
theorem mv3Fn_62__sz_c6 : mv3Fn_62__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c6 : mv3Fn_62__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c6 : (mv3Fn_62__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b6 := by decide
def mv3Fn_62__c7 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd]
private def mv3Fn_62__b7 : List UInt8 := [0x8a, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93]
theorem mv3Fn_62__sz_c7 : mv3Fn_62__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c7 : mv3Fn_62__c7.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c7 : (mv3Fn_62__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b7 := by decide
def mv3Fn_62__c8 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick]
private def mv3Fn_62__b8 : List UInt8 := [0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79]
theorem mv3Fn_62__sz_c8 : mv3Fn_62__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c8 : mv3Fn_62__c8.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c8 : (mv3Fn_62__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b8 := by decide
def mv3Fn_62__c9 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick]
private def mv3Fn_62__b9 : List UInt8 := [0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x01, 0x17, 0x8a, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79]
theorem mv3Fn_62__sz_c9 : mv3Fn_62__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c9 : mv3Fn_62__c9.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c9 : (mv3Fn_62__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b9 := by decide
def mv3Fn_62__c10 : Array Opcode := #[.opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd]
private def mv3Fn_62__b10 : List UInt8 := [0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93]
theorem mv3Fn_62__sz_c10 : mv3Fn_62__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c10 : mv3Fn_62__c10.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c10 : (mv3Fn_62__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b10 := by decide
def mv3Fn_62__c11 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick]
private def mv3Fn_62__b11 : List UInt8 := [0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x50, 0x01, 0x17, 0x8a, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79]
theorem mv3Fn_62__sz_c11 : mv3Fn_62__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c11 : mv3Fn_62__c11.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c11 : (mv3Fn_62__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b11 := by decide
def mv3Fn_62__c12 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick]
private def mv3Fn_62__b12 : List UInt8 := [0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79]
theorem mv3Fn_62__sz_c12 : mv3Fn_62__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c12 : mv3Fn_62__c12.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c12 : (mv3Fn_62__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b12 := by decide
def mv3Fn_62__c13 : Array Opcode := #[.opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd]
private def mv3Fn_62__b13 : List UInt8 := [0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x01, 0x17, 0x8a, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93]
theorem mv3Fn_62__sz_c13 : mv3Fn_62__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c13 : mv3Fn_62__c13.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c13 : (mv3Fn_62__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b13 := by decide
def mv3Fn_62__c14 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick]
private def mv3Fn_62__b14 : List UInt8 := [0x01, 0x23, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79]
theorem mv3Fn_62__sz_c14 : mv3Fn_62__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c14 : mv3Fn_62__c14.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c14 : (mv3Fn_62__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b14 := by decide
def mv3Fn_62__c15 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x17])]
private def mv3Fn_62__b15 : List UInt8 := [0x95, 0x93, 0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x01, 0x17]
theorem mv3Fn_62__sz_c15 : mv3Fn_62__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c15 : mv3Fn_62__c15.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c15 : (mv3Fn_62__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b15 := by decide
def mv3Fn_62__c16 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd]
private def mv3Fn_62__b16 : List UInt8 := [0x8a, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17, 0x79, 0x5c, 0x79, 0x95, 0x93]
theorem mv3Fn_62__sz_c16 : mv3Fn_62__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c16 : mv3Fn_62__c16.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c16 : (mv3Fn_62__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b16 := by decide
def mv3Fn_62__c17 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick]
private def mv3Fn_62__b17 : List UInt8 := [0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x1e, 0x79, 0x55, 0x79]
theorem mv3Fn_62__sz_c17 : mv3Fn_62__c17.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c17 : mv3Fn_62__c17.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c17 : (mv3Fn_62__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b17 := by decide
def mv3Fn_62__c18 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 7, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
private def mv3Fn_62__b18 : List UInt8 := [0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x57, 0x8a, 0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x01, 0x11, 0x8a, 0x76, 0x76, 0x01, 0x11, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x11, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d]
theorem mv3Fn_62__sz_c18 : mv3Fn_62__c18.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c18 : mv3Fn_62__c18.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c18 : (mv3Fn_62__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b18 := by decide
def mv3Fn_62__c19 : Array Opcode := #[.op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv3Fn_62__b19 : List UInt8 := [0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
theorem mv3Fn_62__sz_c19 : mv3Fn_62__c19.size = 5 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__val_c19 : mv3Fn_62__c19.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_62__enc_c19 : (mv3Fn_62__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_62__b19 := by decide
def mv3Fn_62__t0_0 : Array Opcode := mv3Fn_62__c0 ++ mv3Fn_62__c1
theorem mv3Fn_62__sz_t0_0 : mv3Fn_62__t0_0.size = 80 := by simp [mv3Fn_62__t0_0, mv3Fn_62__sz_c0, mv3Fn_62__sz_c1]
def mv3Fn_62__t0_1 : Array Opcode := mv3Fn_62__c2 ++ mv3Fn_62__c3
theorem mv3Fn_62__sz_t0_1 : mv3Fn_62__t0_1.size = 80 := by simp [mv3Fn_62__t0_1, mv3Fn_62__sz_c2, mv3Fn_62__sz_c3]
def mv3Fn_62__t0_2 : Array Opcode := mv3Fn_62__c4 ++ mv3Fn_62__c5
theorem mv3Fn_62__sz_t0_2 : mv3Fn_62__t0_2.size = 80 := by simp [mv3Fn_62__t0_2, mv3Fn_62__sz_c4, mv3Fn_62__sz_c5]
def mv3Fn_62__t0_3 : Array Opcode := mv3Fn_62__c6 ++ mv3Fn_62__c7
theorem mv3Fn_62__sz_t0_3 : mv3Fn_62__t0_3.size = 80 := by simp [mv3Fn_62__t0_3, mv3Fn_62__sz_c6, mv3Fn_62__sz_c7]
def mv3Fn_62__t0_4 : Array Opcode := mv3Fn_62__c8 ++ mv3Fn_62__c9
theorem mv3Fn_62__sz_t0_4 : mv3Fn_62__t0_4.size = 80 := by simp [mv3Fn_62__t0_4, mv3Fn_62__sz_c8, mv3Fn_62__sz_c9]
def mv3Fn_62__t0_5 : Array Opcode := mv3Fn_62__c10 ++ mv3Fn_62__c11
theorem mv3Fn_62__sz_t0_5 : mv3Fn_62__t0_5.size = 80 := by simp [mv3Fn_62__t0_5, mv3Fn_62__sz_c10, mv3Fn_62__sz_c11]
def mv3Fn_62__t0_6 : Array Opcode := mv3Fn_62__c12 ++ mv3Fn_62__c13
theorem mv3Fn_62__sz_t0_6 : mv3Fn_62__t0_6.size = 80 := by simp [mv3Fn_62__t0_6, mv3Fn_62__sz_c12, mv3Fn_62__sz_c13]
def mv3Fn_62__t0_7 : Array Opcode := mv3Fn_62__c14 ++ mv3Fn_62__c15
theorem mv3Fn_62__sz_t0_7 : mv3Fn_62__t0_7.size = 80 := by simp [mv3Fn_62__t0_7, mv3Fn_62__sz_c14, mv3Fn_62__sz_c15]
def mv3Fn_62__t0_8 : Array Opcode := mv3Fn_62__c16 ++ mv3Fn_62__c17
theorem mv3Fn_62__sz_t0_8 : mv3Fn_62__t0_8.size = 80 := by simp [mv3Fn_62__t0_8, mv3Fn_62__sz_c16, mv3Fn_62__sz_c17]
def mv3Fn_62__t0_9 : Array Opcode := mv3Fn_62__c18 ++ mv3Fn_62__c19
theorem mv3Fn_62__sz_t0_9 : mv3Fn_62__t0_9.size = 45 := by simp [mv3Fn_62__t0_9, mv3Fn_62__sz_c18, mv3Fn_62__sz_c19]
def mv3Fn_62__t1_0 : Array Opcode := mv3Fn_62__t0_0 ++ mv3Fn_62__t0_1
theorem mv3Fn_62__sz_t1_0 : mv3Fn_62__t1_0.size = 160 := by simp [mv3Fn_62__t1_0, mv3Fn_62__sz_t0_0, mv3Fn_62__sz_t0_1]
def mv3Fn_62__t1_1 : Array Opcode := mv3Fn_62__t0_2 ++ mv3Fn_62__t0_3
theorem mv3Fn_62__sz_t1_1 : mv3Fn_62__t1_1.size = 160 := by simp [mv3Fn_62__t1_1, mv3Fn_62__sz_t0_2, mv3Fn_62__sz_t0_3]
def mv3Fn_62__t1_2 : Array Opcode := mv3Fn_62__t0_4 ++ mv3Fn_62__t0_5
theorem mv3Fn_62__sz_t1_2 : mv3Fn_62__t1_2.size = 160 := by simp [mv3Fn_62__t1_2, mv3Fn_62__sz_t0_4, mv3Fn_62__sz_t0_5]
def mv3Fn_62__t1_3 : Array Opcode := mv3Fn_62__t0_6 ++ mv3Fn_62__t0_7
theorem mv3Fn_62__sz_t1_3 : mv3Fn_62__t1_3.size = 160 := by simp [mv3Fn_62__t1_3, mv3Fn_62__sz_t0_6, mv3Fn_62__sz_t0_7]
def mv3Fn_62__t1_4 : Array Opcode := mv3Fn_62__t0_8 ++ mv3Fn_62__t0_9
theorem mv3Fn_62__sz_t1_4 : mv3Fn_62__t1_4.size = 125 := by simp [mv3Fn_62__t1_4, mv3Fn_62__sz_t0_8, mv3Fn_62__sz_t0_9]
def mv3Fn_62__t2_0 : Array Opcode := mv3Fn_62__t1_0 ++ mv3Fn_62__t1_1
theorem mv3Fn_62__sz_t2_0 : mv3Fn_62__t2_0.size = 320 := by simp [mv3Fn_62__t2_0, mv3Fn_62__sz_t1_0, mv3Fn_62__sz_t1_1]
def mv3Fn_62__t2_1 : Array Opcode := mv3Fn_62__t1_2 ++ mv3Fn_62__t1_3
theorem mv3Fn_62__sz_t2_1 : mv3Fn_62__t2_1.size = 320 := by simp [mv3Fn_62__t2_1, mv3Fn_62__sz_t1_2, mv3Fn_62__sz_t1_3]
def mv3Fn_62__t3_0 : Array Opcode := mv3Fn_62__t2_0 ++ mv3Fn_62__t2_1
theorem mv3Fn_62__sz_t3_0 : mv3Fn_62__t3_0.size = 640 := by simp [mv3Fn_62__t3_0, mv3Fn_62__sz_t2_0, mv3Fn_62__sz_t2_1]
def mv3FnOps_62 : Array Opcode := mv3Fn_62__t3_0 ++ mv3Fn_62__t1_4
theorem mv3FnOps_62_size : mv3FnOps_62.size = 765 := by simp [mv3FnOps_62, mv3Fn_62__sz_t3_0, mv3Fn_62__sz_t1_4]
private theorem mv3Fn_62__toList_eq : mv3FnOps_62.toList = (mv3Fn_62__c0.toList ++ mv3Fn_62__c1.toList ++ mv3Fn_62__c2.toList ++ mv3Fn_62__c3.toList ++ mv3Fn_62__c4.toList ++ mv3Fn_62__c5.toList ++ mv3Fn_62__c6.toList ++ mv3Fn_62__c7.toList ++ mv3Fn_62__c8.toList ++ mv3Fn_62__c9.toList ++ mv3Fn_62__c10.toList ++ mv3Fn_62__c11.toList ++ mv3Fn_62__c12.toList ++ mv3Fn_62__c13.toList ++ mv3Fn_62__c14.toList ++ mv3Fn_62__c15.toList ++ mv3Fn_62__c16.toList ++ mv3Fn_62__c17.toList ++ mv3Fn_62__c18.toList ++ mv3Fn_62__c19.toList) := by
  simp only [mv3FnOps_62, mv3Fn_62__t3_0, mv3Fn_62__t2_1, mv3Fn_62__t2_0, mv3Fn_62__t1_4, mv3Fn_62__t1_3, mv3Fn_62__t1_2, mv3Fn_62__t1_1, mv3Fn_62__t1_0, mv3Fn_62__t0_9, mv3Fn_62__t0_8, mv3Fn_62__t0_7, mv3Fn_62__t0_6, mv3Fn_62__t0_5, mv3Fn_62__t0_4, mv3Fn_62__t0_3, mv3Fn_62__t0_2, mv3Fn_62__t0_1, mv3Fn_62__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_62__body_eq : mv3FnBody_62.data.toList = [mv3Fn_62__b0, mv3Fn_62__b1, mv3Fn_62__b2, mv3Fn_62__b3, mv3Fn_62__b4, mv3Fn_62__b5, mv3Fn_62__b6, mv3Fn_62__b7, mv3Fn_62__b8, mv3Fn_62__b9, mv3Fn_62__b10, mv3Fn_62__b11, mv3Fn_62__b12, mv3Fn_62__b13, mv3Fn_62__b14, mv3Fn_62__b15, mv3Fn_62__b16, mv3Fn_62__b17, mv3Fn_62__b18, mv3Fn_62__b19].flatten := by
  have h := p3EqChunkStreams_sound 3740 [] [mv3FnBody_62.data.toList] [] [mv3Fn_62__b0, mv3Fn_62__b1, mv3Fn_62__b2, mv3Fn_62__b3, mv3Fn_62__b4, mv3Fn_62__b5, mv3Fn_62__b6, mv3Fn_62__b7, mv3Fn_62__b8, mv3Fn_62__b9, mv3Fn_62__b10, mv3Fn_62__b11, mv3Fn_62__b12, mv3Fn_62__b13, mv3Fn_62__b14, mv3Fn_62__b15, mv3Fn_62__b16, mv3Fn_62__b17, mv3Fn_62__b18, mv3Fn_62__b19] (by decide)
  simpa using h
private theorem mv3Fn_62__val_all : mv3FnOps_62.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_62__c0.toList ++ mv3Fn_62__c1.toList ++ mv3Fn_62__c2.toList ++ mv3Fn_62__c3.toList ++ mv3Fn_62__c4.toList ++ mv3Fn_62__c5.toList ++ mv3Fn_62__c6.toList ++ mv3Fn_62__c7.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_62__val_c0, mv3_toList_all_of_array_all mv3Fn_62__val_c1, mv3_toList_all_of_array_all mv3Fn_62__val_c2, mv3_toList_all_of_array_all mv3Fn_62__val_c3, mv3_toList_all_of_array_all mv3Fn_62__val_c4, mv3_toList_all_of_array_all mv3Fn_62__val_c5, mv3_toList_all_of_array_all mv3Fn_62__val_c6, mv3_toList_all_of_array_all mv3Fn_62__val_c7, Bool.and_self]
  have hv1 : (mv3Fn_62__c8.toList ++ mv3Fn_62__c9.toList ++ mv3Fn_62__c10.toList ++ mv3Fn_62__c11.toList ++ mv3Fn_62__c12.toList ++ mv3Fn_62__c13.toList ++ mv3Fn_62__c14.toList ++ mv3Fn_62__c15.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_62__val_c8, mv3_toList_all_of_array_all mv3Fn_62__val_c9, mv3_toList_all_of_array_all mv3Fn_62__val_c10, mv3_toList_all_of_array_all mv3Fn_62__val_c11, mv3_toList_all_of_array_all mv3Fn_62__val_c12, mv3_toList_all_of_array_all mv3Fn_62__val_c13, mv3_toList_all_of_array_all mv3Fn_62__val_c14, mv3_toList_all_of_array_all mv3Fn_62__val_c15, Bool.and_self]
  have hv2 : (mv3Fn_62__c16.toList ++ mv3Fn_62__c17.toList ++ mv3Fn_62__c18.toList ++ mv3Fn_62__c19.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_62__val_c16, mv3_toList_all_of_array_all mv3Fn_62__val_c17, mv3_toList_all_of_array_all mv3Fn_62__val_c18, mv3_toList_all_of_array_all mv3Fn_62__val_c19, Bool.and_self]
  rw [mv3Fn_62__toList_eq]
  have hall := mv3_all_append (mv3_all_append (hv0) hv1) hv2
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_62__enc_all : (mv3FnOps_62.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_62__b0, mv3Fn_62__b1, mv3Fn_62__b2, mv3Fn_62__b3, mv3Fn_62__b4, mv3Fn_62__b5, mv3Fn_62__b6, mv3Fn_62__b7, mv3Fn_62__b8, mv3Fn_62__b9, mv3Fn_62__b10, mv3Fn_62__b11, mv3Fn_62__b12, mv3Fn_62__b13, mv3Fn_62__b14, mv3Fn_62__b15, mv3Fn_62__b16, mv3Fn_62__b17, mv3Fn_62__b18, mv3Fn_62__b19].flatten := by
  have he0 : ((mv3Fn_62__c0.toList ++ mv3Fn_62__c1.toList ++ mv3Fn_62__c2.toList ++ mv3Fn_62__c3.toList ++ mv3Fn_62__c4.toList ++ mv3Fn_62__c5.toList ++ mv3Fn_62__c6.toList ++ mv3Fn_62__c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_62__b0 ++ mv3Fn_62__b1 ++ mv3Fn_62__b2 ++ mv3Fn_62__b3 ++ mv3Fn_62__b4 ++ mv3Fn_62__b5 ++ mv3Fn_62__b6 ++ mv3Fn_62__b7) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_62__enc_c0, mv3Fn_62__enc_c1, mv3Fn_62__enc_c2, mv3Fn_62__enc_c3, mv3Fn_62__enc_c4, mv3Fn_62__enc_c5, mv3Fn_62__enc_c6, mv3Fn_62__enc_c7]
  have he1 : ((mv3Fn_62__c8.toList ++ mv3Fn_62__c9.toList ++ mv3Fn_62__c10.toList ++ mv3Fn_62__c11.toList ++ mv3Fn_62__c12.toList ++ mv3Fn_62__c13.toList ++ mv3Fn_62__c14.toList ++ mv3Fn_62__c15.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_62__b8 ++ mv3Fn_62__b9 ++ mv3Fn_62__b10 ++ mv3Fn_62__b11 ++ mv3Fn_62__b12 ++ mv3Fn_62__b13 ++ mv3Fn_62__b14 ++ mv3Fn_62__b15) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_62__enc_c8, mv3Fn_62__enc_c9, mv3Fn_62__enc_c10, mv3Fn_62__enc_c11, mv3Fn_62__enc_c12, mv3Fn_62__enc_c13, mv3Fn_62__enc_c14, mv3Fn_62__enc_c15]
  have he2 : ((mv3Fn_62__c16.toList ++ mv3Fn_62__c17.toList ++ mv3Fn_62__c18.toList ++ mv3Fn_62__c19.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_62__b16 ++ mv3Fn_62__b17 ++ mv3Fn_62__b18 ++ mv3Fn_62__b19) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_62__enc_c16, mv3Fn_62__enc_c17, mv3Fn_62__enc_c18, mv3Fn_62__enc_c19]
  rw [mv3Fn_62__toList_eq]
  have hall := mv3_enc_append (mv3_enc_append (he0) he1) he2
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_62 : decodeBytecode mv3FnBody_62 = some mv3FnOps_62 := by
  have hval : mv3FnOps_62.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_62__val_all
  have henc : mv3FnBody_62.data.toList = (mv3FnOps_62.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_62__body_eq, mv3Fn_62__enc_all]
  exact decode_of_list_eq mv3FnBody_62 mv3FnOps_62 henc hval
def mv3Fn_63__c0 : Array Opcode := #[.opSize, .opSmallInt 4, .opPick, .opNumEqualVerify, .opToAltStack, .opSize, .opDup, .opSmallInt 4, .opMod, .opNot, .opVerify, .opSmallInt 2, .opRShiftNum, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .opDup, .opSmallInt 4, .opPick, .opLessThanOrEqual, .opVerify, .op1Negate, .opSmallInt 2, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 3, .opRoll, .opGreaterThan, .opVerify, .opSwap, .opSize, .opNot]
private def mv3Fn_63__b0 : List UInt8 := [0x82, 0x54, 0x79, 0x9d, 0x6b, 0x82, 0x76, 0x54, 0x97, 0x91, 0x69, 0x52, 0x8e, 0x76, 0x00, 0xa0, 0x69, 0x76, 0x54, 0x79, 0xa1, 0x69, 0x4f, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x53, 0x7a, 0xa0, 0x69, 0x7c, 0x82, 0x91]
theorem mv3Fn_63__sz_c0 : mv3Fn_63__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__val_c0 : mv3Fn_63__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__enc_c0 : (mv3Fn_63__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_63__b0 := by decide
def mv3Fn_63__c1 : Array Opcode := #[.opUntil, .opDrop, .opSmallInt 3, .opPick, .opLessThan, .opVerify, .opSmallInt 3, .opRoll, .opDrop, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]), .push .op0 ByteArray.empty, .opBegin, .opSmallInt 5, .opPick, .opSmallInt 2, .opCat, .opOver, .opSmallInt 1, .opNum2Bin, .opCat, .opSha256, .opBegin, .opFromAltStack, .opSize, .opIf, .opSmallInt 1, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 5, .opPick, .opLessThan, .opVerify, .opSwap, .opSmallInt 4, .opSplit, .opSwap]
private def mv3Fn_63__b1 : List UInt8 := [0x66, 0x75, 0x53, 0x79, 0x9f, 0x69, 0x53, 0x7a, 0x75, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x65, 0x55, 0x79, 0x52, 0x7e, 0x78, 0x51, 0x80, 0x7e, 0xa8, 0x65, 0x6c, 0x82, 0x63, 0x51, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x55, 0x79, 0x9f, 0x69, 0x7c, 0x54, 0x7f, 0x7c]
theorem mv3Fn_63__sz_c1 : mv3Fn_63__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__val_c1 : mv3Fn_63__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__enc_c1 : (mv3Fn_63__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_63__b1 := by decide
def mv3Fn_63__c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 7, .opPick, .opMod, .opSmallInt 6, .opPick, .opSmallInt 3, .opPick, .opSmallInt 2, .opLShiftNum, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opNumEqualVerify, .opSwap, .opSmallInt 1, .opSwap, .opLShiftNum, .opSmallInt 4, .opNum2Bin, .opSmallInt 3, .opRoll, .opOr, .opRot, .opRot, .opElse, .opToAltStack, .opDrop, .push .op0 ByteArray.empty, .opEndIf, .opSize, .opNot, .opUntil]
private def mv3Fn_63__b2 : List UInt8 := [0x01, 0x00, 0x7e, 0x81, 0x57, 0x79, 0x97, 0x56, 0x79, 0x53, 0x79, 0x52, 0x8d, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x9d, 0x7c, 0x51, 0x7c, 0x8d, 0x54, 0x80, 0x53, 0x7a, 0x85, 0x7b, 0x7b, 0x67, 0x6b, 0x75, 0x00, 0x68, 0x82, 0x91, 0x66]
theorem mv3Fn_63__sz_c2 : mv3Fn_63__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__val_c2 : mv3Fn_63__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__enc_c2 : (mv3Fn_63__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_63__b2 := by decide
def mv3Fn_63__c3 : Array Opcode := #[.opDrop, .op1Add, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 1, .opRot, .opLShiftNum, .op1Sub, .opNumEqualVerify, .op2Drop, .opDrop]
private def mv3Fn_63__b3 : List UInt8 := [0x75, 0x8b, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x51, 0x7b, 0x8d, 0x8c, 0x9d, 0x6d, 0x75]
theorem mv3Fn_63__sz_c3 : mv3Fn_63__c3.size = 21 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__val_c3 : mv3Fn_63__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_63__enc_c3 : (mv3Fn_63__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_63__b3 := by decide
def mv3Fn_63__t0_0 : Array Opcode := mv3Fn_63__c0 ++ mv3Fn_63__c1
theorem mv3Fn_63__sz_t0_0 : mv3Fn_63__t0_0.size = 80 := by simp [mv3Fn_63__t0_0, mv3Fn_63__sz_c0, mv3Fn_63__sz_c1]
def mv3Fn_63__t0_1 : Array Opcode := mv3Fn_63__c2 ++ mv3Fn_63__c3
theorem mv3Fn_63__sz_t0_1 : mv3Fn_63__t0_1.size = 61 := by simp [mv3Fn_63__t0_1, mv3Fn_63__sz_c2, mv3Fn_63__sz_c3]
def mv3FnOps_63 : Array Opcode := mv3Fn_63__t0_0 ++ mv3Fn_63__t0_1
theorem mv3FnOps_63_size : mv3FnOps_63.size = 141 := by simp [mv3FnOps_63, mv3Fn_63__sz_t0_0, mv3Fn_63__sz_t0_1]
private theorem mv3Fn_63__toList_eq : mv3FnOps_63.toList = (mv3Fn_63__c0.toList ++ mv3Fn_63__c1.toList ++ mv3Fn_63__c2.toList ++ mv3Fn_63__c3.toList) := by
  simp only [mv3FnOps_63, mv3Fn_63__t0_1, mv3Fn_63__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_63__body_eq : mv3FnBody_63.data.toList = [mv3Fn_63__b0, mv3Fn_63__b1, mv3Fn_63__b2, mv3Fn_63__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_63.data.toList] [] [mv3Fn_63__b0, mv3Fn_63__b1, mv3Fn_63__b2, mv3Fn_63__b3] (by decide)
  simpa using h
private theorem mv3Fn_63__val_all : mv3FnOps_63.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_63__c0.toList ++ mv3Fn_63__c1.toList ++ mv3Fn_63__c2.toList ++ mv3Fn_63__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_63__val_c0, mv3_toList_all_of_array_all mv3Fn_63__val_c1, mv3_toList_all_of_array_all mv3Fn_63__val_c2, mv3_toList_all_of_array_all mv3Fn_63__val_c3, Bool.and_self]
  rw [mv3Fn_63__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_63__enc_all : (mv3FnOps_63.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_63__b0, mv3Fn_63__b1, mv3Fn_63__b2, mv3Fn_63__b3].flatten := by
  have he0 : ((mv3Fn_63__c0.toList ++ mv3Fn_63__c1.toList ++ mv3Fn_63__c2.toList ++ mv3Fn_63__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_63__b0 ++ mv3Fn_63__b1 ++ mv3Fn_63__b2 ++ mv3Fn_63__b3) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_63__enc_c0, mv3Fn_63__enc_c1, mv3Fn_63__enc_c2, mv3Fn_63__enc_c3]
  rw [mv3Fn_63__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_63 : decodeBytecode mv3FnBody_63 = some mv3FnOps_63 := by
  have hval : mv3FnOps_63.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_63__val_all
  have henc : mv3FnBody_63.data.toList = (mv3FnOps_63.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_63__body_eq, mv3Fn_63__enc_all]
  exact decode_of_list_eq mv3FnBody_63 mv3FnOps_63 henc hval
def mv3FnOps_64 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 16, .opInvoke, .opRot, .opSmallInt 16, .opInvoke, .opRot, .opSmallInt 16, .opInvoke, .opRot]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_64 : decodeBytecode mv3FnBody_64 = some mv3FnOps_64 :=
  decode_direct_small mv3FnBody_64 mv3FnOps_64 (by decide) (by decide)
theorem mv3FnOps_64_size : mv3FnOps_64.size = 13 := rfl
def mv3FnOps_65 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 8, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_65 : decodeBytecode mv3FnBody_65 = some mv3FnOps_65 :=
  decode_direct_small mv3FnBody_65 mv3FnOps_65 (by decide) (by decide)
theorem mv3FnOps_65_size : mv3FnOps_65.size = 4 := rfl
def mv3FnOps_66 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opMod, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opMod, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_66 : decodeBytecode mv3FnBody_66 = some mv3FnOps_66 :=
  decode_direct_small mv3FnBody_66 mv3FnOps_66 (by decide) (by decide)
theorem mv3FnOps_66_size : mv3FnOps_66.size = 24 := rfl
def mv3FnOps_67 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_67 : decodeBytecode mv3FnBody_67 = some mv3FnOps_67 :=
  decode_direct_small mv3FnBody_67 mv3FnOps_67 (by decide) (by decide)
theorem mv3FnOps_67_size : mv3FnOps_67.size = 17 := rfl
def mv3FnOps_68 : Array Opcode := #[.opSmallInt 9, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_68 : decodeBytecode mv3FnBody_68 = some mv3FnOps_68 :=
  decode_direct_small mv3FnBody_68 mv3FnOps_68 (by decide) (by decide)
theorem mv3FnOps_68_size : mv3FnOps_68.size = 8 := rfl
def mv3FnOps_69 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_69 : decodeBytecode mv3FnBody_69 = some mv3FnOps_69 :=
  decode_direct_small mv3FnBody_69 mv3FnOps_69 (by decide) (by decide)
theorem mv3FnOps_69_size : mv3FnOps_69.size = 7 := rfl
def mv3FnOps_70 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_70 : decodeBytecode mv3FnBody_70 = some mv3FnOps_70 :=
  decode_direct_small mv3FnBody_70 mv3FnOps_70 (by decide) (by decide)
theorem mv3FnOps_70_size : mv3FnOps_70.size = 10 := rfl
def mv3FnOps_71 : Array Opcode := #[.op2Dup, .opSmallInt 3, .opInvoke, .opSmallInt 14, .opInvoke, .opAdd, .opDup, .opAdd, .op1Add, .opSwap, .opSub, .opSwap, .opSub]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_71 : decodeBytecode mv3FnBody_71 = some mv3FnOps_71 :=
  decode_direct_small mv3FnBody_71 mv3FnOps_71 (by decide) (by decide)
theorem mv3FnOps_71_size : mv3FnOps_71.size = 13 := rfl
def mv3FnOps_72 : Array Opcode := #[.op2Dup, .opSmallInt 3, .opInvoke, .opSwap, .opSub, .opSmallInt 14, .opInvoke, .opAdd, .op1Add, .opRot, .opSmallInt 3, .opInvoke, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_72 : decodeBytecode mv3FnBody_72 = some mv3FnOps_72 :=
  decode_direct_small mv3FnBody_72 mv3FnOps_72 (by decide) (by decide)
theorem mv3FnOps_72_size : mv3FnOps_72.size = 13 := rfl
def mv3FnOps_73 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_73 : decodeBytecode mv3FnBody_73 = some mv3FnOps_73 :=
  decode_direct_small mv3FnBody_73 mv3FnOps_73 (by decide) (by decide)
theorem mv3FnOps_73_size : mv3FnOps_73.size = 26 := rfl
def mv3FnOps_74 : Array Opcode := #[.opSmallInt 3, .opRoll, .op1Sub, .opSmallInt 4, .opRoll, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opRoll, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opRot, .opSwap, .opUntil, .opNip, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_74 : decodeBytecode mv3FnBody_74 = some mv3FnOps_74 :=
  decode_direct_small mv3FnBody_74 mv3FnOps_74 (by decide) (by decide)
theorem mv3FnOps_74_size : mv3FnOps_74.size = 33 := rfl
def mv3FnOps_75 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opRot, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opRot, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_75 : decodeBytecode mv3FnBody_75 = some mv3FnOps_75 :=
  decode_direct_small mv3FnBody_75 mv3FnOps_75 (by decide) (by decide)
theorem mv3FnOps_75_size : mv3FnOps_75.size = 15 := rfl
def mv3FnOps_76 : Array Opcode := #[.opSmallInt 1, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opDiv, .opLShiftNum, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push .op0 ByteArray.empty, .opFromAltStack, .opBegin, .opToAltStack, .opToAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opInvoke, .opFromAltStack, .opCat, .opFromAltStack, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_76 : decodeBytecode mv3FnBody_76 = some mv3FnOps_76 :=
  decode_direct_small mv3FnBody_76 mv3FnOps_76 (by decide) (by decide)
theorem mv3FnOps_76_size : mv3FnOps_76.size = 27 := rfl
def mv3FnOps_77 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opFromAltStack, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_77 : decodeBytecode mv3FnBody_77 = some mv3FnOps_77 :=
  decode_direct_small mv3FnBody_77 mv3FnOps_77 (by decide) (by decide)
theorem mv3FnOps_77_size : mv3FnOps_77.size = 19 := rfl
def mv3FnOps_78 : Array Opcode := #[.push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opFromAltStack, .opFromAltStack, .opSwap, .opSize, .opNot, .opToAltStack, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_78 : decodeBytecode mv3FnBody_78 = some mv3FnOps_78 :=
  decode_direct_small mv3FnBody_78 mv3FnOps_78 (by decide) (by decide)
theorem mv3FnOps_78_size : mv3FnOps_78.size = 42 := rfl
def mv3Fn_79__c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .opSmallInt 7, .opPick, .opIf, .opSwap, .opSmallInt 8, .opSplit, .opRot, .opRot, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opEndIf, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opFromAltStack, .opSwap]
private def mv3Fn_79__b0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x01, 0x30, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x57, 0x79, 0x63, 0x7c, 0x58, 0x7f, 0x7b, 0x7b, 0x58, 0x79, 0x01, 0x44, 0x8a, 0x68, 0x01, 0x16, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6c, 0x7c]
theorem mv3Fn_79__sz_c0 : mv3Fn_79__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__val_c0 : mv3Fn_79__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__enc_c0 : (mv3Fn_79__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_79__b0 := by decide
def mv3Fn_79__c1 : Array Opcode := #[.opCat, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 9, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick]
private def mv3Fn_79__b1 : List UInt8 := [0x7e, 0x6b, 0x6b, 0x6b, 0x6b, 0x7b, 0x01, 0x18, 0x7f, 0x59, 0x8a, 0x53, 0x7a, 0x59, 0x8a, 0x5a, 0x7a, 0x5a, 0x7a, 0x5a, 0x7a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x52, 0x8a, 0x56, 0x8a, 0x58, 0x79, 0x58, 0x79]
theorem mv3Fn_79__sz_c1 : mv3Fn_79__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__val_c1 : mv3Fn_79__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__enc_c1 : (mv3Fn_79__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_79__b1 := by decide
def mv3Fn_79__c2 : Array Opcode := #[.opSmallInt 8, .opPick, .opSmallInt 6, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5]
private def mv3Fn_79__b2 : List UInt8 := [0x58, 0x79, 0x56, 0x8a, 0x6c, 0x6c, 0x6c, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x6b, 0x6b, 0x6b, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x51, 0x8a, 0x52, 0x8a, 0x6c, 0x6c, 0x6c, 0x51, 0x8a, 0x52, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55]
theorem mv3Fn_79__sz_c2 : mv3Fn_79__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__val_c2 : mv3Fn_79__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__enc_c2 : (mv3Fn_79__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_79__b2 := by decide
def mv3Fn_79__c3 : Array Opcode := #[.opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 6, .opRoll, .opDrop, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def mv3Fn_79__b3 : List UInt8 := [0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x56, 0x7a, 0x75, 0x55, 0x7a, 0x75, 0x6c]
theorem mv3Fn_79__sz_c3 : mv3Fn_79__c3.size = 18 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__val_c3 : mv3Fn_79__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_79__enc_c3 : (mv3Fn_79__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_79__b3 := by decide
def mv3Fn_79__t0_0 : Array Opcode := mv3Fn_79__c0 ++ mv3Fn_79__c1
theorem mv3Fn_79__sz_t0_0 : mv3Fn_79__t0_0.size = 80 := by simp [mv3Fn_79__t0_0, mv3Fn_79__sz_c0, mv3Fn_79__sz_c1]
def mv3Fn_79__t0_1 : Array Opcode := mv3Fn_79__c2 ++ mv3Fn_79__c3
theorem mv3Fn_79__sz_t0_1 : mv3Fn_79__t0_1.size = 58 := by simp [mv3Fn_79__t0_1, mv3Fn_79__sz_c2, mv3Fn_79__sz_c3]
def mv3FnOps_79 : Array Opcode := mv3Fn_79__t0_0 ++ mv3Fn_79__t0_1
theorem mv3FnOps_79_size : mv3FnOps_79.size = 138 := by simp [mv3FnOps_79, mv3Fn_79__sz_t0_0, mv3Fn_79__sz_t0_1]
private theorem mv3Fn_79__toList_eq : mv3FnOps_79.toList = (mv3Fn_79__c0.toList ++ mv3Fn_79__c1.toList ++ mv3Fn_79__c2.toList ++ mv3Fn_79__c3.toList) := by
  simp only [mv3FnOps_79, mv3Fn_79__t0_1, mv3Fn_79__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_79__body_eq : mv3FnBody_79.data.toList = [mv3Fn_79__b0, mv3Fn_79__b1, mv3Fn_79__b2, mv3Fn_79__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_79.data.toList] [] [mv3Fn_79__b0, mv3Fn_79__b1, mv3Fn_79__b2, mv3Fn_79__b3] (by decide)
  simpa using h
private theorem mv3Fn_79__val_all : mv3FnOps_79.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_79__c0.toList ++ mv3Fn_79__c1.toList ++ mv3Fn_79__c2.toList ++ mv3Fn_79__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_79__val_c0, mv3_toList_all_of_array_all mv3Fn_79__val_c1, mv3_toList_all_of_array_all mv3Fn_79__val_c2, mv3_toList_all_of_array_all mv3Fn_79__val_c3, Bool.and_self]
  rw [mv3Fn_79__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_79__enc_all : (mv3FnOps_79.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_79__b0, mv3Fn_79__b1, mv3Fn_79__b2, mv3Fn_79__b3].flatten := by
  have he0 : ((mv3Fn_79__c0.toList ++ mv3Fn_79__c1.toList ++ mv3Fn_79__c2.toList ++ mv3Fn_79__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_79__b0 ++ mv3Fn_79__b1 ++ mv3Fn_79__b2 ++ mv3Fn_79__b3) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_79__enc_c0, mv3Fn_79__enc_c1, mv3Fn_79__enc_c2, mv3Fn_79__enc_c3]
  rw [mv3Fn_79__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_79 : decodeBytecode mv3FnBody_79 = some mv3FnOps_79 := by
  have hval : mv3FnOps_79.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_79__val_all
  have henc : mv3FnBody_79.data.toList = (mv3FnOps_79.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_79__body_eq, mv3Fn_79__enc_all]
  exact decode_of_list_eq mv3FnBody_79 mv3FnOps_79 henc hval
def mv3Fn_80__c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 9, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum]
private def mv3Fn_80__b0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x02, 0xc0, 0x00, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x01, 0x16, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x01, 0x12, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x59, 0x8a, 0x02, 0x88, 0x00, 0x8d]
theorem mv3Fn_80__sz_c0 : mv3Fn_80__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__val_c0 : mv3Fn_80__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__enc_c0 : (mv3Fn_80__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_80__b0 := by decide
def mv3Fn_80__c1 : Array Opcode := #[.opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 9, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .opSmallInt 10, .opInvoke, .opAdd]
private def mv3Fn_80__b1 : List UInt8 := [0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x59, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x5a, 0x8a, 0x93]
theorem mv3Fn_80__sz_c1 : mv3Fn_80__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__val_c1 : mv3Fn_80__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__enc_c1 : (mv3Fn_80__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_80__b1 := by decide
def mv3Fn_80__c2 : Array Opcode := #[.opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opFromAltStack, .opDup, .opToAltStack, .opDup, .opAdd, .opAdd, .opSmallInt 7, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 6, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick]
private def mv3Fn_80__b2 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76, 0x93, 0x93, 0x57, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x56, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79]
theorem mv3Fn_80__sz_c2 : mv3Fn_80__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__val_c2 : mv3Fn_80__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__enc_c2 : (mv3Fn_80__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_80__b2 := by decide
def mv3Fn_80__c3 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSmallInt 10, .opInvoke, .opAdd, .opSmallInt 10, .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def mv3Fn_80__b3 : List UInt8 := [0x54, 0x7a, 0x5a, 0x8a, 0x93, 0x5a, 0x8a, 0x6c, 0x93, 0x57, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x55, 0x7a, 0x75, 0x6c]
theorem mv3Fn_80__sz_c3 : mv3Fn_80__c3.size = 33 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__val_c3 : mv3Fn_80__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_80__enc_c3 : (mv3Fn_80__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_80__b3 := by decide
def mv3Fn_80__t0_0 : Array Opcode := mv3Fn_80__c0 ++ mv3Fn_80__c1
theorem mv3Fn_80__sz_t0_0 : mv3Fn_80__t0_0.size = 80 := by simp [mv3Fn_80__t0_0, mv3Fn_80__sz_c0, mv3Fn_80__sz_c1]
def mv3Fn_80__t0_1 : Array Opcode := mv3Fn_80__c2 ++ mv3Fn_80__c3
theorem mv3Fn_80__sz_t0_1 : mv3Fn_80__t0_1.size = 73 := by simp [mv3Fn_80__t0_1, mv3Fn_80__sz_c2, mv3Fn_80__sz_c3]
def mv3FnOps_80 : Array Opcode := mv3Fn_80__t0_0 ++ mv3Fn_80__t0_1
theorem mv3FnOps_80_size : mv3FnOps_80.size = 153 := by simp [mv3FnOps_80, mv3Fn_80__sz_t0_0, mv3Fn_80__sz_t0_1]
private theorem mv3Fn_80__toList_eq : mv3FnOps_80.toList = (mv3Fn_80__c0.toList ++ mv3Fn_80__c1.toList ++ mv3Fn_80__c2.toList ++ mv3Fn_80__c3.toList) := by
  simp only [mv3FnOps_80, mv3Fn_80__t0_1, mv3Fn_80__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_80__body_eq : mv3FnBody_80.data.toList = [mv3Fn_80__b0, mv3Fn_80__b1, mv3Fn_80__b2, mv3Fn_80__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_80.data.toList] [] [mv3Fn_80__b0, mv3Fn_80__b1, mv3Fn_80__b2, mv3Fn_80__b3] (by decide)
  simpa using h
private theorem mv3Fn_80__val_all : mv3FnOps_80.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_80__c0.toList ++ mv3Fn_80__c1.toList ++ mv3Fn_80__c2.toList ++ mv3Fn_80__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_80__val_c0, mv3_toList_all_of_array_all mv3Fn_80__val_c1, mv3_toList_all_of_array_all mv3Fn_80__val_c2, mv3_toList_all_of_array_all mv3Fn_80__val_c3, Bool.and_self]
  rw [mv3Fn_80__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_80__enc_all : (mv3FnOps_80.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_80__b0, mv3Fn_80__b1, mv3Fn_80__b2, mv3Fn_80__b3].flatten := by
  have he0 : ((mv3Fn_80__c0.toList ++ mv3Fn_80__c1.toList ++ mv3Fn_80__c2.toList ++ mv3Fn_80__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_80__b0 ++ mv3Fn_80__b1 ++ mv3Fn_80__b2 ++ mv3Fn_80__b3) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_80__enc_c0, mv3Fn_80__enc_c1, mv3Fn_80__enc_c2, mv3Fn_80__enc_c3]
  rw [mv3Fn_80__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_80 : decodeBytecode mv3FnBody_80 = some mv3FnOps_80 := by
  have hval : mv3FnOps_80.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_80__val_all
  have henc : mv3FnBody_80.data.toList = (mv3FnOps_80.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_80__body_eq, mv3Fn_80__enc_all]
  exact decode_of_list_eq mv3FnBody_80 mv3FnOps_80 henc hval
def mv3FnOps_81 : Array Opcode := #[.opSmallInt 1, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opMul, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opFromAltStack, .opFromAltStack, .opRot, .opOver, .opSize, .opNip, .opNot, .opUntil, .opNip, .opNip, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_mv3FnBody_81 : decodeBytecode mv3FnBody_81 = some mv3FnOps_81 :=
  decode_direct_small mv3FnBody_81 mv3FnOps_81 (by decide) (by decide)
theorem mv3FnOps_81_size : mv3FnOps_81.size = 33 := rfl
def mv3Fn_82__c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opSmallInt 1, .opBegin, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .op2Dup, .opSmallInt 3, .opInvoke, .opTuck, .opSub, .opSmallInt 14, .opInvoke, .opAdd, .opRot, .opRot, .opSub, .opSmallInt 14, .opInvoke, .opAdd, .op2Dup, .opAdd, .opSmallInt 14, .opInvoke, .opSmallInt 2, .opLShiftNum, .op1Add, .opSwap, .opSub]
private def mv3Fn_82__b0 : List UInt8 := [0x00, 0x51, 0x65, 0x52, 0x7a, 0x01, 0x18, 0x7f, 0x6b, 0x01, 0x13, 0x8a, 0x53, 0x7a, 0x01, 0x18, 0x7f, 0x6b, 0x01, 0x13, 0x8a, 0x6e, 0x53, 0x8a, 0x7d, 0x94, 0x5e, 0x8a, 0x93, 0x7b, 0x7b, 0x94, 0x5e, 0x8a, 0x93, 0x6e, 0x93, 0x5e, 0x8a, 0x52, 0x8d, 0x8b, 0x7c, 0x94]
theorem mv3Fn_82__sz_c0 : mv3Fn_82__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_82__val_c0 : mv3Fn_82__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_82__enc_c0 : (mv3Fn_82__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_82__b0 := by decide
def mv3Fn_82__c1 : Array Opcode := #[.opSmallInt 4, .opRoll, .opMul, .opSwap, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opRot, .opRot, .opSmallInt 3, .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opNumEqual, .opToAltStack, .op2Swap, .opFromAltStack, .opUntil, .opAdd, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opFromAltStack, .opMul, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opSmallInt 7, .opInvoke]
private def mv3Fn_82__b1 : List UInt8 := [0x54, 0x7a, 0x95, 0x7c, 0x53, 0x79, 0x95, 0x93, 0x01, 0x22, 0x8a, 0x01, 0x19, 0x8a, 0x7b, 0x7b, 0x53, 0x8a, 0x6c, 0x6c, 0x82, 0x01, 0x18, 0x9c, 0x6b, 0x72, 0x6c, 0x66, 0x93, 0x6b, 0x01, 0x13, 0x8a, 0x7c, 0x01, 0x13, 0x8a, 0x01, 0x1a, 0x8a, 0x6c, 0x95, 0x01, 0x22, 0x8a, 0x57, 0x8a]
theorem mv3Fn_82__sz_c1 : mv3Fn_82__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_82__val_c1 : mv3Fn_82__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_82__enc_c1 : (mv3Fn_82__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_82__b1 := by decide
def mv3FnOps_82 : Array Opcode := mv3Fn_82__c0 ++ mv3Fn_82__c1
theorem mv3FnOps_82_size : mv3FnOps_82.size = 80 := by simp [mv3FnOps_82, mv3Fn_82__sz_c0, mv3Fn_82__sz_c1]
private theorem mv3Fn_82__toList_eq : mv3FnOps_82.toList = (mv3Fn_82__c0.toList ++ mv3Fn_82__c1.toList) := by
  simp only [mv3FnOps_82, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_82__body_eq : mv3FnBody_82.data.toList = [mv3Fn_82__b0, mv3Fn_82__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_82.data.toList] [] [mv3Fn_82__b0, mv3Fn_82__b1] (by decide)
  simpa using h
private theorem mv3Fn_82__val_all : mv3FnOps_82.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_82__c0.toList ++ mv3Fn_82__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_82__val_c0, mv3_toList_all_of_array_all mv3Fn_82__val_c1, Bool.and_self]
  rw [mv3Fn_82__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_82__enc_all : (mv3FnOps_82.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_82__b0, mv3Fn_82__b1].flatten := by
  have he0 : ((mv3Fn_82__c0.toList ++ mv3Fn_82__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_82__b0 ++ mv3Fn_82__b1) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_82__enc_c0, mv3Fn_82__enc_c1]
  rw [mv3Fn_82__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_82 : decodeBytecode mv3FnBody_82 = some mv3FnOps_82 := by
  have hval : mv3FnOps_82.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_82__val_all
  have henc : mv3FnBody_82.data.toList = (mv3FnOps_82.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_82__body_eq, mv3Fn_82__enc_all]
  exact decode_of_list_eq mv3FnBody_82 mv3FnOps_82 henc hval
def mv3Fn_83__c0 : Array Opcode := #[.opSmallInt 4, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opSmallInt 4, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .opSmallInt 1, .push .op0 ByteArray.empty]
private def mv3Fn_83__b0 : List UInt8 := [0x54, 0x8a, 0x57, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x51, 0x00, 0x00, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x58, 0x8a, 0x5f, 0x8a, 0x51, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x54, 0x8a, 0x58, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x51, 0x00]
theorem mv3Fn_83__sz_c0 : mv3Fn_83__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c0 : mv3Fn_83__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c0 : (mv3Fn_83__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b0 := by decide
def mv3Fn_83__c1 : Array Opcode := #[.push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 15, .opInvoke, .opSmallInt 4, .opInvoke, .opFromAltStack, .opSwap, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit]
private def mv3Fn_83__b1 : List UInt8 := [0x00, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x58, 0x8a, 0x51, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6b, 0x5f, 0x8a, 0x54, 0x8a, 0x6c, 0x7c, 0x58, 0x79, 0x02, 0x08, 0x01, 0x7f, 0x77, 0x01, 0x78, 0x7f]
theorem mv3Fn_83__sz_c1 : mv3Fn_83__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c1 : mv3Fn_83__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c1 : (mv3Fn_83__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b1 := by decide
def mv3Fn_83__c2 : Array Opcode := #[.opDrop, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opSmallInt 3, .opRoll, .opSize, .opSmallInt 2, .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .opSmallInt 3, .opRoll, .opSize, .opSmallInt 8, .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .opSmallInt 4, .opRoll, .opDup, .opFromAltStack, .opMul, .opSmallInt 4, .opRoll, .opAdd, .opSwap, .opFromAltStack]
private def mv3Fn_83__b2 : List UInt8 := [0x75, 0x01, 0x31, 0x8a, 0x01, 0x26, 0x79, 0x01, 0x40, 0x7f, 0x00, 0x00, 0x65, 0x53, 0x7a, 0x82, 0x52, 0x94, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x6b, 0x53, 0x7a, 0x82, 0x58, 0x94, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x6b, 0x54, 0x7a, 0x76, 0x6c, 0x95, 0x54, 0x7a, 0x93, 0x7c, 0x6c]
theorem mv3Fn_83__sz_c2 : mv3Fn_83__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c2 : mv3Fn_83__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c2 : (mv3Fn_83__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b2 := by decide
def mv3Fn_83__c3 : Array Opcode := #[.opMul, .opSmallInt 4, .opRoll, .opAdd, .opSwap, .opSmallInt 2, .opPick, .opSize, .opNip, .opNot, .opUntil, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opInvoke, .opNip, .opNip, .opFromAltStack, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x16]), .opBegin, .opSwap, .opSmallInt 7, .opMul, .opRot, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opUntil]
private def mv3Fn_83__b3 : List UInt8 := [0x95, 0x54, 0x7a, 0x93, 0x7c, 0x52, 0x79, 0x82, 0x77, 0x91, 0x66, 0x57, 0x8a, 0x54, 0x8a, 0x6b, 0x57, 0x8a, 0x54, 0x8a, 0x77, 0x77, 0x6c, 0x59, 0x79, 0x01, 0x45, 0x8a, 0x00, 0x01, 0x16, 0x65, 0x7c, 0x57, 0x95, 0x7b, 0x93, 0x7c, 0x8c, 0x76, 0x91, 0x66]
theorem mv3Fn_83__sz_c3 : mv3Fn_83__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c3 : mv3Fn_83__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c3 : (mv3Fn_83__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b3 := by decide
def mv3Fn_83__c4 : Array Opcode := #[.opDrop, .push (.direct 8) (ByteArray.mk #[0x88, 0x30, 0x11, 0xa8, 0xc3, 0x3c, 0x21, 0x1b]), .opAdd, .opSmallInt 7, .opInvoke, .opSmallInt 13, .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 16, .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .push (.direct 8) (ByteArray.mk #[0xef, 0x9e, 0xdd, 0x6f, 0x78, 0x86, 0xbd, 0x09]), .opAdd, .opRot, .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSmallInt 12, .opPick, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .opSplit]
private def mv3Fn_83__b4 : List UInt8 := [0x75, 0x08, 0x88, 0x30, 0x11, 0xa8, 0xc3, 0x3c, 0x21, 0x1b, 0x93, 0x57, 0x8a, 0x5d, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x60, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x7b, 0x08, 0xef, 0x9e, 0xdd, 0x6f, 0x78, 0x86, 0xbd, 0x09, 0x93, 0x7b, 0x7b, 0x51, 0x8a, 0x52, 0x8a, 0x54, 0x8a, 0x5b, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x01, 0x32, 0x8a, 0x5c, 0x79, 0x02, 0xe0, 0x01, 0x7f]
theorem mv3Fn_83__sz_c4 : mv3Fn_83__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c4 : mv3Fn_83__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c4 : (mv3Fn_83__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b4 := by decide
def mv3Fn_83__c5 : Array Opcode := #[.opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty]
private def mv3Fn_83__b5 : List UInt8 := [0x77, 0x01, 0x48, 0x7f, 0x75, 0x01, 0x32, 0x8a, 0x00, 0x79, 0x5e, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x01, 0x47, 0x8a, 0x54, 0x8a, 0x5e, 0x79, 0x02, 0x28, 0x02, 0x7f, 0x77, 0x01, 0x48, 0x7f, 0x75, 0x01, 0x32, 0x8a, 0x5f, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x01, 0x47, 0x8a, 0x54, 0x8a, 0x5a, 0x79, 0x00, 0x00]
theorem mv3Fn_83__sz_c5 : mv3Fn_83__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c5 : mv3Fn_83__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c5 : (mv3Fn_83__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b5 := by decide
def mv3Fn_83__c6 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opDrop, .opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opSmallInt 11, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40])]
private def mv3Fn_83__b6 : List UInt8 := [0x8a, 0x01, 0x12, 0x8a, 0x00, 0x01, 0x13, 0x79, 0x02, 0xf0, 0x00, 0x7f, 0x77, 0x02, 0x80, 0x01, 0x7f, 0x75, 0x6b, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x58, 0x8a, 0x01, 0x46, 0x8a, 0x5b, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x01, 0x13, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x01, 0x46, 0x8a, 0x01, 0x40]
theorem mv3Fn_83__sz_c6 : mv3Fn_83__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c6 : mv3Fn_83__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c6 : (mv3Fn_83__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b6 := by decide
def mv3Fn_83__c7 : Array Opcode := #[.opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke]
private def mv3Fn_83__b7 : List UInt8 := [0x8a, 0x02, 0x80, 0x01, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x40, 0x8a, 0x02, 0x98, 0x01, 0x00, 0x8a, 0x51, 0x8a, 0x5b, 0x8a, 0x01, 0x13, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x16, 0x79, 0x02, 0x08, 0x01, 0x7f, 0x77, 0x01, 0x78, 0x01, 0x42, 0x8a, 0x56, 0x8a, 0x5b, 0x8a, 0x01, 0x13, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x02, 0xf0, 0x00, 0x01, 0x42, 0x8a]
theorem mv3Fn_83__sz_c7 : mv3Fn_83__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c7 : mv3Fn_83__c7.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c7 : (mv3Fn_83__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b7 := by decide
def mv3Fn_83__c8 : Array Opcode := #[.opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke]
private def mv3Fn_83__b8 : List UInt8 := [0x5d, 0x01, 0x25, 0x8a, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x5c, 0x01, 0x25, 0x8a, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x58, 0x01, 0x25, 0x8a, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x57, 0x01, 0x25, 0x8a, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x5a, 0x79, 0x00, 0x00, 0x8a, 0x5f, 0x8a, 0x51, 0x8a, 0x5b, 0x8a, 0x57, 0x79, 0x00, 0x00, 0x8a]
theorem mv3Fn_83__sz_c8 : mv3Fn_83__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c8 : mv3Fn_83__c8.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c8 : (mv3Fn_83__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b8 := by decide
def mv3Fn_83__c9 : Array Opcode := #[.opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02])]
private def mv3Fn_83__b9 : List UInt8 := [0x5a, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xb8, 0x02, 0x00, 0x8a, 0x01, 0x19, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5a, 0x79, 0x01, 0x18, 0x01, 0x2c, 0x8a, 0x02, 0xa0, 0x02, 0x01, 0x1f, 0x8a, 0x01, 0x30, 0x01, 0x2c, 0x8a, 0x02, 0xa0, 0x02]
theorem mv3Fn_83__sz_c9 : mv3Fn_83__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c9 : mv3Fn_83__c9.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c9 : (mv3Fn_83__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b9 := by decide
def mv3Fn_83__c10 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke]
private def mv3Fn_83__b10 : List UInt8 := [0x00, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x01, 0x48, 0x01, 0x1c, 0x8a, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x01, 0x1f, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x01, 0x60, 0x01, 0x2c, 0x8a, 0x02, 0x70, 0x02, 0x01, 0x1f, 0x8a, 0x01, 0x78, 0x01, 0x1c, 0x8a]
theorem mv3Fn_83__sz_c10 : mv3Fn_83__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c10 : mv3Fn_83__c10.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c10 : (mv3Fn_83__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b10 := by decide
def mv3Fn_83__c11 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke]
private def mv3Fn_83__b11 : List UInt8 := [0x02, 0xa0, 0x02, 0x01, 0x1f, 0x8a, 0x02, 0x90, 0x00, 0x01, 0x1c, 0x8a, 0x02, 0x70, 0x02, 0x01, 0x1f, 0x8a, 0x02, 0xa8, 0x00, 0x01, 0x1c, 0x8a, 0x02, 0xe8, 0x02, 0x01, 0x1f, 0x8a, 0x02, 0x20, 0x01, 0x01, 0x1c, 0x8a, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x01, 0x2f, 0x8a, 0x01, 0x1f, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x01, 0x22, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x22, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a]
theorem mv3Fn_83__sz_c11 : mv3Fn_83__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c11 : mv3Fn_83__c11.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c11 : (mv3Fn_83__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b11 := by decide
def mv3Fn_83__c12 : Array Opcode := #[.opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1]
private def mv3Fn_83__b12 : List UInt8 := [0x52, 0x8a, 0x51, 0x8a, 0x56, 0x8a, 0x01, 0x1c, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x24, 0x8a, 0x51, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x24, 0x8a, 0x01, 0x19, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x51]
theorem mv3Fn_83__sz_c12 : mv3Fn_83__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c12 : mv3Fn_83__c12.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c12 : (mv3Fn_83__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b12 := by decide
def mv3Fn_83__c13 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .opRot, .push (.direct 9) (ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x26])]
private def mv3Fn_83__b13 : List UInt8 := [0x8a, 0x01, 0x19, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x5f, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5b, 0x8a, 0x57, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x01, 0x24, 0x8a, 0x01, 0x2d, 0x8a, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x56, 0x01, 0x15, 0x8a, 0x01, 0x19, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x01, 0x1c, 0x01, 0x36, 0x8a, 0x7b, 0x09, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x01, 0x26]
theorem mv3Fn_83__sz_c13 : mv3Fn_83__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c13 : mv3Fn_83__c13.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c13 : (mv3Fn_83__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b13 := by decide
def mv3Fn_83__c14 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opRot, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opRot, .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick]
private def mv3Fn_83__b14 : List UInt8 := [0x8a, 0x01, 0x1e, 0x8a, 0x7b, 0x09, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x7b, 0x7b, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x2d, 0x8a, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x24, 0x8a, 0x01, 0x19, 0x01, 0x36, 0x8a, 0x51, 0x8a, 0x5b, 0x8a, 0x57, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x01, 0x19, 0x79]
theorem mv3Fn_83__sz_c14 : mv3Fn_83__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c14 : mv3Fn_83__c14.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c14 : (mv3Fn_83__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b14 := by decide
def mv3Fn_83__c15 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37])]
private def mv3Fn_83__b15 : List UInt8 := [0x02, 0x88, 0x02, 0x00, 0x8a, 0x01, 0x1c, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x1c, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x1e, 0x8a, 0x51, 0x8a, 0x56, 0x8a, 0x01, 0x37, 0x8a, 0x5a, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x52, 0x8a, 0x5f, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x01, 0x37]
theorem mv3Fn_83__sz_c15 : mv3Fn_83__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c15 : mv3Fn_83__c15.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c15 : (mv3Fn_83__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b15 := by decide
def mv3Fn_83__c16 : Array Opcode := #[.opInvoke, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 14, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 6, .opPick, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop]
private def mv3Fn_83__b16 : List UInt8 := [0x8a, 0x5f, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x01, 0x2d, 0x8a, 0x02, 0xb8, 0x02, 0x00, 0x8a, 0x5e, 0x79, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x5b, 0x8a, 0x6b, 0x00, 0x56, 0x79, 0x6b, 0x01, 0x13, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x6b, 0x01, 0x14, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75]
theorem mv3Fn_83__sz_c16 : mv3Fn_83__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c16 : mv3Fn_83__c16.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c16 : (mv3Fn_83__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b16 := by decide
def mv3Fn_83__c17 : Array Opcode := #[.opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 2, .opRoll, .opToAltStack, .opRot, .opSmallInt 8, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 8, .opInvoke, .opSmallInt 6, .opRoll, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 12, .opRoll, .opSmallInt 8, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1]
private def mv3Fn_83__b17 : List UInt8 := [0x6b, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6c, 0x01, 0x18, 0x7f, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x7c, 0x6b, 0x52, 0x7a, 0x6b, 0x7b, 0x58, 0x8a, 0x54, 0x79, 0x58, 0x8a, 0x56, 0x7a, 0x58, 0x8a, 0x01, 0x1d, 0x79, 0x02, 0xb8, 0x02, 0x00, 0x8a, 0x5c, 0x7a, 0x58, 0x8a, 0x56, 0x8a, 0x51]
theorem mv3Fn_83__sz_c17 : mv3Fn_83__c17.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c17 : mv3Fn_83__c17.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c17 : (mv3Fn_83__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b17 := by decide
def mv3Fn_83__c18 : Array Opcode := #[.opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 13, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke]
private def mv3Fn_83__b18 : List UInt8 := [0x8a, 0x52, 0x8a, 0x56, 0x8a, 0x5b, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6c, 0x75, 0x6c, 0x75, 0x01, 0x14, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x7b, 0x51, 0x01, 0x26, 0x8a, 0x5d, 0x79, 0x00, 0x00, 0x8a, 0x56, 0x8a]
theorem mv3Fn_83__sz_c18 : mv3Fn_83__c18.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c18 : mv3Fn_83__c18.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c18 : (mv3Fn_83__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b18 := by decide
def mv3Fn_83__c19 : Array Opcode := #[.opSmallInt 13, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick]
private def mv3Fn_83__b19 : List UInt8 := [0x5d, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x1c, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x5f, 0x8a, 0x51, 0x8a, 0x01, 0x1c, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x01, 0x1f, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x7b, 0x51, 0x01, 0x26, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x56, 0x8a, 0x5b, 0x8a, 0x01, 0x14, 0x79]
theorem mv3Fn_83__sz_c19 : mv3Fn_83__c19.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c19 : mv3Fn_83__c19.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c19 : (mv3Fn_83__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b19 := by decide
def mv3Fn_83__c20 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit]
private def mv3Fn_83__b20 : List UInt8 := [0x02, 0xd8, 0x00, 0x00, 0x8a, 0x01, 0x16, 0x79, 0x02, 0xd8, 0x00, 0x00, 0x8a, 0x7b, 0x51, 0x01, 0x26, 0x8a, 0x56, 0x8a, 0x5b, 0x8a, 0x01, 0x14, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x5a, 0x79, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x5b, 0x8a, 0x6b, 0x00, 0x60, 0x01, 0x43, 0x8a, 0x75, 0x01, 0x13, 0x79, 0x01, 0x60, 0x7f]
theorem mv3Fn_83__sz_c20 : mv3Fn_83__c20.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c20 : mv3Fn_83__c20.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c20 : (mv3Fn_83__c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b20 := by decide
def mv3Fn_83__c21 : Array Opcode := #[.opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 11, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .opDrop, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 11, .opInvoke, .opToAltStack, .opSmallInt 13, .opPick]
private def mv3Fn_83__b21 : List UInt8 := [0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x6b, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x58, 0x8a, 0x5b, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x00, 0x5f, 0x01, 0x43, 0x8a, 0x75, 0x57, 0x79, 0x00, 0x00, 0x8a, 0x5f, 0x8a, 0x5b, 0x8a, 0x6b, 0x5d, 0x79]
theorem mv3Fn_83__sz_c21 : mv3Fn_83__c21.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c21 : mv3Fn_83__c21.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c21 : (mv3Fn_83__c21.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b21 := by decide
def mv3Fn_83__c22 : Array Opcode := #[.push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 1]
private def mv3Fn_83__b22 : List UInt8 := [0x00, 0x00, 0x8a, 0x01, 0x1e, 0x8a, 0x01, 0x1e, 0x8a, 0x01, 0x1e, 0x8a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x51, 0x8a, 0x5b, 0x79, 0x5b, 0x79, 0x5b, 0x79, 0x51, 0x8a, 0x54, 0x8a, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x51]
theorem mv3Fn_83__sz_c22 : mv3Fn_83__c22.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c22 : mv3Fn_83__c22.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c22 : (mv3Fn_83__c22.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b22 := by decide
def mv3Fn_83__c23 : Array Opcode := #[.opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDrop]
private def mv3Fn_83__b23 : List UInt8 := [0x8a, 0x54, 0x8a, 0x54, 0x7a, 0x75, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x57, 0x8a, 0x57, 0x01, 0x2b, 0x8a, 0x01, 0x14, 0x01, 0x2a, 0x8a, 0x56, 0x01, 0x2b, 0x8a, 0x01, 0x15, 0x01, 0x2a, 0x8a, 0x54, 0x01, 0x2b, 0x8a, 0x01, 0x13, 0x01, 0x2a, 0x8a, 0x6b, 0x6b, 0x6b, 0x75]
theorem mv3Fn_83__sz_c23 : mv3Fn_83__c23.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c23 : mv3Fn_83__c23.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c23 : (mv3Fn_83__c23.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b23 := by decide
def mv3Fn_83__c24 : Array Opcode := #[.opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv3Fn_83__b24 : List UInt8 := [0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x6c]
theorem mv3Fn_83__sz_c24 : mv3Fn_83__c24.size = 25 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__val_c24 : mv3Fn_83__c24.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_83__enc_c24 : (mv3Fn_83__c24.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_83__b24 := by decide
def mv3Fn_83__t0_0 : Array Opcode := mv3Fn_83__c0 ++ mv3Fn_83__c1
theorem mv3Fn_83__sz_t0_0 : mv3Fn_83__t0_0.size = 80 := by simp [mv3Fn_83__t0_0, mv3Fn_83__sz_c0, mv3Fn_83__sz_c1]
def mv3Fn_83__t0_1 : Array Opcode := mv3Fn_83__c2 ++ mv3Fn_83__c3
theorem mv3Fn_83__sz_t0_1 : mv3Fn_83__t0_1.size = 80 := by simp [mv3Fn_83__t0_1, mv3Fn_83__sz_c2, mv3Fn_83__sz_c3]
def mv3Fn_83__t0_2 : Array Opcode := mv3Fn_83__c4 ++ mv3Fn_83__c5
theorem mv3Fn_83__sz_t0_2 : mv3Fn_83__t0_2.size = 80 := by simp [mv3Fn_83__t0_2, mv3Fn_83__sz_c4, mv3Fn_83__sz_c5]
def mv3Fn_83__t0_3 : Array Opcode := mv3Fn_83__c6 ++ mv3Fn_83__c7
theorem mv3Fn_83__sz_t0_3 : mv3Fn_83__t0_3.size = 80 := by simp [mv3Fn_83__t0_3, mv3Fn_83__sz_c6, mv3Fn_83__sz_c7]
def mv3Fn_83__t0_4 : Array Opcode := mv3Fn_83__c8 ++ mv3Fn_83__c9
theorem mv3Fn_83__sz_t0_4 : mv3Fn_83__t0_4.size = 80 := by simp [mv3Fn_83__t0_4, mv3Fn_83__sz_c8, mv3Fn_83__sz_c9]
def mv3Fn_83__t0_5 : Array Opcode := mv3Fn_83__c10 ++ mv3Fn_83__c11
theorem mv3Fn_83__sz_t0_5 : mv3Fn_83__t0_5.size = 80 := by simp [mv3Fn_83__t0_5, mv3Fn_83__sz_c10, mv3Fn_83__sz_c11]
def mv3Fn_83__t0_6 : Array Opcode := mv3Fn_83__c12 ++ mv3Fn_83__c13
theorem mv3Fn_83__sz_t0_6 : mv3Fn_83__t0_6.size = 80 := by simp [mv3Fn_83__t0_6, mv3Fn_83__sz_c12, mv3Fn_83__sz_c13]
def mv3Fn_83__t0_7 : Array Opcode := mv3Fn_83__c14 ++ mv3Fn_83__c15
theorem mv3Fn_83__sz_t0_7 : mv3Fn_83__t0_7.size = 80 := by simp [mv3Fn_83__t0_7, mv3Fn_83__sz_c14, mv3Fn_83__sz_c15]
def mv3Fn_83__t0_8 : Array Opcode := mv3Fn_83__c16 ++ mv3Fn_83__c17
theorem mv3Fn_83__sz_t0_8 : mv3Fn_83__t0_8.size = 80 := by simp [mv3Fn_83__t0_8, mv3Fn_83__sz_c16, mv3Fn_83__sz_c17]
def mv3Fn_83__t0_9 : Array Opcode := mv3Fn_83__c18 ++ mv3Fn_83__c19
theorem mv3Fn_83__sz_t0_9 : mv3Fn_83__t0_9.size = 80 := by simp [mv3Fn_83__t0_9, mv3Fn_83__sz_c18, mv3Fn_83__sz_c19]
def mv3Fn_83__t0_10 : Array Opcode := mv3Fn_83__c20 ++ mv3Fn_83__c21
theorem mv3Fn_83__sz_t0_10 : mv3Fn_83__t0_10.size = 80 := by simp [mv3Fn_83__t0_10, mv3Fn_83__sz_c20, mv3Fn_83__sz_c21]
def mv3Fn_83__t0_11 : Array Opcode := mv3Fn_83__c22 ++ mv3Fn_83__c23
theorem mv3Fn_83__sz_t0_11 : mv3Fn_83__t0_11.size = 80 := by simp [mv3Fn_83__t0_11, mv3Fn_83__sz_c22, mv3Fn_83__sz_c23]
def mv3Fn_83__t1_0 : Array Opcode := mv3Fn_83__t0_0 ++ mv3Fn_83__t0_1
theorem mv3Fn_83__sz_t1_0 : mv3Fn_83__t1_0.size = 160 := by simp [mv3Fn_83__t1_0, mv3Fn_83__sz_t0_0, mv3Fn_83__sz_t0_1]
def mv3Fn_83__t1_1 : Array Opcode := mv3Fn_83__t0_2 ++ mv3Fn_83__t0_3
theorem mv3Fn_83__sz_t1_1 : mv3Fn_83__t1_1.size = 160 := by simp [mv3Fn_83__t1_1, mv3Fn_83__sz_t0_2, mv3Fn_83__sz_t0_3]
def mv3Fn_83__t1_2 : Array Opcode := mv3Fn_83__t0_4 ++ mv3Fn_83__t0_5
theorem mv3Fn_83__sz_t1_2 : mv3Fn_83__t1_2.size = 160 := by simp [mv3Fn_83__t1_2, mv3Fn_83__sz_t0_4, mv3Fn_83__sz_t0_5]
def mv3Fn_83__t1_3 : Array Opcode := mv3Fn_83__t0_6 ++ mv3Fn_83__t0_7
theorem mv3Fn_83__sz_t1_3 : mv3Fn_83__t1_3.size = 160 := by simp [mv3Fn_83__t1_3, mv3Fn_83__sz_t0_6, mv3Fn_83__sz_t0_7]
def mv3Fn_83__t1_4 : Array Opcode := mv3Fn_83__t0_8 ++ mv3Fn_83__t0_9
theorem mv3Fn_83__sz_t1_4 : mv3Fn_83__t1_4.size = 160 := by simp [mv3Fn_83__t1_4, mv3Fn_83__sz_t0_8, mv3Fn_83__sz_t0_9]
def mv3Fn_83__t1_5 : Array Opcode := mv3Fn_83__t0_10 ++ mv3Fn_83__t0_11
theorem mv3Fn_83__sz_t1_5 : mv3Fn_83__t1_5.size = 160 := by simp [mv3Fn_83__t1_5, mv3Fn_83__sz_t0_10, mv3Fn_83__sz_t0_11]
def mv3Fn_83__t2_0 : Array Opcode := mv3Fn_83__t1_0 ++ mv3Fn_83__t1_1
theorem mv3Fn_83__sz_t2_0 : mv3Fn_83__t2_0.size = 320 := by simp [mv3Fn_83__t2_0, mv3Fn_83__sz_t1_0, mv3Fn_83__sz_t1_1]
def mv3Fn_83__t2_1 : Array Opcode := mv3Fn_83__t1_2 ++ mv3Fn_83__t1_3
theorem mv3Fn_83__sz_t2_1 : mv3Fn_83__t2_1.size = 320 := by simp [mv3Fn_83__t2_1, mv3Fn_83__sz_t1_2, mv3Fn_83__sz_t1_3]
def mv3Fn_83__t2_2 : Array Opcode := mv3Fn_83__t1_4 ++ mv3Fn_83__t1_5
theorem mv3Fn_83__sz_t2_2 : mv3Fn_83__t2_2.size = 320 := by simp [mv3Fn_83__t2_2, mv3Fn_83__sz_t1_4, mv3Fn_83__sz_t1_5]
def mv3Fn_83__t3_0 : Array Opcode := mv3Fn_83__t2_0 ++ mv3Fn_83__t2_1
theorem mv3Fn_83__sz_t3_0 : mv3Fn_83__t3_0.size = 640 := by simp [mv3Fn_83__t3_0, mv3Fn_83__sz_t2_0, mv3Fn_83__sz_t2_1]
def mv3Fn_83__t3_1 : Array Opcode := mv3Fn_83__t2_2 ++ mv3Fn_83__c24
theorem mv3Fn_83__sz_t3_1 : mv3Fn_83__t3_1.size = 345 := by simp [mv3Fn_83__t3_1, mv3Fn_83__sz_t2_2, mv3Fn_83__sz_c24]
def mv3FnOps_83 : Array Opcode := mv3Fn_83__t3_0 ++ mv3Fn_83__t3_1
theorem mv3FnOps_83_size : mv3FnOps_83.size = 985 := by simp [mv3FnOps_83, mv3Fn_83__sz_t3_0, mv3Fn_83__sz_t3_1]
private theorem mv3Fn_83__toList_eq : mv3FnOps_83.toList = (mv3Fn_83__c0.toList ++ mv3Fn_83__c1.toList ++ mv3Fn_83__c2.toList ++ mv3Fn_83__c3.toList ++ mv3Fn_83__c4.toList ++ mv3Fn_83__c5.toList ++ mv3Fn_83__c6.toList ++ mv3Fn_83__c7.toList ++ mv3Fn_83__c8.toList ++ mv3Fn_83__c9.toList ++ mv3Fn_83__c10.toList ++ mv3Fn_83__c11.toList ++ mv3Fn_83__c12.toList ++ mv3Fn_83__c13.toList ++ mv3Fn_83__c14.toList ++ mv3Fn_83__c15.toList ++ mv3Fn_83__c16.toList ++ mv3Fn_83__c17.toList ++ mv3Fn_83__c18.toList ++ mv3Fn_83__c19.toList ++ mv3Fn_83__c20.toList ++ mv3Fn_83__c21.toList ++ mv3Fn_83__c22.toList ++ mv3Fn_83__c23.toList ++ mv3Fn_83__c24.toList) := by
  simp only [mv3FnOps_83, mv3Fn_83__t3_1, mv3Fn_83__t3_0, mv3Fn_83__t2_2, mv3Fn_83__t2_1, mv3Fn_83__t2_0, mv3Fn_83__t1_5, mv3Fn_83__t1_4, mv3Fn_83__t1_3, mv3Fn_83__t1_2, mv3Fn_83__t1_1, mv3Fn_83__t1_0, mv3Fn_83__t0_11, mv3Fn_83__t0_10, mv3Fn_83__t0_9, mv3Fn_83__t0_8, mv3Fn_83__t0_7, mv3Fn_83__t0_6, mv3Fn_83__t0_5, mv3Fn_83__t0_4, mv3Fn_83__t0_3, mv3Fn_83__t0_2, mv3Fn_83__t0_1, mv3Fn_83__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_83__body_eq : mv3FnBody_83.data.toList = [mv3Fn_83__b0, mv3Fn_83__b1, mv3Fn_83__b2, mv3Fn_83__b3, mv3Fn_83__b4, mv3Fn_83__b5, mv3Fn_83__b6, mv3Fn_83__b7, mv3Fn_83__b8, mv3Fn_83__b9, mv3Fn_83__b10, mv3Fn_83__b11, mv3Fn_83__b12, mv3Fn_83__b13, mv3Fn_83__b14, mv3Fn_83__b15, mv3Fn_83__b16, mv3Fn_83__b17, mv3Fn_83__b18, mv3Fn_83__b19, mv3Fn_83__b20, mv3Fn_83__b21, mv3Fn_83__b22, mv3Fn_83__b23, mv3Fn_83__b24].flatten := by
  have h := p3EqChunkStreams_sound 5152 [] [mv3FnBody_83.data.toList] [] [mv3Fn_83__b0, mv3Fn_83__b1, mv3Fn_83__b2, mv3Fn_83__b3, mv3Fn_83__b4, mv3Fn_83__b5, mv3Fn_83__b6, mv3Fn_83__b7, mv3Fn_83__b8, mv3Fn_83__b9, mv3Fn_83__b10, mv3Fn_83__b11, mv3Fn_83__b12, mv3Fn_83__b13, mv3Fn_83__b14, mv3Fn_83__b15, mv3Fn_83__b16, mv3Fn_83__b17, mv3Fn_83__b18, mv3Fn_83__b19, mv3Fn_83__b20, mv3Fn_83__b21, mv3Fn_83__b22, mv3Fn_83__b23, mv3Fn_83__b24] (by decide)
  simpa using h
private theorem mv3Fn_83__val_all : mv3FnOps_83.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_83__c0.toList ++ mv3Fn_83__c1.toList ++ mv3Fn_83__c2.toList ++ mv3Fn_83__c3.toList ++ mv3Fn_83__c4.toList ++ mv3Fn_83__c5.toList ++ mv3Fn_83__c6.toList ++ mv3Fn_83__c7.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_83__val_c0, mv3_toList_all_of_array_all mv3Fn_83__val_c1, mv3_toList_all_of_array_all mv3Fn_83__val_c2, mv3_toList_all_of_array_all mv3Fn_83__val_c3, mv3_toList_all_of_array_all mv3Fn_83__val_c4, mv3_toList_all_of_array_all mv3Fn_83__val_c5, mv3_toList_all_of_array_all mv3Fn_83__val_c6, mv3_toList_all_of_array_all mv3Fn_83__val_c7, Bool.and_self]
  have hv1 : (mv3Fn_83__c8.toList ++ mv3Fn_83__c9.toList ++ mv3Fn_83__c10.toList ++ mv3Fn_83__c11.toList ++ mv3Fn_83__c12.toList ++ mv3Fn_83__c13.toList ++ mv3Fn_83__c14.toList ++ mv3Fn_83__c15.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_83__val_c8, mv3_toList_all_of_array_all mv3Fn_83__val_c9, mv3_toList_all_of_array_all mv3Fn_83__val_c10, mv3_toList_all_of_array_all mv3Fn_83__val_c11, mv3_toList_all_of_array_all mv3Fn_83__val_c12, mv3_toList_all_of_array_all mv3Fn_83__val_c13, mv3_toList_all_of_array_all mv3Fn_83__val_c14, mv3_toList_all_of_array_all mv3Fn_83__val_c15, Bool.and_self]
  have hv2 : (mv3Fn_83__c16.toList ++ mv3Fn_83__c17.toList ++ mv3Fn_83__c18.toList ++ mv3Fn_83__c19.toList ++ mv3Fn_83__c20.toList ++ mv3Fn_83__c21.toList ++ mv3Fn_83__c22.toList ++ mv3Fn_83__c23.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_83__val_c16, mv3_toList_all_of_array_all mv3Fn_83__val_c17, mv3_toList_all_of_array_all mv3Fn_83__val_c18, mv3_toList_all_of_array_all mv3Fn_83__val_c19, mv3_toList_all_of_array_all mv3Fn_83__val_c20, mv3_toList_all_of_array_all mv3Fn_83__val_c21, mv3_toList_all_of_array_all mv3Fn_83__val_c22, mv3_toList_all_of_array_all mv3Fn_83__val_c23, Bool.and_self]
  have hv3 : (mv3Fn_83__c24.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_83__val_c24, Bool.and_self]
  rw [mv3Fn_83__toList_eq]
  have hall := mv3_all_append (mv3_all_append (mv3_all_append (hv0) hv1) hv2) hv3
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_83__enc_all : (mv3FnOps_83.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_83__b0, mv3Fn_83__b1, mv3Fn_83__b2, mv3Fn_83__b3, mv3Fn_83__b4, mv3Fn_83__b5, mv3Fn_83__b6, mv3Fn_83__b7, mv3Fn_83__b8, mv3Fn_83__b9, mv3Fn_83__b10, mv3Fn_83__b11, mv3Fn_83__b12, mv3Fn_83__b13, mv3Fn_83__b14, mv3Fn_83__b15, mv3Fn_83__b16, mv3Fn_83__b17, mv3Fn_83__b18, mv3Fn_83__b19, mv3Fn_83__b20, mv3Fn_83__b21, mv3Fn_83__b22, mv3Fn_83__b23, mv3Fn_83__b24].flatten := by
  have he0 : ((mv3Fn_83__c0.toList ++ mv3Fn_83__c1.toList ++ mv3Fn_83__c2.toList ++ mv3Fn_83__c3.toList ++ mv3Fn_83__c4.toList ++ mv3Fn_83__c5.toList ++ mv3Fn_83__c6.toList ++ mv3Fn_83__c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_83__b0 ++ mv3Fn_83__b1 ++ mv3Fn_83__b2 ++ mv3Fn_83__b3 ++ mv3Fn_83__b4 ++ mv3Fn_83__b5 ++ mv3Fn_83__b6 ++ mv3Fn_83__b7) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_83__enc_c0, mv3Fn_83__enc_c1, mv3Fn_83__enc_c2, mv3Fn_83__enc_c3, mv3Fn_83__enc_c4, mv3Fn_83__enc_c5, mv3Fn_83__enc_c6, mv3Fn_83__enc_c7]
  have he1 : ((mv3Fn_83__c8.toList ++ mv3Fn_83__c9.toList ++ mv3Fn_83__c10.toList ++ mv3Fn_83__c11.toList ++ mv3Fn_83__c12.toList ++ mv3Fn_83__c13.toList ++ mv3Fn_83__c14.toList ++ mv3Fn_83__c15.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_83__b8 ++ mv3Fn_83__b9 ++ mv3Fn_83__b10 ++ mv3Fn_83__b11 ++ mv3Fn_83__b12 ++ mv3Fn_83__b13 ++ mv3Fn_83__b14 ++ mv3Fn_83__b15) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_83__enc_c8, mv3Fn_83__enc_c9, mv3Fn_83__enc_c10, mv3Fn_83__enc_c11, mv3Fn_83__enc_c12, mv3Fn_83__enc_c13, mv3Fn_83__enc_c14, mv3Fn_83__enc_c15]
  have he2 : ((mv3Fn_83__c16.toList ++ mv3Fn_83__c17.toList ++ mv3Fn_83__c18.toList ++ mv3Fn_83__c19.toList ++ mv3Fn_83__c20.toList ++ mv3Fn_83__c21.toList ++ mv3Fn_83__c22.toList ++ mv3Fn_83__c23.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_83__b16 ++ mv3Fn_83__b17 ++ mv3Fn_83__b18 ++ mv3Fn_83__b19 ++ mv3Fn_83__b20 ++ mv3Fn_83__b21 ++ mv3Fn_83__b22 ++ mv3Fn_83__b23) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_83__enc_c16, mv3Fn_83__enc_c17, mv3Fn_83__enc_c18, mv3Fn_83__enc_c19, mv3Fn_83__enc_c20, mv3Fn_83__enc_c21, mv3Fn_83__enc_c22, mv3Fn_83__enc_c23]
  have he3 : ((mv3Fn_83__c24.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_83__b24) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_83__enc_c24]
  rw [mv3Fn_83__toList_eq]
  have hall := mv3_enc_append (mv3_enc_append (mv3_enc_append (he0) he1) he2) he3
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_83 : decodeBytecode mv3FnBody_83 = some mv3FnOps_83 := by
  have hval : mv3FnOps_83.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_83__val_all
  have henc : mv3FnBody_83.data.toList = (mv3FnOps_83.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_83__body_eq, mv3Fn_83__enc_all]
  exact decode_of_list_eq mv3FnBody_83 mv3FnOps_83 henc hval
def mv3Fn_84__c0 : Array Opcode := #[.opSmallInt 1, .opOver, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opRoll, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 5, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 2, .opPick]
private def mv3Fn_84__b0 : List UInt8 := [0x51, 0x78, 0x53, 0x79, 0x00, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x53, 0x79, 0x01, 0x18, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x7a, 0x53, 0x8a, 0x53, 0x79, 0x00, 0x55, 0x8a, 0x53, 0x8a, 0x53, 0x79, 0x01, 0x18, 0x55, 0x8a, 0x53, 0x8a, 0x52, 0x79]
theorem mv3Fn_84__sz_c0 : mv3Fn_84__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_84__val_c0 : mv3Fn_84__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_84__enc_c0 : (mv3Fn_84__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_84__b0 := by decide
def mv3Fn_84__c1 : Array Opcode := #[.opSwap, .opSub, .opSmallInt 14, .opInvoke, .opAdd, .opToAltStack, .opDup, .opSmallInt 3, .opInvoke, .opDup, .opDup, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDrop, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opSmallInt 5, .opInvoke, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 3, .opInvoke, .opFromAltStack, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSmallInt 2, .opPick]
private def mv3Fn_84__b1 : List UInt8 := [0x7c, 0x94, 0x5e, 0x8a, 0x93, 0x6b, 0x76, 0x53, 0x8a, 0x76, 0x76, 0x53, 0x8a, 0x6b, 0x52, 0x79, 0x01, 0x30, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x75, 0x51, 0x79, 0x01, 0x48, 0x55, 0x8a, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x53, 0x8a, 0x6c, 0x6c, 0x53, 0x8a, 0x52, 0x79]
theorem mv3Fn_84__sz_c1 : mv3Fn_84__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_84__val_c1 : mv3Fn_84__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_84__enc_c1 : (mv3Fn_84__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_84__b1 := by decide
def mv3Fn_84__c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 5, .opInvoke, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 3, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opSmallInt 5, .opInvoke, .opSmallInt 3, .opInvoke, .opAdd, .opNip]
private def mv3Fn_84__b2 : List UInt8 := [0x01, 0x30, 0x55, 0x8a, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x53, 0x8a, 0x52, 0x79, 0x01, 0x48, 0x55, 0x8a, 0x53, 0x8a, 0x93, 0x77]
theorem mv3Fn_84__sz_c2 : mv3Fn_84__c2.size = 19 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_84__val_c2 : mv3Fn_84__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_84__enc_c2 : (mv3Fn_84__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_84__b2 := by decide
def mv3Fn_84__t0_0 : Array Opcode := mv3Fn_84__c0 ++ mv3Fn_84__c1
theorem mv3Fn_84__sz_t0_0 : mv3Fn_84__t0_0.size = 80 := by simp [mv3Fn_84__t0_0, mv3Fn_84__sz_c0, mv3Fn_84__sz_c1]
def mv3FnOps_84 : Array Opcode := mv3Fn_84__t0_0 ++ mv3Fn_84__c2
theorem mv3FnOps_84_size : mv3FnOps_84.size = 99 := by simp [mv3FnOps_84, mv3Fn_84__sz_t0_0, mv3Fn_84__sz_c2]
private theorem mv3Fn_84__toList_eq : mv3FnOps_84.toList = (mv3Fn_84__c0.toList ++ mv3Fn_84__c1.toList ++ mv3Fn_84__c2.toList) := by
  simp only [mv3FnOps_84, mv3Fn_84__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_84__body_eq : mv3FnBody_84.data.toList = [mv3Fn_84__b0, mv3Fn_84__b1, mv3Fn_84__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_84.data.toList] [] [mv3Fn_84__b0, mv3Fn_84__b1, mv3Fn_84__b2] (by decide)
  simpa using h
private theorem mv3Fn_84__val_all : mv3FnOps_84.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_84__c0.toList ++ mv3Fn_84__c1.toList ++ mv3Fn_84__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_84__val_c0, mv3_toList_all_of_array_all mv3Fn_84__val_c1, mv3_toList_all_of_array_all mv3Fn_84__val_c2, Bool.and_self]
  rw [mv3Fn_84__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_84__enc_all : (mv3FnOps_84.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_84__b0, mv3Fn_84__b1, mv3Fn_84__b2].flatten := by
  have he0 : ((mv3Fn_84__c0.toList ++ mv3Fn_84__c1.toList ++ mv3Fn_84__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_84__b0 ++ mv3Fn_84__b1 ++ mv3Fn_84__b2) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_84__enc_c0, mv3Fn_84__enc_c1, mv3Fn_84__enc_c2]
  rw [mv3Fn_84__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_84 : decodeBytecode mv3FnBody_84 = some mv3FnOps_84 := by
  have hval : mv3FnOps_84.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_84__val_all
  have henc : mv3FnBody_84.data.toList = (mv3FnOps_84.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_84__body_eq, mv3Fn_84__enc_all]
  exact decode_of_list_eq mv3FnBody_84 mv3FnOps_84 henc hval
def mv3Fn_85__c0 : Array Opcode := #[.opSmallInt 1, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 5]
private def mv3Fn_85__b0 : List UInt8 := [0x51, 0x53, 0x79, 0x00, 0x55, 0x8a, 0x57, 0x79, 0x02, 0xa8, 0x00, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x57, 0x79, 0x02, 0xc0, 0x00, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x57, 0x79, 0x02, 0xd8, 0x00, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x57, 0x79, 0x02, 0xf0, 0x00, 0x55]
theorem mv3Fn_85__sz_c0 : mv3Fn_85__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c0 : mv3Fn_85__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c0 : (mv3Fn_85__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b0 := by decide
def mv3Fn_85__c1 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSplit, .opNip, .opSwap, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .opSmallInt 3]
private def mv3Fn_85__b1 : List UInt8 := [0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x57, 0x79, 0x02, 0x08, 0x01, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x54, 0x79, 0x00, 0x55, 0x8a, 0x58, 0x79, 0x02, 0xc0, 0x00, 0x55, 0x8a, 0x01, 0x14, 0x8a, 0x76, 0x53, 0x8a, 0x58, 0x79, 0x02, 0xd8, 0x00, 0x7f, 0x77, 0x7c, 0x01, 0x49, 0x8a, 0x53]
theorem mv3Fn_85__sz_c1 : mv3Fn_85__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c1 : mv3Fn_85__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c1 : (mv3Fn_85__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b1 := by decide
def mv3Fn_85__c2 : Array Opcode := #[.opInvoke, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 3, .opInvoke, .opSwap, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty]
private def mv3Fn_85__b2 : List UInt8 := [0x8a, 0x57, 0x79, 0x00, 0x55, 0x8a, 0x53, 0x8a, 0x56, 0x79, 0x02, 0x90, 0x00, 0x55, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x55, 0x8a, 0x01, 0x1a, 0x8a, 0x53, 0x8a, 0x56, 0x79, 0x00, 0x55, 0x8a, 0x58, 0x79, 0x02, 0xa8, 0x00, 0x55, 0x8a, 0x01, 0x1a, 0x8a, 0x53, 0x8a, 0x7c, 0x57, 0x79, 0x00]
theorem mv3Fn_85__sz_c2 : mv3Fn_85__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c2 : mv3Fn_85__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c2 : (mv3Fn_85__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b2 := by decide
def mv3Fn_85__c3 : Array Opcode := #[.opSmallInt 5, .opInvoke, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 3, .opInvoke, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 7, .opInvoke]
private def mv3Fn_85__b3 : List UInt8 := [0x55, 0x8a, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x53, 0x8a, 0x56, 0x79, 0x00, 0x55, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x55, 0x8a, 0x01, 0x1a, 0x8a, 0x53, 0x8a, 0x56, 0x79, 0x02, 0x90, 0x00, 0x55, 0x8a, 0x58, 0x79, 0x02, 0x20, 0x01, 0x55, 0x8a, 0x01, 0x1a, 0x8a, 0x53, 0x8a, 0x93, 0x57, 0x8a]
theorem mv3Fn_85__sz_c3 : mv3Fn_85__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c3 : mv3Fn_85__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c3 : (mv3Fn_85__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b3 := by decide
def mv3Fn_85__c4 : Array Opcode := #[.opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opDrop, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke]
private def mv3Fn_85__b4 : List UInt8 := [0x57, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x01, 0x78, 0x7f, 0x75, 0x59, 0x79, 0x01, 0x30, 0x7f, 0x77, 0x01, 0x78, 0x7f, 0x75, 0x01, 0x33, 0x8a, 0x51, 0x8a, 0x58, 0x79, 0x02, 0xa8, 0x00, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x55, 0x79, 0x00, 0x55, 0x8a, 0x01, 0x49, 0x8a, 0x54, 0x79, 0x00, 0x55, 0x8a]
theorem mv3Fn_85__sz_c4 : mv3Fn_85__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c4 : mv3Fn_85__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c4 : (mv3Fn_85__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b4 := by decide
def mv3Fn_85__c5 : Array Opcode := #[.opSmallInt 3, .opInvoke, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 3, .opInvoke, .opSmallInt 9, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 5, .opInvoke, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSmallInt 5, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 3, .opInvoke]
private def mv3Fn_85__b5 : List UInt8 := [0x53, 0x8a, 0x59, 0x79, 0x00, 0x55, 0x8a, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x53, 0x8a, 0x59, 0x79, 0x02, 0x08, 0x01, 0x55, 0x8a, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x53, 0x8a, 0x57, 0x79, 0x02, 0x90, 0x00, 0x55, 0x8a, 0x5a, 0x79, 0x02, 0x20, 0x01, 0x55, 0x8a, 0x01, 0x1a, 0x8a, 0x53, 0x8a]
theorem mv3Fn_85__sz_c5 : mv3Fn_85__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c5 : mv3Fn_85__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c5 : (mv3Fn_85__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b5 := by decide
def mv3Fn_85__c6 : Array Opcode := #[.opSmallInt 7, .opInvoke, .opSmallInt 9, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opAdd, .opAdd, .opAdd, .opAdd, .opAdd, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39])]
private def mv3Fn_85__b6 : List UInt8 := [0x57, 0x8a, 0x59, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x5c, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x01, 0x33, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x54, 0x8a, 0x56, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x01, 0x31, 0x8a, 0x93, 0x93, 0x93, 0x93, 0x93, 0x93, 0x01, 0x39]
theorem mv3Fn_85__sz_c6 : mv3Fn_85__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c6 : mv3Fn_85__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c6 : (mv3Fn_85__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b6 := by decide
def mv3Fn_85__c7 : Array Opcode := #[.opPick, .opAdd, .opSmallInt 7, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opBegin, .opDup, .op1Add, .opPick, .opRot, .opAdd, .opSwap, .op1Sub, .opDup, .push (.direct 1) (ByteArray.mk #[0x2a]), .opNumEqual, .opUntil, .opDrop, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 14, .opBegin, .push (.direct 1) (ByteArray.mk #[0x38])]
private def mv3Fn_85__b7 : List UInt8 := [0x79, 0x93, 0x57, 0x8a, 0x5f, 0x8a, 0x54, 0x8a, 0x6b, 0x01, 0x38, 0x79, 0x57, 0x8a, 0x54, 0x8a, 0x6b, 0x01, 0x37, 0x79, 0x01, 0x37, 0x65, 0x76, 0x8b, 0x79, 0x7b, 0x93, 0x7c, 0x8c, 0x76, 0x01, 0x2a, 0x9c, 0x66, 0x75, 0x57, 0x8a, 0x54, 0x8a, 0x6b, 0x5e, 0x65, 0x01, 0x38]
theorem mv3Fn_85__sz_c7 : mv3Fn_85__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c7 : mv3Fn_85__c7.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c7 : (mv3Fn_85__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b7 := by decide
def mv3Fn_85__c8 : Array Opcode := #[.opPick, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 10, .opInvoke, .opFromAltStack, .opAdd]
private def mv3Fn_85__b8 : List UInt8 := [0x79, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x00, 0x01, 0x4c, 0x79, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x7c, 0x6b, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x5a, 0x8a, 0x6c, 0x93]
theorem mv3Fn_85__sz_c8 : mv3Fn_85__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c8 : mv3Fn_85__c8.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c8 : (mv3Fn_85__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b8 := by decide
def mv3Fn_85__c9 : Array Opcode := #[.opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3]
private def mv3Fn_85__b9 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x57, 0x8a, 0x54, 0x8a, 0x6b, 0x00, 0x01, 0x3f, 0x79, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x7c, 0x6b, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x53]
theorem mv3Fn_85__sz_c9 : mv3Fn_85__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c9 : mv3Fn_85__c9.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c9 : (mv3Fn_85__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b9 := by decide
def mv3Fn_85__c10 : Array Opcode := #[.opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick]
private def mv3Fn_85__b10 : List UInt8 := [0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79]
theorem mv3Fn_85__sz_c10 : mv3Fn_85__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c10 : mv3Fn_85__c10.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c10 : (mv3Fn_85__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b10 := by decide
def mv3Fn_85__c11 : Array Opcode := #[.opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 10, .opInvoke, .opFromAltStack]
private def mv3Fn_85__b11 : List UInt8 := [0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x5a, 0x8a, 0x6c]
theorem mv3Fn_85__sz_c11 : mv3Fn_85__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c11 : mv3Fn_85__c11.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c11 : (mv3Fn_85__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b11 := by decide
def mv3Fn_85__c12 : Array Opcode := #[.opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSmallInt 7, .opInvoke, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 4, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke]
private def mv3Fn_85__b12 : List UInt8 := [0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x57, 0x8a, 0x53, 0x7a, 0x75, 0x54, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x56, 0x79, 0x00, 0x00, 0x8a, 0x01, 0x2f, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6b, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a]
theorem mv3Fn_85__sz_c12 : mv3Fn_85__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c12 : mv3Fn_85__c12.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c12 : (mv3Fn_85__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b12 := by decide
def mv3Fn_85__c13 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opFromAltStack, .opSwap, .opCat]
private def mv3Fn_85__b13 : List UInt8 := [0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6b, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6b, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x54, 0x8a, 0x6c, 0x7c, 0x7e, 0x6c, 0x7c, 0x7e]
theorem mv3Fn_85__sz_c13 : mv3Fn_85__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c13 : mv3Fn_85__c13.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c13 : (mv3Fn_85__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b13 := by decide
def mv3Fn_85__c14 : Array Opcode := #[.opFromAltStack, .opSwap, .opCat, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 11, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke]
private def mv3Fn_85__b14 : List UInt8 := [0x6c, 0x7c, 0x7e, 0x52, 0x79, 0x00, 0x00, 0x8a, 0x02, 0x80, 0x00, 0x01, 0x15, 0x8a, 0x54, 0x79, 0x00, 0x00, 0x8a, 0x01, 0x40, 0x01, 0x15, 0x8a, 0x52, 0x8a, 0x53, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x55, 0x79, 0x00, 0x00, 0x8a, 0x5b, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x8a]
theorem mv3Fn_85__sz_c14 : mv3Fn_85__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c14 : mv3Fn_85__c14.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c14 : (mv3Fn_85__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b14 := by decide
def mv3Fn_85__c15 : Array Opcode := #[.opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push .op0 ByteArray.empty]
private def mv3Fn_85__b15 : List UInt8 := [0x56, 0x79, 0x01, 0x18, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5f, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x5f, 0x8a, 0x51, 0x8a, 0x55, 0x79, 0x00, 0x00, 0x8a, 0x02, 0x80, 0x00, 0x01, 0x15, 0x8a, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x01, 0x40, 0x01, 0x15, 0x8a, 0x52, 0x8a, 0x56, 0x79, 0x01, 0x30, 0x00]
theorem mv3Fn_85__sz_c15 : mv3Fn_85__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c15 : mv3Fn_85__c15.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c15 : (mv3Fn_85__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b15 := by decide
def mv3Fn_85__c16 : Array Opcode := #[.opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 13, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke]
private def mv3Fn_85__b16 : List UInt8 := [0x8a, 0x51, 0x8a, 0x58, 0x79, 0x00, 0x00, 0x8a, 0x5d, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x59, 0x79, 0x01, 0x48, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x12, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5f, 0x79, 0x01, 0x60, 0x00, 0x8a, 0x5f, 0x8a]
theorem mv3Fn_85__sz_c16 : mv3Fn_85__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c16 : mv3Fn_85__c16.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c16 : (mv3Fn_85__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b16 := by decide
def mv3Fn_85__c17 : Array Opcode := #[.opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 5]
private def mv3Fn_85__b17 : List UInt8 := [0x51, 0x8a, 0x5f, 0x79, 0x01, 0x78, 0x00, 0x8a, 0x5f, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x01, 0x18, 0x00, 0x8a, 0x51, 0x8a, 0x5f, 0x79, 0x01, 0x30, 0x00, 0x8a, 0x5f, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x48, 0x00, 0x8a, 0x5f, 0x8a, 0x55]
theorem mv3Fn_85__sz_c17 : mv3Fn_85__c17.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c17 : mv3Fn_85__c17.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c17 : (mv3Fn_85__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b17 := by decide
def mv3Fn_85__c18 : Array Opcode := #[.opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 6, .opInvoke, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opRot, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8]
private def mv3Fn_85__b18 : List UInt8 := [0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x51, 0x8a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x56, 0x8a, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7b, 0x7b, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x58]
theorem mv3Fn_85__sz_c18 : mv3Fn_85__c18.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c18 : mv3Fn_85__c18.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c18 : (mv3Fn_85__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b18 := by decide
def mv3Fn_85__c19 : Array Opcode := #[.opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 6, .opInvoke, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opRot, .opSmallInt 2, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop]
private def mv3Fn_85__b19 : List UInt8 := [0x79, 0x58, 0x79, 0x58, 0x79, 0x56, 0x8a, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x7b, 0x52, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x6b, 0x6b, 0x6b, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75]
theorem mv3Fn_85__sz_c19 : mv3Fn_85__c19.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c19 : mv3Fn_85__c19.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c19 : (mv3Fn_85__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b19 := by decide
def mv3Fn_85__c20 : Array Opcode := #[.opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv3Fn_85__b20 : List UInt8 := [0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x6c]
theorem mv3Fn_85__sz_c20 : mv3Fn_85__c20.size = 10 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__val_c20 : mv3Fn_85__c20.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_85__enc_c20 : (mv3Fn_85__c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_85__b20 := by decide
def mv3Fn_85__t0_0 : Array Opcode := mv3Fn_85__c0 ++ mv3Fn_85__c1
theorem mv3Fn_85__sz_t0_0 : mv3Fn_85__t0_0.size = 80 := by simp [mv3Fn_85__t0_0, mv3Fn_85__sz_c0, mv3Fn_85__sz_c1]
def mv3Fn_85__t0_1 : Array Opcode := mv3Fn_85__c2 ++ mv3Fn_85__c3
theorem mv3Fn_85__sz_t0_1 : mv3Fn_85__t0_1.size = 80 := by simp [mv3Fn_85__t0_1, mv3Fn_85__sz_c2, mv3Fn_85__sz_c3]
def mv3Fn_85__t0_2 : Array Opcode := mv3Fn_85__c4 ++ mv3Fn_85__c5
theorem mv3Fn_85__sz_t0_2 : mv3Fn_85__t0_2.size = 80 := by simp [mv3Fn_85__t0_2, mv3Fn_85__sz_c4, mv3Fn_85__sz_c5]
def mv3Fn_85__t0_3 : Array Opcode := mv3Fn_85__c6 ++ mv3Fn_85__c7
theorem mv3Fn_85__sz_t0_3 : mv3Fn_85__t0_3.size = 80 := by simp [mv3Fn_85__t0_3, mv3Fn_85__sz_c6, mv3Fn_85__sz_c7]
def mv3Fn_85__t0_4 : Array Opcode := mv3Fn_85__c8 ++ mv3Fn_85__c9
theorem mv3Fn_85__sz_t0_4 : mv3Fn_85__t0_4.size = 80 := by simp [mv3Fn_85__t0_4, mv3Fn_85__sz_c8, mv3Fn_85__sz_c9]
def mv3Fn_85__t0_5 : Array Opcode := mv3Fn_85__c10 ++ mv3Fn_85__c11
theorem mv3Fn_85__sz_t0_5 : mv3Fn_85__t0_5.size = 80 := by simp [mv3Fn_85__t0_5, mv3Fn_85__sz_c10, mv3Fn_85__sz_c11]
def mv3Fn_85__t0_6 : Array Opcode := mv3Fn_85__c12 ++ mv3Fn_85__c13
theorem mv3Fn_85__sz_t0_6 : mv3Fn_85__t0_6.size = 80 := by simp [mv3Fn_85__t0_6, mv3Fn_85__sz_c12, mv3Fn_85__sz_c13]
def mv3Fn_85__t0_7 : Array Opcode := mv3Fn_85__c14 ++ mv3Fn_85__c15
theorem mv3Fn_85__sz_t0_7 : mv3Fn_85__t0_7.size = 80 := by simp [mv3Fn_85__t0_7, mv3Fn_85__sz_c14, mv3Fn_85__sz_c15]
def mv3Fn_85__t0_8 : Array Opcode := mv3Fn_85__c16 ++ mv3Fn_85__c17
theorem mv3Fn_85__sz_t0_8 : mv3Fn_85__t0_8.size = 80 := by simp [mv3Fn_85__t0_8, mv3Fn_85__sz_c16, mv3Fn_85__sz_c17]
def mv3Fn_85__t0_9 : Array Opcode := mv3Fn_85__c18 ++ mv3Fn_85__c19
theorem mv3Fn_85__sz_t0_9 : mv3Fn_85__t0_9.size = 80 := by simp [mv3Fn_85__t0_9, mv3Fn_85__sz_c18, mv3Fn_85__sz_c19]
def mv3Fn_85__t1_0 : Array Opcode := mv3Fn_85__t0_0 ++ mv3Fn_85__t0_1
theorem mv3Fn_85__sz_t1_0 : mv3Fn_85__t1_0.size = 160 := by simp [mv3Fn_85__t1_0, mv3Fn_85__sz_t0_0, mv3Fn_85__sz_t0_1]
def mv3Fn_85__t1_1 : Array Opcode := mv3Fn_85__t0_2 ++ mv3Fn_85__t0_3
theorem mv3Fn_85__sz_t1_1 : mv3Fn_85__t1_1.size = 160 := by simp [mv3Fn_85__t1_1, mv3Fn_85__sz_t0_2, mv3Fn_85__sz_t0_3]
def mv3Fn_85__t1_2 : Array Opcode := mv3Fn_85__t0_4 ++ mv3Fn_85__t0_5
theorem mv3Fn_85__sz_t1_2 : mv3Fn_85__t1_2.size = 160 := by simp [mv3Fn_85__t1_2, mv3Fn_85__sz_t0_4, mv3Fn_85__sz_t0_5]
def mv3Fn_85__t1_3 : Array Opcode := mv3Fn_85__t0_6 ++ mv3Fn_85__t0_7
theorem mv3Fn_85__sz_t1_3 : mv3Fn_85__t1_3.size = 160 := by simp [mv3Fn_85__t1_3, mv3Fn_85__sz_t0_6, mv3Fn_85__sz_t0_7]
def mv3Fn_85__t1_4 : Array Opcode := mv3Fn_85__t0_8 ++ mv3Fn_85__t0_9
theorem mv3Fn_85__sz_t1_4 : mv3Fn_85__t1_4.size = 160 := by simp [mv3Fn_85__t1_4, mv3Fn_85__sz_t0_8, mv3Fn_85__sz_t0_9]
def mv3Fn_85__t2_0 : Array Opcode := mv3Fn_85__t1_0 ++ mv3Fn_85__t1_1
theorem mv3Fn_85__sz_t2_0 : mv3Fn_85__t2_0.size = 320 := by simp [mv3Fn_85__t2_0, mv3Fn_85__sz_t1_0, mv3Fn_85__sz_t1_1]
def mv3Fn_85__t2_1 : Array Opcode := mv3Fn_85__t1_2 ++ mv3Fn_85__t1_3
theorem mv3Fn_85__sz_t2_1 : mv3Fn_85__t2_1.size = 320 := by simp [mv3Fn_85__t2_1, mv3Fn_85__sz_t1_2, mv3Fn_85__sz_t1_3]
def mv3Fn_85__t2_2 : Array Opcode := mv3Fn_85__t1_4 ++ mv3Fn_85__c20
theorem mv3Fn_85__sz_t2_2 : mv3Fn_85__t2_2.size = 170 := by simp [mv3Fn_85__t2_2, mv3Fn_85__sz_t1_4, mv3Fn_85__sz_c20]
def mv3Fn_85__t3_0 : Array Opcode := mv3Fn_85__t2_0 ++ mv3Fn_85__t2_1
theorem mv3Fn_85__sz_t3_0 : mv3Fn_85__t3_0.size = 640 := by simp [mv3Fn_85__t3_0, mv3Fn_85__sz_t2_0, mv3Fn_85__sz_t2_1]
def mv3FnOps_85 : Array Opcode := mv3Fn_85__t3_0 ++ mv3Fn_85__t2_2
theorem mv3FnOps_85_size : mv3FnOps_85.size = 810 := by simp [mv3FnOps_85, mv3Fn_85__sz_t3_0, mv3Fn_85__sz_t2_2]
private theorem mv3Fn_85__toList_eq : mv3FnOps_85.toList = (mv3Fn_85__c0.toList ++ mv3Fn_85__c1.toList ++ mv3Fn_85__c2.toList ++ mv3Fn_85__c3.toList ++ mv3Fn_85__c4.toList ++ mv3Fn_85__c5.toList ++ mv3Fn_85__c6.toList ++ mv3Fn_85__c7.toList ++ mv3Fn_85__c8.toList ++ mv3Fn_85__c9.toList ++ mv3Fn_85__c10.toList ++ mv3Fn_85__c11.toList ++ mv3Fn_85__c12.toList ++ mv3Fn_85__c13.toList ++ mv3Fn_85__c14.toList ++ mv3Fn_85__c15.toList ++ mv3Fn_85__c16.toList ++ mv3Fn_85__c17.toList ++ mv3Fn_85__c18.toList ++ mv3Fn_85__c19.toList ++ mv3Fn_85__c20.toList) := by
  simp only [mv3FnOps_85, mv3Fn_85__t3_0, mv3Fn_85__t2_2, mv3Fn_85__t2_1, mv3Fn_85__t2_0, mv3Fn_85__t1_4, mv3Fn_85__t1_3, mv3Fn_85__t1_2, mv3Fn_85__t1_1, mv3Fn_85__t1_0, mv3Fn_85__t0_9, mv3Fn_85__t0_8, mv3Fn_85__t0_7, mv3Fn_85__t0_6, mv3Fn_85__t0_5, mv3Fn_85__t0_4, mv3Fn_85__t0_3, mv3Fn_85__t0_2, mv3Fn_85__t0_1, mv3Fn_85__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_85__body_eq : mv3FnBody_85.data.toList = [mv3Fn_85__b0, mv3Fn_85__b1, mv3Fn_85__b2, mv3Fn_85__b3, mv3Fn_85__b4, mv3Fn_85__b5, mv3Fn_85__b6, mv3Fn_85__b7, mv3Fn_85__b8, mv3Fn_85__b9, mv3Fn_85__b10, mv3Fn_85__b11, mv3Fn_85__b12, mv3Fn_85__b13, mv3Fn_85__b14, mv3Fn_85__b15, mv3Fn_85__b16, mv3Fn_85__b17, mv3Fn_85__b18, mv3Fn_85__b19, mv3Fn_85__b20].flatten := by
  have h := p3EqChunkStreams_sound 3744 [] [mv3FnBody_85.data.toList] [] [mv3Fn_85__b0, mv3Fn_85__b1, mv3Fn_85__b2, mv3Fn_85__b3, mv3Fn_85__b4, mv3Fn_85__b5, mv3Fn_85__b6, mv3Fn_85__b7, mv3Fn_85__b8, mv3Fn_85__b9, mv3Fn_85__b10, mv3Fn_85__b11, mv3Fn_85__b12, mv3Fn_85__b13, mv3Fn_85__b14, mv3Fn_85__b15, mv3Fn_85__b16, mv3Fn_85__b17, mv3Fn_85__b18, mv3Fn_85__b19, mv3Fn_85__b20] (by decide)
  simpa using h
private theorem mv3Fn_85__val_all : mv3FnOps_85.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_85__c0.toList ++ mv3Fn_85__c1.toList ++ mv3Fn_85__c2.toList ++ mv3Fn_85__c3.toList ++ mv3Fn_85__c4.toList ++ mv3Fn_85__c5.toList ++ mv3Fn_85__c6.toList ++ mv3Fn_85__c7.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_85__val_c0, mv3_toList_all_of_array_all mv3Fn_85__val_c1, mv3_toList_all_of_array_all mv3Fn_85__val_c2, mv3_toList_all_of_array_all mv3Fn_85__val_c3, mv3_toList_all_of_array_all mv3Fn_85__val_c4, mv3_toList_all_of_array_all mv3Fn_85__val_c5, mv3_toList_all_of_array_all mv3Fn_85__val_c6, mv3_toList_all_of_array_all mv3Fn_85__val_c7, Bool.and_self]
  have hv1 : (mv3Fn_85__c8.toList ++ mv3Fn_85__c9.toList ++ mv3Fn_85__c10.toList ++ mv3Fn_85__c11.toList ++ mv3Fn_85__c12.toList ++ mv3Fn_85__c13.toList ++ mv3Fn_85__c14.toList ++ mv3Fn_85__c15.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_85__val_c8, mv3_toList_all_of_array_all mv3Fn_85__val_c9, mv3_toList_all_of_array_all mv3Fn_85__val_c10, mv3_toList_all_of_array_all mv3Fn_85__val_c11, mv3_toList_all_of_array_all mv3Fn_85__val_c12, mv3_toList_all_of_array_all mv3Fn_85__val_c13, mv3_toList_all_of_array_all mv3Fn_85__val_c14, mv3_toList_all_of_array_all mv3Fn_85__val_c15, Bool.and_self]
  have hv2 : (mv3Fn_85__c16.toList ++ mv3Fn_85__c17.toList ++ mv3Fn_85__c18.toList ++ mv3Fn_85__c19.toList ++ mv3Fn_85__c20.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_85__val_c16, mv3_toList_all_of_array_all mv3Fn_85__val_c17, mv3_toList_all_of_array_all mv3Fn_85__val_c18, mv3_toList_all_of_array_all mv3Fn_85__val_c19, mv3_toList_all_of_array_all mv3Fn_85__val_c20, Bool.and_self]
  rw [mv3Fn_85__toList_eq]
  have hall := mv3_all_append (mv3_all_append (hv0) hv1) hv2
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_85__enc_all : (mv3FnOps_85.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_85__b0, mv3Fn_85__b1, mv3Fn_85__b2, mv3Fn_85__b3, mv3Fn_85__b4, mv3Fn_85__b5, mv3Fn_85__b6, mv3Fn_85__b7, mv3Fn_85__b8, mv3Fn_85__b9, mv3Fn_85__b10, mv3Fn_85__b11, mv3Fn_85__b12, mv3Fn_85__b13, mv3Fn_85__b14, mv3Fn_85__b15, mv3Fn_85__b16, mv3Fn_85__b17, mv3Fn_85__b18, mv3Fn_85__b19, mv3Fn_85__b20].flatten := by
  have he0 : ((mv3Fn_85__c0.toList ++ mv3Fn_85__c1.toList ++ mv3Fn_85__c2.toList ++ mv3Fn_85__c3.toList ++ mv3Fn_85__c4.toList ++ mv3Fn_85__c5.toList ++ mv3Fn_85__c6.toList ++ mv3Fn_85__c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_85__b0 ++ mv3Fn_85__b1 ++ mv3Fn_85__b2 ++ mv3Fn_85__b3 ++ mv3Fn_85__b4 ++ mv3Fn_85__b5 ++ mv3Fn_85__b6 ++ mv3Fn_85__b7) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_85__enc_c0, mv3Fn_85__enc_c1, mv3Fn_85__enc_c2, mv3Fn_85__enc_c3, mv3Fn_85__enc_c4, mv3Fn_85__enc_c5, mv3Fn_85__enc_c6, mv3Fn_85__enc_c7]
  have he1 : ((mv3Fn_85__c8.toList ++ mv3Fn_85__c9.toList ++ mv3Fn_85__c10.toList ++ mv3Fn_85__c11.toList ++ mv3Fn_85__c12.toList ++ mv3Fn_85__c13.toList ++ mv3Fn_85__c14.toList ++ mv3Fn_85__c15.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_85__b8 ++ mv3Fn_85__b9 ++ mv3Fn_85__b10 ++ mv3Fn_85__b11 ++ mv3Fn_85__b12 ++ mv3Fn_85__b13 ++ mv3Fn_85__b14 ++ mv3Fn_85__b15) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_85__enc_c8, mv3Fn_85__enc_c9, mv3Fn_85__enc_c10, mv3Fn_85__enc_c11, mv3Fn_85__enc_c12, mv3Fn_85__enc_c13, mv3Fn_85__enc_c14, mv3Fn_85__enc_c15]
  have he2 : ((mv3Fn_85__c16.toList ++ mv3Fn_85__c17.toList ++ mv3Fn_85__c18.toList ++ mv3Fn_85__c19.toList ++ mv3Fn_85__c20.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_85__b16 ++ mv3Fn_85__b17 ++ mv3Fn_85__b18 ++ mv3Fn_85__b19 ++ mv3Fn_85__b20) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_85__enc_c16, mv3Fn_85__enc_c17, mv3Fn_85__enc_c18, mv3Fn_85__enc_c19, mv3Fn_85__enc_c20]
  rw [mv3Fn_85__toList_eq]
  have hall := mv3_enc_append (mv3_enc_append (he0) he1) he2
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_85 : decodeBytecode mv3FnBody_85 = some mv3FnOps_85 := by
  have hval : mv3FnOps_85.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_85__val_all
  have henc : mv3FnBody_85.data.toList = (mv3FnOps_85.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_85__body_eq, mv3Fn_85__enc_all]
  exact decode_of_list_eq mv3FnBody_85 mv3FnOps_85 henc hval
def mv3Fn_86__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 3, .opRoll, .op1Negate, .opToAltStack, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSub, .opSplit, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 9, .opInvoke, .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 9]
private def mv3Fn_86__b0 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x53, 0x7a, 0x4f, 0x6b, 0x65, 0x82, 0x02, 0xc0, 0x00, 0x94, 0x7f, 0x65, 0x82, 0x01, 0x30, 0x94, 0x7f, 0x01, 0x18, 0x7f, 0x59, 0x8a, 0x56, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x59]
theorem mv3Fn_86__sz_c0 : mv3Fn_86__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_86__val_c0 : mv3Fn_86__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_86__enc_c0 : (mv3Fn_86__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_86__b0 := by decide
def mv3Fn_86__c1 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd, .opAdd, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNot, .opUntil, .op2Drop, .op2Drop, .op1Negate, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .op1Negate, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opBegin, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2]
private def mv3Fn_86__b1 : List UInt8 := [0x8a, 0x01, 0x18, 0x8a, 0x93, 0x93, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x82, 0x91, 0x66, 0x6d, 0x6d, 0x4f, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x4f, 0x6b, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x65, 0x52, 0x79, 0x52, 0x79, 0x52]
theorem mv3Fn_86__sz_c1 : mv3Fn_86__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_86__val_c1 : mv3Fn_86__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_86__enc_c1 : (mv3Fn_86__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_86__b1 := by decide
def mv3Fn_86__c2 : Array Opcode := #[.opPick, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opNip, .opSmallInt 7, .opInvoke]
private def mv3Fn_86__b2 : List UInt8 := [0x79, 0x56, 0x7a, 0x5a, 0x8a, 0x54, 0x7a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x38, 0x8a, 0x66, 0x6c, 0x75, 0x77, 0x57, 0x8a]
theorem mv3Fn_86__sz_c2 : mv3Fn_86__c2.size = 22 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_86__val_c2 : mv3Fn_86__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_86__enc_c2 : (mv3Fn_86__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_86__b2 := by decide
def mv3Fn_86__t0_0 : Array Opcode := mv3Fn_86__c0 ++ mv3Fn_86__c1
theorem mv3Fn_86__sz_t0_0 : mv3Fn_86__t0_0.size = 80 := by simp [mv3Fn_86__t0_0, mv3Fn_86__sz_c0, mv3Fn_86__sz_c1]
def mv3FnOps_86 : Array Opcode := mv3Fn_86__t0_0 ++ mv3Fn_86__c2
theorem mv3FnOps_86_size : mv3FnOps_86.size = 102 := by simp [mv3FnOps_86, mv3Fn_86__sz_t0_0, mv3Fn_86__sz_c2]
private theorem mv3Fn_86__toList_eq : mv3FnOps_86.toList = (mv3Fn_86__c0.toList ++ mv3Fn_86__c1.toList ++ mv3Fn_86__c2.toList) := by
  simp only [mv3FnOps_86, mv3Fn_86__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_86__body_eq : mv3FnBody_86.data.toList = [mv3Fn_86__b0, mv3Fn_86__b1, mv3Fn_86__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_86.data.toList] [] [mv3Fn_86__b0, mv3Fn_86__b1, mv3Fn_86__b2] (by decide)
  simpa using h
private theorem mv3Fn_86__val_all : mv3FnOps_86.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_86__c0.toList ++ mv3Fn_86__c1.toList ++ mv3Fn_86__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_86__val_c0, mv3_toList_all_of_array_all mv3Fn_86__val_c1, mv3_toList_all_of_array_all mv3Fn_86__val_c2, Bool.and_self]
  rw [mv3Fn_86__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_86__enc_all : (mv3FnOps_86.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_86__b0, mv3Fn_86__b1, mv3Fn_86__b2].flatten := by
  have he0 : ((mv3Fn_86__c0.toList ++ mv3Fn_86__c1.toList ++ mv3Fn_86__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_86__b0 ++ mv3Fn_86__b1 ++ mv3Fn_86__b2) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_86__enc_c0, mv3Fn_86__enc_c1, mv3Fn_86__enc_c2]
  rw [mv3Fn_86__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_86 : decodeBytecode mv3FnBody_86 = some mv3FnOps_86 := by
  have hval : mv3FnOps_86.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_86__val_all
  have henc : mv3FnBody_86.data.toList = (mv3FnOps_86.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_86__body_eq, mv3Fn_86__enc_all]
  exact decode_of_list_eq mv3FnBody_86 mv3FnOps_86 henc hval
def mv3Fn_87__c0 : Array Opcode := #[.opDepth, .opSmallInt 4, .opNumEqualVerify, .opSmallInt 3, .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x60]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 4, .opPick, .opSize, .push (.direct 2) (ByteArray.mk #[0x40, 0x01]), .opNumEqualVerify, .opDup, .opSha256, .opSmallInt 3, .opRoll, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 2) (ByteArray.mk #[0x01, 0x00]), .opBegin, .opDup, .opCat, .opSize, .push (.direct 1) (ByteArray.mk #[0x40]), .opNumEqual, .opUntil, .opBin2Num, .opTuck, .push (.direct 3) (ByteArray.mk #[0x0f, 0xfc, 0x00]), .opMul, .opAnd, .opBin2Num, .opOver]
private def mv3Fn_87__b0 : List UInt8 := [0x74, 0x54, 0x9d, 0x53, 0x79, 0x82, 0x01, 0x60, 0x9d, 0x01, 0x20, 0x7f, 0x54, 0x79, 0x82, 0x02, 0x40, 0x01, 0x9d, 0x76, 0xa8, 0x53, 0x7a, 0x88, 0x01, 0x40, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x02, 0x01, 0x00, 0x65, 0x76, 0x7e, 0x82, 0x01, 0x40, 0x9c, 0x66, 0x81, 0x7d, 0x03, 0x0f, 0xfc, 0x00, 0x95, 0x84, 0x81, 0x78]
theorem mv3Fn_87__sz_c0 : mv3Fn_87__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c0 : mv3Fn_87__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c0 : (mv3Fn_87__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b0 := by decide
def mv3Fn_87__c1 : Array Opcode := #[.opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x41]), .opNum2Bin, .opSwap, .push (.direct 3) (ByteArray.mk #[0x10, 0xfc, 0x00]), .opMul, .opAnd, .opBin2Num, .opNot, .opVerify, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 1, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xe8, 0x1b]), .opNumEqualVerify, .opSmallInt 2, .opRoll, .opDrop, .opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin, .opSwap, .push .op0 ByteArray.empty, .opBegin, .opDup, .opOutputValue, .opSmallInt 8, .opNum2Bin, .opOver, .opOutputTokenCategory, .opSize, .opSmallInt 1]
private def mv3Fn_87__b1 : List UInt8 := [0x53, 0x95, 0x93, 0x01, 0x41, 0x80, 0x7c, 0x03, 0x10, 0xfc, 0x00, 0x95, 0x84, 0x81, 0x91, 0x69, 0x01, 0x35, 0x8a, 0x01, 0x35, 0x8a, 0x51, 0x79, 0x82, 0x77, 0x02, 0xe8, 0x1b, 0x9d, 0x52, 0x7a, 0x75, 0xc4, 0x76, 0x54, 0x80, 0x7c, 0x00, 0x65, 0x76, 0xcc, 0x58, 0x80, 0x78, 0xd1, 0x82, 0x51]
theorem mv3Fn_87__sz_c1 : mv3Fn_87__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c1 : mv3Fn_87__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c1 : (mv3Fn_87__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b1 := by decide
def mv3Fn_87__c2 : Array Opcode := #[.opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenAmount, .opSmallInt 8, .opNum2Bin, .opCat, .opOver, .opOutputBytecode, .opSize, .opSmallInt 4, .opNum2Bin, .opSwap, .opCat, .opCat, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .opRot, .op1Add, .op2Dup, .opNumEqual, .opUntil, .opDrop, .opDrop, .opSha256, .opSmallInt 7, .opSplit]
private def mv3Fn_87__b2 : List UInt8 := [0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd3, 0x58, 0x80, 0x7e, 0x78, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, 0x7e, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b, 0x8b, 0x6e, 0x9c, 0x66, 0x75, 0x75, 0xa8, 0x57, 0x7f]
theorem mv3Fn_87__sz_c2 : mv3Fn_87__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c2 : mv3Fn_87__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c2 : (mv3Fn_87__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b2 := by decide
def mv3Fn_87__c3 : Array Opcode := #[.opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .push (.direct 32) (ByteArray.mk #[0x49, 0x81, 0xc8, 0xba, 0x74, 0x12, 0x67, 0x06, 0x87, 0x95, 0xe2, 0x21, 0x01, 0xe5, 0x8e, 0x7a, 0x95, 0x07, 0xe4, 0xac, 0x20, 0x24, 0x1e, 0x11, 0x4b, 0xd2, 0xd2, 0x0d, 0x06, 0xc4, 0x3e, 0xeb]), .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 4, .opPick, .opCat, .opSwap, .opCat, .opSha256, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opRot, .opSmallInt 2, .opPick]
private def mv3Fn_87__b3 : List UInt8 := [0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x20, 0x49, 0x81, 0xc8, 0xba, 0x74, 0x12, 0x67, 0x06, 0x87, 0x95, 0xe2, 0x21, 0x01, 0xe5, 0x8e, 0x7a, 0x95, 0x07, 0xe4, 0xac, 0x20, 0x24, 0x1e, 0x11, 0x4b, 0xd2, 0xd2, 0x0d, 0x06, 0xc4, 0x3e, 0xeb, 0x01, 0x00, 0x7e, 0x54, 0x79, 0x7e, 0x7c, 0x7e, 0xa8, 0x52, 0x7a, 0x01, 0x20, 0x7f, 0x7b, 0x52, 0x79]
theorem mv3Fn_87__sz_c3 : mv3Fn_87__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c3 : mv3Fn_87__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c3 : (mv3Fn_87__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b3 := by decide
def mv3Fn_87__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 6, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 5, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 1, .opInvoke]
private def mv3Fn_87__b4 : List UInt8 := [0x01, 0x30, 0x8a, 0x01, 0x3a, 0x8a, 0x00, 0x56, 0x65, 0x7b, 0x01, 0x16, 0x8a, 0x54, 0x8a, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x01, 0x16, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x54, 0x8a, 0x6b, 0x55, 0x79, 0x59, 0x8a, 0x51, 0x8a]
theorem mv3Fn_87__sz_c4 : mv3Fn_87__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c4 : mv3Fn_87__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c4 : (mv3Fn_87__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b4 := by decide
def mv3Fn_87__c5 : Array Opcode := #[.opSmallInt 7, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 2) (ByteArray.mk #[0x30, 0x06]), .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 14, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 3, .opInvoke]
private def mv3Fn_87__b5 : List UInt8 := [0x57, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x01, 0x55, 0x8a, 0x55, 0x7a, 0x02, 0x30, 0x06, 0x01, 0x29, 0x8a, 0x6c, 0x6c, 0x55, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x6b, 0x01, 0x33, 0x8a, 0x01, 0x18, 0x8a, 0x93, 0x6c, 0x01, 0x13, 0x8a, 0x5e, 0x8a, 0x8b, 0x7c, 0x94, 0x53, 0x8a]
theorem mv3Fn_87__sz_c5 : mv3Fn_87__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c5 : mv3Fn_87__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c5 : (mv3Fn_87__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b5 := by decide
def mv3Fn_87__c6 : Array Opcode := #[.opFromAltStack, .opDup, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opDrop, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opDrop]
private def mv3Fn_87__b6 : List UInt8 := [0x6c, 0x76, 0x6b, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x57, 0x79, 0x02, 0x20, 0x01, 0x7f, 0x7c, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x01, 0x28, 0x8a, 0x75, 0x82, 0x91, 0x66, 0x75, 0x02, 0x00, 0x03, 0x7f, 0x7c, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x01, 0x28, 0x8a, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x01, 0x3f, 0x8a, 0x75]
theorem mv3Fn_87__sz_c6 : mv3Fn_87__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c6 : mv3Fn_87__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c6 : (mv3Fn_87__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b6 := by decide
def mv3Fn_87__c7 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opDup, .opToAltStack, .opDup, .opDup, .opSmallInt 3, .opInvoke, .push (.direct 9) (ByteArray.mk #[0xfa, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opOver, .opSmallInt 3, .opInvoke, .opDup, .opSmallInt 3, .opInvoke, .push (.direct 9) (ByteArray.mk #[0xdd, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opMul, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opAdd]
private def mv3Fn_87__b7 : List UInt8 := [0x01, 0x28, 0x8a, 0x7c, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x01, 0x28, 0x8a, 0x76, 0x6b, 0x76, 0x76, 0x53, 0x8a, 0x09, 0xfa, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x93, 0x78, 0x53, 0x8a, 0x76, 0x53, 0x8a, 0x09, 0xdd, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x93, 0x95, 0x01, 0x22, 0x8a, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x93]
theorem mv3Fn_87__sz_c7 : mv3Fn_87__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c7 : mv3Fn_87__c7.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c7 : (mv3Fn_87__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b7 := by decide
def mv3Fn_87__c8 : Array Opcode := #[.opSwap, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opNip, .opNip, .opNip, .opMul, .opSwap, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 5, .opInvoke, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd, .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 4]
private def mv3Fn_87__b8 : List UInt8 := [0x7c, 0x82, 0x91, 0x66, 0x75, 0x01, 0x19, 0x8a, 0x77, 0x77, 0x77, 0x95, 0x7c, 0x01, 0x13, 0x8a, 0x54, 0x79, 0x02, 0x08, 0x01, 0x55, 0x8a, 0x95, 0x93, 0x01, 0x22, 0x8a, 0x01, 0x19, 0x8a, 0x57, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x01, 0x18, 0x8a, 0x93, 0x9d, 0x01, 0x3a, 0x8a, 0x01, 0x16, 0x8a, 0x54]
theorem mv3Fn_87__sz_c8 : mv3Fn_87__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c8 : mv3Fn_87__c8.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c8 : (mv3Fn_87__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b8 := by decide
def mv3Fn_87__c9 : Array Opcode := #[.opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 11, .opFromAltStack, .opFromAltStack, .opDup, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30])]
private def mv3Fn_87__b9 : List UInt8 := [0x8a, 0x6b, 0x53, 0x79, 0x02, 0x08, 0x01, 0x7f, 0x75, 0x01, 0x45, 0x8a, 0x5b, 0x6c, 0x6c, 0x76, 0x6b, 0x7c, 0x6b, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x01, 0x54, 0x8a, 0x6c, 0x76, 0x6b, 0x58, 0x8a, 0x58, 0x79, 0x59, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x00, 0x57, 0x01, 0x39, 0x8a, 0x01, 0x30]
theorem mv3Fn_87__sz_c9 : mv3Fn_87__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c9 : mv3Fn_87__c9.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c9 : (mv3Fn_87__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b9 := by decide
def mv3Fn_87__c10 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 9, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 9, .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opSmallInt 9, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opSmallInt 9, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 4]
private def mv3Fn_87__b10 : List UInt8 := [0x01, 0x29, 0x8a, 0x59, 0x79, 0x54, 0x79, 0x01, 0x56, 0x8a, 0x55, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x59, 0x8a, 0x51, 0x8a, 0x6c, 0x59, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x59, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x54, 0x8a, 0x57, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x54]
theorem mv3Fn_87__sz_c10 : mv3Fn_87__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c10 : mv3Fn_87__c10.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c10 : (mv3Fn_87__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b10 := by decide
def mv3Fn_87__c11 : Array Opcode := #[.opInvoke, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 4, .opInvoke, .opFromAltStack, .opOver, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x36]), .push .op0 ByteArray.empty, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke, .opFromAltStack, .opAdd, .opSwap, .op1Sub, .opSwap, .opOver, .opNot, .opUntil, .opNip, .opNip, .opNip, .opNip, .opRot, .opRot, .opToAltStack]
private def mv3Fn_87__b11 : List UInt8 := [0x8a, 0x88, 0x01, 0x16, 0x8a, 0x54, 0x8a, 0x6c, 0x78, 0x58, 0x8a, 0x01, 0x12, 0x8a, 0x01, 0x36, 0x00, 0x65, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79, 0x53, 0x7a, 0x5a, 0x8a, 0x6c, 0x93, 0x7c, 0x8c, 0x7c, 0x78, 0x91, 0x66, 0x77, 0x77, 0x77, 0x77, 0x7b, 0x7b, 0x6b]
theorem mv3Fn_87__sz_c11 : mv3Fn_87__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c11 : mv3Fn_87__c11.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c11 : (mv3Fn_87__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b11 := by decide
def mv3Fn_87__c12 : Array Opcode := #[.opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 4, .opInvoke, .opToAltStack, .opSwap, .opSmallInt 7, .opInvoke, .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 8, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23])]
private def mv3Fn_87__b12 : List UInt8 := [0x6b, 0x7c, 0x01, 0x16, 0x8a, 0x54, 0x8a, 0x6b, 0x7c, 0x57, 0x8a, 0x6c, 0x76, 0x6b, 0x58, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x59, 0x8a, 0x01, 0x23, 0x8a, 0x5d, 0x79, 0x59, 0x8a, 0x52, 0x8a, 0x01, 0x23, 0x8a, 0x5e, 0x79, 0x02, 0x08, 0x01, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x23]
theorem mv3Fn_87__sz_c12 : mv3Fn_87__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c12 : mv3Fn_87__c12.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c12 : (mv3Fn_87__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b12 := by decide
def mv3Fn_87__c13 : Array Opcode := #[.opInvoke, .opSmallInt 16, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 9, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opRoll, .opDrop, .opSmallInt 6, .opRoll, .opDrop, .opSmallInt 6, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .push (.direct 1) (ByteArray.mk #[0x29])]
private def mv3Fn_87__b13 : List UInt8 := [0x8a, 0x60, 0x79, 0x59, 0x8a, 0x52, 0x8a, 0x01, 0x23, 0x8a, 0x5b, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x59, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x55, 0x7a, 0x75, 0x56, 0x7a, 0x75, 0x56, 0x7a, 0x75, 0x57, 0x7a, 0x75, 0x01, 0x20, 0x56, 0x01, 0x39, 0x8a, 0x02, 0x00, 0x0c, 0x01, 0x29]
theorem mv3Fn_87__sz_c13 : mv3Fn_87__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c13 : mv3Fn_87__c13.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c13 : (mv3Fn_87__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b13 := by decide
def mv3Fn_87__c14 : Array Opcode := #[.opInvoke, .opRot, .opDrop, .push .op0 ByteArray.empty, .opSmallInt 7, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 8, .opSplit, .opSwap, .opSmallInt 6, .opRoll, .opSwap, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opSwap, .opSize, .opNip, .opNot, .opVerify, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 12, .opPick, .opSmallInt 10]
private def mv3Fn_87__b14 : List UInt8 := [0x8a, 0x7b, 0x75, 0x00, 0x57, 0x53, 0x7a, 0x53, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x01, 0x48, 0x8a, 0x55, 0x7a, 0x58, 0x7f, 0x7c, 0x56, 0x7a, 0x7c, 0x60, 0x01, 0x44, 0x8a, 0x7c, 0x82, 0x77, 0x91, 0x69, 0x6c, 0x6c, 0x6c, 0x6c, 0x5c, 0x79, 0x5a]
theorem mv3Fn_87__sz_c14 : mv3Fn_87__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c14 : mv3Fn_87__c14.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c14 : (mv3Fn_87__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b14 := by decide
def mv3Fn_87__c15 : Array Opcode := #[.opPick, .opCat, .opSmallInt 6, .opPick, .opCat, .opSmallInt 12, .opPick, .opCat, .opSmallInt 11, .opPick, .opCat, .opSmallInt 1, .opPick, .opCat, .opSmallInt 3, .opPick, .opCat, .opSmallInt 2, .opPick, .opCat, .opSmallInt 4, .opPick, .opCat, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opToAltStack, .opEqualVerify, .opFromAltStack, .opSmallInt 1, .opSplit, .opSwap, .opSmallInt 16, .opInvoke, .opSmallInt 2, .opLShiftNum, .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit]
private def mv3Fn_87__b15 : List UInt8 := [0x79, 0x7e, 0x56, 0x79, 0x7e, 0x5c, 0x79, 0x7e, 0x5b, 0x79, 0x7e, 0x51, 0x79, 0x7e, 0x53, 0x79, 0x7e, 0x52, 0x79, 0x7e, 0x54, 0x79, 0x7e, 0x5e, 0x79, 0x02, 0x08, 0x03, 0x7f, 0x6b, 0x88, 0x6c, 0x51, 0x7f, 0x7c, 0x60, 0x8a, 0x52, 0x8d, 0x7f, 0x01, 0x11, 0x7f]
theorem mv3Fn_87__sz_c15 : mv3Fn_87__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c15 : mv3Fn_87__c15.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c15 : (mv3Fn_87__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b15 := by decide
def mv3Fn_87__c16 : Array Opcode := #[.opSize, .opNip, .opNot, .opVerify, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]), .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opNip, .opSmallInt 9, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 4, .opInvoke, .opEqualVerify, .opBegin, .opDrop]
private def mv3Fn_87__b16 : List UInt8 := [0x82, 0x77, 0x91, 0x69, 0x56, 0x79, 0x01, 0x11, 0x03, 0x00, 0x00, 0x08, 0x54, 0x7a, 0x54, 0x7a, 0x01, 0x53, 0x8a, 0x01, 0x34, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x8a, 0x01, 0x3f, 0x8a, 0x77, 0x59, 0x8a, 0x51, 0x8a, 0x54, 0x8a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x54, 0x8a, 0x88, 0x65, 0x75]
theorem mv3Fn_87__sz_c16 : mv3Fn_87__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c16 : mv3Fn_87__c16.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c16 : (mv3Fn_87__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b16 := by decide
def mv3Fn_87__c17 : Array Opcode := #[.opDepth, .opNot, .opUntil, .opSmallInt 1]
private def mv3Fn_87__b17 : List UInt8 := [0x74, 0x91, 0x66, 0x51]
theorem mv3Fn_87__sz_c17 : mv3Fn_87__c17.size = 4 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__val_c17 : mv3Fn_87__c17.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_87__enc_c17 : (mv3Fn_87__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_87__b17 := by decide
def mv3Fn_87__t0_0 : Array Opcode := mv3Fn_87__c0 ++ mv3Fn_87__c1
theorem mv3Fn_87__sz_t0_0 : mv3Fn_87__t0_0.size = 80 := by simp [mv3Fn_87__t0_0, mv3Fn_87__sz_c0, mv3Fn_87__sz_c1]
def mv3Fn_87__t0_1 : Array Opcode := mv3Fn_87__c2 ++ mv3Fn_87__c3
theorem mv3Fn_87__sz_t0_1 : mv3Fn_87__t0_1.size = 80 := by simp [mv3Fn_87__t0_1, mv3Fn_87__sz_c2, mv3Fn_87__sz_c3]
def mv3Fn_87__t0_2 : Array Opcode := mv3Fn_87__c4 ++ mv3Fn_87__c5
theorem mv3Fn_87__sz_t0_2 : mv3Fn_87__t0_2.size = 80 := by simp [mv3Fn_87__t0_2, mv3Fn_87__sz_c4, mv3Fn_87__sz_c5]
def mv3Fn_87__t0_3 : Array Opcode := mv3Fn_87__c6 ++ mv3Fn_87__c7
theorem mv3Fn_87__sz_t0_3 : mv3Fn_87__t0_3.size = 80 := by simp [mv3Fn_87__t0_3, mv3Fn_87__sz_c6, mv3Fn_87__sz_c7]
def mv3Fn_87__t0_4 : Array Opcode := mv3Fn_87__c8 ++ mv3Fn_87__c9
theorem mv3Fn_87__sz_t0_4 : mv3Fn_87__t0_4.size = 80 := by simp [mv3Fn_87__t0_4, mv3Fn_87__sz_c8, mv3Fn_87__sz_c9]
def mv3Fn_87__t0_5 : Array Opcode := mv3Fn_87__c10 ++ mv3Fn_87__c11
theorem mv3Fn_87__sz_t0_5 : mv3Fn_87__t0_5.size = 80 := by simp [mv3Fn_87__t0_5, mv3Fn_87__sz_c10, mv3Fn_87__sz_c11]
def mv3Fn_87__t0_6 : Array Opcode := mv3Fn_87__c12 ++ mv3Fn_87__c13
theorem mv3Fn_87__sz_t0_6 : mv3Fn_87__t0_6.size = 80 := by simp [mv3Fn_87__t0_6, mv3Fn_87__sz_c12, mv3Fn_87__sz_c13]
def mv3Fn_87__t0_7 : Array Opcode := mv3Fn_87__c14 ++ mv3Fn_87__c15
theorem mv3Fn_87__sz_t0_7 : mv3Fn_87__t0_7.size = 80 := by simp [mv3Fn_87__t0_7, mv3Fn_87__sz_c14, mv3Fn_87__sz_c15]
def mv3Fn_87__t0_8 : Array Opcode := mv3Fn_87__c16 ++ mv3Fn_87__c17
theorem mv3Fn_87__sz_t0_8 : mv3Fn_87__t0_8.size = 44 := by simp [mv3Fn_87__t0_8, mv3Fn_87__sz_c16, mv3Fn_87__sz_c17]
def mv3Fn_87__t1_0 : Array Opcode := mv3Fn_87__t0_0 ++ mv3Fn_87__t0_1
theorem mv3Fn_87__sz_t1_0 : mv3Fn_87__t1_0.size = 160 := by simp [mv3Fn_87__t1_0, mv3Fn_87__sz_t0_0, mv3Fn_87__sz_t0_1]
def mv3Fn_87__t1_1 : Array Opcode := mv3Fn_87__t0_2 ++ mv3Fn_87__t0_3
theorem mv3Fn_87__sz_t1_1 : mv3Fn_87__t1_1.size = 160 := by simp [mv3Fn_87__t1_1, mv3Fn_87__sz_t0_2, mv3Fn_87__sz_t0_3]
def mv3Fn_87__t1_2 : Array Opcode := mv3Fn_87__t0_4 ++ mv3Fn_87__t0_5
theorem mv3Fn_87__sz_t1_2 : mv3Fn_87__t1_2.size = 160 := by simp [mv3Fn_87__t1_2, mv3Fn_87__sz_t0_4, mv3Fn_87__sz_t0_5]
def mv3Fn_87__t1_3 : Array Opcode := mv3Fn_87__t0_6 ++ mv3Fn_87__t0_7
theorem mv3Fn_87__sz_t1_3 : mv3Fn_87__t1_3.size = 160 := by simp [mv3Fn_87__t1_3, mv3Fn_87__sz_t0_6, mv3Fn_87__sz_t0_7]
def mv3Fn_87__t2_0 : Array Opcode := mv3Fn_87__t1_0 ++ mv3Fn_87__t1_1
theorem mv3Fn_87__sz_t2_0 : mv3Fn_87__t2_0.size = 320 := by simp [mv3Fn_87__t2_0, mv3Fn_87__sz_t1_0, mv3Fn_87__sz_t1_1]
def mv3Fn_87__t2_1 : Array Opcode := mv3Fn_87__t1_2 ++ mv3Fn_87__t1_3
theorem mv3Fn_87__sz_t2_1 : mv3Fn_87__t2_1.size = 320 := by simp [mv3Fn_87__t2_1, mv3Fn_87__sz_t1_2, mv3Fn_87__sz_t1_3]
def mv3Fn_87__t3_0 : Array Opcode := mv3Fn_87__t2_0 ++ mv3Fn_87__t2_1
theorem mv3Fn_87__sz_t3_0 : mv3Fn_87__t3_0.size = 640 := by simp [mv3Fn_87__t3_0, mv3Fn_87__sz_t2_0, mv3Fn_87__sz_t2_1]
def mv3FnOps_87 : Array Opcode := mv3Fn_87__t3_0 ++ mv3Fn_87__t0_8
theorem mv3FnOps_87_size : mv3FnOps_87.size = 684 := by simp [mv3FnOps_87, mv3Fn_87__sz_t3_0, mv3Fn_87__sz_t0_8]
private theorem mv3Fn_87__toList_eq : mv3FnOps_87.toList = (mv3Fn_87__c0.toList ++ mv3Fn_87__c1.toList ++ mv3Fn_87__c2.toList ++ mv3Fn_87__c3.toList ++ mv3Fn_87__c4.toList ++ mv3Fn_87__c5.toList ++ mv3Fn_87__c6.toList ++ mv3Fn_87__c7.toList ++ mv3Fn_87__c8.toList ++ mv3Fn_87__c9.toList ++ mv3Fn_87__c10.toList ++ mv3Fn_87__c11.toList ++ mv3Fn_87__c12.toList ++ mv3Fn_87__c13.toList ++ mv3Fn_87__c14.toList ++ mv3Fn_87__c15.toList ++ mv3Fn_87__c16.toList ++ mv3Fn_87__c17.toList) := by
  simp only [mv3FnOps_87, mv3Fn_87__t3_0, mv3Fn_87__t2_1, mv3Fn_87__t2_0, mv3Fn_87__t1_3, mv3Fn_87__t1_2, mv3Fn_87__t1_1, mv3Fn_87__t1_0, mv3Fn_87__t0_8, mv3Fn_87__t0_7, mv3Fn_87__t0_6, mv3Fn_87__t0_5, mv3Fn_87__t0_4, mv3Fn_87__t0_3, mv3Fn_87__t0_2, mv3Fn_87__t0_1, mv3Fn_87__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_87__body_eq : mv3FnBody_87.data.toList = [mv3Fn_87__b0, mv3Fn_87__b1, mv3Fn_87__b2, mv3Fn_87__b3, mv3Fn_87__b4, mv3Fn_87__b5, mv3Fn_87__b6, mv3Fn_87__b7, mv3Fn_87__b8, mv3Fn_87__b9, mv3Fn_87__b10, mv3Fn_87__b11, mv3Fn_87__b12, mv3Fn_87__b13, mv3Fn_87__b14, mv3Fn_87__b15, mv3Fn_87__b16, mv3Fn_87__b17].flatten := by
  have h := p3EqChunkStreams_sound 3348 [] [mv3FnBody_87.data.toList] [] [mv3Fn_87__b0, mv3Fn_87__b1, mv3Fn_87__b2, mv3Fn_87__b3, mv3Fn_87__b4, mv3Fn_87__b5, mv3Fn_87__b6, mv3Fn_87__b7, mv3Fn_87__b8, mv3Fn_87__b9, mv3Fn_87__b10, mv3Fn_87__b11, mv3Fn_87__b12, mv3Fn_87__b13, mv3Fn_87__b14, mv3Fn_87__b15, mv3Fn_87__b16, mv3Fn_87__b17] (by decide)
  simpa using h
private theorem mv3Fn_87__val_all : mv3FnOps_87.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_87__c0.toList ++ mv3Fn_87__c1.toList ++ mv3Fn_87__c2.toList ++ mv3Fn_87__c3.toList ++ mv3Fn_87__c4.toList ++ mv3Fn_87__c5.toList ++ mv3Fn_87__c6.toList ++ mv3Fn_87__c7.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_87__val_c0, mv3_toList_all_of_array_all mv3Fn_87__val_c1, mv3_toList_all_of_array_all mv3Fn_87__val_c2, mv3_toList_all_of_array_all mv3Fn_87__val_c3, mv3_toList_all_of_array_all mv3Fn_87__val_c4, mv3_toList_all_of_array_all mv3Fn_87__val_c5, mv3_toList_all_of_array_all mv3Fn_87__val_c6, mv3_toList_all_of_array_all mv3Fn_87__val_c7, Bool.and_self]
  have hv1 : (mv3Fn_87__c8.toList ++ mv3Fn_87__c9.toList ++ mv3Fn_87__c10.toList ++ mv3Fn_87__c11.toList ++ mv3Fn_87__c12.toList ++ mv3Fn_87__c13.toList ++ mv3Fn_87__c14.toList ++ mv3Fn_87__c15.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_87__val_c8, mv3_toList_all_of_array_all mv3Fn_87__val_c9, mv3_toList_all_of_array_all mv3Fn_87__val_c10, mv3_toList_all_of_array_all mv3Fn_87__val_c11, mv3_toList_all_of_array_all mv3Fn_87__val_c12, mv3_toList_all_of_array_all mv3Fn_87__val_c13, mv3_toList_all_of_array_all mv3Fn_87__val_c14, mv3_toList_all_of_array_all mv3Fn_87__val_c15, Bool.and_self]
  have hv2 : (mv3Fn_87__c16.toList ++ mv3Fn_87__c17.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_87__val_c16, mv3_toList_all_of_array_all mv3Fn_87__val_c17, Bool.and_self]
  rw [mv3Fn_87__toList_eq]
  have hall := mv3_all_append (mv3_all_append (hv0) hv1) hv2
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_87__enc_all : (mv3FnOps_87.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_87__b0, mv3Fn_87__b1, mv3Fn_87__b2, mv3Fn_87__b3, mv3Fn_87__b4, mv3Fn_87__b5, mv3Fn_87__b6, mv3Fn_87__b7, mv3Fn_87__b8, mv3Fn_87__b9, mv3Fn_87__b10, mv3Fn_87__b11, mv3Fn_87__b12, mv3Fn_87__b13, mv3Fn_87__b14, mv3Fn_87__b15, mv3Fn_87__b16, mv3Fn_87__b17].flatten := by
  have he0 : ((mv3Fn_87__c0.toList ++ mv3Fn_87__c1.toList ++ mv3Fn_87__c2.toList ++ mv3Fn_87__c3.toList ++ mv3Fn_87__c4.toList ++ mv3Fn_87__c5.toList ++ mv3Fn_87__c6.toList ++ mv3Fn_87__c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_87__b0 ++ mv3Fn_87__b1 ++ mv3Fn_87__b2 ++ mv3Fn_87__b3 ++ mv3Fn_87__b4 ++ mv3Fn_87__b5 ++ mv3Fn_87__b6 ++ mv3Fn_87__b7) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_87__enc_c0, mv3Fn_87__enc_c1, mv3Fn_87__enc_c2, mv3Fn_87__enc_c3, mv3Fn_87__enc_c4, mv3Fn_87__enc_c5, mv3Fn_87__enc_c6, mv3Fn_87__enc_c7]
  have he1 : ((mv3Fn_87__c8.toList ++ mv3Fn_87__c9.toList ++ mv3Fn_87__c10.toList ++ mv3Fn_87__c11.toList ++ mv3Fn_87__c12.toList ++ mv3Fn_87__c13.toList ++ mv3Fn_87__c14.toList ++ mv3Fn_87__c15.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_87__b8 ++ mv3Fn_87__b9 ++ mv3Fn_87__b10 ++ mv3Fn_87__b11 ++ mv3Fn_87__b12 ++ mv3Fn_87__b13 ++ mv3Fn_87__b14 ++ mv3Fn_87__b15) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_87__enc_c8, mv3Fn_87__enc_c9, mv3Fn_87__enc_c10, mv3Fn_87__enc_c11, mv3Fn_87__enc_c12, mv3Fn_87__enc_c13, mv3Fn_87__enc_c14, mv3Fn_87__enc_c15]
  have he2 : ((mv3Fn_87__c16.toList ++ mv3Fn_87__c17.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_87__b16 ++ mv3Fn_87__b17) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_87__enc_c16, mv3Fn_87__enc_c17]
  rw [mv3Fn_87__toList_eq]
  have hall := mv3_enc_append (mv3_enc_append (he0) he1) he2
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_87 : decodeBytecode mv3FnBody_87 = some mv3FnOps_87 := by
  have hval : mv3FnOps_87.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_87__val_all
  have henc : mv3FnBody_87.data.toList = (mv3FnOps_87.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_87__body_eq, mv3Fn_87__enc_all]
  exact decode_of_list_eq mv3FnBody_87 mv3FnOps_87 henc hval
def mv3Fn_88__c0 : Array Opcode := #[.opDepth, .opSmallInt 2, .opNumEqualVerify, .opDepth, .opSmallInt 2, .opSub, .opPick, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x58, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x20, 0x07]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x65]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x40, 0x01]), .opSplit]
private def mv3Fn_88__b0 : List UInt8 := [0x74, 0x52, 0x9d, 0x74, 0x52, 0x94, 0x79, 0x82, 0x01, 0x30, 0x9d, 0x01, 0x41, 0x8a, 0x02, 0x58, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x00, 0xca, 0x02, 0x20, 0x07, 0x7f, 0x77, 0x02, 0x08, 0x01, 0x7f, 0x01, 0x18, 0x7f, 0x77, 0x02, 0x00, 0x03, 0x7f, 0x02, 0x10, 0x02, 0x7f, 0x75, 0x00, 0xca, 0x01, 0x65, 0x7f, 0x77, 0x02, 0x40, 0x01, 0x7f]
theorem mv3Fn_88__sz_c0 : mv3Fn_88__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__val_c0 : mv3Fn_88__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__enc_c0 : (mv3Fn_88__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_88__b0 := by decide
def mv3Fn_88__c1 : Array Opcode := #[.opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x22]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify, .opDup, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSplit, .opDrop, .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x01]), .opSplit, .opNip]
private def mv3Fn_88__b1 : List UInt8 := [0x75, 0x00, 0xca, 0x01, 0x22, 0x7f, 0x77, 0x01, 0x40, 0x7f, 0x75, 0x01, 0x20, 0x7f, 0x57, 0x79, 0x02, 0xa8, 0x02, 0x01, 0x1d, 0x8a, 0x59, 0x8a, 0x01, 0x57, 0x8a, 0x54, 0x8a, 0x52, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x88, 0x76, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x38, 0x01, 0x7f, 0x75, 0x51, 0x79, 0x02, 0x58, 0x01, 0x7f, 0x77]
theorem mv3Fn_88__sz_c1 : mv3Fn_88__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__val_c1 : mv3Fn_88__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__enc_c1 : (mv3Fn_88__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_88__b1 := by decide
def mv3Fn_88__c2 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opEqualVerify, .opBegin, .opDrop, .opDepth, .opNot]
private def mv3Fn_88__b2 : List UInt8 := [0x02, 0xa8, 0x00, 0x7f, 0x75, 0x52, 0x79, 0x02, 0x00, 0x02, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x53, 0x79, 0x02, 0xc0, 0x02, 0x01, 0x1d, 0x8a, 0x54, 0x79, 0x02, 0xd8, 0x02, 0x01, 0x1d, 0x8a, 0x55, 0x79, 0x02, 0xf0, 0x02, 0x01, 0x1d, 0x8a, 0x01, 0x58, 0x8a, 0x54, 0x8a, 0x52, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x88, 0x65, 0x75, 0x74, 0x91]
theorem mv3Fn_88__sz_c2 : mv3Fn_88__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__val_c2 : mv3Fn_88__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__enc_c2 : (mv3Fn_88__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_88__b2 := by decide
def mv3Fn_88__c3 : Array Opcode := #[.opUntil, .opSmallInt 1]
private def mv3Fn_88__b3 : List UInt8 := [0x66, 0x51]
theorem mv3Fn_88__sz_c3 : mv3Fn_88__c3.size = 2 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__val_c3 : mv3Fn_88__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_88__enc_c3 : (mv3Fn_88__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_88__b3 := by decide
def mv3Fn_88__t0_0 : Array Opcode := mv3Fn_88__c0 ++ mv3Fn_88__c1
theorem mv3Fn_88__sz_t0_0 : mv3Fn_88__t0_0.size = 80 := by simp [mv3Fn_88__t0_0, mv3Fn_88__sz_c0, mv3Fn_88__sz_c1]
def mv3Fn_88__t0_1 : Array Opcode := mv3Fn_88__c2 ++ mv3Fn_88__c3
theorem mv3Fn_88__sz_t0_1 : mv3Fn_88__t0_1.size = 42 := by simp [mv3Fn_88__t0_1, mv3Fn_88__sz_c2, mv3Fn_88__sz_c3]
def mv3FnOps_88 : Array Opcode := mv3Fn_88__t0_0 ++ mv3Fn_88__t0_1
theorem mv3FnOps_88_size : mv3FnOps_88.size = 122 := by simp [mv3FnOps_88, mv3Fn_88__sz_t0_0, mv3Fn_88__sz_t0_1]
private theorem mv3Fn_88__toList_eq : mv3FnOps_88.toList = (mv3Fn_88__c0.toList ++ mv3Fn_88__c1.toList ++ mv3Fn_88__c2.toList ++ mv3Fn_88__c3.toList) := by
  simp only [mv3FnOps_88, mv3Fn_88__t0_1, mv3Fn_88__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_88__body_eq : mv3FnBody_88.data.toList = [mv3Fn_88__b0, mv3Fn_88__b1, mv3Fn_88__b2, mv3Fn_88__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_88.data.toList] [] [mv3Fn_88__b0, mv3Fn_88__b1, mv3Fn_88__b2, mv3Fn_88__b3] (by decide)
  simpa using h
private theorem mv3Fn_88__val_all : mv3FnOps_88.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_88__c0.toList ++ mv3Fn_88__c1.toList ++ mv3Fn_88__c2.toList ++ mv3Fn_88__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_88__val_c0, mv3_toList_all_of_array_all mv3Fn_88__val_c1, mv3_toList_all_of_array_all mv3Fn_88__val_c2, mv3_toList_all_of_array_all mv3Fn_88__val_c3, Bool.and_self]
  rw [mv3Fn_88__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_88__enc_all : (mv3FnOps_88.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_88__b0, mv3Fn_88__b1, mv3Fn_88__b2, mv3Fn_88__b3].flatten := by
  have he0 : ((mv3Fn_88__c0.toList ++ mv3Fn_88__c1.toList ++ mv3Fn_88__c2.toList ++ mv3Fn_88__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_88__b0 ++ mv3Fn_88__b1 ++ mv3Fn_88__b2 ++ mv3Fn_88__b3) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_88__enc_c0, mv3Fn_88__enc_c1, mv3Fn_88__enc_c2, mv3Fn_88__enc_c3]
  rw [mv3Fn_88__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_88 : decodeBytecode mv3FnBody_88 = some mv3FnOps_88 := by
  have hval : mv3FnOps_88.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_88__val_all
  have henc : mv3FnBody_88.data.toList = (mv3FnOps_88.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_88__body_eq, mv3Fn_88__enc_all]
  exact decode_of_list_eq mv3FnBody_88 mv3FnOps_88 henc hval
def mv3Fn_89__c0 : Array Opcode := #[.opDepth, .opSmallInt 3, .opNumEqualVerify, .push .op0 ByteArray.empty, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 2) (ByteArray.mk #[0xc0, 0x12]), .opElse, .push (.direct 2) (ByteArray.mk #[0x00, 0x11]), .opEndIf, .opSmallInt 3, .opPick, .opSize, .opNip, .opSub, .opNum2Bin, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x03]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .opSmallInt 16, .opInvoke, .opSmallInt 2, .opLShiftNum, .opSplit, .opDrop, .opInputIndex, .opSmallInt 2, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop]
private def mv3Fn_89__b0 : List UInt8 := [0x74, 0x53, 0x9d, 0x00, 0xc0, 0x52, 0x9c, 0x63, 0x02, 0xc0, 0x12, 0x67, 0x02, 0x00, 0x11, 0x68, 0x53, 0x79, 0x82, 0x77, 0x94, 0x80, 0x88, 0x01, 0x41, 0x8a, 0x02, 0x08, 0x03, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x60, 0x8a, 0x52, 0x8d, 0x7f, 0x75, 0xc0, 0x52, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x75]
theorem mv3Fn_89__sz_c0 : mv3Fn_89__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c0 : mv3Fn_89__c0.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c0 : (mv3Fn_89__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b0 := by decide
def mv3Fn_89__c1 : Array Opcode := #[.opElse, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opNip, .opEndIf, .opSize, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opSmallInt 2, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opToAltStack, .opSha256, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop]
private def mv3Fn_89__b1 : List UInt8 := [0x67, 0x01, 0x24, 0x7f, 0x77, 0x68, 0x82, 0x00, 0xa0, 0x69, 0x00, 0x54, 0x79, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x7c, 0x02, 0x10, 0x02, 0x7f, 0x6b, 0xa8, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x01, 0x20, 0x7f, 0x75]
theorem mv3Fn_89__sz_c1 : mv3Fn_89__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c1 : mv3Fn_89__c1.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c1 : (mv3Fn_89__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b1 := by decide
def mv3Fn_89__c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x13]), .opRot, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00]), .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opSmallInt 5, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop]
private def mv3Fn_89__b2 : List UInt8 := [0x01, 0x13, 0x7b, 0x55, 0x79, 0x01, 0x4d, 0x8a, 0x51, 0x79, 0x01, 0x20, 0x7f, 0x77, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x4f, 0x6b, 0x09, 0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00, 0x55, 0x01, 0x4b, 0x8a, 0x55, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x60, 0x8a, 0x01, 0x4c, 0x8a, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d]
theorem mv3Fn_89__sz_c2 : mv3Fn_89__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c2 : mv3Fn_89__c2.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c2 : (mv3Fn_89__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b2 := by decide
def mv3Fn_89__c3 : Array Opcode := #[.opDrop, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opAdd, .opSwap, .opBegin]
private def mv3Fn_89__b3 : List UInt8 := [0x75, 0x00, 0x54, 0x79, 0x65, 0x82, 0x02, 0x10, 0x02, 0x94, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x75, 0x6c, 0x01, 0x18, 0x7f, 0x7c, 0x59, 0x8a, 0x01, 0x18, 0x8a, 0x93, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x59, 0x8a, 0x01, 0x18, 0x8a, 0x93, 0x7c, 0x65]
theorem mv3Fn_89__sz_c3 : mv3Fn_89__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c3 : mv3Fn_89__c3.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c3 : (mv3Fn_89__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b3 := by decide
def mv3Fn_89__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 15, .opRoll, .opSmallInt 15, .opRoll, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .opToAltStack, .opSmallInt 7, .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opToAltStack, .opSmallInt 14, .opPick, .opSize, .opNip, .opNot, .opUntil, .op2Drop, .op2Drop]
private def mv3Fn_89__b4 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x59, 0x8a, 0x01, 0x12, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x4f, 0x6b, 0x65, 0x5f, 0x7a, 0x5f, 0x7a, 0x01, 0x50, 0x8a, 0x6b, 0x57, 0x8a, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x6b, 0x5e, 0x79, 0x82, 0x77, 0x91, 0x66, 0x6d, 0x6d]
theorem mv3Fn_89__sz_c4 : mv3Fn_89__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c4 : mv3Fn_89__c4.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c4 : (mv3Fn_89__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b4 := by decide
def mv3Fn_89__c5 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opDrop, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00]), .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot, .opNumEqualVerify, .opNumEqualVerify, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opBegin]
private def mv3Fn_89__b5 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x75, 0x01, 0x34, 0x8a, 0x01, 0x51, 0x8a, 0x65, 0x6c, 0x01, 0x52, 0x8a, 0x6c, 0x6c, 0x6c, 0x56, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00, 0x01, 0x11, 0x8a, 0x01, 0x15, 0x8a, 0x53, 0x7a, 0x9d, 0x7b, 0x9d, 0x9d, 0x6c, 0x76, 0x00, 0x9f, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x65]
theorem mv3Fn_89__sz_c5 : mv3Fn_89__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c5 : mv3Fn_89__c5.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c5 : (mv3Fn_89__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b5 := by decide
def mv3Fn_89__c6 : Array Opcode := #[.opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def mv3Fn_89__b6 : List UInt8 := [0x75, 0x74, 0x91, 0x66, 0x51]
theorem mv3Fn_89__sz_c6 : mv3Fn_89__c6.size = 5 := rfl
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__val_c6 : mv3Fn_89__c6.all validOpEncoding = true := array_all_of_list_all (by decide)
set_option maxRecDepth 40000 in
private theorem mv3Fn_89__enc_c6 : (mv3Fn_89__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = mv3Fn_89__b6 := by decide
def mv3Fn_89__t0_0 : Array Opcode := mv3Fn_89__c0 ++ mv3Fn_89__c1
theorem mv3Fn_89__sz_t0_0 : mv3Fn_89__t0_0.size = 80 := by simp [mv3Fn_89__t0_0, mv3Fn_89__sz_c0, mv3Fn_89__sz_c1]
def mv3Fn_89__t0_1 : Array Opcode := mv3Fn_89__c2 ++ mv3Fn_89__c3
theorem mv3Fn_89__sz_t0_1 : mv3Fn_89__t0_1.size = 80 := by simp [mv3Fn_89__t0_1, mv3Fn_89__sz_c2, mv3Fn_89__sz_c3]
def mv3Fn_89__t0_2 : Array Opcode := mv3Fn_89__c4 ++ mv3Fn_89__c5
theorem mv3Fn_89__sz_t0_2 : mv3Fn_89__t0_2.size = 80 := by simp [mv3Fn_89__t0_2, mv3Fn_89__sz_c4, mv3Fn_89__sz_c5]
def mv3Fn_89__t1_0 : Array Opcode := mv3Fn_89__t0_0 ++ mv3Fn_89__t0_1
theorem mv3Fn_89__sz_t1_0 : mv3Fn_89__t1_0.size = 160 := by simp [mv3Fn_89__t1_0, mv3Fn_89__sz_t0_0, mv3Fn_89__sz_t0_1]
def mv3Fn_89__t1_1 : Array Opcode := mv3Fn_89__t0_2 ++ mv3Fn_89__c6
theorem mv3Fn_89__sz_t1_1 : mv3Fn_89__t1_1.size = 85 := by simp [mv3Fn_89__t1_1, mv3Fn_89__sz_t0_2, mv3Fn_89__sz_c6]
def mv3FnOps_89 : Array Opcode := mv3Fn_89__t1_0 ++ mv3Fn_89__t1_1
theorem mv3FnOps_89_size : mv3FnOps_89.size = 245 := by simp [mv3FnOps_89, mv3Fn_89__sz_t1_0, mv3Fn_89__sz_t1_1]
private theorem mv3Fn_89__toList_eq : mv3FnOps_89.toList = (mv3Fn_89__c0.toList ++ mv3Fn_89__c1.toList ++ mv3Fn_89__c2.toList ++ mv3Fn_89__c3.toList ++ mv3Fn_89__c4.toList ++ mv3Fn_89__c5.toList ++ mv3Fn_89__c6.toList) := by
  simp only [mv3FnOps_89, mv3Fn_89__t1_1, mv3Fn_89__t1_0, mv3Fn_89__t0_2, mv3Fn_89__t0_1, mv3Fn_89__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem mv3Fn_89__body_eq : mv3FnBody_89.data.toList = [mv3Fn_89__b0, mv3Fn_89__b1, mv3Fn_89__b2, mv3Fn_89__b3, mv3Fn_89__b4, mv3Fn_89__b5, mv3Fn_89__b6].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [mv3FnBody_89.data.toList] [] [mv3Fn_89__b0, mv3Fn_89__b1, mv3Fn_89__b2, mv3Fn_89__b3, mv3Fn_89__b4, mv3Fn_89__b5, mv3Fn_89__b6] (by decide)
  simpa using h
private theorem mv3Fn_89__val_all : mv3FnOps_89.toList.all validOpEncoding = true := by
  have hv0 : (mv3Fn_89__c0.toList ++ mv3Fn_89__c1.toList ++ mv3Fn_89__c2.toList ++ mv3Fn_89__c3.toList ++ mv3Fn_89__c4.toList ++ mv3Fn_89__c5.toList ++ mv3Fn_89__c6.toList).all validOpEncoding = true := by
    simp only [List.all_append, mv3_toList_all_of_array_all mv3Fn_89__val_c0, mv3_toList_all_of_array_all mv3Fn_89__val_c1, mv3_toList_all_of_array_all mv3Fn_89__val_c2, mv3_toList_all_of_array_all mv3Fn_89__val_c3, mv3_toList_all_of_array_all mv3Fn_89__val_c4, mv3_toList_all_of_array_all mv3Fn_89__val_c5, mv3_toList_all_of_array_all mv3Fn_89__val_c6, Bool.and_self]
  rw [mv3Fn_89__toList_eq]
  have hall := hv0
  simpa only [List.append_assoc] using hall
private theorem mv3Fn_89__enc_all : (mv3FnOps_89.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [mv3Fn_89__b0, mv3Fn_89__b1, mv3Fn_89__b2, mv3Fn_89__b3, mv3Fn_89__b4, mv3Fn_89__b5, mv3Fn_89__b6].flatten := by
  have he0 : ((mv3Fn_89__c0.toList ++ mv3Fn_89__c1.toList ++ mv3Fn_89__c2.toList ++ mv3Fn_89__c3.toList ++ mv3Fn_89__c4.toList ++ mv3Fn_89__c5.toList ++ mv3Fn_89__c6.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (mv3Fn_89__b0 ++ mv3Fn_89__b1 ++ mv3Fn_89__b2 ++ mv3Fn_89__b3 ++ mv3Fn_89__b4 ++ mv3Fn_89__b5 ++ mv3Fn_89__b6) := by
    simp only [List.map_append, List.flatten_append, mv3Fn_89__enc_c0, mv3Fn_89__enc_c1, mv3Fn_89__enc_c2, mv3Fn_89__enc_c3, mv3Fn_89__enc_c4, mv3Fn_89__enc_c5, mv3Fn_89__enc_c6]
  rw [mv3Fn_89__toList_eq]
  have hall := he0
  simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using hall
theorem decode_mv3FnBody_89 : decodeBytecode mv3FnBody_89 = some mv3FnOps_89 := by
  have hval : mv3FnOps_89.all validOpEncoding = true := mv3_array_all_of_toList_all mv3Fn_89__val_all
  have henc : mv3FnBody_89.data.toList = (mv3FnOps_89.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [mv3Fn_89__body_eq, mv3Fn_89__enc_all]
  exact decode_of_list_eq mv3FnBody_89 mv3FnOps_89 henc hval
end CashVM.MiniVmV3Decode
