import CashVM.HoareStep
import CashVM.WhirD13Cert
import CashVM.WhirM2Blake3Bytes

/-!
# CashVM.WhirM2Blake3Decode

Pure-kernel `decodeBytecode` proofs for ALL **132 / 132** `OP_DEFINE` functions
(`m2FnBody_0 .. m2FnBody_131`) of shipped `whir-m2-blake3/code/blob1.hex` —
**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Decode

set_option maxRecDepth 20000

open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes CashVM.WhirM2Blake3Bytes

theorem m2_toList_all_of_array_all {α : Type} {p : α → Bool} {a : Array α}
    (h : a.all p = true) : a.toList.all p = true := by
  rw [List.all_eq_true]; intro x hx
  have hm : x ∈ a := Array.mem_toList_iff.mp hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
  exact Array.all_eq_true.mp h i hi

private theorem decode_direct_small (body : ByteArray) (ops : Array Opcode)
    (h1 : body.data.toList = (ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (h2 : ops.all validOpEncoding = true) :
    decodeBytecode body = some ops :=
  decode_of_list_eq body ops h1 h2

def m2FnOps_0 : Array Opcode := #[.push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xfc, 0x10]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_0 : decodeBytecode m2FnBody_0 = some m2FnOps_0 :=
  decode_direct_small m2FnBody_0 m2FnOps_0 (by decide) (by decide)
theorem m2FnOps_0_size : m2FnOps_0.size = 8 := rfl
def m2FnOps_1 : Array Opcode := #[.opSplit, .opDrop, .opEqualVerify, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opToAltStack, .opDup, .opSmallInt 6, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_1 : decodeBytecode m2FnBody_1 = some m2FnOps_1 :=
  decode_direct_small m2FnBody_1 m2FnOps_1 (by decide) (by decide)
theorem m2FnOps_1_size : m2FnOps_1.size = 11 := rfl
def m2FnOps_2 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_2 : decodeBytecode m2FnBody_2 = some m2FnOps_2 :=
  decode_direct_small m2FnBody_2 m2FnOps_2 (by decide) (by decide)
theorem m2FnOps_2_size : m2FnOps_2.size = 6 := rfl
def m2FnOps_3 : Array Opcode := #[.opSwap, .opToAltStack, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_3 : decodeBytecode m2FnBody_3 = some m2FnOps_3 :=
  decode_direct_small m2FnBody_3 m2FnOps_3 (by decide) (by decide)
theorem m2FnOps_3_size : m2FnOps_3.size = 6 := rfl
def m2FnOps_4 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 2, .opSmallInt 2, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_4 : decodeBytecode m2FnBody_4 = some m2FnOps_4 :=
  decode_direct_small m2FnBody_4 m2FnOps_4 (by decide) (by decide)
theorem m2FnOps_4_size : m2FnOps_4.size = 9 := rfl
def m2FnOps_5 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_5 : decodeBytecode m2FnBody_5 = some m2FnOps_5 :=
  decode_direct_small m2FnBody_5 m2FnOps_5 (by decide) (by decide)
theorem m2FnOps_5_size : m2FnOps_5.size = 4 := rfl
def m2FnOps_6 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 9, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_6 : decodeBytecode m2FnBody_6 = some m2FnOps_6 :=
  decode_direct_small m2FnBody_6 m2FnOps_6 (by decide) (by decide)
theorem m2FnOps_6_size : m2FnOps_6.size = 4 := rfl
def m2FnOps_7 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_7 : decodeBytecode m2FnBody_7 = some m2FnOps_7 :=
  decode_direct_small m2FnBody_7 m2FnOps_7 (by decide) (by decide)
theorem m2FnOps_7_size : m2FnOps_7.size = 4 := rfl
def m2FnOps_8 : Array Opcode := #[.opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_8 : decodeBytecode m2FnBody_8 = some m2FnOps_8 :=
  decode_direct_small m2FnBody_8 m2FnOps_8 (by decide) (by decide)
theorem m2FnOps_8_size : m2FnOps_8.size = 4 := rfl
def m2FnOps_9 : Array Opcode := #[.opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .opToAltStack, .push .op0 ByteArray.empty, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_9 : decodeBytecode m2FnBody_9 = some m2FnOps_9 :=
  decode_direct_small m2FnBody_9 m2FnOps_9 (by decide) (by decide)
theorem m2FnOps_9_size : m2FnOps_9.size = 12 := rfl
def m2FnOps_10 : Array Opcode := #[.opSmallInt 4, .opInvoke, .opEqualVerify, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_10 : decodeBytecode m2FnBody_10 = some m2FnOps_10 :=
  decode_direct_small m2FnBody_10 m2FnOps_10 (by decide) (by decide)
theorem m2FnOps_10_size : m2FnOps_10.size = 7 := rfl
def m2FnOps_11 : Array Opcode := #[.opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opEqualVerify, .push .op0 ByteArray.empty, .opSmallInt 3, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_11 : decodeBytecode m2FnBody_11 = some m2FnOps_11 :=
  decode_direct_small m2FnBody_11 m2FnOps_11 (by decide) (by decide)
theorem m2FnOps_11_size : m2FnOps_11.size = 12 := rfl
def m2FnOps_12 : Array Opcode := #[.opDrop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opRot, .opToAltStack, .opSwap, .opToAltStack, .push .op0 ByteArray.empty, .opToAltStack, .opToAltStack, .opSmallInt 1, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_12 : decodeBytecode m2FnBody_12 = some m2FnOps_12 :=
  decode_direct_small m2FnBody_12 m2FnOps_12 (by decide) (by decide)
theorem m2FnOps_12_size : m2FnOps_12.size = 14 := rfl
def m2FnOps_13 : Array Opcode := #[.opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x6f]), .opInvoke, .op1Negate, .opToAltStack, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x69]), .opInvoke, .push .op0 ByteArray.empty, .opToAltStack, .opSmallInt 8, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_13 : decodeBytecode m2FnBody_13 = some m2FnOps_13 :=
  decode_direct_small m2FnBody_13 m2FnOps_13 (by decide) (by decide)
theorem m2FnOps_13_size : m2FnOps_13.size = 12 := rfl
def m2FnOps_14 : Array Opcode := #[.opDepth, .opSmallInt 4, .opNumEqualVerify, .opSmallInt 3, .opPick, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opNumEqualVerify, .opDup, .opSize, .opNip, .opInputIndex]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_14 : decodeBytecode m2FnBody_14 = some m2FnOps_14 :=
  decode_direct_small m2FnBody_14 m2FnOps_14 (by decide) (by decide)
theorem m2FnOps_14_size : m2FnOps_14.size = 13 := rfl
def m2FnOps_15 : Array Opcode := #[.op2Drop, .opDrop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_15 : decodeBytecode m2FnBody_15 = some m2FnOps_15 :=
  decode_direct_small m2FnBody_15 m2FnOps_15 (by decide) (by decide)
theorem m2FnOps_15_size : m2FnOps_15.size = 14 := rfl
def m2FnOps_16 : Array Opcode := #[.opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_16 : decodeBytecode m2FnBody_16 = some m2FnOps_16 :=
  decode_direct_small m2FnBody_16 m2FnOps_16 (by decide) (by decide)
theorem m2FnOps_16_size : m2FnOps_16.size = 5 := rfl
def m2FnOps_17 : Array Opcode := #[.opSplit, .opToAltStack, .opSha256, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_17 : decodeBytecode m2FnBody_17 = some m2FnOps_17 :=
  decode_direct_small m2FnBody_17 m2FnOps_17 (by decide) (by decide)
theorem m2FnOps_17_size : m2FnOps_17.size = 9 := rfl
def m2FnOps_18 : Array Opcode := #[.opSize, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opSmallInt 2, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_18 : decodeBytecode m2FnBody_18 = some m2FnOps_18 :=
  decode_direct_small m2FnBody_18 m2FnOps_18 (by decide) (by decide)
theorem m2FnOps_18_size : m2FnOps_18.size = 9 := rfl
def m2FnOps_19 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opFromAltStack, .opAdd, .opFromAltStack, .opSwap, .opFromAltStack, .opSize, .opNot]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_19 : decodeBytecode m2FnBody_19 = some m2FnOps_19 :=
  decode_direct_small m2FnBody_19 m2FnOps_19 (by decide) (by decide)
theorem m2FnOps_19_size : m2FnOps_19.size = 15 := rfl
def m2FnOps_20 : Array Opcode := #[.opPick, .opAdd, .opFromAltStack, .opFromAltStack, .opRot, .opAdd, .opToAltStack, .opToAltStack, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_20 : decodeBytecode m2FnBody_20 = some m2FnOps_20 :=
  decode_direct_small m2FnBody_20 m2FnOps_20 (by decide) (by decide)
theorem m2FnOps_20_size : m2FnOps_20.size = 15 := rfl
def m2FnOps_21 : Array Opcode := #[.opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_21 : decodeBytecode m2FnBody_21 = some m2FnOps_21 :=
  decode_direct_small m2FnBody_21 m2FnOps_21 (by decide) (by decide)
theorem m2FnOps_21_size : m2FnOps_21.size = 6 := rfl
def m2FnOps_22 : Array Opcode := #[.opSmallInt 13, .opInvoke, .opToAltStack, .opSmallInt 3, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opRot, .opRot, .opSmallInt 13, .opInvoke, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_22 : decodeBytecode m2FnBody_22 = some m2FnOps_22 :=
  decode_direct_small m2FnBody_22 m2FnOps_22 (by decide) (by decide)
theorem m2FnOps_22_size : m2FnOps_22.size = 14 := rfl
def m2FnOps_23 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opInvoke, .opToAltStack, .opSmallInt 8, .opInvoke, .opToAltStack, .opSmallInt 8, .opInvoke, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_23 : decodeBytecode m2FnBody_23 = some m2FnOps_23 :=
  decode_direct_small m2FnBody_23 m2FnOps_23 (by decide) (by decide)
theorem m2FnOps_23_size : m2FnOps_23.size = 14 := rfl
def m2FnOps_24 : Array Opcode := #[.opNumEqual, .opIf, .push (.direct 2) (ByteArray.mk #[0x00, 0x13]), .opElse, .push (.direct 2) (ByteArray.mk #[0x20, 0x15]), .opEndIf, .opDup, .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .opCat, .opBin2Num, .opSmallInt 2, .opLShiftNum]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_24 : decodeBytecode m2FnBody_24 = some m2FnOps_24 :=
  decode_direct_small m2FnBody_24 m2FnOps_24 (by decide) (by decide)
theorem m2FnOps_24_size : m2FnOps_24.size = 13 := rfl
def m2FnOps_25 : Array Opcode := #[.opSmallInt 4, .opInvoke, .opEqualVerify, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_25 : decodeBytecode m2FnBody_25 = some m2FnOps_25 :=
  decode_direct_small m2FnBody_25 m2FnOps_25 (by decide) (by decide)
theorem m2FnOps_25_size : m2FnOps_25.size = 17 := rfl
def m2FnOps_26 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_26 : decodeBytecode m2FnBody_26 = some m2FnOps_26 :=
  decode_direct_small m2FnBody_26 m2FnOps_26 (by decide) (by decide)
theorem m2FnOps_26_size : m2FnOps_26.size = 5 := rfl
def m2FnOps_27 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke, .opSmallInt 11, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 12, .opInvoke, .opRot, .opSmallInt 13, .opInvoke, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_27 : decodeBytecode m2FnBody_27 = some m2FnOps_27 :=
  decode_direct_small m2FnBody_27 m2FnOps_27 (by decide) (by decide)
theorem m2FnOps_27_size : m2FnOps_27.size = 15 := rfl
def m2FnOps_28 : Array Opcode := #[.push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x40]), .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x7d]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_28 : decodeBytecode m2FnBody_28 = some m2FnOps_28 :=
  decode_direct_small m2FnBody_28 m2FnOps_28 (by decide) (by decide)
theorem m2FnOps_28_size : m2FnOps_28.size = 7 := rfl
def m2FnOps_29 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_29 : decodeBytecode m2FnBody_29 = some m2FnOps_29 :=
  decode_direct_small m2FnBody_29 m2FnOps_29 (by decide) (by decide)
theorem m2FnOps_29_size : m2FnOps_29.size = 10 := rfl
def m2FnOps_30 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSwap, .opSmallInt 14, .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 5, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_30 : decodeBytecode m2FnBody_30 = some m2FnOps_30 :=
  decode_direct_small m2FnBody_30 m2FnOps_30 (by decide) (by decide)
theorem m2FnOps_30_size : m2FnOps_30.size = 11 := rfl
def m2FnOps_31 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_31 : decodeBytecode m2FnBody_31 = some m2FnOps_31 :=
  decode_direct_small m2FnBody_31 m2FnOps_31 (by decide) (by decide)
theorem m2FnOps_31_size : m2FnOps_31.size = 7 := rfl
def m2FnOps_32 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 7, .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_32 : decodeBytecode m2FnBody_32 = some m2FnOps_32 :=
  decode_direct_small m2FnBody_32 m2FnOps_32 (by decide) (by decide)
theorem m2FnOps_32_size : m2FnOps_32.size = 7 := rfl
def m2FnOps_33 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opToAltStack, .opBegin, .opDrop, .opDepth, .opSmallInt 1, .opNumEqual, .opUntil, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opFromAltStack, .opEqualVerify, .opSmallInt 1]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_33 : decodeBytecode m2FnBody_33 = some m2FnOps_33 :=
  decode_direct_small m2FnBody_33 m2FnOps_33 (by decide) (by decide)
theorem m2FnOps_33_size : m2FnOps_33.size = 20 := rfl
def m2FnOps_34 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_34 : decodeBytecode m2FnBody_34 = some m2FnOps_34 :=
  decode_direct_small m2FnBody_34 m2FnOps_34 (by decide) (by decide)
theorem m2FnOps_34_size : m2FnOps_34.size = 12 := rfl
def m2FnOps_35 : Array Opcode := #[.opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .opNip, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_35 : decodeBytecode m2FnBody_35 = some m2FnOps_35 :=
  decode_direct_small m2FnBody_35 m2FnOps_35 (by decide) (by decide)
theorem m2FnOps_35_size : m2FnOps_35.size = 6 := rfl
def m2FnOps_36 : Array Opcode := #[.opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_36 : decodeBytecode m2FnBody_36 = some m2FnOps_36 :=
  decode_direct_small m2FnBody_36 m2FnOps_36 (by decide) (by decide)
theorem m2FnOps_36_size : m2FnOps_36.size = 6 := rfl
def m2FnOps_37 : Array Opcode := #[.opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSplit, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_37 : decodeBytecode m2FnBody_37 = some m2FnOps_37 :=
  decode_direct_small m2FnBody_37 m2FnOps_37 (by decide) (by decide)
theorem m2FnOps_37_size : m2FnOps_37.size = 5 := rfl
def m2FnOps_38 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 9, .opInvoke, .opToAltStack, .opSmallInt 9, .opInvoke, .opToAltStack, .opSmallInt 9, .opInvoke, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opSmallInt 8]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_38 : decodeBytecode m2FnBody_38 = some m2FnOps_38 :=
  decode_direct_small m2FnBody_38 m2FnOps_38 (by decide) (by decide)
theorem m2FnOps_38_size : m2FnOps_38.size = 17 := rfl
def m2FnOps_39 : Array Opcode := #[.opSmallInt 1, .opSplit, .opSwap, .opSmallInt 8, .opInvoke, .opSmallInt 2, .opLShiftNum]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_39 : decodeBytecode m2FnBody_39 = some m2FnOps_39 :=
  decode_direct_small m2FnBody_39 m2FnOps_39 (by decide) (by decide)
theorem m2FnOps_39_size : m2FnOps_39.size = 7 := rfl
def m2FnOps_40 : Array Opcode := #[.opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_40 : decodeBytecode m2FnBody_40 = some m2FnOps_40 :=
  decode_direct_small m2FnBody_40 m2FnOps_40 (by decide) (by decide)
theorem m2FnOps_40_size : m2FnOps_40.size = 6 := rfl
def m2FnOps_41 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x7a]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 12, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 13, .opInvoke, .opToAltStack, .opDup, .opSize, .opNip, .opNot, .opSwap, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_41 : decodeBytecode m2FnBody_41 = some m2FnOps_41 :=
  decode_direct_small m2FnBody_41 m2FnOps_41 (by decide) (by decide)
theorem m2FnOps_41_size : m2FnOps_41.size = 22 := rfl
def m2FnOps_42 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opRot, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x74]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_42 : decodeBytecode m2FnBody_42 = some m2FnOps_42 :=
  decode_direct_small m2FnBody_42 m2FnOps_42 (by decide) (by decide)
theorem m2FnOps_42_size : m2FnOps_42.size = 8 := rfl
def m2FnOps_43 : Array Opcode := #[.opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x73]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_43 : decodeBytecode m2FnBody_43 = some m2FnOps_43 :=
  decode_direct_small m2FnBody_43 m2FnOps_43 (by decide) (by decide)
theorem m2FnOps_43_size : m2FnOps_43.size = 11 := rfl
def m2FnOps_44 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_44 : decodeBytecode m2FnBody_44 = some m2FnOps_44 :=
  decode_direct_small m2FnBody_44 m2FnOps_44 (by decide) (by decide)
theorem m2FnOps_44_size : m2FnOps_44.size = 4 := rfl
def m2FnOps_45 : Array Opcode := #[.opOver, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_45 : decodeBytecode m2FnBody_45 = some m2FnOps_45 :=
  decode_direct_small m2FnBody_45 m2FnOps_45 (by decide) (by decide)
theorem m2FnOps_45_size : m2FnOps_45.size = 3 := rfl
def m2FnOps_46 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_46 : decodeBytecode m2FnBody_46 = some m2FnOps_46 :=
  decode_direct_small m2FnBody_46 m2FnOps_46 (by decide) (by decide)
theorem m2FnOps_46_size : m2FnOps_46.size = 10 := rfl
def m2FnOps_47 : Array Opcode := #[.op2Dup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opDup, .opAdd, .opSwap, .opSub, .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opDup, .opAdd, .opAdd, .op1Add]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_47 : decodeBytecode m2FnBody_47 = some m2FnOps_47 :=
  decode_direct_small m2FnBody_47 m2FnOps_47 (by decide) (by decide)
theorem m2FnOps_47_size : m2FnOps_47.size = 15 := rfl
def m2FnOps_48 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_48 : decodeBytecode m2FnBody_48 = some m2FnOps_48 :=
  decode_direct_small m2FnBody_48 m2FnOps_48 (by decide) (by decide)
theorem m2FnOps_48_size : m2FnOps_48.size = 3 := rfl
def m2FnOps_49 : Array Opcode := #[.opSmallInt 4, .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x40]), .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x70]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_49 : decodeBytecode m2FnBody_49 = some m2FnOps_49 :=
  decode_direct_small m2FnBody_49 m2FnOps_49 (by decide) (by decide)
theorem m2FnOps_49_size : m2FnOps_49.size = 22 := rfl
def m2FnOps_50 : Array Opcode := #[.opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_50 : decodeBytecode m2FnBody_50 = some m2FnOps_50 :=
  decode_direct_small m2FnBody_50 m2FnOps_50 (by decide) (by decide)
theorem m2FnOps_50_size : m2FnOps_50.size = 16 := rfl
def m2FnOps_51 : Array Opcode := #[.opSmallInt 4, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 11, .opInvoke, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .opDup, .opIf, .opBegin, .opToAltStack, .opOver, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opNot, .opUntil, .opEndIf, .opDrop, .op2Dup, .opToAltStack, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_51 : decodeBytecode m2FnBody_51 = some m2FnOps_51 :=
  decode_direct_small m2FnBody_51 m2FnOps_51 (by decide) (by decide)
theorem m2FnOps_51_size : m2FnOps_51.size = 28 := rfl
def m2FnOps_52 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 3, .opPick, .opSmallInt 1, .opSmallInt 2, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 4]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_52 : decodeBytecode m2FnBody_52 = some m2FnOps_52 :=
  decode_direct_small m2FnBody_52 m2FnOps_52 (by decide) (by decide)
theorem m2FnOps_52_size : m2FnOps_52.size = 28 := rfl
def m2FnOps_53 : Array Opcode := #[.opSmallInt 4, .opInvoke, .opEqualVerify, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opOver, .opSmallInt 14, .opInvoke, .opFromAltStack, .opSmallInt 8, .opSplit, .opToAltStack, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opFromAltStack, .opSwap, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSplit]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_53 : decodeBytecode m2FnBody_53 = some m2FnOps_53 :=
  decode_direct_small m2FnBody_53 m2FnOps_53 (by decide) (by decide)
theorem m2FnOps_53_size : m2FnOps_53.size = 23 := rfl
def m2FnOps_54 : Array Opcode := #[.opSmallInt 1, .opInvoke, .opSmallInt 7, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_54 : decodeBytecode m2FnBody_54 = some m2FnOps_54 :=
  decode_direct_small m2FnBody_54 m2FnOps_54 (by decide) (by decide)
theorem m2FnOps_54_size : m2FnOps_54.size = 4 := rfl
def m2FnOps_55 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_55 : decodeBytecode m2FnBody_55 = some m2FnOps_55 :=
  decode_direct_small m2FnBody_55 m2FnOps_55 (by decide) (by decide)
theorem m2FnOps_55_size : m2FnOps_55.size = 13 := rfl
def m2FnOps_56 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opToAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_56 : decodeBytecode m2FnBody_56 = some m2FnOps_56 :=
  decode_direct_small m2FnBody_56 m2FnOps_56 (by decide) (by decide)
theorem m2FnOps_56_size : m2FnOps_56.size = 3 := rfl
def m2FnOps_57 : Array Opcode := #[.opSmallInt 10, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 5, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_57 : decodeBytecode m2FnBody_57 = some m2FnOps_57 :=
  decode_direct_small m2FnBody_57 m2FnOps_57 (by decide) (by decide)
theorem m2FnOps_57_size : m2FnOps_57.size = 10 := rfl
def m2FnOps_58 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_58 : decodeBytecode m2FnBody_58 = some m2FnOps_58 :=
  decode_direct_small m2FnBody_58 m2FnOps_58 (by decide) (by decide)
theorem m2FnOps_58_size : m2FnOps_58.size = 3 := rfl
def m2FnOps_59 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_59 : decodeBytecode m2FnBody_59 = some m2FnOps_59 :=
  decode_direct_small m2FnBody_59 m2FnOps_59 (by decide) (by decide)
theorem m2FnOps_59_size : m2FnOps_59.size = 3 := rfl
def m2FnOps_60 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_60 : decodeBytecode m2FnBody_60 = some m2FnOps_60 :=
  decode_direct_small m2FnBody_60 m2FnOps_60 (by decide) (by decide)
theorem m2FnOps_60_size : m2FnOps_60.size = 5 := rfl
def m2FnOps_61 : Array Opcode := #[.opDup, .opSmallInt 9, .opNum2Bin, .opRot, .opSwap, .opCat, .opSwap, .opSmallInt 2, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_61 : decodeBytecode m2FnBody_61 = some m2FnOps_61 :=
  decode_direct_small m2FnBody_61 m2FnOps_61 (by decide) (by decide)
theorem m2FnOps_61_size : m2FnOps_61.size = 12 := rfl
def m2FnOps_62 : Array Opcode := #[.opToAltStack, .opNumEqualVerify, .opSwap, .opDup, .opSize, .opNip, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 8, .opInvoke, .opSmallInt 5, .opLShiftNum, .opDup, .opFromAltStack, .opLessThanOrEqual, .opVerify, .opSplit, .opDup, .opSize, .opNip, .opDup, .opIf, .push .op0 ByteArray.empty, .opSwap, .opNum2Bin, .opEqualVerify, .opElse, .op2Drop, .opEndIf, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opDup, .push (.direct 2) (ByteArray.mk #[0xd8, 0x05]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00])]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_62 : decodeBytecode m2FnBody_62 = some m2FnOps_62 :=
  decode_direct_small m2FnBody_62 m2FnOps_62 (by decide) (by decide)
theorem m2FnOps_62_size : m2FnOps_62.size = 39 := rfl
def m2FnOps_63 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_63 : decodeBytecode m2FnBody_63 = some m2FnOps_63 :=
  decode_direct_small m2FnBody_63 m2FnOps_63 (by decide) (by decide)
theorem m2FnOps_63_size : m2FnOps_63.size = 5 := rfl
def m2FnOps_64 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSwap, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opRot, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSwap]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_64 : decodeBytecode m2FnBody_64 = some m2FnOps_64 :=
  decode_direct_small m2FnBody_64 m2FnOps_64 (by decide) (by decide)
theorem m2FnOps_64_size : m2FnOps_64.size = 13 := rfl
def m2FnOps_65 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_65 : decodeBytecode m2FnBody_65 = some m2FnOps_65 :=
  decode_direct_small m2FnBody_65 m2FnOps_65 (by decide) (by decide)
theorem m2FnOps_65_size : m2FnOps_65.size = 4 := rfl
def m2FnOps_66 : Array Opcode := #[.opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_66 : decodeBytecode m2FnBody_66 = some m2FnOps_66 :=
  decode_direct_small m2FnBody_66 m2FnOps_66 (by decide) (by decide)
theorem m2FnOps_66_size : m2FnOps_66.size = 16 := rfl
def m2FnOps_67 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_67 : decodeBytecode m2FnBody_67 = some m2FnOps_67 :=
  decode_direct_small m2FnBody_67 m2FnOps_67 (by decide) (by decide)
theorem m2FnOps_67_size : m2FnOps_67.size = 6 := rfl
def m2FnOps_68 : Array Opcode := #[.opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_68 : decodeBytecode m2FnBody_68 = some m2FnOps_68 :=
  decode_direct_small m2FnBody_68 m2FnOps_68 (by decide) (by decide)
theorem m2FnOps_68_size : m2FnOps_68.size = 10 := rfl
def m2FnOps_69 : Array Opcode := #[.opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_69 : decodeBytecode m2FnBody_69 = some m2FnOps_69 :=
  decode_direct_small m2FnBody_69 m2FnOps_69 (by decide) (by decide)
theorem m2FnOps_69_size : m2FnOps_69.size = 3 := rfl
def m2FnOps_70 : Array Opcode := #[.push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x54, 0x1e]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4d]), .opEqualVerify, .opSmallInt 2, .opSplit, .opSwap, .opSmallInt 8, .opInvoke, .opOver, .opSize, .opNip, .opNumEqualVerify]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_70 : decodeBytecode m2FnBody_70 = some m2FnOps_70 :=
  decode_direct_small m2FnBody_70 m2FnOps_70 (by decide) (by decide)
theorem m2FnOps_70_size : m2FnOps_70.size = 19 := rfl
def m2FnOps_71 : Array Opcode := #[.opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_71 : decodeBytecode m2FnBody_71 = some m2FnOps_71 :=
  decode_direct_small m2FnBody_71 m2FnOps_71 (by decide) (by decide)
theorem m2FnOps_71_size : m2FnOps_71.size = 6 := rfl
def m2FnOps_72 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .opCat, .opBin2Num]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_72 : decodeBytecode m2FnBody_72 = some m2FnOps_72 :=
  decode_direct_small m2FnBody_72 m2FnOps_72 (by decide) (by decide)
theorem m2FnOps_72_size : m2FnOps_72.size = 11 := rfl
def m2FnOps_73 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opFromAltStack, .opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_73 : decodeBytecode m2FnBody_73 = some m2FnOps_73 :=
  decode_direct_small m2FnBody_73 m2FnOps_73 (by decide) (by decide)
theorem m2FnOps_73_size : m2FnOps_73.size = 27 := rfl
def m2FnOps_74 : Array Opcode := #[.opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_74 : decodeBytecode m2FnBody_74 = some m2FnOps_74 :=
  decode_direct_small m2FnBody_74 m2FnOps_74 (by decide) (by decide)
theorem m2FnOps_74_size : m2FnOps_74.size = 34 := rfl
def m2FnOps_75 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_75 : decodeBytecode m2FnBody_75 = some m2FnOps_75 :=
  decode_direct_small m2FnBody_75 m2FnOps_75 (by decide) (by decide)
theorem m2FnOps_75_size : m2FnOps_75.size = 20 := rfl
def m2FnOps_76 : Array Opcode := #[.opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opRot, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_76 : decodeBytecode m2FnBody_76 = some m2FnOps_76 :=
  decode_direct_small m2FnBody_76 m2FnOps_76 (by decide) (by decide)
theorem m2FnOps_76_size : m2FnOps_76.size = 16 := rfl
def m2FnOps_77 : Array Opcode := #[.opSmallInt 3, .opRoll, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opRot, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_77 : decodeBytecode m2FnBody_77 = some m2FnOps_77 :=
  decode_direct_small m2FnBody_77 m2FnOps_77 (by decide) (by decide)
theorem m2FnOps_77_size : m2FnOps_77.size = 24 := rfl
def m2FnOps_78 : Array Opcode := #[.opTuck, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opTuck, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_78 : decodeBytecode m2FnBody_78 = some m2FnOps_78 :=
  decode_direct_small m2FnBody_78 m2FnOps_78 (by decide) (by decide)
theorem m2FnOps_78_size : m2FnOps_78.size = 15 := rfl
def m2FnOps_79 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_79 : decodeBytecode m2FnBody_79 = some m2FnOps_79 :=
  decode_direct_small m2FnBody_79 m2FnOps_79 (by decide) (by decide)
theorem m2FnOps_79_size : m2FnOps_79.size = 7 := rfl
def m2FnOps_80 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_80 : decodeBytecode m2FnBody_80 = some m2FnOps_80 :=
  decode_direct_small m2FnBody_80 m2FnOps_80 (by decide) (by decide)
theorem m2FnOps_80_size : m2FnOps_80.size = 24 := rfl
def m2FnOps_81 : Array Opcode := #[.opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opCat, .opCat]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_81 : decodeBytecode m2FnBody_81 = some m2FnOps_81 :=
  decode_direct_small m2FnBody_81 m2FnOps_81 (by decide) (by decide)
theorem m2FnOps_81_size : m2FnOps_81.size = 20 := rfl
def m2FnOps_82 : Array Opcode := #[.opToAltStack, .opBegin, .opSmallInt 1, .opSmallInt 9, .opNum2Bin, .opOver, .opSmallInt 3, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opRot, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_82 : decodeBytecode m2FnBody_82 = some m2FnOps_82 :=
  decode_direct_small m2FnBody_82 m2FnOps_82 (by decide) (by decide)
theorem m2FnOps_82_size : m2FnOps_82.size = 38 := rfl
def m2Fn_83__c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x14]), .opRShiftNum, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 2, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opOver, .opSmallInt 16, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 12, .opRShiftNum]
private def m2Fn_83__b0 : List UInt8 := [0x76, 0x01, 0x14, 0x8e, 0x76, 0x53, 0x8d, 0x93, 0x52, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x78, 0x60, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x54, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x5c, 0x8e]
theorem m2Fn_83__sz_c0 : m2Fn_83__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_83__enc_c0 : m2Fn_83__b0 = (m2Fn_83__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_83__val_c0 : m2Fn_83__c0.all validOpEncoding = true := by decide
def m2Fn_83__c1 : Array Opcode := #[.opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 5, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 8, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 6, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver]
private def m2Fn_83__b1 : List UInt8 := [0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x55, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x58, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x56, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78]
theorem m2Fn_83__sz_c1 : m2Fn_83__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_83__enc_c1 : m2Fn_83__b1 = (m2Fn_83__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_83__val_c1 : m2Fn_83__c1.all validOpEncoding = true := by decide
def m2Fn_83__c2 : Array Opcode := #[.opSmallInt 4, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 7, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 7, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
private def m2Fn_83__b2 : List UInt8 := [0x54, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x57, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x57, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97]
theorem m2Fn_83__sz_c2 : m2Fn_83__c2.size = 39 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_83__enc_c2 : m2Fn_83__b2 = (m2Fn_83__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_83__val_c2 : m2Fn_83__c2.all validOpEncoding = true := by decide
def m2Fn_83__t0_0 : Array Opcode := m2Fn_83__c0 ++ m2Fn_83__c1
theorem m2Fn_83__sz_t0_0 : m2Fn_83__t0_0.size = 80 := by simp [m2Fn_83__t0_0, m2Fn_83__sz_c0, m2Fn_83__sz_c1]
def m2Fn_83_Ops : Array Opcode := m2Fn_83__t0_0 ++ m2Fn_83__c2
theorem m2Fn_83_Ops_size : m2Fn_83_Ops.size = 119 := by simp [m2Fn_83_Ops, m2Fn_83__sz_t0_0, m2Fn_83__sz_c2]
private theorem m2Fn_83__toList_eq : m2Fn_83_Ops.toList = (m2Fn_83__c0.toList ++ m2Fn_83__c1.toList ++ m2Fn_83__c2.toList) := by
  simp only [m2Fn_83_Ops, m2Fn_83__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_83__body_eq : m2FnBody_83.data.toList = [m2Fn_83__b0, m2Fn_83__b1, m2Fn_83__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_83.data.toList] [] [m2Fn_83__b0, m2Fn_83__b1, m2Fn_83__b2] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_83_Body : decodeBytecode m2FnBody_83 = some m2Fn_83_Ops := by
  have hval : m2Fn_83_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_83_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_83__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_83__val_c0, m2_toList_all_of_array_all m2Fn_83__val_c1, m2_toList_all_of_array_all m2Fn_83__val_c2, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_83_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_83.data.toList = (m2Fn_83_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_83__body_eq, m2Fn_83__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_83__enc_c0, m2Fn_83__enc_c1, m2Fn_83__enc_c2]
  exact decode_of_list_eq m2FnBody_83 m2Fn_83_Ops henc hval
theorem m2Fn_83__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_83_Ops[0 + i]'(by rw [m2Fn_83_Ops_size]; omega) = m2Fn_83__c0[i]'hi := by
  unfold m2Fn_83_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_83__sz_t0_0]; omega)]
  unfold m2Fn_83__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_83__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_83__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_83_Ops[40 + i]'(by rw [m2Fn_83_Ops_size]; omega) = m2Fn_83__c1[i]'hi := by
  unfold m2Fn_83_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_83__sz_t0_0]; omega)]
  unfold m2Fn_83__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_83__sz_c0]; omega)]
  simp only [m2Fn_83__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_83__op_c2 (i : Nat) (hi : i < 39) :
    m2Fn_83_Ops[80 + i]'(by rw [m2Fn_83_Ops_size]; omega) = m2Fn_83__c2[i]'hi := by
  unfold m2Fn_83_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_83__sz_t0_0]; omega)]
  simp only [m2Fn_83__sz_t0_0, show 80 + i - 80 = i by omega]
abbrev m2FnOps_83 := m2Fn_83_Ops
abbrev m2FnOps_83_size := m2Fn_83_Ops_size
abbrev decode_m2FnBody_83 := decode_m2Fn_83_Body
def m2FnOps_84 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSha256]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_84 : decodeBytecode m2FnBody_84 = some m2FnOps_84 :=
  decode_direct_small m2FnBody_84 m2FnOps_84 (by decide) (by decide)
theorem m2FnOps_84_size : m2FnOps_84.size = 6 := rfl
def m2FnOps_85 : Array Opcode := #[.opBegin, .opSmallInt 1, .opCat, .opSha256, .opDup, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opFromAltStack, .opFromAltStack, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opDup, .opNot, .opIf, .op2Drop, .op2Drop, .push .op0 ByteArray.empty, .opEndIf, .opUntil]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_85 : decodeBytecode m2FnBody_85 = some m2FnOps_85 :=
  decode_direct_small m2FnBody_85 m2FnOps_85 (by decide) (by decide)
theorem m2FnOps_85_size : m2FnOps_85.size = 40 := rfl
def m2FnOps_86 : Array Opcode := #[.opRot, .opSmallInt 3, .opCat, .opRot, .opCat, .opSha256, .opDup, .opSmallInt 4, .opSplit, .opDrop, .opSmallInt 8, .opInvoke, .opRot, .opLessThan, .opVerify]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_86 : decodeBytecode m2FnBody_86 = some m2FnOps_86 :=
  decode_direct_small m2FnBody_86 m2FnOps_86 (by decide) (by decide)
theorem m2FnOps_86_size : m2FnOps_86.size = 15 := rfl
def m2Fn_87__c0 : Array Opcode := #[.op1Negate, .opToAltStack, .push .op0 ByteArray.empty, .opSwap, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opGreaterThan, .opIf, .opSize, .opSmallInt 6, .opRShiftNum, .opSmallInt 5, .opLShiftNum, .opSplit, .opElse, .opSize, .opIf, .opToAltStack, .opElse, .opDrop, .opEndIf, .opEndIf, .opSize, .opNot, .opUntil, .opDrop, .opOver, .op1Add, .opRot, .opRot, .push .op0 ByteArray.empty, .opBegin, .opSwap, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opSize, .opIf, .opDup, .opSmallInt 4]
private def m2Fn_87__b0 : List UInt8 := [0x4f, 0x6b, 0x00, 0x7c, 0x65, 0x82, 0x02, 0x80, 0x01, 0xa0, 0x63, 0x82, 0x56, 0x8e, 0x55, 0x8d, 0x7f, 0x67, 0x82, 0x63, 0x6b, 0x67, 0x75, 0x68, 0x68, 0x82, 0x91, 0x66, 0x75, 0x78, 0x8b, 0x7b, 0x7b, 0x00, 0x65, 0x7c, 0x01, 0x24, 0x7f, 0x82, 0x63, 0x76, 0x54]
theorem m2Fn_87__sz_c0 : m2Fn_87__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c0 : m2Fn_87__b0 = (m2Fn_87__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c0 : m2Fn_87__c0.all validOpEncoding = true := by decide
def m2Fn_87__c1 : Array Opcode := #[.opSplit, .opDrop, .opRot, .opSmallInt 4, .opSplit, .opSwap, .opDup, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .opSmallInt 3, .opRoll, .opXor, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSwap, .opDup, .opSmallInt 16, .opRShiftNum, .opIf, .opSmallInt 16, .opRShiftNum, .opSwap, .opSmallInt 16, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 8, .opRShiftNum, .opIf, .opSmallInt 8, .opRShiftNum]
private def m2Fn_87__b1 : List UInt8 := [0x7f, 0x75, 0x7b, 0x54, 0x7f, 0x7c, 0x76, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x53, 0x7a, 0x86, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x00, 0xa0, 0x69, 0x00, 0x7c, 0x76, 0x60, 0x8e, 0x63, 0x60, 0x8e, 0x7c, 0x60, 0x93, 0x7c, 0x68, 0x76, 0x58, 0x8e, 0x63, 0x58, 0x8e]
theorem m2Fn_87__sz_c1 : m2Fn_87__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c1 : m2Fn_87__b1 = (m2Fn_87__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c1 : m2Fn_87__c1.all validOpEncoding = true := by decide
def m2Fn_87__c2 : Array Opcode := #[.opSwap, .opSmallInt 8, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 4, .opRShiftNum, .opIf, .opSmallInt 4, .opRShiftNum, .opSwap, .opSmallInt 4, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 2, .opRShiftNum, .opIf, .opSmallInt 2, .opRShiftNum, .opSwap, .opSmallInt 2, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 1, .opRShiftNum, .opIf, .opSwap, .op1Add, .opSwap, .opEndIf, .opDrop, .opElse, .opSwap, .opSmallInt 4, .opSplit]
private def m2Fn_87__b2 : List UInt8 := [0x7c, 0x58, 0x93, 0x7c, 0x68, 0x76, 0x54, 0x8e, 0x63, 0x54, 0x8e, 0x7c, 0x54, 0x93, 0x7c, 0x68, 0x76, 0x52, 0x8e, 0x63, 0x52, 0x8e, 0x7c, 0x52, 0x93, 0x7c, 0x68, 0x76, 0x51, 0x8e, 0x63, 0x7c, 0x8b, 0x7c, 0x68, 0x75, 0x67, 0x7c, 0x54, 0x7f]
theorem m2Fn_87__sz_c2 : m2Fn_87__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c2 : m2Fn_87__b2 = (m2Fn_87__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c2 : m2Fn_87__c2.all validOpEncoding = true := by decide
def m2Fn_87__c3 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 4, .opPick, .opEndIf, .push .op0 ByteArray.empty, .opRot, .opSmallInt 5, .opRoll, .opBegin, .opSize, .opSmallInt 4, .opPick, .opSmallInt 5, .opLShiftNum, .opLessThan, .opIf, .opFromAltStack, .opSize, .opSmallInt 1, .opGreaterThan, .opIf, .opCat, .push .op0 ByteArray.empty, .opElse, .opToAltStack, .opSmallInt 1, .opEndIf, .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opSmallInt 4, .opRoll, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick]
private def m2Fn_87__b3 : List UInt8 := [0x7c, 0x01, 0x00, 0x7e, 0x81, 0x54, 0x79, 0x68, 0x00, 0x7b, 0x55, 0x7a, 0x65, 0x82, 0x54, 0x79, 0x55, 0x8d, 0x9f, 0x63, 0x6c, 0x82, 0x51, 0xa0, 0x63, 0x7e, 0x00, 0x67, 0x6b, 0x51, 0x68, 0x67, 0x51, 0x68, 0x66, 0x54, 0x7a, 0x54, 0x79, 0x54, 0x79]
theorem m2Fn_87__sz_c3 : m2Fn_87__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c3 : m2Fn_87__b3 = (m2Fn_87__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c3 : m2Fn_87__c3.all validOpEncoding = true := by decide
def m2Fn_87__c4 : Array Opcode := #[.opGreaterThan, .opIf, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 8, .opPick, .opMin, .opSmallInt 4, .opPick, .opSub, .opDup, .opIf, .opDup, .opSmallInt 5, .opRoll, .opAdd, .opSwap, .opDup, .opSmallInt 5, .opPick, .opSwap, .opRShiftNum, .opSwap, .opSmallInt 1, .opSwap, .opLShiftNum, .opDup, .opSmallInt 6, .opRoll, .opSwap, .opMod, .opAdd, .opSmallInt 3, .opRoll, .opSwap, .opSmallInt 4, .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20])]
private def m2Fn_87__b4 : List UInt8 := [0xa0, 0x63, 0x65, 0x54, 0x79, 0x58, 0x79, 0xa3, 0x54, 0x79, 0x94, 0x76, 0x63, 0x76, 0x55, 0x7a, 0x93, 0x7c, 0x76, 0x55, 0x79, 0x7c, 0x8e, 0x7c, 0x51, 0x7c, 0x8d, 0x76, 0x56, 0x7a, 0x7c, 0x97, 0x93, 0x53, 0x7a, 0x7c, 0x54, 0x7a, 0x65, 0x01, 0x20]
theorem m2Fn_87__sz_c4 : m2Fn_87__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c4 : m2Fn_87__b4 = (m2Fn_87__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c4 : m2Fn_87__c4.all validOpEncoding = true := by decide
def m2Fn_87__c5 : Array Opcode := #[.opSplit, .opSmallInt 3, .opRoll, .opRot, .opSmallInt 3, .opPick, .opSmallInt 2, .opMod, .opIf, .opSwap, .opEndIf, .opCat, .opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opRot, .opOver, .op1Sub, .opNot, .opUntil, .opSwap, .opDrop, .opSwap, .opElse, .opDrop, .opEndIf, .opSmallInt 3, .opPick, .opSmallInt 8, .opPick, .opNumEqual, .opIf, .opSmallInt 7, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opSwap, .opCat]
private def m2Fn_87__b5 : List UInt8 := [0x7f, 0x53, 0x7a, 0x7b, 0x53, 0x79, 0x52, 0x97, 0x63, 0x7c, 0x68, 0x7e, 0xa8, 0x7b, 0x51, 0x8e, 0x7b, 0x78, 0x8c, 0x91, 0x66, 0x7c, 0x75, 0x7c, 0x67, 0x75, 0x68, 0x53, 0x79, 0x58, 0x79, 0x9c, 0x63, 0x57, 0x7a, 0x75, 0x57, 0x7a, 0x7c, 0x7e]
theorem m2Fn_87__sz_c5 : m2Fn_87__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c5 : m2Fn_87__b5 = (m2Fn_87__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c5 : m2Fn_87__c5.all validOpEncoding = true := by decide
def m2Fn_87__c6 : Array Opcode := #[.opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opSmallInt 3, .opRoll, .op1Add, .opSwap, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opEndIf, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opNumEqual, .opUntil, .opEndIf, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 3, .opPick, .opSize, .opNip, .opIf, .opRot, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .push .op0 ByteArray.empty, .opElse]
private def m2Fn_87__b6 : List UInt8 := [0xa8, 0x7b, 0x51, 0x8e, 0x53, 0x7a, 0x8b, 0x7c, 0x53, 0x7a, 0x53, 0x7a, 0x68, 0x54, 0x79, 0x54, 0x79, 0x9c, 0x66, 0x68, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x53, 0x79, 0x82, 0x77, 0x63, 0x7b, 0x54, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x00, 0x67]
theorem m2Fn_87__sz_c6 : m2Fn_87__c6.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c6 : m2Fn_87__b6 = (m2Fn_87__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c6 : m2Fn_87__c6.all validOpEncoding = true := by decide
def m2Fn_87__c7 : Array Opcode := #[.opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .op1Add, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opSmallInt 1, .opEndIf, .opUntil, .opSwap, .opSize, .opNip, .opNot, .opVerify, .opFromAltStack, .op1Negate, .opNumEqualVerify, .opEqualVerify]
private def m2Fn_87__b7 : List UInt8 := [0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x52, 0x7a, 0x8b, 0x53, 0x7a, 0x9d, 0x51, 0x68, 0x66, 0x7c, 0x82, 0x77, 0x91, 0x69, 0x6c, 0x4f, 0x9d, 0x88]
theorem m2Fn_87__sz_c7 : m2Fn_87__c7.size = 24 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_87__enc_c7 : m2Fn_87__b7 = (m2Fn_87__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_87__val_c7 : m2Fn_87__c7.all validOpEncoding = true := by decide
def m2Fn_87__t0_0 : Array Opcode := m2Fn_87__c0 ++ m2Fn_87__c1
theorem m2Fn_87__sz_t0_0 : m2Fn_87__t0_0.size = 80 := by simp [m2Fn_87__t0_0, m2Fn_87__sz_c0, m2Fn_87__sz_c1]
def m2Fn_87__t0_1 : Array Opcode := m2Fn_87__c2 ++ m2Fn_87__c3
theorem m2Fn_87__sz_t0_1 : m2Fn_87__t0_1.size = 80 := by simp [m2Fn_87__t0_1, m2Fn_87__sz_c2, m2Fn_87__sz_c3]
def m2Fn_87__t0_2 : Array Opcode := m2Fn_87__c4 ++ m2Fn_87__c5
theorem m2Fn_87__sz_t0_2 : m2Fn_87__t0_2.size = 80 := by simp [m2Fn_87__t0_2, m2Fn_87__sz_c4, m2Fn_87__sz_c5]
def m2Fn_87__t0_3 : Array Opcode := m2Fn_87__c6 ++ m2Fn_87__c7
theorem m2Fn_87__sz_t0_3 : m2Fn_87__t0_3.size = 64 := by simp [m2Fn_87__t0_3, m2Fn_87__sz_c6, m2Fn_87__sz_c7]
def m2Fn_87__t1_0 : Array Opcode := m2Fn_87__t0_0 ++ m2Fn_87__t0_1
theorem m2Fn_87__sz_t1_0 : m2Fn_87__t1_0.size = 160 := by simp [m2Fn_87__t1_0, m2Fn_87__sz_t0_0, m2Fn_87__sz_t0_1]
def m2Fn_87__t1_1 : Array Opcode := m2Fn_87__t0_2 ++ m2Fn_87__t0_3
theorem m2Fn_87__sz_t1_1 : m2Fn_87__t1_1.size = 144 := by simp [m2Fn_87__t1_1, m2Fn_87__sz_t0_2, m2Fn_87__sz_t0_3]
def m2Fn_87_Ops : Array Opcode := m2Fn_87__t1_0 ++ m2Fn_87__t1_1
theorem m2Fn_87_Ops_size : m2Fn_87_Ops.size = 304 := by simp [m2Fn_87_Ops, m2Fn_87__sz_t1_0, m2Fn_87__sz_t1_1]
private theorem m2Fn_87__toList_eq : m2Fn_87_Ops.toList = (m2Fn_87__c0.toList ++ m2Fn_87__c1.toList ++ m2Fn_87__c2.toList ++ m2Fn_87__c3.toList ++ m2Fn_87__c4.toList ++ m2Fn_87__c5.toList ++ m2Fn_87__c6.toList ++ m2Fn_87__c7.toList) := by
  simp only [m2Fn_87_Ops, m2Fn_87__t1_1, m2Fn_87__t1_0, m2Fn_87__t0_3, m2Fn_87__t0_2, m2Fn_87__t0_1, m2Fn_87__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_87__body_eq : m2FnBody_87.data.toList = [m2Fn_87__b0, m2Fn_87__b1, m2Fn_87__b2, m2Fn_87__b3, m2Fn_87__b4, m2Fn_87__b5, m2Fn_87__b6, m2Fn_87__b7].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_87.data.toList] [] [m2Fn_87__b0, m2Fn_87__b1, m2Fn_87__b2, m2Fn_87__b3, m2Fn_87__b4, m2Fn_87__b5, m2Fn_87__b6, m2Fn_87__b7] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_87_Body : decodeBytecode m2FnBody_87 = some m2Fn_87_Ops := by
  have hval : m2Fn_87_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_87_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_87__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_87__val_c0, m2_toList_all_of_array_all m2Fn_87__val_c1, m2_toList_all_of_array_all m2Fn_87__val_c2, m2_toList_all_of_array_all m2Fn_87__val_c3, m2_toList_all_of_array_all m2Fn_87__val_c4, m2_toList_all_of_array_all m2Fn_87__val_c5, m2_toList_all_of_array_all m2Fn_87__val_c6, m2_toList_all_of_array_all m2Fn_87__val_c7, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_87_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_87.data.toList = (m2Fn_87_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_87__body_eq, m2Fn_87__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_87__enc_c0, m2Fn_87__enc_c1, m2Fn_87__enc_c2, m2Fn_87__enc_c3, m2Fn_87__enc_c4, m2Fn_87__enc_c5, m2Fn_87__enc_c6, m2Fn_87__enc_c7]
  exact decode_of_list_eq m2FnBody_87 m2Fn_87_Ops henc hval
theorem m2Fn_87__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[0 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c0[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t1_0]; omega)]
  unfold m2Fn_87__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t0_0]; omega)]
  unfold m2Fn_87__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_87__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[40 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c1[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t1_0]; omega)]
  unfold m2Fn_87__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t0_0]; omega)]
  unfold m2Fn_87__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_c0]; omega)]
  simp only [m2Fn_87__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_87__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[80 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c2[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t1_0]; omega)]
  unfold m2Fn_87__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t0_0]; omega)]
  simp only [m2Fn_87__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_87__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_c2]; omega)]
theorem m2Fn_87__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[120 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c3[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t1_0]; omega)]
  unfold m2Fn_87__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t0_0]; omega)]
  simp only [m2Fn_87__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_87__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_c2]; omega)]
  simp only [m2Fn_87__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_87__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[160 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c4[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t1_0]; omega)]
  simp only [m2Fn_87__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_87__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t0_2]; omega)]
  unfold m2Fn_87__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_c4]; omega)]
theorem m2Fn_87__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[200 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c5[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t1_0]; omega)]
  simp only [m2Fn_87__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_87__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_t0_2]; omega)]
  unfold m2Fn_87__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_c4]; omega)]
  simp only [m2Fn_87__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_87__op_c6 (i : Nat) (hi : i < 40) :
    m2Fn_87_Ops[240 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c6[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t1_0]; omega)]
  simp only [m2Fn_87__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_87__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t0_2]; omega)]
  simp only [m2Fn_87__sz_t0_2, show 80 + i - 80 = i by omega]
  unfold m2Fn_87__t0_3
  rw [Array.getElem_append_left (by rw [m2Fn_87__sz_c6]; omega)]
theorem m2Fn_87__op_c7 (i : Nat) (hi : i < 24) :
    m2Fn_87_Ops[280 + i]'(by rw [m2Fn_87_Ops_size]; omega) = m2Fn_87__c7[i]'hi := by
  unfold m2Fn_87_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t1_0]; omega)]
  simp only [m2Fn_87__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold m2Fn_87__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_t0_2]; omega)]
  simp only [m2Fn_87__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_87__t0_3
  rw [Array.getElem_append_right (by rw [m2Fn_87__sz_c6]; omega)]
  simp only [m2Fn_87__sz_c6, show 40 + i - 40 = i by omega]
abbrev m2FnOps_87 := m2Fn_87_Ops
abbrev m2FnOps_87_size := m2Fn_87_Ops_size
abbrev decode_m2FnBody_87 := decode_m2Fn_87_Body
def m2FnOps_88 : Array Opcode := #[.opDup, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 2, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .opToAltStack, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opOver, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opOver, .opAdd, .opToAltStack, .opRot, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opAdd, .opFromAltStack, .opFromAltStack, .opSwap, .opRot]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_88 : decodeBytecode m2FnBody_88 = some m2FnOps_88 :=
  decode_direct_small m2FnBody_88 m2FnOps_88 (by decide) (by decide)
theorem m2FnOps_88_size : m2FnOps_88.size = 41 := rfl
def m2Fn_89__c0 : Array Opcode := #[.op2Dup, .opAdd, .opToAltStack, .opSub, .push (.direct 51) (ByteArray.mk #[0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35]), .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opPick, .opMul, .opSwap, .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opPick, .opMul, .opAdd, .opSwap, .opBin2Num, .opRot, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opPick]
private def m2Fn_89__b0 : List UInt8 := [0x6e, 0x93, 0x6b, 0x94, 0x33, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x93, 0x01, 0x33, 0x80, 0x01, 0x11, 0x7f, 0x01, 0x11, 0x7f, 0x81, 0x53, 0x79, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x54, 0x79, 0x95, 0x7c, 0x81, 0x53, 0x79, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x79, 0x95, 0x93, 0x7c, 0x81, 0x7b, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x54, 0x79]
theorem m2Fn_89__sz_c0 : m2Fn_89__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_89__enc_c0 : m2Fn_89__b0 = (m2Fn_89__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_89__val_c0 : m2Fn_89__c0.all validOpEncoding = true := by decide
def m2Fn_89__c1 : Array Opcode := #[.opMul, .opAdd, .opFromAltStack, .opAdd]
private def m2Fn_89__b1 : List UInt8 := [0x95, 0x93, 0x6c, 0x93]
theorem m2Fn_89__sz_c1 : m2Fn_89__c1.size = 4 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_89__enc_c1 : m2Fn_89__b1 = (m2Fn_89__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_89__val_c1 : m2Fn_89__c1.all validOpEncoding = true := by decide
def m2Fn_89_Ops : Array Opcode := m2Fn_89__c0 ++ m2Fn_89__c1
theorem m2Fn_89_Ops_size : m2Fn_89_Ops.size = 44 := by simp [m2Fn_89_Ops, m2Fn_89__sz_c0, m2Fn_89__sz_c1]
private theorem m2Fn_89__toList_eq : m2Fn_89_Ops.toList = (m2Fn_89__c0.toList ++ m2Fn_89__c1.toList) := by
  simp only [m2Fn_89_Ops, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_89__body_eq : m2FnBody_89.data.toList = [m2Fn_89__b0, m2Fn_89__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_89.data.toList] [] [m2Fn_89__b0, m2Fn_89__b1] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_89_Body : decodeBytecode m2FnBody_89 = some m2Fn_89_Ops := by
  have hval : m2Fn_89_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_89_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_89__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_89__val_c0, m2_toList_all_of_array_all m2Fn_89__val_c1, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_89_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_89.data.toList = (m2Fn_89_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_89__body_eq, m2Fn_89__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_89__enc_c0, m2Fn_89__enc_c1]
  exact decode_of_list_eq m2FnBody_89 m2Fn_89_Ops henc hval
theorem m2Fn_89__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_89_Ops[0 + i]'(by rw [m2Fn_89_Ops_size]; omega) = m2Fn_89__c0[i]'hi := by
  unfold m2Fn_89_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_89__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_89__op_c1 (i : Nat) (hi : i < 4) :
    m2Fn_89_Ops[40 + i]'(by rw [m2Fn_89_Ops_size]; omega) = m2Fn_89__c1[i]'hi := by
  unfold m2Fn_89_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_89__sz_c0]; omega)]
  simp only [m2Fn_89__sz_c0, show 40 + i - 40 = i by omega]
abbrev m2FnOps_89 := m2Fn_89_Ops
abbrev m2FnOps_89_size := m2Fn_89_Ops_size
abbrev decode_m2FnBody_89 := decode_m2Fn_89_Body
def m2Fn_90__c0 : Array Opcode := #[.opSmallInt 16, .opSplit, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
private def m2Fn_90__b0 : List UInt8 := [0x60, 0x7f, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81]
theorem m2Fn_90__sz_c0 : m2Fn_90__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_90__enc_c0 : m2Fn_90__b0 = (m2Fn_90__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_90__val_c0 : m2Fn_90__c0.all validOpEncoding = true := by decide
def m2Fn_90__c1 : Array Opcode := #[.op2Dup, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 4, .opPick, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opToAltStack, .op2Dup]
private def m2Fn_90__b1 : List UInt8 := [0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x54, 0x79, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x6b, 0x6e]
theorem m2Fn_90__sz_c1 : m2Fn_90__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_90__enc_c1 : m2Fn_90__b1 = (m2Fn_90__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_90__val_c1 : m2Fn_90__c1.all validOpEncoding = true := by decide
def m2Fn_90__c2 : Array Opcode := #[.opAdd, .opRot, .opRot, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .opRot, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opPick, .opMul, .opAdd, .opFromAltStack, .opAdd]
private def m2Fn_90__b2 : List UInt8 := [0x93, 0x7b, 0x7b, 0x7c, 0x94, 0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x7b, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x53, 0x79, 0x95, 0x93, 0x6c, 0x93]
theorem m2Fn_90__sz_c2 : m2Fn_90__c2.size = 17 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_90__enc_c2 : m2Fn_90__b2 = (m2Fn_90__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_90__val_c2 : m2Fn_90__c2.all validOpEncoding = true := by decide
def m2Fn_90__t0_0 : Array Opcode := m2Fn_90__c0 ++ m2Fn_90__c1
theorem m2Fn_90__sz_t0_0 : m2Fn_90__t0_0.size = 80 := by simp [m2Fn_90__t0_0, m2Fn_90__sz_c0, m2Fn_90__sz_c1]
def m2Fn_90_Ops : Array Opcode := m2Fn_90__t0_0 ++ m2Fn_90__c2
theorem m2Fn_90_Ops_size : m2Fn_90_Ops.size = 97 := by simp [m2Fn_90_Ops, m2Fn_90__sz_t0_0, m2Fn_90__sz_c2]
private theorem m2Fn_90__toList_eq : m2Fn_90_Ops.toList = (m2Fn_90__c0.toList ++ m2Fn_90__c1.toList ++ m2Fn_90__c2.toList) := by
  simp only [m2Fn_90_Ops, m2Fn_90__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_90__body_eq : m2FnBody_90.data.toList = [m2Fn_90__b0, m2Fn_90__b1, m2Fn_90__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_90.data.toList] [] [m2Fn_90__b0, m2Fn_90__b1, m2Fn_90__b2] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_90_Body : decodeBytecode m2FnBody_90 = some m2Fn_90_Ops := by
  have hval : m2Fn_90_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_90_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_90__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_90__val_c0, m2_toList_all_of_array_all m2Fn_90__val_c1, m2_toList_all_of_array_all m2Fn_90__val_c2, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_90_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_90.data.toList = (m2Fn_90_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_90__body_eq, m2Fn_90__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_90__enc_c0, m2Fn_90__enc_c1, m2Fn_90__enc_c2]
  exact decode_of_list_eq m2FnBody_90 m2Fn_90_Ops henc hval
theorem m2Fn_90__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_90_Ops[0 + i]'(by rw [m2Fn_90_Ops_size]; omega) = m2Fn_90__c0[i]'hi := by
  unfold m2Fn_90_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_90__sz_t0_0]; omega)]
  unfold m2Fn_90__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_90__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_90__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_90_Ops[40 + i]'(by rw [m2Fn_90_Ops_size]; omega) = m2Fn_90__c1[i]'hi := by
  unfold m2Fn_90_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_90__sz_t0_0]; omega)]
  unfold m2Fn_90__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_90__sz_c0]; omega)]
  simp only [m2Fn_90__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_90__op_c2 (i : Nat) (hi : i < 17) :
    m2Fn_90_Ops[80 + i]'(by rw [m2Fn_90_Ops_size]; omega) = m2Fn_90__c2[i]'hi := by
  unfold m2Fn_90_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_90__sz_t0_0]; omega)]
  simp only [m2Fn_90__sz_t0_0, show 80 + i - 80 = i by omega]
abbrev m2FnOps_90 := m2Fn_90_Ops
abbrev m2FnOps_90_size := m2Fn_90_Ops_size
abbrev decode_m2FnBody_90 := decode_m2Fn_90_Body
def m2FnOps_91 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opMul, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opMul, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_91 : decodeBytecode m2FnBody_91 = some m2FnOps_91 :=
  decode_direct_small m2FnBody_91 m2FnOps_91 (by decide) (by decide)
theorem m2FnOps_91_size : m2FnOps_91.size = 27 := rfl
def m2FnOps_92 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_92 : decodeBytecode m2FnBody_92 = some m2FnOps_92 :=
  decode_direct_small m2FnBody_92 m2FnOps_92 (by decide) (by decide)
theorem m2FnOps_92_size : m2FnOps_92.size = 23 := rfl
def m2FnOps_93 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .opSmallInt 3, .opRoll, .opMul, .opSwap, .opBin2Num, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opSwap, .opBin2Num, .opRot, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_93 : decodeBytecode m2FnBody_93 = some m2FnOps_93 :=
  decode_direct_small m2FnBody_93 m2FnOps_93 (by decide) (by decide)
theorem m2FnOps_93_size : m2FnOps_93.size = 44 := rfl
def m2FnOps_94 : Array Opcode := #[.push (.direct 43) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_94 : decodeBytecode m2FnBody_94 = some m2FnOps_94 :=
  decode_direct_small m2FnBody_94 m2FnOps_94 (by decide) (by decide)
theorem m2FnOps_94_size : m2FnOps_94.size = 1 := rfl
def m2Fn_95__c0 : Array Opcode := #[.opSmallInt 1, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opDiv, .opLShiftNum, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .op1Negate, .opSwap, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opSmallInt 11, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .op1Add, .opSwap, .opSub, .opSwap, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .op1Negate, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opBegin, .opSmallInt 3, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick]
private def m2Fn_95__b0 : List UInt8 := [0x51, 0x78, 0x82, 0x77, 0x01, 0x18, 0x96, 0x8d, 0x6b, 0x01, 0x32, 0x8a, 0x4f, 0x7c, 0x01, 0x5f, 0x8a, 0x5b, 0x8a, 0x76, 0x01, 0x16, 0x8a, 0x8b, 0x7c, 0x94, 0x7c, 0x65, 0x6c, 0x01, 0x32, 0x8a, 0x4f, 0x6b, 0x01, 0x5f, 0x8a, 0x01, 0x1b, 0x8a, 0x65, 0x53, 0x7a, 0x53, 0x79, 0x53, 0x79]
theorem m2Fn_95__sz_c0 : m2Fn_95__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_95__enc_c0 : m2Fn_95__b0 = (m2Fn_95__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_95__val_c0 : m2Fn_95__c0.all validOpEncoding = true := by decide
def m2Fn_95__c1 : Array Opcode := #[.opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x75]), .opInvoke, .opDup, .opToAltStack, .opSub, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opRoll, .opDrop]
private def m2Fn_95__b1 : List UInt8 := [0x53, 0x79, 0x53, 0x79, 0x01, 0x75, 0x8a, 0x76, 0x6b, 0x94, 0x01, 0x16, 0x8a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x5a, 0x8a, 0x66, 0x6c, 0x75, 0x6c, 0x7a, 0x75]
theorem m2Fn_95__sz_c1 : m2Fn_95__c1.size = 26 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_95__enc_c1 : m2Fn_95__b1 = (m2Fn_95__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_95__val_c1 : m2Fn_95__c1.all validOpEncoding = true := by decide
def m2Fn_95_Ops : Array Opcode := m2Fn_95__c0 ++ m2Fn_95__c1
theorem m2Fn_95_Ops_size : m2Fn_95_Ops.size = 66 := by simp [m2Fn_95_Ops, m2Fn_95__sz_c0, m2Fn_95__sz_c1]
private theorem m2Fn_95__toList_eq : m2Fn_95_Ops.toList = (m2Fn_95__c0.toList ++ m2Fn_95__c1.toList) := by
  simp only [m2Fn_95_Ops, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_95__body_eq : m2FnBody_95.data.toList = [m2Fn_95__b0, m2Fn_95__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_95.data.toList] [] [m2Fn_95__b0, m2Fn_95__b1] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_95_Body : decodeBytecode m2FnBody_95 = some m2Fn_95_Ops := by
  have hval : m2Fn_95_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_95_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_95__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_95__val_c0, m2_toList_all_of_array_all m2Fn_95__val_c1, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_95_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_95.data.toList = (m2Fn_95_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_95__body_eq, m2Fn_95__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_95__enc_c0, m2Fn_95__enc_c1]
  exact decode_of_list_eq m2FnBody_95 m2Fn_95_Ops henc hval
theorem m2Fn_95__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_95_Ops[0 + i]'(by rw [m2Fn_95_Ops_size]; omega) = m2Fn_95__c0[i]'hi := by
  unfold m2Fn_95_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_95__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_95__op_c1 (i : Nat) (hi : i < 26) :
    m2Fn_95_Ops[40 + i]'(by rw [m2Fn_95_Ops_size]; omega) = m2Fn_95__c1[i]'hi := by
  unfold m2Fn_95_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_95__sz_c0]; omega)]
  simp only [m2Fn_95__sz_c0, show 40 + i - 40 = i by omega]
abbrev m2FnOps_95 := m2Fn_95_Ops
abbrev m2FnOps_95_size := m2Fn_95_Ops_size
abbrev decode_m2FnBody_95 := decode_m2Fn_95_Body
def m2FnOps_96 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opRot]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_96 : decodeBytecode m2FnBody_96 = some m2FnOps_96 :=
  decode_direct_small m2FnBody_96 m2FnOps_96 (by decide) (by decide)
theorem m2FnOps_96_size : m2FnOps_96.size = 19 := rfl
def m2Fn_97__c0 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 12, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSwap, .opSmallInt 13, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSwap, .op2Dup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opToAltStack, .opToAltStack]
private def m2Fn_97__b0 : List UInt8 := [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6b, 0x6b, 0x5c, 0x79, 0x95, 0x01, 0x2a, 0x8a, 0x7c, 0x5d, 0x79, 0x95, 0x01, 0x2a, 0x8a, 0x7c, 0x6e, 0x01, 0x39, 0x8a, 0x6b, 0x6b]
theorem m2Fn_97__sz_c0 : m2Fn_97__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c0 : m2Fn_97__b0 = (m2Fn_97__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c0 : m2Fn_97__c0.all validOpEncoding = true := by decide
def m2Fn_97__c1 : Array Opcode := #[.opToAltStack, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x7e]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .opSmallInt 12, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x36]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x5a])]
private def m2Fn_97__b1 : List UInt8 := [0x6b, 0x02, 0x80, 0x00, 0x7f, 0x7c, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x54, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x6c, 0x6c, 0x6c, 0x02, 0x9c, 0x00, 0x01, 0x4e, 0x01, 0x7e, 0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x5c, 0x56, 0x01, 0x36, 0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x01, 0x54, 0x01, 0x2a, 0x01, 0x5a]
theorem m2Fn_97__sz_c1 : m2Fn_97__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c1 : m2Fn_97__b1 = (m2Fn_97__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c1 : m2Fn_97__c1.all validOpEncoding = true := by decide
def m2Fn_97__c2 : Array Opcode := #[.opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .opSmallInt 12, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x60])]
private def m2Fn_97__b2 : List UInt8 := [0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x02, 0x84, 0x00, 0x02, 0xa2, 0x00, 0x01, 0x12, 0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x01, 0x78, 0x02, 0x9c, 0x00, 0x5c, 0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x02, 0xa8, 0x00, 0x01, 0x54, 0x02, 0x84, 0x00, 0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x01, 0x30, 0x01, 0x78, 0x02, 0xa8, 0x00, 0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x01, 0x60, 0x01, 0x30, 0x01, 0x60]
theorem m2Fn_97__sz_c2 : m2Fn_97__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c2 : m2Fn_97__b2 = (m2Fn_97__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c2 : m2Fn_97__c2.all validOpEncoding = true := by decide
def m2Fn_97__c3 : Array Opcode := #[.opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
private def m2Fn_97__b3 : List UInt8 := [0x56, 0x7a, 0x01, 0x14, 0x8a, 0x6b, 0x6d, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]
theorem m2Fn_97__sz_c3 : m2Fn_97__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c3 : m2Fn_97__b3 = (m2Fn_97__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c3 : m2Fn_97__c3.all validOpEncoding = true := by decide
def m2Fn_97__c4 : Array Opcode := #[.opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10]
private def m2Fn_97__b4 : List UInt8 := [0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x5a, 0x79, 0x5a]
theorem m2Fn_97__sz_c4 : m2Fn_97__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c4 : m2Fn_97__b4 = (m2Fn_97__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c4 : m2Fn_97__c4.all validOpEncoding = true := by decide
def m2Fn_97__c5 : Array Opcode := #[.opPick, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll]
private def m2Fn_97__b5 : List UInt8 := [0x79, 0x5a, 0x79, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x79, 0x56, 0x7a]
theorem m2Fn_97__sz_c5 : m2Fn_97__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c5 : m2Fn_97__b5 = (m2Fn_97__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c5 : m2Fn_97__c5.all validOpEncoding = true := by decide
def m2Fn_97__c6 : Array Opcode := #[.opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
private def m2Fn_97__b6 : List UInt8 := [0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
theorem m2Fn_97__sz_c6 : m2Fn_97__c6.size = 8 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_97__enc_c6 : m2Fn_97__b6 = (m2Fn_97__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_97__val_c6 : m2Fn_97__c6.all validOpEncoding = true := by decide
def m2Fn_97__t0_0 : Array Opcode := m2Fn_97__c0 ++ m2Fn_97__c1
theorem m2Fn_97__sz_t0_0 : m2Fn_97__t0_0.size = 80 := by simp [m2Fn_97__t0_0, m2Fn_97__sz_c0, m2Fn_97__sz_c1]
def m2Fn_97__t0_1 : Array Opcode := m2Fn_97__c2 ++ m2Fn_97__c3
theorem m2Fn_97__sz_t0_1 : m2Fn_97__t0_1.size = 80 := by simp [m2Fn_97__t0_1, m2Fn_97__sz_c2, m2Fn_97__sz_c3]
def m2Fn_97__t0_2 : Array Opcode := m2Fn_97__c4 ++ m2Fn_97__c5
theorem m2Fn_97__sz_t0_2 : m2Fn_97__t0_2.size = 80 := by simp [m2Fn_97__t0_2, m2Fn_97__sz_c4, m2Fn_97__sz_c5]
def m2Fn_97__t1_0 : Array Opcode := m2Fn_97__t0_0 ++ m2Fn_97__t0_1
theorem m2Fn_97__sz_t1_0 : m2Fn_97__t1_0.size = 160 := by simp [m2Fn_97__t1_0, m2Fn_97__sz_t0_0, m2Fn_97__sz_t0_1]
def m2Fn_97__t1_1 : Array Opcode := m2Fn_97__t0_2 ++ m2Fn_97__c6
theorem m2Fn_97__sz_t1_1 : m2Fn_97__t1_1.size = 88 := by simp [m2Fn_97__t1_1, m2Fn_97__sz_t0_2, m2Fn_97__sz_c6]
def m2Fn_97_Ops : Array Opcode := m2Fn_97__t1_0 ++ m2Fn_97__t1_1
theorem m2Fn_97_Ops_size : m2Fn_97_Ops.size = 248 := by simp [m2Fn_97_Ops, m2Fn_97__sz_t1_0, m2Fn_97__sz_t1_1]
private theorem m2Fn_97__toList_eq : m2Fn_97_Ops.toList = (m2Fn_97__c0.toList ++ m2Fn_97__c1.toList ++ m2Fn_97__c2.toList ++ m2Fn_97__c3.toList ++ m2Fn_97__c4.toList ++ m2Fn_97__c5.toList ++ m2Fn_97__c6.toList) := by
  simp only [m2Fn_97_Ops, m2Fn_97__t1_1, m2Fn_97__t1_0, m2Fn_97__t0_2, m2Fn_97__t0_1, m2Fn_97__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_97__body_eq : m2FnBody_97.data.toList = [m2Fn_97__b0, m2Fn_97__b1, m2Fn_97__b2, m2Fn_97__b3, m2Fn_97__b4, m2Fn_97__b5, m2Fn_97__b6].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_97.data.toList] [] [m2Fn_97__b0, m2Fn_97__b1, m2Fn_97__b2, m2Fn_97__b3, m2Fn_97__b4, m2Fn_97__b5, m2Fn_97__b6] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_97_Body : decodeBytecode m2FnBody_97 = some m2Fn_97_Ops := by
  have hval : m2Fn_97_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_97_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_97__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_97__val_c0, m2_toList_all_of_array_all m2Fn_97__val_c1, m2_toList_all_of_array_all m2Fn_97__val_c2, m2_toList_all_of_array_all m2Fn_97__val_c3, m2_toList_all_of_array_all m2Fn_97__val_c4, m2_toList_all_of_array_all m2Fn_97__val_c5, m2_toList_all_of_array_all m2Fn_97__val_c6, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_97_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_97.data.toList = (m2Fn_97_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_97__body_eq, m2Fn_97__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_97__enc_c0, m2Fn_97__enc_c1, m2Fn_97__enc_c2, m2Fn_97__enc_c3, m2Fn_97__enc_c4, m2Fn_97__enc_c5, m2Fn_97__enc_c6]
  exact decode_of_list_eq m2FnBody_97 m2Fn_97_Ops henc hval
theorem m2Fn_97__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_97_Ops[0 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c0[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t1_0]; omega)]
  unfold m2Fn_97__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t0_0]; omega)]
  unfold m2Fn_97__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_97__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_97_Ops[40 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c1[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t1_0]; omega)]
  unfold m2Fn_97__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t0_0]; omega)]
  unfold m2Fn_97__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_c0]; omega)]
  simp only [m2Fn_97__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_97__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_97_Ops[80 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c2[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t1_0]; omega)]
  unfold m2Fn_97__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_t0_0]; omega)]
  simp only [m2Fn_97__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_97__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_c2]; omega)]
theorem m2Fn_97__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_97_Ops[120 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c3[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t1_0]; omega)]
  unfold m2Fn_97__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_t0_0]; omega)]
  simp only [m2Fn_97__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_97__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_c2]; omega)]
  simp only [m2Fn_97__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_97__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_97_Ops[160 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c4[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_t1_0]; omega)]
  simp only [m2Fn_97__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_97__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t0_2]; omega)]
  unfold m2Fn_97__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_c4]; omega)]
theorem m2Fn_97__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_97_Ops[200 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c5[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_t1_0]; omega)]
  simp only [m2Fn_97__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_97__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_97__sz_t0_2]; omega)]
  unfold m2Fn_97__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_c4]; omega)]
  simp only [m2Fn_97__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_97__op_c6 (i : Nat) (hi : i < 8) :
    m2Fn_97_Ops[240 + i]'(by rw [m2Fn_97_Ops_size]; omega) = m2Fn_97__c6[i]'hi := by
  unfold m2Fn_97_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_t1_0]; omega)]
  simp only [m2Fn_97__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_97__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_97__sz_t0_2]; omega)]
  simp only [m2Fn_97__sz_t0_2, show 80 + i - 80 = i by omega]
abbrev m2FnOps_97 := m2Fn_97_Ops
abbrev m2FnOps_97_size := m2Fn_97_Ops_size
abbrev decode_m2FnBody_97 := decode_m2Fn_97_Body
def m2Fn_98__c0 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 1, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c])]
private def m2Fn_98__b0 : List UInt8 := [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6b, 0x6b, 0x6b, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x51, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x01, 0x1c, 0x79, 0x01, 0x1c]
theorem m2Fn_98__sz_c0 : m2Fn_98__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c0 : m2Fn_98__b0 = (m2Fn_98__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c0 : m2Fn_98__c0.all validOpEncoding = true := by decide
def m2Fn_98__c1 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 12, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x54]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty]
private def m2Fn_98__b1 : List UInt8 := [0x79, 0x01, 0x1c, 0x79, 0x53, 0x79, 0x01, 0x3c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x5c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x54, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00]
theorem m2Fn_98__sz_c1 : m2Fn_98__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c1 : m2Fn_98__b1 = (m2Fn_98__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c1 : m2Fn_98__c1.all validOpEncoding = true := by decide
def m2Fn_98__c2 : Array Opcode := #[.opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke]
private def m2Fn_98__b2 : List UInt8 := [0x8a, 0x6b, 0x53, 0x79, 0x01, 0x24, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a]
theorem m2Fn_98__sz_c2 : m2Fn_98__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c2 : m2Fn_98__b2 = (m2Fn_98__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c2 : m2Fn_98__c2.all validOpEncoding = true := by decide
def m2Fn_98__c3 : Array Opcode := #[.opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick]
private def m2Fn_98__b3 : List UInt8 := [0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79]
theorem m2Fn_98__sz_c3 : m2Fn_98__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c3 : m2Fn_98__b3 = (m2Fn_98__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c3 : m2Fn_98__c3.all validOpEncoding = true := by decide
def m2Fn_98__c4 : Array Opcode := #[.opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3]
private def m2Fn_98__b4 : List UInt8 := [0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53]
theorem m2Fn_98__sz_c4 : m2Fn_98__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c4 : m2Fn_98__b4 = (m2Fn_98__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c4 : m2Fn_98__c4.all validOpEncoding = true := by decide
def m2Fn_98__c5 : Array Opcode := #[.opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll]
private def m2Fn_98__b5 : List UInt8 := [0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x79, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a]
theorem m2Fn_98__sz_c5 : m2Fn_98__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c5 : m2Fn_98__b5 = (m2Fn_98__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c5 : m2Fn_98__c5.all validOpEncoding = true := by decide
def m2Fn_98__c6 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
private def m2Fn_98__b6 : List UInt8 := [0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
theorem m2Fn_98__sz_c6 : m2Fn_98__c6.size = 26 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_98__enc_c6 : m2Fn_98__b6 = (m2Fn_98__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_98__val_c6 : m2Fn_98__c6.all validOpEncoding = true := by decide
def m2Fn_98__t0_0 : Array Opcode := m2Fn_98__c0 ++ m2Fn_98__c1
theorem m2Fn_98__sz_t0_0 : m2Fn_98__t0_0.size = 80 := by simp [m2Fn_98__t0_0, m2Fn_98__sz_c0, m2Fn_98__sz_c1]
def m2Fn_98__t0_1 : Array Opcode := m2Fn_98__c2 ++ m2Fn_98__c3
theorem m2Fn_98__sz_t0_1 : m2Fn_98__t0_1.size = 80 := by simp [m2Fn_98__t0_1, m2Fn_98__sz_c2, m2Fn_98__sz_c3]
def m2Fn_98__t0_2 : Array Opcode := m2Fn_98__c4 ++ m2Fn_98__c5
theorem m2Fn_98__sz_t0_2 : m2Fn_98__t0_2.size = 80 := by simp [m2Fn_98__t0_2, m2Fn_98__sz_c4, m2Fn_98__sz_c5]
def m2Fn_98__t1_0 : Array Opcode := m2Fn_98__t0_0 ++ m2Fn_98__t0_1
theorem m2Fn_98__sz_t1_0 : m2Fn_98__t1_0.size = 160 := by simp [m2Fn_98__t1_0, m2Fn_98__sz_t0_0, m2Fn_98__sz_t0_1]
def m2Fn_98__t1_1 : Array Opcode := m2Fn_98__t0_2 ++ m2Fn_98__c6
theorem m2Fn_98__sz_t1_1 : m2Fn_98__t1_1.size = 106 := by simp [m2Fn_98__t1_1, m2Fn_98__sz_t0_2, m2Fn_98__sz_c6]
def m2Fn_98_Ops : Array Opcode := m2Fn_98__t1_0 ++ m2Fn_98__t1_1
theorem m2Fn_98_Ops_size : m2Fn_98_Ops.size = 266 := by simp [m2Fn_98_Ops, m2Fn_98__sz_t1_0, m2Fn_98__sz_t1_1]
private theorem m2Fn_98__toList_eq : m2Fn_98_Ops.toList = (m2Fn_98__c0.toList ++ m2Fn_98__c1.toList ++ m2Fn_98__c2.toList ++ m2Fn_98__c3.toList ++ m2Fn_98__c4.toList ++ m2Fn_98__c5.toList ++ m2Fn_98__c6.toList) := by
  simp only [m2Fn_98_Ops, m2Fn_98__t1_1, m2Fn_98__t1_0, m2Fn_98__t0_2, m2Fn_98__t0_1, m2Fn_98__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_98__body_eq : m2FnBody_98.data.toList = [m2Fn_98__b0, m2Fn_98__b1, m2Fn_98__b2, m2Fn_98__b3, m2Fn_98__b4, m2Fn_98__b5, m2Fn_98__b6].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_98.data.toList] [] [m2Fn_98__b0, m2Fn_98__b1, m2Fn_98__b2, m2Fn_98__b3, m2Fn_98__b4, m2Fn_98__b5, m2Fn_98__b6] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_98_Body : decodeBytecode m2FnBody_98 = some m2Fn_98_Ops := by
  have hval : m2Fn_98_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_98_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_98__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_98__val_c0, m2_toList_all_of_array_all m2Fn_98__val_c1, m2_toList_all_of_array_all m2Fn_98__val_c2, m2_toList_all_of_array_all m2Fn_98__val_c3, m2_toList_all_of_array_all m2Fn_98__val_c4, m2_toList_all_of_array_all m2Fn_98__val_c5, m2_toList_all_of_array_all m2Fn_98__val_c6, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_98_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_98.data.toList = (m2Fn_98_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_98__body_eq, m2Fn_98__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_98__enc_c0, m2Fn_98__enc_c1, m2Fn_98__enc_c2, m2Fn_98__enc_c3, m2Fn_98__enc_c4, m2Fn_98__enc_c5, m2Fn_98__enc_c6]
  exact decode_of_list_eq m2FnBody_98 m2Fn_98_Ops henc hval
theorem m2Fn_98__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_98_Ops[0 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c0[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t1_0]; omega)]
  unfold m2Fn_98__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t0_0]; omega)]
  unfold m2Fn_98__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_98__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_98_Ops[40 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c1[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t1_0]; omega)]
  unfold m2Fn_98__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t0_0]; omega)]
  unfold m2Fn_98__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_c0]; omega)]
  simp only [m2Fn_98__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_98__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_98_Ops[80 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c2[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t1_0]; omega)]
  unfold m2Fn_98__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_t0_0]; omega)]
  simp only [m2Fn_98__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_98__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_c2]; omega)]
theorem m2Fn_98__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_98_Ops[120 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c3[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t1_0]; omega)]
  unfold m2Fn_98__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_t0_0]; omega)]
  simp only [m2Fn_98__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_98__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_c2]; omega)]
  simp only [m2Fn_98__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_98__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_98_Ops[160 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c4[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_t1_0]; omega)]
  simp only [m2Fn_98__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_98__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t0_2]; omega)]
  unfold m2Fn_98__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_c4]; omega)]
theorem m2Fn_98__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_98_Ops[200 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c5[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_t1_0]; omega)]
  simp only [m2Fn_98__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_98__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_98__sz_t0_2]; omega)]
  unfold m2Fn_98__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_c4]; omega)]
  simp only [m2Fn_98__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_98__op_c6 (i : Nat) (hi : i < 26) :
    m2Fn_98_Ops[240 + i]'(by rw [m2Fn_98_Ops_size]; omega) = m2Fn_98__c6[i]'hi := by
  unfold m2Fn_98_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_t1_0]; omega)]
  simp only [m2Fn_98__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_98__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_98__sz_t0_2]; omega)]
  simp only [m2Fn_98__sz_t0_2, show 80 + i - 80 = i by omega]
abbrev m2FnOps_98 := m2Fn_98_Ops
abbrev m2FnOps_98_size := m2Fn_98_Ops_size
abbrev decode_m2FnBody_98 := decode_m2Fn_98_Body
def m2Fn_99__c0 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 1, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11])]
private def m2Fn_99__b0 : List UInt8 := [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6b, 0x6b, 0x6b, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x51, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x01, 0x11, 0x79, 0x01, 0x11]
theorem m2Fn_99__sz_c0 : m2Fn_99__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_99__enc_c0 : m2Fn_99__b0 = (m2Fn_99__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_99__val_c0 : m2Fn_99__c0.all validOpEncoding = true := by decide
def m2Fn_99__c1 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty]
private def m2Fn_99__b1 : List UInt8 := [0x79, 0x01, 0x11, 0x79, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00]
theorem m2Fn_99__sz_c1 : m2Fn_99__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_99__enc_c1 : m2Fn_99__b1 = (m2Fn_99__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_99__val_c1 : m2Fn_99__c1.all validOpEncoding = true := by decide
def m2Fn_99__c2 : Array Opcode := #[.opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6]
private def m2Fn_99__b2 : List UInt8 := [0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x79, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x56]
theorem m2Fn_99__sz_c2 : m2Fn_99__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_99__enc_c2 : m2Fn_99__b2 = (m2Fn_99__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_99__val_c2 : m2Fn_99__c2.all validOpEncoding = true := by decide
def m2Fn_99__c3 : Array Opcode := #[.opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack]
private def m2Fn_99__b3 : List UInt8 := [0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x00, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c]
theorem m2Fn_99__sz_c3 : m2Fn_99__c3.size = 30 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_99__enc_c3 : m2Fn_99__b3 = (m2Fn_99__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_99__val_c3 : m2Fn_99__c3.all validOpEncoding = true := by decide
def m2Fn_99__t0_0 : Array Opcode := m2Fn_99__c0 ++ m2Fn_99__c1
theorem m2Fn_99__sz_t0_0 : m2Fn_99__t0_0.size = 80 := by simp [m2Fn_99__t0_0, m2Fn_99__sz_c0, m2Fn_99__sz_c1]
def m2Fn_99__t0_1 : Array Opcode := m2Fn_99__c2 ++ m2Fn_99__c3
theorem m2Fn_99__sz_t0_1 : m2Fn_99__t0_1.size = 70 := by simp [m2Fn_99__t0_1, m2Fn_99__sz_c2, m2Fn_99__sz_c3]
def m2Fn_99_Ops : Array Opcode := m2Fn_99__t0_0 ++ m2Fn_99__t0_1
theorem m2Fn_99_Ops_size : m2Fn_99_Ops.size = 150 := by simp [m2Fn_99_Ops, m2Fn_99__sz_t0_0, m2Fn_99__sz_t0_1]
private theorem m2Fn_99__toList_eq : m2Fn_99_Ops.toList = (m2Fn_99__c0.toList ++ m2Fn_99__c1.toList ++ m2Fn_99__c2.toList ++ m2Fn_99__c3.toList) := by
  simp only [m2Fn_99_Ops, m2Fn_99__t0_1, m2Fn_99__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_99__body_eq : m2FnBody_99.data.toList = [m2Fn_99__b0, m2Fn_99__b1, m2Fn_99__b2, m2Fn_99__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_99.data.toList] [] [m2Fn_99__b0, m2Fn_99__b1, m2Fn_99__b2, m2Fn_99__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_99_Body : decodeBytecode m2FnBody_99 = some m2Fn_99_Ops := by
  have hval : m2Fn_99_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_99_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_99__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_99__val_c0, m2_toList_all_of_array_all m2Fn_99__val_c1, m2_toList_all_of_array_all m2Fn_99__val_c2, m2_toList_all_of_array_all m2Fn_99__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_99_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_99.data.toList = (m2Fn_99_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_99__body_eq, m2Fn_99__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_99__enc_c0, m2Fn_99__enc_c1, m2Fn_99__enc_c2, m2Fn_99__enc_c3]
  exact decode_of_list_eq m2FnBody_99 m2Fn_99_Ops henc hval
theorem m2Fn_99__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_99_Ops[0 + i]'(by rw [m2Fn_99_Ops_size]; omega) = m2Fn_99__c0[i]'hi := by
  unfold m2Fn_99_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_99__sz_t0_0]; omega)]
  unfold m2Fn_99__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_99__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_99__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_99_Ops[40 + i]'(by rw [m2Fn_99_Ops_size]; omega) = m2Fn_99__c1[i]'hi := by
  unfold m2Fn_99_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_99__sz_t0_0]; omega)]
  unfold m2Fn_99__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_99__sz_c0]; omega)]
  simp only [m2Fn_99__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_99__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_99_Ops[80 + i]'(by rw [m2Fn_99_Ops_size]; omega) = m2Fn_99__c2[i]'hi := by
  unfold m2Fn_99_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_99__sz_t0_0]; omega)]
  simp only [m2Fn_99__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_99__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_99__sz_c2]; omega)]
theorem m2Fn_99__op_c3 (i : Nat) (hi : i < 30) :
    m2Fn_99_Ops[120 + i]'(by rw [m2Fn_99_Ops_size]; omega) = m2Fn_99__c3[i]'hi := by
  unfold m2Fn_99_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_99__sz_t0_0]; omega)]
  simp only [m2Fn_99__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_99__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_99__sz_c2]; omega)]
  simp only [m2Fn_99__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_99 := m2Fn_99_Ops
abbrev m2FnOps_99_size := m2Fn_99_Ops_size
abbrev decode_m2FnBody_99 := decode_m2Fn_99_Body
def m2Fn_100__c0 : Array Opcode := #[.opDup, .opDup, .opAdd, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 2, .opPick, .opSmallInt 2, .opAdd, .opPick, .opMul, .opOver, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opSwap, .opSub, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSwap, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .op1Sub, .opBegin, .opOver, .opDup, .opAdd, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 3, .opAdd, .opPick, .opMul]
private def m2Fn_100__b0 : List UInt8 := [0x76, 0x76, 0x93, 0x09, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x52, 0x79, 0x52, 0x93, 0x79, 0x95, 0x78, 0x09, 0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x7c, 0x94, 0x93, 0x01, 0x2a, 0x8a, 0x7c, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7b, 0x8c, 0x65, 0x78, 0x76, 0x93, 0x09, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x53, 0x93, 0x79, 0x95]
theorem m2Fn_100__sz_c0 : m2Fn_100__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_100__enc_c0 : m2Fn_100__b0 = (m2Fn_100__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_100__val_c0 : m2Fn_100__c0.all validOpEncoding = true := by decide
def m2Fn_100__c1 : Array Opcode := #[.opSmallInt 2, .opPick, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opSwap, .opSub, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSwap, .opToAltStack, .opSwap, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .opFromAltStack, .op1Sub, .opDup, .opNot, .opUntil, .op2Drop]
private def m2Fn_100__b1 : List UInt8 := [0x52, 0x79, 0x09, 0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x7c, 0x94, 0x93, 0x01, 0x2a, 0x8a, 0x7c, 0x6b, 0x7c, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x01, 0x39, 0x8a, 0x6c, 0x6c, 0x8c, 0x76, 0x91, 0x66, 0x6d]
theorem m2Fn_100__sz_c1 : m2Fn_100__c1.size = 25 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_100__enc_c1 : m2Fn_100__b1 = (m2Fn_100__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_100__val_c1 : m2Fn_100__c1.all validOpEncoding = true := by decide
def m2Fn_100_Ops : Array Opcode := m2Fn_100__c0 ++ m2Fn_100__c1
theorem m2Fn_100_Ops_size : m2Fn_100_Ops.size = 65 := by simp [m2Fn_100_Ops, m2Fn_100__sz_c0, m2Fn_100__sz_c1]
private theorem m2Fn_100__toList_eq : m2Fn_100_Ops.toList = (m2Fn_100__c0.toList ++ m2Fn_100__c1.toList) := by
  simp only [m2Fn_100_Ops, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_100__body_eq : m2FnBody_100.data.toList = [m2Fn_100__b0, m2Fn_100__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_100.data.toList] [] [m2Fn_100__b0, m2Fn_100__b1] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_100_Body : decodeBytecode m2FnBody_100 = some m2Fn_100_Ops := by
  have hval : m2Fn_100_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_100_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_100__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_100__val_c0, m2_toList_all_of_array_all m2Fn_100__val_c1, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_100_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_100.data.toList = (m2Fn_100_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_100__body_eq, m2Fn_100__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_100__enc_c0, m2Fn_100__enc_c1]
  exact decode_of_list_eq m2FnBody_100 m2Fn_100_Ops henc hval
theorem m2Fn_100__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_100_Ops[0 + i]'(by rw [m2Fn_100_Ops_size]; omega) = m2Fn_100__c0[i]'hi := by
  unfold m2Fn_100_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_100__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_100__op_c1 (i : Nat) (hi : i < 25) :
    m2Fn_100_Ops[40 + i]'(by rw [m2Fn_100_Ops_size]; omega) = m2Fn_100__c1[i]'hi := by
  unfold m2Fn_100_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_100__sz_c0]; omega)]
  simp only [m2Fn_100__sz_c0, show 40 + i - 40 = i by omega]
abbrev m2FnOps_100 := m2Fn_100_Ops
abbrev m2FnOps_100_size := m2Fn_100_Ops_size
abbrev decode_m2FnBody_100 := decode_m2Fn_100_Body
def m2FnOps_101 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 4, .opToAltStack, .opBegin, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_101 : decodeBytecode m2FnBody_101 = some m2FnOps_101 :=
  decode_direct_small m2FnBody_101 m2FnOps_101 (by decide) (by decide)
theorem m2FnOps_101_size : m2FnOps_101.size = 50 := rfl
def m2Fn_102__c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .opDrop, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd]
private def m2Fn_102__b0 : List UInt8 := [0x76, 0x01, 0x4c, 0x8a, 0x01, 0x4c, 0x8a, 0x01, 0x4c, 0x8a, 0x75, 0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93]
theorem m2Fn_102__sz_c0 : m2Fn_102__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c0 : m2Fn_102__b0 = (m2Fn_102__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c0 : m2Fn_102__c0.all validOpEncoding = true := by decide
def m2Fn_102__c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick]
private def m2Fn_102__b1 : List UInt8 := [0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79]
theorem m2Fn_102__sz_c1 : m2Fn_102__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c1 : m2Fn_102__b1 = (m2Fn_102__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c1 : m2Fn_102__c1.all validOpEncoding = true := by decide
def m2Fn_102__c2 : Array Opcode := #[.opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74])]
private def m2Fn_102__b2 : List UInt8 := [0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74]
theorem m2Fn_102__sz_c2 : m2Fn_102__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c2 : m2Fn_102__b2 = (m2Fn_102__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c2 : m2Fn_102__c2.all validOpEncoding = true := by decide
def m2Fn_102__c3 : Array Opcode := #[.opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul]
private def m2Fn_102__b3 : List UInt8 := [0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95]
theorem m2Fn_102__sz_c3 : m2Fn_102__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c3 : m2Fn_102__b3 = (m2Fn_102__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c3 : m2Fn_102__c3.all validOpEncoding = true := by decide
def m2Fn_102__c4 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver]
private def m2Fn_102__b4 : List UInt8 := [0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78]
theorem m2Fn_102__sz_c4 : m2Fn_102__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c4 : m2Fn_102__b4 = (m2Fn_102__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c4 : m2Fn_102__c4.all validOpEncoding = true := by decide
def m2Fn_102__c5 : Array Opcode := #[.opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd]
private def m2Fn_102__b5 : List UInt8 := [0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93]
theorem m2Fn_102__sz_c5 : m2Fn_102__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c5 : m2Fn_102__b5 = (m2Fn_102__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c5 : m2Fn_102__c5.all validOpEncoding = true := by decide
def m2Fn_102__c6 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick]
private def m2Fn_102__b6 : List UInt8 := [0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79]
theorem m2Fn_102__sz_c6 : m2Fn_102__c6.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c6 : m2Fn_102__b6 = (m2Fn_102__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c6 : m2Fn_102__c6.all validOpEncoding = true := by decide
def m2Fn_102__c7 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55])]
private def m2Fn_102__b7 : List UInt8 := [0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55]
theorem m2Fn_102__sz_c7 : m2Fn_102__c7.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c7 : m2Fn_102__b7 = (m2Fn_102__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c7 : m2Fn_102__c7.all validOpEncoding = true := by decide
def m2Fn_102__c8 : Array Opcode := #[.opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul]
private def m2Fn_102__b8 : List UInt8 := [0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95]
theorem m2Fn_102__sz_c8 : m2Fn_102__c8.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c8 : m2Fn_102__b8 = (m2Fn_102__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c8 : m2Fn_102__c8.all validOpEncoding = true := by decide
def m2Fn_102__c9 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick]
private def m2Fn_102__b9 : List UInt8 := [0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79]
theorem m2Fn_102__sz_c9 : m2Fn_102__c9.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c9 : m2Fn_102__b9 = (m2Fn_102__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c9 : m2Fn_102__c9.all validOpEncoding = true := by decide
def m2Fn_102__c10 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd]
private def m2Fn_102__b10 : List UInt8 := [0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93]
theorem m2Fn_102__sz_c10 : m2Fn_102__c10.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c10 : m2Fn_102__b10 = (m2Fn_102__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c10 : m2Fn_102__c10.all validOpEncoding = true := by decide
def m2Fn_102__c11 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick]
private def m2Fn_102__b11 : List UInt8 := [0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79]
theorem m2Fn_102__sz_c11 : m2Fn_102__c11.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c11 : m2Fn_102__b11 = (m2Fn_102__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c11 : m2Fn_102__c11.all validOpEncoding = true := by decide
def m2Fn_102__c12 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36])]
private def m2Fn_102__b12 : List UInt8 := [0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36]
theorem m2Fn_102__sz_c12 : m2Fn_102__c12.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c12 : m2Fn_102__b12 = (m2Fn_102__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c12 : m2Fn_102__c12.all validOpEncoding = true := by decide
def m2Fn_102__c13 : Array Opcode := #[.opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul]
private def m2Fn_102__b13 : List UInt8 := [0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95]
theorem m2Fn_102__sz_c13 : m2Fn_102__c13.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c13 : m2Fn_102__b13 = (m2Fn_102__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c13 : m2Fn_102__c13.all validOpEncoding = true := by decide
def m2Fn_102__c14 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick]
private def m2Fn_102__b14 : List UInt8 := [0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79]
theorem m2Fn_102__sz_c14 : m2Fn_102__c14.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c14 : m2Fn_102__b14 = (m2Fn_102__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c14 : m2Fn_102__c14.all validOpEncoding = true := by decide
def m2Fn_102__c15 : Array Opcode := #[.opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd]
private def m2Fn_102__b15 : List UInt8 := [0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93]
theorem m2Fn_102__sz_c15 : m2Fn_102__c15.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c15 : m2Fn_102__b15 = (m2Fn_102__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c15 : m2Fn_102__c15.all validOpEncoding = true := by decide
def m2Fn_102__c16 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 3, .opPick]
private def m2Fn_102__b16 : List UInt8 := [0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79]
theorem m2Fn_102__sz_c16 : m2Fn_102__c16.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c16 : m2Fn_102__b16 = (m2Fn_102__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c16 : m2Fn_102__c16.all validOpEncoding = true := by decide
def m2Fn_102__c17 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17])]
private def m2Fn_102__b17 : List UInt8 := [0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17]
theorem m2Fn_102__sz_c17 : m2Fn_102__c17.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c17 : m2Fn_102__b17 = (m2Fn_102__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c17 : m2Fn_102__c17.all validOpEncoding = true := by decide
def m2Fn_102__c18 : Array Opcode := #[.opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul]
private def m2Fn_102__b18 : List UInt8 := [0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95]
theorem m2Fn_102__sz_c18 : m2Fn_102__c18.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c18 : m2Fn_102__b18 = (m2Fn_102__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c18 : m2Fn_102__c18.all validOpEncoding = true := by decide
def m2Fn_102__c19 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
private def m2Fn_102__b19 : List UInt8 := [0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x66, 0x8a, 0x01, 0x66, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d]
theorem m2Fn_102__sz_c19 : m2Fn_102__c19.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c19 : m2Fn_102__b19 = (m2Fn_102__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c19 : m2Fn_102__c19.all validOpEncoding = true := by decide
def m2Fn_102__c20 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def m2Fn_102__b20 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
theorem m2Fn_102__sz_c20 : m2Fn_102__c20.size = 7 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_102__enc_c20 : m2Fn_102__b20 = (m2Fn_102__c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_102__val_c20 : m2Fn_102__c20.all validOpEncoding = true := by decide
def m2Fn_102__t0_0 : Array Opcode := m2Fn_102__c0 ++ m2Fn_102__c1
theorem m2Fn_102__sz_t0_0 : m2Fn_102__t0_0.size = 80 := by simp [m2Fn_102__t0_0, m2Fn_102__sz_c0, m2Fn_102__sz_c1]
def m2Fn_102__t0_1 : Array Opcode := m2Fn_102__c2 ++ m2Fn_102__c3
theorem m2Fn_102__sz_t0_1 : m2Fn_102__t0_1.size = 80 := by simp [m2Fn_102__t0_1, m2Fn_102__sz_c2, m2Fn_102__sz_c3]
def m2Fn_102__t0_2 : Array Opcode := m2Fn_102__c4 ++ m2Fn_102__c5
theorem m2Fn_102__sz_t0_2 : m2Fn_102__t0_2.size = 80 := by simp [m2Fn_102__t0_2, m2Fn_102__sz_c4, m2Fn_102__sz_c5]
def m2Fn_102__t0_3 : Array Opcode := m2Fn_102__c6 ++ m2Fn_102__c7
theorem m2Fn_102__sz_t0_3 : m2Fn_102__t0_3.size = 80 := by simp [m2Fn_102__t0_3, m2Fn_102__sz_c6, m2Fn_102__sz_c7]
def m2Fn_102__t0_4 : Array Opcode := m2Fn_102__c8 ++ m2Fn_102__c9
theorem m2Fn_102__sz_t0_4 : m2Fn_102__t0_4.size = 80 := by simp [m2Fn_102__t0_4, m2Fn_102__sz_c8, m2Fn_102__sz_c9]
def m2Fn_102__t0_5 : Array Opcode := m2Fn_102__c10 ++ m2Fn_102__c11
theorem m2Fn_102__sz_t0_5 : m2Fn_102__t0_5.size = 80 := by simp [m2Fn_102__t0_5, m2Fn_102__sz_c10, m2Fn_102__sz_c11]
def m2Fn_102__t0_6 : Array Opcode := m2Fn_102__c12 ++ m2Fn_102__c13
theorem m2Fn_102__sz_t0_6 : m2Fn_102__t0_6.size = 80 := by simp [m2Fn_102__t0_6, m2Fn_102__sz_c12, m2Fn_102__sz_c13]
def m2Fn_102__t0_7 : Array Opcode := m2Fn_102__c14 ++ m2Fn_102__c15
theorem m2Fn_102__sz_t0_7 : m2Fn_102__t0_7.size = 80 := by simp [m2Fn_102__t0_7, m2Fn_102__sz_c14, m2Fn_102__sz_c15]
def m2Fn_102__t0_8 : Array Opcode := m2Fn_102__c16 ++ m2Fn_102__c17
theorem m2Fn_102__sz_t0_8 : m2Fn_102__t0_8.size = 80 := by simp [m2Fn_102__t0_8, m2Fn_102__sz_c16, m2Fn_102__sz_c17]
def m2Fn_102__t0_9 : Array Opcode := m2Fn_102__c18 ++ m2Fn_102__c19
theorem m2Fn_102__sz_t0_9 : m2Fn_102__t0_9.size = 80 := by simp [m2Fn_102__t0_9, m2Fn_102__sz_c18, m2Fn_102__sz_c19]
def m2Fn_102__t1_0 : Array Opcode := m2Fn_102__t0_0 ++ m2Fn_102__t0_1
theorem m2Fn_102__sz_t1_0 : m2Fn_102__t1_0.size = 160 := by simp [m2Fn_102__t1_0, m2Fn_102__sz_t0_0, m2Fn_102__sz_t0_1]
def m2Fn_102__t1_1 : Array Opcode := m2Fn_102__t0_2 ++ m2Fn_102__t0_3
theorem m2Fn_102__sz_t1_1 : m2Fn_102__t1_1.size = 160 := by simp [m2Fn_102__t1_1, m2Fn_102__sz_t0_2, m2Fn_102__sz_t0_3]
def m2Fn_102__t1_2 : Array Opcode := m2Fn_102__t0_4 ++ m2Fn_102__t0_5
theorem m2Fn_102__sz_t1_2 : m2Fn_102__t1_2.size = 160 := by simp [m2Fn_102__t1_2, m2Fn_102__sz_t0_4, m2Fn_102__sz_t0_5]
def m2Fn_102__t1_3 : Array Opcode := m2Fn_102__t0_6 ++ m2Fn_102__t0_7
theorem m2Fn_102__sz_t1_3 : m2Fn_102__t1_3.size = 160 := by simp [m2Fn_102__t1_3, m2Fn_102__sz_t0_6, m2Fn_102__sz_t0_7]
def m2Fn_102__t1_4 : Array Opcode := m2Fn_102__t0_8 ++ m2Fn_102__t0_9
theorem m2Fn_102__sz_t1_4 : m2Fn_102__t1_4.size = 160 := by simp [m2Fn_102__t1_4, m2Fn_102__sz_t0_8, m2Fn_102__sz_t0_9]
def m2Fn_102__t2_0 : Array Opcode := m2Fn_102__t1_0 ++ m2Fn_102__t1_1
theorem m2Fn_102__sz_t2_0 : m2Fn_102__t2_0.size = 320 := by simp [m2Fn_102__t2_0, m2Fn_102__sz_t1_0, m2Fn_102__sz_t1_1]
def m2Fn_102__t2_1 : Array Opcode := m2Fn_102__t1_2 ++ m2Fn_102__t1_3
theorem m2Fn_102__sz_t2_1 : m2Fn_102__t2_1.size = 320 := by simp [m2Fn_102__t2_1, m2Fn_102__sz_t1_2, m2Fn_102__sz_t1_3]
def m2Fn_102__t2_2 : Array Opcode := m2Fn_102__t1_4 ++ m2Fn_102__c20
theorem m2Fn_102__sz_t2_2 : m2Fn_102__t2_2.size = 167 := by simp [m2Fn_102__t2_2, m2Fn_102__sz_t1_4, m2Fn_102__sz_c20]
def m2Fn_102__t3_0 : Array Opcode := m2Fn_102__t2_0 ++ m2Fn_102__t2_1
theorem m2Fn_102__sz_t3_0 : m2Fn_102__t3_0.size = 640 := by simp [m2Fn_102__t3_0, m2Fn_102__sz_t2_0, m2Fn_102__sz_t2_1]
def m2Fn_102_Ops : Array Opcode := m2Fn_102__t3_0 ++ m2Fn_102__t2_2
theorem m2Fn_102_Ops_size : m2Fn_102_Ops.size = 807 := by simp [m2Fn_102_Ops, m2Fn_102__sz_t3_0, m2Fn_102__sz_t2_2]
private theorem m2Fn_102__toList_eq : m2Fn_102_Ops.toList = (m2Fn_102__c0.toList ++ m2Fn_102__c1.toList ++ m2Fn_102__c2.toList ++ m2Fn_102__c3.toList ++ m2Fn_102__c4.toList ++ m2Fn_102__c5.toList ++ m2Fn_102__c6.toList ++ m2Fn_102__c7.toList ++ m2Fn_102__c8.toList ++ m2Fn_102__c9.toList ++ m2Fn_102__c10.toList ++ m2Fn_102__c11.toList ++ m2Fn_102__c12.toList ++ m2Fn_102__c13.toList ++ m2Fn_102__c14.toList ++ m2Fn_102__c15.toList ++ m2Fn_102__c16.toList ++ m2Fn_102__c17.toList ++ m2Fn_102__c18.toList ++ m2Fn_102__c19.toList ++ m2Fn_102__c20.toList) := by
  simp only [m2Fn_102_Ops, m2Fn_102__t3_0, m2Fn_102__t2_2, m2Fn_102__t2_1, m2Fn_102__t2_0, m2Fn_102__t1_4, m2Fn_102__t1_3, m2Fn_102__t1_2, m2Fn_102__t1_1, m2Fn_102__t1_0, m2Fn_102__t0_9, m2Fn_102__t0_8, m2Fn_102__t0_7, m2Fn_102__t0_6, m2Fn_102__t0_5, m2Fn_102__t0_4, m2Fn_102__t0_3, m2Fn_102__t0_2, m2Fn_102__t0_1, m2Fn_102__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_102__body_eq : m2FnBody_102.data.toList = [m2Fn_102__b0, m2Fn_102__b1, m2Fn_102__b2, m2Fn_102__b3, m2Fn_102__b4, m2Fn_102__b5, m2Fn_102__b6, m2Fn_102__b7, m2Fn_102__b8, m2Fn_102__b9, m2Fn_102__b10, m2Fn_102__b11, m2Fn_102__b12, m2Fn_102__b13, m2Fn_102__b14, m2Fn_102__b15, m2Fn_102__b16, m2Fn_102__b17, m2Fn_102__b18, m2Fn_102__b19, m2Fn_102__b20].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_102.data.toList] [] [m2Fn_102__b0, m2Fn_102__b1, m2Fn_102__b2, m2Fn_102__b3, m2Fn_102__b4, m2Fn_102__b5, m2Fn_102__b6, m2Fn_102__b7, m2Fn_102__b8, m2Fn_102__b9, m2Fn_102__b10, m2Fn_102__b11, m2Fn_102__b12, m2Fn_102__b13, m2Fn_102__b14, m2Fn_102__b15, m2Fn_102__b16, m2Fn_102__b17, m2Fn_102__b18, m2Fn_102__b19, m2Fn_102__b20] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_102_Body : decodeBytecode m2FnBody_102 = some m2Fn_102_Ops := by
  have hval : m2Fn_102_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_102_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_102__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_102__val_c0, m2_toList_all_of_array_all m2Fn_102__val_c1, m2_toList_all_of_array_all m2Fn_102__val_c2, m2_toList_all_of_array_all m2Fn_102__val_c3, m2_toList_all_of_array_all m2Fn_102__val_c4, m2_toList_all_of_array_all m2Fn_102__val_c5, m2_toList_all_of_array_all m2Fn_102__val_c6, m2_toList_all_of_array_all m2Fn_102__val_c7, m2_toList_all_of_array_all m2Fn_102__val_c8, m2_toList_all_of_array_all m2Fn_102__val_c9, m2_toList_all_of_array_all m2Fn_102__val_c10, m2_toList_all_of_array_all m2Fn_102__val_c11, m2_toList_all_of_array_all m2Fn_102__val_c12, m2_toList_all_of_array_all m2Fn_102__val_c13, m2_toList_all_of_array_all m2Fn_102__val_c14, m2_toList_all_of_array_all m2Fn_102__val_c15, m2_toList_all_of_array_all m2Fn_102__val_c16, m2_toList_all_of_array_all m2Fn_102__val_c17, m2_toList_all_of_array_all m2Fn_102__val_c18, m2_toList_all_of_array_all m2Fn_102__val_c19, m2_toList_all_of_array_all m2Fn_102__val_c20, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_102_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_102.data.toList = (m2Fn_102_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_102__body_eq, m2Fn_102__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_102__enc_c0, m2Fn_102__enc_c1, m2Fn_102__enc_c2, m2Fn_102__enc_c3, m2Fn_102__enc_c4, m2Fn_102__enc_c5, m2Fn_102__enc_c6, m2Fn_102__enc_c7, m2Fn_102__enc_c8, m2Fn_102__enc_c9, m2Fn_102__enc_c10, m2Fn_102__enc_c11, m2Fn_102__enc_c12, m2Fn_102__enc_c13, m2Fn_102__enc_c14, m2Fn_102__enc_c15, m2Fn_102__enc_c16, m2Fn_102__enc_c17, m2Fn_102__enc_c18, m2Fn_102__enc_c19, m2Fn_102__enc_c20]
  exact decode_of_list_eq m2FnBody_102 m2Fn_102_Ops henc hval
theorem m2Fn_102__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[0 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c0[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_0]; omega)]
  unfold m2Fn_102__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_0]; omega)]
  unfold m2Fn_102__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_102__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[40 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c1[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_0]; omega)]
  unfold m2Fn_102__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_0]; omega)]
  unfold m2Fn_102__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c0]; omega)]
  simp only [m2Fn_102__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[80 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c2[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_0]; omega)]
  unfold m2Fn_102__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_0]; omega)]
  simp only [m2Fn_102__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_102__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c2]; omega)]
theorem m2Fn_102__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[120 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c3[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_0]; omega)]
  unfold m2Fn_102__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_0]; omega)]
  simp only [m2Fn_102__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_102__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c2]; omega)]
  simp only [m2Fn_102__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[160 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c4[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_0]; omega)]
  simp only [m2Fn_102__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_102__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_2]; omega)]
  unfold m2Fn_102__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c4]; omega)]
theorem m2Fn_102__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[200 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c5[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_0]; omega)]
  simp only [m2Fn_102__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_102__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_2]; omega)]
  unfold m2Fn_102__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c4]; omega)]
  simp only [m2Fn_102__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c6 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[240 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c6[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_0]; omega)]
  simp only [m2Fn_102__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_102__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_2]; omega)]
  simp only [m2Fn_102__sz_t0_2, show 80 + i - 80 = i by omega]
  unfold m2Fn_102__t0_3
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c6]; omega)]
theorem m2Fn_102__op_c7 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[280 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c7[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t2_0]; omega)]
  unfold m2Fn_102__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_0]; omega)]
  simp only [m2Fn_102__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold m2Fn_102__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_2]; omega)]
  simp only [m2Fn_102__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_102__t0_3
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c6]; omega)]
  simp only [m2Fn_102__sz_c6, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c8 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[320 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c8[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 320 + i - 320 = i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_2]; omega)]
  unfold m2Fn_102__t1_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_4]; omega)]
  unfold m2Fn_102__t0_4
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c8]; omega)]
theorem m2Fn_102__op_c9 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[360 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c9[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 360 + i - 320 = 40 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_2]; omega)]
  unfold m2Fn_102__t1_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_4]; omega)]
  unfold m2Fn_102__t0_4
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c8]; omega)]
  simp only [m2Fn_102__sz_c8, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c10 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[400 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c10[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 400 + i - 320 = 80 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_2]; omega)]
  unfold m2Fn_102__t1_2
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_4]; omega)]
  simp only [m2Fn_102__sz_t0_4, show 80 + i - 80 = i by omega]
  unfold m2Fn_102__t0_5
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c10]; omega)]
theorem m2Fn_102__op_c11 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[440 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c11[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 440 + i - 320 = 120 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_2]; omega)]
  unfold m2Fn_102__t1_2
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_4]; omega)]
  simp only [m2Fn_102__sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_102__t0_5
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c10]; omega)]
  simp only [m2Fn_102__sz_c10, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c12 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[480 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c12[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 480 + i - 320 = 160 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_2]; omega)]
  simp only [m2Fn_102__sz_t1_2, show 160 + i - 160 = i by omega]
  unfold m2Fn_102__t1_3
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_6]; omega)]
  unfold m2Fn_102__t0_6
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c12]; omega)]
theorem m2Fn_102__op_c13 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[520 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c13[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 520 + i - 320 = 200 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_2]; omega)]
  simp only [m2Fn_102__sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_102__t1_3
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_6]; omega)]
  unfold m2Fn_102__t0_6
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c12]; omega)]
  simp only [m2Fn_102__sz_c12, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c14 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[560 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c14[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 560 + i - 320 = 240 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_2]; omega)]
  simp only [m2Fn_102__sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_102__t1_3
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_6]; omega)]
  simp only [m2Fn_102__sz_t0_6, show 80 + i - 80 = i by omega]
  unfold m2Fn_102__t0_7
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c14]; omega)]
theorem m2Fn_102__op_c15 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[600 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c15[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t3_0]; omega)]
  unfold m2Fn_102__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t2_0]; omega)]
  simp only [m2Fn_102__sz_t2_0, show 600 + i - 320 = 280 + i by omega]
  unfold m2Fn_102__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_2]; omega)]
  simp only [m2Fn_102__sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold m2Fn_102__t1_3
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_6]; omega)]
  simp only [m2Fn_102__sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_102__t0_7
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c14]; omega)]
  simp only [m2Fn_102__sz_c14, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c16 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[640 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c16[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t3_0]; omega)]
  simp only [m2Fn_102__sz_t3_0, show 640 + i - 640 = i by omega]
  unfold m2Fn_102__t2_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_4]; omega)]
  unfold m2Fn_102__t1_4
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_8]; omega)]
  unfold m2Fn_102__t0_8
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c16]; omega)]
theorem m2Fn_102__op_c17 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[680 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c17[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t3_0]; omega)]
  simp only [m2Fn_102__sz_t3_0, show 680 + i - 640 = 40 + i by omega]
  unfold m2Fn_102__t2_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_4]; omega)]
  unfold m2Fn_102__t1_4
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t0_8]; omega)]
  unfold m2Fn_102__t0_8
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c16]; omega)]
  simp only [m2Fn_102__sz_c16, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c18 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[720 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c18[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t3_0]; omega)]
  simp only [m2Fn_102__sz_t3_0, show 720 + i - 640 = 80 + i by omega]
  unfold m2Fn_102__t2_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_4]; omega)]
  unfold m2Fn_102__t1_4
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_8]; omega)]
  simp only [m2Fn_102__sz_t0_8, show 80 + i - 80 = i by omega]
  unfold m2Fn_102__t0_9
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_c18]; omega)]
theorem m2Fn_102__op_c19 (i : Nat) (hi : i < 40) :
    m2Fn_102_Ops[760 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c19[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t3_0]; omega)]
  simp only [m2Fn_102__sz_t3_0, show 760 + i - 640 = 120 + i by omega]
  unfold m2Fn_102__t2_2
  rw [Array.getElem_append_left (by rw [m2Fn_102__sz_t1_4]; omega)]
  unfold m2Fn_102__t1_4
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t0_8]; omega)]
  simp only [m2Fn_102__sz_t0_8, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_102__t0_9
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_c18]; omega)]
  simp only [m2Fn_102__sz_c18, show 40 + i - 40 = i by omega]
theorem m2Fn_102__op_c20 (i : Nat) (hi : i < 7) :
    m2Fn_102_Ops[800 + i]'(by rw [m2Fn_102_Ops_size]; omega) = m2Fn_102__c20[i]'hi := by
  unfold m2Fn_102_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t3_0]; omega)]
  simp only [m2Fn_102__sz_t3_0, show 800 + i - 640 = 160 + i by omega]
  unfold m2Fn_102__t2_2
  rw [Array.getElem_append_right (by rw [m2Fn_102__sz_t1_4]; omega)]
  simp only [m2Fn_102__sz_t1_4, show 160 + i - 160 = i by omega]
abbrev m2FnOps_102 := m2Fn_102_Ops
abbrev m2FnOps_102_size := m2Fn_102_Ops_size
abbrev decode_m2FnBody_102 := decode_m2Fn_102_Body
def m2Fn_103__c0 : Array Opcode := #[.opSize, .opSmallInt 4, .opPick, .opNumEqualVerify, .opToAltStack, .opSize, .opDup, .opSmallInt 4, .opMod, .opNot, .opVerify, .opSmallInt 2, .opRShiftNum, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .opDup, .opSmallInt 4, .opPick, .opLessThanOrEqual, .opVerify, .op1Negate, .opSmallInt 2, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 3, .opRoll, .opGreaterThan, .opVerify, .opSwap, .opSize, .opNot]
private def m2Fn_103__b0 : List UInt8 := [0x82, 0x54, 0x79, 0x9d, 0x6b, 0x82, 0x76, 0x54, 0x97, 0x91, 0x69, 0x52, 0x8e, 0x76, 0x00, 0xa0, 0x69, 0x76, 0x54, 0x79, 0xa1, 0x69, 0x4f, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x53, 0x7a, 0xa0, 0x69, 0x7c, 0x82, 0x91]
theorem m2Fn_103__sz_c0 : m2Fn_103__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_103__enc_c0 : m2Fn_103__b0 = (m2Fn_103__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_103__val_c0 : m2Fn_103__c0.all validOpEncoding = true := by decide
def m2Fn_103__c1 : Array Opcode := #[.opUntil, .opDrop, .opSmallInt 3, .opPick, .opLessThan, .opVerify, .opSmallInt 3, .opRoll, .opDrop, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]), .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opDrop, .opSmallInt 5, .opPick, .opSmallInt 2, .opCat, .opOver, .opSmallInt 1, .opNum2Bin, .opCat, .opSha256, .opDup, .opToAltStack, .opBegin, .opFromAltStack, .opFromAltStack, .opSize, .opIf, .opSmallInt 1, .opSplit, .opToAltStack, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 5]
private def m2Fn_103__b1 : List UInt8 := [0x66, 0x75, 0x53, 0x79, 0x9f, 0x69, 0x53, 0x7a, 0x75, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x65, 0x75, 0x55, 0x79, 0x52, 0x7e, 0x78, 0x51, 0x80, 0x7e, 0xa8, 0x76, 0x6b, 0x65, 0x6c, 0x6c, 0x82, 0x63, 0x51, 0x7f, 0x6b, 0x7c, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x55]
theorem m2Fn_103__sz_c1 : m2Fn_103__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_103__enc_c1 : m2Fn_103__b1 = (m2Fn_103__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_103__val_c1 : m2Fn_103__c1.all validOpEncoding = true := by decide
def m2Fn_103__c2 : Array Opcode := #[.opPick, .opLessThan, .opVerify, .opSwap, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 7, .opPick, .opMod, .opSmallInt 6, .opPick, .opSmallInt 3, .opPick, .opSmallInt 2, .opLShiftNum, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opNumEqualVerify, .opSwap, .opSmallInt 1, .opSwap, .opLShiftNum, .opSmallInt 4, .opNum2Bin, .opSmallInt 3, .opRoll, .opOr, .opRot, .opRot, .opElse]
private def m2Fn_103__b2 : List UInt8 := [0x79, 0x9f, 0x69, 0x7c, 0x54, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x57, 0x79, 0x97, 0x56, 0x79, 0x53, 0x79, 0x52, 0x8d, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x9d, 0x7c, 0x51, 0x7c, 0x8d, 0x54, 0x80, 0x53, 0x7a, 0x85, 0x7b, 0x7b, 0x67]
theorem m2Fn_103__sz_c2 : m2Fn_103__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_103__enc_c2 : m2Fn_103__b2 = (m2Fn_103__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_103__val_c2 : m2Fn_103__c2.all validOpEncoding = true := by decide
def m2Fn_103__c3 : Array Opcode := #[.opToAltStack, .opToAltStack, .opDrop, .push .op0 ByteArray.empty, .opEndIf, .opSize, .opNot, .opUntil, .opDrop, .op1Add, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 1, .opRot, .opLShiftNum, .op1Sub, .opNumEqualVerify, .op2Drop, .opDrop, .opFromAltStack]
private def m2Fn_103__b3 : List UInt8 := [0x6b, 0x6b, 0x75, 0x00, 0x68, 0x82, 0x91, 0x66, 0x75, 0x8b, 0x6c, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x51, 0x7b, 0x8d, 0x8c, 0x9d, 0x6d, 0x75, 0x6c]
theorem m2Fn_103__sz_c3 : m2Fn_103__c3.size = 32 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_103__enc_c3 : m2Fn_103__b3 = (m2Fn_103__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_103__val_c3 : m2Fn_103__c3.all validOpEncoding = true := by decide
def m2Fn_103__t0_0 : Array Opcode := m2Fn_103__c0 ++ m2Fn_103__c1
theorem m2Fn_103__sz_t0_0 : m2Fn_103__t0_0.size = 80 := by simp [m2Fn_103__t0_0, m2Fn_103__sz_c0, m2Fn_103__sz_c1]
def m2Fn_103__t0_1 : Array Opcode := m2Fn_103__c2 ++ m2Fn_103__c3
theorem m2Fn_103__sz_t0_1 : m2Fn_103__t0_1.size = 72 := by simp [m2Fn_103__t0_1, m2Fn_103__sz_c2, m2Fn_103__sz_c3]
def m2Fn_103_Ops : Array Opcode := m2Fn_103__t0_0 ++ m2Fn_103__t0_1
theorem m2Fn_103_Ops_size : m2Fn_103_Ops.size = 152 := by simp [m2Fn_103_Ops, m2Fn_103__sz_t0_0, m2Fn_103__sz_t0_1]
private theorem m2Fn_103__toList_eq : m2Fn_103_Ops.toList = (m2Fn_103__c0.toList ++ m2Fn_103__c1.toList ++ m2Fn_103__c2.toList ++ m2Fn_103__c3.toList) := by
  simp only [m2Fn_103_Ops, m2Fn_103__t0_1, m2Fn_103__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_103__body_eq : m2FnBody_103.data.toList = [m2Fn_103__b0, m2Fn_103__b1, m2Fn_103__b2, m2Fn_103__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_103.data.toList] [] [m2Fn_103__b0, m2Fn_103__b1, m2Fn_103__b2, m2Fn_103__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_103_Body : decodeBytecode m2FnBody_103 = some m2Fn_103_Ops := by
  have hval : m2Fn_103_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_103_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_103__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_103__val_c0, m2_toList_all_of_array_all m2Fn_103__val_c1, m2_toList_all_of_array_all m2Fn_103__val_c2, m2_toList_all_of_array_all m2Fn_103__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_103_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_103.data.toList = (m2Fn_103_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_103__body_eq, m2Fn_103__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_103__enc_c0, m2Fn_103__enc_c1, m2Fn_103__enc_c2, m2Fn_103__enc_c3]
  exact decode_of_list_eq m2FnBody_103 m2Fn_103_Ops henc hval
theorem m2Fn_103__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_103_Ops[0 + i]'(by rw [m2Fn_103_Ops_size]; omega) = m2Fn_103__c0[i]'hi := by
  unfold m2Fn_103_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_103__sz_t0_0]; omega)]
  unfold m2Fn_103__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_103__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_103__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_103_Ops[40 + i]'(by rw [m2Fn_103_Ops_size]; omega) = m2Fn_103__c1[i]'hi := by
  unfold m2Fn_103_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_103__sz_t0_0]; omega)]
  unfold m2Fn_103__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_103__sz_c0]; omega)]
  simp only [m2Fn_103__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_103__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_103_Ops[80 + i]'(by rw [m2Fn_103_Ops_size]; omega) = m2Fn_103__c2[i]'hi := by
  unfold m2Fn_103_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_103__sz_t0_0]; omega)]
  simp only [m2Fn_103__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_103__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_103__sz_c2]; omega)]
theorem m2Fn_103__op_c3 (i : Nat) (hi : i < 32) :
    m2Fn_103_Ops[120 + i]'(by rw [m2Fn_103_Ops_size]; omega) = m2Fn_103__c3[i]'hi := by
  unfold m2Fn_103_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_103__sz_t0_0]; omega)]
  simp only [m2Fn_103__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_103__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_103__sz_c2]; omega)]
  simp only [m2Fn_103__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_103 := m2Fn_103_Ops
abbrev m2FnOps_103_size := m2Fn_103_Ops_size
abbrev decode_m2FnBody_103 := decode_m2Fn_103_Body
def m2FnOps_104 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opInvoke, .opRot, .opSmallInt 8, .opInvoke, .opRot, .opSmallInt 8, .opInvoke, .opRot]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_104 : decodeBytecode m2FnBody_104 = some m2FnOps_104 :=
  decode_direct_small m2FnBody_104 m2FnOps_104 (by decide) (by decide)
theorem m2FnOps_104_size : m2FnOps_104.size = 13 := rfl
def m2FnOps_105 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_105 : decodeBytecode m2FnBody_105 = some m2FnOps_105 :=
  decode_direct_small m2FnBody_105 m2FnOps_105 (by decide) (by decide)
theorem m2FnOps_105_size : m2FnOps_105.size = 22 := rfl
def m2FnOps_106 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack, .opSmallInt 8, .opSplit, .opDrop, .opFromAltStack, .opCat, .opFromAltStack, .opCat]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_106 : decodeBytecode m2FnBody_106 = some m2FnOps_106 :=
  decode_direct_small m2FnBody_106 m2FnOps_106 (by decide) (by decide)
theorem m2FnOps_106_size : m2FnOps_106.size = 21 := rfl
def m2FnOps_107 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opAdd, .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_107 : decodeBytecode m2FnBody_107 = some m2FnOps_107 :=
  decode_direct_small m2FnBody_107 m2FnOps_107 (by decide) (by decide)
theorem m2FnOps_107_size : m2FnOps_107.size = 8 := rfl
def m2FnOps_108 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_108 : decodeBytecode m2FnBody_108 = some m2FnOps_108 :=
  decode_direct_small m2FnBody_108 m2FnOps_108 (by decide) (by decide)
theorem m2FnOps_108_size : m2FnOps_108.size = 3 := rfl
def m2FnOps_109 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .op1Add, .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_109 : decodeBytecode m2FnBody_109 = some m2FnOps_109 :=
  decode_direct_small m2FnBody_109 m2FnOps_109 (by decide) (by decide)
theorem m2FnOps_109_size : m2FnOps_109.size = 7 := rfl
def m2FnOps_110 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_110 : decodeBytecode m2FnBody_110 = some m2FnOps_110 :=
  decode_direct_small m2FnBody_110 m2FnOps_110 (by decide) (by decide)
theorem m2FnOps_110_size : m2FnOps_110.size = 30 := rfl
def m2FnOps_111 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_111 : decodeBytecode m2FnBody_111 = some m2FnOps_111 :=
  decode_direct_small m2FnBody_111 m2FnOps_111 (by decide) (by decide)
theorem m2FnOps_111_size : m2FnOps_111.size = 8 := rfl
def m2FnOps_112 : Array Opcode := #[.opSmallInt 3, .opRoll, .op1Sub, .opSmallInt 4, .opRoll, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 5, .opRoll, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opRot, .opSwap, .opUntil, .opNip, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_112 : decodeBytecode m2FnBody_112 = some m2FnOps_112 :=
  decode_direct_small m2FnBody_112 m2FnOps_112 (by decide) (by decide)
theorem m2FnOps_112_size : m2FnOps_112.size = 33 := rfl
def m2FnOps_113 : Array Opcode := #[.opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSmallInt 9, .opInvoke, .opBegin, .opSwap, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSmallInt 9, .opInvoke, .opRot, .opSmallInt 4, .opLShiftNum, .opAdd, .opOver, .opSize, .opNip, .opNot, .opUntil, .opNip, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_113 : decodeBytecode m2FnBody_113 = some m2FnOps_113 :=
  decode_direct_small m2FnBody_113 m2FnOps_113 (by decide) (by decide)
theorem m2FnOps_113_size : m2FnOps_113.size = 31 := rfl
def m2FnOps_114 : Array Opcode := #[.opSmallInt 3, .opPick, .opSmallInt 3, .opSmallInt 2, .opInvoke, .opToAltStack, .opSmallInt 1, .opPick, .opSmallInt 1, .opSmallInt 2, .opInvoke, .opToAltStack, .opSmallInt 5, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSwap, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .opFromAltStack, .op2Dup, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opRot, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opRot, .opRot, .opSmallInt 13, .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_114 : decodeBytecode m2FnBody_114 = some m2FnOps_114 :=
  decode_direct_small m2FnBody_114 m2FnOps_114 (by decide) (by decide)
theorem m2FnOps_114_size : m2FnOps_114.size = 34 := rfl
def m2Fn_115__c0 : Array Opcode := #[.opToAltStack, .opOver, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opOver, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .op2Dup, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 12, .opInvoke, .opDrop, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opDup, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 12, .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 12, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 12, .opInvoke, .opSmallInt 5, .opPick]
private def m2Fn_115__b0 : List UInt8 := [0x6b, 0x78, 0x01, 0x2f, 0x8a, 0x78, 0x01, 0x2f, 0x8a, 0x6e, 0x01, 0x12, 0x8a, 0x53, 0x79, 0x5c, 0x8a, 0x75, 0x5c, 0x8a, 0x01, 0x39, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x76, 0x01, 0x2f, 0x8a, 0x52, 0x79, 0x5c, 0x8a, 0x53, 0x79, 0x5c, 0x8a, 0x54, 0x79, 0x5c, 0x8a, 0x55, 0x79]
theorem m2Fn_115__sz_c0 : m2Fn_115__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_115__enc_c0 : m2Fn_115__b0 = (m2Fn_115__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_115__val_c0 : m2Fn_115__c0.all validOpEncoding = true := by decide
def m2Fn_115__c1 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSwap, .opSmallInt 12, .opInvoke, .opSwap, .opSmallInt 12, .opInvoke, .opSwap, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def m2Fn_115__b1 : List UInt8 := [0x7c, 0x01, 0x12, 0x8a, 0x7c, 0x5c, 0x8a, 0x7c, 0x5c, 0x8a, 0x7c, 0x5c, 0x8a, 0x01, 0x12, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c]
theorem m2Fn_115__sz_c1 : m2Fn_115__c1.size = 22 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_115__enc_c1 : m2Fn_115__b1 = (m2Fn_115__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_115__val_c1 : m2Fn_115__c1.all validOpEncoding = true := by decide
def m2Fn_115_Ops : Array Opcode := m2Fn_115__c0 ++ m2Fn_115__c1
theorem m2Fn_115_Ops_size : m2Fn_115_Ops.size = 62 := by simp [m2Fn_115_Ops, m2Fn_115__sz_c0, m2Fn_115__sz_c1]
private theorem m2Fn_115__toList_eq : m2Fn_115_Ops.toList = (m2Fn_115__c0.toList ++ m2Fn_115__c1.toList) := by
  simp only [m2Fn_115_Ops, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_115__body_eq : m2FnBody_115.data.toList = [m2Fn_115__b0, m2Fn_115__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_115.data.toList] [] [m2Fn_115__b0, m2Fn_115__b1] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_115_Body : decodeBytecode m2FnBody_115 = some m2Fn_115_Ops := by
  have hval : m2Fn_115_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_115_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_115__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_115__val_c0, m2_toList_all_of_array_all m2Fn_115__val_c1, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_115_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_115.data.toList = (m2Fn_115_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_115__body_eq, m2Fn_115__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_115__enc_c0, m2Fn_115__enc_c1]
  exact decode_of_list_eq m2FnBody_115 m2Fn_115_Ops henc hval
theorem m2Fn_115__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_115_Ops[0 + i]'(by rw [m2Fn_115_Ops_size]; omega) = m2Fn_115__c0[i]'hi := by
  unfold m2Fn_115_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_115__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_115__op_c1 (i : Nat) (hi : i < 22) :
    m2Fn_115_Ops[40 + i]'(by rw [m2Fn_115_Ops_size]; omega) = m2Fn_115__c1[i]'hi := by
  unfold m2Fn_115_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_115__sz_c0]; omega)]
  simp only [m2Fn_115__sz_c0, show 40 + i - 40 = i by omega]
abbrev m2FnOps_115 := m2Fn_115_Ops
abbrev m2FnOps_115_size := m2Fn_115_Ops_size
abbrev decode_m2FnBody_115 := decode_m2Fn_115_Body
def m2FnOps_116 : Array Opcode := #[.opSwap, .opSmallInt 9, .opInvoke, .opSwap, .opSmallInt 1, .opRot, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opOver, .opDup, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_116 : decodeBytecode m2FnBody_116 = some m2FnOps_116 :=
  decode_direct_small m2FnBody_116 m2FnOps_116 (by decide) (by decide)
theorem m2FnOps_116_size : m2FnOps_116.size = 26 := rfl
def m2Fn_117__c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .opSmallInt 7, .opPick, .opIf, .opSwap, .opSmallInt 8, .opSplit, .opRot, .opRot, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opEndIf, .opSmallInt 10, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 5, .opInvoke, .opFromAltStack, .opSwap]
private def m2Fn_117__b0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x01, 0x30, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x57, 0x79, 0x63, 0x7c, 0x58, 0x7f, 0x7b, 0x7b, 0x58, 0x79, 0x01, 0x51, 0x8a, 0x68, 0x5a, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x55, 0x8a, 0x6c, 0x7c]
theorem m2Fn_117__sz_c0 : m2Fn_117__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_117__enc_c0 : m2Fn_117__b0 = (m2Fn_117__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_117__val_c0 : m2Fn_117__c0.all validOpEncoding = true := by decide
def m2Fn_117__c1 : Array Opcode := #[.opCat, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick]
private def m2Fn_117__b1 : List UInt8 := [0x7e, 0x6b, 0x6b, 0x6b, 0x6b, 0x7b, 0x01, 0x18, 0x7f, 0x51, 0x8a, 0x53, 0x7a, 0x51, 0x8a, 0x5a, 0x7a, 0x5a, 0x7a, 0x5a, 0x7a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x57, 0x8a, 0x01, 0x50, 0x8a, 0x58, 0x79, 0x58, 0x79]
theorem m2Fn_117__sz_c1 : m2Fn_117__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_117__enc_c1 : m2Fn_117__b1 = (m2Fn_117__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_117__val_c1 : m2Fn_117__c1.all validOpEncoding = true := by decide
def m2Fn_117__c2 : Array Opcode := #[.opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5]
private def m2Fn_117__b2 : List UInt8 := [0x58, 0x79, 0x01, 0x50, 0x8a, 0x6c, 0x6c, 0x6c, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x6b, 0x6b, 0x6b, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x53, 0x8a, 0x57, 0x8a, 0x6c, 0x6c, 0x6c, 0x53, 0x8a, 0x57, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55]
theorem m2Fn_117__sz_c2 : m2Fn_117__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_117__enc_c2 : m2Fn_117__b2 = (m2Fn_117__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_117__val_c2 : m2Fn_117__c2.all validOpEncoding = true := by decide
def m2Fn_117__c3 : Array Opcode := #[.opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 6, .opRoll, .opDrop, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def m2Fn_117__b3 : List UInt8 := [0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x56, 0x7a, 0x75, 0x55, 0x7a, 0x75, 0x6c]
theorem m2Fn_117__sz_c3 : m2Fn_117__c3.size = 18 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_117__enc_c3 : m2Fn_117__b3 = (m2Fn_117__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_117__val_c3 : m2Fn_117__c3.all validOpEncoding = true := by decide
def m2Fn_117__t0_0 : Array Opcode := m2Fn_117__c0 ++ m2Fn_117__c1
theorem m2Fn_117__sz_t0_0 : m2Fn_117__t0_0.size = 80 := by simp [m2Fn_117__t0_0, m2Fn_117__sz_c0, m2Fn_117__sz_c1]
def m2Fn_117__t0_1 : Array Opcode := m2Fn_117__c2 ++ m2Fn_117__c3
theorem m2Fn_117__sz_t0_1 : m2Fn_117__t0_1.size = 58 := by simp [m2Fn_117__t0_1, m2Fn_117__sz_c2, m2Fn_117__sz_c3]
def m2Fn_117_Ops : Array Opcode := m2Fn_117__t0_0 ++ m2Fn_117__t0_1
theorem m2Fn_117_Ops_size : m2Fn_117_Ops.size = 138 := by simp [m2Fn_117_Ops, m2Fn_117__sz_t0_0, m2Fn_117__sz_t0_1]
private theorem m2Fn_117__toList_eq : m2Fn_117_Ops.toList = (m2Fn_117__c0.toList ++ m2Fn_117__c1.toList ++ m2Fn_117__c2.toList ++ m2Fn_117__c3.toList) := by
  simp only [m2Fn_117_Ops, m2Fn_117__t0_1, m2Fn_117__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_117__body_eq : m2FnBody_117.data.toList = [m2Fn_117__b0, m2Fn_117__b1, m2Fn_117__b2, m2Fn_117__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_117.data.toList] [] [m2Fn_117__b0, m2Fn_117__b1, m2Fn_117__b2, m2Fn_117__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_117_Body : decodeBytecode m2FnBody_117 = some m2Fn_117_Ops := by
  have hval : m2Fn_117_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_117_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_117__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_117__val_c0, m2_toList_all_of_array_all m2Fn_117__val_c1, m2_toList_all_of_array_all m2Fn_117__val_c2, m2_toList_all_of_array_all m2Fn_117__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_117_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_117.data.toList = (m2Fn_117_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_117__body_eq, m2Fn_117__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_117__enc_c0, m2Fn_117__enc_c1, m2Fn_117__enc_c2, m2Fn_117__enc_c3]
  exact decode_of_list_eq m2FnBody_117 m2Fn_117_Ops henc hval
theorem m2Fn_117__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_117_Ops[0 + i]'(by rw [m2Fn_117_Ops_size]; omega) = m2Fn_117__c0[i]'hi := by
  unfold m2Fn_117_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_117__sz_t0_0]; omega)]
  unfold m2Fn_117__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_117__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_117__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_117_Ops[40 + i]'(by rw [m2Fn_117_Ops_size]; omega) = m2Fn_117__c1[i]'hi := by
  unfold m2Fn_117_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_117__sz_t0_0]; omega)]
  unfold m2Fn_117__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_117__sz_c0]; omega)]
  simp only [m2Fn_117__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_117__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_117_Ops[80 + i]'(by rw [m2Fn_117_Ops_size]; omega) = m2Fn_117__c2[i]'hi := by
  unfold m2Fn_117_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_117__sz_t0_0]; omega)]
  simp only [m2Fn_117__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_117__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_117__sz_c2]; omega)]
theorem m2Fn_117__op_c3 (i : Nat) (hi : i < 18) :
    m2Fn_117_Ops[120 + i]'(by rw [m2Fn_117_Ops_size]; omega) = m2Fn_117__c3[i]'hi := by
  unfold m2Fn_117_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_117__sz_t0_0]; omega)]
  simp only [m2Fn_117__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_117__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_117__sz_c2]; omega)]
  simp only [m2Fn_117__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_117 := m2Fn_117_Ops
abbrev m2FnOps_117_size := m2Fn_117_Ops_size
abbrev decode_m2FnBody_117 := decode_m2Fn_117_Body
def m2Fn_118__c0 : Array Opcode := #[.opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opToAltStack, .opRot, .opOver, .opSmallInt 14, .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 5, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opSwap, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18])]
private def m2Fn_118__b0 : List UInt8 := [0x52, 0x7a, 0x01, 0x48, 0x7f, 0x6b, 0x7b, 0x78, 0x5e, 0x8a, 0x5a, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x55, 0x8a, 0x6b, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x7c, 0x6b, 0x7c, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x8a, 0x6b, 0x01, 0x18, 0x8a, 0x6b, 0x01, 0x18]
theorem m2Fn_118__sz_c0 : m2Fn_118__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_118__enc_c0 : m2Fn_118__b0 = (m2Fn_118__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_118__val_c0 : m2Fn_118__c0.all validOpEncoding = true := by decide
def m2Fn_118__c1 : Array Opcode := #[.opInvoke, .opFromAltStack, .opFromAltStack, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 2, .opLShiftNum, .opAdd, .opSmallInt 3, .opPick, .opDup, .opAdd, .opSub, .opSmallInt 2, .opPick, .opSub, .opSmallInt 1, .opPick, .opSub, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .opAdd, .opRot, .opDup, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opFromAltStack]
private def m2Fn_118__b1 : List UInt8 := [0x8a, 0x6c, 0x6c, 0x54, 0x7a, 0x01, 0x16, 0x8a, 0x52, 0x8d, 0x93, 0x53, 0x79, 0x76, 0x93, 0x94, 0x52, 0x79, 0x94, 0x51, 0x79, 0x94, 0x6b, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x6c, 0x93, 0x7b, 0x76, 0x6b, 0x01, 0x39, 0x8a, 0x93, 0x6c]
theorem m2Fn_118__sz_c1 : m2Fn_118__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_118__enc_c1 : m2Fn_118__b1 = (m2Fn_118__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_118__val_c1 : m2Fn_118__c1.all validOpEncoding = true := by decide
def m2Fn_118__c2 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 4, .opRoll]
private def m2Fn_118__b2 : List UInt8 := [0x6c, 0x6c, 0x6c, 0x52, 0x7a, 0x54, 0x7a, 0x53, 0x7a, 0x54, 0x7a]
theorem m2Fn_118__sz_c2 : m2Fn_118__c2.size = 11 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_118__enc_c2 : m2Fn_118__b2 = (m2Fn_118__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_118__val_c2 : m2Fn_118__c2.all validOpEncoding = true := by decide
def m2Fn_118__t0_0 : Array Opcode := m2Fn_118__c0 ++ m2Fn_118__c1
theorem m2Fn_118__sz_t0_0 : m2Fn_118__t0_0.size = 80 := by simp [m2Fn_118__t0_0, m2Fn_118__sz_c0, m2Fn_118__sz_c1]
def m2Fn_118_Ops : Array Opcode := m2Fn_118__t0_0 ++ m2Fn_118__c2
theorem m2Fn_118_Ops_size : m2Fn_118_Ops.size = 91 := by simp [m2Fn_118_Ops, m2Fn_118__sz_t0_0, m2Fn_118__sz_c2]
private theorem m2Fn_118__toList_eq : m2Fn_118_Ops.toList = (m2Fn_118__c0.toList ++ m2Fn_118__c1.toList ++ m2Fn_118__c2.toList) := by
  simp only [m2Fn_118_Ops, m2Fn_118__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_118__body_eq : m2FnBody_118.data.toList = [m2Fn_118__b0, m2Fn_118__b1, m2Fn_118__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_118.data.toList] [] [m2Fn_118__b0, m2Fn_118__b1, m2Fn_118__b2] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_118_Body : decodeBytecode m2FnBody_118 = some m2Fn_118_Ops := by
  have hval : m2Fn_118_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_118_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_118__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_118__val_c0, m2_toList_all_of_array_all m2Fn_118__val_c1, m2_toList_all_of_array_all m2Fn_118__val_c2, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_118_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_118.data.toList = (m2Fn_118_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_118__body_eq, m2Fn_118__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_118__enc_c0, m2Fn_118__enc_c1, m2Fn_118__enc_c2]
  exact decode_of_list_eq m2FnBody_118 m2Fn_118_Ops henc hval
theorem m2Fn_118__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_118_Ops[0 + i]'(by rw [m2Fn_118_Ops_size]; omega) = m2Fn_118__c0[i]'hi := by
  unfold m2Fn_118_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_118__sz_t0_0]; omega)]
  unfold m2Fn_118__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_118__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_118__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_118_Ops[40 + i]'(by rw [m2Fn_118_Ops_size]; omega) = m2Fn_118__c1[i]'hi := by
  unfold m2Fn_118_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_118__sz_t0_0]; omega)]
  unfold m2Fn_118__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_118__sz_c0]; omega)]
  simp only [m2Fn_118__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_118__op_c2 (i : Nat) (hi : i < 11) :
    m2Fn_118_Ops[80 + i]'(by rw [m2Fn_118_Ops_size]; omega) = m2Fn_118__c2[i]'hi := by
  unfold m2Fn_118_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_118__sz_t0_0]; omega)]
  simp only [m2Fn_118__sz_t0_0, show 80 + i - 80 = i by omega]
abbrev m2FnOps_118 := m2Fn_118_Ops
abbrev m2FnOps_118_size := m2Fn_118_Ops_size
abbrev decode_m2FnBody_118 := decode_m2Fn_118_Body
def m2Fn_119__c0 : Array Opcode := #[.opToAltStack, .opSwap, .opToAltStack, .opSwap, .opSmallInt 3, .opRoll, .opSize, .push (.direct 1) (ByteArray.mk #[0x60]), .opSub, .opSplit, .opToAltStack, .opRot, .opToAltStack, .opRot, .opRot, .opSmallInt 1, .opToAltStack, .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x7e]), .opInvoke, .opSwap, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opToAltStack, .opSmallInt 2]
private def m2Fn_119__b0 : List UInt8 := [0x6b, 0x7c, 0x6b, 0x7c, 0x53, 0x7a, 0x82, 0x01, 0x60, 0x94, 0x7f, 0x6b, 0x7b, 0x6b, 0x7b, 0x7b, 0x51, 0x6b, 0x00, 0x6b, 0x65, 0x01, 0x7e, 0x8a, 0x7c, 0x6c, 0x7c, 0x7e, 0x6b, 0x6c, 0x6c, 0x6c, 0x01, 0x29, 0x8a, 0x53, 0x7a, 0x01, 0x4d, 0x8a, 0x01, 0x12, 0x8a, 0x6b, 0x52]
theorem m2Fn_119__sz_c0 : m2Fn_119__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_119__enc_c0 : m2Fn_119__b0 = (m2Fn_119__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_119__val_c0 : m2Fn_119__c0.all validOpEncoding = true := by decide
def m2Fn_119__c1 : Array Opcode := #[.opPick, .opSize, .opNip, .opNot, .opUntil, .opRot, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opDrop, .opFromAltStack, .opFromAltStack, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 4, .opRoll, .opSmallInt 2, .opPick, .opSmallInt 14, .opInvoke, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 2, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 5]
private def m2Fn_119__b1 : List UInt8 := [0x79, 0x82, 0x77, 0x91, 0x66, 0x7b, 0x75, 0x6c, 0x6c, 0x6c, 0x75, 0x6c, 0x6c, 0x53, 0x7a, 0x6b, 0x54, 0x7a, 0x52, 0x79, 0x5e, 0x8a, 0x6b, 0x7c, 0x01, 0x6b, 0x8a, 0x52, 0x8a, 0x93, 0x53, 0x79, 0x52, 0x52, 0x8a, 0x56, 0x7a, 0x01, 0x39, 0x8a, 0x93, 0x55]
theorem m2Fn_119__sz_c1 : m2Fn_119__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_119__enc_c1 : m2Fn_119__b1 = (m2Fn_119__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_119__val_c1 : m2Fn_119__c1.all validOpEncoding = true := by decide
def m2Fn_119__c2 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opNumEqualVerify, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opFromAltStack, .opCat, .opSmallInt 4, .opRoll, .opToAltStack, .opToAltStack, .opSmallInt 11, .opInvoke, .opSwap, .opSmallInt 3, .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opAdd, .opOver, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opToAltStack, .opSwap, .opSmallInt 2, .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x16])]
private def m2Fn_119__b2 : List UInt8 := [0x7a, 0x01, 0x39, 0x8a, 0x55, 0x7a, 0x01, 0x2a, 0x8a, 0x9d, 0x6c, 0x01, 0x17, 0x8a, 0x6c, 0x7e, 0x54, 0x7a, 0x6b, 0x6b, 0x5b, 0x8a, 0x7c, 0x53, 0x79, 0x94, 0x01, 0x16, 0x8a, 0x93, 0x78, 0x01, 0x39, 0x8a, 0x53, 0x7a, 0x93, 0x01, 0x2a, 0x8a, 0x6b, 0x7c, 0x52, 0x79, 0x94, 0x01, 0x16]
theorem m2Fn_119__sz_c2 : m2Fn_119__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_119__enc_c2 : m2Fn_119__b2 = (m2Fn_119__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_119__val_c2 : m2Fn_119__c2.all validOpEncoding = true := by decide
def m2Fn_119__c3 : Array Opcode := #[.opInvoke, .opAdd, .opSmallInt 13, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opIf, .opSmallInt 10, .opInvoke, .opSmallInt 11, .opInvoke, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opDup, .opToAltStack, .opSmallInt 13, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opElse, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opEndIf]
private def m2Fn_119__b3 : List UInt8 := [0x8a, 0x93, 0x5d, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x63, 0x5a, 0x8a, 0x5b, 0x8a, 0x7c, 0x6b, 0x7c, 0x6b, 0x76, 0x6b, 0x5d, 0x8a, 0x6c, 0x6c, 0x6c, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x67, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x68]
theorem m2Fn_119__sz_c3 : m2Fn_119__c3.size = 38 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_119__enc_c3 : m2Fn_119__b3 = (m2Fn_119__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_119__val_c3 : m2Fn_119__c3.all validOpEncoding = true := by decide
def m2Fn_119__t0_0 : Array Opcode := m2Fn_119__c0 ++ m2Fn_119__c1
theorem m2Fn_119__sz_t0_0 : m2Fn_119__t0_0.size = 80 := by simp [m2Fn_119__t0_0, m2Fn_119__sz_c0, m2Fn_119__sz_c1]
def m2Fn_119__t0_1 : Array Opcode := m2Fn_119__c2 ++ m2Fn_119__c3
theorem m2Fn_119__sz_t0_1 : m2Fn_119__t0_1.size = 78 := by simp [m2Fn_119__t0_1, m2Fn_119__sz_c2, m2Fn_119__sz_c3]
def m2Fn_119_Ops : Array Opcode := m2Fn_119__t0_0 ++ m2Fn_119__t0_1
theorem m2Fn_119_Ops_size : m2Fn_119_Ops.size = 158 := by simp [m2Fn_119_Ops, m2Fn_119__sz_t0_0, m2Fn_119__sz_t0_1]
private theorem m2Fn_119__toList_eq : m2Fn_119_Ops.toList = (m2Fn_119__c0.toList ++ m2Fn_119__c1.toList ++ m2Fn_119__c2.toList ++ m2Fn_119__c3.toList) := by
  simp only [m2Fn_119_Ops, m2Fn_119__t0_1, m2Fn_119__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_119__body_eq : m2FnBody_119.data.toList = [m2Fn_119__b0, m2Fn_119__b1, m2Fn_119__b2, m2Fn_119__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_119.data.toList] [] [m2Fn_119__b0, m2Fn_119__b1, m2Fn_119__b2, m2Fn_119__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_119_Body : decodeBytecode m2FnBody_119 = some m2Fn_119_Ops := by
  have hval : m2Fn_119_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_119_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_119__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_119__val_c0, m2_toList_all_of_array_all m2Fn_119__val_c1, m2_toList_all_of_array_all m2Fn_119__val_c2, m2_toList_all_of_array_all m2Fn_119__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_119_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_119.data.toList = (m2Fn_119_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_119__body_eq, m2Fn_119__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_119__enc_c0, m2Fn_119__enc_c1, m2Fn_119__enc_c2, m2Fn_119__enc_c3]
  exact decode_of_list_eq m2FnBody_119 m2Fn_119_Ops henc hval
theorem m2Fn_119__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_119_Ops[0 + i]'(by rw [m2Fn_119_Ops_size]; omega) = m2Fn_119__c0[i]'hi := by
  unfold m2Fn_119_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_119__sz_t0_0]; omega)]
  unfold m2Fn_119__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_119__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_119__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_119_Ops[40 + i]'(by rw [m2Fn_119_Ops_size]; omega) = m2Fn_119__c1[i]'hi := by
  unfold m2Fn_119_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_119__sz_t0_0]; omega)]
  unfold m2Fn_119__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_119__sz_c0]; omega)]
  simp only [m2Fn_119__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_119__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_119_Ops[80 + i]'(by rw [m2Fn_119_Ops_size]; omega) = m2Fn_119__c2[i]'hi := by
  unfold m2Fn_119_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_119__sz_t0_0]; omega)]
  simp only [m2Fn_119__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_119__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_119__sz_c2]; omega)]
theorem m2Fn_119__op_c3 (i : Nat) (hi : i < 38) :
    m2Fn_119_Ops[120 + i]'(by rw [m2Fn_119_Ops_size]; omega) = m2Fn_119__c3[i]'hi := by
  unfold m2Fn_119_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_119__sz_t0_0]; omega)]
  simp only [m2Fn_119__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_119__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_119__sz_c2]; omega)]
  simp only [m2Fn_119__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_119 := m2Fn_119_Ops
abbrev m2FnOps_119_size := m2Fn_119_Ops_size
abbrev decode_m2FnBody_119 := decode_m2Fn_119_Body
def m2Fn_120__c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .opSmallInt 10, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 5, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 1, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum]
private def m2Fn_120__b0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x02, 0x90, 0x00, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x5a, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x55, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x01, 0x1b, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x51, 0x8a, 0x02, 0x88, 0x00, 0x8d]
theorem m2Fn_120__sz_c0 : m2Fn_120__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_120__enc_c0 : m2Fn_120__b0 = (m2Fn_120__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_120__val_c0 : m2Fn_120__c0.all validOpEncoding = true := by decide
def m2Fn_120__c1 : Array Opcode := #[.opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 1, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opAdd]
private def m2Fn_120__b1 : List UInt8 := [0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x51, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x01, 0x15, 0x8a, 0x93]
theorem m2Fn_120__sz_c1 : m2Fn_120__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_120__enc_c1 : m2Fn_120__b1 = (m2Fn_120__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_120__val_c1 : m2Fn_120__c1.all validOpEncoding = true := by decide
def m2Fn_120__c2 : Array Opcode := #[.opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opFromAltStack, .opDup, .opToAltStack, .opDup, .opAdd, .opAdd, .opSmallInt 6, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick]
private def m2Fn_120__b2 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76, 0x93, 0x93, 0x56, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x01, 0x50, 0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79]
theorem m2Fn_120__sz_c2 : m2Fn_120__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_120__enc_c2 : m2Fn_120__b2 = (m2Fn_120__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_120__val_c2 : m2Fn_120__c2.all validOpEncoding = true := by decide
def m2Fn_120__c3 : Array Opcode := #[.opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 6, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def m2Fn_120__b3 : List UInt8 := [0x54, 0x7a, 0x01, 0x15, 0x8a, 0x93, 0x01, 0x15, 0x8a, 0x6c, 0x93, 0x56, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x55, 0x7a, 0x75, 0x6c]
theorem m2Fn_120__sz_c3 : m2Fn_120__c3.size = 33 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_120__enc_c3 : m2Fn_120__b3 = (m2Fn_120__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_120__val_c3 : m2Fn_120__c3.all validOpEncoding = true := by decide
def m2Fn_120__t0_0 : Array Opcode := m2Fn_120__c0 ++ m2Fn_120__c1
theorem m2Fn_120__sz_t0_0 : m2Fn_120__t0_0.size = 80 := by simp [m2Fn_120__t0_0, m2Fn_120__sz_c0, m2Fn_120__sz_c1]
def m2Fn_120__t0_1 : Array Opcode := m2Fn_120__c2 ++ m2Fn_120__c3
theorem m2Fn_120__sz_t0_1 : m2Fn_120__t0_1.size = 73 := by simp [m2Fn_120__t0_1, m2Fn_120__sz_c2, m2Fn_120__sz_c3]
def m2Fn_120_Ops : Array Opcode := m2Fn_120__t0_0 ++ m2Fn_120__t0_1
theorem m2Fn_120_Ops_size : m2Fn_120_Ops.size = 153 := by simp [m2Fn_120_Ops, m2Fn_120__sz_t0_0, m2Fn_120__sz_t0_1]
private theorem m2Fn_120__toList_eq : m2Fn_120_Ops.toList = (m2Fn_120__c0.toList ++ m2Fn_120__c1.toList ++ m2Fn_120__c2.toList ++ m2Fn_120__c3.toList) := by
  simp only [m2Fn_120_Ops, m2Fn_120__t0_1, m2Fn_120__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_120__body_eq : m2FnBody_120.data.toList = [m2Fn_120__b0, m2Fn_120__b1, m2Fn_120__b2, m2Fn_120__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_120.data.toList] [] [m2Fn_120__b0, m2Fn_120__b1, m2Fn_120__b2, m2Fn_120__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_120_Body : decodeBytecode m2FnBody_120 = some m2Fn_120_Ops := by
  have hval : m2Fn_120_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_120_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_120__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_120__val_c0, m2_toList_all_of_array_all m2Fn_120__val_c1, m2_toList_all_of_array_all m2Fn_120__val_c2, m2_toList_all_of_array_all m2Fn_120__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_120_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_120.data.toList = (m2Fn_120_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_120__body_eq, m2Fn_120__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_120__enc_c0, m2Fn_120__enc_c1, m2Fn_120__enc_c2, m2Fn_120__enc_c3]
  exact decode_of_list_eq m2FnBody_120 m2Fn_120_Ops henc hval
theorem m2Fn_120__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_120_Ops[0 + i]'(by rw [m2Fn_120_Ops_size]; omega) = m2Fn_120__c0[i]'hi := by
  unfold m2Fn_120_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_120__sz_t0_0]; omega)]
  unfold m2Fn_120__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_120__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_120__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_120_Ops[40 + i]'(by rw [m2Fn_120_Ops_size]; omega) = m2Fn_120__c1[i]'hi := by
  unfold m2Fn_120_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_120__sz_t0_0]; omega)]
  unfold m2Fn_120__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_120__sz_c0]; omega)]
  simp only [m2Fn_120__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_120__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_120_Ops[80 + i]'(by rw [m2Fn_120_Ops_size]; omega) = m2Fn_120__c2[i]'hi := by
  unfold m2Fn_120_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_120__sz_t0_0]; omega)]
  simp only [m2Fn_120__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_120__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_120__sz_c2]; omega)]
theorem m2Fn_120__op_c3 (i : Nat) (hi : i < 33) :
    m2Fn_120_Ops[120 + i]'(by rw [m2Fn_120_Ops_size]; omega) = m2Fn_120__c3[i]'hi := by
  unfold m2Fn_120_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_120__sz_t0_0]; omega)]
  simp only [m2Fn_120__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_120__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_120__sz_c2]; omega)]
  simp only [m2Fn_120__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_120 := m2Fn_120_Ops
abbrev m2FnOps_120_size := m2Fn_120_Ops_size
abbrev decode_m2FnBody_120 := decode_m2Fn_120_Body
def m2FnOps_121 : Array Opcode := #[.opSmallInt 1, .opRot, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSwap, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_121 : decodeBytecode m2FnBody_121 = some m2FnOps_121 :=
  decode_direct_small m2FnBody_121 m2FnOps_121 (by decide) (by decide)
theorem m2FnOps_121_size : m2FnOps_121.size = 22 := rfl
def m2Fn_122__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opToAltStack, .opSwap, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .opRoll, .push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .opPick, .opSmallInt 2, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 4, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 11, .opPick, .opSmallInt 5, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 12, .opPick, .opSmallInt 6, .opSmallInt 2, .opInvoke]
private def m2Fn_122__b0 : List UInt8 := [0x01, 0x48, 0x7f, 0x6b, 0x7c, 0x01, 0x48, 0x7f, 0x6b, 0x7c, 0x6c, 0x6c, 0x01, 0x40, 0x8a, 0x6b, 0x7c, 0x01, 0x65, 0x8a, 0x7a, 0x01, 0x65, 0x8a, 0x79, 0x52, 0x52, 0x8a, 0x5a, 0x79, 0x54, 0x52, 0x8a, 0x93, 0x5b, 0x79, 0x55, 0x52, 0x8a, 0x93, 0x5c, 0x79, 0x56, 0x52, 0x8a]
theorem m2Fn_122__sz_c0 : m2Fn_122__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_122__enc_c0 : m2Fn_122__b0 = (m2Fn_122__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_122__val_c0 : m2Fn_122__c0.all validOpEncoding = true := by decide
def m2Fn_122__c1 : Array Opcode := #[.opAdd, .opSmallInt 13, .opPick, .opSmallInt 7, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 14, .opPick, .opSmallInt 8, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 15, .opPick, .opSmallInt 9, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 2, .opPick, .opSmallInt 13, .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .op2Drop, .opFromAltStack, .opSmallInt 6, .opInvoke]
private def m2Fn_122__b1 : List UInt8 := [0x93, 0x5d, 0x79, 0x57, 0x52, 0x8a, 0x93, 0x5e, 0x79, 0x58, 0x52, 0x8a, 0x93, 0x5f, 0x79, 0x59, 0x52, 0x8a, 0x93, 0x60, 0x79, 0x52, 0x79, 0x5d, 0x8a, 0x6c, 0x01, 0x12, 0x8a, 0x01, 0x1c, 0x8a, 0x6d, 0x6c, 0x56, 0x8a]
theorem m2Fn_122__sz_c1 : m2Fn_122__c1.size = 34 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_122__enc_c1 : m2Fn_122__b1 = (m2Fn_122__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_122__val_c1 : m2Fn_122__c1.all validOpEncoding = true := by decide
def m2Fn_122_Ops : Array Opcode := m2Fn_122__c0 ++ m2Fn_122__c1
theorem m2Fn_122_Ops_size : m2Fn_122_Ops.size = 74 := by simp [m2Fn_122_Ops, m2Fn_122__sz_c0, m2Fn_122__sz_c1]
private theorem m2Fn_122__toList_eq : m2Fn_122_Ops.toList = (m2Fn_122__c0.toList ++ m2Fn_122__c1.toList) := by
  simp only [m2Fn_122_Ops, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_122__body_eq : m2FnBody_122.data.toList = [m2Fn_122__b0, m2Fn_122__b1].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_122.data.toList] [] [m2Fn_122__b0, m2Fn_122__b1] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_122_Body : decodeBytecode m2FnBody_122 = some m2Fn_122_Ops := by
  have hval : m2Fn_122_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_122_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_122__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_122__val_c0, m2_toList_all_of_array_all m2Fn_122__val_c1, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_122_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_122.data.toList = (m2Fn_122_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_122__body_eq, m2Fn_122__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_122__enc_c0, m2Fn_122__enc_c1]
  exact decode_of_list_eq m2FnBody_122 m2Fn_122_Ops henc hval
theorem m2Fn_122__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_122_Ops[0 + i]'(by rw [m2Fn_122_Ops_size]; omega) = m2Fn_122__c0[i]'hi := by
  unfold m2Fn_122_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_122__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_122__op_c1 (i : Nat) (hi : i < 34) :
    m2Fn_122_Ops[40 + i]'(by rw [m2Fn_122_Ops_size]; omega) = m2Fn_122__c1[i]'hi := by
  unfold m2Fn_122_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_122__sz_c0]; omega)]
  simp only [m2Fn_122__sz_c0, show 40 + i - 40 = i by omega]
abbrev m2FnOps_122 := m2Fn_122_Ops
abbrev m2FnOps_122_size := m2Fn_122_Ops_size
abbrev decode_m2FnBody_122 := decode_m2Fn_122_Body
def m2Fn_123__c0 : Array Opcode := #[.opSmallInt 1, .opSmallInt 3, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .opDrop, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 3, .opPick]
private def m2Fn_123__b0 : List UInt8 := [0x51, 0x53, 0x79, 0x59, 0x8a, 0x57, 0x79, 0x02, 0x50, 0x01, 0x01, 0x34, 0x8a, 0x02, 0x68, 0x01, 0x01, 0x34, 0x8a, 0x02, 0x80, 0x01, 0x01, 0x34, 0x8a, 0x02, 0x98, 0x01, 0x01, 0x34, 0x8a, 0x02, 0xb0, 0x01, 0x01, 0x4e, 0x8a, 0x75, 0x56, 0x79, 0x02, 0x80, 0x01, 0x01, 0x2b, 0x8a, 0x57, 0x79, 0x02, 0x98, 0x01, 0x01, 0x1a, 0x8a, 0x57, 0x79, 0x02, 0xb0, 0x01, 0x01, 0x1a, 0x8a, 0x53, 0x79]
theorem m2Fn_123__sz_c0 : m2Fn_123__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c0 : m2Fn_123__b0 = (m2Fn_123__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c0 : m2Fn_123__c0.all validOpEncoding = true := by decide
def m2Fn_123__c1 : Array Opcode := #[.opSmallInt 9, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSwap, .opRot, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke]
private def m2Fn_123__b1 : List UInt8 := [0x59, 0x8a, 0x58, 0x79, 0x02, 0x50, 0x01, 0x01, 0x4e, 0x8a, 0x76, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x02, 0x68, 0x01, 0x01, 0x24, 0x8a, 0x76, 0x01, 0x2f, 0x8a, 0x7c, 0x7b, 0x01, 0x27, 0x8a, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x58, 0x01, 0x54, 0x8a, 0x56, 0x79, 0x59, 0x01, 0x54, 0x8a, 0x54, 0x79, 0x59, 0x8a, 0x01, 0x27, 0x8a]
theorem m2Fn_123__sz_c1 : m2Fn_123__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c1 : m2Fn_123__b1 = (m2Fn_123__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c1 : m2Fn_123__c1.all validOpEncoding = true := by decide
def m2Fn_123__c2 : Array Opcode := #[.opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x76]), .opInvoke, .op2Drop, .op2Drop, .opDrop, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opBegin, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opRot, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
private def m2Fn_123__b2 : List UInt8 := [0x58, 0x79, 0x00, 0x01, 0x1a, 0x8a, 0x58, 0x79, 0x02, 0x20, 0x01, 0x7f, 0x77, 0x01, 0x76, 0x8a, 0x6d, 0x6d, 0x75, 0x00, 0x00, 0x02, 0x83, 0x00, 0x79, 0x65, 0x01, 0x32, 0x8a, 0x7b, 0x6b, 0x01, 0x26, 0x8a, 0x54, 0x79, 0x54, 0x01, 0x5d, 0x8a, 0x01, 0x5c, 0x8a, 0x66, 0x75, 0x01, 0x2a, 0x8a, 0x6b, 0x01, 0x2a, 0x8a]
theorem m2Fn_123__sz_c2 : m2Fn_123__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c2 : m2Fn_123__b2 = (m2Fn_123__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c2 : m2Fn_123__c2.all validOpEncoding = true := by decide
def m2Fn_123__c3 : Array Opcode := #[.opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .op2Drop, .opDrop, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opBegin, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opRot, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 5, .opPick, .opAdd, .opSmallInt 6, .opPick, .opAdd, .opSmallInt 7, .opPick, .opAdd, .opSmallInt 8, .opPick, .opAdd, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke]
private def m2Fn_123__b3 : List UInt8 := [0x6b, 0x6b, 0x01, 0x1c, 0x8a, 0x6d, 0x75, 0x00, 0x00, 0x01, 0x58, 0x79, 0x65, 0x01, 0x32, 0x8a, 0x7b, 0x6b, 0x01, 0x26, 0x8a, 0x53, 0x79, 0x55, 0x79, 0x93, 0x56, 0x79, 0x93, 0x57, 0x79, 0x93, 0x58, 0x79, 0x93, 0x59, 0x01, 0x5d, 0x8a, 0x01, 0x36, 0x8a, 0x01, 0x36, 0x8a, 0x01, 0x36, 0x8a]
theorem m2Fn_123__sz_c3 : m2Fn_123__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c3 : m2Fn_123__b3 = (m2Fn_123__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c3 : m2Fn_123__c3.all validOpEncoding = true := by decide
def m2Fn_123__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 9, .opPick, .opSmallInt 9, .opInvoke, .push .op0 ByteArray.empty, .opPick, .opDup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 2, .opSmallInt 2, .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 3, .opSmallInt 2, .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 4, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick]
private def m2Fn_123__b4 : List UInt8 := [0x01, 0x36, 0x8a, 0x01, 0x5c, 0x8a, 0x66, 0x75, 0x01, 0x2a, 0x8a, 0x7c, 0x01, 0x2a, 0x8a, 0x6c, 0x6c, 0x6c, 0x59, 0x79, 0x59, 0x8a, 0x00, 0x79, 0x76, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x52, 0x52, 0x8a, 0x00, 0x79, 0x53, 0x52, 0x8a, 0x00, 0x79, 0x54, 0x52, 0x8a, 0x5a, 0x79]
theorem m2Fn_123__sz_c4 : m2Fn_123__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c4 : m2Fn_123__b4 = (m2Fn_123__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c4 : m2Fn_123__c4.all validOpEncoding = true := by decide
def m2Fn_123__c5 : Array Opcode := #[.opSmallInt 13, .opLShiftNum, .opSmallInt 9, .opPick, .opSmallInt 12, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 4, .opSmallInt 2, .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 13, .opLShiftNum, .opSmallInt 8, .opPick, .opSmallInt 12, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x2e])]
private def m2Fn_123__b5 : List UInt8 := [0x5d, 0x8d, 0x59, 0x79, 0x5c, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x54, 0x52, 0x8a, 0x5b, 0x79, 0x5b, 0x79, 0x01, 0x2e, 0x8a, 0x54, 0x01, 0x31, 0x8a, 0x58, 0x79, 0x5d, 0x8d, 0x58, 0x79, 0x5c, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x53, 0x01, 0x31, 0x8a, 0x58, 0x79, 0x57, 0x79, 0x01, 0x2e]
theorem m2Fn_123__sz_c5 : m2Fn_123__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c5 : m2Fn_123__b5 = (m2Fn_123__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c5 : m2Fn_123__c5.all validOpEncoding = true := by decide
def m2Fn_123__c6 : Array Opcode := #[.opInvoke, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 16, .opInvoke]
private def m2Fn_123__b6 : List UInt8 := [0x8a, 0x52, 0x01, 0x31, 0x8a, 0x01, 0x14, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x48, 0x60, 0x8a, 0x01, 0x60, 0x60, 0x8a, 0x01, 0x78, 0x60, 0x8a, 0x02, 0x90, 0x00, 0x60, 0x8a, 0x02, 0xa8, 0x00, 0x60, 0x8a, 0x02, 0xc0, 0x00, 0x60, 0x8a, 0x02, 0xd8, 0x00, 0x60, 0x8a, 0x02, 0xf0, 0x00, 0x60, 0x8a, 0x02, 0x08, 0x01, 0x60, 0x8a]
theorem m2Fn_123__sz_c6 : m2Fn_123__c6.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c6 : m2Fn_123__b6 = (m2Fn_123__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c6 : m2Fn_123__c6.all validOpEncoding = true := by decide
def m2Fn_123__c7 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .push (.direct 18) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]), .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 35) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]), .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 12, .opPick]
private def m2Fn_123__b7 : List UInt8 := [0x01, 0x18, 0x01, 0x2b, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x30, 0x01, 0x1a, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x16, 0x79, 0x01, 0x30, 0x01, 0x1a, 0x8a, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x27, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x18, 0x01, 0x2b, 0x8a, 0x01, 0x16, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x39, 0x8a, 0x23, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01, 0x27, 0x8a, 0x01, 0x39, 0x8a, 0x5c, 0x79]
theorem m2Fn_123__sz_c7 : m2Fn_123__c7.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c7 : m2Fn_123__b7 = (m2Fn_123__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c7 : m2Fn_123__c7.all validOpEncoding = true := by decide
def m2Fn_123__c8 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 6, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def m2Fn_123__b8 : List UInt8 := [0x01, 0x2e, 0x8a, 0x56, 0x8a, 0x6b, 0x6b, 0x6b, 0x01, 0x1c, 0x8a, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c]
theorem m2Fn_123__sz_c8 : m2Fn_123__c8.size = 15 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_123__enc_c8 : m2Fn_123__b8 = (m2Fn_123__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_123__val_c8 : m2Fn_123__c8.all validOpEncoding = true := by decide
def m2Fn_123__t0_0 : Array Opcode := m2Fn_123__c0 ++ m2Fn_123__c1
theorem m2Fn_123__sz_t0_0 : m2Fn_123__t0_0.size = 80 := by simp [m2Fn_123__t0_0, m2Fn_123__sz_c0, m2Fn_123__sz_c1]
def m2Fn_123__t0_1 : Array Opcode := m2Fn_123__c2 ++ m2Fn_123__c3
theorem m2Fn_123__sz_t0_1 : m2Fn_123__t0_1.size = 80 := by simp [m2Fn_123__t0_1, m2Fn_123__sz_c2, m2Fn_123__sz_c3]
def m2Fn_123__t0_2 : Array Opcode := m2Fn_123__c4 ++ m2Fn_123__c5
theorem m2Fn_123__sz_t0_2 : m2Fn_123__t0_2.size = 80 := by simp [m2Fn_123__t0_2, m2Fn_123__sz_c4, m2Fn_123__sz_c5]
def m2Fn_123__t0_3 : Array Opcode := m2Fn_123__c6 ++ m2Fn_123__c7
theorem m2Fn_123__sz_t0_3 : m2Fn_123__t0_3.size = 80 := by simp [m2Fn_123__t0_3, m2Fn_123__sz_c6, m2Fn_123__sz_c7]
def m2Fn_123__t1_0 : Array Opcode := m2Fn_123__t0_0 ++ m2Fn_123__t0_1
theorem m2Fn_123__sz_t1_0 : m2Fn_123__t1_0.size = 160 := by simp [m2Fn_123__t1_0, m2Fn_123__sz_t0_0, m2Fn_123__sz_t0_1]
def m2Fn_123__t1_1 : Array Opcode := m2Fn_123__t0_2 ++ m2Fn_123__t0_3
theorem m2Fn_123__sz_t1_1 : m2Fn_123__t1_1.size = 160 := by simp [m2Fn_123__t1_1, m2Fn_123__sz_t0_2, m2Fn_123__sz_t0_3]
def m2Fn_123__t2_0 : Array Opcode := m2Fn_123__t1_0 ++ m2Fn_123__t1_1
theorem m2Fn_123__sz_t2_0 : m2Fn_123__t2_0.size = 320 := by simp [m2Fn_123__t2_0, m2Fn_123__sz_t1_0, m2Fn_123__sz_t1_1]
def m2Fn_123_Ops : Array Opcode := m2Fn_123__t2_0 ++ m2Fn_123__c8
theorem m2Fn_123_Ops_size : m2Fn_123_Ops.size = 335 := by simp [m2Fn_123_Ops, m2Fn_123__sz_t2_0, m2Fn_123__sz_c8]
private theorem m2Fn_123__toList_eq : m2Fn_123_Ops.toList = (m2Fn_123__c0.toList ++ m2Fn_123__c1.toList ++ m2Fn_123__c2.toList ++ m2Fn_123__c3.toList ++ m2Fn_123__c4.toList ++ m2Fn_123__c5.toList ++ m2Fn_123__c6.toList ++ m2Fn_123__c7.toList ++ m2Fn_123__c8.toList) := by
  simp only [m2Fn_123_Ops, m2Fn_123__t2_0, m2Fn_123__t1_1, m2Fn_123__t1_0, m2Fn_123__t0_3, m2Fn_123__t0_2, m2Fn_123__t0_1, m2Fn_123__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_123__body_eq : m2FnBody_123.data.toList = [m2Fn_123__b0, m2Fn_123__b1, m2Fn_123__b2, m2Fn_123__b3, m2Fn_123__b4, m2Fn_123__b5, m2Fn_123__b6, m2Fn_123__b7, m2Fn_123__b8].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_123.data.toList] [] [m2Fn_123__b0, m2Fn_123__b1, m2Fn_123__b2, m2Fn_123__b3, m2Fn_123__b4, m2Fn_123__b5, m2Fn_123__b6, m2Fn_123__b7, m2Fn_123__b8] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_123_Body : decodeBytecode m2FnBody_123 = some m2Fn_123_Ops := by
  have hval : m2Fn_123_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_123_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_123__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_123__val_c0, m2_toList_all_of_array_all m2Fn_123__val_c1, m2_toList_all_of_array_all m2Fn_123__val_c2, m2_toList_all_of_array_all m2Fn_123__val_c3, m2_toList_all_of_array_all m2Fn_123__val_c4, m2_toList_all_of_array_all m2Fn_123__val_c5, m2_toList_all_of_array_all m2Fn_123__val_c6, m2_toList_all_of_array_all m2Fn_123__val_c7, m2_toList_all_of_array_all m2Fn_123__val_c8, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_123_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_123.data.toList = (m2Fn_123_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_123__body_eq, m2Fn_123__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_123__enc_c0, m2Fn_123__enc_c1, m2Fn_123__enc_c2, m2Fn_123__enc_c3, m2Fn_123__enc_c4, m2Fn_123__enc_c5, m2Fn_123__enc_c6, m2Fn_123__enc_c7, m2Fn_123__enc_c8]
  exact decode_of_list_eq m2FnBody_123 m2Fn_123_Ops henc hval
theorem m2Fn_123__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[0 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c0[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t1_0]; omega)]
  unfold m2Fn_123__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t0_0]; omega)]
  unfold m2Fn_123__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_123__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[40 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c1[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t1_0]; omega)]
  unfold m2Fn_123__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t0_0]; omega)]
  unfold m2Fn_123__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_c0]; omega)]
  simp only [m2Fn_123__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_123__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[80 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c2[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t1_0]; omega)]
  unfold m2Fn_123__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t0_0]; omega)]
  simp only [m2Fn_123__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_123__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_c2]; omega)]
theorem m2Fn_123__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[120 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c3[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t1_0]; omega)]
  unfold m2Fn_123__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t0_0]; omega)]
  simp only [m2Fn_123__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_123__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_c2]; omega)]
  simp only [m2Fn_123__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_123__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[160 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c4[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t1_0]; omega)]
  simp only [m2Fn_123__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_123__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t0_2]; omega)]
  unfold m2Fn_123__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_c4]; omega)]
theorem m2Fn_123__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[200 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c5[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t1_0]; omega)]
  simp only [m2Fn_123__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_123__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t0_2]; omega)]
  unfold m2Fn_123__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_c4]; omega)]
  simp only [m2Fn_123__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_123__op_c6 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[240 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c6[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t1_0]; omega)]
  simp only [m2Fn_123__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_123__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t0_2]; omega)]
  simp only [m2Fn_123__sz_t0_2, show 80 + i - 80 = i by omega]
  unfold m2Fn_123__t0_3
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_c6]; omega)]
theorem m2Fn_123__op_c7 (i : Nat) (hi : i < 40) :
    m2Fn_123_Ops[280 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c7[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_123__sz_t2_0]; omega)]
  unfold m2Fn_123__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t1_0]; omega)]
  simp only [m2Fn_123__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold m2Fn_123__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t0_2]; omega)]
  simp only [m2Fn_123__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_123__t0_3
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_c6]; omega)]
  simp only [m2Fn_123__sz_c6, show 40 + i - 40 = i by omega]
theorem m2Fn_123__op_c8 (i : Nat) (hi : i < 15) :
    m2Fn_123_Ops[320 + i]'(by rw [m2Fn_123_Ops_size]; omega) = m2Fn_123__c8[i]'hi := by
  unfold m2Fn_123_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_123__sz_t2_0]; omega)]
  simp only [m2Fn_123__sz_t2_0, show 320 + i - 320 = i by omega]
abbrev m2FnOps_123 := m2Fn_123_Ops
abbrev m2FnOps_123_size := m2Fn_123_Ops_size
abbrev decode_m2FnBody_123 := decode_m2Fn_123_Body
def m2Fn_124__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 3, .opRoll, .op1Negate, .opToAltStack, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSub, .opSplit, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 1]
private def m2Fn_124__b0 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x5f, 0x8a, 0x01, 0x1b, 0x8a, 0x53, 0x7a, 0x4f, 0x6b, 0x65, 0x82, 0x02, 0xc0, 0x00, 0x94, 0x7f, 0x65, 0x82, 0x01, 0x30, 0x94, 0x7f, 0x01, 0x18, 0x7f, 0x51, 0x8a, 0x56, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x51]
theorem m2Fn_124__sz_c0 : m2Fn_124__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_124__enc_c0 : m2Fn_124__b0 = (m2Fn_124__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_124__val_c0 : m2Fn_124__c0.all validOpEncoding = true := by decide
def m2Fn_124__c1 : Array Opcode := #[.opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opAdd, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNot, .opUntil, .op2Drop, .op2Drop, .op1Negate, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .op1Negate, .opToAltStack, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opBegin, .opSmallInt 2, .opPick]
private def m2Fn_124__b1 : List UInt8 := [0x8a, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x93, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x82, 0x91, 0x66, 0x6d, 0x6d, 0x4f, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x4f, 0x6b, 0x5f, 0x8a, 0x01, 0x1b, 0x8a, 0x65, 0x52, 0x79]
theorem m2Fn_124__sz_c1 : m2Fn_124__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_124__enc_c1 : m2Fn_124__b1 = (m2Fn_124__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_124__val_c1 : m2Fn_124__c1.all validOpEncoding = true := by decide
def m2Fn_124__c2 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opNip, .opSmallInt 6, .opInvoke]
private def m2Fn_124__b2 : List UInt8 := [0x52, 0x79, 0x52, 0x79, 0x56, 0x7a, 0x01, 0x15, 0x8a, 0x54, 0x7a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x01, 0x5a, 0x8a, 0x66, 0x6c, 0x75, 0x77, 0x56, 0x8a]
theorem m2Fn_124__sz_c2 : m2Fn_124__c2.size = 25 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_124__enc_c2 : m2Fn_124__b2 = (m2Fn_124__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_124__val_c2 : m2Fn_124__c2.all validOpEncoding = true := by decide
def m2Fn_124__t0_0 : Array Opcode := m2Fn_124__c0 ++ m2Fn_124__c1
theorem m2Fn_124__sz_t0_0 : m2Fn_124__t0_0.size = 80 := by simp [m2Fn_124__t0_0, m2Fn_124__sz_c0, m2Fn_124__sz_c1]
def m2Fn_124_Ops : Array Opcode := m2Fn_124__t0_0 ++ m2Fn_124__c2
theorem m2Fn_124_Ops_size : m2Fn_124_Ops.size = 105 := by simp [m2Fn_124_Ops, m2Fn_124__sz_t0_0, m2Fn_124__sz_c2]
private theorem m2Fn_124__toList_eq : m2Fn_124_Ops.toList = (m2Fn_124__c0.toList ++ m2Fn_124__c1.toList ++ m2Fn_124__c2.toList) := by
  simp only [m2Fn_124_Ops, m2Fn_124__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_124__body_eq : m2FnBody_124.data.toList = [m2Fn_124__b0, m2Fn_124__b1, m2Fn_124__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_124.data.toList] [] [m2Fn_124__b0, m2Fn_124__b1, m2Fn_124__b2] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_124_Body : decodeBytecode m2FnBody_124 = some m2Fn_124_Ops := by
  have hval : m2Fn_124_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_124_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_124__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_124__val_c0, m2_toList_all_of_array_all m2Fn_124__val_c1, m2_toList_all_of_array_all m2Fn_124__val_c2, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_124_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_124.data.toList = (m2Fn_124_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_124__body_eq, m2Fn_124__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_124__enc_c0, m2Fn_124__enc_c1, m2Fn_124__enc_c2]
  exact decode_of_list_eq m2FnBody_124 m2Fn_124_Ops henc hval
theorem m2Fn_124__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_124_Ops[0 + i]'(by rw [m2Fn_124_Ops_size]; omega) = m2Fn_124__c0[i]'hi := by
  unfold m2Fn_124_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_124__sz_t0_0]; omega)]
  unfold m2Fn_124__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_124__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_124__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_124_Ops[40 + i]'(by rw [m2Fn_124_Ops_size]; omega) = m2Fn_124__c1[i]'hi := by
  unfold m2Fn_124_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_124__sz_t0_0]; omega)]
  unfold m2Fn_124__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_124__sz_c0]; omega)]
  simp only [m2Fn_124__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_124__op_c2 (i : Nat) (hi : i < 25) :
    m2Fn_124_Ops[80 + i]'(by rw [m2Fn_124_Ops_size]; omega) = m2Fn_124__c2[i]'hi := by
  unfold m2Fn_124_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_124__sz_t0_0]; omega)]
  simp only [m2Fn_124__sz_t0_0, show 80 + i - 80 = i by omega]
abbrev m2FnOps_124 := m2Fn_124_Ops
abbrev m2FnOps_124_size := m2Fn_124_Ops_size
abbrev decode_m2FnBody_124 := decode_m2Fn_124_Body
def m2Fn_125__c0 : Array Opcode := #[.opDepth, .opSmallInt 3, .opNumEqualVerify, .opSmallInt 2, .opPick, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opNumEqualVerify, .opSmallInt 1, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x30, 0x1e]), .opNumEqualVerify, .opDup, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xd8, 0x05]), .opGreaterThan, .opVerify, .opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin, .opSwap, .push .op0 ByteArray.empty, .opBegin, .opDup, .opOutputValue, .opSmallInt 8, .opNum2Bin, .opOver, .opOutputTokenCategory, .opSize, .opSmallInt 1, .opNum2Bin, .opSwap, .opCat, .opCat]
private def m2Fn_125__b0 : List UInt8 := [0x74, 0x53, 0x9d, 0x52, 0x79, 0x82, 0x77, 0x01, 0x20, 0x9d, 0x51, 0x79, 0x82, 0x77, 0x02, 0x30, 0x1e, 0x9d, 0x76, 0x82, 0x77, 0x02, 0xd8, 0x05, 0xa0, 0x69, 0xc4, 0x76, 0x54, 0x80, 0x7c, 0x00, 0x65, 0x76, 0xcc, 0x58, 0x80, 0x78, 0xd1, 0x82, 0x51, 0x80, 0x7c, 0x7e, 0x7e]
theorem m2Fn_125__sz_c0 : m2Fn_125__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c0 : m2Fn_125__b0 = (m2Fn_125__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c0 : m2Fn_125__c0.all validOpEncoding = true := by decide
def m2Fn_125__c1 : Array Opcode := #[.opOver, .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenAmount, .opSmallInt 8, .opNum2Bin, .opCat, .opOver, .opOutputBytecode, .opSize, .opSmallInt 4, .opNum2Bin, .opSwap, .opCat, .opCat, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .opRot, .op1Add, .op2Dup, .opNumEqual, .opUntil, .opDrop, .opDrop, .opSha256, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit]
private def m2Fn_125__b1 : List UInt8 := [0x78, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd3, 0x58, 0x80, 0x7e, 0x78, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, 0x7e, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b, 0x8b, 0x6e, 0x9c, 0x66, 0x75, 0x75, 0xa8, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f]
theorem m2Fn_125__sz_c1 : m2Fn_125__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c1 : m2Fn_125__b1 = (m2Fn_125__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c1 : m2Fn_125__c1.all validOpEncoding = true := by decide
def m2Fn_125__c2 : Array Opcode := #[.opSmallInt 7, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .push (.direct 32) (ByteArray.mk #[0x2b, 0xcb, 0xcb, 0x1d, 0x40, 0x24, 0xb8, 0xc4, 0x40, 0x1f, 0x60, 0xa8, 0x19, 0xfb, 0x09, 0xf6, 0xb5, 0xee, 0x58, 0xb6, 0x86, 0xdf, 0x93, 0x20, 0xbd, 0xac, 0x5d, 0x78, 0x60, 0xd9, 0x61, 0x1e]), .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 32) (ByteArray.mk #[0x35, 0x06, 0x84, 0x24, 0x22, 0xd8, 0xf3, 0x7e, 0xa2, 0x22, 0x99, 0x70, 0xa8, 0x40, 0x51, 0x94, 0x23, 0x16, 0x82, 0x51, 0x63, 0x66, 0xb5, 0xa7, 0xcd, 0x42, 0xfa, 0x87, 0xa6, 0xff, 0x29, 0xab]), .opCat, .opSmallInt 4, .opPick, .opCat, .opSwap, .opCat, .opSha256, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opToAltStack, .opDup, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty]
private def m2Fn_125__b2 : List UInt8 := [0x57, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x20, 0x2b, 0xcb, 0xcb, 0x1d, 0x40, 0x24, 0xb8, 0xc4, 0x40, 0x1f, 0x60, 0xa8, 0x19, 0xfb, 0x09, 0xf6, 0xb5, 0xee, 0x58, 0xb6, 0x86, 0xdf, 0x93, 0x20, 0xbd, 0xac, 0x5d, 0x78, 0x60, 0xd9, 0x61, 0x1e, 0x01, 0x00, 0x7e, 0x20, 0x35, 0x06, 0x84, 0x24, 0x22, 0xd8, 0xf3, 0x7e, 0xa2, 0x22, 0x99, 0x70, 0xa8, 0x40, 0x51, 0x94, 0x23, 0x16, 0x82, 0x51, 0x63, 0x66, 0xb5, 0xa7, 0xcd, 0x42, 0xfa, 0x87, 0xa6, 0xff, 0x29, 0xab, 0x7e, 0x54, 0x79, 0x7e, 0x7c, 0x7e, 0xa8, 0x52, 0x7a, 0x01, 0x20, 0x7f, 0x6b, 0x76, 0x53, 0x79, 0x00]
theorem m2Fn_125__sz_c2 : m2Fn_125__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c2 : m2Fn_125__b2 = (m2Fn_125__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c2 : m2Fn_125__c2.all validOpEncoding = true := by decide
def m2Fn_125__c3 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opEqualVerify, .opSmallInt 14, .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x98, 0x00]), .opSmallInt 4, .opInvoke, .opEqualVerify, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opEqualVerify, .opNip, .opSmallInt 10, .opInputBytecode, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0xb8, 0x01]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xb8, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x68, 0x01])]
private def m2Fn_125__b3 : List UInt8 := [0x01, 0x19, 0x8a, 0x88, 0x5e, 0x8a, 0x5a, 0x8a, 0x55, 0x8a, 0x52, 0x79, 0x02, 0x80, 0x00, 0x01, 0x44, 0x8a, 0x52, 0x79, 0x02, 0x98, 0x00, 0x54, 0x8a, 0x88, 0x51, 0x79, 0x01, 0x60, 0x01, 0x19, 0x8a, 0x88, 0x77, 0x5a, 0xca, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0xb8, 0x01, 0x88, 0x02, 0xb8, 0x01, 0x7f, 0x75, 0x01, 0x20, 0x7f, 0x02, 0x68, 0x01]
theorem m2Fn_125__sz_c3 : m2Fn_125__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c3 : m2Fn_125__b3 = (m2Fn_125__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c3 : m2Fn_125__c3.all validOpEncoding = true := by decide
def m2Fn_125__c4 : Array Opcode := #[.opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opNip, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe8, 0x04]), .opSmallInt 4, .opInvoke, .opEqualVerify, .push .op0 ByteArray.empty, .opSmallInt 13, .opBegin, .opRot, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 8]
private def m2Fn_125__b4 : List UInt8 := [0x7f, 0x01, 0x11, 0x8a, 0x6b, 0x01, 0x30, 0x7f, 0x77, 0x6c, 0x6c, 0x6c, 0x01, 0x11, 0x8a, 0x01, 0x49, 0x8a, 0x02, 0xe8, 0x04, 0x54, 0x8a, 0x88, 0x00, 0x5d, 0x65, 0x7b, 0x5a, 0x8a, 0x55, 0x8a, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x01, 0x17, 0x8a, 0x58]
theorem m2Fn_125__sz_c4 : m2Fn_125__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c4 : m2Fn_125__b4 = (m2Fn_125__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c4 : m2Fn_125__c4.all validOpEncoding = true := by decide
def m2Fn_125__c5 : Array Opcode := #[.opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x05]), .opSmallInt 4, .opInvoke, .opEqualVerify, .opSmallInt 4, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opDup, .opToAltStack, .opSmallInt 9, .opPick, .push (.direct 2) (ByteArray.mk #[0x18, 0x05]), .opSmallInt 4, .opInvoke, .opEqualVerify, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 3, .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x44]), .opSmallInt 4]
private def m2Fn_125__b5 : List UInt8 := [0x79, 0x02, 0x00, 0x05, 0x54, 0x8a, 0x88, 0x54, 0x7a, 0x51, 0x8a, 0x53, 0x8a, 0x54, 0x7a, 0x01, 0x21, 0x8a, 0x53, 0x7a, 0x01, 0x17, 0x8a, 0x76, 0x6b, 0x59, 0x79, 0x02, 0x18, 0x05, 0x54, 0x8a, 0x88, 0x53, 0x7a, 0x6b, 0x53, 0x8a, 0x6c, 0x01, 0x17, 0x8a, 0x6b, 0x00, 0xca, 0x01, 0x44, 0x54]
theorem m2Fn_125__sz_c5 : m2Fn_125__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c5 : m2Fn_125__b5 = (m2Fn_125__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c5 : m2Fn_125__c5.all validOpEncoding = true := by decide
def m2Fn_125__c6 : Array Opcode := #[.opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 7, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 13, .opSwap, .opSmallInt 2, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x7f]), .opInvoke, .opDup, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x78, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opEqualVerify]
private def m2Fn_125__b6 : List UInt8 := [0x8a, 0x51, 0x8a, 0x53, 0x8a, 0x53, 0x7a, 0x6b, 0x57, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x5d, 0x7c, 0x52, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x01, 0x7f, 0x8a, 0x76, 0x58, 0x79, 0x02, 0x78, 0x02, 0x01, 0x1f, 0x8a, 0x88]
theorem m2Fn_125__sz_c6 : m2Fn_125__c6.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c6 : m2Fn_125__b6 = (m2Fn_125__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c6 : m2Fn_125__c6.all validOpEncoding = true := by decide
def m2Fn_125__c7 : Array Opcode := #[.opSmallInt 5, .opRoll, .push (.direct 2) (ByteArray.mk #[0x78, 0x03]), .opSplit, .opToAltStack, .opSmallInt 5, .opRoll, .opOver, .opSmallInt 14, .opInvoke, .opToAltStack, .opDup, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 1, .opInvoke, .op2Drop, .opDrop, .opSize, .opNot, .opUntil, .opDrop, .opToAltStack, .opSmallInt 4, .opRoll, .opOver, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 2, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xd4, 0x14]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .opSwap]
private def m2Fn_125__b7 : List UInt8 := [0x55, 0x7a, 0x02, 0x78, 0x03, 0x7f, 0x6b, 0x55, 0x7a, 0x78, 0x5e, 0x8a, 0x6b, 0x76, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x51, 0x8a, 0x6d, 0x75, 0x82, 0x91, 0x66, 0x75, 0x6b, 0x54, 0x7a, 0x78, 0x01, 0x40, 0x8a, 0x56, 0x8a, 0x52, 0xca, 0x02, 0xd4, 0x14, 0x7f, 0x77, 0x01, 0x4f, 0x8a, 0x7c]
theorem m2Fn_125__sz_c7 : m2Fn_125__c7.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c7 : m2Fn_125__b7 = (m2Fn_125__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c7 : m2Fn_125__c7.all validOpEncoding = true := by decide
def m2Fn_125__c8 : Array Opcode := #[.opToAltStack, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 3, .opRoll]
private def m2Fn_125__b8 : List UInt8 := [0x6b, 0x51, 0x8a, 0x53, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x5a, 0x79, 0x01, 0x40, 0x8a, 0x56, 0x8a, 0x58, 0x7a, 0x51, 0x8a, 0x53, 0x8a, 0x53, 0x7a, 0x51, 0x8a, 0x5c, 0x7a, 0x5c, 0x7a, 0x5c, 0x7a, 0x53, 0x8a, 0x57, 0x8a, 0x53, 0x7a]
theorem m2Fn_125__sz_c8 : m2Fn_125__c8.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c8 : m2Fn_125__b8 = (m2Fn_125__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c8 : m2Fn_125__c8.all validOpEncoding = true := by decide
def m2Fn_125__c9 : Array Opcode := #[.opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x60, 0x03]), .opSplit, .opNip, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 5, .opInvoke, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opOver, .opSmallInt 14, .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .opDup, .opToAltStack, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x30, 0x05]), .push (.direct 1) (ByteArray.mk #[0x44])]
private def m2Fn_125__b9 : List UInt8 := [0x51, 0x8a, 0x58, 0x79, 0x02, 0x60, 0x03, 0x7f, 0x77, 0x51, 0x8a, 0x53, 0x8a, 0x57, 0x8a, 0x55, 0x8a, 0x57, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x55, 0x8a, 0x88, 0x01, 0x11, 0x8a, 0x7c, 0x78, 0x5e, 0x8a, 0x5a, 0x8a, 0x55, 0x8a, 0x76, 0x6b, 0x55, 0x79, 0x02, 0x30, 0x05, 0x01, 0x44]
theorem m2Fn_125__sz_c9 : m2Fn_125__c9.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c9 : m2Fn_125__b9 = (m2Fn_125__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c9 : m2Fn_125__c9.all validOpEncoding = true := by decide
def m2Fn_125__c10 : Array Opcode := #[.opInvoke, .opToAltStack, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opSmallInt 4, .opFromAltStack, .opFromAltStack, .opDup, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opInvoke, .opFromAltStack, .opDup, .opToAltStack, .opSmallInt 15, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opFromAltStack, .opFromAltStack, .opDrop, .opFromAltStack, .opSwap, .opToAltStack]
private def m2Fn_125__b10 : List UInt8 := [0x8a, 0x6b, 0x52, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x01, 0x3a, 0x8a, 0x54, 0x6c, 0x6c, 0x76, 0x6b, 0x01, 0x26, 0x8a, 0x01, 0x71, 0x8a, 0x6c, 0x76, 0x6b, 0x5f, 0x8a, 0x57, 0x79, 0x51, 0x8a, 0x53, 0x8a, 0x57, 0x8a, 0x6c, 0x6c, 0x75, 0x6c, 0x7c, 0x6b]
theorem m2Fn_125__sz_c10 : m2Fn_125__c10.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c10 : m2Fn_125__b10 = (m2Fn_125__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c10 : m2Fn_125__c10.all validOpEncoding = true := by decide
def m2Fn_125__c11 : Array Opcode := #[.push .op0 ByteArray.empty, .opSmallInt 13, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opDup, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x03]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opEqualVerify, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opToAltStack, .opSmallInt 5, .opRoll, .opOver, .opSmallInt 14, .opInvoke, .opToAltStack, .opSmallInt 7, .opRoll, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x82]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opFromAltStack, .opFromAltStack]
private def m2Fn_125__b11 : List UInt8 := [0x00, 0x5d, 0x52, 0x01, 0x35, 0x8a, 0x76, 0x5a, 0x79, 0x02, 0xb0, 0x03, 0x01, 0x1f, 0x8a, 0x88, 0x55, 0x7a, 0x01, 0x30, 0x7f, 0x6b, 0x55, 0x7a, 0x78, 0x5e, 0x8a, 0x6b, 0x57, 0x7a, 0x52, 0x7a, 0x01, 0x82, 0x8a, 0x53, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x51, 0x8a, 0x53, 0x8a, 0x6c, 0x6c]
theorem m2Fn_125__sz_c11 : m2Fn_125__c11.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c11 : m2Fn_125__b11 = (m2Fn_125__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c11 : m2Fn_125__c11.all validOpEncoding = true := by decide
def m2Fn_125__c12 : Array Opcode := #[.opFromAltStack, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 3, .opRoll, .opToAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opSmallInt 5, .opInvoke, .opEqualVerify, .opFromAltStack, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .opDup, .opToAltStack, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x48, 0x05]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opDup]
private def m2Fn_125__b12 : List UInt8 := [0x6c, 0x51, 0x8a, 0x58, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x51, 0x8a, 0x53, 0x8a, 0x53, 0x7a, 0x6b, 0x53, 0x7a, 0x6b, 0x57, 0x8a, 0x55, 0x8a, 0x01, 0x25, 0x8a, 0x55, 0x8a, 0x88, 0x6c, 0x5a, 0x8a, 0x55, 0x8a, 0x76, 0x6b, 0x55, 0x79, 0x02, 0x48, 0x05, 0x01, 0x44, 0x8a, 0x76]
theorem m2Fn_125__sz_c12 : m2Fn_125__c12.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c12 : m2Fn_125__b12 = (m2Fn_125__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c12 : m2Fn_125__c12.all validOpEncoding = true := by decide
def m2Fn_125__c13 : Array Opcode := #[.opToAltStack, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x60, 0x05]), .opSmallInt 4, .opInvoke, .opEqualVerify, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opInvoke, .opFromAltStack, .opSmallInt 15, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opInvoke, .opSmallInt 11]
private def m2Fn_125__b13 : List UInt8 := [0x6b, 0x55, 0x79, 0x02, 0x60, 0x05, 0x54, 0x8a, 0x88, 0x53, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x75, 0x01, 0x3a, 0x8a, 0x01, 0x20, 0x6c, 0x6c, 0x01, 0x26, 0x8a, 0x01, 0x71, 0x8a, 0x6c, 0x5f, 0x8a, 0x57, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x51, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x8a, 0x5b]
theorem m2Fn_125__sz_c13 : m2Fn_125__c13.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c13 : m2Fn_125__b13 = (m2Fn_125__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c13 : m2Fn_125__c13.all validOpEncoding = true := by decide
def m2Fn_125__c14 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 12, .opPick, .push (.direct 2) (ByteArray.mk #[0x60, 0x03]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 1) (ByteArray.mk #[0x44]), .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 4, .opRoll, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke]
private def m2Fn_125__b14 : List UInt8 := [0x79, 0x01, 0x48, 0x8a, 0x5c, 0x79, 0x02, 0x60, 0x03, 0x7f, 0x77, 0x01, 0x48, 0x8a, 0x00, 0xca, 0x01, 0x44, 0x54, 0x8a, 0x01, 0x48, 0x8a, 0x5a, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x01, 0x21, 0x8a, 0x53, 0x8a, 0x57, 0x8a, 0x54, 0x7a, 0x75, 0x54, 0x7a, 0x75, 0x54, 0x7a, 0x75, 0x6c, 0x01, 0x25, 0x8a]
theorem m2Fn_125__sz_c14 : m2Fn_125__c14.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c14 : m2Fn_125__b14 = (m2Fn_125__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c14 : m2Fn_125__c14.all validOpEncoding = true := by decide
def m2Fn_125__c15 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x05]), .opSplit, .opNip, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x00, 0x08]), .opSmallInt 5, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x00]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x78, 0x05]), .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1a]), .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 10, .opPick]
private def m2Fn_125__b15 : List UInt8 := [0x54, 0x7a, 0x55, 0x79, 0x02, 0xd8, 0x05, 0x7f, 0x77, 0x6b, 0x02, 0x00, 0x08, 0x55, 0x56, 0x01, 0x35, 0x8a, 0x56, 0x79, 0x02, 0xb0, 0x00, 0x7f, 0x77, 0x01, 0x78, 0x01, 0x53, 0x8a, 0x01, 0x20, 0x01, 0x19, 0x8a, 0x88, 0x01, 0x49, 0x8a, 0x02, 0x78, 0x05, 0x01, 0x6c, 0x8a, 0x01, 0x1a, 0x7f, 0x6b, 0x01, 0x1a, 0x01, 0x47, 0x8a, 0x01, 0x17, 0x8a, 0x5a, 0x79]
theorem m2Fn_125__sz_c15 : m2Fn_125__c15.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c15 : m2Fn_125__b15 = (m2Fn_125__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c15 : m2Fn_125__c15.all validOpEncoding = true := by decide
def m2Fn_125__c16 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x90, 0x05]), .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opSmallInt 4, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x28, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x05]), .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit]
private def m2Fn_125__b16 : List UInt8 := [0x02, 0x90, 0x05, 0x01, 0x61, 0x8a, 0x54, 0x01, 0x1e, 0x8a, 0x55, 0x01, 0x1e, 0x8a, 0x56, 0x01, 0x1e, 0x8a, 0x6c, 0x6c, 0x01, 0x25, 0x8a, 0x01, 0x20, 0x54, 0x56, 0x01, 0x35, 0x8a, 0x56, 0x79, 0x02, 0x28, 0x01, 0x7f, 0x77, 0x01, 0x60, 0x01, 0x53, 0x8a, 0x01, 0x40, 0x01, 0x19, 0x8a, 0x88, 0x01, 0x49, 0x8a, 0x02, 0xa8, 0x05, 0x01, 0x6c, 0x8a, 0x01, 0x11, 0x7f]
theorem m2Fn_125__sz_c16 : m2Fn_125__c16.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c16 : m2Fn_125__b16 = (m2Fn_125__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c16 : m2Fn_125__c16.all validOpEncoding = true := by decide
def m2Fn_125__c17 : Array Opcode := #[.opToAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x05]), .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x00, 0x08]), .opSmallInt 3, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .opEqualVerify, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opToAltStack]
private def m2Fn_125__b17 : List UInt8 := [0x6b, 0x01, 0x11, 0x01, 0x47, 0x8a, 0x01, 0x17, 0x8a, 0x5a, 0x79, 0x02, 0xc0, 0x05, 0x01, 0x61, 0x8a, 0x57, 0x01, 0x1e, 0x8a, 0x58, 0x01, 0x1e, 0x8a, 0x6c, 0x6c, 0x01, 0x25, 0x8a, 0x02, 0x00, 0x08, 0x53, 0x56, 0x01, 0x35, 0x8a, 0x56, 0x79, 0x02, 0x88, 0x01, 0x7f, 0x77, 0x01, 0x48, 0x7f, 0x75, 0x88, 0x54, 0x7a, 0x02, 0x00, 0x0c, 0x7f, 0x6b]
theorem m2Fn_125__sz_c17 : m2Fn_125__c17.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c17 : m2Fn_125__b17 = (m2Fn_125__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c17 : m2Fn_125__c17.all validOpEncoding = true := by decide
def m2Fn_125__c18 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSwap, .opSmallInt 14, .opInvoke, .opFromAltStack, .opSwap, .push .op0 ByteArray.empty, .opSmallInt 7, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x73]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opEqualVerify, .opSmallInt 4, .opRoll, .opSmallInt 8, .opSplit, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 4, .opRoll]
private def m2Fn_125__b18 : List UInt8 := [0x54, 0x7a, 0x7c, 0x5e, 0x8a, 0x6c, 0x7c, 0x00, 0x57, 0x53, 0x7a, 0x53, 0x7a, 0x56, 0x7a, 0x56, 0x7a, 0x56, 0x7a, 0x01, 0x73, 0x8a, 0x56, 0x79, 0x02, 0xd0, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x88, 0x54, 0x7a, 0x58, 0x7f, 0x82, 0x77, 0x91, 0x69, 0x54, 0x7a]
theorem m2Fn_125__sz_c18 : m2Fn_125__c18.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c18 : m2Fn_125__b18 = (m2Fn_125__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c18 : m2Fn_125__c18.all validOpEncoding = true := by decide
def m2Fn_125__c19 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSplit, .opSmallInt 14, .opSplit, .opToAltStack, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .opDrop, .opFromAltStack, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xba, 0x24]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify, .opDrop, .opSmallInt 1]
private def m2Fn_125__b19 : List UInt8 := [0x7c, 0x01, 0x20, 0x01, 0x51, 0x8a, 0x6c, 0x01, 0x20, 0x8a, 0x7f, 0x5e, 0x7f, 0x6b, 0x5e, 0x01, 0x47, 0x8a, 0x75, 0x6c, 0x82, 0x77, 0x91, 0x69, 0x55, 0x8a, 0x51, 0xca, 0x02, 0xba, 0x24, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x01, 0x18, 0x88, 0x01, 0x18, 0x7f, 0x75, 0x88, 0x75, 0x51]
theorem m2Fn_125__sz_c19 : m2Fn_125__c19.size = 38 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_125__enc_c19 : m2Fn_125__b19 = (m2Fn_125__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_125__val_c19 : m2Fn_125__c19.all validOpEncoding = true := by decide
def m2Fn_125__t0_0 : Array Opcode := m2Fn_125__c0 ++ m2Fn_125__c1
theorem m2Fn_125__sz_t0_0 : m2Fn_125__t0_0.size = 80 := by simp [m2Fn_125__t0_0, m2Fn_125__sz_c0, m2Fn_125__sz_c1]
def m2Fn_125__t0_1 : Array Opcode := m2Fn_125__c2 ++ m2Fn_125__c3
theorem m2Fn_125__sz_t0_1 : m2Fn_125__t0_1.size = 80 := by simp [m2Fn_125__t0_1, m2Fn_125__sz_c2, m2Fn_125__sz_c3]
def m2Fn_125__t0_2 : Array Opcode := m2Fn_125__c4 ++ m2Fn_125__c5
theorem m2Fn_125__sz_t0_2 : m2Fn_125__t0_2.size = 80 := by simp [m2Fn_125__t0_2, m2Fn_125__sz_c4, m2Fn_125__sz_c5]
def m2Fn_125__t0_3 : Array Opcode := m2Fn_125__c6 ++ m2Fn_125__c7
theorem m2Fn_125__sz_t0_3 : m2Fn_125__t0_3.size = 80 := by simp [m2Fn_125__t0_3, m2Fn_125__sz_c6, m2Fn_125__sz_c7]
def m2Fn_125__t0_4 : Array Opcode := m2Fn_125__c8 ++ m2Fn_125__c9
theorem m2Fn_125__sz_t0_4 : m2Fn_125__t0_4.size = 80 := by simp [m2Fn_125__t0_4, m2Fn_125__sz_c8, m2Fn_125__sz_c9]
def m2Fn_125__t0_5 : Array Opcode := m2Fn_125__c10 ++ m2Fn_125__c11
theorem m2Fn_125__sz_t0_5 : m2Fn_125__t0_5.size = 80 := by simp [m2Fn_125__t0_5, m2Fn_125__sz_c10, m2Fn_125__sz_c11]
def m2Fn_125__t0_6 : Array Opcode := m2Fn_125__c12 ++ m2Fn_125__c13
theorem m2Fn_125__sz_t0_6 : m2Fn_125__t0_6.size = 80 := by simp [m2Fn_125__t0_6, m2Fn_125__sz_c12, m2Fn_125__sz_c13]
def m2Fn_125__t0_7 : Array Opcode := m2Fn_125__c14 ++ m2Fn_125__c15
theorem m2Fn_125__sz_t0_7 : m2Fn_125__t0_7.size = 80 := by simp [m2Fn_125__t0_7, m2Fn_125__sz_c14, m2Fn_125__sz_c15]
def m2Fn_125__t0_8 : Array Opcode := m2Fn_125__c16 ++ m2Fn_125__c17
theorem m2Fn_125__sz_t0_8 : m2Fn_125__t0_8.size = 80 := by simp [m2Fn_125__t0_8, m2Fn_125__sz_c16, m2Fn_125__sz_c17]
def m2Fn_125__t0_9 : Array Opcode := m2Fn_125__c18 ++ m2Fn_125__c19
theorem m2Fn_125__sz_t0_9 : m2Fn_125__t0_9.size = 78 := by simp [m2Fn_125__t0_9, m2Fn_125__sz_c18, m2Fn_125__sz_c19]
def m2Fn_125__t1_0 : Array Opcode := m2Fn_125__t0_0 ++ m2Fn_125__t0_1
theorem m2Fn_125__sz_t1_0 : m2Fn_125__t1_0.size = 160 := by simp [m2Fn_125__t1_0, m2Fn_125__sz_t0_0, m2Fn_125__sz_t0_1]
def m2Fn_125__t1_1 : Array Opcode := m2Fn_125__t0_2 ++ m2Fn_125__t0_3
theorem m2Fn_125__sz_t1_1 : m2Fn_125__t1_1.size = 160 := by simp [m2Fn_125__t1_1, m2Fn_125__sz_t0_2, m2Fn_125__sz_t0_3]
def m2Fn_125__t1_2 : Array Opcode := m2Fn_125__t0_4 ++ m2Fn_125__t0_5
theorem m2Fn_125__sz_t1_2 : m2Fn_125__t1_2.size = 160 := by simp [m2Fn_125__t1_2, m2Fn_125__sz_t0_4, m2Fn_125__sz_t0_5]
def m2Fn_125__t1_3 : Array Opcode := m2Fn_125__t0_6 ++ m2Fn_125__t0_7
theorem m2Fn_125__sz_t1_3 : m2Fn_125__t1_3.size = 160 := by simp [m2Fn_125__t1_3, m2Fn_125__sz_t0_6, m2Fn_125__sz_t0_7]
def m2Fn_125__t1_4 : Array Opcode := m2Fn_125__t0_8 ++ m2Fn_125__t0_9
theorem m2Fn_125__sz_t1_4 : m2Fn_125__t1_4.size = 158 := by simp [m2Fn_125__t1_4, m2Fn_125__sz_t0_8, m2Fn_125__sz_t0_9]
def m2Fn_125__t2_0 : Array Opcode := m2Fn_125__t1_0 ++ m2Fn_125__t1_1
theorem m2Fn_125__sz_t2_0 : m2Fn_125__t2_0.size = 320 := by simp [m2Fn_125__t2_0, m2Fn_125__sz_t1_0, m2Fn_125__sz_t1_1]
def m2Fn_125__t2_1 : Array Opcode := m2Fn_125__t1_2 ++ m2Fn_125__t1_3
theorem m2Fn_125__sz_t2_1 : m2Fn_125__t2_1.size = 320 := by simp [m2Fn_125__t2_1, m2Fn_125__sz_t1_2, m2Fn_125__sz_t1_3]
def m2Fn_125__t3_0 : Array Opcode := m2Fn_125__t2_0 ++ m2Fn_125__t2_1
theorem m2Fn_125__sz_t3_0 : m2Fn_125__t3_0.size = 640 := by simp [m2Fn_125__t3_0, m2Fn_125__sz_t2_0, m2Fn_125__sz_t2_1]
def m2Fn_125_Ops : Array Opcode := m2Fn_125__t3_0 ++ m2Fn_125__t1_4
theorem m2Fn_125_Ops_size : m2Fn_125_Ops.size = 798 := by simp [m2Fn_125_Ops, m2Fn_125__sz_t3_0, m2Fn_125__sz_t1_4]
private theorem m2Fn_125__toList_eq : m2Fn_125_Ops.toList = (m2Fn_125__c0.toList ++ m2Fn_125__c1.toList ++ m2Fn_125__c2.toList ++ m2Fn_125__c3.toList ++ m2Fn_125__c4.toList ++ m2Fn_125__c5.toList ++ m2Fn_125__c6.toList ++ m2Fn_125__c7.toList ++ m2Fn_125__c8.toList ++ m2Fn_125__c9.toList ++ m2Fn_125__c10.toList ++ m2Fn_125__c11.toList ++ m2Fn_125__c12.toList ++ m2Fn_125__c13.toList ++ m2Fn_125__c14.toList ++ m2Fn_125__c15.toList ++ m2Fn_125__c16.toList ++ m2Fn_125__c17.toList ++ m2Fn_125__c18.toList ++ m2Fn_125__c19.toList) := by
  simp only [m2Fn_125_Ops, m2Fn_125__t3_0, m2Fn_125__t2_1, m2Fn_125__t2_0, m2Fn_125__t1_4, m2Fn_125__t1_3, m2Fn_125__t1_2, m2Fn_125__t1_1, m2Fn_125__t1_0, m2Fn_125__t0_9, m2Fn_125__t0_8, m2Fn_125__t0_7, m2Fn_125__t0_6, m2Fn_125__t0_5, m2Fn_125__t0_4, m2Fn_125__t0_3, m2Fn_125__t0_2, m2Fn_125__t0_1, m2Fn_125__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_125__body_eq : m2FnBody_125.data.toList = [m2Fn_125__b0, m2Fn_125__b1, m2Fn_125__b2, m2Fn_125__b3, m2Fn_125__b4, m2Fn_125__b5, m2Fn_125__b6, m2Fn_125__b7, m2Fn_125__b8, m2Fn_125__b9, m2Fn_125__b10, m2Fn_125__b11, m2Fn_125__b12, m2Fn_125__b13, m2Fn_125__b14, m2Fn_125__b15, m2Fn_125__b16, m2Fn_125__b17, m2Fn_125__b18, m2Fn_125__b19].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_125.data.toList] [] [m2Fn_125__b0, m2Fn_125__b1, m2Fn_125__b2, m2Fn_125__b3, m2Fn_125__b4, m2Fn_125__b5, m2Fn_125__b6, m2Fn_125__b7, m2Fn_125__b8, m2Fn_125__b9, m2Fn_125__b10, m2Fn_125__b11, m2Fn_125__b12, m2Fn_125__b13, m2Fn_125__b14, m2Fn_125__b15, m2Fn_125__b16, m2Fn_125__b17, m2Fn_125__b18, m2Fn_125__b19] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_125_Body : decodeBytecode m2FnBody_125 = some m2Fn_125_Ops := by
  have hval : m2Fn_125_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_125_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_125__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_125__val_c0, m2_toList_all_of_array_all m2Fn_125__val_c1, m2_toList_all_of_array_all m2Fn_125__val_c2, m2_toList_all_of_array_all m2Fn_125__val_c3, m2_toList_all_of_array_all m2Fn_125__val_c4, m2_toList_all_of_array_all m2Fn_125__val_c5, m2_toList_all_of_array_all m2Fn_125__val_c6, m2_toList_all_of_array_all m2Fn_125__val_c7, m2_toList_all_of_array_all m2Fn_125__val_c8, m2_toList_all_of_array_all m2Fn_125__val_c9, m2_toList_all_of_array_all m2Fn_125__val_c10, m2_toList_all_of_array_all m2Fn_125__val_c11, m2_toList_all_of_array_all m2Fn_125__val_c12, m2_toList_all_of_array_all m2Fn_125__val_c13, m2_toList_all_of_array_all m2Fn_125__val_c14, m2_toList_all_of_array_all m2Fn_125__val_c15, m2_toList_all_of_array_all m2Fn_125__val_c16, m2_toList_all_of_array_all m2Fn_125__val_c17, m2_toList_all_of_array_all m2Fn_125__val_c18, m2_toList_all_of_array_all m2Fn_125__val_c19, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_125_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_125.data.toList = (m2Fn_125_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_125__body_eq, m2Fn_125__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_125__enc_c0, m2Fn_125__enc_c1, m2Fn_125__enc_c2, m2Fn_125__enc_c3, m2Fn_125__enc_c4, m2Fn_125__enc_c5, m2Fn_125__enc_c6, m2Fn_125__enc_c7, m2Fn_125__enc_c8, m2Fn_125__enc_c9, m2Fn_125__enc_c10, m2Fn_125__enc_c11, m2Fn_125__enc_c12, m2Fn_125__enc_c13, m2Fn_125__enc_c14, m2Fn_125__enc_c15, m2Fn_125__enc_c16, m2Fn_125__enc_c17, m2Fn_125__enc_c18, m2Fn_125__enc_c19]
  exact decode_of_list_eq m2FnBody_125 m2Fn_125_Ops henc hval
theorem m2Fn_125__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[0 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c0[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_0]; omega)]
  unfold m2Fn_125__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_0]; omega)]
  unfold m2Fn_125__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_125__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[40 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c1[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_0]; omega)]
  unfold m2Fn_125__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_0]; omega)]
  unfold m2Fn_125__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c0]; omega)]
  simp only [m2Fn_125__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[80 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c2[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_0]; omega)]
  unfold m2Fn_125__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_0]; omega)]
  simp only [m2Fn_125__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_125__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c2]; omega)]
theorem m2Fn_125__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[120 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c3[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_0]; omega)]
  unfold m2Fn_125__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_0]; omega)]
  simp only [m2Fn_125__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_125__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c2]; omega)]
  simp only [m2Fn_125__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[160 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c4[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_0]; omega)]
  simp only [m2Fn_125__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_125__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_2]; omega)]
  unfold m2Fn_125__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c4]; omega)]
theorem m2Fn_125__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[200 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c5[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_0]; omega)]
  simp only [m2Fn_125__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_125__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_2]; omega)]
  unfold m2Fn_125__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c4]; omega)]
  simp only [m2Fn_125__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c6 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[240 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c6[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_0]; omega)]
  simp only [m2Fn_125__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_125__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_2]; omega)]
  simp only [m2Fn_125__sz_t0_2, show 80 + i - 80 = i by omega]
  unfold m2Fn_125__t0_3
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c6]; omega)]
theorem m2Fn_125__op_c7 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[280 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c7[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t2_0]; omega)]
  unfold m2Fn_125__t2_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_0]; omega)]
  simp only [m2Fn_125__sz_t1_0, show 280 + i - 160 = 120 + i by omega]
  unfold m2Fn_125__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_2]; omega)]
  simp only [m2Fn_125__sz_t0_2, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_125__t0_3
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c6]; omega)]
  simp only [m2Fn_125__sz_c6, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c8 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[320 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c8[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 320 + i - 320 = i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_2]; omega)]
  unfold m2Fn_125__t1_2
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_4]; omega)]
  unfold m2Fn_125__t0_4
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c8]; omega)]
theorem m2Fn_125__op_c9 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[360 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c9[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 360 + i - 320 = 40 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_2]; omega)]
  unfold m2Fn_125__t1_2
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_4]; omega)]
  unfold m2Fn_125__t0_4
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c8]; omega)]
  simp only [m2Fn_125__sz_c8, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c10 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[400 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c10[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 400 + i - 320 = 80 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_2]; omega)]
  unfold m2Fn_125__t1_2
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_4]; omega)]
  simp only [m2Fn_125__sz_t0_4, show 80 + i - 80 = i by omega]
  unfold m2Fn_125__t0_5
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c10]; omega)]
theorem m2Fn_125__op_c11 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[440 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c11[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 440 + i - 320 = 120 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t1_2]; omega)]
  unfold m2Fn_125__t1_2
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_4]; omega)]
  simp only [m2Fn_125__sz_t0_4, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_125__t0_5
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c10]; omega)]
  simp only [m2Fn_125__sz_c10, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c12 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[480 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c12[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 480 + i - 320 = 160 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_2]; omega)]
  simp only [m2Fn_125__sz_t1_2, show 160 + i - 160 = i by omega]
  unfold m2Fn_125__t1_3
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_6]; omega)]
  unfold m2Fn_125__t0_6
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c12]; omega)]
theorem m2Fn_125__op_c13 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[520 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c13[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 520 + i - 320 = 200 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_2]; omega)]
  simp only [m2Fn_125__sz_t1_2, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_125__t1_3
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_6]; omega)]
  unfold m2Fn_125__t0_6
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c12]; omega)]
  simp only [m2Fn_125__sz_c12, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c14 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[560 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c14[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 560 + i - 320 = 240 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_2]; omega)]
  simp only [m2Fn_125__sz_t1_2, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_125__t1_3
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_6]; omega)]
  simp only [m2Fn_125__sz_t0_6, show 80 + i - 80 = i by omega]
  unfold m2Fn_125__t0_7
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c14]; omega)]
theorem m2Fn_125__op_c15 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[600 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c15[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t3_0]; omega)]
  unfold m2Fn_125__t3_0
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t2_0]; omega)]
  simp only [m2Fn_125__sz_t2_0, show 600 + i - 320 = 280 + i by omega]
  unfold m2Fn_125__t2_1
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t1_2]; omega)]
  simp only [m2Fn_125__sz_t1_2, show 280 + i - 160 = 120 + i by omega]
  unfold m2Fn_125__t1_3
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_6]; omega)]
  simp only [m2Fn_125__sz_t0_6, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_125__t0_7
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c14]; omega)]
  simp only [m2Fn_125__sz_c14, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c16 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[640 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c16[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t3_0]; omega)]
  simp only [m2Fn_125__sz_t3_0, show 640 + i - 640 = i by omega]
  unfold m2Fn_125__t1_4
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_8]; omega)]
  unfold m2Fn_125__t0_8
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c16]; omega)]
theorem m2Fn_125__op_c17 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[680 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c17[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t3_0]; omega)]
  simp only [m2Fn_125__sz_t3_0, show 680 + i - 640 = 40 + i by omega]
  unfold m2Fn_125__t1_4
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_t0_8]; omega)]
  unfold m2Fn_125__t0_8
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c16]; omega)]
  simp only [m2Fn_125__sz_c16, show 40 + i - 40 = i by omega]
theorem m2Fn_125__op_c18 (i : Nat) (hi : i < 40) :
    m2Fn_125_Ops[720 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c18[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t3_0]; omega)]
  simp only [m2Fn_125__sz_t3_0, show 720 + i - 640 = 80 + i by omega]
  unfold m2Fn_125__t1_4
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_8]; omega)]
  simp only [m2Fn_125__sz_t0_8, show 80 + i - 80 = i by omega]
  unfold m2Fn_125__t0_9
  rw [Array.getElem_append_left (by rw [m2Fn_125__sz_c18]; omega)]
theorem m2Fn_125__op_c19 (i : Nat) (hi : i < 38) :
    m2Fn_125_Ops[760 + i]'(by rw [m2Fn_125_Ops_size]; omega) = m2Fn_125__c19[i]'hi := by
  unfold m2Fn_125_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t3_0]; omega)]
  simp only [m2Fn_125__sz_t3_0, show 760 + i - 640 = 120 + i by omega]
  unfold m2Fn_125__t1_4
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_t0_8]; omega)]
  simp only [m2Fn_125__sz_t0_8, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_125__t0_9
  rw [Array.getElem_append_right (by rw [m2Fn_125__sz_c18]; omega)]
  simp only [m2Fn_125__sz_c18, show 40 + i - 40 = i by omega]
abbrev m2FnOps_125 := m2Fn_125_Ops
abbrev m2FnOps_125_size := m2Fn_125_Ops_size
abbrev decode_m2FnBody_125 := decode_m2Fn_125_Body
def m2Fn_126__c0 : Array Opcode := #[.opDepth, .opSmallInt 2, .opNumEqualVerify, .opNip, .opDup, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opDup, .push (.direct 2) (ByteArray.mk #[0xb0, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .opSplit, .opDrop, .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0x78, 0x02]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x03]), .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x48, 0x05]), .opSmallInt 4, .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0x30, 0x05]), .opSmallInt 4, .opInvoke, .opSmallInt 5, .opPick]
private def m2Fn_126__b0 : List UInt8 := [0x74, 0x52, 0x9d, 0x77, 0x76, 0x82, 0x77, 0x01, 0x18, 0x9d, 0x01, 0x38, 0x8a, 0x76, 0x02, 0xb0, 0x00, 0x7f, 0x77, 0x02, 0xc8, 0x01, 0x7f, 0x75, 0x51, 0x79, 0x02, 0x78, 0x02, 0x01, 0x1f, 0x8a, 0x52, 0x79, 0x02, 0xb0, 0x03, 0x01, 0x1f, 0x8a, 0x53, 0x79, 0x02, 0x48, 0x05, 0x54, 0x8a, 0x54, 0x79, 0x02, 0x30, 0x05, 0x54, 0x8a, 0x55, 0x79]
theorem m2Fn_126__sz_c0 : m2Fn_126__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_126__enc_c0 : m2Fn_126__b0 = (m2Fn_126__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_126__val_c0 : m2Fn_126__c0.all validOpEncoding = true := by decide
def m2Fn_126__c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x60, 0x05]), .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x83]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x78, 0x05]), .opSmallInt 4, .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0x28, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x72]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x05]), .opSmallInt 4, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke]
private def m2Fn_126__b1 : List UInt8 := [0x02, 0x60, 0x05, 0x54, 0x8a, 0x01, 0x83, 0x8a, 0x53, 0x79, 0x02, 0x78, 0x05, 0x54, 0x8a, 0x54, 0x79, 0x02, 0x28, 0x01, 0x7f, 0x77, 0x02, 0x50, 0x01, 0x7f, 0x75, 0x01, 0x72, 0x8a, 0x56, 0x79, 0x02, 0x90, 0x05, 0x54, 0x8a, 0x5f, 0x8a, 0x53, 0x8a, 0x57, 0x8a, 0x54, 0x01, 0x1d, 0x8a, 0x55, 0x01, 0x1d, 0x8a, 0x56, 0x01, 0x1d, 0x8a]
theorem m2Fn_126__sz_c1 : m2Fn_126__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_126__enc_c1 : m2Fn_126__b1 = (m2Fn_126__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_126__val_c1 : m2Fn_126__c1.all validOpEncoding = true := by decide
def m2Fn_126__c2 : Array Opcode := #[.opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x05]), .opSmallInt 4, .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x72]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x05]), .opSmallInt 4, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00])]
private def m2Fn_126__b2 : List UInt8 := [0x53, 0x79, 0x02, 0xa8, 0x05, 0x54, 0x8a, 0x54, 0x79, 0x02, 0x88, 0x01, 0x7f, 0x77, 0x02, 0xf0, 0x00, 0x7f, 0x75, 0x01, 0x72, 0x8a, 0x56, 0x79, 0x02, 0xc0, 0x05, 0x54, 0x8a, 0x5f, 0x8a, 0x53, 0x8a, 0x57, 0x8a, 0x57, 0x01, 0x1d, 0x8a, 0x58, 0x01, 0x1d, 0x8a, 0x01, 0x52, 0x8a, 0x54, 0x79, 0x02, 0xd0, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00]
theorem m2Fn_126__sz_c2 : m2Fn_126__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_126__enc_c2 : m2Fn_126__b2 = (m2Fn_126__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_126__val_c2 : m2Fn_126__c2.all validOpEncoding = true := by decide
def m2Fn_126__c3 : Array Opcode := #[.opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x84]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 5, .opInvoke, .opNip, .opEqualVerify, .opSmallInt 1]
private def m2Fn_126__b3 : List UInt8 := [0x7f, 0x75, 0x01, 0x84, 0x8a, 0x53, 0x8a, 0x55, 0x8a, 0x77, 0x88, 0x51]
theorem m2Fn_126__sz_c3 : m2Fn_126__c3.size = 11 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_126__enc_c3 : m2Fn_126__b3 = (m2Fn_126__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_126__val_c3 : m2Fn_126__c3.all validOpEncoding = true := by decide
def m2Fn_126__t0_0 : Array Opcode := m2Fn_126__c0 ++ m2Fn_126__c1
theorem m2Fn_126__sz_t0_0 : m2Fn_126__t0_0.size = 80 := by simp [m2Fn_126__t0_0, m2Fn_126__sz_c0, m2Fn_126__sz_c1]
def m2Fn_126__t0_1 : Array Opcode := m2Fn_126__c2 ++ m2Fn_126__c3
theorem m2Fn_126__sz_t0_1 : m2Fn_126__t0_1.size = 51 := by simp [m2Fn_126__t0_1, m2Fn_126__sz_c2, m2Fn_126__sz_c3]
def m2Fn_126_Ops : Array Opcode := m2Fn_126__t0_0 ++ m2Fn_126__t0_1
theorem m2Fn_126_Ops_size : m2Fn_126_Ops.size = 131 := by simp [m2Fn_126_Ops, m2Fn_126__sz_t0_0, m2Fn_126__sz_t0_1]
private theorem m2Fn_126__toList_eq : m2Fn_126_Ops.toList = (m2Fn_126__c0.toList ++ m2Fn_126__c1.toList ++ m2Fn_126__c2.toList ++ m2Fn_126__c3.toList) := by
  simp only [m2Fn_126_Ops, m2Fn_126__t0_1, m2Fn_126__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_126__body_eq : m2FnBody_126.data.toList = [m2Fn_126__b0, m2Fn_126__b1, m2Fn_126__b2, m2Fn_126__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_126.data.toList] [] [m2Fn_126__b0, m2Fn_126__b1, m2Fn_126__b2, m2Fn_126__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_126_Body : decodeBytecode m2FnBody_126 = some m2Fn_126_Ops := by
  have hval : m2Fn_126_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_126_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_126__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_126__val_c0, m2_toList_all_of_array_all m2Fn_126__val_c1, m2_toList_all_of_array_all m2Fn_126__val_c2, m2_toList_all_of_array_all m2Fn_126__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_126_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_126.data.toList = (m2Fn_126_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_126__body_eq, m2Fn_126__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_126__enc_c0, m2Fn_126__enc_c1, m2Fn_126__enc_c2, m2Fn_126__enc_c3]
  exact decode_of_list_eq m2FnBody_126 m2Fn_126_Ops henc hval
theorem m2Fn_126__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_126_Ops[0 + i]'(by rw [m2Fn_126_Ops_size]; omega) = m2Fn_126__c0[i]'hi := by
  unfold m2Fn_126_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_126__sz_t0_0]; omega)]
  unfold m2Fn_126__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_126__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_126__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_126_Ops[40 + i]'(by rw [m2Fn_126_Ops_size]; omega) = m2Fn_126__c1[i]'hi := by
  unfold m2Fn_126_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_126__sz_t0_0]; omega)]
  unfold m2Fn_126__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_126__sz_c0]; omega)]
  simp only [m2Fn_126__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_126__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_126_Ops[80 + i]'(by rw [m2Fn_126_Ops_size]; omega) = m2Fn_126__c2[i]'hi := by
  unfold m2Fn_126_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_126__sz_t0_0]; omega)]
  simp only [m2Fn_126__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_126__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_126__sz_c2]; omega)]
theorem m2Fn_126__op_c3 (i : Nat) (hi : i < 11) :
    m2Fn_126_Ops[120 + i]'(by rw [m2Fn_126_Ops_size]; omega) = m2Fn_126__c3[i]'hi := by
  unfold m2Fn_126_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_126__sz_t0_0]; omega)]
  simp only [m2Fn_126__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_126__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_126__sz_c2]; omega)]
  simp only [m2Fn_126__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_126 := m2Fn_126_Ops
abbrev m2FnOps_126_size := m2Fn_126_Ops_size
abbrev decode_m2FnBody_126 := decode_m2Fn_126_Body
def m2FnOps_127 : Array Opcode := #[.opDepth, .opSmallInt 3, .opNumEqualVerify, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x3c]), .opNum2Bin, .opEqualVerify, .opOver, .opSha256, .push (.direct 32) (ByteArray.mk #[0x4e, 0x32, 0xc8, 0xd5, 0xc0, 0xbf, 0xcc, 0x51, 0x43, 0xdd, 0x1d, 0xe9, 0xe7, 0xb2, 0x50, 0x77, 0xa2, 0x81, 0xa6, 0x63, 0xa6, 0x35, 0xb2, 0x20, 0x10, 0x33, 0xd2, 0x26, 0xd4, 0x39, 0x00, 0x03]), .opEqualVerify, .opSwap, .push (.direct 1) (ByteArray.mk #[0x63]), .opDefine, .push (.direct 1) (ByteArray.mk #[0x63]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_m2FnBody_127 : decodeBytecode m2FnBody_127 = some m2FnOps_127 :=
  decode_direct_small m2FnBody_127 m2FnOps_127 (by decide) (by decide)
theorem m2FnOps_127_size : m2FnOps_127.size = 16 := rfl
def m2Fn_128__c0 : Array Opcode := #[.opDepth, .opSmallInt 14, .opNumEqualVerify, .push .op0 ByteArray.empty, .push (.direct 2) (ByteArray.mk #[0xd6, 0x06]), .opNum2Bin, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opOver, .opSmallInt 14, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke, .opPick, .opSmallInt 13, .opInvoke, .push .op0 ByteArray.empty, .opNumEqualVerify, .opSmallInt 2, .opPick, .opSmallInt 1, .opSmallInt 2, .opInvoke, .push .op0 ByteArray.empty, .opNumEqual, .opNot, .opVerify, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 10, .opInvoke]
private def m2Fn_128__b0 : List UInt8 := [0x74, 0x5e, 0x9d, 0x00, 0x02, 0xd6, 0x06, 0x80, 0x88, 0x01, 0x38, 0x8a, 0x01, 0x60, 0x01, 0x19, 0x8a, 0x78, 0x5e, 0x8a, 0x6b, 0x01, 0x6b, 0x8a, 0x79, 0x5d, 0x8a, 0x00, 0x9d, 0x52, 0x79, 0x51, 0x52, 0x8a, 0x00, 0x9c, 0x91, 0x69, 0x6c, 0x01, 0x17, 0x8a, 0x6b, 0x53, 0x7a, 0x5a, 0x8a]
theorem m2Fn_128__sz_c0 : m2Fn_128__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_128__enc_c0 : m2Fn_128__b0 = (m2Fn_128__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_128__val_c0 : m2Fn_128__c0.all validOpEncoding = true := by decide
def m2Fn_128__c1 : Array Opcode := #[.opSmallInt 11, .opInvoke, .opSwap, .opToAltStack, .opToAltStack, .opSmallInt 11, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 4, .opRoll, .opOver, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .opDup, .opToAltStack, .opSmallInt 13, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSwap, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 11, .opToAltStack, .opBegin, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x3b])]
private def m2Fn_128__b1 : List UInt8 := [0x5b, 0x8a, 0x7c, 0x6b, 0x6b, 0x5b, 0x8a, 0x76, 0x01, 0x2f, 0x8a, 0x54, 0x7a, 0x78, 0x01, 0x39, 0x8a, 0x53, 0x7a, 0x53, 0x79, 0x01, 0x5e, 0x8a, 0x76, 0x6b, 0x5d, 0x8a, 0x6c, 0x6c, 0x6c, 0x7c, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x5b, 0x6b, 0x65, 0x51, 0x01, 0x3b]
theorem m2Fn_128__sz_c1 : m2Fn_128__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_128__enc_c1 : m2Fn_128__b1 = (m2Fn_128__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_128__val_c1 : m2Fn_128__c1.all validOpEncoding = true := by decide
def m2Fn_128__c2 : Array Opcode := #[.opInvoke, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opCat, .opFromAltStack, .opCat, .opFromAltStack, .opCat, .opEqualVerify, .opSmallInt 1]
private def m2Fn_128__b2 : List UInt8 := [0x8a, 0x6c, 0x8c, 0x76, 0x6b, 0x91, 0x66, 0x6c, 0x75, 0x6b, 0x01, 0x33, 0x8a, 0x6b, 0x01, 0x33, 0x8a, 0x7e, 0x6c, 0x7e, 0x6c, 0x7e, 0x88, 0x51]
theorem m2Fn_128__sz_c2 : m2Fn_128__c2.size = 22 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_128__enc_c2 : m2Fn_128__b2 = (m2Fn_128__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_128__val_c2 : m2Fn_128__c2.all validOpEncoding = true := by decide
def m2Fn_128__t0_0 : Array Opcode := m2Fn_128__c0 ++ m2Fn_128__c1
theorem m2Fn_128__sz_t0_0 : m2Fn_128__t0_0.size = 80 := by simp [m2Fn_128__t0_0, m2Fn_128__sz_c0, m2Fn_128__sz_c1]
def m2Fn_128_Ops : Array Opcode := m2Fn_128__t0_0 ++ m2Fn_128__c2
theorem m2Fn_128_Ops_size : m2Fn_128_Ops.size = 102 := by simp [m2Fn_128_Ops, m2Fn_128__sz_t0_0, m2Fn_128__sz_c2]
private theorem m2Fn_128__toList_eq : m2Fn_128_Ops.toList = (m2Fn_128__c0.toList ++ m2Fn_128__c1.toList ++ m2Fn_128__c2.toList) := by
  simp only [m2Fn_128_Ops, m2Fn_128__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_128__body_eq : m2FnBody_128.data.toList = [m2Fn_128__b0, m2Fn_128__b1, m2Fn_128__b2].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_128.data.toList] [] [m2Fn_128__b0, m2Fn_128__b1, m2Fn_128__b2] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_128_Body : decodeBytecode m2FnBody_128 = some m2Fn_128_Ops := by
  have hval : m2Fn_128_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_128_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_128__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_128__val_c0, m2_toList_all_of_array_all m2Fn_128__val_c1, m2_toList_all_of_array_all m2Fn_128__val_c2, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_128_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_128.data.toList = (m2Fn_128_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_128__body_eq, m2Fn_128__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_128__enc_c0, m2Fn_128__enc_c1, m2Fn_128__enc_c2]
  exact decode_of_list_eq m2FnBody_128 m2Fn_128_Ops henc hval
theorem m2Fn_128__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_128_Ops[0 + i]'(by rw [m2Fn_128_Ops_size]; omega) = m2Fn_128__c0[i]'hi := by
  unfold m2Fn_128_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_128__sz_t0_0]; omega)]
  unfold m2Fn_128__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_128__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_128__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_128_Ops[40 + i]'(by rw [m2Fn_128_Ops_size]; omega) = m2Fn_128__c1[i]'hi := by
  unfold m2Fn_128_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_128__sz_t0_0]; omega)]
  unfold m2Fn_128__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_128__sz_c0]; omega)]
  simp only [m2Fn_128__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_128__op_c2 (i : Nat) (hi : i < 22) :
    m2Fn_128_Ops[80 + i]'(by rw [m2Fn_128_Ops_size]; omega) = m2Fn_128__c2[i]'hi := by
  unfold m2Fn_128_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_128__sz_t0_0]; omega)]
  simp only [m2Fn_128__sz_t0_0, show 80 + i - 80 = i by omega]
abbrev m2FnOps_128 := m2Fn_128_Ops
abbrev m2FnOps_128_size := m2Fn_128_Ops_size
abbrev decode_m2FnBody_128 := decode_m2Fn_128_Body
def m2Fn_129__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .opSplit, .opDrop, .opInputIndex, .opSmallInt 4, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opElse, .opInputIndex, .opSmallInt 5, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop, .opSmallInt 9, .opElse, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x12]), .opEndIf, .opEndIf, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opBegin, .opSmallInt 4, .opSplit]
private def m2Fn_129__b0 : List UInt8 := [0x01, 0x59, 0x8a, 0x56, 0x01, 0x60, 0x8a, 0x7f, 0x75, 0xc0, 0x54, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x75, 0x00, 0x67, 0xc0, 0x55, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x77, 0x01, 0x24, 0x7f, 0x75, 0x59, 0x67, 0x01, 0x48, 0x7f, 0x77, 0x01, 0x12, 0x68, 0x68, 0x6b, 0x01, 0x46, 0x8a, 0x65, 0x54, 0x7f]
theorem m2Fn_129__sz_c0 : m2Fn_129__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_129__enc_c0 : m2Fn_129__b0 = (m2Fn_129__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_129__val_c0 : m2Fn_129__c0.all validOpEncoding = true := by decide
def m2Fn_129__c1 : Array Opcode := #[.opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x10, 0x01]), .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opUntil, .opDrop, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x05]), .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke, .push (.direct 9) (ByteArray.mk #[0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91, 0x00]), .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 9, .opNum2Bin, .opFromAltStack, .opFromAltStack, .opRot, .opCat, .opToAltStack]
private def m2Fn_129__b1 : List UInt8 := [0x6b, 0x7c, 0x02, 0x10, 0x01, 0x01, 0x45, 0x8a, 0x66, 0x75, 0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x00, 0x01, 0x4b, 0x8a, 0x52, 0x7a, 0x75, 0x51, 0x79, 0x02, 0x90, 0x05, 0x01, 0x6a, 0x8a, 0x09, 0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91, 0x00, 0x01, 0x58, 0x8a, 0x65, 0x01, 0x68, 0x8a, 0x76, 0x01, 0x13, 0x8a, 0x59, 0x80, 0x6c, 0x6c, 0x7b, 0x7e, 0x6b]
theorem m2Fn_129__sz_c1 : m2Fn_129__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_129__enc_c1 : m2Fn_129__b1 = (m2Fn_129__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_129__val_c1 : m2Fn_129__c1.all validOpEncoding = true := by decide
def m2Fn_129__c2 : Array Opcode := #[.opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x28, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opBegin, .opFromAltStack, .opSmallInt 9, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x01]), .opSub, .opSplit]
private def m2Fn_129__b2 : List UInt8 := [0x82, 0x91, 0x66, 0x01, 0x57, 0x8a, 0x02, 0x28, 0x01, 0x7f, 0x77, 0x02, 0x50, 0x01, 0x7f, 0x75, 0x01, 0x3a, 0x8a, 0x65, 0x6c, 0x59, 0x7f, 0x6b, 0x81, 0x5e, 0x01, 0x67, 0x8a, 0x66, 0x6c, 0x75, 0x6c, 0x6c, 0x75, 0x6c, 0x75, 0x6b, 0x01, 0x1c, 0x8a, 0x01, 0x56, 0x8a, 0x65, 0x82, 0x02, 0x10, 0x01, 0x94, 0x7f]
theorem m2Fn_129__sz_c2 : m2Fn_129__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_129__enc_c2 : m2Fn_129__b2 = (m2Fn_129__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_129__val_c2 : m2Fn_129__c2.all validOpEncoding = true := by decide
def m2Fn_129__c3 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb0, 0x00]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opBegin, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x77])]
private def m2Fn_129__b3 : List UInt8 := [0x02, 0x00, 0x01, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x01, 0x55, 0x8a, 0x02, 0xb0, 0x00, 0x7f, 0x77, 0x01, 0x78, 0x7f, 0x75, 0x01, 0x18, 0x7f, 0x7c, 0x51, 0x8a, 0x5b, 0x8a, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x51, 0x8a, 0x5b, 0x8a, 0x7c, 0x01, 0x4a, 0x8a, 0x65, 0x5c, 0x7a, 0x5c, 0x7a, 0x01, 0x77]
theorem m2Fn_129__sz_c3 : m2Fn_129__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_129__enc_c3 : m2Fn_129__b3 = (m2Fn_129__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_129__val_c3 : m2Fn_129__c3.all validOpEncoding = true := by decide
def m2Fn_129__c4 : Array Opcode := #[.opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x08, 0xff, 0xff, 0xff, 0xf7, 0x00]), .push (.direct 1) (ByteArray.mk #[0x62]), .opInvoke, .opSmallInt 11, .opPick, .opSize, .opNip, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke]
private def m2Fn_129__b4 : List UInt8 := [0x8a, 0x56, 0x8a, 0x09, 0x01, 0x00, 0x00, 0x08, 0xff, 0xff, 0xff, 0xf7, 0x00, 0x01, 0x62, 0x8a, 0x5b, 0x79, 0x82, 0x77, 0x91, 0x66, 0x01, 0x64, 0x8a]
theorem m2Fn_129__sz_c4 : m2Fn_129__c4.size = 14 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_129__enc_c4 : m2Fn_129__b4 = (m2Fn_129__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_129__val_c4 : m2Fn_129__c4.all validOpEncoding = true := by decide
def m2Fn_129__t0_0 : Array Opcode := m2Fn_129__c0 ++ m2Fn_129__c1
theorem m2Fn_129__sz_t0_0 : m2Fn_129__t0_0.size = 80 := by simp [m2Fn_129__t0_0, m2Fn_129__sz_c0, m2Fn_129__sz_c1]
def m2Fn_129__t0_1 : Array Opcode := m2Fn_129__c2 ++ m2Fn_129__c3
theorem m2Fn_129__sz_t0_1 : m2Fn_129__t0_1.size = 80 := by simp [m2Fn_129__t0_1, m2Fn_129__sz_c2, m2Fn_129__sz_c3]
def m2Fn_129__t1_0 : Array Opcode := m2Fn_129__t0_0 ++ m2Fn_129__t0_1
theorem m2Fn_129__sz_t1_0 : m2Fn_129__t1_0.size = 160 := by simp [m2Fn_129__t1_0, m2Fn_129__sz_t0_0, m2Fn_129__sz_t0_1]
def m2Fn_129_Ops : Array Opcode := m2Fn_129__t1_0 ++ m2Fn_129__c4
theorem m2Fn_129_Ops_size : m2Fn_129_Ops.size = 174 := by simp [m2Fn_129_Ops, m2Fn_129__sz_t1_0, m2Fn_129__sz_c4]
private theorem m2Fn_129__toList_eq : m2Fn_129_Ops.toList = (m2Fn_129__c0.toList ++ m2Fn_129__c1.toList ++ m2Fn_129__c2.toList ++ m2Fn_129__c3.toList ++ m2Fn_129__c4.toList) := by
  simp only [m2Fn_129_Ops, m2Fn_129__t1_0, m2Fn_129__t0_1, m2Fn_129__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_129__body_eq : m2FnBody_129.data.toList = [m2Fn_129__b0, m2Fn_129__b1, m2Fn_129__b2, m2Fn_129__b3, m2Fn_129__b4].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_129.data.toList] [] [m2Fn_129__b0, m2Fn_129__b1, m2Fn_129__b2, m2Fn_129__b3, m2Fn_129__b4] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_129_Body : decodeBytecode m2FnBody_129 = some m2Fn_129_Ops := by
  have hval : m2Fn_129_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_129_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_129__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_129__val_c0, m2_toList_all_of_array_all m2Fn_129__val_c1, m2_toList_all_of_array_all m2Fn_129__val_c2, m2_toList_all_of_array_all m2Fn_129__val_c3, m2_toList_all_of_array_all m2Fn_129__val_c4, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_129_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_129.data.toList = (m2Fn_129_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_129__body_eq, m2Fn_129__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_129__enc_c0, m2Fn_129__enc_c1, m2Fn_129__enc_c2, m2Fn_129__enc_c3, m2Fn_129__enc_c4]
  exact decode_of_list_eq m2FnBody_129 m2Fn_129_Ops henc hval
theorem m2Fn_129__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_129_Ops[0 + i]'(by rw [m2Fn_129_Ops_size]; omega) = m2Fn_129__c0[i]'hi := by
  unfold m2Fn_129_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_t1_0]; omega)]
  unfold m2Fn_129__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_t0_0]; omega)]
  unfold m2Fn_129__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_129__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_129_Ops[40 + i]'(by rw [m2Fn_129_Ops_size]; omega) = m2Fn_129__c1[i]'hi := by
  unfold m2Fn_129_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_t1_0]; omega)]
  unfold m2Fn_129__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_t0_0]; omega)]
  unfold m2Fn_129__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_129__sz_c0]; omega)]
  simp only [m2Fn_129__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_129__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_129_Ops[80 + i]'(by rw [m2Fn_129_Ops_size]; omega) = m2Fn_129__c2[i]'hi := by
  unfold m2Fn_129_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_t1_0]; omega)]
  unfold m2Fn_129__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_129__sz_t0_0]; omega)]
  simp only [m2Fn_129__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_129__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_c2]; omega)]
theorem m2Fn_129__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_129_Ops[120 + i]'(by rw [m2Fn_129_Ops_size]; omega) = m2Fn_129__c3[i]'hi := by
  unfold m2Fn_129_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_129__sz_t1_0]; omega)]
  unfold m2Fn_129__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_129__sz_t0_0]; omega)]
  simp only [m2Fn_129__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_129__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_129__sz_c2]; omega)]
  simp only [m2Fn_129__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_129__op_c4 (i : Nat) (hi : i < 14) :
    m2Fn_129_Ops[160 + i]'(by rw [m2Fn_129_Ops_size]; omega) = m2Fn_129__c4[i]'hi := by
  unfold m2Fn_129_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_129__sz_t1_0]; omega)]
  simp only [m2Fn_129__sz_t1_0, show 160 + i - 160 = i by omega]
abbrev m2FnOps_129 := m2Fn_129_Ops
abbrev m2FnOps_129_size := m2Fn_129_Ops_size
abbrev decode_m2FnBody_129 := decode_m2Fn_129_Body
def m2Fn_130__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opAdd, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSplit, .opDrop, .opInputIndex, .opSmallInt 7, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opElse, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opNip, .opSmallInt 9, .opEndIf, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opUntil, .opDrop]
private def m2Fn_130__b0 : List UInt8 := [0x01, 0x59, 0x8a, 0x58, 0x01, 0x60, 0x8a, 0x01, 0x1a, 0x93, 0x7f, 0x77, 0x01, 0x20, 0x8a, 0x7f, 0x75, 0xc0, 0x57, 0x9c, 0x63, 0x01, 0x24, 0x7f, 0x75, 0x00, 0x67, 0x01, 0x24, 0x7f, 0x77, 0x59, 0x68, 0x6b, 0x01, 0x46, 0x8a, 0x65, 0x54, 0x7f, 0x6b, 0x7c, 0x02, 0x90, 0x01, 0x01, 0x45, 0x8a, 0x66, 0x75]
theorem m2Fn_130__sz_c0 : m2Fn_130__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_130__enc_c0 : m2Fn_130__b0 = (m2Fn_130__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_130__val_c0 : m2Fn_130__c0.all validOpEncoding = true := by decide
def m2Fn_130__c1 : Array Opcode := #[.opSize, .opNip, .opNot, .opVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x05]), .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke, .push (.direct 9) (ByteArray.mk #[0x9a, 0x75, 0x20, 0xbb, 0x93, 0xf5, 0x52, 0xea, 0x00]), .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .opSmallInt 9, .opNum2Bin, .opFromAltStack, .opFromAltStack, .opRot, .opCat, .opToAltStack, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSplit]
private def m2Fn_130__b1 : List UInt8 := [0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x01, 0x20, 0x01, 0x4b, 0x8a, 0x52, 0x7a, 0x75, 0x51, 0x79, 0x02, 0xc0, 0x05, 0x01, 0x6a, 0x8a, 0x09, 0x9a, 0x75, 0x20, 0xbb, 0x93, 0xf5, 0x52, 0xea, 0x00, 0x01, 0x58, 0x8a, 0x65, 0x01, 0x68, 0x8a, 0x59, 0x80, 0x6c, 0x6c, 0x7b, 0x7e, 0x6b, 0x82, 0x91, 0x66, 0x01, 0x57, 0x8a, 0x02, 0x88, 0x01, 0x7f, 0x77, 0x02, 0xf0, 0x00, 0x7f]
theorem m2Fn_130__sz_c1 : m2Fn_130__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_130__enc_c1 : m2Fn_130__b1 = (m2Fn_130__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_130__val_c1 : m2Fn_130__c1.all validOpEncoding = true := by decide
def m2Fn_130__c2 : Array Opcode := #[.opDrop, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opBegin, .opFromAltStack, .opSmallInt 9, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot]
private def m2Fn_130__b2 : List UInt8 := [0x75, 0x01, 0x3a, 0x8a, 0x65, 0x6c, 0x59, 0x7f, 0x6b, 0x81, 0x5a, 0x01, 0x67, 0x8a, 0x66, 0x6c, 0x75, 0x6c, 0x6c, 0x75, 0x6c, 0x75, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x01, 0x56, 0x8a, 0x65, 0x82, 0x02, 0x90, 0x01, 0x94, 0x7f, 0x02, 0x80, 0x01, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91]
theorem m2Fn_130__sz_c2 : m2Fn_130__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_130__enc_c2 : m2Fn_130__b2 = (m2Fn_130__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_130__val_c2 : m2Fn_130__c2.all validOpEncoding = true := by decide
def m2Fn_130__c3 : Array Opcode := #[.opUntil, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x28, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opBegin, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .push (.direct 1) (ByteArray.mk #[0x78]), .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00]), .push (.direct 1) (ByteArray.mk #[0x62]), .opInvoke, .opSmallInt 12, .opPick, .opSize, .opNip, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke]
private def m2Fn_130__b3 : List UInt8 := [0x66, 0x01, 0x55, 0x8a, 0x02, 0x28, 0x01, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x01, 0x4a, 0x8a, 0x65, 0x5d, 0x7a, 0x5d, 0x7a, 0x01, 0x78, 0x8a, 0x56, 0x8a, 0x09, 0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00, 0x01, 0x62, 0x8a, 0x5c, 0x79, 0x82, 0x77, 0x91, 0x66, 0x01, 0x64, 0x8a]
theorem m2Fn_130__sz_c3 : m2Fn_130__c3.size = 31 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_130__enc_c3 : m2Fn_130__b3 = (m2Fn_130__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_130__val_c3 : m2Fn_130__c3.all validOpEncoding = true := by decide
def m2Fn_130__t0_0 : Array Opcode := m2Fn_130__c0 ++ m2Fn_130__c1
theorem m2Fn_130__sz_t0_0 : m2Fn_130__t0_0.size = 80 := by simp [m2Fn_130__t0_0, m2Fn_130__sz_c0, m2Fn_130__sz_c1]
def m2Fn_130__t0_1 : Array Opcode := m2Fn_130__c2 ++ m2Fn_130__c3
theorem m2Fn_130__sz_t0_1 : m2Fn_130__t0_1.size = 71 := by simp [m2Fn_130__t0_1, m2Fn_130__sz_c2, m2Fn_130__sz_c3]
def m2Fn_130_Ops : Array Opcode := m2Fn_130__t0_0 ++ m2Fn_130__t0_1
theorem m2Fn_130_Ops_size : m2Fn_130_Ops.size = 151 := by simp [m2Fn_130_Ops, m2Fn_130__sz_t0_0, m2Fn_130__sz_t0_1]
private theorem m2Fn_130__toList_eq : m2Fn_130_Ops.toList = (m2Fn_130__c0.toList ++ m2Fn_130__c1.toList ++ m2Fn_130__c2.toList ++ m2Fn_130__c3.toList) := by
  simp only [m2Fn_130_Ops, m2Fn_130__t0_1, m2Fn_130__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_130__body_eq : m2FnBody_130.data.toList = [m2Fn_130__b0, m2Fn_130__b1, m2Fn_130__b2, m2Fn_130__b3].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_130.data.toList] [] [m2Fn_130__b0, m2Fn_130__b1, m2Fn_130__b2, m2Fn_130__b3] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_130_Body : decodeBytecode m2FnBody_130 = some m2Fn_130_Ops := by
  have hval : m2Fn_130_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_130_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_130__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_130__val_c0, m2_toList_all_of_array_all m2Fn_130__val_c1, m2_toList_all_of_array_all m2Fn_130__val_c2, m2_toList_all_of_array_all m2Fn_130__val_c3, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_130_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_130.data.toList = (m2Fn_130_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_130__body_eq, m2Fn_130__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_130__enc_c0, m2Fn_130__enc_c1, m2Fn_130__enc_c2, m2Fn_130__enc_c3]
  exact decode_of_list_eq m2FnBody_130 m2Fn_130_Ops henc hval
theorem m2Fn_130__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_130_Ops[0 + i]'(by rw [m2Fn_130_Ops_size]; omega) = m2Fn_130__c0[i]'hi := by
  unfold m2Fn_130_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_130__sz_t0_0]; omega)]
  unfold m2Fn_130__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_130__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_130__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_130_Ops[40 + i]'(by rw [m2Fn_130_Ops_size]; omega) = m2Fn_130__c1[i]'hi := by
  unfold m2Fn_130_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_130__sz_t0_0]; omega)]
  unfold m2Fn_130__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_130__sz_c0]; omega)]
  simp only [m2Fn_130__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_130__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_130_Ops[80 + i]'(by rw [m2Fn_130_Ops_size]; omega) = m2Fn_130__c2[i]'hi := by
  unfold m2Fn_130_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_130__sz_t0_0]; omega)]
  simp only [m2Fn_130__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_130__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_130__sz_c2]; omega)]
theorem m2Fn_130__op_c3 (i : Nat) (hi : i < 31) :
    m2Fn_130_Ops[120 + i]'(by rw [m2Fn_130_Ops_size]; omega) = m2Fn_130__c3[i]'hi := by
  unfold m2Fn_130_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_130__sz_t0_0]; omega)]
  simp only [m2Fn_130__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_130__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_130__sz_c2]; omega)]
  simp only [m2Fn_130__sz_c2, show 40 + i - 40 = i by omega]
abbrev m2FnOps_130 := m2Fn_130_Ops
abbrev m2FnOps_130_size := m2Fn_130_Ops_size
abbrev decode_m2FnBody_130 := decode_m2Fn_130_Body
def m2Fn_131__c0 : Array Opcode := #[.opDepth, .opInputIndex, .opSmallInt 10, .opNumEqual, .opIf, .opSmallInt 7, .opElse, .opSmallInt 3, .opEndIf, .opNumEqualVerify, .opDup, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xc0, 0x10]), .opDup, .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .opCat, .opBin2Num, .opSmallInt 2, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x1a]), .opAdd, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opAdd, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSplit, .opDrop, .opInputIndex, .opSmallInt 9, .opNumEqual, .opIf, .push (.direct 1) (ByteArray.mk #[0x1c])]
private def m2Fn_131__b0 : List UInt8 := [0x74, 0xc0, 0x5a, 0x9c, 0x63, 0x57, 0x67, 0x53, 0x68, 0x9d, 0x76, 0x82, 0x77, 0x02, 0xc0, 0x10, 0x76, 0x01, 0x6d, 0x8a, 0x7e, 0x81, 0x52, 0x8d, 0x01, 0x1a, 0x93, 0x7f, 0x77, 0x01, 0x20, 0x8a, 0x01, 0x11, 0x93, 0x7f, 0x77, 0x01, 0x20, 0x8a, 0x7f, 0x75, 0xc0, 0x59, 0x9c, 0x63, 0x01, 0x1c]
theorem m2Fn_131__sz_c0 : m2Fn_131__c0.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c0 : m2Fn_131__b0 = (m2Fn_131__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c0 : m2Fn_131__c0.all validOpEncoding = true := by decide
def m2Fn_131__c1 : Array Opcode := #[.opSplit, .opDrop, .push .op0 ByteArray.empty, .opElse, .push (.direct 1) (ByteArray.mk #[0x1c]), .opSplit, .opNip, .opSmallInt 7, .opEndIf, .opDrop, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0xd0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opUntil, .opDrop, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .opToAltStack]
private def m2Fn_131__b1 : List UInt8 := [0x7f, 0x75, 0x00, 0x67, 0x01, 0x1c, 0x7f, 0x77, 0x57, 0x68, 0x75, 0x01, 0x46, 0x8a, 0x65, 0x54, 0x7f, 0x6b, 0x7c, 0x02, 0xd0, 0x00, 0x01, 0x45, 0x8a, 0x66, 0x75, 0x82, 0x77, 0x91, 0x69, 0x52, 0x79, 0x01, 0x40, 0x01, 0x4b, 0x8a, 0x51, 0x79, 0x02, 0x88, 0x01, 0x7f, 0x77, 0x01, 0x48, 0x7f, 0x75, 0x6b]
theorem m2Fn_131__sz_c1 : m2Fn_131__c1.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c1 : m2Fn_131__b1 = (m2Fn_131__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c1 : m2Fn_131__c1.all validOpEncoding = true := by decide
def m2Fn_131__c2 : Array Opcode := #[.op1Negate, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x6f]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x69]), .opInvoke, .op2Drop, .op2Drop, .op2Drop, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xd0, 0x00]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 10, .opRoll, .opSmallInt 10]
private def m2Fn_131__b2 : List UInt8 := [0x4f, 0x6b, 0x09, 0x9b, 0x0b, 0xbb, 0x71, 0xfc, 0x93, 0x1f, 0xc0, 0x00, 0x56, 0x01, 0x6f, 0x8a, 0x56, 0x01, 0x69, 0x8a, 0x6d, 0x6d, 0x6d, 0x00, 0x54, 0x79, 0x65, 0x82, 0x02, 0xd0, 0x00, 0x94, 0x7f, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x75, 0x6c, 0x01, 0x4a, 0x8a, 0x4f, 0x6b, 0x65, 0x5a, 0x7a, 0x5a]
theorem m2Fn_131__sz_c2 : m2Fn_131__c2.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c2 : m2Fn_131__b2 = (m2Fn_131__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c2 : m2Fn_131__c2.all validOpEncoding = true := by decide
def m2Fn_131__c3 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x79]), .opInvoke, .opToAltStack, .opSmallInt 6, .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opToAltStack, .opSmallInt 9, .opPick, .opSize, .opNip, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x7b]), .opInvoke, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x7c]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x20, 0xff, 0xff, 0xff, 0xdf, 0x00]), .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke]
private def m2Fn_131__b3 : List UInt8 := [0x7a, 0x01, 0x79, 0x8a, 0x6b, 0x56, 0x8a, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x6b, 0x59, 0x79, 0x82, 0x77, 0x91, 0x66, 0x01, 0x1c, 0x8a, 0x01, 0x52, 0x8a, 0x01, 0x7b, 0x8a, 0x65, 0x6c, 0x01, 0x7c, 0x8a, 0x6c, 0x6c, 0x6c, 0x56, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x20, 0xff, 0xff, 0xff, 0xdf, 0x00, 0x01, 0x13, 0x8a, 0x01, 0x6e, 0x8a]
theorem m2Fn_131__sz_c3 : m2Fn_131__c3.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c3 : m2Fn_131__b3 = (m2Fn_131__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c3 : m2Fn_131__c3.all validOpEncoding = true := by decide
def m2Fn_131__c4 : Array Opcode := #[.opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot, .opNumEqualVerify, .opNumEqualVerify, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opBegin, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opInputIndex, .opSmallInt 10, .opNumEqual, .opIf, .opSmallInt 3, .opInputBytecode, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x70, 0x01]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x70, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit]
private def m2Fn_131__b4 : List UInt8 := [0x53, 0x7a, 0x9d, 0x7b, 0x9d, 0x9d, 0x6c, 0x76, 0x00, 0x9f, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x02, 0x80, 0x00, 0x65, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0xc0, 0x5a, 0x9c, 0x63, 0x53, 0xca, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0x70, 0x01, 0x88, 0x02, 0x70, 0x01, 0x7f, 0x75, 0x01, 0x20, 0x7f]
theorem m2Fn_131__sz_c4 : m2Fn_131__c4.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c4 : m2Fn_131__b4 = (m2Fn_131__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c4 : m2Fn_131__c4.all validOpEncoding = true := by decide
def m2Fn_131__c5 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 11, .opInvoke, .opToAltStack, .opSmallInt 15, .opInvoke, .opSmallInt 11, .opInvoke, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opCat, .opFromAltStack, .opSwap, .opCat, .opCat, .opEqualVerify, .opEndIf, .opDepth, .opNot]
private def m2Fn_131__b5 : List UInt8 := [0x01, 0x18, 0x7f, 0x01, 0x11, 0x8a, 0x5f, 0x8a, 0x5b, 0x8a, 0x6b, 0x5f, 0x8a, 0x5b, 0x8a, 0x6c, 0x6c, 0x51, 0x01, 0x3b, 0x8a, 0x51, 0x01, 0x3b, 0x8a, 0x00, 0x01, 0x3b, 0x8a, 0x6b, 0x01, 0x33, 0x8a, 0x6b, 0x01, 0x33, 0x8a, 0x6c, 0x7e, 0x6c, 0x7c, 0x7e, 0x7e, 0x88, 0x68, 0x74, 0x91]
theorem m2Fn_131__sz_c5 : m2Fn_131__c5.size = 40 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c5 : m2Fn_131__b5 = (m2Fn_131__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c5 : m2Fn_131__c5.all validOpEncoding = true := by decide
def m2Fn_131__c6 : Array Opcode := #[.opVerify, .opSmallInt 1]
private def m2Fn_131__b6 : List UInt8 := [0x69, 0x51]
theorem m2Fn_131__sz_c6 : m2Fn_131__c6.size = 2 := rfl
set_option maxHeartbeats 800000 in
private theorem m2Fn_131__enc_c6 : m2Fn_131__b6 = (m2Fn_131__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2Fn_131__val_c6 : m2Fn_131__c6.all validOpEncoding = true := by decide
def m2Fn_131__t0_0 : Array Opcode := m2Fn_131__c0 ++ m2Fn_131__c1
theorem m2Fn_131__sz_t0_0 : m2Fn_131__t0_0.size = 80 := by simp [m2Fn_131__t0_0, m2Fn_131__sz_c0, m2Fn_131__sz_c1]
def m2Fn_131__t0_1 : Array Opcode := m2Fn_131__c2 ++ m2Fn_131__c3
theorem m2Fn_131__sz_t0_1 : m2Fn_131__t0_1.size = 80 := by simp [m2Fn_131__t0_1, m2Fn_131__sz_c2, m2Fn_131__sz_c3]
def m2Fn_131__t0_2 : Array Opcode := m2Fn_131__c4 ++ m2Fn_131__c5
theorem m2Fn_131__sz_t0_2 : m2Fn_131__t0_2.size = 80 := by simp [m2Fn_131__t0_2, m2Fn_131__sz_c4, m2Fn_131__sz_c5]
def m2Fn_131__t1_0 : Array Opcode := m2Fn_131__t0_0 ++ m2Fn_131__t0_1
theorem m2Fn_131__sz_t1_0 : m2Fn_131__t1_0.size = 160 := by simp [m2Fn_131__t1_0, m2Fn_131__sz_t0_0, m2Fn_131__sz_t0_1]
def m2Fn_131__t1_1 : Array Opcode := m2Fn_131__t0_2 ++ m2Fn_131__c6
theorem m2Fn_131__sz_t1_1 : m2Fn_131__t1_1.size = 82 := by simp [m2Fn_131__t1_1, m2Fn_131__sz_t0_2, m2Fn_131__sz_c6]
def m2Fn_131_Ops : Array Opcode := m2Fn_131__t1_0 ++ m2Fn_131__t1_1
theorem m2Fn_131_Ops_size : m2Fn_131_Ops.size = 242 := by simp [m2Fn_131_Ops, m2Fn_131__sz_t1_0, m2Fn_131__sz_t1_1]
private theorem m2Fn_131__toList_eq : m2Fn_131_Ops.toList = (m2Fn_131__c0.toList ++ m2Fn_131__c1.toList ++ m2Fn_131__c2.toList ++ m2Fn_131__c3.toList ++ m2Fn_131__c4.toList ++ m2Fn_131__c5.toList ++ m2Fn_131__c6.toList) := by
  simp only [m2Fn_131_Ops, m2Fn_131__t1_1, m2Fn_131__t1_0, m2Fn_131__t0_2, m2Fn_131__t0_1, m2Fn_131__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
private theorem m2Fn_131__body_eq : m2FnBody_131.data.toList = [m2Fn_131__b0, m2Fn_131__b1, m2Fn_131__b2, m2Fn_131__b3, m2Fn_131__b4, m2Fn_131__b5, m2Fn_131__b6].flatten := by
  have h := p3EqChunkStreams_sound 2400 [] [m2FnBody_131.data.toList] [] [m2Fn_131__b0, m2Fn_131__b1, m2Fn_131__b2, m2Fn_131__b3, m2Fn_131__b4, m2Fn_131__b5, m2Fn_131__b6] (by decide)
  simpa using h
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 80000 in
theorem decode_m2Fn_131_Body : decodeBytecode m2FnBody_131 = some m2Fn_131_Ops := by
  have hval : m2Fn_131_Ops.all validOpEncoding = true := by
    rw [Array.all_eq_true]; intro i hi
    have hL : m2Fn_131_Ops.toList.all validOpEncoding = true := by
      rw [m2Fn_131__toList_eq]
      simp only [List.all_append, m2_toList_all_of_array_all m2Fn_131__val_c0, m2_toList_all_of_array_all m2Fn_131__val_c1, m2_toList_all_of_array_all m2Fn_131__val_c2, m2_toList_all_of_array_all m2Fn_131__val_c3, m2_toList_all_of_array_all m2Fn_131__val_c4, m2_toList_all_of_array_all m2Fn_131__val_c5, m2_toList_all_of_array_all m2Fn_131__val_c6, Bool.and_self]
    exact List.all_eq_true.mp hL (m2Fn_131_Ops[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
  have henc : m2FnBody_131.data.toList = (m2Fn_131_Ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2Fn_131__body_eq, m2Fn_131__toList_eq]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.flatten_append, List.append_assoc, m2Fn_131__enc_c0, m2Fn_131__enc_c1, m2Fn_131__enc_c2, m2Fn_131__enc_c3, m2Fn_131__enc_c4, m2Fn_131__enc_c5, m2Fn_131__enc_c6]
  exact decode_of_list_eq m2FnBody_131 m2Fn_131_Ops henc hval
theorem m2Fn_131__op_c0 (i : Nat) (hi : i < 40) :
    m2Fn_131_Ops[0 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c0[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t1_0]; omega)]
  unfold m2Fn_131__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t0_0]; omega)]
  unfold m2Fn_131__t0_0
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2Fn_131__op_c1 (i : Nat) (hi : i < 40) :
    m2Fn_131_Ops[40 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c1[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t1_0]; omega)]
  unfold m2Fn_131__t1_0
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t0_0]; omega)]
  unfold m2Fn_131__t0_0
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_c0]; omega)]
  simp only [m2Fn_131__sz_c0, show 40 + i - 40 = i by omega]
theorem m2Fn_131__op_c2 (i : Nat) (hi : i < 40) :
    m2Fn_131_Ops[80 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c2[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t1_0]; omega)]
  unfold m2Fn_131__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_t0_0]; omega)]
  simp only [m2Fn_131__sz_t0_0, show 80 + i - 80 = i by omega]
  unfold m2Fn_131__t0_1
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_c2]; omega)]
theorem m2Fn_131__op_c3 (i : Nat) (hi : i < 40) :
    m2Fn_131_Ops[120 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c3[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t1_0]; omega)]
  unfold m2Fn_131__t1_0
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_t0_0]; omega)]
  simp only [m2Fn_131__sz_t0_0, show 120 + i - 80 = 40 + i by omega]
  unfold m2Fn_131__t0_1
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_c2]; omega)]
  simp only [m2Fn_131__sz_c2, show 40 + i - 40 = i by omega]
theorem m2Fn_131__op_c4 (i : Nat) (hi : i < 40) :
    m2Fn_131_Ops[160 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c4[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_t1_0]; omega)]
  simp only [m2Fn_131__sz_t1_0, show 160 + i - 160 = i by omega]
  unfold m2Fn_131__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t0_2]; omega)]
  unfold m2Fn_131__t0_2
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_c4]; omega)]
theorem m2Fn_131__op_c5 (i : Nat) (hi : i < 40) :
    m2Fn_131_Ops[200 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c5[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_t1_0]; omega)]
  simp only [m2Fn_131__sz_t1_0, show 200 + i - 160 = 40 + i by omega]
  unfold m2Fn_131__t1_1
  rw [Array.getElem_append_left (by rw [m2Fn_131__sz_t0_2]; omega)]
  unfold m2Fn_131__t0_2
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_c4]; omega)]
  simp only [m2Fn_131__sz_c4, show 40 + i - 40 = i by omega]
theorem m2Fn_131__op_c6 (i : Nat) (hi : i < 2) :
    m2Fn_131_Ops[240 + i]'(by rw [m2Fn_131_Ops_size]; omega) = m2Fn_131__c6[i]'hi := by
  unfold m2Fn_131_Ops
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_t1_0]; omega)]
  simp only [m2Fn_131__sz_t1_0, show 240 + i - 160 = 80 + i by omega]
  unfold m2Fn_131__t1_1
  rw [Array.getElem_append_right (by rw [m2Fn_131__sz_t0_2]; omega)]
  simp only [m2Fn_131__sz_t0_2, show 80 + i - 80 = i by omega]
abbrev m2FnOps_131 := m2Fn_131_Ops
abbrev m2FnOps_131_size := m2Fn_131_Ops_size
abbrev decode_m2FnBody_131 := decode_m2Fn_131_Body
end CashVM.WhirM2Blake3Decode
