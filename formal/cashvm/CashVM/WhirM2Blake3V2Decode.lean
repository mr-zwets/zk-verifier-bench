import CashVM.HoareStep
import CashVM.WhirD13Cert
import CashVM.WhirM2Blake3V2Bytes

namespace CashVM.WhirM2Blake3V2Decode
set_option maxRecDepth 20000
open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes CashVM.WhirM2Blake3V2Bytes

theorem m2v2_toList_all_of_array_all {α : Type} {p : α → Bool} {a : Array α}
    (h : a.all p = true) : a.toList.all p = true := by
  rw [List.all_eq_true]; intro x hx
  have hm : x ∈ a := Array.mem_toList_iff.mp hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
  exact Array.all_eq_true.mp h i hi

theorem m2v2_array_all_of_toList_all {α : Type} {p : α → Bool} {a : Array α}
    (h : a.toList.all p = true) : a.all p = true := by
  rw [Array.all_eq_true]; intro i hi
  exact List.all_eq_true.mp h (a[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

theorem m2v2_decode_direct_small (body : ByteArray) (ops : Array Opcode)
    (h1 : body.data.toList = (ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (h2 : ops.all validOpEncoding = true) :
    decodeBytecode body = some ops :=
  decode_of_list_eq body ops h1 h2

def m2v2FnOps_0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x9c]), .opInvoke, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_0 : decodeBytecode m2v2FnBody_0 = some m2v2FnOps_0 :=
  m2v2_decode_direct_small m2v2FnBody_0 m2v2FnOps_0 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_0_size : m2v2FnOps_0.size = 40 := rfl
def m2v2FnOps_1 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_1 : decodeBytecode m2v2FnBody_1 = some m2v2FnOps_1 :=
  m2v2_decode_direct_small m2v2FnBody_1 m2v2FnOps_1 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_1_size : m2v2FnOps_1.size = 5 := rfl
def m2v2FnOps_2 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_2 : decodeBytecode m2v2FnBody_2 = some m2v2FnOps_2 :=
  m2v2_decode_direct_small m2v2FnBody_2 m2v2FnOps_2 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_2_size : m2v2FnOps_2.size = 10 := rfl
def m2v2FnOps_3 : Array Opcode := #[.opSmallInt 6, .opInputBytecode, .opSmallInt 2, .opSplit, .opSwap, .push (.direct 2) (ByteArray.mk #[0x4c, 0xf8]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xf8, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_3 : decodeBytecode m2v2FnBody_3 = some m2v2FnOps_3 :=
  m2v2_decode_direct_small m2v2FnBody_3 m2v2FnOps_3 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_3_size : m2v2FnOps_3.size = 12 := rfl
def m2v2FnOps_4 : Array Opcode := #[.opSmallInt 8, .opInvoke, .opRot, .opRot, .opRot, .opDup, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .opSub, .opSmallInt 2, .opInvoke, .opAdd, .op1Add, .opRot, .push .op0 ByteArray.empty, .opInvoke, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_4 : decodeBytecode m2v2FnBody_4 = some m2v2FnOps_4 :=
  m2v2_decode_direct_small m2v2FnBody_4 m2v2FnOps_4 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_4_size : m2v2FnOps_4.size = 20 := rfl
def m2v2FnOps_5 : Array Opcode := #[.opSmallInt 2, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_5 : decodeBytecode m2v2FnBody_5 = some m2v2FnOps_5 :=
  m2v2_decode_direct_small m2v2FnBody_5 m2v2FnOps_5 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_5_size : m2v2FnOps_5.size = 7 := rfl
def m2v2FnOps_6 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x5d, 0x64, 0x54, 0x44, 0x11, 0x4a, 0xd1, 0xe4, 0x00]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .op1Negate, .opToAltStack, .opSmallInt 7, .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_6 : decodeBytecode m2v2FnBody_6 = some m2v2FnOps_6 :=
  m2v2_decode_direct_small m2v2FnBody_6 m2v2FnOps_6 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_6_size : m2v2FnOps_6.size = 8 := rfl
def m2v2FnOps_7 : Array Opcode := #[.opSmallInt 2, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x37, 0x15]), .opSplit, .opNip, .opSmallInt 2, .opSplit, .opSwap, .push (.direct 2) (ByteArray.mk #[0x4c, 0x60]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_7 : decodeBytecode m2v2FnBody_7 = some m2v2FnOps_7 :=
  m2v2_decode_direct_small m2v2FnBody_7 m2v2FnOps_7 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_7_size : m2v2FnOps_7.size = 13 := rfl
def m2v2FnOps_8 : Array Opcode := #[.opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0xb1]), .opInvoke, .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0xbd]), .opInvoke, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0xa6]), .opInvoke, .opMod, .opSmallInt 5]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_8 : decodeBytecode m2v2FnBody_8 = some m2v2FnOps_8 :=
  m2v2_decode_direct_small m2v2FnBody_8 m2v2FnOps_8 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_8_size : m2v2FnOps_8.size = 40 := rfl
def m2v2FnOps_9 : Array Opcode := #[.opSub, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opSmallInt 4, .opInvoke, .opDepth]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_9 : decodeBytecode m2v2FnBody_9 = some m2v2FnOps_9 :=
  m2v2_decode_direct_small m2v2FnBody_9 m2v2FnOps_9 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_9_size : m2v2FnOps_9.size = 8 := rfl
def m2v2FnOps_10 : Array Opcode := #[.opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_10 : decodeBytecode m2v2FnBody_10 = some m2v2FnOps_10 :=
  m2v2_decode_direct_small m2v2FnBody_10 m2v2FnOps_10 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_10_size : m2v2FnOps_10.size = 7 := rfl
def m2v2FnOps_11 : Array Opcode := #[.opRot, .opRot, .opRot, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_11 : decodeBytecode m2v2FnBody_11 = some m2v2FnOps_11 :=
  m2v2_decode_direct_small m2v2FnBody_11 m2v2FnOps_11 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_11_size : m2v2FnOps_11.size = 9 := rfl
def m2v2FnOps_12 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_12 : decodeBytecode m2v2FnBody_12 = some m2v2FnOps_12 :=
  m2v2_decode_direct_small m2v2FnBody_12 m2v2FnOps_12 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_12_size : m2v2FnOps_12.size = 6 := rfl
def m2v2FnOps_13 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_13 : decodeBytecode m2v2FnBody_13 = some m2v2FnOps_13 :=
  m2v2_decode_direct_small m2v2FnBody_13 m2v2FnOps_13 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_13_size : m2v2FnOps_13.size = 4 := rfl
def m2v2FnOps_14 : Array Opcode := #[.opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opSmallInt 8, .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_14 : decodeBytecode m2v2FnBody_14 = some m2v2FnOps_14 :=
  m2v2_decode_direct_small m2v2FnBody_14 m2v2FnOps_14 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_14_size : m2v2FnOps_14.size = 11 := rfl
def m2v2FnOps_15 : Array Opcode := #[.opMin, .opSwap, .opOver, .opSub, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_15 : decodeBytecode m2v2FnBody_15 = some m2v2FnOps_15 :=
  m2v2_decode_direct_small m2v2FnBody_15 m2v2FnOps_15 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_15_size : m2v2FnOps_15.size = 7 := rfl
def m2v2FnOps_16 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 9, .opRoll]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_16 : decodeBytecode m2v2FnBody_16 = some m2v2FnOps_16 :=
  m2v2_decode_direct_small m2v2FnBody_16 m2v2FnOps_16 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_16_size : m2v2FnOps_16.size = 8 := rfl
def m2v2FnOps_17 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_17 : decodeBytecode m2v2FnBody_17 = some m2v2FnOps_17 :=
  m2v2_decode_direct_small m2v2FnBody_17 m2v2FnOps_17 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_17_size : m2v2FnOps_17.size = 6 := rfl
def m2v2FnOps_18 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0xbd]), .opInvoke, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_18 : decodeBytecode m2v2FnBody_18 = some m2v2FnOps_18 :=
  m2v2_decode_direct_small m2v2FnBody_18 m2v2FnOps_18 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_18_size : m2v2FnOps_18.size = 40 := rfl
def m2v2FnOps_19 : Array Opcode := #[.opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x00, 0x0c]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_19 : decodeBytecode m2v2FnBody_19 = some m2v2FnOps_19 :=
  m2v2_decode_direct_small m2v2FnBody_19 m2v2FnOps_19 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_19_size : m2v2FnOps_19.size = 10 := rfl
def m2v2FnOps_20 : Array Opcode := #[.opSmallInt 4, .opInputBytecode, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x90, 0x01]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_20 : decodeBytecode m2v2FnBody_20 = some m2v2FnOps_20 :=
  m2v2_decode_direct_small m2v2FnBody_20 m2v2FnOps_20 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_20_size : m2v2FnOps_20.size = 10 := rfl
def m2v2FnOps_21 : Array Opcode := #[.opSmallInt 3, .opInputBytecode, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0xf0, 0x05]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xf0, 0x05]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_21 : decodeBytecode m2v2FnBody_21 = some m2v2FnOps_21 :=
  m2v2_decode_direct_small m2v2FnBody_21 m2v2FnOps_21 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_21_size : m2v2FnOps_21.size = 10 := rfl
def m2v2FnOps_22 : Array Opcode := #[.opLShiftNum, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_22 : decodeBytecode m2v2FnBody_22 = some m2v2FnOps_22 :=
  m2v2_decode_direct_small m2v2FnBody_22 m2v2FnOps_22 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_22_size : m2v2FnOps_22.size = 12 := rfl
def m2v2FnOps_23 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_23 : decodeBytecode m2v2FnBody_23 = some m2v2FnOps_23 :=
  m2v2_decode_direct_small m2v2FnBody_23 m2v2FnOps_23 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_23_size : m2v2FnOps_23.size = 4 := rfl
def m2v2FnOps_24 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 4, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0xba]), .opInvoke, .opSplit]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_24 : decodeBytecode m2v2FnBody_24 = some m2v2FnOps_24 :=
  m2v2_decode_direct_small m2v2FnBody_24 m2v2FnOps_24 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_24_size : m2v2FnOps_24.size = 11 := rfl
def m2v2FnOps_25 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_25 : decodeBytecode m2v2FnBody_25 = some m2v2FnOps_25 :=
  m2v2_decode_direct_small m2v2FnBody_25 m2v2FnOps_25 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_25_size : m2v2FnOps_25.size = 24 := rfl
def m2v2FnOps_26 : Array Opcode := #[.opSwap, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 9, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opDrop, .opRot, .opDrop, .opRot, .opDrop, .opRot, .opDrop, .opRot, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_26 : decodeBytecode m2v2FnBody_26 = some m2v2FnOps_26 :=
  m2v2_decode_direct_small m2v2FnBody_26 m2v2FnOps_26 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_26_size : m2v2FnOps_26.size = 24 := rfl
def m2v2FnOps_27 : Array Opcode := #[.opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_27 : decodeBytecode m2v2FnBody_27 = some m2v2FnOps_27 :=
  m2v2_decode_direct_small m2v2FnBody_27 m2v2FnOps_27 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_27_size : m2v2FnOps_27.size = 5 := rfl
def m2v2FnOps_28 : Array Opcode := #[.opSmallInt 1, .opInvoke, .opOver, .push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opDrop, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_28 : decodeBytecode m2v2FnBody_28 = some m2v2FnOps_28 :=
  m2v2_decode_direct_small m2v2FnBody_28 m2v2FnOps_28 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_28_size : m2v2FnOps_28.size = 22 := rfl
def m2v2FnOps_29 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 12, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x54]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_29 : decodeBytecode m2v2FnBody_29 = some m2v2FnOps_29 :=
  m2v2_decode_direct_small m2v2FnBody_29 m2v2FnOps_29 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_29_size : m2v2FnOps_29.size = 40 := rfl
def m2v2FnOps_30 : Array Opcode := #[.opSplit, .opDup, .opSize, .opNip, .opDup, .opIf, .push .op0 ByteArray.empty, .opSwap, .opNum2Bin, .opEqualVerify, .opElse, .op2Drop, .opEndIf]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_30 : decodeBytecode m2v2FnBody_30 = some m2v2FnOps_30 :=
  m2v2_decode_direct_small m2v2FnBody_30 m2v2FnOps_30 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_30_size : m2v2FnOps_30.size = 13 := rfl
def m2v2FnOps_31 : Array Opcode := #[.opDrop, .opFromAltStack, .opDrop, .opDepth, .opSmallInt 2, .opSub, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa0]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa0]), .opInvoke, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_31 : decodeBytecode m2v2FnBody_31 = some m2v2FnOps_31 :=
  m2v2_decode_direct_small m2v2FnBody_31 m2v2FnOps_31 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_31_size : m2v2FnOps_31.size = 29 := rfl
def m2v2FnOps_32 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xaa]), .opInvoke, .opSmallInt 9, .opRoll, .opRot, .opAdd, .opSwap, .opAdd, .opSmallInt 1, .opInvoke, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_32 : decodeBytecode m2v2FnBody_32 = some m2v2FnOps_32 :=
  m2v2_decode_direct_small m2v2FnBody_32 m2v2FnOps_32 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_32_size : m2v2FnOps_32.size = 11 := rfl
def m2v2FnOps_33 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_33 : decodeBytecode m2v2FnBody_33 = some m2v2FnOps_33 :=
  m2v2_decode_direct_small m2v2FnBody_33 m2v2FnOps_33 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_33_size : m2v2FnOps_33.size = 5 := rfl
def m2v2FnOps_34 : Array Opcode := #[.opSmallInt 8, .opInvoke, .opSwap, .opSwap, .push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_34 : decodeBytecode m2v2FnBody_34 = some m2v2FnOps_34 :=
  m2v2_decode_direct_small m2v2FnBody_34 m2v2FnOps_34 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_34_size : m2v2FnOps_34.size = 10 := rfl
def m2v2FnOps_35 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x38, 0x04]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .opDup, .opSmallInt 14, .opLessThanOrEqual, .opVerify, .opSwap, .push (.direct 1) (ByteArray.mk #[0x38]), .opSplit, .opToAltStack, .opSwap, .opSmallInt 2, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_35 : decodeBytecode m2v2FnBody_35 = some m2v2FnOps_35 :=
  m2v2_decode_direct_small m2v2FnBody_35 m2v2FnOps_35 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_35_size : m2v2FnOps_35.size = 27 := rfl
def m2v2FnOps_36 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x98]), .opInvoke, .opDup, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_36 : decodeBytecode m2v2FnBody_36 = some m2v2FnOps_36 :=
  m2v2_decode_direct_small m2v2FnBody_36 m2v2FnOps_36 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_36_size : m2v2FnOps_36.size = 7 := rfl
def m2v2FnOps_37 : Array Opcode := #[.push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xb7, 0x1f]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x7f, 0x04]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x7f, 0x04]), .opSplit, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_37 : decodeBytecode m2v2FnBody_37 = some m2v2FnOps_37 :=
  m2v2_decode_direct_small m2v2FnBody_37 m2v2FnOps_37 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_37_size : m2v2FnOps_37.size = 13 := rfl
def m2v2FnOps_38 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0xbe]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xae]), .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18])]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_38 : decodeBytecode m2v2FnBody_38 = some m2v2FnOps_38 :=
  m2v2_decode_direct_small m2v2FnBody_38 m2v2FnOps_38 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_38_size : m2v2FnOps_38.size = 13 := rfl
def m2v2FnOps_39 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBin2Num, .push .op0 ByteArray.empty, .opPick, .opDup, .opAdd, .opSwap, .opRot, .opRot, .opRot, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xcb, 0x01]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opRot, .opRot, .opRot, .opSmallInt 4, .opRoll]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_39 : decodeBytecode m2v2FnBody_39 = some m2v2FnOps_39 :=
  m2v2_decode_direct_small m2v2FnBody_39 m2v2FnOps_39 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_39_size : m2v2FnOps_39.size = 23 := rfl
def m2v2FnOps_40 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xd8, 0x03]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .opDup, .push (.direct 1) (ByteArray.mk #[0x13]), .opLessThanOrEqual, .opVerify, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4c]), .opSplit, .opToAltStack, .opSwap, .opSmallInt 2, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_40 : decodeBytecode m2v2FnBody_40 = some m2v2FnOps_40 :=
  m2v2_decode_direct_small m2v2FnBody_40 m2v2FnOps_40 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_40_size : m2v2FnOps_40.size = 29 := rfl
def m2v2FnOps_41 : Array Opcode := #[.opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opToAltStack, .opSmallInt 3]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_41 : decodeBytecode m2v2FnBody_41 = some m2v2FnOps_41 :=
  m2v2_decode_direct_small m2v2FnBody_41 m2v2FnOps_41 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_41_size : m2v2FnOps_41.size = 40 := rfl
def m2v2FnOps_42 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xbf]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xb0]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push .op0 ByteArray.empty, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0xc0]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opAdd, .opRot]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_42 : decodeBytecode m2v2FnBody_42 = some m2v2FnOps_42 :=
  m2v2_decode_direct_small m2v2FnBody_42 m2v2FnOps_42 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_42_size : m2v2FnOps_42.size = 15 := rfl
def m2v2FnOps_43 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSwap, .opSub, .opSmallInt 1, .opInvoke, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opRot, .opSwap, .opOver, .opSmallInt 2, .opInvoke, .op1Add, .opSwap, .opSub]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_43 : decodeBytecode m2v2FnBody_43 = some m2v2FnOps_43 :=
  m2v2_decode_direct_small m2v2FnBody_43 m2v2FnOps_43 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_43_size : m2v2FnOps_43.size = 40 := rfl
def m2v2FnOps_44 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBin2Num, .opRot, .opSwap, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0xc1]), .opInvoke, .opSmallInt 13, .opRoll, .opSwap, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty, .opRot, .push (.direct 1) (ByteArray.mk #[0xc1]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBin2Num, .opRot, .opSwap, .opSmallInt 7, .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_44 : decodeBytecode m2v2FnBody_44 = some m2v2FnOps_44 :=
  m2v2_decode_direct_small m2v2FnBody_44 m2v2FnOps_44 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_44_size : m2v2FnOps_44.size = 40 := rfl
def m2v2FnOps_45 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBin2Num, .opRot, .opSwap, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBin2Num, .opRot, .opSwap, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opAdd, .opSwap, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBin2Num, .opRot, .opSwap, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_45 : decodeBytecode m2v2FnBody_45 = some m2v2FnOps_45 :=
  m2v2_decode_direct_small m2v2FnBody_45 m2v2FnOps_45 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_45_size : m2v2FnOps_45.size = 35 := rfl
def m2v2FnOps_46 : Array Opcode := #[.opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_46 : decodeBytecode m2v2FnBody_46 = some m2v2FnOps_46 :=
  m2v2_decode_direct_small m2v2FnBody_46 m2v2FnOps_46 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_46_size : m2v2FnOps_46.size = 34 := rfl
def m2v2FnOps_47 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_47 : decodeBytecode m2v2FnBody_47 = some m2v2FnOps_47 :=
  m2v2_decode_direct_small m2v2FnBody_47 m2v2FnOps_47 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_47_size : m2v2FnOps_47.size = 23 := rfl
def m2v2FnOps_48 : Array Opcode := #[.push (.direct 43) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_48 : decodeBytecode m2v2FnBody_48 = some m2v2FnOps_48 :=
  m2v2_decode_direct_small m2v2FnBody_48 m2v2FnOps_48 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_48_size : m2v2FnOps_48.size = 1 := rfl
def m2v2FnOps_49 : Array Opcode := #[.opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_49 : decodeBytecode m2v2FnBody_49 = some m2v2FnOps_49 :=
  m2v2_decode_direct_small m2v2FnBody_49 m2v2FnOps_49 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_49_size : m2v2FnOps_49.size = 11 := rfl
def m2v2FnOps_50 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_50 : decodeBytecode m2v2FnBody_50 = some m2v2FnOps_50 :=
  m2v2_decode_direct_small m2v2FnBody_50 m2v2FnOps_50 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_50_size : m2v2FnOps_50.size = 30 := rfl
def m2v2FnOps_51 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack, .opSmallInt 8, .opSplit, .opDrop, .opToAltStack, .opSmallInt 8, .opSplit, .opDrop, .opFromAltStack, .opCat, .opFromAltStack, .opCat]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_51 : decodeBytecode m2v2FnBody_51 = some m2v2FnOps_51 :=
  m2v2_decode_direct_small m2v2FnBody_51 m2v2FnOps_51 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_51_size : m2v2FnOps_51.size = 21 := rfl
def m2v2FnOps_52 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opRot]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_52 : decodeBytecode m2v2FnBody_52 = some m2v2FnOps_52 :=
  m2v2_decode_direct_small m2v2FnBody_52 m2v2FnOps_52 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_52_size : m2v2FnOps_52.size = 19 := rfl
def m2v2FnOps_53 : Array Opcode := #[.opDup, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 2, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .opToAltStack, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 3, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opOver, .opAdd, .opToAltStack, .opRot, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSwap, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opAdd, .opFromAltStack, .opFromAltStack, .opSwap, .opRot]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_53 : decodeBytecode m2v2FnBody_53 = some m2v2FnOps_53 :=
  m2v2_decode_direct_small m2v2FnBody_53 m2v2FnOps_53 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_53_size : m2v2FnOps_53.size = 43 := rfl
def m2v2FnOps_54 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_54 : decodeBytecode m2v2FnBody_54 = some m2v2FnOps_54 :=
  m2v2_decode_direct_small m2v2FnBody_54 m2v2FnOps_54 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_54_size : m2v2FnOps_54.size = 22 := rfl
def m2v2FnOps_55 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSha256]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_55 : decodeBytecode m2v2FnBody_55 = some m2v2FnOps_55 :=
  m2v2_decode_direct_small m2v2FnBody_55 m2v2FnOps_55 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_55_size : m2v2FnOps_55.size = 6 := rfl
def m2v2FnOps_56 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xa0]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0xa0]), .opInvoke, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_56 : decodeBytecode m2v2FnBody_56 = some m2v2FnOps_56 :=
  m2v2_decode_direct_small m2v2FnBody_56 m2v2FnOps_56 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_56_size : m2v2FnOps_56.size = 10 := rfl
def m2v2FnOps_57 : Array Opcode := #[.opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opRot, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_57 : decodeBytecode m2v2FnBody_57 = some m2v2FnOps_57 :=
  m2v2_decode_direct_small m2v2FnBody_57 m2v2FnOps_57 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_57_size : m2v2FnOps_57.size = 16 := rfl
def m2v2FnOps_58 : Array Opcode := #[.opSmallInt 3, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0xaf]), .opInvoke, .opToAltStack, .opRot, .opSwap, .push (.direct 1) (ByteArray.mk #[0xaf]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0xaf]), .opInvoke, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_58 : decodeBytecode m2v2FnBody_58 = some m2v2FnOps_58 :=
  m2v2_decode_direct_small m2v2FnBody_58 m2v2FnOps_58 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_58_size : m2v2FnOps_58.size = 15 := rfl
def m2v2FnOps_59 : Array Opcode := #[.opTuck, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opTuck, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_59 : decodeBytecode m2v2FnBody_59 = some m2v2FnOps_59 :=
  m2v2_decode_direct_small m2v2FnBody_59 m2v2FnOps_59 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_59_size : m2v2FnOps_59.size = 15 := rfl
def m2v2FnOps_60 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_60 : decodeBytecode m2v2FnBody_60 = some m2v2FnOps_60 :=
  m2v2_decode_direct_small m2v2FnBody_60 m2v2FnOps_60 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_60_size : m2v2FnOps_60.size = 7 := rfl
def m2v2FnOps_61 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_61 : decodeBytecode m2v2FnBody_61 = some m2v2FnOps_61 :=
  m2v2_decode_direct_small m2v2FnBody_61 m2v2FnOps_61 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_61_size : m2v2FnOps_61.size = 24 := rfl
def m2v2FnOps_62 : Array Opcode := #[.opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opRot, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opCat, .opCat]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_62 : decodeBytecode m2v2FnBody_62 = some m2v2FnOps_62 :=
  m2v2_decode_direct_small m2v2FnBody_62 m2v2FnOps_62 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_62_size : m2v2FnOps_62.size = 20 := rfl
def m2v2FnOps_63 : Array Opcode := #[.opBegin, .opSmallInt 1, .opCat, .opSha256, .opDup, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opFromAltStack, .opFromAltStack, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opDup, .opNot, .opIf, .op2Drop, .op2Drop, .push .op0 ByteArray.empty, .opEndIf, .opUntil]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_63 : decodeBytecode m2v2FnBody_63 = some m2v2FnOps_63 :=
  m2v2_decode_direct_small m2v2FnBody_63 m2v2FnOps_63 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_63_size : m2v2FnOps_63.size = 40 := rfl
def m2v2Fn_64__c0 : Array Opcode := #[.opBegin, .opSmallInt 1, .opCat, .opSha256, .opDup, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .op2Dup, .opMax, .opSmallInt 3, .opPick, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opDup, .opIf, .opDrop, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd]
private def m2v2Fn_64__b0 : List UInt8 := [0x65, 0x51, 0x7e, 0xa8, 0x76, 0x58, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x7b, 0x01, 0x00, 0x7e, 0x81, 0x7b, 0x01, 0x00, 0x7e, 0x81, 0x7b, 0x6e, 0xa4, 0x53, 0x79, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x76, 0x63, 0x75, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93]
theorem m2v2Fn_64__sz_c0 : m2v2Fn_64__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_64__val_c0 : m2v2Fn_64__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_64__enc_c0 : (m2v2Fn_64__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_64__b0 := by decide
def m2v2Fn_64__c1 : Array Opcode := #[.opSmallInt 1, .opElse, .opDrop, .op2Drop, .opDrop, .push .op0 ByteArray.empty, .opEndIf, .opUntil]
private def m2v2Fn_64__b1 : List UInt8 := [0x51, 0x67, 0x75, 0x6d, 0x75, 0x00, 0x68, 0x66]
theorem m2v2Fn_64__sz_c1 : m2v2Fn_64__c1.size = 8 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_64__val_c1 : m2v2Fn_64__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_64__enc_c1 : (m2v2Fn_64__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_64__b1 := by decide
def m2v2FnOps_64 : Array Opcode := m2v2Fn_64__c0 ++ m2v2Fn_64__c1
theorem m2v2FnOps_64_size : m2v2FnOps_64.size = 48 := by simp [m2v2FnOps_64, m2v2Fn_64__sz_c0, m2v2Fn_64__sz_c1]
private theorem m2v2Fn_64__toList_eq : m2v2FnOps_64.toList = (m2v2Fn_64__c0.toList ++ m2v2Fn_64__c1.toList) := by
  simp only [m2v2FnOps_64, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_64__body_eq : m2v2FnBody_64.data.toList = [m2v2Fn_64__b0, m2v2Fn_64__b1].flatten := by
  have h := p3EqChunkStreams_sound 264 [] [m2v2FnBody_64.data.toList] [] [m2v2Fn_64__b0, m2v2Fn_64__b1] (by decide)
  simpa using h
private theorem m2v2Fn_64__val_all : m2v2FnOps_64.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_64__c0.toList ++ m2v2Fn_64__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_64__val_c0, m2v2_toList_all_of_array_all m2v2Fn_64__val_c1, Bool.and_self]
  rw [m2v2Fn_64__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_64__enc_all : (m2v2FnOps_64.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_64__b0, m2v2Fn_64__b1].flatten := by
  have he0 : ((m2v2Fn_64__c0.toList ++ m2v2Fn_64__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_64__b0 ++ m2v2Fn_64__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_64__enc_c0, m2v2Fn_64__enc_c1]
  rw [m2v2Fn_64__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_64 : decodeBytecode m2v2FnBody_64 = some m2v2FnOps_64 := by
  have hval : m2v2FnOps_64.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_64__val_all
  have henc : m2v2FnBody_64.data.toList = (m2v2FnOps_64.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_64__body_eq, m2v2Fn_64__enc_all]
  exact decode_of_list_eq m2v2FnBody_64 m2v2FnOps_64 henc hval
def m2v2FnOps_65 : Array Opcode := #[.opRot, .opSmallInt 3, .opCat, .opRot, .opCat, .opSha256, .opDup, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .opLessThan, .opVerify]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_65 : decodeBytecode m2v2FnBody_65 = some m2v2FnOps_65 :=
  m2v2_decode_direct_small m2v2FnBody_65 m2v2FnOps_65 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_65_size : m2v2FnOps_65.size = 16 := rfl
def m2v2FnOps_66 : Array Opcode := #[.opToAltStack, .opBegin, .opSmallInt 1, .opSmallInt 9, .opNum2Bin, .opOver, .opSmallInt 15, .opToAltStack, .opBegin, .opDup, .opSmallInt 9, .opNum2Bin, .opRot, .opSwap, .opCat, .opSwap, .opSmallInt 2, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opRot, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_66 : decodeBytecode m2v2FnBody_66 = some m2v2FnOps_66 :=
  m2v2_decode_direct_small m2v2FnBody_66 m2v2FnOps_66 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_66_size : m2v2FnOps_66.size = 40 := rfl
def m2v2Fn_67__c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x14]), .opRShiftNum, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 2, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opOver, .opSmallInt 16, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 4, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 12, .opRShiftNum]
private def m2v2Fn_67__b0 : List UInt8 := [0x76, 0x01, 0x14, 0x8e, 0x76, 0x53, 0x8d, 0x93, 0x52, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x78, 0x60, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x54, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x5c, 0x8e]
theorem m2v2Fn_67__sz_c0 : m2v2Fn_67__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_67__val_c0 : m2v2Fn_67__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_67__enc_c0 : (m2v2Fn_67__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_67__b0 := by decide
def m2v2Fn_67__c1 : Array Opcode := #[.opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 5, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver, .opSmallInt 8, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 6, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opOver]
private def m2v2Fn_67__b1 : List UInt8 := [0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x55, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78, 0x58, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x56, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x78]
theorem m2v2Fn_67__sz_c1 : m2v2Fn_67__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_67__val_c1 : m2v2Fn_67__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_67__enc_c1 : (m2v2Fn_67__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_67__b1 := by decide
def m2v2Fn_67__c2 : Array Opcode := #[.opSmallInt 4, .opRShiftNum, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 7, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opSmallInt 16, .opMod, .opDup, .opSmallInt 3, .opLShiftNum, .opAdd, .opSmallInt 7, .opPick, .opSwap, .opSplit, .opNip, .opSmallInt 9, .opSplit, .opDrop, .opBin2Num, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
private def m2v2Fn_67__b2 : List UInt8 := [0x54, 0x8e, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x57, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x60, 0x97, 0x76, 0x53, 0x8d, 0x93, 0x57, 0x79, 0x7c, 0x7f, 0x77, 0x59, 0x7f, 0x75, 0x81, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97]
theorem m2v2Fn_67__sz_c2 : m2v2Fn_67__c2.size = 39 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_67__val_c2 : m2v2Fn_67__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_67__enc_c2 : (m2v2Fn_67__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_67__b2 := by decide
def m2v2Fn_67__t0_0 : Array Opcode := m2v2Fn_67__c0 ++ m2v2Fn_67__c1
theorem m2v2Fn_67__sz_t0_0 : m2v2Fn_67__t0_0.size = 80 := by simp [m2v2Fn_67__t0_0, m2v2Fn_67__sz_c0, m2v2Fn_67__sz_c1]
def m2v2FnOps_67 : Array Opcode := m2v2Fn_67__t0_0 ++ m2v2Fn_67__c2
theorem m2v2FnOps_67_size : m2v2FnOps_67.size = 119 := by simp [m2v2FnOps_67, m2v2Fn_67__sz_t0_0, m2v2Fn_67__sz_c2]
private theorem m2v2Fn_67__toList_eq : m2v2FnOps_67.toList = (m2v2Fn_67__c0.toList ++ m2v2Fn_67__c1.toList ++ m2v2Fn_67__c2.toList) := by
  simp only [m2v2FnOps_67, m2v2Fn_67__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_67__body_eq : m2v2FnBody_67.data.toList = [m2v2Fn_67__b0, m2v2Fn_67__b1, m2v2Fn_67__b2].flatten := by
  have h := p3EqChunkStreams_sound 365 [] [m2v2FnBody_67.data.toList] [] [m2v2Fn_67__b0, m2v2Fn_67__b1, m2v2Fn_67__b2] (by decide)
  simpa using h
private theorem m2v2Fn_67__val_all : m2v2FnOps_67.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_67__c0.toList ++ m2v2Fn_67__c1.toList ++ m2v2Fn_67__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_67__val_c0, m2v2_toList_all_of_array_all m2v2Fn_67__val_c1, m2v2_toList_all_of_array_all m2v2Fn_67__val_c2, Bool.and_self]
  rw [m2v2Fn_67__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_67__enc_all : (m2v2FnOps_67.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_67__b0, m2v2Fn_67__b1, m2v2Fn_67__b2].flatten := by
  have he0 : ((m2v2Fn_67__c0.toList ++ m2v2Fn_67__c1.toList ++ m2v2Fn_67__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_67__b0 ++ m2v2Fn_67__b1 ++ m2v2Fn_67__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_67__enc_c0, m2v2Fn_67__enc_c1, m2v2Fn_67__enc_c2]
  rw [m2v2Fn_67__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_67 : decodeBytecode m2v2FnBody_67 = some m2v2FnOps_67 := by
  have hval : m2v2FnOps_67.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_67__val_all
  have henc : m2v2FnBody_67.data.toList = (m2v2FnOps_67.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_67__body_eq, m2v2Fn_67__enc_all]
  exact decode_of_list_eq m2v2FnBody_67 m2v2FnOps_67 henc hval
def m2v2Fn_68__c0 : Array Opcode := #[.opSize, .opSmallInt 4, .opPick, .opNumEqualVerify, .opToAltStack, .opSize, .opDup, .opSmallInt 4, .opMod, .opNot, .opVerify, .opSmallInt 2, .opRShiftNum, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .opDup, .opSmallInt 4, .opPick, .opLessThanOrEqual, .opVerify, .op1Negate, .opSmallInt 2, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 3, .opRoll, .opGreaterThan, .opVerify, .opSwap, .opSize, .opNot]
private def m2v2Fn_68__b0 : List UInt8 := [0x82, 0x54, 0x79, 0x9d, 0x6b, 0x82, 0x76, 0x54, 0x97, 0x91, 0x69, 0x52, 0x8e, 0x76, 0x00, 0xa0, 0x69, 0x76, 0x54, 0x79, 0xa1, 0x69, 0x4f, 0x52, 0x79, 0x65, 0x54, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x53, 0x7a, 0xa0, 0x69, 0x7c, 0x82, 0x91]
theorem m2v2Fn_68__sz_c0 : m2v2Fn_68__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__val_c0 : m2v2Fn_68__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__enc_c0 : (m2v2Fn_68__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_68__b0 := by decide
def m2v2Fn_68__c1 : Array Opcode := #[.opUntil, .opDrop, .opSmallInt 3, .opPick, .opLessThan, .opVerify, .opSmallInt 3, .opRoll, .opDrop, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00]), .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opDrop, .opSmallInt 5, .opPick, .opSmallInt 2, .opCat, .opOver, .opSmallInt 1, .opNum2Bin, .opCat, .opSha256, .opDup, .opToAltStack, .opBegin, .opFromAltStack, .opFromAltStack, .opSize, .opIf, .opSmallInt 1, .opSplit, .opToAltStack, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 5]
private def m2v2Fn_68__b1 : List UInt8 := [0x66, 0x75, 0x53, 0x79, 0x9f, 0x69, 0x53, 0x7a, 0x75, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x65, 0x75, 0x55, 0x79, 0x52, 0x7e, 0x78, 0x51, 0x80, 0x7e, 0xa8, 0x76, 0x6b, 0x65, 0x6c, 0x6c, 0x82, 0x63, 0x51, 0x7f, 0x6b, 0x7c, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x55]
theorem m2v2Fn_68__sz_c1 : m2v2Fn_68__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__val_c1 : m2v2Fn_68__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__enc_c1 : (m2v2Fn_68__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_68__b1 := by decide
def m2v2Fn_68__c2 : Array Opcode := #[.opPick, .opLessThan, .opVerify, .opSwap, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 7, .opPick, .opMod, .opSmallInt 6, .opPick, .opSmallInt 3, .opPick, .opSmallInt 2, .opLShiftNum, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opNumEqualVerify, .opSwap, .opSmallInt 1, .opSwap, .opLShiftNum, .opSmallInt 4, .opNum2Bin, .opSmallInt 3, .opRoll, .opOr, .opRot, .opRot, .opElse]
private def m2v2Fn_68__b2 : List UInt8 := [0x79, 0x9f, 0x69, 0x7c, 0x54, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x57, 0x79, 0x97, 0x56, 0x79, 0x53, 0x79, 0x52, 0x8d, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x9d, 0x7c, 0x51, 0x7c, 0x8d, 0x54, 0x80, 0x53, 0x7a, 0x85, 0x7b, 0x7b, 0x67]
theorem m2v2Fn_68__sz_c2 : m2v2Fn_68__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__val_c2 : m2v2Fn_68__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__enc_c2 : (m2v2Fn_68__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_68__b2 := by decide
def m2v2Fn_68__c3 : Array Opcode := #[.opToAltStack, .opToAltStack, .opDrop, .push .op0 ByteArray.empty, .opEndIf, .opSize, .opNot, .opUntil, .opDrop, .op1Add, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 1, .opRot, .opLShiftNum, .op1Sub, .opNumEqualVerify, .op2Drop, .opDrop, .opFromAltStack]
private def m2v2Fn_68__b3 : List UInt8 := [0x6b, 0x6b, 0x75, 0x00, 0x68, 0x82, 0x91, 0x66, 0x75, 0x8b, 0x6c, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x51, 0x7b, 0x8d, 0x8c, 0x9d, 0x6d, 0x75, 0x6c]
theorem m2v2Fn_68__sz_c3 : m2v2Fn_68__c3.size = 32 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__val_c3 : m2v2Fn_68__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_68__enc_c3 : (m2v2Fn_68__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_68__b3 := by decide
def m2v2Fn_68__t0_0 : Array Opcode := m2v2Fn_68__c0 ++ m2v2Fn_68__c1
theorem m2v2Fn_68__sz_t0_0 : m2v2Fn_68__t0_0.size = 80 := by simp [m2v2Fn_68__t0_0, m2v2Fn_68__sz_c0, m2v2Fn_68__sz_c1]
def m2v2Fn_68__t0_1 : Array Opcode := m2v2Fn_68__c2 ++ m2v2Fn_68__c3
theorem m2v2Fn_68__sz_t0_1 : m2v2Fn_68__t0_1.size = 72 := by simp [m2v2Fn_68__t0_1, m2v2Fn_68__sz_c2, m2v2Fn_68__sz_c3]
def m2v2FnOps_68 : Array Opcode := m2v2Fn_68__t0_0 ++ m2v2Fn_68__t0_1
theorem m2v2FnOps_68_size : m2v2FnOps_68.size = 152 := by simp [m2v2FnOps_68, m2v2Fn_68__sz_t0_0, m2v2Fn_68__sz_t0_1]
private theorem m2v2Fn_68__toList_eq : m2v2FnOps_68.toList = (m2v2Fn_68__c0.toList ++ m2v2Fn_68__c1.toList ++ m2v2Fn_68__c2.toList ++ m2v2Fn_68__c3.toList) := by
  simp only [m2v2FnOps_68, m2v2Fn_68__t0_1, m2v2Fn_68__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_68__body_eq : m2v2FnBody_68.data.toList = [m2v2Fn_68__b0, m2v2Fn_68__b1, m2v2Fn_68__b2, m2v2Fn_68__b3].flatten := by
  have h := p3EqChunkStreams_sound 361 [] [m2v2FnBody_68.data.toList] [] [m2v2Fn_68__b0, m2v2Fn_68__b1, m2v2Fn_68__b2, m2v2Fn_68__b3] (by decide)
  simpa using h
private theorem m2v2Fn_68__val_all : m2v2FnOps_68.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_68__c0.toList ++ m2v2Fn_68__c1.toList ++ m2v2Fn_68__c2.toList ++ m2v2Fn_68__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_68__val_c0, m2v2_toList_all_of_array_all m2v2Fn_68__val_c1, m2v2_toList_all_of_array_all m2v2Fn_68__val_c2, m2v2_toList_all_of_array_all m2v2Fn_68__val_c3, Bool.and_self]
  rw [m2v2Fn_68__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_68__enc_all : (m2v2FnOps_68.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_68__b0, m2v2Fn_68__b1, m2v2Fn_68__b2, m2v2Fn_68__b3].flatten := by
  have he0 : ((m2v2Fn_68__c0.toList ++ m2v2Fn_68__c1.toList ++ m2v2Fn_68__c2.toList ++ m2v2Fn_68__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_68__b0 ++ m2v2Fn_68__b1 ++ m2v2Fn_68__b2 ++ m2v2Fn_68__b3) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_68__enc_c0, m2v2Fn_68__enc_c1, m2v2Fn_68__enc_c2, m2v2Fn_68__enc_c3]
  rw [m2v2Fn_68__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_68 : decodeBytecode m2v2FnBody_68 = some m2v2FnOps_68 := by
  have hval : m2v2FnOps_68.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_68__val_all
  have henc : m2v2FnBody_68.data.toList = (m2v2FnOps_68.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_68__body_eq, m2v2Fn_68__enc_all]
  exact decode_of_list_eq m2v2FnBody_68 m2v2FnOps_68 henc hval
def m2v2FnOps_69 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opMul, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opMul, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_69 : decodeBytecode m2v2FnBody_69 = some m2v2FnOps_69 :=
  m2v2_decode_direct_small m2v2FnBody_69 m2v2FnOps_69 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_69_size : m2v2FnOps_69.size = 27 := rfl
def m2v2Fn_70__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xa0]), .opInvoke, .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 2, .opRoll, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSplit, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke]
private def m2v2Fn_70__b0 : List UInt8 := [0x01, 0xa0, 0x8a, 0x00, 0x6b, 0x65, 0x52, 0x7a, 0x02, 0xd8, 0x00, 0x7f, 0x53, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x01, 0x18, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x01, 0x17, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x57, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x54, 0x8a]
theorem m2v2Fn_70__sz_c0 : m2v2Fn_70__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__val_c0 : m2v2Fn_70__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__enc_c0 : (m2v2Fn_70__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_70__b0 := by decide
def m2v2Fn_70__c1 : Array Opcode := #[.opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 4, .opInvoke, .opDup, .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opFromAltStack, .opDup, .opToAltStack, .opDup]
private def m2v2Fn_70__b1 : List UInt8 := [0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x54, 0x8a, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76]
theorem m2v2Fn_70__sz_c1 : m2v2Fn_70__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__val_c1 : m2v2Fn_70__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__enc_c1 : (m2v2Fn_70__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_70__b1 := by decide
def m2v2Fn_70__c2 : Array Opcode := #[.opAdd, .opAdd, .opSmallInt 7, .opRoll, .opSwap, .opSub, .push (.direct 43) (ByteArray.mk #[0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09]), .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opFromAltStack]
private def m2v2Fn_70__b2 : List UInt8 := [0x93, 0x93, 0x57, 0x7a, 0x7c, 0x94, 0x2b, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x93, 0x51, 0x8a, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79, 0x54, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x01, 0x29, 0x8a, 0x6c, 0x93, 0x51, 0x8a, 0x53, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x6c]
theorem m2v2Fn_70__sz_c2 : m2v2Fn_70__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__val_c2 : m2v2Fn_70__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__enc_c2 : (m2v2Fn_70__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_70__b2 := by decide
def m2v2Fn_70__c3 : Array Opcode := #[.opUntil, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 6, .opInvoke, .opFromAltStack]
private def m2v2Fn_70__b3 : List UInt8 := [0x66, 0x53, 0x7a, 0x75, 0x56, 0x8a, 0x6c]
theorem m2v2Fn_70__sz_c3 : m2v2Fn_70__c3.size = 7 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__val_c3 : m2v2Fn_70__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_70__enc_c3 : (m2v2Fn_70__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_70__b3 := by decide
def m2v2Fn_70__t0_0 : Array Opcode := m2v2Fn_70__c0 ++ m2v2Fn_70__c1
theorem m2v2Fn_70__sz_t0_0 : m2v2Fn_70__t0_0.size = 80 := by simp [m2v2Fn_70__t0_0, m2v2Fn_70__sz_c0, m2v2Fn_70__sz_c1]
def m2v2Fn_70__t0_1 : Array Opcode := m2v2Fn_70__c2 ++ m2v2Fn_70__c3
theorem m2v2Fn_70__sz_t0_1 : m2v2Fn_70__t0_1.size = 47 := by simp [m2v2Fn_70__t0_1, m2v2Fn_70__sz_c2, m2v2Fn_70__sz_c3]
def m2v2FnOps_70 : Array Opcode := m2v2Fn_70__t0_0 ++ m2v2Fn_70__t0_1
theorem m2v2FnOps_70_size : m2v2FnOps_70.size = 127 := by simp [m2v2FnOps_70, m2v2Fn_70__sz_t0_0, m2v2Fn_70__sz_t0_1]
private theorem m2v2Fn_70__toList_eq : m2v2FnOps_70.toList = (m2v2Fn_70__c0.toList ++ m2v2Fn_70__c1.toList ++ m2v2Fn_70__c2.toList ++ m2v2Fn_70__c3.toList) := by
  simp only [m2v2FnOps_70, m2v2Fn_70__t0_1, m2v2Fn_70__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_70__body_eq : m2v2FnBody_70.data.toList = [m2v2Fn_70__b0, m2v2Fn_70__b1, m2v2Fn_70__b2, m2v2Fn_70__b3].flatten := by
  have h := p3EqChunkStreams_sound 381 [] [m2v2FnBody_70.data.toList] [] [m2v2Fn_70__b0, m2v2Fn_70__b1, m2v2Fn_70__b2, m2v2Fn_70__b3] (by decide)
  simpa using h
private theorem m2v2Fn_70__val_all : m2v2FnOps_70.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_70__c0.toList ++ m2v2Fn_70__c1.toList ++ m2v2Fn_70__c2.toList ++ m2v2Fn_70__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_70__val_c0, m2v2_toList_all_of_array_all m2v2Fn_70__val_c1, m2v2_toList_all_of_array_all m2v2Fn_70__val_c2, m2v2_toList_all_of_array_all m2v2Fn_70__val_c3, Bool.and_self]
  rw [m2v2Fn_70__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_70__enc_all : (m2v2FnOps_70.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_70__b0, m2v2Fn_70__b1, m2v2Fn_70__b2, m2v2Fn_70__b3].flatten := by
  have he0 : ((m2v2Fn_70__c0.toList ++ m2v2Fn_70__c1.toList ++ m2v2Fn_70__c2.toList ++ m2v2Fn_70__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_70__b0 ++ m2v2Fn_70__b1 ++ m2v2Fn_70__b2 ++ m2v2Fn_70__b3) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_70__enc_c0, m2v2Fn_70__enc_c1, m2v2Fn_70__enc_c2, m2v2Fn_70__enc_c3]
  rw [m2v2Fn_70__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_70 : decodeBytecode m2v2FnBody_70 = some m2v2FnOps_70 := by
  have hval : m2v2FnOps_70.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_70__val_all
  have henc : m2v2FnBody_70.data.toList = (m2v2FnOps_70.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_70__body_eq, m2v2Fn_70__enc_all]
  exact decode_of_list_eq m2v2FnBody_70 m2v2FnOps_70 henc hval
def m2v2FnOps_71 : Array Opcode := #[.opSmallInt 1, .opRot, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opSwap, .opSmallInt 4, .opInvoke, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opAdd, .opSwap, .opSub, .opSwap, .opSub, .opSmallInt 2, .opInvoke, .opDup, .opAdd, .opAdd, .op1Add, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_71 : decodeBytecode m2v2FnBody_71 = some m2v2FnOps_71 :=
  m2v2_decode_direct_small m2v2FnBody_71 m2v2FnOps_71 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_71_size : m2v2FnOps_71.size = 39 := rfl
def m2v2Fn_72__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xa0]), .opInvoke, .push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .opSmallInt 5, .opPick, .opIf, .opSwap, .opSmallInt 8, .opSplit, .opRot, .opRot, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .opEndIf, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]
private def m2v2Fn_72__b0 : List UInt8 := [0x01, 0xa0, 0x8a, 0x00, 0x6b, 0x65, 0x52, 0x7a, 0x01, 0x30, 0x7f, 0x53, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x55, 0x79, 0x63, 0x7c, 0x58, 0x7f, 0x7b, 0x7b, 0x56, 0x79, 0x01, 0x19, 0x8a, 0x68, 0x01, 0x18, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x01, 0x17, 0x8a]
theorem m2v2Fn_72__sz_c0 : m2v2Fn_72__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_72__val_c0 : m2v2Fn_72__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_72__enc_c0 : (m2v2Fn_72__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_72__b0 := by decide
def m2v2Fn_72__c1 : Array Opcode := #[.opFromAltStack, .opSwap, .opCat, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 4, .opInvoke, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .opRot, .opSmallInt 2, .opPick, .opDup, .opAdd, .opSub, .opOver, .opSub, .push (.direct 43) (ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02]), .opAdd, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opRot, .opToAltStack, .opSwap, .opToAltStack, .opRot, .opOver]
private def m2v2Fn_72__b1 : List UInt8 := [0x6c, 0x7c, 0x7e, 0x6b, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x93, 0x6b, 0x6b, 0x6b, 0x01, 0x18, 0x7f, 0x54, 0x8a, 0x7c, 0x54, 0x8a, 0x7c, 0x7b, 0x52, 0x79, 0x76, 0x93, 0x94, 0x78, 0x94, 0x2b, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x93, 0x6c, 0x6c, 0x6c, 0x7b, 0x6b, 0x7c, 0x6b, 0x7b, 0x78]
theorem m2v2Fn_72__sz_c1 : m2v2Fn_72__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_72__val_c1 : m2v2Fn_72__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_72__enc_c1 : (m2v2Fn_72__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_72__b1 := by decide
def m2v2Fn_72__c2 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .opRot, .opAdd, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opFromAltStack, .opFromAltStack, .opSwap, .opRot, .opSmallInt 3, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 6, .opInvoke, .opFromAltStack]
private def m2v2Fn_72__b2 : List UInt8 := [0x00, 0x8a, 0x7b, 0x93, 0x51, 0x8a, 0x00, 0x8a, 0x93, 0x51, 0x8a, 0x6c, 0x6c, 0x7c, 0x7b, 0x53, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x6c, 0x66, 0x54, 0x7a, 0x75, 0x53, 0x7a, 0x75, 0x56, 0x8a, 0x6c]
theorem m2v2Fn_72__sz_c2 : m2v2Fn_72__c2.size = 38 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_72__val_c2 : m2v2Fn_72__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_72__enc_c2 : (m2v2Fn_72__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_72__b2 := by decide
def m2v2Fn_72__t0_0 : Array Opcode := m2v2Fn_72__c0 ++ m2v2Fn_72__c1
theorem m2v2Fn_72__sz_t0_0 : m2v2Fn_72__t0_0.size = 80 := by simp [m2v2Fn_72__t0_0, m2v2Fn_72__sz_c0, m2v2Fn_72__sz_c1]
def m2v2FnOps_72 : Array Opcode := m2v2Fn_72__t0_0 ++ m2v2Fn_72__c2
theorem m2v2FnOps_72_size : m2v2FnOps_72.size = 118 := by simp [m2v2FnOps_72, m2v2Fn_72__sz_t0_0, m2v2Fn_72__sz_c2]
private theorem m2v2Fn_72__toList_eq : m2v2FnOps_72.toList = (m2v2Fn_72__c0.toList ++ m2v2Fn_72__c1.toList ++ m2v2Fn_72__c2.toList) := by
  simp only [m2v2FnOps_72, m2v2Fn_72__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_72__body_eq : m2v2FnBody_72.data.toList = [m2v2Fn_72__b0, m2v2Fn_72__b1, m2v2Fn_72__b2].flatten := by
  have h := p3EqChunkStreams_sound 372 [] [m2v2FnBody_72.data.toList] [] [m2v2Fn_72__b0, m2v2Fn_72__b1, m2v2Fn_72__b2] (by decide)
  simpa using h
private theorem m2v2Fn_72__val_all : m2v2FnOps_72.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_72__c0.toList ++ m2v2Fn_72__c1.toList ++ m2v2Fn_72__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_72__val_c0, m2v2_toList_all_of_array_all m2v2Fn_72__val_c1, m2v2_toList_all_of_array_all m2v2Fn_72__val_c2, Bool.and_self]
  rw [m2v2Fn_72__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_72__enc_all : (m2v2FnOps_72.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_72__b0, m2v2Fn_72__b1, m2v2Fn_72__b2].flatten := by
  have he0 : ((m2v2Fn_72__c0.toList ++ m2v2Fn_72__c1.toList ++ m2v2Fn_72__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_72__b0 ++ m2v2Fn_72__b1 ++ m2v2Fn_72__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_72__enc_c0, m2v2Fn_72__enc_c1, m2v2Fn_72__enc_c2]
  rw [m2v2Fn_72__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_72 : decodeBytecode m2v2FnBody_72 = some m2v2FnOps_72 := by
  have hval : m2v2FnOps_72.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_72__val_all
  have henc : m2v2FnBody_72.data.toList = (m2v2FnOps_72.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_72__body_eq, m2v2Fn_72__enc_all]
  exact decode_of_list_eq m2v2FnBody_72 m2v2FnOps_72 henc hval
def m2v2Fn_73__c0 : Array Opcode := #[.opSmallInt 3, .opRoll, .opToAltStack, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x60]), .opSub, .opSplit, .opSwap, .opToAltStack, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 4, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack]
private def m2v2Fn_73__b0 : List UInt8 := [0x53, 0x7a, 0x6b, 0x00, 0x65, 0x6c, 0x82, 0x01, 0x60, 0x94, 0x7f, 0x7c, 0x6b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x54, 0x8a, 0x6b, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x53, 0x7a, 0x01, 0x29, 0x8a, 0x6c, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x6c]
theorem m2v2Fn_73__sz_c0 : m2v2Fn_73__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_73__val_c0 : m2v2Fn_73__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_73__enc_c0 : (m2v2Fn_73__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_73__b0 := by decide
def m2v2Fn_73__c1 : Array Opcode := #[.opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opInvoke]
private def m2v2Fn_73__b1 : List UInt8 := [0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x6d, 0x75, 0x6c, 0x51, 0x8a, 0x55, 0x8a]
theorem m2v2Fn_73__sz_c1 : m2v2Fn_73__c1.size = 15 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_73__val_c1 : m2v2Fn_73__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_73__enc_c1 : (m2v2Fn_73__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_73__b1 := by decide
def m2v2FnOps_73 : Array Opcode := m2v2Fn_73__c0 ++ m2v2Fn_73__c1
theorem m2v2FnOps_73_size : m2v2FnOps_73.size = 55 := by simp [m2v2FnOps_73, m2v2Fn_73__sz_c0, m2v2Fn_73__sz_c1]
private theorem m2v2Fn_73__toList_eq : m2v2FnOps_73.toList = (m2v2Fn_73__c0.toList ++ m2v2Fn_73__c1.toList) := by
  simp only [m2v2FnOps_73, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_73__body_eq : m2v2FnBody_73.data.toList = [m2v2Fn_73__b0, m2v2Fn_73__b1].flatten := by
  have h := p3EqChunkStreams_sound 258 [] [m2v2FnBody_73.data.toList] [] [m2v2Fn_73__b0, m2v2Fn_73__b1] (by decide)
  simpa using h
private theorem m2v2Fn_73__val_all : m2v2FnOps_73.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_73__c0.toList ++ m2v2Fn_73__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_73__val_c0, m2v2_toList_all_of_array_all m2v2Fn_73__val_c1, Bool.and_self]
  rw [m2v2Fn_73__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_73__enc_all : (m2v2FnOps_73.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_73__b0, m2v2Fn_73__b1].flatten := by
  have he0 : ((m2v2Fn_73__c0.toList ++ m2v2Fn_73__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_73__b0 ++ m2v2Fn_73__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_73__enc_c0, m2v2Fn_73__enc_c1]
  rw [m2v2Fn_73__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_73 : decodeBytecode m2v2FnBody_73 = some m2v2FnOps_73 := by
  have hval : m2v2FnOps_73.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_73__val_all
  have henc : m2v2FnBody_73.data.toList = (m2v2FnOps_73.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_73__body_eq, m2v2Fn_73__enc_all]
  exact decode_of_list_eq m2v2FnBody_73 m2v2FnOps_73 henc hval
def m2v2FnOps_74 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opRot]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_74 : decodeBytecode m2v2FnBody_74 = some m2v2FnOps_74 :=
  m2v2_decode_direct_small m2v2FnBody_74 m2v2FnOps_74 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_74_size : m2v2FnOps_74.size = 16 := rfl
def m2v2Fn_75__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 3, .opRoll, .op1Negate, .opToAltStack, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSub, .opSplit, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x30]), .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 6, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opSwap, .opSmallInt 4]
private def m2v2Fn_75__b0 : List UInt8 := [0x01, 0x18, 0x7f, 0x6b, 0x01, 0x16, 0x8a, 0x57, 0x8a, 0x53, 0x7a, 0x4f, 0x6b, 0x65, 0x82, 0x02, 0xc0, 0x00, 0x94, 0x7f, 0x65, 0x82, 0x01, 0x30, 0x94, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x16, 0x8a, 0x56, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x7c, 0x54]
theorem m2v2Fn_75__sz_c0 : m2v2Fn_75__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_75__val_c0 : m2v2Fn_75__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_75__enc_c0 : (m2v2Fn_75__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_75__b0 := by decide
def m2v2Fn_75__c1 : Array Opcode := #[.opInvoke, .opAdd, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNot, .opUntil, .op2Drop, .op2Drop, .op1Negate, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 7, .opInvoke, .opBegin, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 6, .opRoll]
private def m2v2Fn_75__b1 : List UInt8 := [0x8a, 0x93, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x82, 0x91, 0x66, 0x6d, 0x6d, 0x4f, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x4f, 0x6b, 0x01, 0x16, 0x8a, 0x57, 0x8a, 0x65, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x56, 0x7a]
theorem m2v2Fn_75__sz_c1 : m2v2Fn_75__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_75__val_c1 : m2v2Fn_75__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_75__enc_c1 : (m2v2Fn_75__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_75__b1 := by decide
def m2v2Fn_75__c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 4, .opRoll, .opAdd, .opToAltStack, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .op2Drop, .opDrop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opNip, .opSmallInt 6, .opInvoke]
private def m2v2Fn_75__b2 : List UInt8 := [0x01, 0x29, 0x8a, 0x54, 0x7a, 0x93, 0x6b, 0x53, 0x79, 0x00, 0x9f, 0x66, 0x6d, 0x75, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x77, 0x56, 0x8a]
theorem m2v2Fn_75__sz_c2 : m2v2Fn_75__c2.size = 31 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_75__val_c2 : m2v2Fn_75__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_75__enc_c2 : (m2v2Fn_75__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_75__b2 := by decide
def m2v2Fn_75__t0_0 : Array Opcode := m2v2Fn_75__c0 ++ m2v2Fn_75__c1
theorem m2v2Fn_75__sz_t0_0 : m2v2Fn_75__t0_0.size = 80 := by simp [m2v2Fn_75__t0_0, m2v2Fn_75__sz_c0, m2v2Fn_75__sz_c1]
def m2v2FnOps_75 : Array Opcode := m2v2Fn_75__t0_0 ++ m2v2Fn_75__c2
theorem m2v2FnOps_75_size : m2v2FnOps_75.size = 111 := by simp [m2v2FnOps_75, m2v2Fn_75__sz_t0_0, m2v2Fn_75__sz_c2]
private theorem m2v2Fn_75__toList_eq : m2v2FnOps_75.toList = (m2v2Fn_75__c0.toList ++ m2v2Fn_75__c1.toList ++ m2v2Fn_75__c2.toList) := by
  simp only [m2v2FnOps_75, m2v2Fn_75__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_75__body_eq : m2v2FnBody_75.data.toList = [m2v2Fn_75__b0, m2v2Fn_75__b1, m2v2Fn_75__b2].flatten := by
  have h := p3EqChunkStreams_sound 321 [] [m2v2FnBody_75.data.toList] [] [m2v2Fn_75__b0, m2v2Fn_75__b1, m2v2Fn_75__b2] (by decide)
  simpa using h
private theorem m2v2Fn_75__val_all : m2v2FnOps_75.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_75__c0.toList ++ m2v2Fn_75__c1.toList ++ m2v2Fn_75__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_75__val_c0, m2v2_toList_all_of_array_all m2v2Fn_75__val_c1, m2v2_toList_all_of_array_all m2v2Fn_75__val_c2, Bool.and_self]
  rw [m2v2Fn_75__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_75__enc_all : (m2v2FnOps_75.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_75__b0, m2v2Fn_75__b1, m2v2Fn_75__b2].flatten := by
  have he0 : ((m2v2Fn_75__c0.toList ++ m2v2Fn_75__c1.toList ++ m2v2Fn_75__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_75__b0 ++ m2v2Fn_75__b1 ++ m2v2Fn_75__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_75__enc_c0, m2v2Fn_75__enc_c1, m2v2Fn_75__enc_c2]
  rw [m2v2Fn_75__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_75 : decodeBytecode m2v2FnBody_75 = some m2v2FnOps_75 := by
  have hval : m2v2FnOps_75.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_75__val_all
  have henc : m2v2FnBody_75.data.toList = (m2v2FnOps_75.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_75__body_eq, m2v2Fn_75__enc_all]
  exact decode_of_list_eq m2v2FnBody_75 m2v2FnOps_75 henc hval
def m2v2FnOps_76 : Array Opcode := #[.opSwap, .opSmallInt 4, .opInvoke, .opSwap, .opSmallInt 1, .opRot, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opOver, .opDup, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opAdd, .opSwap, .opSub, .opSwap, .opSub, .opSmallInt 2, .opInvoke, .opDup, .opAdd, .opAdd, .op1Add, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_76 : decodeBytecode m2v2FnBody_76 = some m2v2FnOps_76 :=
  m2v2_decode_direct_small m2v2FnBody_76 m2v2FnOps_76 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_76_size : m2v2FnOps_76.size = 43 := rfl
def m2v2Fn_77__c0 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 4, .opInvoke, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opDup, .op1Add, .opSmallInt 2, .opInvoke, .opDup, .opAdd, .opAdd, .opSmallInt 3, .opPick, .opSub, .opSmallInt 2, .opPick, .opSub, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opPick, .opDup, .opAdd, .opSmallInt 3, .opPick, .opAdd, .push (.direct 43) (ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02]), .opAdd, .op1Sub]
private def m2v2Fn_77__b0 : List UInt8 := [0x65, 0x01, 0x30, 0x7f, 0x6b, 0x01, 0x18, 0x7f, 0x54, 0x8a, 0x7c, 0x54, 0x8a, 0x7c, 0x6e, 0x00, 0x8a, 0x76, 0x8b, 0x52, 0x8a, 0x76, 0x93, 0x93, 0x53, 0x79, 0x94, 0x52, 0x79, 0x94, 0x51, 0x8a, 0x53, 0x79, 0x76, 0x93, 0x53, 0x79, 0x93, 0x2b, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x93, 0x8c]
theorem m2v2Fn_77__sz_c0 : m2v2Fn_77__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_77__val_c0 : m2v2Fn_77__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_77__enc_c0 : (m2v2Fn_77__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_77__b0 := by decide
def m2v2Fn_77__c1 : Array Opcode := #[.opSmallInt 2, .opPick, .opDup, .opAdd, .opSub, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opPick, .opDup, .opAdd, .opSmallInt 5, .opPick, .opAdd, .push (.direct 43) (ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02]), .opAdd, .op1Sub, .opSmallInt 3, .opPick, .opDup, .opAdd, .opSub, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 2, .opLShiftNum, .op1Add, .push (.direct 43) (ByteArray.mk #[0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03]), .opAdd, .opSmallInt 4, .opRoll, .opDup, .opAdd, .opSub, .opSmallInt 4, .opRoll, .opDup, .opAdd]
private def m2v2Fn_77__b1 : List UInt8 := [0x52, 0x79, 0x76, 0x93, 0x94, 0x51, 0x8a, 0x53, 0x79, 0x76, 0x93, 0x55, 0x79, 0x93, 0x2b, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x93, 0x8c, 0x53, 0x79, 0x76, 0x93, 0x94, 0x51, 0x8a, 0x53, 0x7a, 0x52, 0x8d, 0x8b, 0x2b, 0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x93, 0x54, 0x7a, 0x76, 0x93, 0x94, 0x54, 0x7a, 0x76, 0x93]
theorem m2v2Fn_77__sz_c1 : m2v2Fn_77__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_77__val_c1 : m2v2Fn_77__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_77__enc_c1 : (m2v2Fn_77__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_77__b1 := by decide
def m2v2Fn_77__c2 : Array Opcode := #[.opSub, .opSmallInt 1, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
private def m2v2Fn_77__b2 : List UInt8 := [0x94, 0x51, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75]
theorem m2v2Fn_77__sz_c2 : m2v2Fn_77__c2.size = 8 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_77__val_c2 : m2v2Fn_77__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_77__enc_c2 : (m2v2Fn_77__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_77__b2 := by decide
def m2v2Fn_77__t0_0 : Array Opcode := m2v2Fn_77__c0 ++ m2v2Fn_77__c1
theorem m2v2Fn_77__sz_t0_0 : m2v2Fn_77__t0_0.size = 80 := by simp [m2v2Fn_77__t0_0, m2v2Fn_77__sz_c0, m2v2Fn_77__sz_c1]
def m2v2FnOps_77 : Array Opcode := m2v2Fn_77__t0_0 ++ m2v2Fn_77__c2
theorem m2v2FnOps_77_size : m2v2FnOps_77.size = 88 := by simp [m2v2FnOps_77, m2v2Fn_77__sz_t0_0, m2v2Fn_77__sz_c2]
private theorem m2v2Fn_77__toList_eq : m2v2FnOps_77.toList = (m2v2Fn_77__c0.toList ++ m2v2Fn_77__c1.toList ++ m2v2Fn_77__c2.toList) := by
  simp only [m2v2FnOps_77, m2v2Fn_77__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_77__body_eq : m2v2FnBody_77.data.toList = [m2v2Fn_77__b0, m2v2Fn_77__b1, m2v2Fn_77__b2].flatten := by
  have h := p3EqChunkStreams_sound 419 [] [m2v2FnBody_77.data.toList] [] [m2v2Fn_77__b0, m2v2Fn_77__b1, m2v2Fn_77__b2] (by decide)
  simpa using h
private theorem m2v2Fn_77__val_all : m2v2FnOps_77.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_77__c0.toList ++ m2v2Fn_77__c1.toList ++ m2v2Fn_77__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_77__val_c0, m2v2_toList_all_of_array_all m2v2Fn_77__val_c1, m2v2_toList_all_of_array_all m2v2Fn_77__val_c2, Bool.and_self]
  rw [m2v2Fn_77__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_77__enc_all : (m2v2FnOps_77.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_77__b0, m2v2Fn_77__b1, m2v2Fn_77__b2].flatten := by
  have he0 : ((m2v2Fn_77__c0.toList ++ m2v2Fn_77__c1.toList ++ m2v2Fn_77__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_77__b0 ++ m2v2Fn_77__b1 ++ m2v2Fn_77__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_77__enc_c0, m2v2Fn_77__enc_c1, m2v2Fn_77__enc_c2]
  rw [m2v2Fn_77__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_77 : decodeBytecode m2v2FnBody_77 = some m2v2FnOps_77 := by
  have hval : m2v2FnOps_77.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_77__val_all
  have henc : m2v2FnBody_77.data.toList = (m2v2FnOps_77.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_77__body_eq, m2v2Fn_77__enc_all]
  exact decode_of_list_eq m2v2FnBody_77 m2v2FnOps_77 henc hval
def m2v2FnOps_78 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .op2Dup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opPick, .opSmallInt 2, .opLShiftNum, .opSmallInt 2, .opAdd, .opDup, .opPick, .opRot, .opMul, .opOver, .op1Add, .opPick, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opOver, .op1Add, .opPick, .opSmallInt 3, .opRoll, .opMul, .opAdd, .opSwap, .opPick, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_78 : decodeBytecode m2v2FnBody_78 = some m2v2FnOps_78 :=
  m2v2_decode_direct_small m2v2FnBody_78 m2v2FnOps_78 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_78_size : m2v2FnOps_78.size = 44 := rfl
def m2v2FnOps_79 : Array Opcode := #[.push .op0 ByteArray.empty, .opRot, .opRot, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opRot, .opDrop, .opSwap, .op1Sub, .opFromAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opRot, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .op1Sub, .opDup, .opNot, .opSwap, .opFromAltStack, .opRot, .opUntil, .op2Drop]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_79 : decodeBytecode m2v2FnBody_79 = some m2v2FnOps_79 :=
  m2v2_decode_direct_small m2v2FnBody_79 m2v2FnOps_79 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_79_size : m2v2FnOps_79.size = 25 := rfl
def m2v2FnOps_80 : Array Opcode := #[.op2Dup, .opAdd, .opToAltStack, .opSub, .push (.direct 51) (ByteArray.mk #[0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35, 0x36, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0xa1, 0x00, 0x00, 0x00, 0x94, 0xff, 0xff, 0xff, 0x35]), .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opPick, .opMul, .opSwap, .opBin2Num, .opSmallInt 3, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opPick, .opMul, .opAdd, .opSwap, .opBin2Num, .opRot, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opPick, .opMul, .opAdd, .opFromAltStack, .opAdd]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_80 : decodeBytecode m2v2FnBody_80 = some m2v2FnOps_80 :=
  m2v2_decode_direct_small m2v2FnBody_80 m2v2FnOps_80 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_80_size : m2v2FnOps_80.size = 44 := rfl
def m2v2Fn_81__c0 : Array Opcode := #[.opSmallInt 16, .opSplit, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .op2Dup, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opSwap, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
private def m2v2Fn_81__b0 : List UInt8 := [0x60, 0x7f, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x7c, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x01, 0x00, 0x7e, 0x81]
theorem m2v2Fn_81__sz_c0 : m2v2Fn_81__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_81__val_c0 : m2v2Fn_81__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_81__enc_c0 : (m2v2Fn_81__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_81__b0 := by decide
def m2v2Fn_81__c1 : Array Opcode := #[.op2Dup, .opMax, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opLessThan, .opVerify, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 3, .opRoll, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .op2Dup, .opAdd, .opRot, .opRot, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .opSmallInt 4, .opPick, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opPick, .opMul, .opSwap, .opSmallInt 7, .opPick, .opMul, .opAdd, .opToAltStack, .op2Dup]
private def m2v2Fn_81__b1 : List UInt8 := [0x6e, 0xa4, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x9f, 0x69, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x53, 0x7a, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x93, 0x54, 0x79, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x79, 0x95, 0x7c, 0x57, 0x79, 0x95, 0x93, 0x6b, 0x6e]
theorem m2v2Fn_81__sz_c1 : m2v2Fn_81__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_81__val_c1 : m2v2Fn_81__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_81__enc_c1 : (m2v2Fn_81__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_81__b1 := by decide
def m2v2Fn_81__c2 : Array Opcode := #[.opAdd, .opRot, .opRot, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .opRot, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opPick, .opMul, .opAdd, .opFromAltStack, .opAdd]
private def m2v2Fn_81__b2 : List UInt8 := [0x93, 0x7b, 0x7b, 0x7c, 0x94, 0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x7b, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x53, 0x79, 0x95, 0x93, 0x6c, 0x93]
theorem m2v2Fn_81__sz_c2 : m2v2Fn_81__c2.size = 17 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_81__val_c2 : m2v2Fn_81__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_81__enc_c2 : (m2v2Fn_81__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_81__b2 := by decide
def m2v2Fn_81__t0_0 : Array Opcode := m2v2Fn_81__c0 ++ m2v2Fn_81__c1
theorem m2v2Fn_81__sz_t0_0 : m2v2Fn_81__t0_0.size = 80 := by simp [m2v2Fn_81__t0_0, m2v2Fn_81__sz_c0, m2v2Fn_81__sz_c1]
def m2v2FnOps_81 : Array Opcode := m2v2Fn_81__t0_0 ++ m2v2Fn_81__c2
theorem m2v2FnOps_81_size : m2v2FnOps_81.size = 97 := by simp [m2v2FnOps_81, m2v2Fn_81__sz_t0_0, m2v2Fn_81__sz_c2]
private theorem m2v2Fn_81__toList_eq : m2v2FnOps_81.toList = (m2v2Fn_81__c0.toList ++ m2v2Fn_81__c1.toList ++ m2v2Fn_81__c2.toList) := by
  simp only [m2v2FnOps_81, m2v2Fn_81__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_81__body_eq : m2v2FnBody_81.data.toList = [m2v2Fn_81__b0, m2v2Fn_81__b1, m2v2Fn_81__b2].flatten := by
  have h := p3EqChunkStreams_sound 391 [] [m2v2FnBody_81.data.toList] [] [m2v2Fn_81__b0, m2v2Fn_81__b1, m2v2Fn_81__b2] (by decide)
  simpa using h
private theorem m2v2Fn_81__val_all : m2v2FnOps_81.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_81__c0.toList ++ m2v2Fn_81__c1.toList ++ m2v2Fn_81__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_81__val_c0, m2v2_toList_all_of_array_all m2v2Fn_81__val_c1, m2v2_toList_all_of_array_all m2v2Fn_81__val_c2, Bool.and_self]
  rw [m2v2Fn_81__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_81__enc_all : (m2v2FnOps_81.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_81__b0, m2v2Fn_81__b1, m2v2Fn_81__b2].flatten := by
  have he0 : ((m2v2Fn_81__c0.toList ++ m2v2Fn_81__c1.toList ++ m2v2Fn_81__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_81__b0 ++ m2v2Fn_81__b1 ++ m2v2Fn_81__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_81__enc_c0, m2v2Fn_81__enc_c1, m2v2Fn_81__enc_c2]
  rw [m2v2Fn_81__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_81 : decodeBytecode m2v2FnBody_81 = some m2v2FnOps_81 := by
  have hval : m2v2FnOps_81.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_81__val_all
  have henc : m2v2FnBody_81.data.toList = (m2v2FnOps_81.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_81__body_eq, m2v2Fn_81__enc_all]
  exact decode_of_list_eq m2v2FnBody_81 m2v2FnOps_81 henc hval
def m2v2Fn_82__c0 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 1) (ByteArray.mk #[0xad]), .opInvoke, .opSmallInt 15, .opPick, .opMul, .opSmallInt 1, .opInvoke, .opSwap, .opSmallInt 16, .opPick, .opMul, .opSmallInt 1, .opInvoke, .opSwap, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opSplit, .opSwap, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 4]
private def m2v2Fn_82__b0 : List UInt8 := [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x01, 0xad, 0x8a, 0x5f, 0x79, 0x95, 0x51, 0x8a, 0x7c, 0x60, 0x79, 0x95, 0x51, 0x8a, 0x7c, 0x6e, 0x00, 0x8a, 0x6b, 0x6b, 0x6b, 0x02, 0x00, 0x01, 0x7f, 0x7c, 0x02, 0x80, 0x00, 0x7f, 0x7c, 0x01, 0x40, 0x7f, 0x7c, 0x01, 0x20, 0x7f, 0x7b, 0x01, 0x20, 0x7f, 0x54]
theorem m2v2Fn_82__sz_c0 : m2v2Fn_82__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__val_c0 : m2v2Fn_82__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__enc_c0 : (m2v2Fn_82__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_82__b0 := by decide
def m2v2Fn_82__c1 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 8, .opRoll, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opRot, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x27]), .push (.direct 1) (ByteArray.mk #[0x57]), .opSmallInt 6, .opRoll]
private def m2v2Fn_82__b1 : List UInt8 := [0x7a, 0x01, 0x40, 0x7f, 0x7c, 0x01, 0x20, 0x7f, 0x7b, 0x01, 0x20, 0x7f, 0x58, 0x7a, 0x02, 0x80, 0x00, 0x7f, 0x7c, 0x01, 0x40, 0x7f, 0x7c, 0x01, 0x20, 0x7f, 0x7b, 0x01, 0x20, 0x7f, 0x54, 0x7a, 0x01, 0x40, 0x7f, 0x7c, 0x01, 0x20, 0x7f, 0x7b, 0x01, 0x20, 0x7f, 0x6c, 0x6c, 0x6c, 0x01, 0x4e, 0x01, 0x27, 0x01, 0x57, 0x56, 0x7a]
theorem m2v2Fn_82__sz_c1 : m2v2Fn_82__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__val_c1 : m2v2Fn_82__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__enc_c1 : (m2v2Fn_82__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_82__b1 := by decide
def m2v2Fn_82__c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x7e]), .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opSmallInt 15, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .opSmallInt 6, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x33]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x36]), .push (.direct 1) (ByteArray.mk #[0x7b]), .push (.direct 2) (ByteArray.mk #[0xab, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x75]), .push (.direct 2) (ByteArray.mk #[0xa5, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x5a]), .push (.direct 1) (ByteArray.mk #[0x2d]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opSmallInt 6, .opRoll]
private def m2v2Fn_82__b2 : List UInt8 := [0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x7e, 0x02, 0x9f, 0x00, 0x5f, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x56, 0x53, 0x01, 0x33, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x36, 0x01, 0x7b, 0x02, 0xab, 0x00, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x2a, 0x01, 0x75, 0x02, 0xa5, 0x00, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x5a, 0x01, 0x2d, 0x01, 0x5d, 0x56, 0x7a]
theorem m2v2Fn_82__sz_c2 : m2v2Fn_82__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__val_c2 : m2v2Fn_82__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__enc_c2 : (m2v2Fn_82__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_82__b2 := by decide
def m2v2Fn_82__c3 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x51]), .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x39]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x7e]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .opSmallInt 12, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x36]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opSmallInt 6, .opRoll]
private def m2v2Fn_82__b3 : List UInt8 := [0x01, 0x2e, 0x8a, 0x6b, 0x02, 0xa2, 0x00, 0x01, 0x51, 0x02, 0x81, 0x00, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x12, 0x59, 0x01, 0x39, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x02, 0x9c, 0x00, 0x01, 0x4e, 0x01, 0x7e, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x5c, 0x56, 0x01, 0x36, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x54, 0x01, 0x2a, 0x01, 0x5a, 0x56, 0x7a]
theorem m2v2Fn_82__sz_c3 : m2v2Fn_82__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__val_c3 : m2v2Fn_82__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__enc_c3 : (m2v2Fn_82__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_82__b3 := by decide
def m2v2Fn_82__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .opSmallInt 12, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 6, .opRoll]
private def m2v2Fn_82__b4 : List UInt8 := [0x01, 0x2e, 0x8a, 0x6b, 0x02, 0x84, 0x00, 0x02, 0xa2, 0x00, 0x01, 0x12, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x78, 0x02, 0x9c, 0x00, 0x5c, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x02, 0xa8, 0x00, 0x01, 0x54, 0x02, 0x84, 0x00, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x30, 0x01, 0x78, 0x02, 0xa8, 0x00, 0x56, 0x7a, 0x01, 0x2e, 0x8a, 0x6b, 0x01, 0x60, 0x01, 0x30, 0x01, 0x60, 0x56, 0x7a]
theorem m2v2Fn_82__sz_c4 : m2v2Fn_82__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__val_c4 : m2v2Fn_82__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__enc_c4 : (m2v2Fn_82__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_82__b4 := by decide
def m2v2Fn_82__c5 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x94]), .opInvoke]
private def m2v2Fn_82__b5 : List UInt8 := [0x01, 0x2e, 0x8a, 0x6b, 0x6d, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x94, 0x8a]
theorem m2v2Fn_82__sz_c5 : m2v2Fn_82__c5.size = 23 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__val_c5 : m2v2Fn_82__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_82__enc_c5 : (m2v2Fn_82__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_82__b5 := by decide
def m2v2Fn_82__t0_0 : Array Opcode := m2v2Fn_82__c0 ++ m2v2Fn_82__c1
theorem m2v2Fn_82__sz_t0_0 : m2v2Fn_82__t0_0.size = 80 := by simp [m2v2Fn_82__t0_0, m2v2Fn_82__sz_c0, m2v2Fn_82__sz_c1]
def m2v2Fn_82__t0_1 : Array Opcode := m2v2Fn_82__c2 ++ m2v2Fn_82__c3
theorem m2v2Fn_82__sz_t0_1 : m2v2Fn_82__t0_1.size = 80 := by simp [m2v2Fn_82__t0_1, m2v2Fn_82__sz_c2, m2v2Fn_82__sz_c3]
def m2v2Fn_82__t0_2 : Array Opcode := m2v2Fn_82__c4 ++ m2v2Fn_82__c5
theorem m2v2Fn_82__sz_t0_2 : m2v2Fn_82__t0_2.size = 63 := by simp [m2v2Fn_82__t0_2, m2v2Fn_82__sz_c4, m2v2Fn_82__sz_c5]
def m2v2Fn_82__t1_0 : Array Opcode := m2v2Fn_82__t0_0 ++ m2v2Fn_82__t0_1
theorem m2v2Fn_82__sz_t1_0 : m2v2Fn_82__t1_0.size = 160 := by simp [m2v2Fn_82__t1_0, m2v2Fn_82__sz_t0_0, m2v2Fn_82__sz_t0_1]
def m2v2FnOps_82 : Array Opcode := m2v2Fn_82__t1_0 ++ m2v2Fn_82__t0_2
theorem m2v2FnOps_82_size : m2v2FnOps_82.size = 223 := by simp [m2v2FnOps_82, m2v2Fn_82__sz_t1_0, m2v2Fn_82__sz_t0_2]
private theorem m2v2Fn_82__toList_eq : m2v2FnOps_82.toList = (m2v2Fn_82__c0.toList ++ m2v2Fn_82__c1.toList ++ m2v2Fn_82__c2.toList ++ m2v2Fn_82__c3.toList ++ m2v2Fn_82__c4.toList ++ m2v2Fn_82__c5.toList) := by
  simp only [m2v2FnOps_82, m2v2Fn_82__t1_0, m2v2Fn_82__t0_2, m2v2Fn_82__t0_1, m2v2Fn_82__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_82__body_eq : m2v2FnBody_82.data.toList = [m2v2Fn_82__b0, m2v2Fn_82__b1, m2v2Fn_82__b2, m2v2Fn_82__b3, m2v2Fn_82__b4, m2v2Fn_82__b5].flatten := by
  have h := p3EqChunkStreams_sound 521 [] [m2v2FnBody_82.data.toList] [] [m2v2Fn_82__b0, m2v2Fn_82__b1, m2v2Fn_82__b2, m2v2Fn_82__b3, m2v2Fn_82__b4, m2v2Fn_82__b5] (by decide)
  simpa using h
private theorem m2v2Fn_82__val_all : m2v2FnOps_82.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_82__c0.toList ++ m2v2Fn_82__c1.toList ++ m2v2Fn_82__c2.toList ++ m2v2Fn_82__c3.toList ++ m2v2Fn_82__c4.toList ++ m2v2Fn_82__c5.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_82__val_c0, m2v2_toList_all_of_array_all m2v2Fn_82__val_c1, m2v2_toList_all_of_array_all m2v2Fn_82__val_c2, m2v2_toList_all_of_array_all m2v2Fn_82__val_c3, m2v2_toList_all_of_array_all m2v2Fn_82__val_c4, m2v2_toList_all_of_array_all m2v2Fn_82__val_c5, Bool.and_self]
  rw [m2v2Fn_82__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_82__enc_all : (m2v2FnOps_82.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_82__b0, m2v2Fn_82__b1, m2v2Fn_82__b2, m2v2Fn_82__b3, m2v2Fn_82__b4, m2v2Fn_82__b5].flatten := by
  have he0 : ((m2v2Fn_82__c0.toList ++ m2v2Fn_82__c1.toList ++ m2v2Fn_82__c2.toList ++ m2v2Fn_82__c3.toList ++ m2v2Fn_82__c4.toList ++ m2v2Fn_82__c5.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_82__b0 ++ m2v2Fn_82__b1 ++ m2v2Fn_82__b2 ++ m2v2Fn_82__b3 ++ m2v2Fn_82__b4 ++ m2v2Fn_82__b5) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_82__enc_c0, m2v2Fn_82__enc_c1, m2v2Fn_82__enc_c2, m2v2Fn_82__enc_c3, m2v2Fn_82__enc_c4, m2v2Fn_82__enc_c5]
  rw [m2v2Fn_82__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_82 : decodeBytecode m2v2FnBody_82 = some m2v2FnOps_82 := by
  have hval : m2v2FnOps_82.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_82__val_all
  have henc : m2v2FnBody_82.data.toList = (m2v2FnOps_82.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_82__body_eq, m2v2Fn_82__enc_all]
  exact decode_of_list_eq m2v2FnBody_82 m2v2FnOps_82 henc hval
def m2v2FnOps_83 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xad]), .opInvoke, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .opSmallInt 4, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x94]), .opInvoke, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_83 : decodeBytecode m2v2FnBody_83 = some m2v2FnOps_83 :=
  m2v2_decode_direct_small m2v2FnBody_83 m2v2FnOps_83 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_83_size : m2v2FnOps_83.size = 35 := rfl
def m2v2Fn_84__c0 : Array Opcode := #[.op1Negate, .opToAltStack, .opBegin, .opSwap, .opDup, .opSize, .opNip, .opIf, .push .op0 ByteArray.empty, .opSwap, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opGreaterThan, .opIf, .opSize, .opSmallInt 6, .opRShiftNum, .opSmallInt 5, .opLShiftNum, .opSplit, .opElse, .opSize, .opIf, .opToAltStack, .opElse, .opDrop, .opEndIf, .opEndIf, .opSize, .opNot, .opUntil, .opDrop, .opElse, .opDrop, .opEndIf, .op1Sub, .opDup, .opNot, .opUntil]
private def m2v2Fn_84__b0 : List UInt8 := [0x4f, 0x6b, 0x65, 0x7c, 0x76, 0x82, 0x77, 0x63, 0x00, 0x7c, 0x65, 0x82, 0x02, 0x80, 0x01, 0xa0, 0x63, 0x82, 0x56, 0x8e, 0x55, 0x8d, 0x7f, 0x67, 0x82, 0x63, 0x6b, 0x67, 0x75, 0x68, 0x68, 0x82, 0x91, 0x66, 0x75, 0x67, 0x75, 0x68, 0x8c, 0x76, 0x91, 0x66]
theorem m2v2Fn_84__sz_c0 : m2v2Fn_84__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c0 : m2v2Fn_84__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c0 : (m2v2Fn_84__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b0 := by decide
def m2v2Fn_84__c1 : Array Opcode := #[.opDrop, .opOver, .op1Add, .opRot, .opRot, .push .op0 ByteArray.empty, .opBegin, .opSwap, .push (.direct 1) (ByteArray.mk #[0x24]), .opSplit, .opSize, .opIf, .opDup, .opSmallInt 4, .opSplit, .opDrop, .opRot, .opSmallInt 4, .opSplit, .opSwap, .opDup, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .opSmallInt 3, .opRoll, .opXor, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .push .op0 ByteArray.empty, .opGreaterThan, .opVerify, .push .op0 ByteArray.empty, .opSwap, .opDup, .opSmallInt 16, .opRShiftNum]
private def m2v2Fn_84__b1 : List UInt8 := [0x75, 0x78, 0x8b, 0x7b, 0x7b, 0x00, 0x65, 0x7c, 0x01, 0x24, 0x7f, 0x82, 0x63, 0x76, 0x54, 0x7f, 0x75, 0x7b, 0x54, 0x7f, 0x7c, 0x76, 0x01, 0x00, 0x7e, 0x81, 0x7c, 0x53, 0x7a, 0x86, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x00, 0xa0, 0x69, 0x00, 0x7c, 0x76, 0x60, 0x8e]
theorem m2v2Fn_84__sz_c1 : m2v2Fn_84__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c1 : m2v2Fn_84__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c1 : (m2v2Fn_84__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b1 := by decide
def m2v2Fn_84__c2 : Array Opcode := #[.opIf, .opSmallInt 16, .opRShiftNum, .opSwap, .opSmallInt 16, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 8, .opRShiftNum, .opIf, .opSmallInt 8, .opRShiftNum, .opSwap, .opSmallInt 8, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 4, .opRShiftNum, .opIf, .opSmallInt 4, .opRShiftNum, .opSwap, .opSmallInt 4, .opAdd, .opSwap, .opEndIf, .opDup, .opSmallInt 2, .opRShiftNum, .opIf, .opSmallInt 2, .opRShiftNum, .opSwap, .opSmallInt 2, .opAdd, .opSwap]
private def m2v2Fn_84__b2 : List UInt8 := [0x63, 0x60, 0x8e, 0x7c, 0x60, 0x93, 0x7c, 0x68, 0x76, 0x58, 0x8e, 0x63, 0x58, 0x8e, 0x7c, 0x58, 0x93, 0x7c, 0x68, 0x76, 0x54, 0x8e, 0x63, 0x54, 0x8e, 0x7c, 0x54, 0x93, 0x7c, 0x68, 0x76, 0x52, 0x8e, 0x63, 0x52, 0x8e, 0x7c, 0x52, 0x93, 0x7c]
theorem m2v2Fn_84__sz_c2 : m2v2Fn_84__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c2 : m2v2Fn_84__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c2 : (m2v2Fn_84__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b2 := by decide
def m2v2Fn_84__c3 : Array Opcode := #[.opEndIf, .opDup, .opSmallInt 1, .opRShiftNum, .opIf, .opSwap, .op1Add, .opSwap, .opEndIf, .opDrop, .opElse, .opSwap, .opSmallInt 4, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 4, .opPick, .opEndIf, .push .op0 ByteArray.empty, .opRot, .opSmallInt 5, .opRoll, .opBegin, .opSize, .opSmallInt 4, .opPick, .opSmallInt 5, .opLShiftNum, .opLessThan, .opIf, .opFromAltStack, .opSize, .opSmallInt 1, .opGreaterThan, .opIf, .opCat, .push .op0 ByteArray.empty]
private def m2v2Fn_84__b3 : List UInt8 := [0x68, 0x76, 0x51, 0x8e, 0x63, 0x7c, 0x8b, 0x7c, 0x68, 0x75, 0x67, 0x7c, 0x54, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x54, 0x79, 0x68, 0x00, 0x7b, 0x55, 0x7a, 0x65, 0x82, 0x54, 0x79, 0x55, 0x8d, 0x9f, 0x63, 0x6c, 0x82, 0x51, 0xa0, 0x63, 0x7e, 0x00]
theorem m2v2Fn_84__sz_c3 : m2v2Fn_84__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c3 : m2v2Fn_84__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c3 : (m2v2Fn_84__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b3 := by decide
def m2v2Fn_84__c4 : Array Opcode := #[.opElse, .opToAltStack, .opSmallInt 1, .opEndIf, .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opSmallInt 4, .opRoll, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opGreaterThan, .opIf, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 8, .opPick, .opMin, .opSmallInt 4, .opPick, .opSub, .opDup, .opIf, .opDup, .opSmallInt 5, .opRoll, .opAdd, .opSwap, .opDup, .opSmallInt 5, .opPick, .opSwap, .opRShiftNum, .opSwap, .opSmallInt 1, .opSwap]
private def m2v2Fn_84__b4 : List UInt8 := [0x67, 0x6b, 0x51, 0x68, 0x67, 0x51, 0x68, 0x66, 0x54, 0x7a, 0x54, 0x79, 0x54, 0x79, 0xa0, 0x63, 0x65, 0x54, 0x79, 0x58, 0x79, 0xa3, 0x54, 0x79, 0x94, 0x76, 0x63, 0x76, 0x55, 0x7a, 0x93, 0x7c, 0x76, 0x55, 0x79, 0x7c, 0x8e, 0x7c, 0x51, 0x7c]
theorem m2v2Fn_84__sz_c4 : m2v2Fn_84__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c4 : m2v2Fn_84__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c4 : (m2v2Fn_84__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b4 := by decide
def m2v2Fn_84__c5 : Array Opcode := #[.opLShiftNum, .opDup, .opSmallInt 6, .opRoll, .opSwap, .opMod, .opAdd, .opSmallInt 3, .opRoll, .opSwap, .opSmallInt 4, .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 3, .opRoll, .opRot, .opSmallInt 3, .opPick, .opSmallInt 2, .opMod, .opIf, .opSwap, .opEndIf, .opCat, .opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opRot, .opOver, .op1Sub, .opNot, .opUntil, .opSwap, .opDrop, .opSwap, .opElse, .opDrop]
private def m2v2Fn_84__b5 : List UInt8 := [0x8d, 0x76, 0x56, 0x7a, 0x7c, 0x97, 0x93, 0x53, 0x7a, 0x7c, 0x54, 0x7a, 0x65, 0x01, 0x20, 0x7f, 0x53, 0x7a, 0x7b, 0x53, 0x79, 0x52, 0x97, 0x63, 0x7c, 0x68, 0x7e, 0xa8, 0x7b, 0x51, 0x8e, 0x7b, 0x78, 0x8c, 0x91, 0x66, 0x7c, 0x75, 0x7c, 0x67, 0x75]
theorem m2v2Fn_84__sz_c5 : m2v2Fn_84__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c5 : m2v2Fn_84__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c5 : (m2v2Fn_84__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b5 := by decide
def m2v2Fn_84__c6 : Array Opcode := #[.opEndIf, .opSmallInt 3, .opPick, .opSmallInt 8, .opPick, .opNumEqual, .opIf, .opSmallInt 7, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opSwap, .opCat, .opSha256, .opRot, .opSmallInt 1, .opRShiftNum, .opSmallInt 3, .opRoll, .op1Add, .opSwap, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opEndIf, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opNumEqual, .opUntil, .opEndIf, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop]
private def m2v2Fn_84__b6 : List UInt8 := [0x68, 0x53, 0x79, 0x58, 0x79, 0x9c, 0x63, 0x57, 0x7a, 0x75, 0x57, 0x7a, 0x7c, 0x7e, 0xa8, 0x7b, 0x51, 0x8e, 0x53, 0x7a, 0x8b, 0x7c, 0x53, 0x7a, 0x53, 0x7a, 0x68, 0x54, 0x79, 0x54, 0x79, 0x9c, 0x66, 0x68, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75]
theorem m2v2Fn_84__sz_c6 : m2v2Fn_84__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c6 : m2v2Fn_84__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c6 : (m2v2Fn_84__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b6 := by decide
def m2v2Fn_84__c7 : Array Opcode := #[.opSmallInt 3, .opPick, .opSize, .opNip, .opIf, .opRot, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .push .op0 ByteArray.empty, .opElse, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .op1Add, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opSmallInt 1, .opEndIf, .opUntil, .opSwap, .opSize, .opNip, .opNot, .opVerify, .opFromAltStack, .op1Negate, .opNumEqualVerify, .opEqualVerify]
private def m2v2Fn_84__b7 : List UInt8 := [0x53, 0x79, 0x82, 0x77, 0x63, 0x7b, 0x54, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x00, 0x67, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x52, 0x7a, 0x8b, 0x53, 0x7a, 0x9d, 0x51, 0x68, 0x66, 0x7c, 0x82, 0x77, 0x91, 0x69, 0x6c, 0x4f, 0x9d, 0x88]
theorem m2v2Fn_84__sz_c7 : m2v2Fn_84__c7.size = 38 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__val_c7 : m2v2Fn_84__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_84__enc_c7 : (m2v2Fn_84__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_84__b7 := by decide
def m2v2Fn_84__t0_0 : Array Opcode := m2v2Fn_84__c0 ++ m2v2Fn_84__c1
theorem m2v2Fn_84__sz_t0_0 : m2v2Fn_84__t0_0.size = 80 := by simp [m2v2Fn_84__t0_0, m2v2Fn_84__sz_c0, m2v2Fn_84__sz_c1]
def m2v2Fn_84__t0_1 : Array Opcode := m2v2Fn_84__c2 ++ m2v2Fn_84__c3
theorem m2v2Fn_84__sz_t0_1 : m2v2Fn_84__t0_1.size = 80 := by simp [m2v2Fn_84__t0_1, m2v2Fn_84__sz_c2, m2v2Fn_84__sz_c3]
def m2v2Fn_84__t0_2 : Array Opcode := m2v2Fn_84__c4 ++ m2v2Fn_84__c5
theorem m2v2Fn_84__sz_t0_2 : m2v2Fn_84__t0_2.size = 80 := by simp [m2v2Fn_84__t0_2, m2v2Fn_84__sz_c4, m2v2Fn_84__sz_c5]
def m2v2Fn_84__t0_3 : Array Opcode := m2v2Fn_84__c6 ++ m2v2Fn_84__c7
theorem m2v2Fn_84__sz_t0_3 : m2v2Fn_84__t0_3.size = 78 := by simp [m2v2Fn_84__t0_3, m2v2Fn_84__sz_c6, m2v2Fn_84__sz_c7]
def m2v2Fn_84__t1_0 : Array Opcode := m2v2Fn_84__t0_0 ++ m2v2Fn_84__t0_1
theorem m2v2Fn_84__sz_t1_0 : m2v2Fn_84__t1_0.size = 160 := by simp [m2v2Fn_84__t1_0, m2v2Fn_84__sz_t0_0, m2v2Fn_84__sz_t0_1]
def m2v2Fn_84__t1_1 : Array Opcode := m2v2Fn_84__t0_2 ++ m2v2Fn_84__t0_3
theorem m2v2Fn_84__sz_t1_1 : m2v2Fn_84__t1_1.size = 158 := by simp [m2v2Fn_84__t1_1, m2v2Fn_84__sz_t0_2, m2v2Fn_84__sz_t0_3]
def m2v2FnOps_84 : Array Opcode := m2v2Fn_84__t1_0 ++ m2v2Fn_84__t1_1
theorem m2v2FnOps_84_size : m2v2FnOps_84.size = 318 := by simp [m2v2FnOps_84, m2v2Fn_84__sz_t1_0, m2v2Fn_84__sz_t1_1]
private theorem m2v2Fn_84__toList_eq : m2v2FnOps_84.toList = (m2v2Fn_84__c0.toList ++ m2v2Fn_84__c1.toList ++ m2v2Fn_84__c2.toList ++ m2v2Fn_84__c3.toList ++ m2v2Fn_84__c4.toList ++ m2v2Fn_84__c5.toList ++ m2v2Fn_84__c6.toList ++ m2v2Fn_84__c7.toList) := by
  simp only [m2v2FnOps_84, m2v2Fn_84__t1_1, m2v2Fn_84__t1_0, m2v2Fn_84__t0_3, m2v2Fn_84__t0_2, m2v2Fn_84__t0_1, m2v2Fn_84__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_84__body_eq : m2v2FnBody_84.data.toList = [m2v2Fn_84__b0, m2v2Fn_84__b1, m2v2Fn_84__b2, m2v2Fn_84__b3, m2v2Fn_84__b4, m2v2Fn_84__b5, m2v2Fn_84__b6, m2v2Fn_84__b7].flatten := by
  have h := p3EqChunkStreams_sound 525 [] [m2v2FnBody_84.data.toList] [] [m2v2Fn_84__b0, m2v2Fn_84__b1, m2v2Fn_84__b2, m2v2Fn_84__b3, m2v2Fn_84__b4, m2v2Fn_84__b5, m2v2Fn_84__b6, m2v2Fn_84__b7] (by decide)
  simpa using h
private theorem m2v2Fn_84__val_all : m2v2FnOps_84.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_84__c0.toList ++ m2v2Fn_84__c1.toList ++ m2v2Fn_84__c2.toList ++ m2v2Fn_84__c3.toList ++ m2v2Fn_84__c4.toList ++ m2v2Fn_84__c5.toList ++ m2v2Fn_84__c6.toList ++ m2v2Fn_84__c7.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_84__val_c0, m2v2_toList_all_of_array_all m2v2Fn_84__val_c1, m2v2_toList_all_of_array_all m2v2Fn_84__val_c2, m2v2_toList_all_of_array_all m2v2Fn_84__val_c3, m2v2_toList_all_of_array_all m2v2Fn_84__val_c4, m2v2_toList_all_of_array_all m2v2Fn_84__val_c5, m2v2_toList_all_of_array_all m2v2Fn_84__val_c6, m2v2_toList_all_of_array_all m2v2Fn_84__val_c7, Bool.and_self]
  rw [m2v2Fn_84__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_84__enc_all : (m2v2FnOps_84.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_84__b0, m2v2Fn_84__b1, m2v2Fn_84__b2, m2v2Fn_84__b3, m2v2Fn_84__b4, m2v2Fn_84__b5, m2v2Fn_84__b6, m2v2Fn_84__b7].flatten := by
  have he0 : ((m2v2Fn_84__c0.toList ++ m2v2Fn_84__c1.toList ++ m2v2Fn_84__c2.toList ++ m2v2Fn_84__c3.toList ++ m2v2Fn_84__c4.toList ++ m2v2Fn_84__c5.toList ++ m2v2Fn_84__c6.toList ++ m2v2Fn_84__c7.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_84__b0 ++ m2v2Fn_84__b1 ++ m2v2Fn_84__b2 ++ m2v2Fn_84__b3 ++ m2v2Fn_84__b4 ++ m2v2Fn_84__b5 ++ m2v2Fn_84__b6 ++ m2v2Fn_84__b7) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_84__enc_c0, m2v2Fn_84__enc_c1, m2v2Fn_84__enc_c2, m2v2Fn_84__enc_c3, m2v2Fn_84__enc_c4, m2v2Fn_84__enc_c5, m2v2Fn_84__enc_c6, m2v2Fn_84__enc_c7]
  rw [m2v2Fn_84__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_84 : decodeBytecode m2v2FnBody_84 = some m2v2FnOps_84 := by
  have hval : m2v2FnOps_84.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_84__val_all
  have henc : m2v2FnBody_84.data.toList = (m2v2FnOps_84.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_84__body_eq, m2v2Fn_84__enc_all]
  exact decode_of_list_eq m2v2FnBody_84 m2v2FnOps_84 henc hval
def m2v2FnOps_85 : Array Opcode := #[.opSmallInt 2, .opPick, .opSize, .opNip, .opSmallInt 2, .opPick, .opNumEqualVerify, .opDup, .opRot, .opLessThanOrEqual, .opVerify, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2FnBody_85 : decodeBytecode m2v2FnBody_85 = some m2v2FnOps_85 :=
  m2v2_decode_direct_small m2v2FnBody_85 m2v2FnOps_85 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2FnOps_85_size : m2v2FnOps_85.size = 13 := rfl
def m2v2Fn_86__c0 : Array Opcode := #[.opSmallInt 1, .opToAltStack, .opToAltStack, .op1Negate, .opSmallInt 1, .opBegin, .opFromAltStack, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opFromAltStack, .opDup, .opAdd, .opToAltStack, .opToAltStack, .opSmallInt 4, .opInvoke, .op1Negate, .opToAltStack, .opBegin, .opOver, .push .op0 ByteArray.empty, .opLessThan, .opIf, .opSmallInt 1, .opElse, .opSwap, .opToAltStack, .push .op0 ByteArray.empty, .opEndIf, .opUntil, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opIf, .opDrop]
private def m2v2Fn_86__b0 : List UInt8 := [0x51, 0x6b, 0x6b, 0x4f, 0x51, 0x65, 0x6c, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6c, 0x76, 0x93, 0x6b, 0x6b, 0x54, 0x8a, 0x4f, 0x6b, 0x65, 0x78, 0x00, 0x9f, 0x63, 0x51, 0x67, 0x7c, 0x6b, 0x00, 0x68, 0x66, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x63, 0x75]
theorem m2v2Fn_86__sz_c0 : m2v2Fn_86__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_86__val_c0 : m2v2Fn_86__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_86__enc_c0 : (m2v2Fn_86__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_86__b0 := by decide
def m2v2Fn_86__c1 : Array Opcode := #[.opSmallInt 1, .opElse, .opDup, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .opSmallInt 2, .opInvoke, .opAdd, .opOver, .opSub, .opRot, .opRot, .opSwap, .push .op0 ByteArray.empty, .opEndIf, .opUntil, .opDrop, .opFromAltStack, .opDup, .opSize, .opNip, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opRoll, .opDrop]
private def m2v2Fn_86__b1 : List UInt8 := [0x51, 0x67, 0x76, 0x52, 0x79, 0x00, 0x8a, 0x7c, 0x52, 0x8a, 0x93, 0x78, 0x94, 0x7b, 0x7b, 0x7c, 0x00, 0x68, 0x66, 0x75, 0x6c, 0x76, 0x82, 0x77, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6c, 0x7a, 0x75]
theorem m2v2Fn_86__sz_c1 : m2v2Fn_86__c1.size = 33 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_86__val_c1 : m2v2Fn_86__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_86__enc_c1 : (m2v2Fn_86__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_86__b1 := by decide
def m2v2FnOps_86 : Array Opcode := m2v2Fn_86__c0 ++ m2v2Fn_86__c1
theorem m2v2FnOps_86_size : m2v2FnOps_86.size = 73 := by simp [m2v2FnOps_86, m2v2Fn_86__sz_c0, m2v2Fn_86__sz_c1]
private theorem m2v2Fn_86__toList_eq : m2v2FnOps_86.toList = (m2v2Fn_86__c0.toList ++ m2v2Fn_86__c1.toList) := by
  simp only [m2v2FnOps_86, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_86__body_eq : m2v2FnBody_86.data.toList = [m2v2Fn_86__b0, m2v2Fn_86__b1].flatten := by
  have h := p3EqChunkStreams_sound 274 [] [m2v2FnBody_86.data.toList] [] [m2v2Fn_86__b0, m2v2Fn_86__b1] (by decide)
  simpa using h
private theorem m2v2Fn_86__val_all : m2v2FnOps_86.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_86__c0.toList ++ m2v2Fn_86__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_86__val_c0, m2v2_toList_all_of_array_all m2v2Fn_86__val_c1, Bool.and_self]
  rw [m2v2Fn_86__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_86__enc_all : (m2v2FnOps_86.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_86__b0, m2v2Fn_86__b1].flatten := by
  have he0 : ((m2v2Fn_86__c0.toList ++ m2v2Fn_86__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_86__b0 ++ m2v2Fn_86__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_86__enc_c0, m2v2Fn_86__enc_c1]
  rw [m2v2Fn_86__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_86 : decodeBytecode m2v2FnBody_86 = some m2v2FnOps_86 := by
  have hval : m2v2FnOps_86.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_86__val_all
  have henc : m2v2FnBody_86.data.toList = (m2v2FnOps_86.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_86__body_eq, m2v2Fn_86__enc_all]
  exact decode_of_list_eq m2v2FnBody_86 m2v2FnOps_86 henc hval
def m2v2Fn_87__c0 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSwap, .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 4, .opRoll, .opSize, .push (.direct 1) (ByteArray.mk #[0x33]), .opSub, .opSplit, .opSwap, .opToAltStack, .opBin2Num, .opDup, .opRot, .opAdd, .opSwap, .opFromAltStack, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x33]), .opSub, .opSplit, .opSwap, .opToAltStack, .opBin2Num, .opDup, .opSmallInt 3, .opRoll, .opAdd, .opRot, .opRot]
private def m2v2Fn_87__b0 : List UInt8 := [0x54, 0x7a, 0x7c, 0x7f, 0x6b, 0x7c, 0x01, 0x16, 0x8a, 0x57, 0x8a, 0x55, 0x7a, 0x54, 0x7a, 0x82, 0x01, 0x33, 0x94, 0x7f, 0x7c, 0x6b, 0x81, 0x76, 0x7b, 0x93, 0x7c, 0x6c, 0x65, 0x82, 0x01, 0x33, 0x94, 0x7f, 0x7c, 0x6b, 0x81, 0x76, 0x53, 0x7a, 0x93, 0x7b, 0x7b]
theorem m2v2Fn_87__sz_c0 : m2v2Fn_87__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_87__val_c0 : m2v2Fn_87__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_87__enc_c0 : (m2v2Fn_87__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_87__b0 := by decide
def m2v2Fn_87__c1 : Array Opcode := #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opFromAltStack, .opFromAltStack, .opRot, .opRot, .opSwap]
private def m2v2Fn_87__b1 : List UInt8 := [0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6b, 0x01, 0x29, 0x8a, 0x93, 0x6c, 0x6c, 0x7b, 0x7b, 0x7c]
theorem m2v2Fn_87__sz_c1 : m2v2Fn_87__c1.size = 26 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_87__val_c1 : m2v2Fn_87__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_87__enc_c1 : (m2v2Fn_87__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_87__b1 := by decide
def m2v2FnOps_87 : Array Opcode := m2v2Fn_87__c0 ++ m2v2Fn_87__c1
theorem m2v2FnOps_87_size : m2v2FnOps_87.size = 66 := by simp [m2v2FnOps_87, m2v2Fn_87__sz_c0, m2v2Fn_87__sz_c1]
private theorem m2v2Fn_87__toList_eq : m2v2FnOps_87.toList = (m2v2Fn_87__c0.toList ++ m2v2Fn_87__c1.toList) := by
  simp only [m2v2FnOps_87, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_87__body_eq : m2v2FnBody_87.data.toList = [m2v2Fn_87__b0, m2v2Fn_87__b1].flatten := by
  have h := p3EqChunkStreams_sound 271 [] [m2v2FnBody_87.data.toList] [] [m2v2Fn_87__b0, m2v2Fn_87__b1] (by decide)
  simpa using h
private theorem m2v2Fn_87__val_all : m2v2FnOps_87.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_87__c0.toList ++ m2v2Fn_87__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_87__val_c0, m2v2_toList_all_of_array_all m2v2Fn_87__val_c1, Bool.and_self]
  rw [m2v2Fn_87__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_87__enc_all : (m2v2FnOps_87.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_87__b0, m2v2Fn_87__b1].flatten := by
  have he0 : ((m2v2Fn_87__c0.toList ++ m2v2Fn_87__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_87__b0 ++ m2v2Fn_87__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_87__enc_c0, m2v2Fn_87__enc_c1]
  rw [m2v2Fn_87__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_87 : decodeBytecode m2v2FnBody_87 = some m2v2FnOps_87 := by
  have hval : m2v2FnOps_87.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_87__val_all
  have henc : m2v2FnBody_87.data.toList = (m2v2FnOps_87.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_87__body_eq, m2v2Fn_87__enc_all]
  exact decode_of_list_eq m2v2FnBody_87 m2v2FnOps_87 henc hval
def m2v2Fn_88__c0 : Array Opcode := #[.opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .opSmallInt 8, .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0xb6]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0xb6]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0xb6]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0xb6]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0xb6]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0xb6]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 8, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 8, .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x99])]
private def m2v2Fn_88__b0 : List UInt8 := [0x54, 0x79, 0x00, 0x58, 0x8a, 0x55, 0x79, 0x01, 0x48, 0x01, 0xb6, 0x8a, 0x01, 0x60, 0x01, 0xb6, 0x8a, 0x01, 0x78, 0x01, 0xb6, 0x8a, 0x02, 0x90, 0x00, 0x01, 0xb6, 0x8a, 0x02, 0xa8, 0x00, 0x01, 0xb6, 0x8a, 0x02, 0xc0, 0x00, 0x01, 0xb6, 0x8a, 0x01, 0x18, 0x58, 0x8a, 0x56, 0x79, 0x01, 0x30, 0x58, 0x8a, 0x51, 0x79, 0x01, 0x99, 0x8a, 0x51, 0x79, 0x01, 0x99]
theorem m2v2Fn_88__sz_c0 : m2v2Fn_88__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c0 : m2v2Fn_88__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c0 : (m2v2Fn_88__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b0 := by decide
def m2v2Fn_88__c1 : Array Opcode := #[.opInvoke, .opSmallInt 1, .opPick, .opSmallInt 1, .opPick, .opSmallInt 3, .opInvoke, .opSmallInt 4, .opRoll, .opRot, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 18) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]), .opSmallInt 3, .opInvoke, .opSwap, .opSwap, .opAdd, .opSwap, .opRot, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 35) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01]), .opSmallInt 3, .opInvoke, .opSwap, .opSwap, .opAdd, .opSmallInt 1, .opInvoke, .opSwap, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSmallInt 8, .opInvoke]
private def m2v2Fn_88__b1 : List UInt8 := [0x8a, 0x51, 0x79, 0x51, 0x79, 0x53, 0x8a, 0x54, 0x7a, 0x7b, 0x00, 0x8a, 0x12, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x53, 0x8a, 0x7c, 0x7c, 0x93, 0x7c, 0x7b, 0x00, 0x8a, 0x23, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x53, 0x8a, 0x7c, 0x7c, 0x93, 0x51, 0x8a, 0x7c, 0x7c, 0x00, 0x8a, 0x6b, 0x54, 0x79, 0x02, 0x80, 0x01, 0x58, 0x8a]
theorem m2v2Fn_88__sz_c1 : m2v2Fn_88__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c1 : m2v2Fn_88__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c1 : (m2v2Fn_88__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b1 := by decide
def m2v2Fn_88__c2 : Array Opcode := #[.opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .opSmallInt 8, .opInvoke, .opSwap, .opSwap, .opOver, .opSmallInt 2, .opInvoke, .op1Add, .opSwap, .opSub, .push (.direct 1) (ByteArray.mk #[0xb0]), .opInvoke, .opToAltStack, .opRot, .opSmallInt 4, .opInvoke, .opRot, .opSmallInt 4, .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x14]), .opBegin, .opRot]
private def m2v2Fn_88__b2 : List UInt8 := [0x55, 0x79, 0x02, 0x98, 0x01, 0x58, 0x8a, 0x7c, 0x7c, 0x78, 0x52, 0x8a, 0x8b, 0x7c, 0x94, 0x01, 0xb0, 0x8a, 0x6b, 0x7b, 0x54, 0x8a, 0x7b, 0x54, 0x8a, 0x54, 0x7a, 0x02, 0xd8, 0x00, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x01, 0x2b, 0x8a, 0x6d, 0x6d, 0x6d, 0x6d, 0x00, 0x01, 0x14, 0x65, 0x7b]
theorem m2v2Fn_88__sz_c2 : m2v2Fn_88__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c2 : m2v2Fn_88__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c2 : (m2v2Fn_88__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b2 := by decide
def m2v2Fn_88__c3 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x19]), .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x14]), .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]
private def m2v2Fn_88__b3 : List UInt8 := [0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x00, 0x01, 0x19, 0x65, 0x7b, 0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x00, 0x01, 0x14, 0x65, 0x7b, 0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75]
theorem m2v2Fn_88__sz_c3 : m2v2Fn_88__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c3 : m2v2Fn_88__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c3 : (m2v2Fn_88__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b3 := by decide
def m2v2Fn_88__c4 : Array Opcode := #[.opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 7, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 8, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x19]), .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap]
private def m2v2Fn_88__b4 : List UInt8 := [0x6b, 0x00, 0x57, 0x65, 0x7b, 0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x00, 0x58, 0x65, 0x7b, 0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x00, 0x01, 0x19, 0x65, 0x7b, 0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c]
theorem m2v2Fn_88__sz_c4 : m2v2Fn_88__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c4 : m2v2Fn_88__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c4 : (m2v2Fn_88__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b4 := by decide
def m2v2Fn_88__c5 : Array Opcode := #[.op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 15, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opCat, .opSmallInt 7, .opPick, .opCat]
private def m2v2Fn_88__b5 : List UInt8 := [0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x00, 0x5f, 0x65, 0x7b, 0x01, 0x33, 0x80, 0x7b, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x56, 0x79, 0x56, 0x79, 0x58, 0x79, 0x58, 0x79, 0x7e, 0x57, 0x79, 0x7e]
theorem m2v2Fn_88__sz_c5 : m2v2Fn_88__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c5 : m2v2Fn_88__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c5 : (m2v2Fn_88__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b5 := by decide
def m2v2Fn_88__c6 : Array Opcode := #[.push .op0 ByteArray.empty, .opPick, .opSmallInt 7, .opPick, .opCat, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opCat, .opSmallInt 7, .opPick, .opCat, .opSmallInt 6, .opPick, .opSmallInt 6, .opRoll, .opCat, .opSmallInt 7, .opPick, .opSmallInt 1, .opPick, .opCat, .opSmallInt 3, .opPick, .opSmallInt 9, .opRoll, .opCat, .opSmallInt 8, .opRoll, .opCat, .opSmallInt 9, .opRoll, .opDrop, .opSmallInt 8, .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap]
private def m2v2Fn_88__b6 : List UInt8 := [0x00, 0x79, 0x57, 0x79, 0x7e, 0x58, 0x7a, 0x58, 0x7a, 0x7e, 0x57, 0x79, 0x7e, 0x56, 0x79, 0x56, 0x7a, 0x7e, 0x57, 0x79, 0x51, 0x79, 0x7e, 0x53, 0x79, 0x59, 0x7a, 0x7e, 0x58, 0x7a, 0x7e, 0x59, 0x7a, 0x75, 0x58, 0x7a, 0x75, 0x01, 0x33, 0x7f, 0x7c]
theorem m2v2Fn_88__sz_c6 : m2v2Fn_88__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c6 : m2v2Fn_88__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c6 : (m2v2Fn_88__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b6 := by decide
def m2v2Fn_88__c7 : Array Opcode := #[.opBin2Num, .push .op0 ByteArray.empty, .opPick, .opDup, .opAdd, .opSwap, .opRot, .opRot, .opRot, .opSmallInt 13, .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xcb, 0x01]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 10, .opPick, .opDup, .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0xaa]), .opInvoke, .opSwap, .opSwap]
private def m2v2Fn_88__b7 : List UInt8 := [0x81, 0x00, 0x79, 0x76, 0x93, 0x7c, 0x7b, 0x7b, 0x7b, 0x5d, 0x7a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xcb, 0x01, 0x01, 0x33, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x5a, 0x79, 0x76, 0x00, 0x8a, 0x7b, 0x51, 0x8a, 0x5b, 0x79, 0x5a, 0x01, 0xaa, 0x8a, 0x7c, 0x7c]
theorem m2v2Fn_88__sz_c7 : m2v2Fn_88__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c7 : m2v2Fn_88__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c7 : (m2v2Fn_88__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b7 := by decide
def m2v2Fn_88__c8 : Array Opcode := #[.opAdd, .opSmallInt 1, .opInvoke, .opSwap, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 11, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSwap, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .opSplit, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSplit, .opFromAltStack, .opCat, .opRot, .opFromAltStack, .opCat]
private def m2v2Fn_88__b8 : List UInt8 := [0x93, 0x51, 0x8a, 0x7c, 0x5a, 0x79, 0x00, 0x8a, 0x5b, 0x7a, 0x01, 0x20, 0x7f, 0x77, 0x01, 0x30, 0x7f, 0x7c, 0x6b, 0x02, 0x20, 0x01, 0x7f, 0x7c, 0x6b, 0x01, 0x18, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x7c, 0x6b, 0x01, 0x18, 0x7f, 0x77, 0x02, 0xd0, 0x02, 0x7f, 0x02, 0xf0, 0x00, 0x7f, 0x6c, 0x7e, 0x7b, 0x6c, 0x7e]
theorem m2v2Fn_88__sz_c8 : m2v2Fn_88__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c8 : m2v2Fn_88__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c8 : (m2v2Fn_88__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b8 := by decide
def m2v2Fn_88__c9 : Array Opcode := #[.opRot, .opFromAltStack, .opCat, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0xbb]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opRoll]
private def m2v2Fn_88__b9 : List UInt8 := [0x7b, 0x6c, 0x7e, 0x00, 0x00, 0x00, 0x54, 0x7a, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x60, 0x01, 0xbb, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xff, 0x00, 0x01, 0x33, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x59, 0x79, 0x01, 0x13, 0x79, 0x00, 0x8a, 0x7b, 0x51, 0x8a, 0x5a, 0x7a]
theorem m2v2Fn_88__sz_c9 : m2v2Fn_88__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c9 : m2v2Fn_88__c9.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c9 : (m2v2Fn_88__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b9 := by decide
def m2v2Fn_88__c10 : Array Opcode := #[.opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0xaa]), .opInvoke, .opSmallInt 7, .opRoll, .opRot, .opAdd, .opSwap, .opAdd, .opSmallInt 1, .opInvoke, .opSwap, .opSmallInt 16, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 4, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0xbf]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xb0]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x13]), .push (.direct 1) (ByteArray.mk #[0xc0]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke]
private def m2v2Fn_88__b10 : List UInt8 := [0x51, 0x01, 0xaa, 0x8a, 0x57, 0x7a, 0x7b, 0x93, 0x7c, 0x93, 0x51, 0x8a, 0x7c, 0x60, 0x79, 0x00, 0x8a, 0x53, 0x7a, 0x54, 0x8a, 0x76, 0x01, 0x99, 0x8a, 0x00, 0x8a, 0x51, 0x79, 0x01, 0xbf, 0x8a, 0x01, 0xb0, 0x8a, 0x6c, 0x6c, 0x6c, 0x00, 0x01, 0x13, 0x01, 0xc0, 0x8a, 0x00, 0x8a]
theorem m2v2Fn_88__sz_c10 : m2v2Fn_88__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c10 : m2v2Fn_88__c10.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c10 : (m2v2Fn_88__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b10 := by decide
def m2v2Fn_88__c11 : Array Opcode := #[.opAdd, .opRot, .push (.direct 1) (ByteArray.mk #[0xae]), .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0xbb]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .push (.direct 1) (ByteArray.mk #[0xa4]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0xb4]), .opInvoke, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0xac]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit]
private def m2v2Fn_88__b11 : List UInt8 := [0x93, 0x7b, 0x01, 0xae, 0x8a, 0x56, 0x7a, 0x01, 0x18, 0x7f, 0x01, 0x48, 0x7f, 0x5f, 0x01, 0xbb, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xff, 0x00, 0x01, 0x33, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x58, 0x79, 0x01, 0x12, 0x01, 0xa4, 0x8a, 0x53, 0x01, 0xb4, 0x8a, 0x5f, 0x01, 0xac, 0x8a, 0x01, 0x78, 0x7f]
theorem m2v2Fn_88__sz_c11 : m2v2Fn_88__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c11 : m2v2Fn_88__c11.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c11 : (m2v2Fn_88__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b11 := by decide
def m2v2Fn_88__c12 : Array Opcode := #[.opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0xbb]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .push (.direct 1) (ByteArray.mk #[0xa4]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0xb4]), .opInvoke, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0xac]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0xbb]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke]
private def m2v2Fn_88__b12 : List UInt8 := [0x5d, 0x01, 0xbb, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xff, 0x00, 0x01, 0x33, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x58, 0x79, 0x01, 0x11, 0x01, 0xa4, 0x8a, 0x55, 0x01, 0xb4, 0x8a, 0x5e, 0x01, 0xac, 0x8a, 0x02, 0xa8, 0x00, 0x7f, 0x5c, 0x01, 0xbb, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xff, 0x00, 0x01, 0x33, 0x8a]
theorem m2v2Fn_88__sz_c12 : m2v2Fn_88__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c12 : m2v2Fn_88__c12.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c12 : (m2v2Fn_88__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b12 := by decide
def m2v2Fn_88__c13 : Array Opcode := #[.opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 8, .opPick, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0xa4]), .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0xb4]), .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0xac]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSplit, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0xbb]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 8, .opPick, .opSmallInt 15]
private def m2v2Fn_88__b13 : List UInt8 := [0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x58, 0x79, 0x60, 0x01, 0xa4, 0x8a, 0x57, 0x01, 0xb4, 0x8a, 0x5d, 0x01, 0xac, 0x8a, 0x02, 0xd8, 0x00, 0x7f, 0x5c, 0x01, 0xbb, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xff, 0x00, 0x01, 0x33, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x58, 0x79, 0x5f]
theorem m2v2Fn_88__sz_c13 : m2v2Fn_88__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c13 : m2v2Fn_88__c13.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c13 : (m2v2Fn_88__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b13 := by decide
def m2v2Fn_88__c14 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xa4]), .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0xaa]), .opInvoke, .opSmallInt 10, .opRoll, .opRot, .opAdd, .opSwap, .opAdd, .opSmallInt 1, .opInvoke, .opSwap, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0xac]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0xbb]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opRot, .opDrop, .opSmallInt 8, .opPick, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0xa4])]
private def m2v2Fn_88__b14 : List UInt8 := [0x01, 0xa4, 0x8a, 0x59, 0x01, 0xaa, 0x8a, 0x5a, 0x7a, 0x7b, 0x93, 0x7c, 0x93, 0x51, 0x8a, 0x7c, 0x5c, 0x01, 0xac, 0x8a, 0x02, 0x08, 0x01, 0x7f, 0x5b, 0x01, 0xbb, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x02, 0xff, 0x00, 0x01, 0x33, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7b, 0x75, 0x58, 0x79, 0x5e, 0x01, 0xa4]
theorem m2v2Fn_88__sz_c14 : m2v2Fn_88__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c14 : m2v2Fn_88__c14.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c14 : (m2v2Fn_88__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b14 := by decide
def m2v2Fn_88__c15 : Array Opcode := #[.opInvoke, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0xb4]), .opInvoke, .opSmallInt 11, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 4, .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0xbe]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xae]), .opInvoke, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSmallInt 5, .opRoll, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSwap, .opSwap, .opAdd, .opSmallInt 6]
private def m2v2Fn_88__b15 : List UInt8 := [0x8a, 0x5b, 0x01, 0xb4, 0x8a, 0x5b, 0x79, 0x00, 0x8a, 0x53, 0x7a, 0x54, 0x8a, 0x76, 0x01, 0x99, 0x8a, 0x00, 0x8a, 0x5b, 0x79, 0x5b, 0x79, 0x00, 0x8a, 0x7c, 0x01, 0xbe, 0x8a, 0x01, 0xae, 0x8a, 0x6c, 0x53, 0x8a, 0x55, 0x7a, 0x6c, 0x53, 0x8a, 0x7c, 0x7c, 0x93, 0x56]
theorem m2v2Fn_88__sz_c15 : m2v2Fn_88__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c15 : m2v2Fn_88__c15.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c15 : (m2v2Fn_88__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b15 := by decide
def m2v2Fn_88__c16 : Array Opcode := #[.opRoll, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSwap, .opSwap, .opAdd, .opSmallInt 6, .opRoll, .opFromAltStack, .opSmallInt 3, .opInvoke, .opSwap, .opSwap, .opAdd, .opSmallInt 1, .opInvoke, .opFromAltStack, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .opDrop, .opFromAltStack]
private def m2v2Fn_88__b16 : List UInt8 := [0x7a, 0x6c, 0x53, 0x8a, 0x7c, 0x7c, 0x93, 0x56, 0x7a, 0x6c, 0x53, 0x8a, 0x7c, 0x7c, 0x93, 0x51, 0x8a, 0x6c, 0x00, 0x8a, 0x55, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x75, 0x6c]
theorem m2v2Fn_88__sz_c16 : m2v2Fn_88__c16.size = 28 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__val_c16 : m2v2Fn_88__c16.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_88__enc_c16 : (m2v2Fn_88__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_88__b16 := by decide
def m2v2Fn_88__t0_0 : Array Opcode := m2v2Fn_88__c0 ++ m2v2Fn_88__c1
theorem m2v2Fn_88__sz_t0_0 : m2v2Fn_88__t0_0.size = 80 := by simp [m2v2Fn_88__t0_0, m2v2Fn_88__sz_c0, m2v2Fn_88__sz_c1]
def m2v2Fn_88__t0_1 : Array Opcode := m2v2Fn_88__c2 ++ m2v2Fn_88__c3
theorem m2v2Fn_88__sz_t0_1 : m2v2Fn_88__t0_1.size = 80 := by simp [m2v2Fn_88__t0_1, m2v2Fn_88__sz_c2, m2v2Fn_88__sz_c3]
def m2v2Fn_88__t0_2 : Array Opcode := m2v2Fn_88__c4 ++ m2v2Fn_88__c5
theorem m2v2Fn_88__sz_t0_2 : m2v2Fn_88__t0_2.size = 80 := by simp [m2v2Fn_88__t0_2, m2v2Fn_88__sz_c4, m2v2Fn_88__sz_c5]
def m2v2Fn_88__t0_3 : Array Opcode := m2v2Fn_88__c6 ++ m2v2Fn_88__c7
theorem m2v2Fn_88__sz_t0_3 : m2v2Fn_88__t0_3.size = 80 := by simp [m2v2Fn_88__t0_3, m2v2Fn_88__sz_c6, m2v2Fn_88__sz_c7]
def m2v2Fn_88__t0_4 : Array Opcode := m2v2Fn_88__c8 ++ m2v2Fn_88__c9
theorem m2v2Fn_88__sz_t0_4 : m2v2Fn_88__t0_4.size = 80 := by simp [m2v2Fn_88__t0_4, m2v2Fn_88__sz_c8, m2v2Fn_88__sz_c9]
def m2v2Fn_88__t0_5 : Array Opcode := m2v2Fn_88__c10 ++ m2v2Fn_88__c11
theorem m2v2Fn_88__sz_t0_5 : m2v2Fn_88__t0_5.size = 80 := by simp [m2v2Fn_88__t0_5, m2v2Fn_88__sz_c10, m2v2Fn_88__sz_c11]
def m2v2Fn_88__t0_6 : Array Opcode := m2v2Fn_88__c12 ++ m2v2Fn_88__c13
theorem m2v2Fn_88__sz_t0_6 : m2v2Fn_88__t0_6.size = 80 := by simp [m2v2Fn_88__t0_6, m2v2Fn_88__sz_c12, m2v2Fn_88__sz_c13]
def m2v2Fn_88__t0_7 : Array Opcode := m2v2Fn_88__c14 ++ m2v2Fn_88__c15
theorem m2v2Fn_88__sz_t0_7 : m2v2Fn_88__t0_7.size = 80 := by simp [m2v2Fn_88__t0_7, m2v2Fn_88__sz_c14, m2v2Fn_88__sz_c15]
def m2v2Fn_88__t1_0 : Array Opcode := m2v2Fn_88__t0_0 ++ m2v2Fn_88__t0_1
theorem m2v2Fn_88__sz_t1_0 : m2v2Fn_88__t1_0.size = 160 := by simp [m2v2Fn_88__t1_0, m2v2Fn_88__sz_t0_0, m2v2Fn_88__sz_t0_1]
def m2v2Fn_88__t1_1 : Array Opcode := m2v2Fn_88__t0_2 ++ m2v2Fn_88__t0_3
theorem m2v2Fn_88__sz_t1_1 : m2v2Fn_88__t1_1.size = 160 := by simp [m2v2Fn_88__t1_1, m2v2Fn_88__sz_t0_2, m2v2Fn_88__sz_t0_3]
def m2v2Fn_88__t1_2 : Array Opcode := m2v2Fn_88__t0_4 ++ m2v2Fn_88__t0_5
theorem m2v2Fn_88__sz_t1_2 : m2v2Fn_88__t1_2.size = 160 := by simp [m2v2Fn_88__t1_2, m2v2Fn_88__sz_t0_4, m2v2Fn_88__sz_t0_5]
def m2v2Fn_88__t1_3 : Array Opcode := m2v2Fn_88__t0_6 ++ m2v2Fn_88__t0_7
theorem m2v2Fn_88__sz_t1_3 : m2v2Fn_88__t1_3.size = 160 := by simp [m2v2Fn_88__t1_3, m2v2Fn_88__sz_t0_6, m2v2Fn_88__sz_t0_7]
def m2v2Fn_88__t2_0 : Array Opcode := m2v2Fn_88__t1_0 ++ m2v2Fn_88__t1_1
theorem m2v2Fn_88__sz_t2_0 : m2v2Fn_88__t2_0.size = 320 := by simp [m2v2Fn_88__t2_0, m2v2Fn_88__sz_t1_0, m2v2Fn_88__sz_t1_1]
def m2v2Fn_88__t2_1 : Array Opcode := m2v2Fn_88__t1_2 ++ m2v2Fn_88__t1_3
theorem m2v2Fn_88__sz_t2_1 : m2v2Fn_88__t2_1.size = 320 := by simp [m2v2Fn_88__t2_1, m2v2Fn_88__sz_t1_2, m2v2Fn_88__sz_t1_3]
def m2v2Fn_88__t3_0 : Array Opcode := m2v2Fn_88__t2_0 ++ m2v2Fn_88__t2_1
theorem m2v2Fn_88__sz_t3_0 : m2v2Fn_88__t3_0.size = 640 := by simp [m2v2Fn_88__t3_0, m2v2Fn_88__sz_t2_0, m2v2Fn_88__sz_t2_1]
def m2v2FnOps_88 : Array Opcode := m2v2Fn_88__t3_0 ++ m2v2Fn_88__c16
theorem m2v2FnOps_88_size : m2v2FnOps_88.size = 668 := by simp [m2v2FnOps_88, m2v2Fn_88__sz_t3_0, m2v2Fn_88__sz_c16]
private theorem m2v2Fn_88__toList_eq : m2v2FnOps_88.toList = (m2v2Fn_88__c0.toList ++ m2v2Fn_88__c1.toList ++ m2v2Fn_88__c2.toList ++ m2v2Fn_88__c3.toList ++ m2v2Fn_88__c4.toList ++ m2v2Fn_88__c5.toList ++ m2v2Fn_88__c6.toList ++ m2v2Fn_88__c7.toList ++ m2v2Fn_88__c8.toList ++ m2v2Fn_88__c9.toList ++ m2v2Fn_88__c10.toList ++ m2v2Fn_88__c11.toList ++ m2v2Fn_88__c12.toList ++ m2v2Fn_88__c13.toList ++ m2v2Fn_88__c14.toList ++ m2v2Fn_88__c15.toList ++ m2v2Fn_88__c16.toList) := by
  simp only [m2v2FnOps_88, m2v2Fn_88__t3_0, m2v2Fn_88__t2_1, m2v2Fn_88__t2_0, m2v2Fn_88__t1_3, m2v2Fn_88__t1_2, m2v2Fn_88__t1_1, m2v2Fn_88__t1_0, m2v2Fn_88__t0_7, m2v2Fn_88__t0_6, m2v2Fn_88__t0_5, m2v2Fn_88__t0_4, m2v2Fn_88__t0_3, m2v2Fn_88__t0_2, m2v2Fn_88__t0_1, m2v2Fn_88__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_88__body_eq : m2v2FnBody_88.data.toList = [m2v2Fn_88__b0, m2v2Fn_88__b1, m2v2Fn_88__b2, m2v2Fn_88__b3, m2v2Fn_88__b4, m2v2Fn_88__b5, m2v2Fn_88__b6, m2v2Fn_88__b7, m2v2Fn_88__b8, m2v2Fn_88__b9, m2v2Fn_88__b10, m2v2Fn_88__b11, m2v2Fn_88__b12, m2v2Fn_88__b13, m2v2Fn_88__b14, m2v2Fn_88__b15, m2v2Fn_88__b16].flatten := by
  have h := p3EqChunkStreams_sound 1046 [] [m2v2FnBody_88.data.toList] [] [m2v2Fn_88__b0, m2v2Fn_88__b1, m2v2Fn_88__b2, m2v2Fn_88__b3, m2v2Fn_88__b4, m2v2Fn_88__b5, m2v2Fn_88__b6, m2v2Fn_88__b7, m2v2Fn_88__b8, m2v2Fn_88__b9, m2v2Fn_88__b10, m2v2Fn_88__b11, m2v2Fn_88__b12, m2v2Fn_88__b13, m2v2Fn_88__b14, m2v2Fn_88__b15, m2v2Fn_88__b16] (by decide)
  simpa using h
private theorem m2v2Fn_88__val_all : m2v2FnOps_88.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_88__c0.toList ++ m2v2Fn_88__c1.toList ++ m2v2Fn_88__c2.toList ++ m2v2Fn_88__c3.toList ++ m2v2Fn_88__c4.toList ++ m2v2Fn_88__c5.toList ++ m2v2Fn_88__c6.toList ++ m2v2Fn_88__c7.toList ++ m2v2Fn_88__c8.toList ++ m2v2Fn_88__c9.toList ++ m2v2Fn_88__c10.toList ++ m2v2Fn_88__c11.toList ++ m2v2Fn_88__c12.toList ++ m2v2Fn_88__c13.toList ++ m2v2Fn_88__c14.toList ++ m2v2Fn_88__c15.toList ++ m2v2Fn_88__c16.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_88__val_c0, m2v2_toList_all_of_array_all m2v2Fn_88__val_c1, m2v2_toList_all_of_array_all m2v2Fn_88__val_c2, m2v2_toList_all_of_array_all m2v2Fn_88__val_c3, m2v2_toList_all_of_array_all m2v2Fn_88__val_c4, m2v2_toList_all_of_array_all m2v2Fn_88__val_c5, m2v2_toList_all_of_array_all m2v2Fn_88__val_c6, m2v2_toList_all_of_array_all m2v2Fn_88__val_c7, m2v2_toList_all_of_array_all m2v2Fn_88__val_c8, m2v2_toList_all_of_array_all m2v2Fn_88__val_c9, m2v2_toList_all_of_array_all m2v2Fn_88__val_c10, m2v2_toList_all_of_array_all m2v2Fn_88__val_c11, m2v2_toList_all_of_array_all m2v2Fn_88__val_c12, m2v2_toList_all_of_array_all m2v2Fn_88__val_c13, m2v2_toList_all_of_array_all m2v2Fn_88__val_c14, m2v2_toList_all_of_array_all m2v2Fn_88__val_c15, m2v2_toList_all_of_array_all m2v2Fn_88__val_c16, Bool.and_self]
  rw [m2v2Fn_88__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_88__enc_all : (m2v2FnOps_88.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_88__b0, m2v2Fn_88__b1, m2v2Fn_88__b2, m2v2Fn_88__b3, m2v2Fn_88__b4, m2v2Fn_88__b5, m2v2Fn_88__b6, m2v2Fn_88__b7, m2v2Fn_88__b8, m2v2Fn_88__b9, m2v2Fn_88__b10, m2v2Fn_88__b11, m2v2Fn_88__b12, m2v2Fn_88__b13, m2v2Fn_88__b14, m2v2Fn_88__b15, m2v2Fn_88__b16].flatten := by
  have he0 : ((m2v2Fn_88__c0.toList ++ m2v2Fn_88__c1.toList ++ m2v2Fn_88__c2.toList ++ m2v2Fn_88__c3.toList ++ m2v2Fn_88__c4.toList ++ m2v2Fn_88__c5.toList ++ m2v2Fn_88__c6.toList ++ m2v2Fn_88__c7.toList ++ m2v2Fn_88__c8.toList ++ m2v2Fn_88__c9.toList ++ m2v2Fn_88__c10.toList ++ m2v2Fn_88__c11.toList ++ m2v2Fn_88__c12.toList ++ m2v2Fn_88__c13.toList ++ m2v2Fn_88__c14.toList ++ m2v2Fn_88__c15.toList ++ m2v2Fn_88__c16.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_88__b0 ++ m2v2Fn_88__b1 ++ m2v2Fn_88__b2 ++ m2v2Fn_88__b3 ++ m2v2Fn_88__b4 ++ m2v2Fn_88__b5 ++ m2v2Fn_88__b6 ++ m2v2Fn_88__b7 ++ m2v2Fn_88__b8 ++ m2v2Fn_88__b9 ++ m2v2Fn_88__b10 ++ m2v2Fn_88__b11 ++ m2v2Fn_88__b12 ++ m2v2Fn_88__b13 ++ m2v2Fn_88__b14 ++ m2v2Fn_88__b15 ++ m2v2Fn_88__b16) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_88__enc_c0, m2v2Fn_88__enc_c1, m2v2Fn_88__enc_c2, m2v2Fn_88__enc_c3, m2v2Fn_88__enc_c4, m2v2Fn_88__enc_c5, m2v2Fn_88__enc_c6, m2v2Fn_88__enc_c7, m2v2Fn_88__enc_c8, m2v2Fn_88__enc_c9, m2v2Fn_88__enc_c10, m2v2Fn_88__enc_c11, m2v2Fn_88__enc_c12, m2v2Fn_88__enc_c13, m2v2Fn_88__enc_c14, m2v2Fn_88__enc_c15, m2v2Fn_88__enc_c16]
  rw [m2v2Fn_88__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_88 : decodeBytecode m2v2FnBody_88 = some m2v2FnOps_88 := by
  have hval : m2v2FnOps_88.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_88__val_all
  have henc : m2v2FnBody_88.data.toList = (m2v2FnOps_88.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_88__body_eq, m2v2Fn_88__enc_all]
  exact decode_of_list_eq m2v2FnBody_88 m2v2FnOps_88 henc hval
def m2v2Fn_89__c0 : Array Opcode := #[.opDepth, .opSmallInt 4, .opNumEqualVerify, .opSmallInt 3, .opPick, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opNumEqualVerify, .opSmallInt 2, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x13]), .opNumEqualVerify, .opSmallInt 1, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opNumEqualVerify, .opDup, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x7f, 0x04]), .opNumEqualVerify, .push (.direct 32) (ByteArray.mk #[0x1f, 0xaf, 0x10, 0x9a, 0x9e, 0xd8, 0xba, 0x3f, 0xb6, 0xcf, 0xb1, 0x49, 0x65, 0x6a, 0xb3, 0x4b, 0xb2, 0xae, 0xf4, 0x90, 0x11, 0x36, 0x4f, 0x9d, 0xe7, 0x4f, 0x9b, 0x3f, 0xb6, 0xfb, 0xc6, 0xfa]), .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 32) (ByteArray.mk #[0x35, 0x06, 0x84, 0x24, 0x22, 0xd8, 0xf3, 0x7e, 0xa2, 0x22, 0x99, 0x70, 0xa8, 0x40, 0x51, 0x94, 0x23, 0x16, 0x82, 0x51, 0x63, 0x66, 0xb5, 0xa7, 0xcd, 0x42, 0xfa, 0x87, 0xa6, 0xff, 0x29, 0xab]), .opCat, .opSmallInt 4, .opRoll, .opCat, .opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin, .opSwap, .push .op0 ByteArray.empty]
private def m2v2Fn_89__b0 : List UInt8 := [0x74, 0x54, 0x9d, 0x53, 0x79, 0x82, 0x77, 0x01, 0x20, 0x9d, 0x52, 0x79, 0x82, 0x77, 0x02, 0x90, 0x13, 0x9d, 0x51, 0x79, 0x82, 0x77, 0x02, 0x00, 0x0c, 0x9d, 0x76, 0x82, 0x77, 0x02, 0x7f, 0x04, 0x9d, 0x20, 0x1f, 0xaf, 0x10, 0x9a, 0x9e, 0xd8, 0xba, 0x3f, 0xb6, 0xcf, 0xb1, 0x49, 0x65, 0x6a, 0xb3, 0x4b, 0xb2, 0xae, 0xf4, 0x90, 0x11, 0x36, 0x4f, 0x9d, 0xe7, 0x4f, 0x9b, 0x3f, 0xb6, 0xfb, 0xc6, 0xfa, 0x01, 0x00, 0x7e, 0x20, 0x35, 0x06, 0x84, 0x24, 0x22, 0xd8, 0xf3, 0x7e, 0xa2, 0x22, 0x99, 0x70, 0xa8, 0x40, 0x51, 0x94, 0x23, 0x16, 0x82, 0x51, 0x63, 0x66, 0xb5, 0xa7, 0xcd, 0x42, 0xfa, 0x87, 0xa6, 0xff, 0x29, 0xab, 0x7e, 0x54, 0x7a, 0x7e, 0xc4, 0x76, 0x54, 0x80, 0x7c, 0x00]
theorem m2v2Fn_89__sz_c0 : m2v2Fn_89__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c0 : m2v2Fn_89__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c0 : (m2v2Fn_89__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b0 := by decide
def m2v2Fn_89__c1 : Array Opcode := #[.opBegin, .opDup, .opOutputValue, .opSmallInt 8, .opNum2Bin, .opOver, .opOutputTokenCategory, .opSize, .opSmallInt 1, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenAmount, .opSmallInt 8, .opNum2Bin, .opCat, .opOver, .opOutputBytecode, .opSize, .opSmallInt 4, .opNum2Bin, .opSwap, .opCat, .opCat, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .opRot]
private def m2v2Fn_89__b1 : List UInt8 := [0x65, 0x76, 0xcc, 0x58, 0x80, 0x78, 0xd1, 0x82, 0x51, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd3, 0x58, 0x80, 0x7e, 0x78, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, 0x7e, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b]
theorem m2v2Fn_89__sz_c1 : m2v2Fn_89__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c1 : m2v2Fn_89__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c1 : (m2v2Fn_89__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b1 := by decide
def m2v2Fn_89__c2 : Array Opcode := #[.op1Add, .op2Dup, .opNumEqual, .opUntil, .opDrop, .opDrop, .opSha256, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opCat, .opSha256, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 1]
private def m2v2Fn_89__b2 : List UInt8 := [0x8b, 0x6e, 0x9c, 0x66, 0x75, 0x75, 0xa8, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7e, 0xa8, 0x53, 0x7a, 0x01, 0x20, 0x7f, 0x51]
theorem m2v2Fn_89__sz_c2 : m2v2Fn_89__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c2 : m2v2Fn_89__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c2 : (m2v2Fn_89__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b2 := by decide
def m2v2Fn_89__c3 : Array Opcode := #[.opPick, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x95]), .opInvoke, .opEqualVerify, .opRot, .opRot, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x95]), .opInvoke, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0xa9]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x48])]
private def m2v2Fn_89__b3 : List UInt8 := [0x79, 0x54, 0x79, 0x00, 0x01, 0x95, 0x8a, 0x88, 0x7b, 0x7b, 0x59, 0x8a, 0x01, 0xa1, 0x8a, 0x53, 0x79, 0x01, 0x60, 0x01, 0xb5, 0x8a, 0x88, 0x01, 0xa1, 0x8a, 0x53, 0x79, 0x01, 0x78, 0x01, 0xb5, 0x8a, 0x88, 0x52, 0x79, 0x01, 0x40, 0x01, 0x95, 0x8a, 0x88, 0x01, 0xa9, 0x8a, 0x01, 0x20, 0x7f, 0x02, 0x08, 0x01, 0x7f, 0x01, 0x48]
theorem m2v2Fn_89__sz_c3 : m2v2Fn_89__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c3 : m2v2Fn_89__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c3 : (m2v2Fn_89__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b3 := by decide
def m2v2Fn_89__c4 : Array Opcode := #[.opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x48, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .push .op0 ByteArray.empty, .opSmallInt 11, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opSwap, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .push .op0 ByteArray.empty, .opPick]
private def m2v2Fn_89__b4 : List UInt8 := [0x7f, 0x77, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x01, 0xb5, 0x8a, 0x53, 0x7a, 0x01, 0xa1, 0x8a, 0x56, 0x79, 0x02, 0x48, 0x03, 0x01, 0xb5, 0x8a, 0x88, 0x00, 0x5b, 0x65, 0x7b, 0x01, 0x18, 0x8a, 0x01, 0x17, 0x8a, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x7c, 0x01, 0xa1, 0x8a, 0x00, 0x79]
theorem m2v2Fn_89__sz_c4 : m2v2Fn_89__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c4 : m2v2Fn_89__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c4 : (m2v2Fn_89__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b4 := by decide
def m2v2Fn_89__c5 : Array Opcode := #[.opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x60, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 3, .opRoll, .opSmallInt 2, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x96]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0xa5])]
private def m2v2Fn_89__b5 : List UInt8 := [0x58, 0x79, 0x02, 0x60, 0x03, 0x01, 0xb5, 0x8a, 0x88, 0x56, 0x7a, 0x01, 0x18, 0x7f, 0x53, 0x7a, 0x52, 0x79, 0x59, 0x8a, 0x56, 0x7a, 0x01, 0x16, 0x8a, 0x56, 0x79, 0x01, 0x16, 0x8a, 0x01, 0x11, 0x8a, 0x55, 0x79, 0x01, 0xab, 0x8a, 0x5b, 0x01, 0x96, 0x8a, 0x01, 0x1d, 0x8a, 0x00, 0x79, 0x5c, 0x79, 0x01, 0xa5]
theorem m2v2Fn_89__sz_c5 : m2v2Fn_89__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c5 : m2v2Fn_89__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c5 : (m2v2Fn_89__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b5 := by decide
def m2v2Fn_89__c6 : Array Opcode := #[.opInvoke, .opEqualVerify, .opSmallInt 5, .opRoll, .push (.direct 2) (ByteArray.mk #[0x00, 0x06]), .opSplit, .opSmallInt 6, .opRoll, .opSmallInt 2, .opPick, .opSmallInt 9, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opRot, .opSmallInt 2, .opPick, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x9b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 14, .opRoll, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 6, .opInvoke, .opRot, .opRot, .opRot, .opSmallInt 6]
private def m2v2Fn_89__b6 : List UInt8 := [0x8a, 0x88, 0x55, 0x7a, 0x02, 0x00, 0x06, 0x7f, 0x56, 0x7a, 0x52, 0x79, 0x59, 0x8a, 0x7c, 0x01, 0x18, 0x7f, 0x7b, 0x52, 0x79, 0x59, 0x8a, 0x01, 0x9b, 0x8a, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x5e, 0x7a, 0x59, 0x79, 0x01, 0x1e, 0x8a, 0x56, 0x8a, 0x7b, 0x7b, 0x7b, 0x56]
theorem m2v2Fn_89__sz_c6 : m2v2Fn_89__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c6 : m2v2Fn_89__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c6 : (m2v2Fn_89__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b6 := by decide
def m2v2Fn_89__c7 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .opSmallInt 11, .opRoll, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 6, .opInvoke, .opRot, .opRot, .opRot, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 16, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x96]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke]
private def m2v2Fn_89__b7 : List UInt8 := [0x7a, 0x01, 0x16, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x11, 0x7a, 0x5b, 0x7a, 0x01, 0x1e, 0x8a, 0x56, 0x8a, 0x7b, 0x7b, 0x7b, 0x58, 0x7a, 0x01, 0x16, 0x8a, 0x01, 0x11, 0x8a, 0x60, 0x7a, 0x01, 0x16, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x96, 0x8a, 0x55, 0x7a, 0x01, 0x12, 0x8a, 0x57, 0x79, 0x01, 0xab, 0x8a, 0x01, 0x17, 0x8a]
theorem m2v2Fn_89__sz_c7 : m2v2Fn_89__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c7 : m2v2Fn_89__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c7 : (m2v2Fn_89__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b7 := by decide
def m2v2Fn_89__c8 : Array Opcode := #[.opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSwap, .opSwap, .opEqualVerify, .opRot, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x78, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .opSwap, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .opSmallInt 7, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .opSmallInt 7]
private def m2v2Fn_89__b8 : List UInt8 := [0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x01, 0x17, 0x8a, 0x7c, 0x7c, 0x88, 0x7b, 0x01, 0xa1, 0x8a, 0x00, 0x79, 0x5a, 0x79, 0x02, 0x78, 0x03, 0x01, 0xb5, 0x8a, 0x88, 0x7c, 0x01, 0xa1, 0x8a, 0x00, 0x79, 0x5b, 0x79, 0x02, 0x90, 0x03, 0x01, 0xb5, 0x8a, 0x88, 0x57, 0x7a, 0x53, 0x7a, 0x01, 0x23, 0x8a, 0x57]
theorem m2v2Fn_89__sz_c8 : m2v2Fn_89__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c8 : m2v2Fn_89__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c8 : (m2v2Fn_89__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b8 := by decide
def m2v2Fn_89__c9 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x9f]), .opInvoke, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x9f]), .opInvoke, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x9f]), .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .opSmallInt 3, .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x40]), .opSmallInt 6, .opSwap, .opSwap, .opSmallInt 8, .opRoll, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0xa2]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip]
private def m2v2Fn_89__b9 : List UInt8 := [0x8a, 0x01, 0x20, 0x8a, 0x58, 0x7a, 0x01, 0x16, 0x8a, 0x01, 0x9f, 0x8a, 0x59, 0x7a, 0x01, 0xab, 0x8a, 0x01, 0x9f, 0x8a, 0x59, 0x7a, 0x01, 0xab, 0x8a, 0x01, 0x9f, 0x8a, 0x53, 0x7a, 0x01, 0xab, 0x8a, 0x53, 0x7a, 0x75, 0x01, 0x40, 0x56, 0x7c, 0x7c, 0x58, 0x7a, 0x56, 0x01, 0xa2, 0x8a, 0x02, 0x90, 0x00, 0x7f, 0x77]
theorem m2v2Fn_89__sz_c9 : m2v2Fn_89__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c9 : m2v2Fn_89__c9.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c9 : (m2v2Fn_89__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b9 := by decide
def m2v2Fn_89__c10 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opEqualVerify, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 1, .opPick, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x95]), .opInvoke, .opEqualVerify, .opSmallInt 5, .opRoll, .opRot, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opRot, .opSmallInt 2, .opPick, .opSmallInt 9, .opInvoke, .opSwap, .opSmallInt 8, .opSplit]
private def m2v2Fn_89__b10 : List UInt8 := [0x02, 0x90, 0x00, 0x7f, 0x75, 0x88, 0x54, 0x7a, 0x01, 0x20, 0x7f, 0x51, 0x79, 0x59, 0x79, 0x01, 0x20, 0x01, 0x95, 0x8a, 0x88, 0x55, 0x7a, 0x7b, 0x59, 0x8a, 0x01, 0xa1, 0x8a, 0x58, 0x79, 0x02, 0xa8, 0x03, 0x01, 0xb5, 0x8a, 0x88, 0x7c, 0x01, 0x18, 0x7f, 0x7b, 0x52, 0x79, 0x59, 0x8a, 0x7c, 0x58, 0x7f]
theorem m2v2Fn_89__sz_c10 : m2v2Fn_89__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c10 : m2v2Fn_89__c10.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c10 : (m2v2Fn_89__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b10 := by decide
def m2v2Fn_89__c11 : Array Opcode := #[.opRot, .opRot, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x80, 0x00]), .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0xbc]), .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa1]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def m2v2Fn_89__b11 : List UInt8 := [0x7b, 0x7b, 0x60, 0x01, 0x19, 0x8a, 0x01, 0x13, 0x04, 0x00, 0x00, 0x80, 0x00, 0x5a, 0x79, 0x01, 0xbc, 0x8a, 0x6c, 0x01, 0x1c, 0x8a, 0x01, 0xa1, 0x8a, 0x00, 0x79, 0x5a, 0x79, 0x02, 0xc0, 0x03, 0x01, 0xb5, 0x8a, 0x88, 0x56, 0x7a, 0x56, 0x7a, 0x56, 0x7a, 0x56, 0x7a, 0x01, 0x16, 0x8a, 0x56, 0x7a, 0x01, 0x23, 0x8a, 0x01, 0x11, 0x8a]
theorem m2v2Fn_89__sz_c11 : m2v2Fn_89__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c11 : m2v2Fn_89__c11.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c11 : (m2v2Fn_89__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b11 := by decide
def m2v2Fn_89__c12 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa8]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .opSmallInt 5, .opInputBytecode, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opSmallInt 4, .opSwap, .opSwap, .opSmallInt 6, .opRoll, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0xa2]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opEqualVerify, .opSmallInt 2, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x99, 0x15])]
private def m2v2Fn_89__b12 : List UInt8 := [0x01, 0x12, 0x8a, 0x01, 0xa8, 0x8a, 0x01, 0x18, 0x7f, 0x75, 0x01, 0xab, 0x8a, 0x55, 0xca, 0x51, 0x7f, 0x7c, 0x01, 0x18, 0x88, 0x01, 0x18, 0x7f, 0x75, 0x01, 0xab, 0x8a, 0x01, 0x40, 0x54, 0x7c, 0x7c, 0x56, 0x7a, 0x56, 0x01, 0xa2, 0x8a, 0x02, 0x20, 0x01, 0x7f, 0x77, 0x01, 0x60, 0x7f, 0x75, 0x88, 0x52, 0xca, 0x02, 0x99, 0x15]
theorem m2v2Fn_89__sz_c12 : m2v2Fn_89__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c12 : m2v2Fn_89__c12.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c12 : (m2v2Fn_89__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b12 := by decide
def m2v2Fn_89__c13 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xa7]), .opInvoke, .opSmallInt 9, .opPick, .opCat, .opSmallInt 4, .opRoll, .opSwap, .opSmallInt 9, .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 8, .opSwap, .opSwap, .opSmallInt 6, .opRoll, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0xa2]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .opEqualVerify, .opSmallInt 4, .opRoll, .opSmallInt 8, .opSplit, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 4, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke]
private def m2v2Fn_89__b13 : List UInt8 := [0x01, 0xa7, 0x8a, 0x59, 0x79, 0x7e, 0x54, 0x7a, 0x7c, 0x59, 0x8a, 0x00, 0x58, 0x7c, 0x7c, 0x56, 0x7a, 0x53, 0x01, 0xa2, 0x8a, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x88, 0x54, 0x7a, 0x58, 0x7f, 0x82, 0x77, 0x91, 0x69, 0x54, 0x7a, 0x7c, 0x01, 0x20, 0x01, 0x19, 0x8a]
theorem m2v2Fn_89__sz_c13 : m2v2Fn_89__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c13 : m2v2Fn_89__c13.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c13 : (m2v2Fn_89__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b13 := by decide
def m2v2Fn_89__c14 : Array Opcode := #[.opSmallInt 14, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x80, 0x00]), .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0xb7]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opDrop, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opRot, .opRot, .opRot, .opSmallInt 1, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xcb, 0x22]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x9e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x27])]
private def m2v2Fn_89__b14 : List UInt8 := [0x5e, 0x04, 0x00, 0x00, 0x80, 0x00, 0x58, 0x79, 0x01, 0xb7, 0x8a, 0x01, 0x1c, 0x8a, 0x75, 0x53, 0x7a, 0x01, 0x16, 0x8a, 0x7b, 0x7b, 0x7b, 0x51, 0xca, 0x02, 0xcb, 0x22, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x01, 0x18, 0x88, 0x01, 0x18, 0x7f, 0x75, 0x01, 0xab, 0x8a, 0x57, 0x79, 0x02, 0xa8, 0x03, 0x01, 0xb5, 0x8a, 0x58, 0x01, 0x9e, 0x8a, 0x01, 0x27]
theorem m2v2Fn_89__sz_c14 : m2v2Fn_89__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c14 : m2v2Fn_89__c14.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c14 : (m2v2Fn_89__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b14 := by decide
def m2v2Fn_89__c15 : Array Opcode := #[.opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa8]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x97]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .opRot, .opRot, .opRot, .opSmallInt 10]
private def m2v2Fn_89__b15 : List UInt8 := [0x8a, 0x5a, 0x79, 0x02, 0xc0, 0x03, 0x01, 0xb5, 0x8a, 0x01, 0x23, 0x8a, 0x01, 0x11, 0x8a, 0x01, 0x12, 0x8a, 0x01, 0xa8, 0x8a, 0x01, 0x18, 0x01, 0xb5, 0x8a, 0x01, 0xab, 0x8a, 0x01, 0x97, 0x8a, 0x75, 0x01, 0xab, 0x8a, 0x58, 0x7a, 0x58, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x01, 0x22, 0x8a, 0x7b, 0x7b, 0x7b, 0x5a]
theorem m2v2Fn_89__sz_c15 : m2v2Fn_89__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c15 : m2v2Fn_89__c15.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c15 : (m2v2Fn_89__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b15 := by decide
def m2v2Fn_89__c16 : Array Opcode := #[.opRoll, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opRot, .opRot, .opRot, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0xab]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x96]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSwap, .opSwap, .opEqualVerify, .opDepth, .opNot, .opVerify, .opSmallInt 1]
private def m2v2Fn_89__b16 : List UInt8 := [0x7a, 0x02, 0x28, 0x02, 0x01, 0xb5, 0x8a, 0x01, 0x23, 0x8a, 0x01, 0x11, 0x8a, 0x7b, 0x7b, 0x7b, 0x59, 0x7a, 0x01, 0xab, 0x8a, 0x01, 0x96, 0x8a, 0x55, 0x7a, 0x01, 0x11, 0x8a, 0x01, 0x17, 0x8a, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x01, 0x17, 0x8a, 0x7c, 0x7c, 0x88, 0x74, 0x91, 0x69, 0x51]
theorem m2v2Fn_89__sz_c16 : m2v2Fn_89__c16.size = 38 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__val_c16 : m2v2Fn_89__c16.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_89__enc_c16 : (m2v2Fn_89__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_89__b16 := by decide
def m2v2Fn_89__t0_0 : Array Opcode := m2v2Fn_89__c0 ++ m2v2Fn_89__c1
theorem m2v2Fn_89__sz_t0_0 : m2v2Fn_89__t0_0.size = 80 := by simp [m2v2Fn_89__t0_0, m2v2Fn_89__sz_c0, m2v2Fn_89__sz_c1]
def m2v2Fn_89__t0_1 : Array Opcode := m2v2Fn_89__c2 ++ m2v2Fn_89__c3
theorem m2v2Fn_89__sz_t0_1 : m2v2Fn_89__t0_1.size = 80 := by simp [m2v2Fn_89__t0_1, m2v2Fn_89__sz_c2, m2v2Fn_89__sz_c3]
def m2v2Fn_89__t0_2 : Array Opcode := m2v2Fn_89__c4 ++ m2v2Fn_89__c5
theorem m2v2Fn_89__sz_t0_2 : m2v2Fn_89__t0_2.size = 80 := by simp [m2v2Fn_89__t0_2, m2v2Fn_89__sz_c4, m2v2Fn_89__sz_c5]
def m2v2Fn_89__t0_3 : Array Opcode := m2v2Fn_89__c6 ++ m2v2Fn_89__c7
theorem m2v2Fn_89__sz_t0_3 : m2v2Fn_89__t0_3.size = 80 := by simp [m2v2Fn_89__t0_3, m2v2Fn_89__sz_c6, m2v2Fn_89__sz_c7]
def m2v2Fn_89__t0_4 : Array Opcode := m2v2Fn_89__c8 ++ m2v2Fn_89__c9
theorem m2v2Fn_89__sz_t0_4 : m2v2Fn_89__t0_4.size = 80 := by simp [m2v2Fn_89__t0_4, m2v2Fn_89__sz_c8, m2v2Fn_89__sz_c9]
def m2v2Fn_89__t0_5 : Array Opcode := m2v2Fn_89__c10 ++ m2v2Fn_89__c11
theorem m2v2Fn_89__sz_t0_5 : m2v2Fn_89__t0_5.size = 80 := by simp [m2v2Fn_89__t0_5, m2v2Fn_89__sz_c10, m2v2Fn_89__sz_c11]
def m2v2Fn_89__t0_6 : Array Opcode := m2v2Fn_89__c12 ++ m2v2Fn_89__c13
theorem m2v2Fn_89__sz_t0_6 : m2v2Fn_89__t0_6.size = 80 := by simp [m2v2Fn_89__t0_6, m2v2Fn_89__sz_c12, m2v2Fn_89__sz_c13]
def m2v2Fn_89__t0_7 : Array Opcode := m2v2Fn_89__c14 ++ m2v2Fn_89__c15
theorem m2v2Fn_89__sz_t0_7 : m2v2Fn_89__t0_7.size = 80 := by simp [m2v2Fn_89__t0_7, m2v2Fn_89__sz_c14, m2v2Fn_89__sz_c15]
def m2v2Fn_89__t1_0 : Array Opcode := m2v2Fn_89__t0_0 ++ m2v2Fn_89__t0_1
theorem m2v2Fn_89__sz_t1_0 : m2v2Fn_89__t1_0.size = 160 := by simp [m2v2Fn_89__t1_0, m2v2Fn_89__sz_t0_0, m2v2Fn_89__sz_t0_1]
def m2v2Fn_89__t1_1 : Array Opcode := m2v2Fn_89__t0_2 ++ m2v2Fn_89__t0_3
theorem m2v2Fn_89__sz_t1_1 : m2v2Fn_89__t1_1.size = 160 := by simp [m2v2Fn_89__t1_1, m2v2Fn_89__sz_t0_2, m2v2Fn_89__sz_t0_3]
def m2v2Fn_89__t1_2 : Array Opcode := m2v2Fn_89__t0_4 ++ m2v2Fn_89__t0_5
theorem m2v2Fn_89__sz_t1_2 : m2v2Fn_89__t1_2.size = 160 := by simp [m2v2Fn_89__t1_2, m2v2Fn_89__sz_t0_4, m2v2Fn_89__sz_t0_5]
def m2v2Fn_89__t1_3 : Array Opcode := m2v2Fn_89__t0_6 ++ m2v2Fn_89__t0_7
theorem m2v2Fn_89__sz_t1_3 : m2v2Fn_89__t1_3.size = 160 := by simp [m2v2Fn_89__t1_3, m2v2Fn_89__sz_t0_6, m2v2Fn_89__sz_t0_7]
def m2v2Fn_89__t2_0 : Array Opcode := m2v2Fn_89__t1_0 ++ m2v2Fn_89__t1_1
theorem m2v2Fn_89__sz_t2_0 : m2v2Fn_89__t2_0.size = 320 := by simp [m2v2Fn_89__t2_0, m2v2Fn_89__sz_t1_0, m2v2Fn_89__sz_t1_1]
def m2v2Fn_89__t2_1 : Array Opcode := m2v2Fn_89__t1_2 ++ m2v2Fn_89__t1_3
theorem m2v2Fn_89__sz_t2_1 : m2v2Fn_89__t2_1.size = 320 := by simp [m2v2Fn_89__t2_1, m2v2Fn_89__sz_t1_2, m2v2Fn_89__sz_t1_3]
def m2v2Fn_89__t3_0 : Array Opcode := m2v2Fn_89__t2_0 ++ m2v2Fn_89__t2_1
theorem m2v2Fn_89__sz_t3_0 : m2v2Fn_89__t3_0.size = 640 := by simp [m2v2Fn_89__t3_0, m2v2Fn_89__sz_t2_0, m2v2Fn_89__sz_t2_1]
def m2v2FnOps_89 : Array Opcode := m2v2Fn_89__t3_0 ++ m2v2Fn_89__c16
theorem m2v2FnOps_89_size : m2v2FnOps_89.size = 678 := by simp [m2v2FnOps_89, m2v2Fn_89__sz_t3_0, m2v2Fn_89__sz_c16]
private theorem m2v2Fn_89__toList_eq : m2v2FnOps_89.toList = (m2v2Fn_89__c0.toList ++ m2v2Fn_89__c1.toList ++ m2v2Fn_89__c2.toList ++ m2v2Fn_89__c3.toList ++ m2v2Fn_89__c4.toList ++ m2v2Fn_89__c5.toList ++ m2v2Fn_89__c6.toList ++ m2v2Fn_89__c7.toList ++ m2v2Fn_89__c8.toList ++ m2v2Fn_89__c9.toList ++ m2v2Fn_89__c10.toList ++ m2v2Fn_89__c11.toList ++ m2v2Fn_89__c12.toList ++ m2v2Fn_89__c13.toList ++ m2v2Fn_89__c14.toList ++ m2v2Fn_89__c15.toList ++ m2v2Fn_89__c16.toList) := by
  simp only [m2v2FnOps_89, m2v2Fn_89__t3_0, m2v2Fn_89__t2_1, m2v2Fn_89__t2_0, m2v2Fn_89__t1_3, m2v2Fn_89__t1_2, m2v2Fn_89__t1_1, m2v2Fn_89__t1_0, m2v2Fn_89__t0_7, m2v2Fn_89__t0_6, m2v2Fn_89__t0_5, m2v2Fn_89__t0_4, m2v2Fn_89__t0_3, m2v2Fn_89__t0_2, m2v2Fn_89__t0_1, m2v2Fn_89__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_89__body_eq : m2v2FnBody_89.data.toList = [m2v2Fn_89__b0, m2v2Fn_89__b1, m2v2Fn_89__b2, m2v2Fn_89__b3, m2v2Fn_89__b4, m2v2Fn_89__b5, m2v2Fn_89__b6, m2v2Fn_89__b7, m2v2Fn_89__b8, m2v2Fn_89__b9, m2v2Fn_89__b10, m2v2Fn_89__b11, m2v2Fn_89__b12, m2v2Fn_89__b13, m2v2Fn_89__b14, m2v2Fn_89__b15, m2v2Fn_89__b16].flatten := by
  have h := p3EqChunkStreams_sound 1123 [] [m2v2FnBody_89.data.toList] [] [m2v2Fn_89__b0, m2v2Fn_89__b1, m2v2Fn_89__b2, m2v2Fn_89__b3, m2v2Fn_89__b4, m2v2Fn_89__b5, m2v2Fn_89__b6, m2v2Fn_89__b7, m2v2Fn_89__b8, m2v2Fn_89__b9, m2v2Fn_89__b10, m2v2Fn_89__b11, m2v2Fn_89__b12, m2v2Fn_89__b13, m2v2Fn_89__b14, m2v2Fn_89__b15, m2v2Fn_89__b16] (by decide)
  simpa using h
private theorem m2v2Fn_89__val_all : m2v2FnOps_89.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_89__c0.toList ++ m2v2Fn_89__c1.toList ++ m2v2Fn_89__c2.toList ++ m2v2Fn_89__c3.toList ++ m2v2Fn_89__c4.toList ++ m2v2Fn_89__c5.toList ++ m2v2Fn_89__c6.toList ++ m2v2Fn_89__c7.toList ++ m2v2Fn_89__c8.toList ++ m2v2Fn_89__c9.toList ++ m2v2Fn_89__c10.toList ++ m2v2Fn_89__c11.toList ++ m2v2Fn_89__c12.toList ++ m2v2Fn_89__c13.toList ++ m2v2Fn_89__c14.toList ++ m2v2Fn_89__c15.toList ++ m2v2Fn_89__c16.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_89__val_c0, m2v2_toList_all_of_array_all m2v2Fn_89__val_c1, m2v2_toList_all_of_array_all m2v2Fn_89__val_c2, m2v2_toList_all_of_array_all m2v2Fn_89__val_c3, m2v2_toList_all_of_array_all m2v2Fn_89__val_c4, m2v2_toList_all_of_array_all m2v2Fn_89__val_c5, m2v2_toList_all_of_array_all m2v2Fn_89__val_c6, m2v2_toList_all_of_array_all m2v2Fn_89__val_c7, m2v2_toList_all_of_array_all m2v2Fn_89__val_c8, m2v2_toList_all_of_array_all m2v2Fn_89__val_c9, m2v2_toList_all_of_array_all m2v2Fn_89__val_c10, m2v2_toList_all_of_array_all m2v2Fn_89__val_c11, m2v2_toList_all_of_array_all m2v2Fn_89__val_c12, m2v2_toList_all_of_array_all m2v2Fn_89__val_c13, m2v2_toList_all_of_array_all m2v2Fn_89__val_c14, m2v2_toList_all_of_array_all m2v2Fn_89__val_c15, m2v2_toList_all_of_array_all m2v2Fn_89__val_c16, Bool.and_self]
  rw [m2v2Fn_89__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_89__enc_all : (m2v2FnOps_89.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_89__b0, m2v2Fn_89__b1, m2v2Fn_89__b2, m2v2Fn_89__b3, m2v2Fn_89__b4, m2v2Fn_89__b5, m2v2Fn_89__b6, m2v2Fn_89__b7, m2v2Fn_89__b8, m2v2Fn_89__b9, m2v2Fn_89__b10, m2v2Fn_89__b11, m2v2Fn_89__b12, m2v2Fn_89__b13, m2v2Fn_89__b14, m2v2Fn_89__b15, m2v2Fn_89__b16].flatten := by
  have he0 : ((m2v2Fn_89__c0.toList ++ m2v2Fn_89__c1.toList ++ m2v2Fn_89__c2.toList ++ m2v2Fn_89__c3.toList ++ m2v2Fn_89__c4.toList ++ m2v2Fn_89__c5.toList ++ m2v2Fn_89__c6.toList ++ m2v2Fn_89__c7.toList ++ m2v2Fn_89__c8.toList ++ m2v2Fn_89__c9.toList ++ m2v2Fn_89__c10.toList ++ m2v2Fn_89__c11.toList ++ m2v2Fn_89__c12.toList ++ m2v2Fn_89__c13.toList ++ m2v2Fn_89__c14.toList ++ m2v2Fn_89__c15.toList ++ m2v2Fn_89__c16.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_89__b0 ++ m2v2Fn_89__b1 ++ m2v2Fn_89__b2 ++ m2v2Fn_89__b3 ++ m2v2Fn_89__b4 ++ m2v2Fn_89__b5 ++ m2v2Fn_89__b6 ++ m2v2Fn_89__b7 ++ m2v2Fn_89__b8 ++ m2v2Fn_89__b9 ++ m2v2Fn_89__b10 ++ m2v2Fn_89__b11 ++ m2v2Fn_89__b12 ++ m2v2Fn_89__b13 ++ m2v2Fn_89__b14 ++ m2v2Fn_89__b15 ++ m2v2Fn_89__b16) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_89__enc_c0, m2v2Fn_89__enc_c1, m2v2Fn_89__enc_c2, m2v2Fn_89__enc_c3, m2v2Fn_89__enc_c4, m2v2Fn_89__enc_c5, m2v2Fn_89__enc_c6, m2v2Fn_89__enc_c7, m2v2Fn_89__enc_c8, m2v2Fn_89__enc_c9, m2v2Fn_89__enc_c10, m2v2Fn_89__enc_c11, m2v2Fn_89__enc_c12, m2v2Fn_89__enc_c13, m2v2Fn_89__enc_c14, m2v2Fn_89__enc_c15, m2v2Fn_89__enc_c16]
  rw [m2v2Fn_89__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_89 : decodeBytecode m2v2FnBody_89 = some m2v2FnOps_89 := by
  have hval : m2v2FnOps_89.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_89__val_all
  have henc : m2v2FnBody_89.data.toList = (m2v2FnOps_89.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_89__body_eq, m2v2Fn_89__enc_all]
  exact decode_of_list_eq m2v2FnBody_89 m2v2FnOps_89 henc hval
def m2v2Fn_90__c0 : Array Opcode := #[.opDepth, .opSmallInt 3, .opNumEqualVerify, .opSize, .push (.direct 2) (ByteArray.mk #[0xe0, 0x02]), .opNumEqualVerify, .opDrop, .opNip, .opDup, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opDup, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .opSplit, .opDrop, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0xa5]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x60, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa9]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke]
private def m2v2Fn_90__b0 : List UInt8 := [0x74, 0x53, 0x9d, 0x82, 0x02, 0xe0, 0x02, 0x9d, 0x75, 0x77, 0x76, 0x82, 0x77, 0x01, 0x18, 0x9d, 0x01, 0xb9, 0x8a, 0x76, 0x02, 0x90, 0x00, 0x7f, 0x77, 0x02, 0xb0, 0x01, 0x7f, 0x75, 0x51, 0x79, 0x01, 0xa5, 0x8a, 0x52, 0x79, 0x02, 0x90, 0x03, 0x01, 0xb5, 0x8a, 0x53, 0x79, 0x02, 0x60, 0x03, 0x01, 0xb5, 0x8a, 0x01, 0xa9, 0x8a, 0x01, 0x21, 0x8a]
theorem m2v2Fn_90__sz_c0 : m2v2Fn_90__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_90__val_c0 : m2v2Fn_90__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_90__enc_c0 : (m2v2Fn_90__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_90__b0 := by decide
def m2v2Fn_90__c1 : Array Opcode := #[.opNip, .opEqualVerify, .opDepth, .opNot, .opVerify, .opSmallInt 1]
private def m2v2Fn_90__b1 : List UInt8 := [0x77, 0x88, 0x74, 0x91, 0x69, 0x51]
theorem m2v2Fn_90__sz_c1 : m2v2Fn_90__c1.size = 6 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_90__val_c1 : m2v2Fn_90__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_90__enc_c1 : (m2v2Fn_90__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_90__b1 := by decide
def m2v2FnOps_90 : Array Opcode := m2v2Fn_90__c0 ++ m2v2Fn_90__c1
theorem m2v2FnOps_90_size : m2v2FnOps_90.size = 46 := by simp [m2v2FnOps_90, m2v2Fn_90__sz_c0, m2v2Fn_90__sz_c1]
private theorem m2v2Fn_90__toList_eq : m2v2FnOps_90.toList = (m2v2Fn_90__c0.toList ++ m2v2Fn_90__c1.toList) := by
  simp only [m2v2FnOps_90, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_90__body_eq : m2v2FnBody_90.data.toList = [m2v2Fn_90__b0, m2v2Fn_90__b1].flatten := by
  have h := p3EqChunkStreams_sound 263 [] [m2v2FnBody_90.data.toList] [] [m2v2Fn_90__b0, m2v2Fn_90__b1] (by decide)
  simpa using h
private theorem m2v2Fn_90__val_all : m2v2FnOps_90.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_90__c0.toList ++ m2v2Fn_90__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_90__val_c0, m2v2_toList_all_of_array_all m2v2Fn_90__val_c1, Bool.and_self]
  rw [m2v2Fn_90__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_90__enc_all : (m2v2FnOps_90.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_90__b0, m2v2Fn_90__b1].flatten := by
  have he0 : ((m2v2Fn_90__c0.toList ++ m2v2Fn_90__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_90__b0 ++ m2v2Fn_90__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_90__enc_c0, m2v2Fn_90__enc_c1]
  rw [m2v2Fn_90__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_90 : decodeBytecode m2v2FnBody_90 = some m2v2FnOps_90 := by
  have hval : m2v2FnOps_90.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_90__val_all
  have henc : m2v2FnBody_90.data.toList = (m2v2FnOps_90.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_90__body_eq, m2v2Fn_90__enc_all]
  exact decode_of_list_eq m2v2FnBody_90 m2v2FnOps_90 henc hval
def m2v2Fn_91__c0 : Array Opcode := #[.opDepth, .opSmallInt 4, .opNumEqualVerify, .opSize, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opNumEqualVerify, .opDrop, .opDup, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opNumEqualVerify, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opNumEqualVerify, .opToAltStack, .opOver, .opSha256, .push (.direct 32) (ByteArray.mk #[0x7a, 0xfa, 0x91, 0x55, 0xfb, 0x95, 0xd6, 0x98, 0xcf, 0x52, 0x89, 0xe3, 0x76, 0x84, 0x4f, 0x6e, 0xe1, 0xe3, 0xf4, 0xb7, 0xe6, 0xab, 0xcb, 0x8d, 0x6c, 0xd1, 0x3b, 0xba, 0x83, 0xce, 0xf3, 0x0d]), .opEqualVerify, .opSwap, .push (.direct 1) (ByteArray.mk #[0x62]), .opDefine, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opFromAltStack, .opOver, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke]
private def m2v2Fn_91__b0 : List UInt8 := [0x74, 0x54, 0x9d, 0x82, 0x02, 0x00, 0x01, 0x9d, 0x75, 0x76, 0x82, 0x77, 0x02, 0x00, 0x0c, 0x9d, 0x78, 0x82, 0x77, 0x01, 0x60, 0x9d, 0x6b, 0x78, 0xa8, 0x20, 0x7a, 0xfa, 0x91, 0x55, 0xfb, 0x95, 0xd6, 0x98, 0xcf, 0x52, 0x89, 0xe3, 0x76, 0x84, 0x4f, 0x6e, 0xe1, 0xe3, 0xf4, 0xb7, 0xe6, 0xab, 0xcb, 0x8d, 0x6c, 0xd1, 0x3b, 0xba, 0x83, 0xce, 0xf3, 0x0d, 0x88, 0x7c, 0x01, 0x62, 0x89, 0x01, 0x48, 0x7f, 0x75, 0x01, 0xb9, 0x8a, 0x6c, 0x78, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x01, 0x22, 0x8a]
theorem m2v2Fn_91__sz_c0 : m2v2Fn_91__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_91__val_c0 : m2v2Fn_91__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_91__enc_c0 : (m2v2Fn_91__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_91__b0 := by decide
def m2v2Fn_91__c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opToAltStack, .opDup, .push (.direct 1) (ByteArray.mk #[0xa5]), .opInvoke, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xa4, 0x09]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x06]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x95]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0x48, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xa9]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x28, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48])]
private def m2v2Fn_91__b1 : List UInt8 := [0x01, 0x17, 0x8a, 0x6b, 0x76, 0x01, 0xa5, 0x8a, 0x00, 0xca, 0x02, 0xa4, 0x09, 0x7f, 0x77, 0x02, 0x00, 0x06, 0x7f, 0x75, 0x00, 0xca, 0x51, 0x01, 0x95, 0x8a, 0x53, 0x79, 0x02, 0x48, 0x03, 0x01, 0xb5, 0x8a, 0x54, 0x79, 0x01, 0x60, 0x01, 0xb5, 0x8a, 0x55, 0x79, 0x01, 0x78, 0x01, 0xb5, 0x8a, 0x01, 0xa9, 0x8a, 0x02, 0x28, 0x01, 0x7f, 0x77, 0x01, 0x48]
theorem m2v2Fn_91__sz_c1 : m2v2Fn_91__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_91__val_c1 : m2v2Fn_91__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_91__enc_c1 : (m2v2Fn_91__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_91__b1 := by decide
def m2v2Fn_91__c2 : Array Opcode := #[.opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x62]), .opInvoke, .opCat, .opFromAltStack, .opCat, .opNip, .opEqualVerify, .opDepth, .opNot, .opVerify, .opSmallInt 1]
private def m2v2Fn_91__b2 : List UInt8 := [0x7f, 0x01, 0x18, 0x01, 0xb5, 0x8a, 0x01, 0x62, 0x8a, 0x7e, 0x6c, 0x7e, 0x77, 0x88, 0x74, 0x91, 0x69, 0x51]
theorem m2v2Fn_91__sz_c2 : m2v2Fn_91__c2.size = 15 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_91__val_c2 : m2v2Fn_91__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_91__enc_c2 : (m2v2Fn_91__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_91__b2 := by decide
def m2v2Fn_91__t0_0 : Array Opcode := m2v2Fn_91__c0 ++ m2v2Fn_91__c1
theorem m2v2Fn_91__sz_t0_0 : m2v2Fn_91__t0_0.size = 80 := by simp [m2v2Fn_91__t0_0, m2v2Fn_91__sz_c0, m2v2Fn_91__sz_c1]
def m2v2FnOps_91 : Array Opcode := m2v2Fn_91__t0_0 ++ m2v2Fn_91__c2
theorem m2v2FnOps_91_size : m2v2FnOps_91.size = 95 := by simp [m2v2FnOps_91, m2v2Fn_91__sz_t0_0, m2v2Fn_91__sz_c2]
private theorem m2v2Fn_91__toList_eq : m2v2FnOps_91.toList = (m2v2Fn_91__c0.toList ++ m2v2Fn_91__c1.toList ++ m2v2Fn_91__c2.toList) := by
  simp only [m2v2FnOps_91, m2v2Fn_91__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_91__body_eq : m2v2FnBody_91.data.toList = [m2v2Fn_91__b0, m2v2Fn_91__b1, m2v2Fn_91__b2].flatten := by
  have h := p3EqChunkStreams_sound 361 [] [m2v2FnBody_91.data.toList] [] [m2v2Fn_91__b0, m2v2Fn_91__b1, m2v2Fn_91__b2] (by decide)
  simpa using h
private theorem m2v2Fn_91__val_all : m2v2FnOps_91.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_91__c0.toList ++ m2v2Fn_91__c1.toList ++ m2v2Fn_91__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_91__val_c0, m2v2_toList_all_of_array_all m2v2Fn_91__val_c1, m2v2_toList_all_of_array_all m2v2Fn_91__val_c2, Bool.and_self]
  rw [m2v2Fn_91__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_91__enc_all : (m2v2FnOps_91.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_91__b0, m2v2Fn_91__b1, m2v2Fn_91__b2].flatten := by
  have he0 : ((m2v2Fn_91__c0.toList ++ m2v2Fn_91__c1.toList ++ m2v2Fn_91__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_91__b0 ++ m2v2Fn_91__b1 ++ m2v2Fn_91__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_91__enc_c0, m2v2Fn_91__enc_c1, m2v2Fn_91__enc_c2]
  rw [m2v2Fn_91__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_91 : decodeBytecode m2v2FnBody_91 = some m2v2FnOps_91 := by
  have hval : m2v2FnOps_91.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_91__val_all
  have henc : m2v2FnBody_91.data.toList = (m2v2FnOps_91.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_91__body_eq, m2v2Fn_91__enc_all]
  exact decode_of_list_eq m2v2FnBody_91 m2v2FnOps_91 henc hval
def m2v2Fn_92__c0 : Array Opcode := #[.opDepth, .opSmallInt 3, .opNumEqualVerify, .opDup, .opSha256, .push (.direct 32) (ByteArray.mk #[0xe1, 0x1e, 0xd2, 0x0e, 0x95, 0x13, 0x1f, 0x19, 0x68, 0x42, 0x9e, 0xbe, 0xa3, 0x32, 0xfe, 0x31, 0xa1, 0x8a, 0xab, 0x03, 0x15, 0x03, 0x1f, 0x80, 0x40, 0x18, 0x85, 0x2d, 0x46, 0xaf, 0xb3, 0xd6]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x63]), .opDefine, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opDup, .opToAltStack, .opDup, .push (.direct 1) (ByteArray.mk #[0x40]), .push (.direct 1) (ByteArray.mk #[0x95]), .opInvoke, .opRot, .opSmallInt 2, .opRoll, .push (.direct 2) (ByteArray.mk #[0x90, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x63]), .opInvoke, .opEqualVerify, .opFromAltStack, .push .op0 ByteArray.empty, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .opSplit, .opDrop, .opSmallInt 1, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x78, 0x03]), .push (.direct 1) (ByteArray.mk #[0xb5])]
private def m2v2Fn_92__b0 : List UInt8 := [0x74, 0x53, 0x9d, 0x76, 0xa8, 0x20, 0xe1, 0x1e, 0xd2, 0x0e, 0x95, 0x13, 0x1f, 0x19, 0x68, 0x42, 0x9e, 0xbe, 0xa3, 0x32, 0xfe, 0x31, 0xa1, 0x8a, 0xab, 0x03, 0x15, 0x03, 0x1f, 0x80, 0x40, 0x18, 0x85, 0x2d, 0x46, 0xaf, 0xb3, 0xd6, 0x88, 0x01, 0x63, 0x89, 0x01, 0xb9, 0x8a, 0x76, 0x6b, 0x76, 0x01, 0x40, 0x01, 0x95, 0x8a, 0x7b, 0x52, 0x7a, 0x02, 0x90, 0x03, 0x01, 0xb5, 0x8a, 0x01, 0x63, 0x8a, 0x88, 0x6c, 0x00, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x77, 0x02, 0xb0, 0x01, 0x7f, 0x75, 0x51, 0x52, 0x79, 0x02, 0x78, 0x03, 0x01, 0xb5]
theorem m2v2Fn_92__sz_c0 : m2v2Fn_92__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_92__val_c0 : m2v2Fn_92__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_92__enc_c0 : (m2v2Fn_92__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_92__b0 := by decide
def m2v2Fn_92__c1 : Array Opcode := #[.opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0xb8]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .push (.direct 1) (ByteArray.mk #[0xb8]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .push (.direct 1) (ByteArray.mk #[0xb8]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0xb8]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0xb8]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push (.direct 1) (ByteArray.mk #[0x98]), .opInvoke, .opDrop, .opRot, .push (.direct 1) (ByteArray.mk #[0xa5]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opRot, .push .op0 ByteArray.empty, .opSmallInt 8]
private def m2v2Fn_92__b1 : List UInt8 := [0x8a, 0x54, 0x8a, 0x52, 0x79, 0x02, 0x20, 0x01, 0x01, 0xb8, 0x8a, 0x02, 0x38, 0x01, 0x01, 0xb8, 0x8a, 0x02, 0x50, 0x01, 0x01, 0xb8, 0x8a, 0x02, 0x68, 0x01, 0x01, 0xb8, 0x8a, 0x02, 0x80, 0x01, 0x01, 0xb8, 0x8a, 0x02, 0x98, 0x01, 0x01, 0x98, 0x8a, 0x75, 0x7b, 0x01, 0xa5, 0x8a, 0x52, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x02, 0x08, 0x01, 0x7f, 0x75, 0x01, 0x1e, 0x8a, 0x7b, 0x00, 0x58]
theorem m2v2Fn_92__sz_c1 : m2v2Fn_92__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_92__val_c1 : m2v2Fn_92__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_92__enc_c1 : (m2v2Fn_92__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_92__b1 := by decide
def m2v2Fn_92__c2 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x99]), .opInvoke, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x9b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opNip, .opEqualVerify, .opDepth, .opNot, .opVerify, .opSmallInt 1]
private def m2v2Fn_92__b2 : List UInt8 := [0x8a, 0x01, 0x99, 0x8a, 0x7c, 0x00, 0x8a, 0x7c, 0x00, 0x8a, 0x55, 0x8a, 0x01, 0x9b, 0x8a, 0x01, 0x48, 0x7f, 0x77, 0x88, 0x74, 0x91, 0x69, 0x51]
theorem m2v2Fn_92__sz_c2 : m2v2Fn_92__c2.size = 21 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_92__val_c2 : m2v2Fn_92__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_92__enc_c2 : (m2v2Fn_92__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_92__b2 := by decide
def m2v2Fn_92__t0_0 : Array Opcode := m2v2Fn_92__c0 ++ m2v2Fn_92__c1
theorem m2v2Fn_92__sz_t0_0 : m2v2Fn_92__t0_0.size = 80 := by simp [m2v2Fn_92__t0_0, m2v2Fn_92__sz_c0, m2v2Fn_92__sz_c1]
def m2v2FnOps_92 : Array Opcode := m2v2Fn_92__t0_0 ++ m2v2Fn_92__c2
theorem m2v2FnOps_92_size : m2v2FnOps_92.size = 101 := by simp [m2v2FnOps_92, m2v2Fn_92__sz_t0_0, m2v2Fn_92__sz_c2]
private theorem m2v2Fn_92__toList_eq : m2v2FnOps_92.toList = (m2v2Fn_92__c0.toList ++ m2v2Fn_92__c1.toList ++ m2v2Fn_92__c2.toList) := by
  simp only [m2v2FnOps_92, m2v2Fn_92__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_92__body_eq : m2v2FnBody_92.data.toList = [m2v2Fn_92__b0, m2v2Fn_92__b1, m2v2Fn_92__b2].flatten := by
  have h := p3EqChunkStreams_sound 374 [] [m2v2FnBody_92.data.toList] [] [m2v2Fn_92__b0, m2v2Fn_92__b1, m2v2Fn_92__b2] (by decide)
  simpa using h
private theorem m2v2Fn_92__val_all : m2v2FnOps_92.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_92__c0.toList ++ m2v2Fn_92__c1.toList ++ m2v2Fn_92__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_92__val_c0, m2v2_toList_all_of_array_all m2v2Fn_92__val_c1, m2v2_toList_all_of_array_all m2v2Fn_92__val_c2, Bool.and_self]
  rw [m2v2Fn_92__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_92__enc_all : (m2v2FnOps_92.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_92__b0, m2v2Fn_92__b1, m2v2Fn_92__b2].flatten := by
  have he0 : ((m2v2Fn_92__c0.toList ++ m2v2Fn_92__c1.toList ++ m2v2Fn_92__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_92__b0 ++ m2v2Fn_92__b1 ++ m2v2Fn_92__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_92__enc_c0, m2v2Fn_92__enc_c1, m2v2Fn_92__enc_c2]
  rw [m2v2Fn_92__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_92 : decodeBytecode m2v2FnBody_92 = some m2v2FnOps_92 := by
  have hval : m2v2FnOps_92.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_92__val_all
  have henc : m2v2FnBody_92.data.toList = (m2v2FnOps_92.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_92__body_eq, m2v2Fn_92__enc_all]
  exact decode_of_list_eq m2v2FnBody_92 m2v2FnOps_92 henc hval
def m2v2Fn_93__c0 : Array Opcode := #[.opInputIndex, .opSmallInt 4, .opNumEqual, .opIf, .opDepth, .opSmallInt 3, .opNumEqualVerify, .opSize, .push (.direct 2) (ByteArray.mk #[0x80, 0x0e]), .opNumEqualVerify, .opDrop, .opDup, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xb0, 0x16]), .opNumEqualVerify, .opOver, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0xbc]), .opInvoke, .opFromAltStack, .opSwap, .opDup, .opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 11, .opMin, .opDup, .opSmallInt 2, .opLShiftNum, .opRot, .opSwap]
private def m2v2Fn_93__b0 : List UInt8 := [0xc0, 0x54, 0x9c, 0x63, 0x74, 0x53, 0x9d, 0x82, 0x02, 0x80, 0x0e, 0x9d, 0x75, 0x76, 0x82, 0x77, 0x02, 0xb0, 0x16, 0x9d, 0x78, 0x82, 0x77, 0x02, 0x90, 0x01, 0x9d, 0x01, 0xb9, 0x8a, 0x76, 0x01, 0xbc, 0x8a, 0x6c, 0x7c, 0x76, 0x82, 0x77, 0x52, 0x8e, 0x5b, 0xa3, 0x76, 0x52, 0x8d, 0x7b, 0x7c]
theorem m2v2Fn_93__sz_c0 : m2v2Fn_93__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c0 : m2v2Fn_93__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c0 : (m2v2Fn_93__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b0 := by decide
def m2v2Fn_93__c1 : Array Opcode := #[.opSplit, .opDrop, .opOver, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opMul, .opSmallInt 5, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke, .push .op0 ByteArray.empty, .opOver, .opBegin, .opDup, .opSize, .opNip, .opIf, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opSwap, .opSha256, .opRot, .opSwap, .opCat, .opSwap, .push .op0 ByteArray.empty, .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opDrop, .opSmallInt 11, .opSmallInt 4, .opPick, .opSub, .opSmallInt 5, .opLShiftNum, .opDup, .opIf, .push .op0 ByteArray.empty]
private def m2v2Fn_93__b1 : List UInt8 := [0x7f, 0x75, 0x78, 0x02, 0x10, 0x02, 0x95, 0x55, 0x7a, 0x7c, 0x01, 0xb2, 0x8a, 0x00, 0x78, 0x65, 0x76, 0x82, 0x77, 0x63, 0x02, 0x10, 0x02, 0x7f, 0x7c, 0xa8, 0x7b, 0x7c, 0x7e, 0x7c, 0x00, 0x67, 0x51, 0x68, 0x66, 0x75, 0x5b, 0x54, 0x79, 0x94, 0x55, 0x8d, 0x76, 0x63, 0x00]
theorem m2v2Fn_93__sz_c1 : m2v2Fn_93__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c1 : m2v2Fn_93__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c1 : (m2v2Fn_93__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b1 := by decide
def m2v2Fn_93__c2 : Array Opcode := #[.opSwap, .opNum2Bin, .opCat, .opElse, .opDrop, .opEndIf, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opNip, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x9a]), .opInvoke, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .push (.direct 8) (ByteArray.mk #[0x6e, 0xdb, 0xb6, 0x6d, 0x24, 0x49, 0x92, 0x24]), .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .push .op0 ByteArray.empty, .opToAltStack, .opSmallInt 7, .opPick, .opBegin, .opSmallInt 4]
private def m2v2Fn_93__b2 : List UInt8 := [0x7c, 0x80, 0x7e, 0x67, 0x75, 0x68, 0x56, 0x79, 0x01, 0x30, 0x7f, 0x77, 0x88, 0x01, 0x9a, 0x8a, 0x65, 0x54, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x01, 0x1b, 0x8a, 0x08, 0x6e, 0xdb, 0xb6, 0x6d, 0x24, 0x49, 0x92, 0x24, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x00, 0x6b, 0x57, 0x79, 0x65, 0x54]
theorem m2v2Fn_93__sz_c2 : m2v2Fn_93__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c2 : m2v2Fn_93__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c2 : (m2v2Fn_93__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b2 := by decide
def m2v2Fn_93__c3 : Array Opcode := #[.opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opIf, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x80, 0x00]), .opSwap, .opSub, .opEndIf, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 9) (ByteArray.mk #[0x1e, 0x85, 0xab, 0x69, 0xfb, 0x2d, 0x23, 0x9c, 0x00]), .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
private def m2v2Fn_93__b3 : List UInt8 := [0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x63, 0x04, 0x00, 0x00, 0x80, 0x00, 0x7c, 0x94, 0x68, 0x01, 0x1b, 0x8a, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x09, 0x1e, 0x85, 0xab, 0x69, 0xfb, 0x2d, 0x23, 0x9c, 0x00, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]
theorem m2v2Fn_93__sz_c3 : m2v2Fn_93__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c3 : m2v2Fn_93__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c3 : (m2v2Fn_93__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b3 := by decide
def m2v2Fn_93__c4 : Array Opcode := #[.opMod, .opSmallInt 9, .opNum2Bin, .opFromAltStack, .opFromAltStack, .opRot, .opCat, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opRot, .opDrop, .opSwap, .push .op0 ByteArray.empty, .opSwap, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0xb3]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack]
private def m2v2Fn_93__b4 : List UInt8 := [0x97, 0x59, 0x80, 0x6c, 0x6c, 0x7b, 0x7e, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d, 0x6d, 0x6c, 0x7b, 0x75, 0x7c, 0x00, 0x7c, 0x65, 0x82, 0x02, 0x10, 0x02, 0x94, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x01, 0xb3, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b]
theorem m2v2Fn_93__sz_c4 : m2v2Fn_93__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c4 : m2v2Fn_93__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c4 : (m2v2Fn_93__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b4 := by decide
def m2v2Fn_93__c5 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 7, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 15, .opRoll, .opSmallInt 15, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 1, .opInvoke, .opToAltStack, .opSmallInt 14, .opPick, .opSize, .opNip, .opNot, .opUntil, .opSmallInt 15, .opBegin, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty]
private def m2v2Fn_93__b5 : List UInt8 := [0x01, 0x16, 0x8a, 0x57, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x4f, 0x6b, 0x65, 0x5f, 0x7a, 0x5f, 0x7a, 0x01, 0x2f, 0x8a, 0x51, 0x8a, 0x6b, 0x5e, 0x79, 0x82, 0x77, 0x91, 0x66, 0x5f, 0x65, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x65, 0x6c, 0x76, 0x00]
theorem m2v2Fn_93__sz_c5 : m2v2Fn_93__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c5 : m2v2Fn_93__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c5 : (m2v2Fn_93__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b5 := by decide
def m2v2Fn_93__c6 : Array Opcode := #[.opLessThan, .opUntil, .opDrop, .opDepth, .opSmallInt 5, .opSub, .opPick, .opToAltStack, .opDepth, .opSmallInt 2, .opSub, .push (.direct 1) (ByteArray.mk #[0x9e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opFromAltStack, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 9, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 6, .opSwap, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
private def m2v2Fn_93__b6 : List UInt8 := [0x9f, 0x66, 0x75, 0x74, 0x55, 0x94, 0x79, 0x6b, 0x74, 0x52, 0x94, 0x01, 0x9e, 0x8a, 0x01, 0x28, 0x8a, 0x6c, 0x4f, 0x6b, 0x65, 0x59, 0x7f, 0x6b, 0x81, 0x56, 0x7c, 0x01, 0x2c, 0x8a, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d]
theorem m2v2Fn_93__sz_c6 : m2v2Fn_93__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c6 : m2v2Fn_93__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c6 : (m2v2Fn_93__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b6 := by decide
def m2v2Fn_93__c7 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opDepth, .opSmallInt 4, .opSub, .opPick, .opDepth, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x9d]), .opInvoke, .opSmallInt 3, .opSub, .opPick, .opToAltStack, .opDup, .opDup, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .opSmallInt 1, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup]
private def m2v2Fn_93__b7 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x74, 0x54, 0x94, 0x79, 0x74, 0x52, 0x01, 0x9d, 0x8a, 0x53, 0x94, 0x79, 0x6b, 0x76, 0x76, 0x00, 0x8a, 0x00, 0x00, 0x65, 0x6c, 0x51, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76]
theorem m2v2Fn_93__sz_c7 : m2v2Fn_93__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c7 : m2v2Fn_93__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c7 : (m2v2Fn_93__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b7 := by decide
def m2v2Fn_93__c8 : Array Opcode := #[.opSmallInt 6, .opPick, .opLessThan, .opIf, .opDup, .opSmallInt 6, .opAdd, .opPick, .opSmallInt 4, .opPick, .opSmallInt 3, .opInvoke, .opRot, .opAdd, .opSmallInt 1, .opInvoke, .opSwap, .opSmallInt 5, .opPick, .opAdd, .opSmallInt 5, .opAdd, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opInvoke, .opRot, .opAdd, .opSmallInt 1, .opInvoke, .opSwap, .opElse, .opDrop, .opEndIf, .opRot, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opInvoke]
private def m2v2Fn_93__b8 : List UInt8 := [0x56, 0x79, 0x9f, 0x63, 0x76, 0x56, 0x93, 0x79, 0x54, 0x79, 0x53, 0x8a, 0x7b, 0x93, 0x51, 0x8a, 0x7c, 0x55, 0x79, 0x93, 0x55, 0x93, 0x79, 0x53, 0x79, 0x53, 0x8a, 0x7b, 0x93, 0x51, 0x8a, 0x7c, 0x67, 0x75, 0x68, 0x7b, 0x53, 0x79, 0x00, 0x8a]
theorem m2v2Fn_93__sz_c8 : m2v2Fn_93__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c8 : m2v2Fn_93__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c8 : (m2v2Fn_93__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b8 := by decide
def m2v2Fn_93__c9 : Array Opcode := #[.opRot, .opRot, .opFromAltStack, .opDup, .opSize, .opNip, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .opToAltStack, .op2Drop, .opDup, .opAdd, .opBegin, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0xb5]), .opInvoke, .opEqualVerify, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00]), .opMul, .opSmallInt 1, .opInvoke, .opSmallInt 5]
private def m2v2Fn_93__b9 : List UInt8 := [0x7b, 0x7b, 0x6c, 0x76, 0x82, 0x77, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x6b, 0x6d, 0x76, 0x93, 0x65, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6c, 0x6c, 0x55, 0x8a, 0x56, 0x79, 0x01, 0x18, 0x01, 0xb5, 0x8a, 0x88, 0x09, 0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00, 0x95, 0x51, 0x8a, 0x55]
theorem m2v2Fn_93__sz_c9 : m2v2Fn_93__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c9 : m2v2Fn_93__c9.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c9 : (m2v2Fn_93__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b9 := by decide
def m2v2Fn_93__c10 : Array Opcode := #[.opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify, .op2Drop, .op2Drop, .opDrop, .opDepth, .opNot, .opVerify, .opSmallInt 1, .opElse, .opDepth, .opSmallInt 4, .opNumEqualVerify, .opSmallInt 3, .opPick, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opNumEqualVerify, .opSmallInt 2, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x80, 0x10]), .opNumEqualVerify, .opSmallInt 1, .opPick, .opSize, .opNip, .opSmallInt 2, .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opSmallInt 2, .opRoll]
private def m2v2Fn_93__b10 : List UInt8 := [0x8a, 0x55, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x88, 0x6d, 0x6d, 0x75, 0x74, 0x91, 0x69, 0x51, 0x67, 0x74, 0x54, 0x9d, 0x53, 0x79, 0x82, 0x77, 0x01, 0x18, 0x9d, 0x52, 0x79, 0x82, 0x77, 0x02, 0x80, 0x10, 0x9d, 0x51, 0x79, 0x82, 0x77, 0x52, 0x9d, 0x01, 0xb9, 0x8a, 0x52, 0x7a]
theorem m2v2Fn_93__sz_c10 : m2v2Fn_93__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c10 : m2v2Fn_93__c10.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c10 : (m2v2Fn_93__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b10 := by decide
def m2v2Fn_93__c11 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 5, .opLShiftNum, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0x20, 0x12]), .opFromAltStack, .opDup, .push (.direct 2) (ByteArray.mk #[0x20, 0x12]), .push (.direct 1) (ByteArray.mk #[0xa3]), .opInvoke, .opSmallInt 4, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x46, 0x18]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x80, 0x0e]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x80, 0x0e]), .opSplit, .opDrop, .push (.direct 2) (ByteArray.mk #[0x80, 0x0e]), .opFromAltStack, .opDup, .push (.direct 2) (ByteArray.mk #[0x80, 0x0e]), .push (.direct 1) (ByteArray.mk #[0xa3]), .opInvoke, .opSmallInt 1, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xe4, 0x22]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap]
private def m2v2Fn_93__b11 : List UInt8 := [0x01, 0x00, 0x7e, 0x81, 0x55, 0x8d, 0x6b, 0x7c, 0x02, 0x20, 0x12, 0x6c, 0x76, 0x02, 0x20, 0x12, 0x01, 0xa3, 0x8a, 0x54, 0xca, 0x02, 0x46, 0x18, 0x7f, 0x77, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0x80, 0x0e, 0x88, 0x02, 0x80, 0x0e, 0x7f, 0x75, 0x02, 0x80, 0x0e, 0x6c, 0x76, 0x02, 0x80, 0x0e, 0x01, 0xa3, 0x8a, 0x51, 0xca, 0x02, 0xe4, 0x22, 0x7f, 0x77, 0x53, 0x7f, 0x7c]
theorem m2v2Fn_93__sz_c11 : m2v2Fn_93__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c11 : m2v2Fn_93__c11.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c11 : (m2v2Fn_93__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b11 := by decide
def m2v2Fn_93__c12 : Array Opcode := #[.push (.direct 3) (ByteArray.mk #[0x4d, 0xe0, 0x02]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xe0, 0x02]), .opSplit, .opDrop, .push (.direct 2) (ByteArray.mk #[0xe0, 0x02]), .opFromAltStack, .opDup, .push (.direct 2) (ByteArray.mk #[0xe0, 0x02]), .push (.direct 1) (ByteArray.mk #[0xa3]), .opInvoke, .opSmallInt 6, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xc3, 0x1e]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0xe0, 0x07]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xe0, 0x07]), .opSplit, .opDrop, .push (.direct 2) (ByteArray.mk #[0xe0, 0x07]), .opFromAltStack, .opDup, .push (.direct 2) (ByteArray.mk #[0xe0, 0x07]), .push (.direct 1) (ByteArray.mk #[0xa3]), .opInvoke, .opSmallInt 2, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x9c, 0x21]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x00, 0x01]), .opEqualVerify]
private def m2v2Fn_93__b12 : List UInt8 := [0x03, 0x4d, 0xe0, 0x02, 0x88, 0x02, 0xe0, 0x02, 0x7f, 0x75, 0x02, 0xe0, 0x02, 0x6c, 0x76, 0x02, 0xe0, 0x02, 0x01, 0xa3, 0x8a, 0x56, 0xca, 0x02, 0xc3, 0x1e, 0x7f, 0x77, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0xe0, 0x07, 0x88, 0x02, 0xe0, 0x07, 0x7f, 0x75, 0x02, 0xe0, 0x07, 0x6c, 0x76, 0x02, 0xe0, 0x07, 0x01, 0xa3, 0x8a, 0x52, 0xca, 0x02, 0x9c, 0x21, 0x7f, 0x77, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0x00, 0x01, 0x88]
theorem m2v2Fn_93__sz_c12 : m2v2Fn_93__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c12 : m2v2Fn_93__c12.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c12 : (m2v2Fn_93__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b12 := by decide
def m2v2Fn_93__c13 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opSplit, .opDrop, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opFromAltStack, .opDup, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .push (.direct 1) (ByteArray.mk #[0xa3]), .opInvoke, .opFromAltStack, .opNot, .opVerify, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opDup, .push (.direct 1) (ByteArray.mk #[0xbc]), .opInvoke, .opFromAltStack, .opOver, .opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 11, .opSub, .push .op0 ByteArray.empty, .opMax, .opDup, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opMul, .opSmallInt 5, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke, .push .op0 ByteArray.empty, .opOver]
private def m2v2Fn_93__b13 : List UInt8 := [0x02, 0x00, 0x01, 0x7f, 0x75, 0x02, 0x00, 0x01, 0x6c, 0x76, 0x02, 0x00, 0x01, 0x01, 0xa3, 0x8a, 0x6c, 0x91, 0x69, 0x6b, 0x6b, 0x6b, 0x6b, 0x6b, 0x76, 0x01, 0xbc, 0x8a, 0x6c, 0x78, 0x82, 0x77, 0x52, 0x8e, 0x5b, 0x94, 0x00, 0xa4, 0x76, 0x02, 0x10, 0x02, 0x95, 0x55, 0x7a, 0x7c, 0x01, 0xb2, 0x8a, 0x00, 0x78]
theorem m2v2Fn_93__sz_c13 : m2v2Fn_93__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c13 : m2v2Fn_93__c13.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c13 : (m2v2Fn_93__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b13 := by decide
def m2v2Fn_93__c14 : Array Opcode := #[.opBegin, .opDup, .opSize, .opNip, .opIf, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSplit, .opSwap, .opSha256, .opRot, .opSwap, .opCat, .opSwap, .push .op0 ByteArray.empty, .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0xa8]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opNip, .opSmallInt 5, .opPick, .opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 11, .opMin, .opSmallInt 5, .opLShiftNum, .opSplit, .opDrop, .opSwap, .opCat, .push .op0 ByteArray.empty, .opSmallInt 5]
private def m2v2Fn_93__b14 : List UInt8 := [0x65, 0x76, 0x82, 0x77, 0x63, 0x02, 0x10, 0x02, 0x7f, 0x7c, 0xa8, 0x7b, 0x7c, 0x7e, 0x7c, 0x00, 0x67, 0x51, 0x68, 0x66, 0x75, 0x01, 0xa8, 0x8a, 0x01, 0x30, 0x7f, 0x77, 0x55, 0x79, 0x82, 0x77, 0x52, 0x8e, 0x5b, 0xa3, 0x55, 0x8d, 0x7f, 0x75, 0x7c, 0x7e, 0x00, 0x55]
theorem m2v2Fn_93__sz_c14 : m2v2Fn_93__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c14 : m2v2Fn_93__c14.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c14 : (m2v2Fn_93__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b14 := by decide
def m2v2Fn_93__c15 : Array Opcode := #[.opPick, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opToAltStack, .opSwap, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x17]), .opRot, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opSmallInt 3, .opRoll, .opDup, .opSize, .opNip, .opSmallInt 3]
private def m2v2Fn_93__b15 : List UInt8 := [0x79, 0x7b, 0x65, 0x01, 0x20, 0x7f, 0x6b, 0x7c, 0x54, 0x7f, 0x6b, 0x7c, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x6d, 0x55, 0x79, 0x01, 0x20, 0x7f, 0x75, 0x01, 0x17, 0x7b, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x55, 0x01, 0x31, 0x8a, 0x53, 0x7a, 0x76, 0x82, 0x77, 0x53]
theorem m2v2Fn_93__sz_c15 : m2v2Fn_93__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c15 : m2v2Fn_93__c15.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c15 : (m2v2Fn_93__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b15 := by decide
def m2v2Fn_93__c16 : Array Opcode := #[.opPick, .opSmallInt 2, .opLShiftNum, .opSub, .opSplit, .opNip, .opSwap, .opSmallInt 2, .opPick, .opNot, .opIf, .op2Drop, .op2Drop, .opDrop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x18]), .opNum2Bin, .opEqualVerify, .opSmallInt 1, .opElse, .push (.direct 1) (ByteArray.mk #[0x9a]), .opInvoke, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .push (.direct 8) (ByteArray.mk #[0x6e, 0xdb, 0xb6, 0x6d, 0x24, 0x49, 0x92, 0x24]), .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot]
private def m2v2Fn_93__b16 : List UInt8 := [0x79, 0x52, 0x8d, 0x94, 0x7f, 0x77, 0x7c, 0x52, 0x79, 0x91, 0x63, 0x6d, 0x6d, 0x75, 0x00, 0x01, 0x18, 0x80, 0x88, 0x51, 0x67, 0x01, 0x9a, 0x8a, 0x65, 0x54, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x01, 0x1b, 0x8a, 0x08, 0x6e, 0xdb, 0xb6, 0x6d, 0x24, 0x49, 0x92, 0x24, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x7c, 0x6b, 0x82, 0x91]
theorem m2v2Fn_93__sz_c16 : m2v2Fn_93__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c16 : m2v2Fn_93__c16.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c16 : (m2v2Fn_93__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b16 := by decide
def m2v2Fn_93__c17 : Array Opcode := #[.opUntil, .opDrop, .op2Drop, .op2Drop, .op2Drop, .opNip, .push .op0 ByteArray.empty, .opSwap, .opBegin, .opSize, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0xb3]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 7, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 15]
private def m2v2Fn_93__b17 : List UInt8 := [0x66, 0x75, 0x6d, 0x6d, 0x6d, 0x77, 0x00, 0x7c, 0x65, 0x82, 0x02, 0x10, 0x02, 0x94, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x01, 0xb3, 0x8a, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x01, 0x16, 0x8a, 0x57, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x4f, 0x6b, 0x65, 0x5f]
theorem m2v2Fn_93__sz_c17 : m2v2Fn_93__c17.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c17 : m2v2Fn_93__c17.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c17 : (m2v2Fn_93__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b17 := by decide
def m2v2Fn_93__c18 : Array Opcode := #[.opRoll, .opSmallInt 15, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 1, .opInvoke, .opToAltStack, .opSmallInt 14, .opPick, .opSize, .opNip, .opNot, .opUntil, .opSmallInt 15, .opBegin, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opDepth, .opSmallInt 4, .opSub, .opPick, .opSmallInt 11, .opDepth, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x9d]), .opInvoke, .opSmallInt 3]
private def m2v2Fn_93__b18 : List UInt8 := [0x7a, 0x5f, 0x7a, 0x01, 0x2f, 0x8a, 0x51, 0x8a, 0x6b, 0x5e, 0x79, 0x82, 0x77, 0x91, 0x66, 0x5f, 0x65, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x74, 0x54, 0x94, 0x79, 0x5b, 0x74, 0x52, 0x01, 0x9d, 0x8a, 0x53]
theorem m2v2Fn_93__sz_c18 : m2v2Fn_93__c18.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c18 : m2v2Fn_93__c18.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c18 : (m2v2Fn_93__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b18 := by decide
def m2v2Fn_93__c19 : Array Opcode := #[.opSub, .opPick, .opToAltStack, .opRot, .opSmallInt 2, .opPick, .opAdd, .opRot, .opRot, .opDup, .opDup, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .opSmallInt 1, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 5, .opPick, .opGreaterThanOrEqual, .opOver, .opSmallInt 7, .opPick, .opLessThan, .opBoolAnd, .opIf, .opSmallInt 4, .opPick, .opSub, .opSmallInt 5, .opAdd, .opPick, .opSmallInt 2, .opPick]
private def m2v2Fn_93__b19 : List UInt8 := [0x94, 0x79, 0x6b, 0x7b, 0x52, 0x79, 0x93, 0x7b, 0x7b, 0x76, 0x76, 0x00, 0x8a, 0x00, 0x65, 0x6c, 0x51, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x55, 0x79, 0xa2, 0x78, 0x57, 0x79, 0x9f, 0x9a, 0x63, 0x54, 0x79, 0x94, 0x55, 0x93, 0x79, 0x52, 0x79]
theorem m2v2Fn_93__sz_c19 : m2v2Fn_93__c19.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c19 : m2v2Fn_93__c19.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c19 : (m2v2Fn_93__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b19 := by decide
def m2v2Fn_93__c20 : Array Opcode := #[.opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opElse, .opDrop, .opEndIf, .opSwap, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .opFromAltStack, .opDup, .opSize, .opNip, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .op2Drop, .opSub, .opBegin, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opFromAltStack, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00]), .opMul, .opSmallInt 1, .opInvoke]
private def m2v2Fn_93__b20 : List UInt8 := [0x53, 0x8a, 0x93, 0x51, 0x8a, 0x67, 0x75, 0x68, 0x7c, 0x52, 0x79, 0x00, 0x8a, 0x7c, 0x6c, 0x76, 0x82, 0x77, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x6d, 0x94, 0x65, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6c, 0x09, 0x01, 0x00, 0x00, 0x04, 0xff, 0xff, 0xff, 0xfb, 0x00, 0x95, 0x51, 0x8a]
theorem m2v2Fn_93__sz_c20 : m2v2Fn_93__c20.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c20 : m2v2Fn_93__c20.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c20 : (m2v2Fn_93__c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b20 := by decide
def m2v2Fn_93__c21 : Array Opcode := #[.opSmallInt 5, .opInvoke, .opSmallInt 4, .opRoll, .opEqualVerify, .op2Drop, .opDrop, .opDepth, .opNot, .opVerify, .opSmallInt 1, .opEndIf, .opEndIf]
private def m2v2Fn_93__b21 : List UInt8 := [0x55, 0x8a, 0x54, 0x7a, 0x88, 0x6d, 0x75, 0x74, 0x91, 0x69, 0x51, 0x68, 0x68]
theorem m2v2Fn_93__sz_c21 : m2v2Fn_93__c21.size = 13 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__val_c21 : m2v2Fn_93__c21.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_93__enc_c21 : (m2v2Fn_93__c21.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_93__b21 := by decide
def m2v2Fn_93__t0_0 : Array Opcode := m2v2Fn_93__c0 ++ m2v2Fn_93__c1
theorem m2v2Fn_93__sz_t0_0 : m2v2Fn_93__t0_0.size = 80 := by simp [m2v2Fn_93__t0_0, m2v2Fn_93__sz_c0, m2v2Fn_93__sz_c1]
def m2v2Fn_93__t0_1 : Array Opcode := m2v2Fn_93__c2 ++ m2v2Fn_93__c3
theorem m2v2Fn_93__sz_t0_1 : m2v2Fn_93__t0_1.size = 80 := by simp [m2v2Fn_93__t0_1, m2v2Fn_93__sz_c2, m2v2Fn_93__sz_c3]
def m2v2Fn_93__t0_2 : Array Opcode := m2v2Fn_93__c4 ++ m2v2Fn_93__c5
theorem m2v2Fn_93__sz_t0_2 : m2v2Fn_93__t0_2.size = 80 := by simp [m2v2Fn_93__t0_2, m2v2Fn_93__sz_c4, m2v2Fn_93__sz_c5]
def m2v2Fn_93__t0_3 : Array Opcode := m2v2Fn_93__c6 ++ m2v2Fn_93__c7
theorem m2v2Fn_93__sz_t0_3 : m2v2Fn_93__t0_3.size = 80 := by simp [m2v2Fn_93__t0_3, m2v2Fn_93__sz_c6, m2v2Fn_93__sz_c7]
def m2v2Fn_93__t0_4 : Array Opcode := m2v2Fn_93__c8 ++ m2v2Fn_93__c9
theorem m2v2Fn_93__sz_t0_4 : m2v2Fn_93__t0_4.size = 80 := by simp [m2v2Fn_93__t0_4, m2v2Fn_93__sz_c8, m2v2Fn_93__sz_c9]
def m2v2Fn_93__t0_5 : Array Opcode := m2v2Fn_93__c10 ++ m2v2Fn_93__c11
theorem m2v2Fn_93__sz_t0_5 : m2v2Fn_93__t0_5.size = 80 := by simp [m2v2Fn_93__t0_5, m2v2Fn_93__sz_c10, m2v2Fn_93__sz_c11]
def m2v2Fn_93__t0_6 : Array Opcode := m2v2Fn_93__c12 ++ m2v2Fn_93__c13
theorem m2v2Fn_93__sz_t0_6 : m2v2Fn_93__t0_6.size = 80 := by simp [m2v2Fn_93__t0_6, m2v2Fn_93__sz_c12, m2v2Fn_93__sz_c13]
def m2v2Fn_93__t0_7 : Array Opcode := m2v2Fn_93__c14 ++ m2v2Fn_93__c15
theorem m2v2Fn_93__sz_t0_7 : m2v2Fn_93__t0_7.size = 80 := by simp [m2v2Fn_93__t0_7, m2v2Fn_93__sz_c14, m2v2Fn_93__sz_c15]
def m2v2Fn_93__t0_8 : Array Opcode := m2v2Fn_93__c16 ++ m2v2Fn_93__c17
theorem m2v2Fn_93__sz_t0_8 : m2v2Fn_93__t0_8.size = 80 := by simp [m2v2Fn_93__t0_8, m2v2Fn_93__sz_c16, m2v2Fn_93__sz_c17]
def m2v2Fn_93__t0_9 : Array Opcode := m2v2Fn_93__c18 ++ m2v2Fn_93__c19
theorem m2v2Fn_93__sz_t0_9 : m2v2Fn_93__t0_9.size = 80 := by simp [m2v2Fn_93__t0_9, m2v2Fn_93__sz_c18, m2v2Fn_93__sz_c19]
def m2v2Fn_93__t0_10 : Array Opcode := m2v2Fn_93__c20 ++ m2v2Fn_93__c21
theorem m2v2Fn_93__sz_t0_10 : m2v2Fn_93__t0_10.size = 53 := by simp [m2v2Fn_93__t0_10, m2v2Fn_93__sz_c20, m2v2Fn_93__sz_c21]
def m2v2Fn_93__t1_0 : Array Opcode := m2v2Fn_93__t0_0 ++ m2v2Fn_93__t0_1
theorem m2v2Fn_93__sz_t1_0 : m2v2Fn_93__t1_0.size = 160 := by simp [m2v2Fn_93__t1_0, m2v2Fn_93__sz_t0_0, m2v2Fn_93__sz_t0_1]
def m2v2Fn_93__t1_1 : Array Opcode := m2v2Fn_93__t0_2 ++ m2v2Fn_93__t0_3
theorem m2v2Fn_93__sz_t1_1 : m2v2Fn_93__t1_1.size = 160 := by simp [m2v2Fn_93__t1_1, m2v2Fn_93__sz_t0_2, m2v2Fn_93__sz_t0_3]
def m2v2Fn_93__t1_2 : Array Opcode := m2v2Fn_93__t0_4 ++ m2v2Fn_93__t0_5
theorem m2v2Fn_93__sz_t1_2 : m2v2Fn_93__t1_2.size = 160 := by simp [m2v2Fn_93__t1_2, m2v2Fn_93__sz_t0_4, m2v2Fn_93__sz_t0_5]
def m2v2Fn_93__t1_3 : Array Opcode := m2v2Fn_93__t0_6 ++ m2v2Fn_93__t0_7
theorem m2v2Fn_93__sz_t1_3 : m2v2Fn_93__t1_3.size = 160 := by simp [m2v2Fn_93__t1_3, m2v2Fn_93__sz_t0_6, m2v2Fn_93__sz_t0_7]
def m2v2Fn_93__t1_4 : Array Opcode := m2v2Fn_93__t0_8 ++ m2v2Fn_93__t0_9
theorem m2v2Fn_93__sz_t1_4 : m2v2Fn_93__t1_4.size = 160 := by simp [m2v2Fn_93__t1_4, m2v2Fn_93__sz_t0_8, m2v2Fn_93__sz_t0_9]
def m2v2Fn_93__t2_0 : Array Opcode := m2v2Fn_93__t1_0 ++ m2v2Fn_93__t1_1
theorem m2v2Fn_93__sz_t2_0 : m2v2Fn_93__t2_0.size = 320 := by simp [m2v2Fn_93__t2_0, m2v2Fn_93__sz_t1_0, m2v2Fn_93__sz_t1_1]
def m2v2Fn_93__t2_1 : Array Opcode := m2v2Fn_93__t1_2 ++ m2v2Fn_93__t1_3
theorem m2v2Fn_93__sz_t2_1 : m2v2Fn_93__t2_1.size = 320 := by simp [m2v2Fn_93__t2_1, m2v2Fn_93__sz_t1_2, m2v2Fn_93__sz_t1_3]
def m2v2Fn_93__t2_2 : Array Opcode := m2v2Fn_93__t1_4 ++ m2v2Fn_93__t0_10
theorem m2v2Fn_93__sz_t2_2 : m2v2Fn_93__t2_2.size = 213 := by simp [m2v2Fn_93__t2_2, m2v2Fn_93__sz_t1_4, m2v2Fn_93__sz_t0_10]
def m2v2Fn_93__t3_0 : Array Opcode := m2v2Fn_93__t2_0 ++ m2v2Fn_93__t2_1
theorem m2v2Fn_93__sz_t3_0 : m2v2Fn_93__t3_0.size = 640 := by simp [m2v2Fn_93__t3_0, m2v2Fn_93__sz_t2_0, m2v2Fn_93__sz_t2_1]
def m2v2FnOps_93 : Array Opcode := m2v2Fn_93__t3_0 ++ m2v2Fn_93__t2_2
theorem m2v2FnOps_93_size : m2v2FnOps_93.size = 853 := by simp [m2v2FnOps_93, m2v2Fn_93__sz_t3_0, m2v2Fn_93__sz_t2_2]
private theorem m2v2Fn_93__toList_eq : m2v2FnOps_93.toList = (m2v2Fn_93__c0.toList ++ m2v2Fn_93__c1.toList ++ m2v2Fn_93__c2.toList ++ m2v2Fn_93__c3.toList ++ m2v2Fn_93__c4.toList ++ m2v2Fn_93__c5.toList ++ m2v2Fn_93__c6.toList ++ m2v2Fn_93__c7.toList ++ m2v2Fn_93__c8.toList ++ m2v2Fn_93__c9.toList ++ m2v2Fn_93__c10.toList ++ m2v2Fn_93__c11.toList ++ m2v2Fn_93__c12.toList ++ m2v2Fn_93__c13.toList ++ m2v2Fn_93__c14.toList ++ m2v2Fn_93__c15.toList ++ m2v2Fn_93__c16.toList ++ m2v2Fn_93__c17.toList ++ m2v2Fn_93__c18.toList ++ m2v2Fn_93__c19.toList ++ m2v2Fn_93__c20.toList ++ m2v2Fn_93__c21.toList) := by
  simp only [m2v2FnOps_93, m2v2Fn_93__t3_0, m2v2Fn_93__t2_2, m2v2Fn_93__t2_1, m2v2Fn_93__t2_0, m2v2Fn_93__t1_4, m2v2Fn_93__t1_3, m2v2Fn_93__t1_2, m2v2Fn_93__t1_1, m2v2Fn_93__t1_0, m2v2Fn_93__t0_10, m2v2Fn_93__t0_9, m2v2Fn_93__t0_8, m2v2Fn_93__t0_7, m2v2Fn_93__t0_6, m2v2Fn_93__t0_5, m2v2Fn_93__t0_4, m2v2Fn_93__t0_3, m2v2Fn_93__t0_2, m2v2Fn_93__t0_1, m2v2Fn_93__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_93__body_eq : m2v2FnBody_93.data.toList = [m2v2Fn_93__b0, m2v2Fn_93__b1, m2v2Fn_93__b2, m2v2Fn_93__b3, m2v2Fn_93__b4, m2v2Fn_93__b5, m2v2Fn_93__b6, m2v2Fn_93__b7, m2v2Fn_93__b8, m2v2Fn_93__b9, m2v2Fn_93__b10, m2v2Fn_93__b11, m2v2Fn_93__b12, m2v2Fn_93__b13, m2v2Fn_93__b14, m2v2Fn_93__b15, m2v2Fn_93__b16, m2v2Fn_93__b17, m2v2Fn_93__b18, m2v2Fn_93__b19, m2v2Fn_93__b20, m2v2Fn_93__b21].flatten := by
  have h := p3EqChunkStreams_sound 1300 [] [m2v2FnBody_93.data.toList] [] [m2v2Fn_93__b0, m2v2Fn_93__b1, m2v2Fn_93__b2, m2v2Fn_93__b3, m2v2Fn_93__b4, m2v2Fn_93__b5, m2v2Fn_93__b6, m2v2Fn_93__b7, m2v2Fn_93__b8, m2v2Fn_93__b9, m2v2Fn_93__b10, m2v2Fn_93__b11, m2v2Fn_93__b12, m2v2Fn_93__b13, m2v2Fn_93__b14, m2v2Fn_93__b15, m2v2Fn_93__b16, m2v2Fn_93__b17, m2v2Fn_93__b18, m2v2Fn_93__b19, m2v2Fn_93__b20, m2v2Fn_93__b21] (by decide)
  simpa using h
private theorem m2v2Fn_93__val_all : m2v2FnOps_93.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_93__c0.toList ++ m2v2Fn_93__c1.toList ++ m2v2Fn_93__c2.toList ++ m2v2Fn_93__c3.toList ++ m2v2Fn_93__c4.toList ++ m2v2Fn_93__c5.toList ++ m2v2Fn_93__c6.toList ++ m2v2Fn_93__c7.toList ++ m2v2Fn_93__c8.toList ++ m2v2Fn_93__c9.toList ++ m2v2Fn_93__c10.toList ++ m2v2Fn_93__c11.toList ++ m2v2Fn_93__c12.toList ++ m2v2Fn_93__c13.toList ++ m2v2Fn_93__c14.toList ++ m2v2Fn_93__c15.toList ++ m2v2Fn_93__c16.toList ++ m2v2Fn_93__c17.toList ++ m2v2Fn_93__c18.toList ++ m2v2Fn_93__c19.toList ++ m2v2Fn_93__c20.toList ++ m2v2Fn_93__c21.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_93__val_c0, m2v2_toList_all_of_array_all m2v2Fn_93__val_c1, m2v2_toList_all_of_array_all m2v2Fn_93__val_c2, m2v2_toList_all_of_array_all m2v2Fn_93__val_c3, m2v2_toList_all_of_array_all m2v2Fn_93__val_c4, m2v2_toList_all_of_array_all m2v2Fn_93__val_c5, m2v2_toList_all_of_array_all m2v2Fn_93__val_c6, m2v2_toList_all_of_array_all m2v2Fn_93__val_c7, m2v2_toList_all_of_array_all m2v2Fn_93__val_c8, m2v2_toList_all_of_array_all m2v2Fn_93__val_c9, m2v2_toList_all_of_array_all m2v2Fn_93__val_c10, m2v2_toList_all_of_array_all m2v2Fn_93__val_c11, m2v2_toList_all_of_array_all m2v2Fn_93__val_c12, m2v2_toList_all_of_array_all m2v2Fn_93__val_c13, m2v2_toList_all_of_array_all m2v2Fn_93__val_c14, m2v2_toList_all_of_array_all m2v2Fn_93__val_c15, m2v2_toList_all_of_array_all m2v2Fn_93__val_c16, m2v2_toList_all_of_array_all m2v2Fn_93__val_c17, m2v2_toList_all_of_array_all m2v2Fn_93__val_c18, m2v2_toList_all_of_array_all m2v2Fn_93__val_c19, m2v2_toList_all_of_array_all m2v2Fn_93__val_c20, m2v2_toList_all_of_array_all m2v2Fn_93__val_c21, Bool.and_self]
  rw [m2v2Fn_93__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_93__enc_all : (m2v2FnOps_93.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_93__b0, m2v2Fn_93__b1, m2v2Fn_93__b2, m2v2Fn_93__b3, m2v2Fn_93__b4, m2v2Fn_93__b5, m2v2Fn_93__b6, m2v2Fn_93__b7, m2v2Fn_93__b8, m2v2Fn_93__b9, m2v2Fn_93__b10, m2v2Fn_93__b11, m2v2Fn_93__b12, m2v2Fn_93__b13, m2v2Fn_93__b14, m2v2Fn_93__b15, m2v2Fn_93__b16, m2v2Fn_93__b17, m2v2Fn_93__b18, m2v2Fn_93__b19, m2v2Fn_93__b20, m2v2Fn_93__b21].flatten := by
  have he0 : ((m2v2Fn_93__c0.toList ++ m2v2Fn_93__c1.toList ++ m2v2Fn_93__c2.toList ++ m2v2Fn_93__c3.toList ++ m2v2Fn_93__c4.toList ++ m2v2Fn_93__c5.toList ++ m2v2Fn_93__c6.toList ++ m2v2Fn_93__c7.toList ++ m2v2Fn_93__c8.toList ++ m2v2Fn_93__c9.toList ++ m2v2Fn_93__c10.toList ++ m2v2Fn_93__c11.toList ++ m2v2Fn_93__c12.toList ++ m2v2Fn_93__c13.toList ++ m2v2Fn_93__c14.toList ++ m2v2Fn_93__c15.toList ++ m2v2Fn_93__c16.toList ++ m2v2Fn_93__c17.toList ++ m2v2Fn_93__c18.toList ++ m2v2Fn_93__c19.toList ++ m2v2Fn_93__c20.toList ++ m2v2Fn_93__c21.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_93__b0 ++ m2v2Fn_93__b1 ++ m2v2Fn_93__b2 ++ m2v2Fn_93__b3 ++ m2v2Fn_93__b4 ++ m2v2Fn_93__b5 ++ m2v2Fn_93__b6 ++ m2v2Fn_93__b7 ++ m2v2Fn_93__b8 ++ m2v2Fn_93__b9 ++ m2v2Fn_93__b10 ++ m2v2Fn_93__b11 ++ m2v2Fn_93__b12 ++ m2v2Fn_93__b13 ++ m2v2Fn_93__b14 ++ m2v2Fn_93__b15 ++ m2v2Fn_93__b16 ++ m2v2Fn_93__b17 ++ m2v2Fn_93__b18 ++ m2v2Fn_93__b19 ++ m2v2Fn_93__b20 ++ m2v2Fn_93__b21) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_93__enc_c0, m2v2Fn_93__enc_c1, m2v2Fn_93__enc_c2, m2v2Fn_93__enc_c3, m2v2Fn_93__enc_c4, m2v2Fn_93__enc_c5, m2v2Fn_93__enc_c6, m2v2Fn_93__enc_c7, m2v2Fn_93__enc_c8, m2v2Fn_93__enc_c9, m2v2Fn_93__enc_c10, m2v2Fn_93__enc_c11, m2v2Fn_93__enc_c12, m2v2Fn_93__enc_c13, m2v2Fn_93__enc_c14, m2v2Fn_93__enc_c15, m2v2Fn_93__enc_c16, m2v2Fn_93__enc_c17, m2v2Fn_93__enc_c18, m2v2Fn_93__enc_c19, m2v2Fn_93__enc_c20, m2v2Fn_93__enc_c21]
  rw [m2v2Fn_93__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_93 : decodeBytecode m2v2FnBody_93 = some m2v2FnOps_93 := by
  have hval : m2v2FnOps_93.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_93__val_all
  have henc : m2v2FnBody_93.data.toList = (m2v2FnOps_93.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_93__body_eq, m2v2Fn_93__enc_all]
  exact decode_of_list_eq m2v2FnBody_93 m2v2FnOps_93 henc hval
def m2v2Fn_94__c0 : Array Opcode := #[.opInputIndex, .opSmallInt 6, .opNumEqual, .opIf, .opDepth, .opSmallInt 5, .opNumEqualVerify, .opSize, .push (.direct 2) (ByteArray.mk #[0xe0, 0x07]), .opNumEqualVerify, .opDrop, .opSize, .push (.direct 2) (ByteArray.mk #[0xc0, 0x05]), .opNumEqualVerify, .opDrop, .opDup, .opSha256, .push (.direct 32) (ByteArray.mk #[0xa5, 0x68, 0x4b, 0x84, 0xd2, 0xd1, 0x3a, 0x15, 0x5a, 0xac, 0x74, 0xa3, 0x25, 0x3c, 0xd2, 0x2b, 0x94, 0x5b, 0x8b, 0x1f, 0x40, 0x08, 0xdc, 0x5a, 0xcb, 0x40, 0xd4, 0x3b, 0x7d, 0x04, 0x78, 0xe2]), .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x82]), .opDefine, .push (.direct 1) (ByteArray.mk #[0x82]), .opInvoke, .opDup, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x0a]), .opNumEqualVerify, .opOver, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xf8, 0x00]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0xbc]), .opInvoke, .opFromAltStack, .opOver]
private def m2v2Fn_94__b0 : List UInt8 := [0xc0, 0x56, 0x9c, 0x63, 0x74, 0x55, 0x9d, 0x82, 0x02, 0xe0, 0x07, 0x9d, 0x75, 0x82, 0x02, 0xc0, 0x05, 0x9d, 0x75, 0x76, 0xa8, 0x20, 0xa5, 0x68, 0x4b, 0x84, 0xd2, 0xd1, 0x3a, 0x15, 0x5a, 0xac, 0x74, 0xa3, 0x25, 0x3c, 0xd2, 0x2b, 0x94, 0x5b, 0x8b, 0x1f, 0x40, 0x08, 0xdc, 0x5a, 0xcb, 0x40, 0xd4, 0x3b, 0x7d, 0x04, 0x78, 0xe2, 0x88, 0x01, 0x82, 0x89, 0x01, 0x82, 0x8a, 0x76, 0x82, 0x77, 0x02, 0xf0, 0x0a, 0x9d, 0x78, 0x82, 0x77, 0x02, 0xf8, 0x00, 0x9d, 0x01, 0xb9, 0x8a, 0x76, 0x01, 0xbc, 0x8a, 0x6c, 0x78]
theorem m2v2Fn_94__sz_c0 : m2v2Fn_94__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c0 : m2v2Fn_94__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c0 : (m2v2Fn_94__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b0 := by decide
def m2v2Fn_94__c1 : Array Opcode := #[.opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 11, .opSub, .push .op0 ByteArray.empty, .opMax, .opDup, .opNot, .opIf, .op2Drop, .opDrop, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x18]), .opNum2Bin, .opEqualVerify, .opElse, .opRot, .opDup, .opSize, .opNip, .opSmallInt 2, .opPick, .opSmallInt 2, .opLShiftNum, .opSub, .opSplit, .opNip, .push (.direct 9) (ByteArray.mk #[0x8b, 0xc9, 0xfb, 0x36, 0x13, 0x5a, 0x9d, 0xea, 0x00]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .push .op0 ByteArray.empty, .opToAltStack]
private def m2v2Fn_94__b1 : List UInt8 := [0x82, 0x77, 0x52, 0x8e, 0x5b, 0x94, 0x00, 0xa4, 0x76, 0x91, 0x63, 0x6d, 0x75, 0x52, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x00, 0x01, 0x18, 0x80, 0x88, 0x67, 0x7b, 0x76, 0x82, 0x77, 0x52, 0x79, 0x52, 0x8d, 0x94, 0x7f, 0x77, 0x09, 0x8b, 0xc9, 0xfb, 0x36, 0x13, 0x5a, 0x9d, 0xea, 0x00, 0x56, 0x01, 0x1a, 0x8a, 0x00, 0x6b]
theorem m2v2Fn_94__sz_c1 : m2v2Fn_94__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c1 : m2v2Fn_94__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c1 : (m2v2Fn_94__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b1 := by decide
def m2v2Fn_94__c2 : Array Opcode := #[.opSmallInt 6, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .push (.direct 9) (ByteArray.mk #[0x1e, 0x85, 0xab, 0x69, 0xfb, 0x2d, 0x23, 0x9c, 0x00]), .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 9, .opNum2Bin, .opFromAltStack, .opFromAltStack, .opRot, .opCat, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop, .op2Drop, .opDrop, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x9e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opFromAltStack, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 9]
private def m2v2Fn_94__b2 : List UInt8 := [0x56, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x01, 0x1b, 0x8a, 0x09, 0x1e, 0x85, 0xab, 0x69, 0xfb, 0x2d, 0x23, 0x9c, 0x00, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x59, 0x80, 0x6c, 0x6c, 0x7b, 0x7e, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d, 0x6d, 0x75, 0x52, 0x01, 0x9e, 0x8a, 0x01, 0x28, 0x8a, 0x6c, 0x4f, 0x6b, 0x65, 0x59]
theorem m2v2Fn_94__sz_c2 : m2v2Fn_94__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c2 : m2v2Fn_94__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c2 : (m2v2Fn_94__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b2 := by decide
def m2v2Fn_94__c3 : Array Opcode := #[.opSplit, .opToAltStack, .opBin2Num, .opSmallInt 6, .opSwap, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opBegin, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opUntil, .opDrop, .opDepth, .opSmallInt 5, .opSub, .opPick, .opSmallInt 11, .opDepth, .opSmallInt 3]
private def m2v2Fn_94__b3 : List UInt8 := [0x7f, 0x6b, 0x81, 0x56, 0x7c, 0x01, 0x2c, 0x8a, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x65, 0x6c, 0x76, 0x00, 0x9f, 0x66, 0x75, 0x74, 0x55, 0x94, 0x79, 0x5b, 0x74, 0x53]
theorem m2v2Fn_94__sz_c3 : m2v2Fn_94__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c3 : m2v2Fn_94__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c3 : (m2v2Fn_94__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b3 := by decide
def m2v2Fn_94__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x9d]), .opInvoke, .opSmallInt 4, .opSub, .opPick, .opToAltStack, .opRot, .opSmallInt 2, .opPick, .opAdd, .opRot, .opRot, .opDup, .opDup, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .opSmallInt 1, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opDup, .opSmallInt 5, .opPick, .opGreaterThanOrEqual, .opOver, .opSmallInt 7, .opPick, .opLessThan, .opBoolAnd, .opIf, .opSmallInt 4, .opPick, .opSub, .opSmallInt 5, .opAdd]
private def m2v2Fn_94__b4 : List UInt8 := [0x01, 0x9d, 0x8a, 0x54, 0x94, 0x79, 0x6b, 0x7b, 0x52, 0x79, 0x93, 0x7b, 0x7b, 0x76, 0x76, 0x00, 0x8a, 0x00, 0x65, 0x6c, 0x51, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x76, 0x55, 0x79, 0xa2, 0x78, 0x57, 0x79, 0x9f, 0x9a, 0x63, 0x54, 0x79, 0x94, 0x55, 0x93]
theorem m2v2Fn_94__sz_c4 : m2v2Fn_94__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c4 : m2v2Fn_94__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c4 : (m2v2Fn_94__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b4 := by decide
def m2v2Fn_94__c5 : Array Opcode := #[.opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opElse, .opDrop, .opEndIf, .opSwap, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .opFromAltStack, .opDup, .opSize, .opNip, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opToAltStack, .op2Drop, .opSub, .opBegin, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opFromAltStack, .opSmallInt 5]
private def m2v2Fn_94__b5 : List UInt8 := [0x79, 0x52, 0x79, 0x53, 0x8a, 0x93, 0x51, 0x8a, 0x67, 0x75, 0x68, 0x7c, 0x52, 0x79, 0x00, 0x8a, 0x7c, 0x6c, 0x76, 0x82, 0x77, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6b, 0x6d, 0x94, 0x65, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6c, 0x55]
theorem m2v2Fn_94__sz_c5 : m2v2Fn_94__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c5 : m2v2Fn_94__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c5 : (m2v2Fn_94__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b5 := by decide
def m2v2Fn_94__c6 : Array Opcode := #[.opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opEqualVerify, .op2Drop, .opEndIf, .opDup, .push (.direct 1) (ByteArray.mk #[0xb7]), .opInvoke, .opDrop, .opDup, .opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 7, .opMin, .opDup, .opSmallInt 2, .opLShiftNum, .opRot, .opSwap, .opSplit, .opDrop, .opOver, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opMul, .opSmallInt 4, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke, .push .op0 ByteArray.empty, .opOver, .opBegin, .opDup, .opSize]
private def m2v2Fn_94__b6 : List UInt8 := [0x8a, 0x55, 0x79, 0x01, 0x18, 0x7f, 0x75, 0x88, 0x6d, 0x68, 0x76, 0x01, 0xb7, 0x8a, 0x75, 0x76, 0x82, 0x77, 0x52, 0x8e, 0x57, 0xa3, 0x76, 0x52, 0x8d, 0x7b, 0x7c, 0x7f, 0x75, 0x78, 0x02, 0x90, 0x01, 0x95, 0x54, 0x7a, 0x7c, 0x01, 0xb2, 0x8a, 0x00, 0x78, 0x65, 0x76, 0x82]
theorem m2v2Fn_94__sz_c6 : m2v2Fn_94__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c6 : m2v2Fn_94__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c6 : (m2v2Fn_94__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b6 := by decide
def m2v2Fn_94__c7 : Array Opcode := #[.opNip, .opIf, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opSplit, .opSwap, .opSha256, .opRot, .opSwap, .opCat, .opSwap, .push .op0 ByteArray.empty, .opElse, .opSmallInt 1, .opEndIf, .opUntil, .opDrop, .opSmallInt 7, .opSmallInt 4, .opPick, .opSub, .opSmallInt 5, .opLShiftNum, .opDup, .opIf, .push .op0 ByteArray.empty, .opSwap, .opNum2Bin, .opCat, .opElse, .opDrop, .opEndIf, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opEqualVerify, .opElse, .opDepth, .opSmallInt 3]
private def m2v2Fn_94__b7 : List UInt8 := [0x77, 0x63, 0x02, 0x90, 0x01, 0x7f, 0x7c, 0xa8, 0x7b, 0x7c, 0x7e, 0x7c, 0x00, 0x67, 0x51, 0x68, 0x66, 0x75, 0x57, 0x54, 0x79, 0x94, 0x55, 0x8d, 0x76, 0x63, 0x00, 0x7c, 0x80, 0x7e, 0x67, 0x75, 0x68, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x77, 0x88, 0x67, 0x74, 0x53]
theorem m2v2Fn_94__sz_c7 : m2v2Fn_94__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c7 : m2v2Fn_94__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c7 : (m2v2Fn_94__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b7 := by decide
def m2v2Fn_94__c8 : Array Opcode := #[.opNumEqualVerify, .opSmallInt 2, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x0a]), .opNumEqualVerify, .opSmallInt 1, .opPick, .opSize, .opNip, .opSmallInt 2, .opNumEqualVerify, .opSmallInt 6, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xed, 0x0b]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x10, 0x0d]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x10, 0x0d]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x82]), .opDefine, .push (.direct 1) (ByteArray.mk #[0x82]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0xb9]), .opInvoke, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 5, .opLShiftNum, .opDup]
private def m2v2Fn_94__b8 : List UInt8 := [0x9d, 0x52, 0x79, 0x82, 0x77, 0x02, 0xf0, 0x0a, 0x9d, 0x51, 0x79, 0x82, 0x77, 0x52, 0x9d, 0x56, 0xca, 0x02, 0xed, 0x0b, 0x7f, 0x77, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0x10, 0x0d, 0x88, 0x02, 0x10, 0x0d, 0x7f, 0x75, 0x01, 0x82, 0x89, 0x01, 0x82, 0x8a, 0x01, 0xb9, 0x8a, 0x52, 0x7a, 0x01, 0x00, 0x7e, 0x81, 0x55, 0x8d, 0x76]
theorem m2v2Fn_94__sz_c8 : m2v2Fn_94__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c8 : m2v2Fn_94__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c8 : (m2v2Fn_94__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b8 := by decide
def m2v2Fn_94__c9 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xc0, 0x1b]), .opMin, .opDup, .opToAltStack, .opSub, .opToAltStack, .opSwap, .push (.direct 2) (ByteArray.mk #[0xc0, 0x1b]), .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opToAltStack, .opSmallInt 6, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x00, 0x19]), .opSplit, .opNip, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0xc0, 0x05]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xc0, 0x05]), .opSplit, .opDrop, .push (.direct 2) (ByteArray.mk #[0xc0, 0x05]), .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opToAltStack, .opDup]
private def m2v2Fn_94__b9 : List UInt8 := [0x02, 0xc0, 0x1b, 0xa3, 0x76, 0x6b, 0x94, 0x6b, 0x7c, 0x02, 0xc0, 0x1b, 0x6c, 0x6c, 0x7c, 0x6b, 0x01, 0x34, 0x8a, 0x6b, 0x56, 0xca, 0x02, 0x00, 0x19, 0x7f, 0x77, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0xc0, 0x05, 0x88, 0x02, 0xc0, 0x05, 0x7f, 0x75, 0x02, 0xc0, 0x05, 0x6c, 0x6c, 0x7c, 0x6b, 0x01, 0x34, 0x8a, 0x6c, 0x7c, 0x6b, 0x6b, 0x76]
theorem m2v2Fn_94__sz_c9 : m2v2Fn_94__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c9 : m2v2Fn_94__c9.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c9 : (m2v2Fn_94__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b9 := by decide
def m2v2Fn_94__c10 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0xb7]), .opInvoke, .opDrop, .opDup, .opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 7, .opSub, .push .op0 ByteArray.empty, .opMax, .opDup, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opMul, .opSmallInt 4, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0xb2]), .opInvoke, .push .op0 ByteArray.empty, .opOver, .opBegin, .opDup, .opSize, .opNip, .opIf, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opSplit, .opSwap, .opSha256, .opRot, .opSwap, .opCat, .opSwap, .push .op0 ByteArray.empty, .opElse, .opSmallInt 1, .opEndIf, .opUntil]
private def m2v2Fn_94__b10 : List UInt8 := [0x01, 0xb7, 0x8a, 0x75, 0x76, 0x82, 0x77, 0x52, 0x8e, 0x57, 0x94, 0x00, 0xa4, 0x76, 0x02, 0x90, 0x01, 0x95, 0x54, 0x7a, 0x7c, 0x01, 0xb2, 0x8a, 0x00, 0x78, 0x65, 0x76, 0x82, 0x77, 0x63, 0x02, 0x90, 0x01, 0x7f, 0x7c, 0xa8, 0x7b, 0x7c, 0x7e, 0x7c, 0x00, 0x67, 0x51, 0x68, 0x66]
theorem m2v2Fn_94__sz_c10 : m2v2Fn_94__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c10 : m2v2Fn_94__c10.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c10 : (m2v2Fn_94__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b10 := by decide
def m2v2Fn_94__c11 : Array Opcode := #[.opDrop, .push (.direct 1) (ByteArray.mk #[0x97]), .opInvoke, .opNip, .opSmallInt 4, .opPick, .opSize, .opNip, .opSmallInt 2, .opRShiftNum, .opSmallInt 7, .opMin, .opSmallInt 5, .opLShiftNum, .opSplit, .opDrop, .opSwap, .opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opToAltStack, .opSwap, .opSmallInt 4, .opSplit, .opToAltStack, .opSwap, .opCat, .opCat, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop, .opSmallInt 4]
private def m2v2Fn_94__b11 : List UInt8 := [0x75, 0x01, 0x97, 0x8a, 0x77, 0x54, 0x79, 0x82, 0x77, 0x52, 0x8e, 0x57, 0xa3, 0x55, 0x8d, 0x7f, 0x75, 0x7c, 0x7e, 0x00, 0x54, 0x79, 0x7b, 0x65, 0x01, 0x20, 0x7f, 0x6b, 0x7c, 0x54, 0x7f, 0x6b, 0x7c, 0x7e, 0x7e, 0x6c, 0x6c, 0x82, 0x91, 0x66, 0x6d, 0x54]
theorem m2v2Fn_94__sz_c11 : m2v2Fn_94__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c11 : m2v2Fn_94__c11.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c11 : (m2v2Fn_94__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b11 := by decide
def m2v2Fn_94__c12 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .push (.direct 1) (ByteArray.mk #[0x95]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opRot, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opSmallInt 2, .opRoll, .opDup, .opSize, .opNip, .opSmallInt 3, .opPick, .opSmallInt 2, .opLShiftNum, .opSub, .opSplit, .opNip, .opSwap, .opEndIf, .opSmallInt 2, .opPick, .opNot, .opIf, .op2Drop, .op2Drop, .opSmallInt 1, .opElse, .opSmallInt 2, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSplit]
private def m2v2Fn_94__b12 : List UInt8 := [0x79, 0x01, 0x20, 0x01, 0x95, 0x8a, 0x01, 0x17, 0x7b, 0x6c, 0x6c, 0x52, 0x01, 0x31, 0x8a, 0x52, 0x7a, 0x76, 0x82, 0x77, 0x53, 0x79, 0x52, 0x8d, 0x94, 0x7f, 0x77, 0x7c, 0x68, 0x52, 0x79, 0x91, 0x63, 0x6d, 0x6d, 0x51, 0x67, 0x52, 0x7a, 0x75, 0x52, 0x7a, 0x02, 0x20, 0x01, 0x7f]
theorem m2v2Fn_94__sz_c12 : m2v2Fn_94__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c12 : m2v2Fn_94__c12.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c12 : (m2v2Fn_94__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b12 := by decide
def m2v2Fn_94__c13 : Array Opcode := #[.opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .opToAltStack, .op1Negate, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91, 0x00]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opSmallInt 7, .opPick, .opBegin, .opSmallInt 4, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .push (.direct 9) (ByteArray.mk #[0x34, 0xce, 0x0d, 0x4b, 0xe5, 0xf1, 0xa4, 0x9a, 0x00]), .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opSwap, .opToAltStack, .opSize, .opNot, .opUntil, .opDrop, .op2Drop, .op2Drop, .op2Drop, .opNip, .push .op0 ByteArray.empty, .opSwap, .opBegin]
private def m2v2Fn_94__b13 : List UInt8 := [0x77, 0x01, 0x60, 0x7f, 0x75, 0x6b, 0x4f, 0x6b, 0x09, 0xd9, 0x75, 0xe6, 0x38, 0x3f, 0x85, 0xf3, 0x91, 0x00, 0x56, 0x01, 0x1a, 0x8a, 0x57, 0x79, 0x65, 0x54, 0x7f, 0x6b, 0x01, 0x00, 0x7e, 0x81, 0x01, 0x1b, 0x8a, 0x09, 0x34, 0xce, 0x0d, 0x4b, 0xe5, 0xf1, 0xa4, 0x9a, 0x00, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x7c, 0x6b, 0x82, 0x91, 0x66, 0x75, 0x6d, 0x6d, 0x6d, 0x77, 0x00, 0x7c, 0x65]
theorem m2v2Fn_94__sz_c13 : m2v2Fn_94__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c13 : m2v2Fn_94__c13.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c13 : (m2v2Fn_94__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b13 := by decide
def m2v2Fn_94__c14 : Array Opcode := #[.opSize, .push (.direct 2) (ByteArray.mk #[0x90, 0x01]), .opSub, .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opDrop, .opFromAltStack, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 7, .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .op1Negate, .opToAltStack, .opBegin, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opToAltStack, .opSmallInt 6]
private def m2v2Fn_94__b14 : List UInt8 := [0x82, 0x02, 0x90, 0x01, 0x94, 0x7f, 0x02, 0x80, 0x01, 0x7f, 0x75, 0x6c, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x75, 0x6c, 0x65, 0x01, 0x18, 0x7f, 0x6b, 0x01, 0x16, 0x8a, 0x57, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x4f, 0x6b, 0x65, 0x5d, 0x7a, 0x5d, 0x7a, 0x01, 0x30, 0x8a, 0x6b, 0x56]
theorem m2v2Fn_94__sz_c14 : m2v2Fn_94__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c14 : m2v2Fn_94__c14.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c14 : (m2v2Fn_94__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b14 := by decide
def m2v2Fn_94__c15 : Array Opcode := #[.opInvoke, .opFromAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opToAltStack, .opToAltStack, .opSmallInt 12, .opPick, .opSize, .opNip, .opNot, .opUntil, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 2, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x99, 0x15]), .push (.direct 1) (ByteArray.mk #[0xa7]), .opInvoke, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xb4, 0x13]), .push (.direct 1) (ByteArray.mk #[0xa7]), .opInvoke, .opCat, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def m2v2Fn_94__b15 : List UInt8 := [0x8a, 0x6c, 0x7c, 0x6b, 0x7c, 0x6b, 0x7c, 0x6b, 0x6b, 0x5c, 0x79, 0x82, 0x77, 0x91, 0x66, 0x65, 0x75, 0x74, 0x91, 0x66, 0x52, 0xca, 0x02, 0x99, 0x15, 0x01, 0xa7, 0x8a, 0x00, 0xca, 0x02, 0xb4, 0x13, 0x01, 0xa7, 0x8a, 0x7e, 0x01, 0x25, 0x8a, 0x65, 0x6c, 0x01, 0x26, 0x8a, 0x6c, 0x6c, 0x6c]
theorem m2v2Fn_94__sz_c15 : m2v2Fn_94__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c15 : m2v2Fn_94__c15.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c15 : (m2v2Fn_94__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b15 := by decide
def m2v2Fn_94__c16 : Array Opcode := #[.opSmallInt 6, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00]), .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opRot, .opNumEqualVerify, .opNumEqualVerify, .opFromAltStack, .opDup, .push .op0 ByteArray.empty, .opLessThan, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opBegin, .opRot, .opDrop, .opSwap, .opDrop, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opDepth, .opNot, .opVerify, .opSmallInt 1, .opEndIf]
private def m2v2Fn_94__b16 : List UInt8 := [0x56, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x01, 0x14, 0x8a, 0x53, 0x7a, 0x9d, 0x7b, 0x9d, 0x9d, 0x6c, 0x76, 0x00, 0x9f, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x02, 0x80, 0x00, 0x65, 0x7b, 0x75, 0x7c, 0x75, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x74, 0x91, 0x69, 0x51, 0x68]
theorem m2v2Fn_94__sz_c16 : m2v2Fn_94__c16.size = 39 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__val_c16 : m2v2Fn_94__c16.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2Fn_94__enc_c16 : (m2v2Fn_94__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2Fn_94__b16 := by decide
def m2v2Fn_94__t0_0 : Array Opcode := m2v2Fn_94__c0 ++ m2v2Fn_94__c1
theorem m2v2Fn_94__sz_t0_0 : m2v2Fn_94__t0_0.size = 80 := by simp [m2v2Fn_94__t0_0, m2v2Fn_94__sz_c0, m2v2Fn_94__sz_c1]
def m2v2Fn_94__t0_1 : Array Opcode := m2v2Fn_94__c2 ++ m2v2Fn_94__c3
theorem m2v2Fn_94__sz_t0_1 : m2v2Fn_94__t0_1.size = 80 := by simp [m2v2Fn_94__t0_1, m2v2Fn_94__sz_c2, m2v2Fn_94__sz_c3]
def m2v2Fn_94__t0_2 : Array Opcode := m2v2Fn_94__c4 ++ m2v2Fn_94__c5
theorem m2v2Fn_94__sz_t0_2 : m2v2Fn_94__t0_2.size = 80 := by simp [m2v2Fn_94__t0_2, m2v2Fn_94__sz_c4, m2v2Fn_94__sz_c5]
def m2v2Fn_94__t0_3 : Array Opcode := m2v2Fn_94__c6 ++ m2v2Fn_94__c7
theorem m2v2Fn_94__sz_t0_3 : m2v2Fn_94__t0_3.size = 80 := by simp [m2v2Fn_94__t0_3, m2v2Fn_94__sz_c6, m2v2Fn_94__sz_c7]
def m2v2Fn_94__t0_4 : Array Opcode := m2v2Fn_94__c8 ++ m2v2Fn_94__c9
theorem m2v2Fn_94__sz_t0_4 : m2v2Fn_94__t0_4.size = 80 := by simp [m2v2Fn_94__t0_4, m2v2Fn_94__sz_c8, m2v2Fn_94__sz_c9]
def m2v2Fn_94__t0_5 : Array Opcode := m2v2Fn_94__c10 ++ m2v2Fn_94__c11
theorem m2v2Fn_94__sz_t0_5 : m2v2Fn_94__t0_5.size = 80 := by simp [m2v2Fn_94__t0_5, m2v2Fn_94__sz_c10, m2v2Fn_94__sz_c11]
def m2v2Fn_94__t0_6 : Array Opcode := m2v2Fn_94__c12 ++ m2v2Fn_94__c13
theorem m2v2Fn_94__sz_t0_6 : m2v2Fn_94__t0_6.size = 80 := by simp [m2v2Fn_94__t0_6, m2v2Fn_94__sz_c12, m2v2Fn_94__sz_c13]
def m2v2Fn_94__t0_7 : Array Opcode := m2v2Fn_94__c14 ++ m2v2Fn_94__c15
theorem m2v2Fn_94__sz_t0_7 : m2v2Fn_94__t0_7.size = 80 := by simp [m2v2Fn_94__t0_7, m2v2Fn_94__sz_c14, m2v2Fn_94__sz_c15]
def m2v2Fn_94__t1_0 : Array Opcode := m2v2Fn_94__t0_0 ++ m2v2Fn_94__t0_1
theorem m2v2Fn_94__sz_t1_0 : m2v2Fn_94__t1_0.size = 160 := by simp [m2v2Fn_94__t1_0, m2v2Fn_94__sz_t0_0, m2v2Fn_94__sz_t0_1]
def m2v2Fn_94__t1_1 : Array Opcode := m2v2Fn_94__t0_2 ++ m2v2Fn_94__t0_3
theorem m2v2Fn_94__sz_t1_1 : m2v2Fn_94__t1_1.size = 160 := by simp [m2v2Fn_94__t1_1, m2v2Fn_94__sz_t0_2, m2v2Fn_94__sz_t0_3]
def m2v2Fn_94__t1_2 : Array Opcode := m2v2Fn_94__t0_4 ++ m2v2Fn_94__t0_5
theorem m2v2Fn_94__sz_t1_2 : m2v2Fn_94__t1_2.size = 160 := by simp [m2v2Fn_94__t1_2, m2v2Fn_94__sz_t0_4, m2v2Fn_94__sz_t0_5]
def m2v2Fn_94__t1_3 : Array Opcode := m2v2Fn_94__t0_6 ++ m2v2Fn_94__t0_7
theorem m2v2Fn_94__sz_t1_3 : m2v2Fn_94__t1_3.size = 160 := by simp [m2v2Fn_94__t1_3, m2v2Fn_94__sz_t0_6, m2v2Fn_94__sz_t0_7]
def m2v2Fn_94__t2_0 : Array Opcode := m2v2Fn_94__t1_0 ++ m2v2Fn_94__t1_1
theorem m2v2Fn_94__sz_t2_0 : m2v2Fn_94__t2_0.size = 320 := by simp [m2v2Fn_94__t2_0, m2v2Fn_94__sz_t1_0, m2v2Fn_94__sz_t1_1]
def m2v2Fn_94__t2_1 : Array Opcode := m2v2Fn_94__t1_2 ++ m2v2Fn_94__t1_3
theorem m2v2Fn_94__sz_t2_1 : m2v2Fn_94__t2_1.size = 320 := by simp [m2v2Fn_94__t2_1, m2v2Fn_94__sz_t1_2, m2v2Fn_94__sz_t1_3]
def m2v2Fn_94__t3_0 : Array Opcode := m2v2Fn_94__t2_0 ++ m2v2Fn_94__t2_1
theorem m2v2Fn_94__sz_t3_0 : m2v2Fn_94__t3_0.size = 640 := by simp [m2v2Fn_94__t3_0, m2v2Fn_94__sz_t2_0, m2v2Fn_94__sz_t2_1]
def m2v2FnOps_94 : Array Opcode := m2v2Fn_94__t3_0 ++ m2v2Fn_94__c16
theorem m2v2FnOps_94_size : m2v2FnOps_94.size = 679 := by simp [m2v2FnOps_94, m2v2Fn_94__sz_t3_0, m2v2Fn_94__sz_c16]
private theorem m2v2Fn_94__toList_eq : m2v2FnOps_94.toList = (m2v2Fn_94__c0.toList ++ m2v2Fn_94__c1.toList ++ m2v2Fn_94__c2.toList ++ m2v2Fn_94__c3.toList ++ m2v2Fn_94__c4.toList ++ m2v2Fn_94__c5.toList ++ m2v2Fn_94__c6.toList ++ m2v2Fn_94__c7.toList ++ m2v2Fn_94__c8.toList ++ m2v2Fn_94__c9.toList ++ m2v2Fn_94__c10.toList ++ m2v2Fn_94__c11.toList ++ m2v2Fn_94__c12.toList ++ m2v2Fn_94__c13.toList ++ m2v2Fn_94__c14.toList ++ m2v2Fn_94__c15.toList ++ m2v2Fn_94__c16.toList) := by
  simp only [m2v2FnOps_94, m2v2Fn_94__t3_0, m2v2Fn_94__t2_1, m2v2Fn_94__t2_0, m2v2Fn_94__t1_3, m2v2Fn_94__t1_2, m2v2Fn_94__t1_1, m2v2Fn_94__t1_0, m2v2Fn_94__t0_7, m2v2Fn_94__t0_6, m2v2Fn_94__t0_5, m2v2Fn_94__t0_4, m2v2Fn_94__t0_3, m2v2Fn_94__t0_2, m2v2Fn_94__t0_1, m2v2Fn_94__t0_0, Array.toList_append, List.append_assoc]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 120000 in
private theorem m2v2Fn_94__body_eq : m2v2FnBody_94.data.toList = [m2v2Fn_94__b0, m2v2Fn_94__b1, m2v2Fn_94__b2, m2v2Fn_94__b3, m2v2Fn_94__b4, m2v2Fn_94__b5, m2v2Fn_94__b6, m2v2Fn_94__b7, m2v2Fn_94__b8, m2v2Fn_94__b9, m2v2Fn_94__b10, m2v2Fn_94__b11, m2v2Fn_94__b12, m2v2Fn_94__b13, m2v2Fn_94__b14, m2v2Fn_94__b15, m2v2Fn_94__b16].flatten := by
  have h := p3EqChunkStreams_sound 1077 [] [m2v2FnBody_94.data.toList] [] [m2v2Fn_94__b0, m2v2Fn_94__b1, m2v2Fn_94__b2, m2v2Fn_94__b3, m2v2Fn_94__b4, m2v2Fn_94__b5, m2v2Fn_94__b6, m2v2Fn_94__b7, m2v2Fn_94__b8, m2v2Fn_94__b9, m2v2Fn_94__b10, m2v2Fn_94__b11, m2v2Fn_94__b12, m2v2Fn_94__b13, m2v2Fn_94__b14, m2v2Fn_94__b15, m2v2Fn_94__b16] (by decide)
  simpa using h
private theorem m2v2Fn_94__val_all : m2v2FnOps_94.toList.all validOpEncoding = true := by
  have hv0 : (m2v2Fn_94__c0.toList ++ m2v2Fn_94__c1.toList ++ m2v2Fn_94__c2.toList ++ m2v2Fn_94__c3.toList ++ m2v2Fn_94__c4.toList ++ m2v2Fn_94__c5.toList ++ m2v2Fn_94__c6.toList ++ m2v2Fn_94__c7.toList ++ m2v2Fn_94__c8.toList ++ m2v2Fn_94__c9.toList ++ m2v2Fn_94__c10.toList ++ m2v2Fn_94__c11.toList ++ m2v2Fn_94__c12.toList ++ m2v2Fn_94__c13.toList ++ m2v2Fn_94__c14.toList ++ m2v2Fn_94__c15.toList ++ m2v2Fn_94__c16.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2Fn_94__val_c0, m2v2_toList_all_of_array_all m2v2Fn_94__val_c1, m2v2_toList_all_of_array_all m2v2Fn_94__val_c2, m2v2_toList_all_of_array_all m2v2Fn_94__val_c3, m2v2_toList_all_of_array_all m2v2Fn_94__val_c4, m2v2_toList_all_of_array_all m2v2Fn_94__val_c5, m2v2_toList_all_of_array_all m2v2Fn_94__val_c6, m2v2_toList_all_of_array_all m2v2Fn_94__val_c7, m2v2_toList_all_of_array_all m2v2Fn_94__val_c8, m2v2_toList_all_of_array_all m2v2Fn_94__val_c9, m2v2_toList_all_of_array_all m2v2Fn_94__val_c10, m2v2_toList_all_of_array_all m2v2Fn_94__val_c11, m2v2_toList_all_of_array_all m2v2Fn_94__val_c12, m2v2_toList_all_of_array_all m2v2Fn_94__val_c13, m2v2_toList_all_of_array_all m2v2Fn_94__val_c14, m2v2_toList_all_of_array_all m2v2Fn_94__val_c15, m2v2_toList_all_of_array_all m2v2Fn_94__val_c16, Bool.and_self]
  rw [m2v2Fn_94__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2Fn_94__enc_all : (m2v2FnOps_94.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2Fn_94__b0, m2v2Fn_94__b1, m2v2Fn_94__b2, m2v2Fn_94__b3, m2v2Fn_94__b4, m2v2Fn_94__b5, m2v2Fn_94__b6, m2v2Fn_94__b7, m2v2Fn_94__b8, m2v2Fn_94__b9, m2v2Fn_94__b10, m2v2Fn_94__b11, m2v2Fn_94__b12, m2v2Fn_94__b13, m2v2Fn_94__b14, m2v2Fn_94__b15, m2v2Fn_94__b16].flatten := by
  have he0 : ((m2v2Fn_94__c0.toList ++ m2v2Fn_94__c1.toList ++ m2v2Fn_94__c2.toList ++ m2v2Fn_94__c3.toList ++ m2v2Fn_94__c4.toList ++ m2v2Fn_94__c5.toList ++ m2v2Fn_94__c6.toList ++ m2v2Fn_94__c7.toList ++ m2v2Fn_94__c8.toList ++ m2v2Fn_94__c9.toList ++ m2v2Fn_94__c10.toList ++ m2v2Fn_94__c11.toList ++ m2v2Fn_94__c12.toList ++ m2v2Fn_94__c13.toList ++ m2v2Fn_94__c14.toList ++ m2v2Fn_94__c15.toList ++ m2v2Fn_94__c16.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2Fn_94__b0 ++ m2v2Fn_94__b1 ++ m2v2Fn_94__b2 ++ m2v2Fn_94__b3 ++ m2v2Fn_94__b4 ++ m2v2Fn_94__b5 ++ m2v2Fn_94__b6 ++ m2v2Fn_94__b7 ++ m2v2Fn_94__b8 ++ m2v2Fn_94__b9 ++ m2v2Fn_94__b10 ++ m2v2Fn_94__b11 ++ m2v2Fn_94__b12 ++ m2v2Fn_94__b13 ++ m2v2Fn_94__b14 ++ m2v2Fn_94__b15 ++ m2v2Fn_94__b16) := by
    simp only [List.map_append, List.flatten_append, m2v2Fn_94__enc_c0, m2v2Fn_94__enc_c1, m2v2Fn_94__enc_c2, m2v2Fn_94__enc_c3, m2v2Fn_94__enc_c4, m2v2Fn_94__enc_c5, m2v2Fn_94__enc_c6, m2v2Fn_94__enc_c7, m2v2Fn_94__enc_c8, m2v2Fn_94__enc_c9, m2v2Fn_94__enc_c10, m2v2Fn_94__enc_c11, m2v2Fn_94__enc_c12, m2v2Fn_94__enc_c13, m2v2Fn_94__enc_c14, m2v2Fn_94__enc_c15, m2v2Fn_94__enc_c16]
  rw [m2v2Fn_94__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2FnBody_94 : decodeBytecode m2v2FnBody_94 = some m2v2FnOps_94 := by
  have hval : m2v2FnOps_94.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2Fn_94__val_all
  have henc : m2v2FnBody_94.data.toList = (m2v2FnOps_94.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2Fn_94__body_eq, m2v2Fn_94__enc_all]
  exact decode_of_list_eq m2v2FnBody_94 m2v2FnOps_94 henc hval
end CashVM.WhirM2Blake3V2Decode
