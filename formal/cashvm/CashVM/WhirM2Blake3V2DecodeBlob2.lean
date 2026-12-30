import CashVM.WhirM2Blake3V2Decode
import CashVM.WhirM2Blake3V2BytesAux

namespace CashVM.WhirM2Blake3V2Decode
set_option maxRecDepth 20000
open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes CashVM.WhirM2Blake3V2Bytes

def m2v2B2FnOps_0 : Array Opcode := #[.opOver, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_0 : decodeBytecode m2v2B2FnBody_0 = some m2v2B2FnOps_0 :=
  m2v2_decode_direct_small m2v2B2FnBody_0 m2v2B2FnOps_0 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_0_size : m2v2B2FnOps_0.size = 4 := rfl
def m2v2B2FnOps_1 : Array Opcode := #[.opSmallInt 8, .opInvoke, .opAdd, .opSmallInt 6, .opLShiftNum]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_1 : decodeBytecode m2v2B2FnBody_1 = some m2v2B2FnOps_1 :=
  m2v2_decode_direct_small m2v2B2FnBody_1 m2v2B2FnOps_1 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_1_size : m2v2B2FnOps_1.size = 5 := rfl
def m2v2B2FnOps_2 : Array Opcode := #[.opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_2 : decodeBytecode m2v2B2FnBody_2 = some m2v2B2FnOps_2 :=
  m2v2_decode_direct_small m2v2B2FnBody_2 m2v2B2FnOps_2 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_2_size : m2v2B2FnOps_2.size = 5 := rfl
def m2v2B2FnOps_3 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_3 : decodeBytecode m2v2B2FnBody_3 = some m2v2B2FnOps_3 :=
  m2v2_decode_direct_small m2v2B2FnBody_3 m2v2B2FnOps_3 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_3_size : m2v2B2FnOps_3.size = 4 := rfl
def m2v2B2FnOps_4 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_4 : decodeBytecode m2v2B2FnBody_4 = some m2v2B2FnOps_4 :=
  m2v2_decode_direct_small m2v2B2FnBody_4 m2v2B2FnOps_4 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_4_size : m2v2B2FnOps_4.size = 4 := rfl
def m2v2B2FnOps_5 : Array Opcode := #[.opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_5 : decodeBytecode m2v2B2FnBody_5 = some m2v2B2FnOps_5 :=
  m2v2_decode_direct_small m2v2B2FnBody_5 m2v2B2FnOps_5 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_5_size : m2v2B2FnOps_5.size = 4 := rfl
def m2v2B2FnOps_6 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x9e, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_6 : decodeBytecode m2v2B2FnBody_6 = some m2v2B2FnOps_6 :=
  m2v2_decode_direct_small m2v2B2FnBody_6 m2v2B2FnOps_6 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_6_size : m2v2B2FnOps_6.size = 4 := rfl
def m2v2B2FnOps_7 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_7 : decodeBytecode m2v2B2FnBody_7 = some m2v2B2FnOps_7 :=
  m2v2_decode_direct_small m2v2B2FnBody_7 m2v2B2FnOps_7 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_7_size : m2v2B2FnOps_7.size = 4 := rfl
def m2v2B2FnOps_8 : Array Opcode := #[.opLShiftNum, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 2, .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_8 : decodeBytecode m2v2B2FnBody_8 = some m2v2B2FnOps_8 :=
  m2v2_decode_direct_small m2v2B2FnBody_8 m2v2B2FnOps_8 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_8_size : m2v2B2FnOps_8.size = 6 := rfl
def m2v2B2FnOps_9 : Array Opcode := #[.opDrop, .opNip, .opCat, .push (.direct 1) (ByteArray.mk #[0x7a]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_9 : decodeBytecode m2v2B2FnBody_9 = some m2v2B2FnOps_9 :=
  m2v2_decode_direct_small m2v2B2FnBody_9 m2v2B2FnOps_9 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_9_size : m2v2B2FnOps_9.size = 5 := rfl
def m2v2B2FnOps_10 : Array Opcode := #[.opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 8, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_10 : decodeBytecode m2v2B2FnBody_10 = some m2v2B2FnOps_10 :=
  m2v2_decode_direct_small m2v2B2FnBody_10 m2v2B2FnOps_10 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_10_size : m2v2B2FnOps_10.size = 4 := rfl
def m2v2B2FnOps_11 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .opSmallInt 1, .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_11 : decodeBytecode m2v2B2FnBody_11 = some m2v2B2FnOps_11 :=
  m2v2_decode_direct_small m2v2B2FnBody_11 m2v2B2FnOps_11 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_11_size : m2v2B2FnOps_11.size = 5 := rfl
def m2v2B2FnOps_12 : Array Opcode := #[.opSmallInt 8, .opInvoke, .opSmallInt 3, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_12 : decodeBytecode m2v2B2FnBody_12 = some m2v2B2FnOps_12 :=
  m2v2_decode_direct_small m2v2B2FnBody_12 m2v2B2FnOps_12 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_12_size : m2v2B2FnOps_12.size = 4 := rfl
def m2v2B2FnOps_13 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_13 : decodeBytecode m2v2B2FnBody_13 = some m2v2B2FnOps_13 :=
  m2v2_decode_direct_small m2v2B2FnBody_13 m2v2B2FnOps_13 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_13_size : m2v2B2FnOps_13.size = 4 := rfl
def m2v2B2FnOps_14 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_14 : decodeBytecode m2v2B2FnBody_14 = some m2v2B2FnOps_14 :=
  m2v2_decode_direct_small m2v2B2FnBody_14 m2v2B2FnOps_14 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_14_size : m2v2B2FnOps_14.size = 6 := rfl
def m2v2B2FnOps_15 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opLShiftNum, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_15 : decodeBytecode m2v2B2FnBody_15 = some m2v2B2FnOps_15 :=
  m2v2_decode_direct_small m2v2B2FnBody_15 m2v2B2FnOps_15 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_15_size : m2v2B2FnOps_15.size = 9 := rfl
def m2v2B2FnOps_16 : Array Opcode := #[.opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_16 : decodeBytecode m2v2B2FnBody_16 = some m2v2B2FnOps_16 :=
  m2v2_decode_direct_small m2v2B2FnBody_16 m2v2B2FnOps_16 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_16_size : m2v2B2FnOps_16.size = 5 := rfl
def m2v2B2FnOps_17 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_17 : decodeBytecode m2v2B2FnBody_17 = some m2v2B2FnOps_17 :=
  m2v2_decode_direct_small m2v2B2FnBody_17 m2v2B2FnOps_17 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_17_size : m2v2B2FnOps_17.size = 7 := rfl
def m2v2B2FnOps_18 : Array Opcode := #[.opPick, .opSmallInt 16, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_18 : decodeBytecode m2v2B2FnBody_18 = some m2v2B2FnOps_18 :=
  m2v2_decode_direct_small m2v2B2FnBody_18 m2v2B2FnOps_18 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_18_size : m2v2B2FnOps_18.size = 3 := rfl
def m2v2B2FnOps_19 : Array Opcode := #[.opPick, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_19 : decodeBytecode m2v2B2FnBody_19 = some m2v2B2FnOps_19 :=
  m2v2_decode_direct_small m2v2B2FnBody_19 m2v2B2FnOps_19 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_19_size : m2v2B2FnOps_19.size = 4 := rfl
def m2v2B2FnOps_20 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_20 : decodeBytecode m2v2B2FnBody_20 = some m2v2B2FnOps_20 :=
  m2v2_decode_direct_small m2v2B2FnBody_20 m2v2B2FnOps_20 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_20_size : m2v2B2FnOps_20.size = 6 := rfl
def m2v2B2FnOps_21 : Array Opcode := #[.opPick, .opSmallInt 3, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_21 : decodeBytecode m2v2B2FnBody_21 = some m2v2B2FnOps_21 :=
  m2v2_decode_direct_small m2v2B2FnBody_21 m2v2B2FnOps_21 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_21_size : m2v2B2FnOps_21.size = 6 := rfl
def m2v2B2FnOps_22 : Array Opcode := #[.opPick, .opSmallInt 3, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_22 : decodeBytecode m2v2B2FnBody_22 = some m2v2B2FnOps_22 :=
  m2v2_decode_direct_small m2v2B2FnBody_22 m2v2B2FnOps_22 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_22_size : m2v2B2FnOps_22.size = 6 := rfl
def m2v2B2FnOps_23 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .opSmallInt 1, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_23 : decodeBytecode m2v2B2FnBody_23 = some m2v2B2FnOps_23 :=
  m2v2_decode_direct_small m2v2B2FnBody_23 m2v2B2FnOps_23 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_23_size : m2v2B2FnOps_23.size = 9 := rfl
def m2v2B2FnOps_24 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xa1, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_24 : decodeBytecode m2v2B2FnBody_24 = some m2v2B2FnOps_24 :=
  m2v2_decode_direct_small m2v2B2FnBody_24 m2v2B2FnOps_24 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_24_size : m2v2B2FnOps_24.size = 2 := rfl
def m2v2B2FnOps_25 : Array Opcode := #[.opLShiftNum, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_25 : decodeBytecode m2v2B2FnBody_25 = some m2v2B2FnOps_25 :=
  m2v2_decode_direct_small m2v2B2FnBody_25 m2v2B2FnOps_25 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_25_size : m2v2B2FnOps_25.size = 4 := rfl
def m2v2B2FnOps_26 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_26 : decodeBytecode m2v2B2FnBody_26 = some m2v2B2FnOps_26 :=
  m2v2_decode_direct_small m2v2B2FnBody_26 m2v2B2FnOps_26 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_26_size : m2v2B2FnOps_26.size = 4 := rfl
def m2v2B2FnOps_27 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_27 : decodeBytecode m2v2B2FnBody_27 = some m2v2B2FnOps_27 :=
  m2v2_decode_direct_small m2v2B2FnBody_27 m2v2B2FnOps_27 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_27_size : m2v2B2FnOps_27.size = 4 := rfl
def m2v2B2FnOps_28 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_28 : decodeBytecode m2v2B2FnBody_28 = some m2v2B2FnOps_28 :=
  m2v2_decode_direct_small m2v2B2FnBody_28 m2v2B2FnOps_28 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_28_size : m2v2B2FnOps_28.size = 6 := rfl
def m2v2B2FnOps_29 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_29 : decodeBytecode m2v2B2FnBody_29 = some m2v2B2FnOps_29 :=
  m2v2_decode_direct_small m2v2B2FnBody_29 m2v2B2FnOps_29 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_29_size : m2v2B2FnOps_29.size = 10 := rfl
def m2v2B2FnOps_30 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_30 : decodeBytecode m2v2B2FnBody_30 = some m2v2B2FnOps_30 :=
  m2v2_decode_direct_small m2v2B2FnBody_30 m2v2B2FnOps_30 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_30_size : m2v2B2FnOps_30.size = 4 := rfl
def m2v2B2FnOps_31 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_31 : decodeBytecode m2v2B2FnBody_31 = some m2v2B2FnOps_31 :=
  m2v2_decode_direct_small m2v2B2FnBody_31 m2v2B2FnOps_31 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_31_size : m2v2B2FnOps_31.size = 4 := rfl
def m2v2B2FnOps_32 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_32 : decodeBytecode m2v2B2FnBody_32 = some m2v2B2FnOps_32 :=
  m2v2_decode_direct_small m2v2B2FnBody_32 m2v2B2FnOps_32 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_32_size : m2v2B2FnOps_32.size = 4 := rfl
def m2v2B2FnOps_33 : Array Opcode := #[.opMul, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_33 : decodeBytecode m2v2B2FnBody_33 = some m2v2B2FnOps_33 :=
  m2v2_decode_direct_small m2v2B2FnBody_33 m2v2B2FnOps_33 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_33_size : m2v2B2FnOps_33.size = 4 := rfl
def m2v2B2FnOps_34 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_34 : decodeBytecode m2v2B2FnBody_34 = some m2v2B2FnOps_34 :=
  m2v2_decode_direct_small m2v2B2FnBody_34 m2v2B2FnOps_34 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_34_size : m2v2B2FnOps_34.size = 4 := rfl
def m2v2B2FnOps_35 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_35 : decodeBytecode m2v2B2FnBody_35 = some m2v2B2FnOps_35 :=
  m2v2_decode_direct_small m2v2B2FnBody_35 m2v2B2FnOps_35 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_35_size : m2v2B2FnOps_35.size = 4 := rfl
def m2v2B2FnOps_36 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_36 : decodeBytecode m2v2B2FnBody_36 = some m2v2B2FnOps_36 :=
  m2v2_decode_direct_small m2v2B2FnBody_36 m2v2B2FnOps_36 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_36_size : m2v2B2FnOps_36.size = 4 := rfl
def m2v2B2FnOps_37 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_37 : decodeBytecode m2v2B2FnBody_37 = some m2v2B2FnOps_37 :=
  m2v2_decode_direct_small m2v2B2FnBody_37 m2v2B2FnOps_37 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_37_size : m2v2B2FnOps_37.size = 4 := rfl
def m2v2B2FnOps_38 : Array Opcode := #[.opPick, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x00]), .opMul, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_38 : decodeBytecode m2v2B2FnBody_38 = some m2v2B2FnOps_38 :=
  m2v2_decode_direct_small m2v2B2FnBody_38 m2v2B2FnOps_38 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_38_size : m2v2B2FnOps_38.size = 6 := rfl
def m2v2B2FnOps_39 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x7b]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_39 : decodeBytecode m2v2B2FnBody_39 = some m2v2B2FnOps_39 :=
  m2v2_decode_direct_small m2v2B2FnBody_39 m2v2B2FnOps_39 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_39_size : m2v2B2FnOps_39.size = 4 := rfl
def m2v2B2FnOps_40 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 2) (ByteArray.mk #[0x99, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_40 : decodeBytecode m2v2B2FnBody_40 = some m2v2B2FnOps_40 :=
  m2v2_decode_direct_small m2v2B2FnBody_40 m2v2B2FnOps_40 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_40_size : m2v2B2FnOps_40.size = 5 := rfl
def m2v2B2FnOps_41 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 2) (ByteArray.mk #[0x98, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_41 : decodeBytecode m2v2B2FnBody_41 = some m2v2B2FnOps_41 :=
  m2v2_decode_direct_small m2v2B2FnBody_41 m2v2B2FnOps_41 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_41_size : m2v2B2FnOps_41.size = 5 := rfl
def m2v2B2FnOps_42 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .push (.direct 2) (ByteArray.mk #[0x97, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_42 : decodeBytecode m2v2B2FnBody_42 = some m2v2B2FnOps_42 :=
  m2v2_decode_direct_small m2v2B2FnBody_42 m2v2B2FnOps_42 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_42_size : m2v2B2FnOps_42.size = 5 := rfl
def m2v2B2FnOps_43 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_43 : decodeBytecode m2v2B2FnBody_43 = some m2v2B2FnOps_43 :=
  m2v2_decode_direct_small m2v2B2FnBody_43 m2v2B2FnOps_43 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_43_size : m2v2B2FnOps_43.size = 10 := rfl
def m2v2B2FnOps_44 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x7c]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_44 : decodeBytecode m2v2B2FnBody_44 = some m2v2B2FnOps_44 :=
  m2v2_decode_direct_small m2v2B2FnBody_44 m2v2B2FnOps_44 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_44_size : m2v2B2FnOps_44.size = 7 := rfl
def m2v2B2FnOps_45 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_45 : decodeBytecode m2v2B2FnBody_45 = some m2v2B2FnOps_45 :=
  m2v2_decode_direct_small m2v2B2FnBody_45 m2v2B2FnOps_45 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_45_size : m2v2B2FnOps_45.size = 5 := rfl
def m2v2B2FnOps_46 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opSmallInt 1, .opLShiftNum, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_46 : decodeBytecode m2v2B2FnBody_46 = some m2v2B2FnOps_46 :=
  m2v2_decode_direct_small m2v2B2FnBody_46 m2v2B2FnOps_46 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_46_size : m2v2B2FnOps_46.size = 11 := rfl
def m2v2B2FnOps_47 : Array Opcode := #[.opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_47 : decodeBytecode m2v2B2FnBody_47 = some m2v2B2FnOps_47 :=
  m2v2_decode_direct_small m2v2B2FnBody_47 m2v2B2FnOps_47 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_47_size : m2v2B2FnOps_47.size = 9 := rfl
def m2v2B2FnOps_48 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_48 : decodeBytecode m2v2B2FnBody_48 = some m2v2B2FnOps_48 :=
  m2v2_decode_direct_small m2v2B2FnBody_48 m2v2B2FnOps_48 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_48_size : m2v2B2FnOps_48.size = 13 := rfl
def m2v2B2FnOps_49 : Array Opcode := #[.opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_49 : decodeBytecode m2v2B2FnBody_49 = some m2v2B2FnOps_49 :=
  m2v2_decode_direct_small m2v2B2FnBody_49 m2v2B2FnOps_49 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_49_size : m2v2B2FnOps_49.size = 9 := rfl
def m2v2B2FnOps_50 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opAdd, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opAdd, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opAdd, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x6b]), .opSmallInt 15, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_50 : decodeBytecode m2v2B2FnBody_50 = some m2v2B2FnOps_50 :=
  m2v2_decode_direct_small m2v2B2FnBody_50 m2v2B2FnOps_50 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_50_size : m2v2B2FnOps_50.size = 22 := rfl
def m2v2B2FnOps_51 : Array Opcode := #[.opPick, .opSmallInt 3, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x96, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_51 : decodeBytecode m2v2B2FnBody_51 = some m2v2B2FnOps_51 :=
  m2v2_decode_direct_small m2v2B2FnBody_51 m2v2B2FnOps_51 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_51_size : m2v2B2FnOps_51.size = 8 := rfl
def m2v2B2FnOps_52 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_52 : decodeBytecode m2v2B2FnBody_52 = some m2v2B2FnOps_52 :=
  m2v2_decode_direct_small m2v2B2FnBody_52 m2v2B2FnOps_52 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_52_size : m2v2B2FnOps_52.size = 12 := rfl
def m2v2B2FnOps_53 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_53 : decodeBytecode m2v2B2FnBody_53 = some m2v2B2FnOps_53 :=
  m2v2_decode_direct_small m2v2B2FnBody_53 m2v2B2FnOps_53 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_53_size : m2v2B2FnOps_53.size = 12 := rfl
def m2v2B2FnOps_54 : Array Opcode := #[.opPick, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .push (.direct 1) (ByteArray.mk #[0x79]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x79]), .opInvoke, .opCat, .opBin2Num]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_54 : decodeBytecode m2v2B2FnBody_54 = some m2v2B2FnOps_54 :=
  m2v2_decode_direct_small m2v2B2FnBody_54 m2v2B2FnOps_54 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_54_size : m2v2B2FnOps_54.size = 12 := rfl
def m2v2B2FnOps_55 : Array Opcode := #[.opSmallInt 16, .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 3, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_55 : decodeBytecode m2v2B2FnBody_55 = some m2v2B2FnOps_55 :=
  m2v2_decode_direct_small m2v2B2FnBody_55 m2v2B2FnOps_55 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_55_size : m2v2B2FnOps_55.size = 6 := rfl
def m2v2B2FnOps_56 : Array Opcode := #[.opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_56 : decodeBytecode m2v2B2FnBody_56 = some m2v2B2FnOps_56 :=
  m2v2_decode_direct_small m2v2B2FnBody_56 m2v2B2FnOps_56 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_56_size : m2v2B2FnOps_56.size = 16 := rfl
def m2v2B2FnOps_57 : Array Opcode := #[.opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 2) (ByteArray.mk #[0x9e, 0x00]), .opPick]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_57 : decodeBytecode m2v2B2FnBody_57 = some m2v2B2FnOps_57 :=
  m2v2_decode_direct_small m2v2B2FnBody_57 m2v2B2FnOps_57 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_57_size : m2v2B2FnOps_57.size = 16 := rfl
def m2v2B2FnOps_58 : Array Opcode := #[.opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_58 : decodeBytecode m2v2B2FnBody_58 = some m2v2B2FnOps_58 :=
  m2v2_decode_direct_small m2v2B2FnBody_58 m2v2B2FnOps_58 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_58_size : m2v2B2FnOps_58.size = 5 := rfl
def m2v2B2FnOps_59 : Array Opcode := #[.opSwap, .opSmallInt 2, .opInvoke, .opAdd, .opSwap, .opSub, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_59 : decodeBytecode m2v2B2FnBody_59 = some m2v2B2FnOps_59 :=
  m2v2_decode_direct_small m2v2B2FnBody_59 m2v2B2FnOps_59 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_59_size : m2v2B2FnOps_59.size = 8 := rfl
def m2v2B2FnOps_60 : Array Opcode := #[.opSwap, .opSmallInt 2, .opInvoke, .opAdd, .opSwap, .opSub]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_60 : decodeBytecode m2v2B2FnBody_60 = some m2v2B2FnOps_60 :=
  m2v2_decode_direct_small m2v2B2FnBody_60 m2v2B2FnOps_60 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_60_size : m2v2B2FnOps_60.size = 6 := rfl
def m2v2B2FnOps_61 : Array Opcode := #[.opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_61 : decodeBytecode m2v2B2FnBody_61 = some m2v2B2FnOps_61 :=
  m2v2_decode_direct_small m2v2B2FnBody_61 m2v2B2FnOps_61 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_61_size : m2v2B2FnOps_61.size = 3 := rfl
def m2v2B2FnOps_62 : Array Opcode := #[.opSmallInt 2, .opInvoke, .op1Add, .opSwap, .opSub, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_62 : decodeBytecode m2v2B2FnBody_62 = some m2v2B2FnOps_62 :=
  m2v2_decode_direct_small m2v2B2FnBody_62 m2v2B2FnOps_62 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_62_size : m2v2B2FnOps_62.size = 7 := rfl
def m2v2B2FnOps_63 : Array Opcode := #[.opSmallInt 3, .opInvoke, .push (.direct 51) (ByteArray.mk #[0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f, 0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f, 0x10, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x2f, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x0f]), .opSwap, .opSub, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_63 : decodeBytecode m2v2B2FnBody_63 = some m2v2B2FnOps_63 :=
  m2v2_decode_direct_small m2v2B2FnBody_63 m2v2B2FnOps_63 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_63_size : m2v2B2FnOps_63.size = 8 := rfl
def m2v2B2FnOps_64 : Array Opcode := #[.opSmallInt 3, .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_64 : decodeBytecode m2v2B2FnBody_64 = some m2v2B2FnOps_64 :=
  m2v2_decode_direct_small m2v2B2FnBody_64 m2v2B2FnOps_64 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_64_size : m2v2B2FnOps_64.size = 10 := rfl
def m2v2B2Fn_65__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opMul, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opSmallInt 7, .opLShiftNum, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat]
private def m2v2B2Fn_65__b0 : List UInt8 := [0x01, 0x18, 0x95, 0x7f, 0x77, 0x01, 0x78, 0x7f, 0x75, 0x01, 0x60, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x57, 0x8d, 0x7c, 0x01, 0x48, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e]
theorem m2v2B2Fn_65__sz_c0 : m2v2B2Fn_65__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__val_c0 : m2v2B2Fn_65__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__enc_c0 : (m2v2B2Fn_65__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_65__b0 := by decide
def m2v2B2Fn_65__c1 : Array Opcode := #[.opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opRot, .opAdd, .opSmallInt 7, .opLShiftNum, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opRot, .opAdd, .opSmallInt 6, .opLShiftNum, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 8]
private def m2v2B2Fn_65__b1 : List UInt8 := [0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x7b, 0x93, 0x57, 0x8d, 0x7c, 0x01, 0x30, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x7b, 0x93, 0x56, 0x8d, 0x7c, 0x01, 0x18, 0x7f, 0x58]
theorem m2v2B2Fn_65__sz_c1 : m2v2B2Fn_65__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__val_c1 : m2v2B2Fn_65__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__enc_c1 : (m2v2B2Fn_65__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_65__b1 := by decide
def m2v2B2Fn_65__c2 : Array Opcode := #[.opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opRot, .opAdd, .opSmallInt 6, .opLShiftNum, .opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opAdd, .opSmallInt 1]
private def m2v2B2Fn_65__b2 : List UInt8 := [0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x7b, 0x93, 0x56, 0x8d, 0x7c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x93, 0x51]
theorem m2v2B2Fn_65__sz_c2 : m2v2B2Fn_65__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__val_c2 : m2v2B2Fn_65__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__enc_c2 : (m2v2B2Fn_65__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_65__b2 := by decide
def m2v2B2Fn_65__c3 : Array Opcode := #[.opInvoke]
private def m2v2B2Fn_65__b3 : List UInt8 := [0x8a]
theorem m2v2B2Fn_65__sz_c3 : m2v2B2Fn_65__c3.size = 1 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__val_c3 : m2v2B2Fn_65__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__enc_c3 : (m2v2B2Fn_65__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_65__b3 := by decide
def m2v2B2Fn_65__t0_0 : Array Opcode := m2v2B2Fn_65__c0 ++ m2v2B2Fn_65__c1
theorem m2v2B2Fn_65__sz_t0_0 : m2v2B2Fn_65__t0_0.size = 80 := by simp [m2v2B2Fn_65__t0_0, m2v2B2Fn_65__sz_c0, m2v2B2Fn_65__sz_c1]
def m2v2B2Fn_65__t0_1 : Array Opcode := m2v2B2Fn_65__c2 ++ m2v2B2Fn_65__c3
theorem m2v2B2Fn_65__sz_t0_1 : m2v2B2Fn_65__t0_1.size = 41 := by simp [m2v2B2Fn_65__t0_1, m2v2B2Fn_65__sz_c2, m2v2B2Fn_65__sz_c3]
def m2v2B2FnOps_65 : Array Opcode := m2v2B2Fn_65__t0_0 ++ m2v2B2Fn_65__t0_1
theorem m2v2B2FnOps_65_size : m2v2B2FnOps_65.size = 121 := by simp [m2v2B2FnOps_65, m2v2B2Fn_65__sz_t0_0, m2v2B2Fn_65__sz_t0_1]
private theorem m2v2B2Fn_65__toList_eq : m2v2B2FnOps_65.toList = (m2v2B2Fn_65__c0.toList ++ m2v2B2Fn_65__c1.toList ++ m2v2B2Fn_65__c2.toList ++ m2v2B2Fn_65__c3.toList) := by
  simp only [m2v2B2FnOps_65, m2v2B2Fn_65__t0_1, m2v2B2Fn_65__t0_0, Array.toList_append, List.append_assoc]
private def m2v2B2Fn_65BEqRem_0 : List UInt8 := []
private def m2v2B2Fn_65BEqLG_0 : List (List UInt8) := [m2v2B2FnBody_65_k0.toList, m2v2B2FnBody_65_k1.toList, m2v2B2FnBody_65_k2.toList, m2v2B2FnBody_65_k3.toList]
private def m2v2B2Fn_65BEqRG_0 : List (List UInt8) := [m2v2B2Fn_65__b0, m2v2B2Fn_65__b1, m2v2B2Fn_65__b2, m2v2B2Fn_65__b3]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_65BEqGM_0 : m2v2B2Fn_65BEqRem_0 ++ m2v2B2Fn_65BEqLG_0.flatten = m2v2B2Fn_65BEqRG_0.flatten := by
  have h := p3EqChunkStreams_sound 322 m2v2B2Fn_65BEqRem_0 m2v2B2Fn_65BEqLG_0 [] m2v2B2Fn_65BEqRG_0 (by decide)
  simpa [List.flatten_append] using h
private theorem m2v2B2Fn_65__be_match : (m2v2B2Fn_65BEqLG_0).flatten = (m2v2B2Fn_65BEqRG_0).flatten := by
  simpa [m2v2B2Fn_65BEqRem_0] using m2v2B2Fn_65BEqGM_0
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__l_eq : [m2v2B2FnBody_65_k0.toList, m2v2B2FnBody_65_k1.toList, m2v2B2FnBody_65_k2.toList, m2v2B2FnBody_65_k3.toList] = (m2v2B2Fn_65BEqLG_0) := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_65__r_eq : [m2v2B2Fn_65__b0, m2v2B2Fn_65__b1, m2v2B2Fn_65__b2, m2v2B2Fn_65__b3] = (m2v2B2Fn_65BEqRG_0) := rfl
private theorem m2v2B2Fn_65__body_eq : m2v2B2FnBody_65.data.toList = [m2v2B2Fn_65__b0, m2v2B2Fn_65__b1, m2v2B2Fn_65__b2, m2v2B2Fn_65__b3].flatten := by
  rw [m2v2B2FnBody_65_toList_eq, m2v2B2Fn_65__l_eq, m2v2B2Fn_65__r_eq]; exact m2v2B2Fn_65__be_match
private theorem m2v2B2Fn_65__val_all : m2v2B2FnOps_65.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B2Fn_65__c0.toList ++ m2v2B2Fn_65__c1.toList ++ m2v2B2Fn_65__c2.toList ++ m2v2B2Fn_65__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B2Fn_65__val_c0, m2v2_toList_all_of_array_all m2v2B2Fn_65__val_c1, m2v2_toList_all_of_array_all m2v2B2Fn_65__val_c2, m2v2_toList_all_of_array_all m2v2B2Fn_65__val_c3, Bool.and_self]
  rw [m2v2B2Fn_65__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B2Fn_65__enc_all : (m2v2B2FnOps_65.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B2Fn_65__b0, m2v2B2Fn_65__b1, m2v2B2Fn_65__b2, m2v2B2Fn_65__b3].flatten := by
  have he0 : ((m2v2B2Fn_65__c0.toList ++ m2v2B2Fn_65__c1.toList ++ m2v2B2Fn_65__c2.toList ++ m2v2B2Fn_65__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B2Fn_65__b0 ++ m2v2B2Fn_65__b1 ++ m2v2B2Fn_65__b2 ++ m2v2B2Fn_65__b3) := by
    simp only [List.map_append, List.flatten_append, m2v2B2Fn_65__enc_c0, m2v2B2Fn_65__enc_c1, m2v2B2Fn_65__enc_c2, m2v2B2Fn_65__enc_c3]
  rw [m2v2B2Fn_65__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B2FnBody_65 : decodeBytecode m2v2B2FnBody_65 = some m2v2B2FnOps_65 := by
  have hval : m2v2B2FnOps_65.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B2Fn_65__val_all
  have henc : m2v2B2FnBody_65.data.toList = (m2v2B2FnOps_65.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B2Fn_65__body_eq, m2v2B2Fn_65__enc_all]
  exact decode_of_list_eq m2v2B2FnBody_65 m2v2B2FnOps_65 henc hval
def m2v2B2Fn_66__c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opMul, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opSmallInt 6, .opLShiftNum, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat]
private def m2v2B2Fn_66__b0 : List UInt8 := [0x01, 0x18, 0x95, 0x7f, 0x77, 0x01, 0x78, 0x7f, 0x75, 0x01, 0x60, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x56, 0x8d, 0x7c, 0x01, 0x48, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e]
theorem m2v2B2Fn_66__sz_c0 : m2v2B2Fn_66__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__val_c0 : m2v2B2Fn_66__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__enc_c0 : (m2v2B2Fn_66__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_66__b0 := by decide
def m2v2B2Fn_66__c1 : Array Opcode := #[.opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opRot, .opAdd, .opSmallInt 6, .opLShiftNum, .opSwap, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opRot, .opAdd, .opSmallInt 7, .opLShiftNum, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 8]
private def m2v2B2Fn_66__b1 : List UInt8 := [0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x7b, 0x93, 0x56, 0x8d, 0x7c, 0x01, 0x30, 0x7f, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x7b, 0x93, 0x57, 0x8d, 0x7c, 0x01, 0x18, 0x7f, 0x58]
theorem m2v2B2Fn_66__sz_c1 : m2v2B2Fn_66__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__val_c1 : m2v2B2Fn_66__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__enc_c1 : (m2v2B2Fn_66__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_66__b1 := by decide
def m2v2B2Fn_66__c2 : Array Opcode := #[.opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opRot, .opAdd, .opSmallInt 7, .opLShiftNum, .opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .opAdd, .opSmallInt 1]
private def m2v2B2Fn_66__b2 : List UInt8 := [0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x7b, 0x93, 0x57, 0x8d, 0x7c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x93, 0x51]
theorem m2v2B2Fn_66__sz_c2 : m2v2B2Fn_66__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__val_c2 : m2v2B2Fn_66__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__enc_c2 : (m2v2B2Fn_66__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_66__b2 := by decide
def m2v2B2Fn_66__c3 : Array Opcode := #[.opInvoke]
private def m2v2B2Fn_66__b3 : List UInt8 := [0x8a]
theorem m2v2B2Fn_66__sz_c3 : m2v2B2Fn_66__c3.size = 1 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__val_c3 : m2v2B2Fn_66__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__enc_c3 : (m2v2B2Fn_66__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_66__b3 := by decide
def m2v2B2Fn_66__t0_0 : Array Opcode := m2v2B2Fn_66__c0 ++ m2v2B2Fn_66__c1
theorem m2v2B2Fn_66__sz_t0_0 : m2v2B2Fn_66__t0_0.size = 80 := by simp [m2v2B2Fn_66__t0_0, m2v2B2Fn_66__sz_c0, m2v2B2Fn_66__sz_c1]
def m2v2B2Fn_66__t0_1 : Array Opcode := m2v2B2Fn_66__c2 ++ m2v2B2Fn_66__c3
theorem m2v2B2Fn_66__sz_t0_1 : m2v2B2Fn_66__t0_1.size = 41 := by simp [m2v2B2Fn_66__t0_1, m2v2B2Fn_66__sz_c2, m2v2B2Fn_66__sz_c3]
def m2v2B2FnOps_66 : Array Opcode := m2v2B2Fn_66__t0_0 ++ m2v2B2Fn_66__t0_1
theorem m2v2B2FnOps_66_size : m2v2B2FnOps_66.size = 121 := by simp [m2v2B2FnOps_66, m2v2B2Fn_66__sz_t0_0, m2v2B2Fn_66__sz_t0_1]
private theorem m2v2B2Fn_66__toList_eq : m2v2B2FnOps_66.toList = (m2v2B2Fn_66__c0.toList ++ m2v2B2Fn_66__c1.toList ++ m2v2B2Fn_66__c2.toList ++ m2v2B2Fn_66__c3.toList) := by
  simp only [m2v2B2FnOps_66, m2v2B2Fn_66__t0_1, m2v2B2Fn_66__t0_0, Array.toList_append, List.append_assoc]
private def m2v2B2Fn_66BEqRem_0 : List UInt8 := []
private def m2v2B2Fn_66BEqLG_0 : List (List UInt8) := [m2v2B2FnBody_66_k0.toList, m2v2B2FnBody_66_k1.toList, m2v2B2FnBody_66_k2.toList, m2v2B2FnBody_66_k3.toList]
private def m2v2B2Fn_66BEqRG_0 : List (List UInt8) := [m2v2B2Fn_66__b0, m2v2B2Fn_66__b1, m2v2B2Fn_66__b2, m2v2B2Fn_66__b3]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_66BEqGM_0 : m2v2B2Fn_66BEqRem_0 ++ m2v2B2Fn_66BEqLG_0.flatten = m2v2B2Fn_66BEqRG_0.flatten := by
  have h := p3EqChunkStreams_sound 322 m2v2B2Fn_66BEqRem_0 m2v2B2Fn_66BEqLG_0 [] m2v2B2Fn_66BEqRG_0 (by decide)
  simpa [List.flatten_append] using h
private theorem m2v2B2Fn_66__be_match : (m2v2B2Fn_66BEqLG_0).flatten = (m2v2B2Fn_66BEqRG_0).flatten := by
  simpa [m2v2B2Fn_66BEqRem_0] using m2v2B2Fn_66BEqGM_0
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__l_eq : [m2v2B2FnBody_66_k0.toList, m2v2B2FnBody_66_k1.toList, m2v2B2FnBody_66_k2.toList, m2v2B2FnBody_66_k3.toList] = (m2v2B2Fn_66BEqLG_0) := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_66__r_eq : [m2v2B2Fn_66__b0, m2v2B2Fn_66__b1, m2v2B2Fn_66__b2, m2v2B2Fn_66__b3] = (m2v2B2Fn_66BEqRG_0) := rfl
private theorem m2v2B2Fn_66__body_eq : m2v2B2FnBody_66.data.toList = [m2v2B2Fn_66__b0, m2v2B2Fn_66__b1, m2v2B2Fn_66__b2, m2v2B2Fn_66__b3].flatten := by
  rw [m2v2B2FnBody_66_toList_eq, m2v2B2Fn_66__l_eq, m2v2B2Fn_66__r_eq]; exact m2v2B2Fn_66__be_match
private theorem m2v2B2Fn_66__val_all : m2v2B2FnOps_66.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B2Fn_66__c0.toList ++ m2v2B2Fn_66__c1.toList ++ m2v2B2Fn_66__c2.toList ++ m2v2B2Fn_66__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B2Fn_66__val_c0, m2v2_toList_all_of_array_all m2v2B2Fn_66__val_c1, m2v2_toList_all_of_array_all m2v2B2Fn_66__val_c2, m2v2_toList_all_of_array_all m2v2B2Fn_66__val_c3, Bool.and_self]
  rw [m2v2B2Fn_66__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B2Fn_66__enc_all : (m2v2B2FnOps_66.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B2Fn_66__b0, m2v2B2Fn_66__b1, m2v2B2Fn_66__b2, m2v2B2Fn_66__b3].flatten := by
  have he0 : ((m2v2B2Fn_66__c0.toList ++ m2v2B2Fn_66__c1.toList ++ m2v2B2Fn_66__c2.toList ++ m2v2B2Fn_66__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B2Fn_66__b0 ++ m2v2B2Fn_66__b1 ++ m2v2B2Fn_66__b2 ++ m2v2B2Fn_66__b3) := by
    simp only [List.map_append, List.flatten_append, m2v2B2Fn_66__enc_c0, m2v2B2Fn_66__enc_c1, m2v2B2Fn_66__enc_c2, m2v2B2Fn_66__enc_c3]
  rw [m2v2B2Fn_66__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B2FnBody_66 : decodeBytecode m2v2B2FnBody_66 = some m2v2B2FnOps_66 := by
  have hval : m2v2B2FnOps_66.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B2Fn_66__val_all
  have henc : m2v2B2FnBody_66.data.toList = (m2v2B2FnOps_66.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B2Fn_66__body_eq, m2v2B2Fn_66__enc_all]
  exact decode_of_list_eq m2v2B2FnBody_66 m2v2B2FnOps_66 henc hval
def m2v2B2Fn_67__c0 : Array Opcode := #[.opToAltStack, .opOver, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opOver, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opDup, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSmallInt 5]
private def m2v2B2Fn_67__b0 : List UInt8 := [0x6b, 0x78, 0x01, 0x3c, 0x8a, 0x78, 0x01, 0x3c, 0x8a, 0x6e, 0x00, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8a, 0x75, 0x01, 0x48, 0x8a, 0x00, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x76, 0x01, 0x3c, 0x8a, 0x52, 0x79, 0x01, 0x48, 0x8a, 0x53, 0x79, 0x01, 0x48, 0x8a, 0x54, 0x79, 0x01, 0x48, 0x8a, 0x55]
theorem m2v2B2Fn_67__sz_c0 : m2v2B2Fn_67__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_67__val_c0 : m2v2B2Fn_67__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_67__enc_c0 : (m2v2B2Fn_67__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_67__b0 := by decide
def m2v2B2Fn_67__c1 : Array Opcode := #[.opPick, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def m2v2B2Fn_67__b1 : List UInt8 := [0x79, 0x7c, 0x00, 0x8a, 0x6b, 0x7c, 0x01, 0x48, 0x8a, 0x7c, 0x01, 0x48, 0x8a, 0x7c, 0x01, 0x48, 0x8a, 0x00, 0x8a, 0x6b, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c]
theorem m2v2B2Fn_67__sz_c1 : m2v2B2Fn_67__c1.size = 25 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_67__val_c1 : m2v2B2Fn_67__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_67__enc_c1 : (m2v2B2Fn_67__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_67__b1 := by decide
def m2v2B2FnOps_67 : Array Opcode := m2v2B2Fn_67__c0 ++ m2v2B2Fn_67__c1
theorem m2v2B2FnOps_67_size : m2v2B2FnOps_67.size = 65 := by simp [m2v2B2FnOps_67, m2v2B2Fn_67__sz_c0, m2v2B2Fn_67__sz_c1]
private theorem m2v2B2Fn_67__toList_eq : m2v2B2FnOps_67.toList = (m2v2B2Fn_67__c0.toList ++ m2v2B2Fn_67__c1.toList) := by
  simp only [m2v2B2FnOps_67, Array.toList_append, List.append_assoc]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_67__body_eq : m2v2B2FnBody_67.data.toList = [m2v2B2Fn_67__b0, m2v2B2Fn_67__b1].flatten := by
  have h := p3EqChunkStreams_sound 176 [] [m2v2B2FnBody_67.data.toList] [] [m2v2B2Fn_67__b0, m2v2B2Fn_67__b1] (by decide)
  simpa using h
private theorem m2v2B2Fn_67__val_all : m2v2B2FnOps_67.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B2Fn_67__c0.toList ++ m2v2B2Fn_67__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B2Fn_67__val_c0, m2v2_toList_all_of_array_all m2v2B2Fn_67__val_c1, Bool.and_self]
  rw [m2v2B2Fn_67__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B2Fn_67__enc_all : (m2v2B2FnOps_67.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B2Fn_67__b0, m2v2B2Fn_67__b1].flatten := by
  have he0 : ((m2v2B2Fn_67__c0.toList ++ m2v2B2Fn_67__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B2Fn_67__b0 ++ m2v2B2Fn_67__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2B2Fn_67__enc_c0, m2v2B2Fn_67__enc_c1]
  rw [m2v2B2Fn_67__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B2FnBody_67 : decodeBytecode m2v2B2FnBody_67 = some m2v2B2FnOps_67 := by
  have hval : m2v2B2FnOps_67.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B2Fn_67__val_all
  have henc : m2v2B2FnBody_67.data.toList = (m2v2B2FnOps_67.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B2Fn_67__body_eq, m2v2B2Fn_67__enc_all]
  exact decode_of_list_eq m2v2B2FnBody_67 m2v2B2FnOps_67 henc hval
def m2v2B2Fn_68__c0 : Array Opcode := #[.opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 1, .opPick, .opSmallInt 1, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 5, .opRoll, .opSwap, .opSmallInt 3, .opInvoke, .opSwap, .opSmallInt 4, .opRoll, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opToAltStack, .opSmallInt 3, .opRoll, .opSwap, .opSmallInt 3, .opInvoke, .opRot, .opRot, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke]
private def m2v2B2Fn_68__b0 : List UInt8 := [0x53, 0x79, 0x53, 0x79, 0x00, 0x8a, 0x6b, 0x51, 0x79, 0x51, 0x79, 0x00, 0x8a, 0x6b, 0x55, 0x7a, 0x7c, 0x53, 0x8a, 0x7c, 0x54, 0x7a, 0x53, 0x8a, 0x93, 0x51, 0x8a, 0x6b, 0x53, 0x7a, 0x7c, 0x53, 0x8a, 0x7b, 0x7b, 0x53, 0x8a, 0x93, 0x51, 0x8a]
theorem m2v2B2Fn_68__sz_c0 : m2v2B2Fn_68__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_68__val_c0 : m2v2B2Fn_68__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_68__enc_c0 : (m2v2B2Fn_68__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_68__b0 := by decide
def m2v2B2Fn_68__c1 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opFromAltStack, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opRot, .opSmallInt 3, .opInvoke, .opRot, .opRot, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opFromAltStack]
private def m2v2B2Fn_68__b1 : List UInt8 := [0x6c, 0x6c, 0x6c, 0x6e, 0x00, 0x8a, 0x6b, 0x7b, 0x53, 0x8a, 0x7b, 0x7b, 0x53, 0x8a, 0x93, 0x51, 0x8a, 0x6c]
theorem m2v2B2Fn_68__sz_c1 : m2v2B2Fn_68__c1.size = 18 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_68__val_c1 : m2v2B2Fn_68__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_68__enc_c1 : (m2v2B2Fn_68__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_68__b1 := by decide
def m2v2B2FnOps_68 : Array Opcode := m2v2B2Fn_68__c0 ++ m2v2B2Fn_68__c1
theorem m2v2B2FnOps_68_size : m2v2B2FnOps_68.size = 58 := by simp [m2v2B2FnOps_68, m2v2B2Fn_68__sz_c0, m2v2B2Fn_68__sz_c1]
private theorem m2v2B2Fn_68__toList_eq : m2v2B2FnOps_68.toList = (m2v2B2Fn_68__c0.toList ++ m2v2B2Fn_68__c1.toList) := by
  simp only [m2v2B2FnOps_68, Array.toList_append, List.append_assoc]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_68__body_eq : m2v2B2FnBody_68.data.toList = [m2v2B2Fn_68__b0, m2v2B2Fn_68__b1].flatten := by
  have h := p3EqChunkStreams_sound 158 [] [m2v2B2FnBody_68.data.toList] [] [m2v2B2Fn_68__b0, m2v2B2Fn_68__b1] (by decide)
  simpa using h
private theorem m2v2B2Fn_68__val_all : m2v2B2FnOps_68.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B2Fn_68__c0.toList ++ m2v2B2Fn_68__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B2Fn_68__val_c0, m2v2_toList_all_of_array_all m2v2B2Fn_68__val_c1, Bool.and_self]
  rw [m2v2B2Fn_68__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B2Fn_68__enc_all : (m2v2B2FnOps_68.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B2Fn_68__b0, m2v2B2Fn_68__b1].flatten := by
  have he0 : ((m2v2B2Fn_68__c0.toList ++ m2v2B2Fn_68__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B2Fn_68__b0 ++ m2v2B2Fn_68__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2B2Fn_68__enc_c0, m2v2B2Fn_68__enc_c1]
  rw [m2v2B2Fn_68__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B2FnBody_68 : decodeBytecode m2v2B2FnBody_68 = some m2v2B2FnOps_68 := by
  have hval : m2v2B2FnOps_68.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B2Fn_68__val_all
  have henc : m2v2B2FnBody_68.data.toList = (m2v2B2FnOps_68.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B2Fn_68__body_eq, m2v2B2Fn_68__enc_all]
  exact decode_of_list_eq m2v2B2FnBody_68 m2v2B2FnOps_68 henc hval
def m2v2B2FnOps_69 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opInvoke, .opFromAltStack, .opAdd, .opToAltStack, .opSmallInt 2, .opRoll, .opSmallInt 3, .opInvoke, .opFromAltStack, .opAdd, .opAdd, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_69 : decodeBytecode m2v2B2FnBody_69 = some m2v2B2FnOps_69 :=
  m2v2_decode_direct_small m2v2B2FnBody_69 m2v2B2FnOps_69 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_69_size : m2v2B2FnOps_69.size = 22 := rfl
def m2v2B2FnOps_70 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 4, .opRoll, .opSmallInt 3, .opInvoke, .opFromAltStack, .opAdd, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opInvoke, .opFromAltStack, .opAdd, .opToAltStack, .opSmallInt 2, .opRoll, .opSmallInt 3, .opInvoke, .opFromAltStack, .opAdd, .opAdd, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B2FnBody_70 : decodeBytecode m2v2B2FnBody_70 = some m2v2B2FnOps_70 :=
  m2v2_decode_direct_small m2v2B2FnBody_70 m2v2B2FnOps_70 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B2FnOps_70_size : m2v2B2FnOps_70.size = 29 := rfl
def m2v2B2Fn_71__c0 : Array Opcode := #[.opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .opSmallInt 8, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 8, .opInvoke, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 8, .opInvoke, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opSmallInt 8, .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 8, .opInvoke, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .opSmallInt 8, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSmallInt 8, .opInvoke, .opSmallInt 16]
private def m2v2B2Fn_71__b0 : List UInt8 := [0x56, 0x79, 0x02, 0x00, 0x03, 0x7f, 0x59, 0x79, 0x00, 0x58, 0x8a, 0x5a, 0x79, 0x01, 0x18, 0x58, 0x8a, 0x5b, 0x79, 0x01, 0x30, 0x58, 0x8a, 0x5c, 0x79, 0x01, 0x48, 0x58, 0x8a, 0x5d, 0x79, 0x01, 0x60, 0x58, 0x8a, 0x5e, 0x79, 0x01, 0x78, 0x58, 0x8a, 0x5f, 0x79, 0x02, 0x90, 0x00, 0x58, 0x8a, 0x60]
theorem m2v2B2Fn_71__sz_c0 : m2v2B2Fn_71__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c0 : m2v2B2Fn_71__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c0 : (m2v2B2Fn_71__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b0 := by decide
def m2v2B2Fn_71__c1 : Array Opcode := #[.opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 8, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 5]
private def m2v2B2Fn_71__b1 : List UInt8 := [0x79, 0x02, 0xa8, 0x00, 0x58, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xc0, 0x00, 0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0xd8, 0x00, 0x58, 0x8a, 0x01, 0x13, 0x79, 0x02, 0xf0, 0x00, 0x58, 0x8a, 0x58, 0x79, 0x01, 0x3c, 0x8a, 0x55, 0x79, 0x01, 0x3c, 0x8a, 0x55, 0x79, 0x01, 0x3c, 0x8a, 0x55, 0x79, 0x01, 0x3c, 0x8a, 0x55, 0x79, 0x01, 0x3c, 0x8a, 0x55]
theorem m2v2B2Fn_71__sz_c1 : m2v2B2Fn_71__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c1 : m2v2B2Fn_71__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c1 : (m2v2B2Fn_71__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b1 := by decide
def m2v2B2Fn_71__c2 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x70]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x70]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 11]
private def m2v2B2Fn_71__b2 : List UInt8 := [0x79, 0x01, 0x3c, 0x8a, 0x5d, 0x79, 0x5d, 0x79, 0x5d, 0x79, 0x01, 0x70, 0x8a, 0x01, 0x18, 0x79, 0x01, 0x18, 0x79, 0x01, 0x18, 0x79, 0x01, 0x70, 0x8a, 0x00, 0x79, 0x55, 0x79, 0x01, 0x52, 0x8a, 0x52, 0x79, 0x57, 0x79, 0x01, 0x52, 0x8a, 0x54, 0x79, 0x59, 0x79, 0x01, 0x52, 0x8a, 0x56, 0x79, 0x5b]
theorem m2v2B2Fn_71__sz_c2 : m2v2B2Fn_71__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c2 : m2v2B2Fn_71__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c2 : (m2v2B2Fn_71__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b2 := by decide
def m2v2B2Fn_71__c3 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c])]
private def m2v2B2Fn_71__b3 : List UInt8 := [0x79, 0x01, 0x52, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x1c, 0x79, 0x00, 0x8a, 0x01, 0x1b, 0x79, 0x01, 0x17, 0x79, 0x00, 0x8a, 0x01, 0x1e, 0x79, 0x00, 0x8a, 0x01, 0x1f, 0x79, 0x00, 0x8a, 0x51, 0x79, 0x51, 0x79, 0x01, 0x52, 0x8a, 0x00, 0x79, 0x01, 0x3c, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x19, 0x79, 0x00, 0x8a, 0x01, 0x1c]
theorem m2v2B2Fn_71__sz_c3 : m2v2B2Fn_71__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c3 : m2v2B2Fn_71__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c3 : (m2v2B2Fn_71__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b3 := by decide
def m2v2B2Fn_71__c4 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 1, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 4]
private def m2v2B2Fn_71__b4 : List UInt8 := [0x79, 0x01, 0x1c, 0x79, 0x00, 0x8a, 0x51, 0x79, 0x00, 0x8a, 0x01, 0x1e, 0x79, 0x51, 0x79, 0x00, 0x8a, 0x01, 0x25, 0x79, 0x52, 0x79, 0x00, 0x8a, 0x01, 0x26, 0x79, 0x01, 0x20, 0x79, 0x00, 0x8a, 0x01, 0x25, 0x79, 0x00, 0x8a, 0x01, 0x1e, 0x79, 0x00, 0x8a, 0x01, 0x23, 0x79, 0x00, 0x8a, 0x54]
theorem m2v2B2Fn_71__sz_c4 : m2v2B2Fn_71__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c4 : m2v2B2Fn_71__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c4 : (m2v2B2Fn_71__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b4 := by decide
def m2v2B2Fn_71__c5 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty]
private def m2v2B2Fn_71__b5 : List UInt8 := [0x79, 0x01, 0x26, 0x79, 0x00, 0x8a, 0x56, 0x79, 0x53, 0x79, 0x01, 0x51, 0x8a, 0x52, 0x79, 0x01, 0x51, 0x8a, 0x01, 0x1e, 0x79, 0x00, 0x79, 0x01, 0x3c, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x27, 0x79, 0x00, 0x8a, 0x51, 0x79, 0x51, 0x79, 0x01, 0x51, 0x8a, 0x53, 0x79, 0x01, 0x29, 0x79, 0x00, 0x8a, 0x00]
theorem m2v2B2Fn_71__sz_c5 : m2v2B2Fn_71__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c5 : m2v2B2Fn_71__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c5 : (m2v2B2Fn_71__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b5 := by decide
def m2v2B2Fn_71__c6 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 14, .opPick, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opPick, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 15, .opPick, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty]
private def m2v2B2Fn_71__b6 : List UInt8 := [0x79, 0x01, 0x14, 0x79, 0x00, 0x8a, 0x55, 0x79, 0x01, 0x34, 0x79, 0x00, 0x8a, 0x5e, 0x79, 0x56, 0x79, 0x00, 0x8a, 0x5f, 0x79, 0x56, 0x79, 0x00, 0x8a, 0x60, 0x79, 0x55, 0x79, 0x00, 0x8a, 0x5a, 0x79, 0x56, 0x79, 0x00, 0x8a, 0x5f, 0x79, 0x57, 0x79, 0x00]
theorem m2v2B2Fn_71__sz_c6 : m2v2B2Fn_71__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c6 : m2v2B2Fn_71__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c6 : (m2v2B2Fn_71__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b6 := by decide
def m2v2B2Fn_71__c7 : Array Opcode := #[.opInvoke, .opSmallInt 16, .opPick, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x44])]
private def m2v2B2Fn_71__b7 : List UInt8 := [0x8a, 0x60, 0x79, 0x56, 0x79, 0x00, 0x8a, 0x60, 0x79, 0x59, 0x79, 0x00, 0x8a, 0x60, 0x79, 0x5a, 0x79, 0x00, 0x8a, 0x01, 0x40, 0x79, 0x00, 0x01, 0x55, 0x8a, 0x01, 0x41, 0x79, 0x55, 0x01, 0x55, 0x8a, 0x01, 0x42, 0x79, 0x5a, 0x01, 0x55, 0x8a, 0x01, 0x43, 0x79, 0x5f, 0x01, 0x55, 0x8a, 0x01, 0x44]
theorem m2v2B2Fn_71__sz_c7 : m2v2B2Fn_71__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c7 : m2v2B2Fn_71__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c7 : (m2v2B2Fn_71__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b7 := by decide
def m2v2B2Fn_71__c8 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .push (.direct 1) (ByteArray.mk #[0x55]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .push (.direct 1) (ByteArray.mk #[0x6f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x6f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x6f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .opSmallInt 8, .opInvoke, .opSmallInt 6, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .opSmallInt 8]
private def m2v2B2Fn_71__b8 : List UInt8 := [0x79, 0x01, 0x14, 0x01, 0x55, 0x8a, 0x01, 0x45, 0x79, 0x01, 0x19, 0x01, 0x55, 0x8a, 0x01, 0x4d, 0x79, 0x01, 0x1e, 0x01, 0x6f, 0x8a, 0x01, 0x46, 0x79, 0x53, 0x01, 0x6f, 0x8a, 0x01, 0x47, 0x79, 0x5d, 0x01, 0x6f, 0x8a, 0x01, 0x49, 0x79, 0x02, 0x70, 0x02, 0x58, 0x8a, 0x56, 0x8d, 0x01, 0x4a, 0x79, 0x02, 0x58, 0x02, 0x01, 0x58, 0x8a, 0x01, 0x4a, 0x79, 0x02, 0xb8, 0x02, 0x58]
theorem m2v2B2Fn_71__sz_c8 : m2v2B2Fn_71__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c8 : m2v2B2Fn_71__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c8 : (m2v2B2Fn_71__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b8 := by decide
def m2v2B2Fn_71__c9 : Array Opcode := #[.opInvoke, .opAdd, .opSmallInt 7, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .opSmallInt 8, .opInvoke, .opAdd, .opSmallInt 7, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .opSmallInt 8, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .opSmallInt 8, .opInvoke]
private def m2v2B2Fn_71__b9 : List UInt8 := [0x8a, 0x93, 0x57, 0x8d, 0x01, 0x4a, 0x79, 0x02, 0xa0, 0x02, 0x58, 0x8a, 0x93, 0x57, 0x8d, 0x01, 0x4a, 0x79, 0x02, 0x88, 0x02, 0x58, 0x8a, 0x93, 0x51, 0x8a, 0x01, 0x49, 0x79, 0x02, 0x28, 0x02, 0x58, 0x8a, 0x01, 0x4a, 0x79, 0x02, 0x40, 0x02, 0x58, 0x8a, 0x01, 0x4b, 0x79, 0x02, 0x58, 0x02, 0x58, 0x8a, 0x01, 0x4c, 0x79, 0x02, 0x70, 0x02, 0x58, 0x8a]
theorem m2v2B2Fn_71__sz_c9 : m2v2B2Fn_71__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c9 : m2v2B2Fn_71__c9.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c9 : (m2v2B2Fn_71__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b9 := by decide
def m2v2B2Fn_71__c10 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .opSmallInt 8, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 1, .opLShiftNum, .opSmallInt 4, .opPick, .opAdd, .opSmallInt 1, .opLShiftNum, .opSmallInt 5, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke]
private def m2v2B2Fn_71__b10 : List UInt8 := [0x01, 0x4d, 0x79, 0x02, 0x88, 0x02, 0x58, 0x8a, 0x01, 0x4e, 0x79, 0x02, 0xa0, 0x02, 0x58, 0x8a, 0x01, 0x4f, 0x79, 0x02, 0xb8, 0x02, 0x58, 0x8a, 0x01, 0x50, 0x79, 0x02, 0xd0, 0x02, 0x58, 0x8a, 0x01, 0x51, 0x79, 0x02, 0xe8, 0x02, 0x58, 0x8a, 0x52, 0x79, 0x51, 0x8d, 0x54, 0x79, 0x93, 0x51, 0x8d, 0x55, 0x5f, 0x8a, 0x01, 0x54, 0x01, 0x6a, 0x8a]
theorem m2v2B2Fn_71__sz_c10 : m2v2B2Fn_71__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c10 : m2v2B2Fn_71__c10.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c10 : (m2v2B2Fn_71__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b10 := by decide
def m2v2B2Fn_71__c11 : Array Opcode := #[.opSmallInt 1, .opPick, .opSmallInt 4, .opLShiftNum, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 6, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .opSmallInt 8, .opInvoke, .opAdd, .opSmallInt 7, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSmallInt 8, .opInvoke, .opAdd, .opSmallInt 3, .opLShiftNum, .opSmallInt 2, .opSmallInt 15, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 7]
private def m2v2B2Fn_71__b11 : List UInt8 := [0x51, 0x79, 0x54, 0x8d, 0x51, 0x8a, 0x01, 0x51, 0x8a, 0x00, 0x79, 0x56, 0x8d, 0x01, 0x56, 0x79, 0x02, 0x08, 0x01, 0x01, 0x5a, 0x8a, 0x02, 0xf0, 0x00, 0x01, 0x5a, 0x8a, 0x02, 0x50, 0x01, 0x58, 0x8a, 0x93, 0x57, 0x8d, 0x01, 0x56, 0x79, 0x02, 0x38, 0x01, 0x58, 0x8a, 0x93, 0x53, 0x8d, 0x52, 0x5f, 0x8a, 0x54, 0x79, 0x57]
theorem m2v2B2Fn_71__sz_c11 : m2v2B2Fn_71__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c11 : m2v2B2Fn_71__c11.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c11 : (m2v2B2Fn_71__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b11 := by decide
def m2v2B2Fn_71__c12 : Array Opcode := #[.opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .opSmallInt 4, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .opSmallInt 8, .opInvoke, .opSmallInt 6, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x58]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .opSmallInt 8, .opInvoke]
private def m2v2B2Fn_71__b12 : List UInt8 := [0x8d, 0x01, 0x56, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x5a, 0x8a, 0x02, 0x20, 0x01, 0x01, 0x5a, 0x8a, 0x02, 0x08, 0x01, 0x01, 0x5a, 0x8a, 0x02, 0xf0, 0x00, 0x01, 0x58, 0x8a, 0x54, 0x5f, 0x8a, 0x01, 0x56, 0x79, 0x02, 0xb0, 0x01, 0x58, 0x8a, 0x56, 0x8d, 0x01, 0x57, 0x79, 0x02, 0x10, 0x02, 0x01, 0x58, 0x8a, 0x01, 0x57, 0x79, 0x02, 0xf8, 0x01, 0x01, 0x58, 0x8a, 0x01, 0x57, 0x79, 0x02, 0xe0, 0x01, 0x58, 0x8a]
theorem m2v2B2Fn_71__sz_c12 : m2v2B2Fn_71__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c12 : m2v2B2Fn_71__c12.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c12 : (m2v2B2Fn_71__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b12 := by decide
def m2v2B2Fn_71__c13 : Array Opcode := #[.opAdd, .opSmallInt 7, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .opSmallInt 8, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opAdd, .opSmallInt 12, .opPick, .opAdd, .opSmallInt 2, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opAdd, .opSmallInt 2, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick]
private def m2v2B2Fn_71__b13 : List UInt8 := [0x93, 0x57, 0x8d, 0x01, 0x57, 0x79, 0x02, 0xc8, 0x01, 0x58, 0x8a, 0x93, 0x51, 0x8a, 0x5d, 0x79, 0x01, 0x15, 0x79, 0x93, 0x5c, 0x79, 0x93, 0x52, 0x8a, 0x93, 0x01, 0x17, 0x01, 0x68, 0x8a, 0x5d, 0x79, 0x01, 0x13, 0x79, 0x93, 0x52, 0x8a, 0x93, 0x01, 0x15, 0x01, 0x68, 0x8a, 0x01, 0x18, 0x79, 0x01, 0x11, 0x79]
theorem m2v2B2Fn_71__sz_c13 : m2v2B2Fn_71__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c13 : m2v2B2Fn_71__c13.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c13 : (m2v2B2Fn_71__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b13 := by decide
def m2v2B2Fn_71__c14 : Array Opcode := #[.opAdd, .opSmallInt 13, .opPick, .opAdd, .opSmallInt 2, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 5, .opPick, .opAdd, .opSmallInt 2, .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .push (.direct 1) (ByteArray.mk #[0x68]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .opSmallInt 8, .opInvoke, .opSmallInt 12, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSmallInt 13]
private def m2v2B2Fn_71__b14 : List UInt8 := [0x93, 0x5d, 0x79, 0x93, 0x52, 0x8a, 0x93, 0x01, 0x13, 0x01, 0x68, 0x8a, 0x01, 0x16, 0x79, 0x55, 0x79, 0x93, 0x52, 0x8a, 0x93, 0x01, 0x13, 0x01, 0x68, 0x8a, 0x01, 0x5c, 0x79, 0x02, 0xd0, 0x02, 0x58, 0x8a, 0x01, 0x5d, 0x79, 0x02, 0xe8, 0x02, 0x58, 0x8a, 0x5c, 0x79, 0x52, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x42, 0x8a, 0x5d]
theorem m2v2B2Fn_71__sz_c14 : m2v2B2Fn_71__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c14 : m2v2B2Fn_71__c14.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c14 : (m2v2B2Fn_71__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b14 := by decide
def m2v2B2Fn_71__c15 : Array Opcode := #[.opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .push (.direct 4) (ByteArray.mk #[0x67, 0xe6, 0x09, 0x6a]), .opMul, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .push (.direct 5) (ByteArray.mk #[0x85, 0xae, 0x67, 0xbb, 0x00]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .push (.direct 4) (ByteArray.mk #[0x72, 0xf3, 0x6e, 0x3c]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .push (.direct 5) (ByteArray.mk #[0x3a, 0xf5, 0x4f, 0xa5, 0x00]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .push (.direct 4) (ByteArray.mk #[0x7f, 0x52, 0x0e, 0x51]), .opMul, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .push (.direct 5) (ByteArray.mk #[0x8c, 0x68, 0x05, 0x9b, 0x00]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .push (.direct 4) (ByteArray.mk #[0xab, 0xd9, 0x83, 0x1f]), .opMul, .opAdd]
private def m2v2B2Fn_71__b15 : List UInt8 := [0x79, 0x52, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x42, 0x8a, 0x01, 0x3d, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95, 0x01, 0x3d, 0x79, 0x05, 0x85, 0xae, 0x67, 0xbb, 0x00, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x04, 0x72, 0xf3, 0x6e, 0x3c, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x05, 0x3a, 0xf5, 0x4f, 0xa5, 0x00, 0x5b, 0x8a, 0x01, 0x3e, 0x79, 0x04, 0x7f, 0x52, 0x0e, 0x51, 0x95, 0x01, 0x3e, 0x79, 0x05, 0x8c, 0x68, 0x05, 0x9b, 0x00, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x04, 0xab, 0xd9, 0x83, 0x1f, 0x95, 0x93]
theorem m2v2B2Fn_71__sz_c15 : m2v2B2Fn_71__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c15 : m2v2B2Fn_71__c15.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c15 : (m2v2B2Fn_71__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b15 := by decide
def m2v2B2Fn_71__c16 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .push (.direct 4) (ByteArray.mk #[0x19, 0xcd, 0xe0, 0x5b]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 11, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6b])]
private def m2v2B2Fn_71__b16 : List UInt8 := [0x01, 0x3c, 0x79, 0x04, 0x19, 0xcd, 0xe0, 0x5b, 0x5b, 0x8a, 0x01, 0x3d, 0x79, 0x56, 0x8d, 0x01, 0x3d, 0x79, 0x5b, 0x5b, 0x8a, 0x01, 0x40, 0x79, 0x01, 0x6a, 0x79, 0x00, 0x01, 0x4b, 0x8a, 0x01, 0x40, 0x79, 0x01, 0x6b, 0x79, 0x58, 0x01, 0x4b, 0x8a, 0x93, 0x01, 0x3f, 0x79, 0x01, 0x6b, 0x79, 0x60, 0x01, 0x4b, 0x8a, 0x93, 0x01, 0x3e, 0x79, 0x01, 0x6b]
theorem m2v2B2Fn_71__sz_c16 : m2v2B2Fn_71__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c16 : m2v2B2Fn_71__c16.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c16 : (m2v2B2Fn_71__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b16 := by decide
def m2v2B2Fn_71__c17 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .opAdd, .opSmallInt 1, .opInvoke]
private def m2v2B2Fn_71__b17 : List UInt8 := [0x79, 0x01, 0x18, 0x01, 0x4b, 0x8a, 0x93, 0x51, 0x8a, 0x01, 0x41, 0x79, 0x01, 0x6b, 0x79, 0x54, 0x01, 0x4b, 0x8a, 0x01, 0x41, 0x79, 0x01, 0x6c, 0x79, 0x5c, 0x01, 0x4b, 0x8a, 0x93, 0x01, 0x40, 0x79, 0x01, 0x6c, 0x79, 0x01, 0x14, 0x01, 0x4b, 0x8a, 0x93, 0x01, 0x3f, 0x79, 0x01, 0x6c, 0x79, 0x01, 0x1c, 0x01, 0x4b, 0x8a, 0x93, 0x51, 0x8a]
theorem m2v2B2Fn_71__sz_c17 : m2v2B2Fn_71__c17.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c17 : m2v2B2Fn_71__c17.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c17 : (m2v2B2Fn_71__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b17 := by decide
def m2v2B2Fn_71__c18 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 4) (ByteArray.mk #[0x35, 0x06, 0x84, 0x24]), .opMul, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 4) (ByteArray.mk #[0xa2, 0x22, 0x99, 0x70]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 4) (ByteArray.mk #[0x23, 0x16, 0x82, 0x51]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 5) (ByteArray.mk #[0xcd, 0x42, 0xfa, 0x87, 0x00]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 4) (ByteArray.mk #[0x22, 0xd8, 0xf3, 0x7e]), .opMul, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 5) (ByteArray.mk #[0xa8, 0x40, 0x51, 0x94, 0x00]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 5) (ByteArray.mk #[0x63, 0x66, 0xb5, 0xa7, 0x00]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 5) (ByteArray.mk #[0xa6, 0xff, 0x29, 0xab, 0x00]), .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6c]), .push (.direct 1) (ByteArray.mk #[0x67])]
private def m2v2B2Fn_71__b18 : List UInt8 := [0x01, 0x42, 0x79, 0x04, 0x35, 0x06, 0x84, 0x24, 0x95, 0x01, 0x42, 0x79, 0x04, 0xa2, 0x22, 0x99, 0x70, 0x95, 0x93, 0x01, 0x41, 0x79, 0x04, 0x23, 0x16, 0x82, 0x51, 0x95, 0x93, 0x01, 0x40, 0x79, 0x05, 0xcd, 0x42, 0xfa, 0x87, 0x00, 0x5b, 0x8a, 0x01, 0x43, 0x79, 0x04, 0x22, 0xd8, 0xf3, 0x7e, 0x95, 0x01, 0x43, 0x79, 0x05, 0xa8, 0x40, 0x51, 0x94, 0x00, 0x95, 0x93, 0x01, 0x42, 0x79, 0x05, 0x63, 0x66, 0xb5, 0xa7, 0x00, 0x95, 0x93, 0x01, 0x41, 0x79, 0x05, 0xa6, 0xff, 0x29, 0xab, 0x00, 0x5b, 0x8a, 0x01, 0x6c, 0x01, 0x67]
theorem m2v2B2Fn_71__sz_c18 : m2v2B2Fn_71__c18.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c18 : m2v2B2Fn_71__c18.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c18 : (m2v2B2Fn_71__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b18 := by decide
def m2v2B2Fn_71__c19 : Array Opcode := #[.opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 1, .opInvoke, .opNip, .opSmallInt 1, .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 5, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 6, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 7, .opSmallInt 12, .opInvoke]
private def m2v2B2Fn_71__b19 : List UInt8 := [0x8a, 0x00, 0x01, 0x29, 0x79, 0x01, 0x24, 0x79, 0x54, 0x79, 0x01, 0x46, 0x8a, 0x53, 0x8a, 0x51, 0x8a, 0x77, 0x51, 0x79, 0x53, 0x8a, 0x01, 0x29, 0x79, 0x01, 0x27, 0x79, 0x55, 0x5c, 0x8a, 0x01, 0x2a, 0x79, 0x01, 0x24, 0x79, 0x56, 0x5c, 0x8a, 0x01, 0x2a, 0x79, 0x01, 0x27, 0x79, 0x57, 0x5c, 0x8a]
theorem m2v2B2Fn_71__sz_c19 : m2v2B2Fn_71__c19.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c19 : m2v2B2Fn_71__c19.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c19 : (m2v2B2Fn_71__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b19 := by decide
def m2v2B2Fn_71__c20 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x28])]
private def m2v2B2Fn_71__b20 : List UInt8 := [0x01, 0x2b, 0x79, 0x01, 0x69, 0x79, 0x02, 0xe0, 0x01, 0x58, 0x8a, 0x01, 0x6a, 0x79, 0x02, 0xf0, 0x00, 0x58, 0x8a, 0x01, 0x46, 0x8a, 0x01, 0x47, 0x8a, 0x01, 0x2b, 0x79, 0x01, 0x69, 0x01, 0x6a, 0x8a, 0x01, 0x1e, 0x5c, 0x8a, 0x01, 0x2c, 0x79, 0x01, 0x69, 0x79, 0x02, 0xe0, 0x01, 0x58, 0x8a, 0x01, 0x25, 0x5c, 0x8a, 0x01, 0x2c, 0x79, 0x01, 0x69, 0x01, 0x6a, 0x8a, 0x01, 0x28]
theorem m2v2B2Fn_71__sz_c20 : m2v2B2Fn_71__c20.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c20 : m2v2B2Fn_71__c20.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c20 : (m2v2B2Fn_71__c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b20 := by decide
def m2v2B2Fn_71__c21 : Array Opcode := #[.opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 8, .opInvoke, .opSmallInt 11, .opPick, .opAdd, .opSmallInt 13, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 12, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 12, .opPick, .opAdd, .opSmallInt 14, .opSmallInt 12]
private def m2v2B2Fn_71__b21 : List UInt8 := [0x5c, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x69, 0x79, 0x02, 0x08, 0x01, 0x58, 0x8a, 0x5b, 0x79, 0x93, 0x5d, 0x5c, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x69, 0x79, 0x02, 0xf0, 0x00, 0x58, 0x8a, 0x01, 0x25, 0x79, 0x5c, 0x5f, 0x8a, 0x01, 0x46, 0x8a, 0x01, 0x47, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x1c, 0x79, 0x5c, 0x79, 0x93, 0x5e, 0x5c]
theorem m2v2B2Fn_71__sz_c21 : m2v2B2Fn_71__c21.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c21 : m2v2B2Fn_71__c21.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c21 : (m2v2B2Fn_71__c21.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b21 := by decide
def m2v2B2Fn_71__c22 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 13, .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x26]), .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x29]), .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a])]
private def m2v2B2Fn_71__b22 : List UInt8 := [0x8a, 0x01, 0x2d, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x28, 0x79, 0x5d, 0x5f, 0x8a, 0x01, 0x46, 0x8a, 0x01, 0x47, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x22, 0x79, 0x01, 0x19, 0x5c, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x26, 0x5c, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x1f, 0x79, 0x01, 0x29, 0x5c, 0x8a, 0x01, 0x35, 0x79, 0x01, 0x40, 0x79, 0x01, 0x2a]
theorem m2v2B2Fn_71__sz_c22 : m2v2B2Fn_71__c22.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c22 : m2v2B2Fn_71__c22.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c22 : (m2v2B2Fn_71__c22.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b22 := by decide
def m2v2B2Fn_71__c23 : Array Opcode := #[.opPick, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 5, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 6, .opSmallInt 14, .opInvoke, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 10, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 9, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick]
private def m2v2B2Fn_71__b23 : List UInt8 := [0x79, 0x59, 0x79, 0x01, 0x42, 0x8a, 0x01, 0x45, 0x79, 0x01, 0x3f, 0x79, 0x55, 0x8d, 0x01, 0x3f, 0x79, 0x56, 0x5e, 0x8a, 0x00, 0x8a, 0x01, 0x46, 0x8a, 0x01, 0x47, 0x8a, 0x01, 0x2f, 0x79, 0x01, 0x1e, 0x79, 0x5a, 0x5c, 0x8a, 0x01, 0x2f, 0x79, 0x01, 0x26, 0x79, 0x59, 0x5c, 0x8a, 0x01, 0x2f, 0x79, 0x01, 0x1f, 0x79]
theorem m2v2B2Fn_71__sz_c23 : m2v2B2Fn_71__c23.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c23 : m2v2B2Fn_71__c23.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c23 : (m2v2B2Fn_71__c23.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b23 := by decide
def m2v2B2Fn_71__c24 : Array Opcode := #[.opSmallInt 10, .opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSmallInt 8, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 1, .opLShiftNum, .opSub, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opAdd, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15])]
private def m2v2B2Fn_71__b24 : List UInt8 := [0x5a, 0x5c, 0x8a, 0x01, 0x30, 0x79, 0x01, 0x69, 0x79, 0x02, 0xd8, 0x00, 0x58, 0x8a, 0x52, 0x8a, 0x53, 0x95, 0x93, 0x01, 0x19, 0x79, 0x94, 0x01, 0x18, 0x79, 0x51, 0x8d, 0x94, 0x01, 0x47, 0x8a, 0x01, 0x3f, 0x79, 0x01, 0x37, 0x79, 0x01, 0x35, 0x79, 0x93, 0x00, 0x8a, 0x01, 0x18, 0x01, 0x56, 0x8a, 0x01, 0x23, 0x79, 0x01, 0x15]
theorem m2v2B2Fn_71__sz_c24 : m2v2B2Fn_71__c24.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c24 : m2v2B2Fn_71__c24.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c24 : (m2v2B2Fn_71__c24.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b24 := by decide
def m2v2B2Fn_71__c25 : Array Opcode := #[.opSmallInt 12, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .opSmallInt 15, .opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x56]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke]
private def m2v2B2Fn_71__b25 : List UInt8 := [0x5c, 0x8a, 0x01, 0x30, 0x79, 0x01, 0x19, 0x01, 0x56, 0x8a, 0x01, 0x1a, 0x01, 0x56, 0x8a, 0x01, 0x1b, 0x01, 0x56, 0x8a, 0x5e, 0x01, 0x56, 0x8a, 0x5f, 0x79, 0x76, 0x51, 0x01, 0x42, 0x8a, 0x60, 0x79, 0x52, 0x01, 0x42, 0x8a, 0x01, 0x47, 0x8a, 0x01, 0x30, 0x79, 0x60, 0x01, 0x56, 0x8a, 0x01, 0x11, 0x79, 0x76, 0x51, 0x01, 0x42, 0x8a]
theorem m2v2B2Fn_71__sz_c25 : m2v2B2Fn_71__c25.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c25 : m2v2B2Fn_71__c25.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c25 : (m2v2B2Fn_71__c25.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b25 := by decide
def m2v2B2Fn_71__c26 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSmallInt 16, .opInvoke, .opSmallInt 5, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x6c]), .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6c]), .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opDup, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 3, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 6]
private def m2v2B2Fn_71__b26 : List UInt8 := [0x01, 0x12, 0x79, 0x52, 0x01, 0x42, 0x8a, 0x60, 0x8a, 0x55, 0x8a, 0x6b, 0x01, 0x6c, 0x01, 0x67, 0x8a, 0x01, 0x6c, 0x01, 0x67, 0x8a, 0x00, 0x79, 0x76, 0x00, 0x8a, 0x00, 0x79, 0x52, 0x79, 0x00, 0x8a, 0x00, 0x79, 0x53, 0x79, 0x00, 0x8a, 0x01, 0x71, 0x8a, 0x01, 0x71, 0x8a, 0x56, 0x79, 0x56]
theorem m2v2B2Fn_71__sz_c26 : m2v2B2Fn_71__c26.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c26 : m2v2B2Fn_71__c26.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c26 : (m2v2B2Fn_71__c26.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b26 := by decide
def m2v2B2Fn_71__c27 : Array Opcode := #[.opPick, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 1, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 5, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 5, .opLShiftNum, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x77]), .push (.direct 1) (ByteArray.mk #[0x75]), .opInvoke, .opSmallInt 5, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick]
private def m2v2B2Fn_71__b27 : List UInt8 := [0x79, 0x56, 0x79, 0x56, 0x79, 0x51, 0x56, 0x79, 0x01, 0x6d, 0x79, 0x55, 0x5e, 0x8a, 0x01, 0x73, 0x79, 0x55, 0x8d, 0x51, 0x8a, 0x58, 0x79, 0x01, 0x6f, 0x79, 0x01, 0x76, 0x79, 0x93, 0x01, 0x70, 0x79, 0x01, 0x77, 0x01, 0x75, 0x8a, 0x55, 0x5e, 0x8a, 0x01, 0x41, 0x8a, 0x57, 0x79, 0x57, 0x79]
theorem m2v2B2Fn_71__sz_c27 : m2v2B2Fn_71__c27.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c27 : m2v2B2Fn_71__c27.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c27 : (m2v2B2Fn_71__c27.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b27 := by decide
def m2v2B2Fn_71__c28 : Array Opcode := #[.opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 2, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 5, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 6, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 5, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 6, .opSmallInt 14, .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x75]), .opInvoke, .opSmallInt 5, .opLShiftNum]
private def m2v2B2Fn_71__b28 : List UInt8 := [0x57, 0x79, 0x57, 0x79, 0x52, 0x56, 0x79, 0x01, 0x6d, 0x79, 0x55, 0x8d, 0x93, 0x01, 0x6c, 0x79, 0x56, 0x5e, 0x8a, 0x01, 0x74, 0x79, 0x55, 0x8d, 0x01, 0x74, 0x79, 0x56, 0x5e, 0x8a, 0x58, 0x79, 0x01, 0x6f, 0x79, 0x01, 0x77, 0x79, 0x93, 0x01, 0x70, 0x79, 0x01, 0x78, 0x01, 0x75, 0x8a, 0x55, 0x8d]
theorem m2v2B2Fn_71__sz_c28 : m2v2B2Fn_71__c28.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c28 : m2v2B2Fn_71__c28.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c28 : (m2v2B2Fn_71__c28.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b28 := by decide
def m2v2B2Fn_71__c29 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x77]), .push (.direct 1) (ByteArray.mk #[0x75]), .opInvoke, .opSmallInt 6, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x7a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x73]), .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x73]), .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .push .op0 ByteArray.empty]
private def m2v2B2Fn_71__b29 : List UInt8 := [0x93, 0x01, 0x6e, 0x79, 0x01, 0x76, 0x79, 0x93, 0x01, 0x6f, 0x79, 0x01, 0x77, 0x01, 0x75, 0x8a, 0x56, 0x5e, 0x8a, 0x01, 0x41, 0x8a, 0x01, 0x49, 0x79, 0x52, 0x79, 0x53, 0x8a, 0x01, 0x4b, 0x79, 0x52, 0x01, 0x3b, 0x8a, 0x00, 0x79, 0x01, 0x33, 0x80, 0x01, 0x7a, 0x8a, 0x01, 0x73, 0x01, 0x5e, 0x8a, 0x01, 0x73, 0x01, 0x59, 0x8a, 0x00]
theorem m2v2B2Fn_71__sz_c29 : m2v2B2Fn_71__c29.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c29 : m2v2B2Fn_71__c29.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c29 : (m2v2B2Fn_71__c29.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b29 := by decide
def m2v2B2Fn_71__c30 : Array Opcode := #[.opSmallInt 2, .opPick, .opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 2, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .opFromAltStack, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x72]), .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x72]), .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 2, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .opFromAltStack]
private def m2v2B2Fn_71__b30 : List UInt8 := [0x52, 0x79, 0x65, 0x01, 0x33, 0x7f, 0x6b, 0x81, 0x52, 0x79, 0x93, 0x01, 0x33, 0x80, 0x7e, 0x6c, 0x82, 0x91, 0x66, 0x01, 0x6b, 0x8a, 0x01, 0x72, 0x01, 0x5e, 0x8a, 0x01, 0x72, 0x01, 0x59, 0x8a, 0x51, 0x01, 0x6c, 0x8a, 0x65, 0x01, 0x33, 0x7f, 0x6b, 0x81, 0x52, 0x79, 0x93, 0x01, 0x33, 0x80, 0x7e, 0x6c]
theorem m2v2B2Fn_71__sz_c30 : m2v2B2Fn_71__c30.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c30 : m2v2B2Fn_71__c30.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c30 : (m2v2B2Fn_71__c30.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b30 := by decide
def m2v2B2Fn_71__c31 : Array Opcode := #[.opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 2, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .opFromAltStack, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke]
private def m2v2B2Fn_71__b31 : List UInt8 := [0x82, 0x91, 0x66, 0x01, 0x6b, 0x8a, 0x01, 0x71, 0x01, 0x5e, 0x8a, 0x01, 0x71, 0x01, 0x59, 0x8a, 0x52, 0x01, 0x6c, 0x8a, 0x65, 0x01, 0x33, 0x7f, 0x6b, 0x81, 0x52, 0x79, 0x93, 0x01, 0x33, 0x80, 0x7e, 0x6c, 0x82, 0x91, 0x66, 0x01, 0x6b, 0x8a, 0x01, 0x70, 0x01, 0x5e, 0x8a, 0x01, 0x70, 0x01, 0x59, 0x8a, 0x53, 0x01, 0x6c, 0x8a]
theorem m2v2B2Fn_71__sz_c31 : m2v2B2Fn_71__c31.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c31 : m2v2B2Fn_71__c31.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c31 : (m2v2B2Fn_71__c31.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b31 := by decide
def m2v2B2Fn_71__c32 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 2, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .opFromAltStack, .opSize, .opNot, .opUntil, .push (.direct 1) (ByteArray.mk #[0x6b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6f]), .push (.direct 1) (ByteArray.mk #[0x5e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6f]), .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x6c]), .opInvoke, .opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 2, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .opFromAltStack, .opSize, .opNot]
private def m2v2B2Fn_71__b32 : List UInt8 := [0x65, 0x01, 0x33, 0x7f, 0x6b, 0x81, 0x52, 0x79, 0x93, 0x01, 0x33, 0x80, 0x7e, 0x6c, 0x82, 0x91, 0x66, 0x01, 0x6b, 0x8a, 0x01, 0x6f, 0x01, 0x5e, 0x8a, 0x01, 0x6f, 0x01, 0x59, 0x8a, 0x54, 0x01, 0x6c, 0x8a, 0x65, 0x01, 0x33, 0x7f, 0x6b, 0x81, 0x52, 0x79, 0x93, 0x01, 0x33, 0x80, 0x7e, 0x6c, 0x82, 0x91]
theorem m2v2B2Fn_71__sz_c32 : m2v2B2Fn_71__c32.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c32 : m2v2B2Fn_71__c32.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c32 : (m2v2B2Fn_71__c32.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b32 := by decide
def m2v2B2Fn_71__c33 : Array Opcode := #[.opUntil, .opDrop, .opNip, .opCat, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x71]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 2, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .opSmallInt 1, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opAdd, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opAdd, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x71]), .opSmallInt 15, .opInvoke, .push .op0 ByteArray.empty, .opPick, .op1Add, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick]
private def m2v2B2Fn_71__b33 : List UInt8 := [0x66, 0x75, 0x77, 0x7e, 0x6b, 0x01, 0x71, 0x8a, 0x01, 0x70, 0x79, 0x52, 0x8d, 0x01, 0x72, 0x79, 0x51, 0x5e, 0x8a, 0x01, 0x6d, 0x79, 0x51, 0x8d, 0x01, 0x6f, 0x79, 0x93, 0x51, 0x8d, 0x01, 0x70, 0x79, 0x93, 0x51, 0x8d, 0x01, 0x71, 0x5f, 0x8a, 0x00, 0x79, 0x8b, 0x51, 0x8a, 0x01, 0x55, 0x79]
theorem m2v2B2Fn_71__sz_c33 : m2v2B2Fn_71__c33.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c33 : m2v2B2Fn_71__c33.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c33 : (m2v2B2Fn_71__c33.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b33 := by decide
def m2v2B2Fn_71__c34 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 3, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 2, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 7]
private def m2v2B2Fn_71__b34 : List UInt8 := [0x01, 0x57, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x58, 0x79, 0x53, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x93, 0x01, 0x5b, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x5c, 0x79, 0x53, 0x5b, 0x8a, 0x01, 0x55, 0x79, 0x52, 0x8d, 0x01, 0x57, 0x79, 0x55, 0x95, 0x93, 0x01, 0x58, 0x79, 0x56, 0x95, 0x93, 0x01, 0x59, 0x79, 0x57]
theorem m2v2B2Fn_71__sz_c34 : m2v2B2Fn_71__c34.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c34 : m2v2B2Fn_71__c34.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c34 : (m2v2B2Fn_71__c34.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b34 := by decide
def m2v2B2Fn_71__c35 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 7, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 3, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 11, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 10]
private def m2v2B2Fn_71__b35 : List UInt8 := [0x95, 0x93, 0x01, 0x5a, 0x79, 0x55, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x56, 0x01, 0x3f, 0x8a, 0x57, 0x5d, 0x8a, 0x52, 0x5e, 0x8a, 0x01, 0x56, 0x79, 0x53, 0x8d, 0x01, 0x58, 0x79, 0x59, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x5a]
theorem m2v2B2Fn_71__sz_c35 : m2v2B2Fn_71__c35.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c35 : m2v2B2Fn_71__c35.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c35 : (m2v2B2Fn_71__c35.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b35 := by decide
def m2v2B2Fn_71__c36 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 11, .opSmallInt 13, .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opSmallInt 9, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opMul, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 15, .opSmallInt 13, .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 14]
private def m2v2B2Fn_71__b36 : List UInt8 := [0x01, 0x3f, 0x8a, 0x5b, 0x5d, 0x8a, 0x53, 0x01, 0x5f, 0x8a, 0x59, 0x5b, 0x8a, 0x01, 0x57, 0x79, 0x5c, 0x95, 0x01, 0x59, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x5f, 0x01, 0x3f, 0x8a, 0x5f, 0x5d, 0x8a, 0x5c, 0x01, 0x3d, 0x8a, 0x5d, 0x01, 0x45, 0x8a, 0x5e]
theorem m2v2B2Fn_71__sz_c36 : m2v2B2Fn_71__c36.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c36 : m2v2B2Fn_71__c36.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c36 : (m2v2B2Fn_71__c36.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b36 := by decide
def m2v2B2Fn_71__c37 : Array Opcode := #[.opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 6, .opSmallInt 13, .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 14, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3f])]
private def m2v2B2Fn_71__b37 : List UInt8 := [0x5b, 0x8a, 0x01, 0x59, 0x79, 0x51, 0x8d, 0x01, 0x5b, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x5c, 0x79, 0x56, 0x5d, 0x8a, 0x53, 0x01, 0x5f, 0x8a, 0x5a, 0x01, 0x45, 0x8a, 0x5c, 0x01, 0x40, 0x8a, 0x5e, 0x5b, 0x8a, 0x01, 0x61, 0x79, 0x53, 0x8a, 0x01, 0x59, 0x79, 0x51, 0x8d, 0x01, 0x5b, 0x79, 0x53, 0x01, 0x3f]
theorem m2v2B2Fn_71__sz_c37 : m2v2B2Fn_71__c37.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c37 : m2v2B2Fn_71__c37.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c37 : (m2v2B2Fn_71__c37.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b37 := by decide
def m2v2B2Fn_71__c38 : Array Opcode := #[.opInvoke, .opSmallInt 7, .opSmallInt 13, .opInvoke, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 15, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x63]), .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .opSmallInt 3, .opMul, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 13, .opSmallInt 13, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x40])]
private def m2v2B2Fn_71__b38 : List UInt8 := [0x8a, 0x57, 0x5d, 0x8a, 0x52, 0x01, 0x5f, 0x8a, 0x93, 0x01, 0x5f, 0x79, 0x5c, 0x01, 0x40, 0x8a, 0x59, 0x01, 0x3e, 0x8a, 0x5f, 0x5b, 0x8a, 0x01, 0x63, 0x01, 0x5b, 0x8a, 0x53, 0x95, 0x01, 0x5b, 0x79, 0x5a, 0x01, 0x3f, 0x8a, 0x5d, 0x5d, 0x8a, 0x57, 0x01, 0x3d, 0x8a, 0x56, 0x01, 0x45, 0x8a, 0x59, 0x01, 0x40]
theorem m2v2B2Fn_71__sz_c38 : m2v2B2Fn_71__c38.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c38 : m2v2B2Fn_71__c38.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c38 : (m2v2B2Fn_71__c38.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b38 := by decide
def m2v2B2Fn_71__c39 : Array Opcode := #[.opInvoke, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 3, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x64]), .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .opSmallInt 10, .opMul, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 14, .opSmallInt 13, .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x65]), .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke]
private def m2v2B2Fn_71__b39 : List UInt8 := [0x8a, 0x5b, 0x01, 0x3e, 0x8a, 0x53, 0x5e, 0x8a, 0x01, 0x64, 0x01, 0x5b, 0x8a, 0x5a, 0x95, 0x01, 0x5b, 0x79, 0x5c, 0x01, 0x3f, 0x8a, 0x5e, 0x5d, 0x8a, 0x5d, 0x01, 0x3d, 0x8a, 0x52, 0x8d, 0x93, 0x01, 0x5f, 0x79, 0x5b, 0x01, 0x40, 0x8a, 0x55, 0x01, 0x3e, 0x8a, 0x93, 0x51, 0x8a, 0x01, 0x65, 0x01, 0x5b, 0x8a]
theorem m2v2B2Fn_71__sz_c39 : m2v2B2Fn_71__c39.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c39 : m2v2B2Fn_71__c39.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c39 : (m2v2B2Fn_71__c39.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b39 := by decide
def m2v2B2Fn_71__c40 : Array Opcode := #[.opSmallInt 12, .opMul, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 15, .opSmallInt 13, .opInvoke, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 6, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .opSmallInt 9, .opMul, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke]
private def m2v2B2Fn_71__b40 : List UInt8 := [0x5c, 0x95, 0x01, 0x5b, 0x79, 0x59, 0x01, 0x3f, 0x8a, 0x5f, 0x5d, 0x8a, 0x5e, 0x01, 0x3d, 0x8a, 0x57, 0x01, 0x45, 0x8a, 0x55, 0x01, 0x3e, 0x8a, 0x56, 0x5b, 0x8a, 0x01, 0x66, 0x01, 0x5b, 0x8a, 0x59, 0x95, 0x01, 0x5b, 0x79, 0x5b, 0x01, 0x3f, 0x8a, 0x53, 0x8d, 0x93, 0x01, 0x5d, 0x79, 0x5f, 0x01, 0x3d, 0x8a]
theorem m2v2B2Fn_71__sz_c40 : m2v2B2Fn_71__c40.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c40 : m2v2B2Fn_71__c40.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c40 : (m2v2B2Fn_71__c40.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b40 := by decide
def m2v2B2Fn_71__c41 : Array Opcode := #[.opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opSmallInt 2, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67]), .push (.direct 1) (ByteArray.mk #[0x5b]), .opInvoke, .opSmallInt 11, .opMul, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 7, .opSmallInt 11]
private def m2v2B2Fn_71__b41 : List UInt8 := [0x5d, 0x01, 0x40, 0x8a, 0x51, 0x8d, 0x93, 0x01, 0x61, 0x79, 0x52, 0x5e, 0x8a, 0x01, 0x67, 0x01, 0x5b, 0x8a, 0x5b, 0x95, 0x01, 0x5b, 0x79, 0x55, 0x01, 0x3f, 0x8a, 0x93, 0x01, 0x5d, 0x79, 0x53, 0x01, 0x5f, 0x8a, 0x5e, 0x01, 0x45, 0x8a, 0x51, 0x8d, 0x93, 0x01, 0x60, 0x79, 0x53, 0x01, 0x3e, 0x8a, 0x57, 0x5b]
theorem m2v2B2Fn_71__sz_c41 : m2v2B2Fn_71__c41.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c41 : m2v2B2Fn_71__c41.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c41 : (m2v2B2Fn_71__c41.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b41 := by decide
def m2v2B2Fn_71__c42 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x68]), .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 5, .opSmallInt 13, .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 15, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 6, .opMul, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 10]
private def m2v2B2Fn_71__b42 : List UInt8 := [0x8a, 0x01, 0x68, 0x01, 0x3b, 0x8a, 0x01, 0x59, 0x79, 0x01, 0x5b, 0x79, 0x53, 0x01, 0x3f, 0x8a, 0x55, 0x5d, 0x8a, 0x57, 0x01, 0x3d, 0x8a, 0x59, 0x01, 0x45, 0x8a, 0x5b, 0x01, 0x40, 0x8a, 0x5d, 0x01, 0x3e, 0x8a, 0x5f, 0x5b, 0x8a, 0x01, 0x62, 0x79, 0x53, 0x8a, 0x01, 0x5a, 0x79, 0x56, 0x95, 0x01, 0x5c, 0x79, 0x5a]
theorem m2v2B2Fn_71__sz_c42 : m2v2B2Fn_71__c42.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c42 : m2v2B2Fn_71__c42.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c42 : (m2v2B2Fn_71__c42.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b42 := by decide
def m2v2B2Fn_71__c43 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 13, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 3, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x64]), .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opSmallInt 2, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 12, .opSmallInt 13, .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x5f]), .opInvoke, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 15, .opMul]
private def m2v2B2Fn_71__b43 : List UInt8 := [0x01, 0x3d, 0x8a, 0x5d, 0x01, 0x45, 0x8a, 0x5b, 0x01, 0x40, 0x8a, 0x55, 0x01, 0x3e, 0x8a, 0x5e, 0x95, 0x93, 0x01, 0x62, 0x79, 0x53, 0x5e, 0x8a, 0x01, 0x64, 0x01, 0x5c, 0x8a, 0x52, 0x8d, 0x01, 0x5c, 0x79, 0x5c, 0x5d, 0x8a, 0x51, 0x01, 0x5f, 0x8a, 0x5e, 0x01, 0x45, 0x8a, 0x55, 0x01, 0x3e, 0x8a, 0x5f, 0x95]
theorem m2v2B2Fn_71__sz_c43 : m2v2B2Fn_71__c43.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c43 : m2v2B2Fn_71__c43.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c43 : (m2v2B2Fn_71__c43.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b43 := by decide
def m2v2B2Fn_71__c44 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x65]), .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opSmallInt 7, .opMul, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 9, .opSmallInt 13, .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 6, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opSmallInt 13, .opMul, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick]
private def m2v2B2Fn_71__b44 : List UInt8 := [0x93, 0x01, 0x62, 0x5f, 0x8a, 0x01, 0x65, 0x01, 0x5c, 0x8a, 0x57, 0x95, 0x01, 0x5c, 0x79, 0x59, 0x5d, 0x8a, 0x53, 0x01, 0x3d, 0x8a, 0x5f, 0x01, 0x40, 0x8a, 0x51, 0x8d, 0x93, 0x01, 0x61, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x62, 0x79, 0x56, 0x5b, 0x8a, 0x01, 0x66, 0x01, 0x5c, 0x8a, 0x5d, 0x95, 0x01, 0x5c, 0x79]
theorem m2v2B2Fn_71__sz_c44 : m2v2B2Fn_71__c44.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c44 : m2v2B2Fn_71__c44.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c44 : (m2v2B2Fn_71__c44.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b44 := by decide
def m2v2B2Fn_71__c45 : Array Opcode := #[.opSmallInt 11, .opSmallInt 13, .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 2, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67]), .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opSmallInt 14, .opMul, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 5, .opSmallInt 13, .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f])]
private def m2v2B2Fn_71__b45 : List UInt8 := [0x5b, 0x5d, 0x8a, 0x5a, 0x01, 0x3d, 0x8a, 0x53, 0x8d, 0x93, 0x01, 0x5f, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x60, 0x79, 0x53, 0x01, 0x3e, 0x8a, 0x93, 0x01, 0x62, 0x79, 0x52, 0x5e, 0x8a, 0x01, 0x67, 0x01, 0x5c, 0x8a, 0x5e, 0x95, 0x01, 0x5c, 0x79, 0x55, 0x5d, 0x8a, 0x5c, 0x01, 0x3d, 0x8a, 0x93, 0x01, 0x5f]
theorem m2v2B2Fn_71__sz_c45 : m2v2B2Fn_71__c45.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c45 : m2v2B2Fn_71__c45.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c45 : (m2v2B2Fn_71__c45.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b45 := by decide
def m2v2B2Fn_71__c46 : Array Opcode := #[.opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 7, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x68]), .push (.direct 1) (ByteArray.mk #[0x5c]), .opInvoke, .opSmallInt 15, .opMul, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 13]
private def m2v2B2Fn_71__b46 : List UInt8 := [0x79, 0x53, 0x01, 0x40, 0x8a, 0x5a, 0x01, 0x3e, 0x8a, 0x56, 0x95, 0x93, 0x01, 0x62, 0x79, 0x57, 0x5b, 0x8a, 0x01, 0x68, 0x01, 0x5c, 0x8a, 0x5f, 0x95, 0x01, 0x5d, 0x79, 0x59, 0x01, 0x3d, 0x8a, 0x56, 0x01, 0x45, 0x8a, 0x5a, 0x01, 0x40, 0x8a, 0x5c, 0x01, 0x3e, 0x8a, 0x52, 0x8d, 0x93, 0x01, 0x62, 0x79, 0x5d]
theorem m2v2B2Fn_71__sz_c46 : m2v2B2Fn_71__c46.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c46 : m2v2B2Fn_71__c46.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c46 : (m2v2B2Fn_71__c46.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b46 := by decide
def m2v2B2Fn_71__c47 : Array Opcode := #[.opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x69]), .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opAdd, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opAdd, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opAdd, .opSmallInt 7, .opMul, .opSmallInt 1, .opInvoke]
private def m2v2B2Fn_71__b47 : List UInt8 := [0x5b, 0x8a, 0x01, 0x69, 0x01, 0x3b, 0x8a, 0x01, 0x52, 0x79, 0x01, 0x4a, 0x79, 0x01, 0x48, 0x79, 0x93, 0x00, 0x8a, 0x01, 0x53, 0x79, 0x01, 0x49, 0x79, 0x01, 0x49, 0x79, 0x93, 0x00, 0x8a, 0x01, 0x4e, 0x79, 0x01, 0x47, 0x79, 0x00, 0x8a, 0x01, 0x46, 0x79, 0x01, 0x44, 0x79, 0x01, 0x43, 0x79, 0x93, 0x57, 0x95, 0x51, 0x8a]
theorem m2v2B2Fn_71__sz_c47 : m2v2B2Fn_71__c47.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c47 : m2v2B2Fn_71__c47.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c47 : (m2v2B2Fn_71__c47.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b47 := by decide
def m2v2B2Fn_71__c48 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opMul, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x51]), .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSub, .opSmallInt 1, .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 2, .opLShiftNum, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4b])]
private def m2v2B2Fn_71__b48 : List UInt8 := [0x01, 0x51, 0x8a, 0x01, 0x47, 0x79, 0x01, 0x54, 0x79, 0x01, 0x50, 0x79, 0x00, 0x8a, 0x57, 0x95, 0x51, 0x8a, 0x01, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x49, 0x79, 0x94, 0x51, 0x8a, 0x00, 0x79, 0x01, 0x52, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x4e, 0x79, 0x52, 0x8d, 0x51, 0x8a, 0x01, 0x42, 0x8a, 0x01, 0x52, 0x8a, 0x01, 0x4b]
theorem m2v2B2Fn_71__sz_c48 : m2v2B2Fn_71__c48.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c48 : m2v2B2Fn_71__c48.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c48 : (m2v2B2Fn_71__c48.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b48 := by decide
def m2v2B2Fn_71__c49 : Array Opcode := #[.opPick, .opSmallInt 3, .opMul, .opSmallInt 2, .opAdd, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .opSmallInt 3, .opMul, .opSmallInt 1, .opAdd, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .op1Add, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x52]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 3, .opPick, .opAdd, .push .op0 ByteArray.empty]
private def m2v2B2Fn_71__b49 : List UInt8 := [0x79, 0x53, 0x95, 0x52, 0x93, 0x51, 0x8a, 0x01, 0x52, 0x79, 0x53, 0x95, 0x51, 0x93, 0x51, 0x8a, 0x01, 0x78, 0x79, 0x01, 0x59, 0x79, 0x8b, 0x00, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x55, 0x79, 0x52, 0x79, 0x00, 0x8a, 0x01, 0x52, 0x8a, 0x01, 0x55, 0x79, 0x01, 0x15, 0x79, 0x53, 0x79, 0x93, 0x00]
theorem m2v2B2Fn_71__sz_c49 : m2v2B2Fn_71__c49.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c49 : m2v2B2Fn_71__c49.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c49 : (m2v2B2Fn_71__c49.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b49 := by decide
def m2v2B2Fn_71__c50 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 3, .opLShiftNum, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 7, .opMul, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSub, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSub, .opSmallInt 1, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .push .op0 ByteArray.empty, .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00])]
private def m2v2B2Fn_71__b50 : List UInt8 := [0x8a, 0x01, 0x7b, 0x79, 0x53, 0x8d, 0x51, 0x8a, 0x52, 0x8a, 0x57, 0x95, 0x01, 0x3f, 0x79, 0x94, 0x01, 0x3e, 0x79, 0x94, 0x01, 0x3d, 0x79, 0x94, 0x01, 0x3c, 0x79, 0x94, 0x01, 0x3b, 0x79, 0x94, 0x01, 0x3a, 0x79, 0x94, 0x01, 0x39, 0x79, 0x94, 0x51, 0x8a, 0x02, 0x8c, 0x00, 0x79, 0x00, 0x58, 0x8a, 0x02, 0x8d, 0x00]
theorem m2v2B2Fn_71__sz_c50 : m2v2B2Fn_71__c50.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c50 : m2v2B2Fn_71__c50.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c50 : (m2v2B2Fn_71__c50.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b50 := by decide
def m2v2B2Fn_71__c51 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x93, 0x00]), .push (.direct 1) (ByteArray.mk #[0x67]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4b]), .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke]
private def m2v2B2Fn_71__b51 : List UInt8 := [0x79, 0x01, 0x18, 0x58, 0x8a, 0x02, 0x8e, 0x00, 0x79, 0x01, 0x30, 0x58, 0x8a, 0x01, 0x70, 0x8a, 0x02, 0x93, 0x00, 0x01, 0x67, 0x8a, 0x00, 0x01, 0x17, 0x79, 0x01, 0x16, 0x79, 0x01, 0x4b, 0x01, 0x4a, 0x8a, 0x00, 0x5a, 0x8a, 0x01, 0x18, 0x01, 0x4c, 0x8a, 0x01, 0x18, 0x5a, 0x8a, 0x01, 0x19, 0x01, 0x4d, 0x8a, 0x01, 0x30, 0x5a, 0x8a, 0x01, 0x1a, 0x01, 0x4e, 0x8a]
theorem m2v2B2Fn_71__sz_c51 : m2v2B2Fn_71__c51.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c51 : m2v2B2Fn_71__c51.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c51 : (m2v2B2Fn_71__c51.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b51 := by decide
def m2v2B2Fn_71__c52 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x77]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x73]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa3, 0x00])]
private def m2v2B2Fn_71__b52 : List UInt8 := [0x01, 0x48, 0x01, 0x49, 0x8a, 0x01, 0x30, 0x01, 0x44, 0x8a, 0x02, 0xa8, 0x00, 0x01, 0x4f, 0x8a, 0x02, 0x20, 0x01, 0x01, 0x77, 0x8a, 0x00, 0x01, 0x4f, 0x8a, 0x01, 0x78, 0x01, 0x60, 0x8a, 0x02, 0xf0, 0x00, 0x01, 0x73, 0x8a, 0x01, 0x18, 0x01, 0x60, 0x8a, 0x02, 0x90, 0x00, 0x01, 0x6d, 0x8a, 0x02, 0x08, 0x01, 0x01, 0x5d, 0x8a, 0x51, 0x01, 0x43, 0x8a, 0x01, 0x60, 0x01, 0x6d, 0x8a, 0x02, 0xd8, 0x00, 0x58, 0x8a, 0x02, 0xa3, 0x00]
theorem m2v2B2Fn_71__sz_c52 : m2v2B2Fn_71__c52.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c52 : m2v2B2Fn_71__c52.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c52 : (m2v2B2Fn_71__c52.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b52 := by decide
def m2v2B2Fn_71__c53 : Array Opcode := #[.opPick, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x76]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4a]), .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x38, 0x01])]
private def m2v2B2Fn_71__b53 : List UInt8 := [0x79, 0x02, 0x50, 0x01, 0x58, 0x8a, 0x01, 0x61, 0x8a, 0x53, 0x01, 0x76, 0x8a, 0x01, 0x4a, 0x01, 0x4a, 0x8a, 0x01, 0x60, 0x5a, 0x8a, 0x01, 0x18, 0x01, 0x4c, 0x8a, 0x01, 0x78, 0x5a, 0x8a, 0x01, 0x19, 0x01, 0x4d, 0x8a, 0x02, 0x90, 0x00, 0x5a, 0x8a, 0x01, 0x1a, 0x01, 0x4e, 0x8a, 0x02, 0xa8, 0x00, 0x01, 0x49, 0x8a, 0x01, 0x48, 0x01, 0x44, 0x8a, 0x02, 0xc0, 0x00, 0x01, 0x4f, 0x8a, 0x02, 0x38, 0x01]
theorem m2v2B2Fn_71__sz_c53 : m2v2B2Fn_71__c53.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c53 : m2v2B2Fn_71__c53.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c53 : (m2v2B2Fn_71__c53.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b53 := by decide
def m2v2B2Fn_71__c54 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x77]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x73]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x6d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa3, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x76]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49])]
private def m2v2B2Fn_71__b54 : List UInt8 := [0x01, 0x77, 0x8a, 0x02, 0x68, 0x01, 0x01, 0x4f, 0x8a, 0x02, 0xe0, 0x01, 0x01, 0x60, 0x8a, 0x02, 0x58, 0x02, 0x01, 0x73, 0x8a, 0x02, 0x80, 0x01, 0x01, 0x60, 0x8a, 0x02, 0xf8, 0x01, 0x01, 0x6d, 0x8a, 0x02, 0x70, 0x02, 0x01, 0x5d, 0x8a, 0x51, 0x01, 0x43, 0x8a, 0x02, 0xc8, 0x01, 0x01, 0x6d, 0x8a, 0x02, 0x40, 0x02, 0x58, 0x8a, 0x02, 0xa3, 0x00, 0x79, 0x02, 0xb8, 0x02, 0x58, 0x8a, 0x01, 0x61, 0x8a, 0x54, 0x01, 0x76, 0x8a, 0x01, 0x49]
theorem m2v2B2Fn_71__sz_c54 : m2v2B2Fn_71__c54.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c54 : m2v2B2Fn_71__c54.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c54 : (m2v2B2Fn_71__c54.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b54 := by decide
def m2v2B2Fn_71__c55 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5c]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5d]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5e]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x77]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x73])]
private def m2v2B2Fn_71__b55 : List UInt8 := [0x01, 0x4a, 0x8a, 0x02, 0xc0, 0x00, 0x5a, 0x8a, 0x01, 0x5c, 0x01, 0x4c, 0x8a, 0x02, 0xd8, 0x00, 0x5a, 0x8a, 0x01, 0x5d, 0x01, 0x4d, 0x8a, 0x02, 0xf0, 0x00, 0x5a, 0x8a, 0x01, 0x5e, 0x01, 0x4e, 0x8a, 0x02, 0x08, 0x01, 0x01, 0x49, 0x8a, 0x02, 0x98, 0x01, 0x01, 0x44, 0x8a, 0x02, 0x10, 0x02, 0x01, 0x4f, 0x8a, 0x02, 0x88, 0x02, 0x01, 0x77, 0x8a, 0x02, 0x58, 0x02, 0x01, 0x44, 0x8a, 0x02, 0x80, 0x01, 0x01, 0x4f, 0x8a, 0x02, 0xf8, 0x01, 0x01, 0x73]
theorem m2v2B2Fn_71__sz_c55 : m2v2B2Fn_71__c55.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c55 : m2v2B2Fn_71__c55.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c55 : (m2v2B2Fn_71__c55.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b55 := by decide
def m2v2B2Fn_71__c56 : Array Opcode := #[.opInvoke, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push (.direct 1) (ByteArray.mk #[0x60]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opAdd, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x76]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5c]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke]
private def m2v2B2Fn_71__b56 : List UInt8 := [0x8a, 0x02, 0x70, 0x02, 0x01, 0x4f, 0x8a, 0x02, 0x98, 0x01, 0x01, 0x60, 0x8a, 0x02, 0x10, 0x02, 0x01, 0x5d, 0x8a, 0x51, 0x01, 0x4c, 0x79, 0x01, 0x30, 0x01, 0x4e, 0x79, 0x01, 0x30, 0x93, 0x51, 0x8a, 0x01, 0x61, 0x8a, 0x55, 0x01, 0x76, 0x8a, 0x01, 0x48, 0x01, 0x4a, 0x8a, 0x02, 0x20, 0x01, 0x5a, 0x8a, 0x01, 0x5c, 0x01, 0x4c, 0x8a, 0x02, 0x38, 0x01, 0x5a, 0x8a, 0x01, 0x16, 0x01, 0x4d, 0x8a]
theorem m2v2B2Fn_71__sz_c56 : m2v2B2Fn_71__c56.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c56 : m2v2B2Fn_71__c56.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c56 : (m2v2B2Fn_71__c56.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b56 := by decide
def m2v2B2Fn_71__c57 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opSmallInt 15, .opInvoke]
private def m2v2B2Fn_71__b57 : List UInt8 := [0x02, 0x50, 0x01, 0x5a, 0x8a, 0x01, 0x17, 0x01, 0x4e, 0x8a, 0x02, 0x68, 0x01, 0x01, 0x49, 0x8a, 0x02, 0xb0, 0x01, 0x01, 0x44, 0x8a, 0x02, 0x28, 0x02, 0x01, 0x4f, 0x8a, 0x02, 0xa0, 0x02, 0x01, 0x54, 0x8a, 0x51, 0x01, 0x4c, 0x79, 0x00, 0x01, 0x4e, 0x79, 0x01, 0x41, 0x8a, 0x01, 0x65, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x6d, 0x79, 0x02, 0xa0, 0x00, 0x79, 0x00, 0x01, 0x50, 0x8a, 0x01, 0x19, 0x5f, 0x8a]
theorem m2v2B2Fn_71__sz_c57 : m2v2B2Fn_71__c57.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c57 : m2v2B2Fn_71__c57.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c57 : (m2v2B2Fn_71__c57.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b57 := by decide
def m2v2B2Fn_71__c58 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .op1Add, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick]
private def m2v2B2Fn_71__b58 : List UInt8 := [0x01, 0x6e, 0x79, 0x01, 0x43, 0x8a, 0x01, 0x78, 0x01, 0x50, 0x8a, 0x01, 0x70, 0x79, 0x01, 0x2f, 0x79, 0x8b, 0x60, 0x8a, 0x01, 0x43, 0x8a, 0x02, 0xf0, 0x00, 0x01, 0x5d, 0x8a, 0x01, 0x1b, 0x79, 0x01, 0x6e, 0x79, 0x01, 0x43, 0x8a, 0x01, 0x18, 0x01, 0x50, 0x8a, 0x01, 0x1a, 0x5f, 0x8a, 0x01, 0x6f, 0x79, 0x02, 0xa2, 0x00, 0x79, 0x02, 0x90, 0x00, 0x01, 0x50, 0x8a, 0x01, 0x71, 0x79]
theorem m2v2B2Fn_71__sz_c58 : m2v2B2Fn_71__c58.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c58 : m2v2B2Fn_71__c58.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c58 : (m2v2B2Fn_71__c58.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b58 := by decide
def m2v2B2Fn_71__c59 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 9, .opAdd, .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x69]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke]
private def m2v2B2Fn_71__b59 : List UInt8 := [0x01, 0x30, 0x79, 0x59, 0x93, 0x60, 0x8a, 0x02, 0xa2, 0x00, 0x79, 0x02, 0x08, 0x01, 0x58, 0x8a, 0x01, 0x61, 0x8a, 0x56, 0x01, 0x69, 0x8a, 0x01, 0x47, 0x01, 0x4a, 0x8a, 0x02, 0x80, 0x01, 0x5a, 0x8a, 0x01, 0x14, 0x01, 0x4c, 0x8a, 0x02, 0x98, 0x01, 0x5a, 0x8a, 0x01, 0x15, 0x01, 0x4d, 0x8a, 0x02, 0xb0, 0x01, 0x5a, 0x8a, 0x01, 0x17, 0x01, 0x4e, 0x8a, 0x02, 0xc8, 0x01, 0x01, 0x49, 0x8a]
theorem m2v2B2Fn_71__sz_c59 : m2v2B2Fn_71__c59.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c59 : m2v2B2Fn_71__c59.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c59 : (m2v2B2Fn_71__c59.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b59 := by decide
def m2v2B2Fn_71__c60 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6e]), .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opAdd, .opSmallInt 16, .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x6a]), .opInvoke]
private def m2v2B2Fn_71__b60 : List UInt8 := [0x02, 0xd0, 0x02, 0x01, 0x6e, 0x8a, 0x01, 0x48, 0x01, 0x44, 0x8a, 0x02, 0xc0, 0x00, 0x01, 0x54, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x6c, 0x79, 0x02, 0x9f, 0x00, 0x79, 0x01, 0x30, 0x01, 0x50, 0x8a, 0x01, 0x6e, 0x5f, 0x8a, 0x01, 0x6d, 0x79, 0x02, 0xa0, 0x00, 0x79, 0x02, 0xa8, 0x00, 0x01, 0x50, 0x8a, 0x01, 0x6f, 0x79, 0x01, 0x19, 0x79, 0x01, 0x2f, 0x79, 0x93, 0x60, 0x8a, 0x02, 0xa0, 0x00, 0x01, 0x6a, 0x8a]
theorem m2v2B2Fn_71__sz_c60 : m2v2B2Fn_71__c60.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c60 : m2v2B2Fn_71__c60.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c60 : (m2v2B2Fn_71__c60.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b60 := by decide
def m2v2B2Fn_71__c61 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x65]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6f]), .opSmallInt 15, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0x50]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opAdd, .op1Add, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x1a])]
private def m2v2B2Fn_71__b61 : List UInt8 := [0x01, 0x41, 0x8a, 0x01, 0x65, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x6d, 0x79, 0x01, 0x43, 0x8a, 0x02, 0xb8, 0x02, 0x01, 0x50, 0x8a, 0x01, 0x6f, 0x5f, 0x8a, 0x01, 0x6e, 0x79, 0x01, 0x43, 0x8a, 0x02, 0x68, 0x01, 0x01, 0x50, 0x8a, 0x01, 0x70, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x30, 0x79, 0x93, 0x8b, 0x60, 0x8a, 0x01, 0x43, 0x8a, 0x02, 0xe0, 0x01, 0x01, 0x5d, 0x8a, 0x54, 0x01, 0x1a]
theorem m2v2B2Fn_71__sz_c61 : m2v2B2Fn_71__c61.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c61 : m2v2B2Fn_71__c61.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c61 : (m2v2B2Fn_71__c61.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b61 := by decide
def m2v2B2Fn_71__c62 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .push (.direct 1) (ByteArray.mk #[0x61]), .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x69]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xf8, 0x01]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02])]
private def m2v2B2Fn_71__b62 : List UInt8 := [0x79, 0x01, 0x27, 0x79, 0x01, 0x71, 0x79, 0x01, 0x30, 0x01, 0x3b, 0x8a, 0x01, 0x56, 0x79, 0x01, 0x61, 0x8a, 0x57, 0x01, 0x69, 0x8a, 0x01, 0x46, 0x01, 0x4a, 0x8a, 0x02, 0xe0, 0x01, 0x5a, 0x8a, 0x01, 0x15, 0x01, 0x4c, 0x8a, 0x02, 0xf8, 0x01, 0x5a, 0x8a, 0x01, 0x18, 0x01, 0x4d, 0x8a, 0x02, 0x10, 0x02, 0x5a, 0x8a, 0x01, 0x19, 0x01, 0x4e, 0x8a, 0x02, 0x28, 0x02, 0x01, 0x49, 0x8a, 0x02, 0xe8, 0x02]
theorem m2v2B2Fn_71__sz_c62 : m2v2B2Fn_71__c62.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c62 : m2v2B2Fn_71__c62.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c62 : (m2v2B2Fn_71__c62.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b62 := by decide
def m2v2B2Fn_71__c63 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 8, .opAdd, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x74]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opSmallInt 8]
private def m2v2B2Fn_71__b63 : List UInt8 := [0x01, 0x6e, 0x8a, 0x01, 0x60, 0x01, 0x44, 0x8a, 0x02, 0xd8, 0x00, 0x01, 0x54, 0x8a, 0x54, 0x01, 0x18, 0x79, 0x01, 0x24, 0x79, 0x01, 0x6f, 0x79, 0x01, 0x2e, 0x79, 0x58, 0x93, 0x60, 0x8a, 0x01, 0x53, 0x79, 0x01, 0x41, 0x8a, 0x01, 0x74, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x70, 0x79, 0x01, 0x2d, 0x79, 0x53, 0x8a, 0x01, 0x72, 0x79, 0x01, 0x31, 0x79, 0x58]
theorem m2v2B2Fn_71__sz_c63 : m2v2B2Fn_71__c63.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c63 : m2v2B2Fn_71__c63.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c63 : (m2v2B2Fn_71__c63.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b63 := by decide
def m2v2B2Fn_71__c64 : Array Opcode := #[.opAdd, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .push (.direct 1) (ByteArray.mk #[0x72]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .op1Add, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x69]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x58, 0x02])]
private def m2v2B2Fn_71__b64 : List UInt8 := [0x93, 0x60, 0x8a, 0x01, 0x59, 0x01, 0x72, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x71, 0x79, 0x01, 0x2d, 0x79, 0x53, 0x8a, 0x01, 0x73, 0x79, 0x01, 0x32, 0x79, 0x8b, 0x60, 0x8a, 0x01, 0x61, 0x79, 0x01, 0x53, 0x8a, 0x01, 0x66, 0x8a, 0x58, 0x01, 0x69, 0x8a, 0x01, 0x45, 0x01, 0x4a, 0x8a, 0x02, 0x40, 0x02, 0x5a, 0x8a, 0x01, 0x17, 0x01, 0x4c, 0x8a, 0x02, 0x58, 0x02]
theorem m2v2B2Fn_71__sz_c64 : m2v2B2Fn_71__c64.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c64 : m2v2B2Fn_71__c64.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c64 : (m2v2B2Fn_71__c64.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b64 := by decide
def m2v2B2Fn_71__c65 : Array Opcode := #[.opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x54]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick]
private def m2v2B2Fn_71__b65 : List UInt8 := [0x5a, 0x8a, 0x01, 0x18, 0x01, 0x4d, 0x8a, 0x02, 0x70, 0x02, 0x5a, 0x8a, 0x01, 0x14, 0x01, 0x4e, 0x8a, 0x02, 0x88, 0x02, 0x01, 0x49, 0x8a, 0x02, 0x88, 0x02, 0x01, 0x6e, 0x8a, 0x02, 0x38, 0x01, 0x01, 0x44, 0x8a, 0x02, 0xb0, 0x01, 0x01, 0x54, 0x8a, 0x01, 0x31, 0x79, 0x53, 0x01, 0x2d, 0x79, 0x01, 0x2c, 0x79, 0x01, 0x6f, 0x79, 0x01, 0x2a, 0x79, 0x53, 0x8a, 0x01, 0x71, 0x79, 0x01, 0x30, 0x79]
theorem m2v2B2Fn_71__sz_c65 : m2v2B2Fn_71__c65.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c65 : m2v2B2Fn_71__c65.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c65 : (m2v2B2Fn_71__c65.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b65 := by decide
def m2v2B2Fn_71__c66 : Array Opcode := #[.opSmallInt 9, .opAdd, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x74]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x63]), .push (.direct 1) (ByteArray.mk #[0x72]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 4, .opSmallInt 14, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5d])]
private def m2v2B2Fn_71__b66 : List UInt8 := [0x59, 0x93, 0x60, 0x8a, 0x01, 0x57, 0x79, 0x01, 0x53, 0x8a, 0x01, 0x74, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x70, 0x79, 0x01, 0x2a, 0x79, 0x53, 0x8a, 0x01, 0x72, 0x79, 0x01, 0x31, 0x01, 0x3b, 0x8a, 0x01, 0x63, 0x01, 0x72, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x71, 0x79, 0x01, 0x2e, 0x79, 0x53, 0x8a, 0x01, 0x73, 0x79, 0x54, 0x5e, 0x8a, 0x01, 0x5d]
theorem m2v2B2Fn_71__sz_c66 : m2v2B2Fn_71__c66.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c66 : m2v2B2Fn_71__c66.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c66 : (m2v2B2Fn_71__c66.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b66 := by decide
def m2v2B2Fn_71__c67 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x69]), .opInvoke, .opSmallInt 12, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x6e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x54])]
private def m2v2B2Fn_71__b67 : List UInt8 := [0x79, 0x01, 0x53, 0x8a, 0x01, 0x66, 0x8a, 0x59, 0x01, 0x69, 0x8a, 0x5c, 0x01, 0x4a, 0x8a, 0x02, 0xa0, 0x02, 0x5a, 0x8a, 0x01, 0x13, 0x01, 0x4c, 0x8a, 0x02, 0xb8, 0x02, 0x5a, 0x8a, 0x01, 0x14, 0x01, 0x4d, 0x8a, 0x02, 0xd0, 0x02, 0x5a, 0x8a, 0x01, 0x15, 0x01, 0x4e, 0x8a, 0x02, 0xe8, 0x02, 0x01, 0x49, 0x8a, 0x02, 0xa0, 0x02, 0x01, 0x6e, 0x8a, 0x02, 0x50, 0x01, 0x01, 0x44, 0x8a, 0x02, 0xc8, 0x01, 0x01, 0x54]
theorem m2v2B2Fn_71__sz_c67 : m2v2B2Fn_71__c67.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c67 : m2v2B2Fn_71__c67.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c67 : (m2v2B2Fn_71__c67.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b67 := by decide
def m2v2B2Fn_71__c68 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x74]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x5b]), .push (.direct 1) (ByteArray.mk #[0x72]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x53]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opInvoke, .opSmallInt 10, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opFromAltStack, .opDrop, .opSmallInt 5, .opInvoke]
private def m2v2B2Fn_71__b68 : List UInt8 := [0x8a, 0x01, 0x31, 0x79, 0x53, 0x01, 0x2d, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x4b, 0x79, 0x01, 0x53, 0x8a, 0x01, 0x74, 0x8a, 0x01, 0x2c, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x5b, 0x01, 0x72, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x53, 0x8a, 0x01, 0x66, 0x8a, 0x5a, 0x01, 0x3b, 0x8a, 0x6c, 0x75, 0x55, 0x8a]
theorem m2v2B2Fn_71__sz_c68 : m2v2B2Fn_71__c68.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c68 : m2v2B2Fn_71__c68.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c68 : (m2v2B2Fn_71__c68.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b68 := by decide
def m2v2B2Fn_71__c69 : Array Opcode := #[.opToAltStack, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opInvoke, .opFromAltStack, .opFromAltStack, .opSwap]
private def m2v2B2Fn_71__b69 : List UInt8 := [0x6b, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x01, 0x57, 0x8a, 0x6c, 0x6c, 0x7c]
theorem m2v2B2Fn_71__sz_c69 : m2v2B2Fn_71__c69.size = 16 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__val_c69 : m2v2B2Fn_71__c69.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__enc_c69 : (m2v2B2Fn_71__c69.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B2Fn_71__b69 := by decide
def m2v2B2Fn_71__t0_0 : Array Opcode := m2v2B2Fn_71__c0 ++ m2v2B2Fn_71__c1
theorem m2v2B2Fn_71__sz_t0_0 : m2v2B2Fn_71__t0_0.size = 80 := by simp [m2v2B2Fn_71__t0_0, m2v2B2Fn_71__sz_c0, m2v2B2Fn_71__sz_c1]
def m2v2B2Fn_71__t0_1 : Array Opcode := m2v2B2Fn_71__c2 ++ m2v2B2Fn_71__c3
theorem m2v2B2Fn_71__sz_t0_1 : m2v2B2Fn_71__t0_1.size = 80 := by simp [m2v2B2Fn_71__t0_1, m2v2B2Fn_71__sz_c2, m2v2B2Fn_71__sz_c3]
def m2v2B2Fn_71__t0_2 : Array Opcode := m2v2B2Fn_71__c4 ++ m2v2B2Fn_71__c5
theorem m2v2B2Fn_71__sz_t0_2 : m2v2B2Fn_71__t0_2.size = 80 := by simp [m2v2B2Fn_71__t0_2, m2v2B2Fn_71__sz_c4, m2v2B2Fn_71__sz_c5]
def m2v2B2Fn_71__t0_3 : Array Opcode := m2v2B2Fn_71__c6 ++ m2v2B2Fn_71__c7
theorem m2v2B2Fn_71__sz_t0_3 : m2v2B2Fn_71__t0_3.size = 80 := by simp [m2v2B2Fn_71__t0_3, m2v2B2Fn_71__sz_c6, m2v2B2Fn_71__sz_c7]
def m2v2B2Fn_71__t0_4 : Array Opcode := m2v2B2Fn_71__c8 ++ m2v2B2Fn_71__c9
theorem m2v2B2Fn_71__sz_t0_4 : m2v2B2Fn_71__t0_4.size = 80 := by simp [m2v2B2Fn_71__t0_4, m2v2B2Fn_71__sz_c8, m2v2B2Fn_71__sz_c9]
def m2v2B2Fn_71__t0_5 : Array Opcode := m2v2B2Fn_71__c10 ++ m2v2B2Fn_71__c11
theorem m2v2B2Fn_71__sz_t0_5 : m2v2B2Fn_71__t0_5.size = 80 := by simp [m2v2B2Fn_71__t0_5, m2v2B2Fn_71__sz_c10, m2v2B2Fn_71__sz_c11]
def m2v2B2Fn_71__t0_6 : Array Opcode := m2v2B2Fn_71__c12 ++ m2v2B2Fn_71__c13
theorem m2v2B2Fn_71__sz_t0_6 : m2v2B2Fn_71__t0_6.size = 80 := by simp [m2v2B2Fn_71__t0_6, m2v2B2Fn_71__sz_c12, m2v2B2Fn_71__sz_c13]
def m2v2B2Fn_71__t0_7 : Array Opcode := m2v2B2Fn_71__c14 ++ m2v2B2Fn_71__c15
theorem m2v2B2Fn_71__sz_t0_7 : m2v2B2Fn_71__t0_7.size = 80 := by simp [m2v2B2Fn_71__t0_7, m2v2B2Fn_71__sz_c14, m2v2B2Fn_71__sz_c15]
def m2v2B2Fn_71__t0_8 : Array Opcode := m2v2B2Fn_71__c16 ++ m2v2B2Fn_71__c17
theorem m2v2B2Fn_71__sz_t0_8 : m2v2B2Fn_71__t0_8.size = 80 := by simp [m2v2B2Fn_71__t0_8, m2v2B2Fn_71__sz_c16, m2v2B2Fn_71__sz_c17]
def m2v2B2Fn_71__t0_9 : Array Opcode := m2v2B2Fn_71__c18 ++ m2v2B2Fn_71__c19
theorem m2v2B2Fn_71__sz_t0_9 : m2v2B2Fn_71__t0_9.size = 80 := by simp [m2v2B2Fn_71__t0_9, m2v2B2Fn_71__sz_c18, m2v2B2Fn_71__sz_c19]
def m2v2B2Fn_71__t0_10 : Array Opcode := m2v2B2Fn_71__c20 ++ m2v2B2Fn_71__c21
theorem m2v2B2Fn_71__sz_t0_10 : m2v2B2Fn_71__t0_10.size = 80 := by simp [m2v2B2Fn_71__t0_10, m2v2B2Fn_71__sz_c20, m2v2B2Fn_71__sz_c21]
def m2v2B2Fn_71__t0_11 : Array Opcode := m2v2B2Fn_71__c22 ++ m2v2B2Fn_71__c23
theorem m2v2B2Fn_71__sz_t0_11 : m2v2B2Fn_71__t0_11.size = 80 := by simp [m2v2B2Fn_71__t0_11, m2v2B2Fn_71__sz_c22, m2v2B2Fn_71__sz_c23]
def m2v2B2Fn_71__t0_12 : Array Opcode := m2v2B2Fn_71__c24 ++ m2v2B2Fn_71__c25
theorem m2v2B2Fn_71__sz_t0_12 : m2v2B2Fn_71__t0_12.size = 80 := by simp [m2v2B2Fn_71__t0_12, m2v2B2Fn_71__sz_c24, m2v2B2Fn_71__sz_c25]
def m2v2B2Fn_71__t0_13 : Array Opcode := m2v2B2Fn_71__c26 ++ m2v2B2Fn_71__c27
theorem m2v2B2Fn_71__sz_t0_13 : m2v2B2Fn_71__t0_13.size = 80 := by simp [m2v2B2Fn_71__t0_13, m2v2B2Fn_71__sz_c26, m2v2B2Fn_71__sz_c27]
def m2v2B2Fn_71__t0_14 : Array Opcode := m2v2B2Fn_71__c28 ++ m2v2B2Fn_71__c29
theorem m2v2B2Fn_71__sz_t0_14 : m2v2B2Fn_71__t0_14.size = 80 := by simp [m2v2B2Fn_71__t0_14, m2v2B2Fn_71__sz_c28, m2v2B2Fn_71__sz_c29]
def m2v2B2Fn_71__t0_15 : Array Opcode := m2v2B2Fn_71__c30 ++ m2v2B2Fn_71__c31
theorem m2v2B2Fn_71__sz_t0_15 : m2v2B2Fn_71__t0_15.size = 80 := by simp [m2v2B2Fn_71__t0_15, m2v2B2Fn_71__sz_c30, m2v2B2Fn_71__sz_c31]
def m2v2B2Fn_71__t0_16 : Array Opcode := m2v2B2Fn_71__c32 ++ m2v2B2Fn_71__c33
theorem m2v2B2Fn_71__sz_t0_16 : m2v2B2Fn_71__t0_16.size = 80 := by simp [m2v2B2Fn_71__t0_16, m2v2B2Fn_71__sz_c32, m2v2B2Fn_71__sz_c33]
def m2v2B2Fn_71__t0_17 : Array Opcode := m2v2B2Fn_71__c34 ++ m2v2B2Fn_71__c35
theorem m2v2B2Fn_71__sz_t0_17 : m2v2B2Fn_71__t0_17.size = 80 := by simp [m2v2B2Fn_71__t0_17, m2v2B2Fn_71__sz_c34, m2v2B2Fn_71__sz_c35]
def m2v2B2Fn_71__t0_18 : Array Opcode := m2v2B2Fn_71__c36 ++ m2v2B2Fn_71__c37
theorem m2v2B2Fn_71__sz_t0_18 : m2v2B2Fn_71__t0_18.size = 80 := by simp [m2v2B2Fn_71__t0_18, m2v2B2Fn_71__sz_c36, m2v2B2Fn_71__sz_c37]
def m2v2B2Fn_71__t0_19 : Array Opcode := m2v2B2Fn_71__c38 ++ m2v2B2Fn_71__c39
theorem m2v2B2Fn_71__sz_t0_19 : m2v2B2Fn_71__t0_19.size = 80 := by simp [m2v2B2Fn_71__t0_19, m2v2B2Fn_71__sz_c38, m2v2B2Fn_71__sz_c39]
def m2v2B2Fn_71__t0_20 : Array Opcode := m2v2B2Fn_71__c40 ++ m2v2B2Fn_71__c41
theorem m2v2B2Fn_71__sz_t0_20 : m2v2B2Fn_71__t0_20.size = 80 := by simp [m2v2B2Fn_71__t0_20, m2v2B2Fn_71__sz_c40, m2v2B2Fn_71__sz_c41]
def m2v2B2Fn_71__t0_21 : Array Opcode := m2v2B2Fn_71__c42 ++ m2v2B2Fn_71__c43
theorem m2v2B2Fn_71__sz_t0_21 : m2v2B2Fn_71__t0_21.size = 80 := by simp [m2v2B2Fn_71__t0_21, m2v2B2Fn_71__sz_c42, m2v2B2Fn_71__sz_c43]
def m2v2B2Fn_71__t0_22 : Array Opcode := m2v2B2Fn_71__c44 ++ m2v2B2Fn_71__c45
theorem m2v2B2Fn_71__sz_t0_22 : m2v2B2Fn_71__t0_22.size = 80 := by simp [m2v2B2Fn_71__t0_22, m2v2B2Fn_71__sz_c44, m2v2B2Fn_71__sz_c45]
def m2v2B2Fn_71__t0_23 : Array Opcode := m2v2B2Fn_71__c46 ++ m2v2B2Fn_71__c47
theorem m2v2B2Fn_71__sz_t0_23 : m2v2B2Fn_71__t0_23.size = 80 := by simp [m2v2B2Fn_71__t0_23, m2v2B2Fn_71__sz_c46, m2v2B2Fn_71__sz_c47]
def m2v2B2Fn_71__t0_24 : Array Opcode := m2v2B2Fn_71__c48 ++ m2v2B2Fn_71__c49
theorem m2v2B2Fn_71__sz_t0_24 : m2v2B2Fn_71__t0_24.size = 80 := by simp [m2v2B2Fn_71__t0_24, m2v2B2Fn_71__sz_c48, m2v2B2Fn_71__sz_c49]
def m2v2B2Fn_71__t0_25 : Array Opcode := m2v2B2Fn_71__c50 ++ m2v2B2Fn_71__c51
theorem m2v2B2Fn_71__sz_t0_25 : m2v2B2Fn_71__t0_25.size = 80 := by simp [m2v2B2Fn_71__t0_25, m2v2B2Fn_71__sz_c50, m2v2B2Fn_71__sz_c51]
def m2v2B2Fn_71__t0_26 : Array Opcode := m2v2B2Fn_71__c52 ++ m2v2B2Fn_71__c53
theorem m2v2B2Fn_71__sz_t0_26 : m2v2B2Fn_71__t0_26.size = 80 := by simp [m2v2B2Fn_71__t0_26, m2v2B2Fn_71__sz_c52, m2v2B2Fn_71__sz_c53]
def m2v2B2Fn_71__t0_27 : Array Opcode := m2v2B2Fn_71__c54 ++ m2v2B2Fn_71__c55
theorem m2v2B2Fn_71__sz_t0_27 : m2v2B2Fn_71__t0_27.size = 80 := by simp [m2v2B2Fn_71__t0_27, m2v2B2Fn_71__sz_c54, m2v2B2Fn_71__sz_c55]
def m2v2B2Fn_71__t0_28 : Array Opcode := m2v2B2Fn_71__c56 ++ m2v2B2Fn_71__c57
theorem m2v2B2Fn_71__sz_t0_28 : m2v2B2Fn_71__t0_28.size = 80 := by simp [m2v2B2Fn_71__t0_28, m2v2B2Fn_71__sz_c56, m2v2B2Fn_71__sz_c57]
def m2v2B2Fn_71__t0_29 : Array Opcode := m2v2B2Fn_71__c58 ++ m2v2B2Fn_71__c59
theorem m2v2B2Fn_71__sz_t0_29 : m2v2B2Fn_71__t0_29.size = 80 := by simp [m2v2B2Fn_71__t0_29, m2v2B2Fn_71__sz_c58, m2v2B2Fn_71__sz_c59]
def m2v2B2Fn_71__t0_30 : Array Opcode := m2v2B2Fn_71__c60 ++ m2v2B2Fn_71__c61
theorem m2v2B2Fn_71__sz_t0_30 : m2v2B2Fn_71__t0_30.size = 80 := by simp [m2v2B2Fn_71__t0_30, m2v2B2Fn_71__sz_c60, m2v2B2Fn_71__sz_c61]
def m2v2B2Fn_71__t0_31 : Array Opcode := m2v2B2Fn_71__c62 ++ m2v2B2Fn_71__c63
theorem m2v2B2Fn_71__sz_t0_31 : m2v2B2Fn_71__t0_31.size = 80 := by simp [m2v2B2Fn_71__t0_31, m2v2B2Fn_71__sz_c62, m2v2B2Fn_71__sz_c63]
def m2v2B2Fn_71__t0_32 : Array Opcode := m2v2B2Fn_71__c64 ++ m2v2B2Fn_71__c65
theorem m2v2B2Fn_71__sz_t0_32 : m2v2B2Fn_71__t0_32.size = 80 := by simp [m2v2B2Fn_71__t0_32, m2v2B2Fn_71__sz_c64, m2v2B2Fn_71__sz_c65]
def m2v2B2Fn_71__t0_33 : Array Opcode := m2v2B2Fn_71__c66 ++ m2v2B2Fn_71__c67
theorem m2v2B2Fn_71__sz_t0_33 : m2v2B2Fn_71__t0_33.size = 80 := by simp [m2v2B2Fn_71__t0_33, m2v2B2Fn_71__sz_c66, m2v2B2Fn_71__sz_c67]
def m2v2B2Fn_71__t0_34 : Array Opcode := m2v2B2Fn_71__c68 ++ m2v2B2Fn_71__c69
theorem m2v2B2Fn_71__sz_t0_34 : m2v2B2Fn_71__t0_34.size = 56 := by simp [m2v2B2Fn_71__t0_34, m2v2B2Fn_71__sz_c68, m2v2B2Fn_71__sz_c69]
def m2v2B2Fn_71__t1_0 : Array Opcode := m2v2B2Fn_71__t0_0 ++ m2v2B2Fn_71__t0_1
theorem m2v2B2Fn_71__sz_t1_0 : m2v2B2Fn_71__t1_0.size = 160 := by simp [m2v2B2Fn_71__t1_0, m2v2B2Fn_71__sz_t0_0, m2v2B2Fn_71__sz_t0_1]
def m2v2B2Fn_71__t1_1 : Array Opcode := m2v2B2Fn_71__t0_2 ++ m2v2B2Fn_71__t0_3
theorem m2v2B2Fn_71__sz_t1_1 : m2v2B2Fn_71__t1_1.size = 160 := by simp [m2v2B2Fn_71__t1_1, m2v2B2Fn_71__sz_t0_2, m2v2B2Fn_71__sz_t0_3]
def m2v2B2Fn_71__t1_2 : Array Opcode := m2v2B2Fn_71__t0_4 ++ m2v2B2Fn_71__t0_5
theorem m2v2B2Fn_71__sz_t1_2 : m2v2B2Fn_71__t1_2.size = 160 := by simp [m2v2B2Fn_71__t1_2, m2v2B2Fn_71__sz_t0_4, m2v2B2Fn_71__sz_t0_5]
def m2v2B2Fn_71__t1_3 : Array Opcode := m2v2B2Fn_71__t0_6 ++ m2v2B2Fn_71__t0_7
theorem m2v2B2Fn_71__sz_t1_3 : m2v2B2Fn_71__t1_3.size = 160 := by simp [m2v2B2Fn_71__t1_3, m2v2B2Fn_71__sz_t0_6, m2v2B2Fn_71__sz_t0_7]
def m2v2B2Fn_71__t1_4 : Array Opcode := m2v2B2Fn_71__t0_8 ++ m2v2B2Fn_71__t0_9
theorem m2v2B2Fn_71__sz_t1_4 : m2v2B2Fn_71__t1_4.size = 160 := by simp [m2v2B2Fn_71__t1_4, m2v2B2Fn_71__sz_t0_8, m2v2B2Fn_71__sz_t0_9]
def m2v2B2Fn_71__t1_5 : Array Opcode := m2v2B2Fn_71__t0_10 ++ m2v2B2Fn_71__t0_11
theorem m2v2B2Fn_71__sz_t1_5 : m2v2B2Fn_71__t1_5.size = 160 := by simp [m2v2B2Fn_71__t1_5, m2v2B2Fn_71__sz_t0_10, m2v2B2Fn_71__sz_t0_11]
def m2v2B2Fn_71__t1_6 : Array Opcode := m2v2B2Fn_71__t0_12 ++ m2v2B2Fn_71__t0_13
theorem m2v2B2Fn_71__sz_t1_6 : m2v2B2Fn_71__t1_6.size = 160 := by simp [m2v2B2Fn_71__t1_6, m2v2B2Fn_71__sz_t0_12, m2v2B2Fn_71__sz_t0_13]
def m2v2B2Fn_71__t1_7 : Array Opcode := m2v2B2Fn_71__t0_14 ++ m2v2B2Fn_71__t0_15
theorem m2v2B2Fn_71__sz_t1_7 : m2v2B2Fn_71__t1_7.size = 160 := by simp [m2v2B2Fn_71__t1_7, m2v2B2Fn_71__sz_t0_14, m2v2B2Fn_71__sz_t0_15]
def m2v2B2Fn_71__t1_8 : Array Opcode := m2v2B2Fn_71__t0_16 ++ m2v2B2Fn_71__t0_17
theorem m2v2B2Fn_71__sz_t1_8 : m2v2B2Fn_71__t1_8.size = 160 := by simp [m2v2B2Fn_71__t1_8, m2v2B2Fn_71__sz_t0_16, m2v2B2Fn_71__sz_t0_17]
def m2v2B2Fn_71__t1_9 : Array Opcode := m2v2B2Fn_71__t0_18 ++ m2v2B2Fn_71__t0_19
theorem m2v2B2Fn_71__sz_t1_9 : m2v2B2Fn_71__t1_9.size = 160 := by simp [m2v2B2Fn_71__t1_9, m2v2B2Fn_71__sz_t0_18, m2v2B2Fn_71__sz_t0_19]
def m2v2B2Fn_71__t1_10 : Array Opcode := m2v2B2Fn_71__t0_20 ++ m2v2B2Fn_71__t0_21
theorem m2v2B2Fn_71__sz_t1_10 : m2v2B2Fn_71__t1_10.size = 160 := by simp [m2v2B2Fn_71__t1_10, m2v2B2Fn_71__sz_t0_20, m2v2B2Fn_71__sz_t0_21]
def m2v2B2Fn_71__t1_11 : Array Opcode := m2v2B2Fn_71__t0_22 ++ m2v2B2Fn_71__t0_23
theorem m2v2B2Fn_71__sz_t1_11 : m2v2B2Fn_71__t1_11.size = 160 := by simp [m2v2B2Fn_71__t1_11, m2v2B2Fn_71__sz_t0_22, m2v2B2Fn_71__sz_t0_23]
def m2v2B2Fn_71__t1_12 : Array Opcode := m2v2B2Fn_71__t0_24 ++ m2v2B2Fn_71__t0_25
theorem m2v2B2Fn_71__sz_t1_12 : m2v2B2Fn_71__t1_12.size = 160 := by simp [m2v2B2Fn_71__t1_12, m2v2B2Fn_71__sz_t0_24, m2v2B2Fn_71__sz_t0_25]
def m2v2B2Fn_71__t1_13 : Array Opcode := m2v2B2Fn_71__t0_26 ++ m2v2B2Fn_71__t0_27
theorem m2v2B2Fn_71__sz_t1_13 : m2v2B2Fn_71__t1_13.size = 160 := by simp [m2v2B2Fn_71__t1_13, m2v2B2Fn_71__sz_t0_26, m2v2B2Fn_71__sz_t0_27]
def m2v2B2Fn_71__t1_14 : Array Opcode := m2v2B2Fn_71__t0_28 ++ m2v2B2Fn_71__t0_29
theorem m2v2B2Fn_71__sz_t1_14 : m2v2B2Fn_71__t1_14.size = 160 := by simp [m2v2B2Fn_71__t1_14, m2v2B2Fn_71__sz_t0_28, m2v2B2Fn_71__sz_t0_29]
def m2v2B2Fn_71__t1_15 : Array Opcode := m2v2B2Fn_71__t0_30 ++ m2v2B2Fn_71__t0_31
theorem m2v2B2Fn_71__sz_t1_15 : m2v2B2Fn_71__t1_15.size = 160 := by simp [m2v2B2Fn_71__t1_15, m2v2B2Fn_71__sz_t0_30, m2v2B2Fn_71__sz_t0_31]
def m2v2B2Fn_71__t1_16 : Array Opcode := m2v2B2Fn_71__t0_32 ++ m2v2B2Fn_71__t0_33
theorem m2v2B2Fn_71__sz_t1_16 : m2v2B2Fn_71__t1_16.size = 160 := by simp [m2v2B2Fn_71__t1_16, m2v2B2Fn_71__sz_t0_32, m2v2B2Fn_71__sz_t0_33]
def m2v2B2Fn_71__t2_0 : Array Opcode := m2v2B2Fn_71__t1_0 ++ m2v2B2Fn_71__t1_1
theorem m2v2B2Fn_71__sz_t2_0 : m2v2B2Fn_71__t2_0.size = 320 := by simp [m2v2B2Fn_71__t2_0, m2v2B2Fn_71__sz_t1_0, m2v2B2Fn_71__sz_t1_1]
def m2v2B2Fn_71__t2_1 : Array Opcode := m2v2B2Fn_71__t1_2 ++ m2v2B2Fn_71__t1_3
theorem m2v2B2Fn_71__sz_t2_1 : m2v2B2Fn_71__t2_1.size = 320 := by simp [m2v2B2Fn_71__t2_1, m2v2B2Fn_71__sz_t1_2, m2v2B2Fn_71__sz_t1_3]
def m2v2B2Fn_71__t2_2 : Array Opcode := m2v2B2Fn_71__t1_4 ++ m2v2B2Fn_71__t1_5
theorem m2v2B2Fn_71__sz_t2_2 : m2v2B2Fn_71__t2_2.size = 320 := by simp [m2v2B2Fn_71__t2_2, m2v2B2Fn_71__sz_t1_4, m2v2B2Fn_71__sz_t1_5]
def m2v2B2Fn_71__t2_3 : Array Opcode := m2v2B2Fn_71__t1_6 ++ m2v2B2Fn_71__t1_7
theorem m2v2B2Fn_71__sz_t2_3 : m2v2B2Fn_71__t2_3.size = 320 := by simp [m2v2B2Fn_71__t2_3, m2v2B2Fn_71__sz_t1_6, m2v2B2Fn_71__sz_t1_7]
def m2v2B2Fn_71__t2_4 : Array Opcode := m2v2B2Fn_71__t1_8 ++ m2v2B2Fn_71__t1_9
theorem m2v2B2Fn_71__sz_t2_4 : m2v2B2Fn_71__t2_4.size = 320 := by simp [m2v2B2Fn_71__t2_4, m2v2B2Fn_71__sz_t1_8, m2v2B2Fn_71__sz_t1_9]
def m2v2B2Fn_71__t2_5 : Array Opcode := m2v2B2Fn_71__t1_10 ++ m2v2B2Fn_71__t1_11
theorem m2v2B2Fn_71__sz_t2_5 : m2v2B2Fn_71__t2_5.size = 320 := by simp [m2v2B2Fn_71__t2_5, m2v2B2Fn_71__sz_t1_10, m2v2B2Fn_71__sz_t1_11]
def m2v2B2Fn_71__t2_6 : Array Opcode := m2v2B2Fn_71__t1_12 ++ m2v2B2Fn_71__t1_13
theorem m2v2B2Fn_71__sz_t2_6 : m2v2B2Fn_71__t2_6.size = 320 := by simp [m2v2B2Fn_71__t2_6, m2v2B2Fn_71__sz_t1_12, m2v2B2Fn_71__sz_t1_13]
def m2v2B2Fn_71__t2_7 : Array Opcode := m2v2B2Fn_71__t1_14 ++ m2v2B2Fn_71__t1_15
theorem m2v2B2Fn_71__sz_t2_7 : m2v2B2Fn_71__t2_7.size = 320 := by simp [m2v2B2Fn_71__t2_7, m2v2B2Fn_71__sz_t1_14, m2v2B2Fn_71__sz_t1_15]
def m2v2B2Fn_71__t2_8 : Array Opcode := m2v2B2Fn_71__t1_16 ++ m2v2B2Fn_71__t0_34
theorem m2v2B2Fn_71__sz_t2_8 : m2v2B2Fn_71__t2_8.size = 216 := by simp [m2v2B2Fn_71__t2_8, m2v2B2Fn_71__sz_t1_16, m2v2B2Fn_71__sz_t0_34]
def m2v2B2Fn_71__t3_0 : Array Opcode := m2v2B2Fn_71__t2_0 ++ m2v2B2Fn_71__t2_1
theorem m2v2B2Fn_71__sz_t3_0 : m2v2B2Fn_71__t3_0.size = 640 := by simp [m2v2B2Fn_71__t3_0, m2v2B2Fn_71__sz_t2_0, m2v2B2Fn_71__sz_t2_1]
def m2v2B2Fn_71__t3_1 : Array Opcode := m2v2B2Fn_71__t2_2 ++ m2v2B2Fn_71__t2_3
theorem m2v2B2Fn_71__sz_t3_1 : m2v2B2Fn_71__t3_1.size = 640 := by simp [m2v2B2Fn_71__t3_1, m2v2B2Fn_71__sz_t2_2, m2v2B2Fn_71__sz_t2_3]
def m2v2B2Fn_71__t3_2 : Array Opcode := m2v2B2Fn_71__t2_4 ++ m2v2B2Fn_71__t2_5
theorem m2v2B2Fn_71__sz_t3_2 : m2v2B2Fn_71__t3_2.size = 640 := by simp [m2v2B2Fn_71__t3_2, m2v2B2Fn_71__sz_t2_4, m2v2B2Fn_71__sz_t2_5]
def m2v2B2Fn_71__t3_3 : Array Opcode := m2v2B2Fn_71__t2_6 ++ m2v2B2Fn_71__t2_7
theorem m2v2B2Fn_71__sz_t3_3 : m2v2B2Fn_71__t3_3.size = 640 := by simp [m2v2B2Fn_71__t3_3, m2v2B2Fn_71__sz_t2_6, m2v2B2Fn_71__sz_t2_7]
def m2v2B2Fn_71__t4_0 : Array Opcode := m2v2B2Fn_71__t3_0 ++ m2v2B2Fn_71__t3_1
theorem m2v2B2Fn_71__sz_t4_0 : m2v2B2Fn_71__t4_0.size = 1280 := by simp [m2v2B2Fn_71__t4_0, m2v2B2Fn_71__sz_t3_0, m2v2B2Fn_71__sz_t3_1]
def m2v2B2Fn_71__t4_1 : Array Opcode := m2v2B2Fn_71__t3_2 ++ m2v2B2Fn_71__t3_3
theorem m2v2B2Fn_71__sz_t4_1 : m2v2B2Fn_71__t4_1.size = 1280 := by simp [m2v2B2Fn_71__t4_1, m2v2B2Fn_71__sz_t3_2, m2v2B2Fn_71__sz_t3_3]
def m2v2B2Fn_71__t5_0 : Array Opcode := m2v2B2Fn_71__t4_0 ++ m2v2B2Fn_71__t4_1
theorem m2v2B2Fn_71__sz_t5_0 : m2v2B2Fn_71__t5_0.size = 2560 := by simp [m2v2B2Fn_71__t5_0, m2v2B2Fn_71__sz_t4_0, m2v2B2Fn_71__sz_t4_1]
def m2v2B2FnOps_71 : Array Opcode := m2v2B2Fn_71__t5_0 ++ m2v2B2Fn_71__t2_8
theorem m2v2B2FnOps_71_size : m2v2B2FnOps_71.size = 2776 := by simp [m2v2B2FnOps_71, m2v2B2Fn_71__sz_t5_0, m2v2B2Fn_71__sz_t2_8]
private theorem m2v2B2Fn_71__toList_eq : m2v2B2FnOps_71.toList = (m2v2B2Fn_71__c0.toList ++ m2v2B2Fn_71__c1.toList ++ m2v2B2Fn_71__c2.toList ++ m2v2B2Fn_71__c3.toList ++ m2v2B2Fn_71__c4.toList ++ m2v2B2Fn_71__c5.toList ++ m2v2B2Fn_71__c6.toList ++ m2v2B2Fn_71__c7.toList ++ m2v2B2Fn_71__c8.toList ++ m2v2B2Fn_71__c9.toList ++ m2v2B2Fn_71__c10.toList ++ m2v2B2Fn_71__c11.toList ++ m2v2B2Fn_71__c12.toList ++ m2v2B2Fn_71__c13.toList ++ m2v2B2Fn_71__c14.toList ++ m2v2B2Fn_71__c15.toList ++ m2v2B2Fn_71__c16.toList ++ m2v2B2Fn_71__c17.toList ++ m2v2B2Fn_71__c18.toList ++ m2v2B2Fn_71__c19.toList ++ m2v2B2Fn_71__c20.toList ++ m2v2B2Fn_71__c21.toList ++ m2v2B2Fn_71__c22.toList ++ m2v2B2Fn_71__c23.toList ++ m2v2B2Fn_71__c24.toList ++ m2v2B2Fn_71__c25.toList ++ m2v2B2Fn_71__c26.toList ++ m2v2B2Fn_71__c27.toList ++ m2v2B2Fn_71__c28.toList ++ m2v2B2Fn_71__c29.toList ++ m2v2B2Fn_71__c30.toList ++ m2v2B2Fn_71__c31.toList ++ m2v2B2Fn_71__c32.toList ++ m2v2B2Fn_71__c33.toList ++ m2v2B2Fn_71__c34.toList ++ m2v2B2Fn_71__c35.toList ++ m2v2B2Fn_71__c36.toList ++ m2v2B2Fn_71__c37.toList ++ m2v2B2Fn_71__c38.toList ++ m2v2B2Fn_71__c39.toList ++ m2v2B2Fn_71__c40.toList ++ m2v2B2Fn_71__c41.toList ++ m2v2B2Fn_71__c42.toList ++ m2v2B2Fn_71__c43.toList ++ m2v2B2Fn_71__c44.toList ++ m2v2B2Fn_71__c45.toList ++ m2v2B2Fn_71__c46.toList ++ m2v2B2Fn_71__c47.toList ++ m2v2B2Fn_71__c48.toList ++ m2v2B2Fn_71__c49.toList ++ m2v2B2Fn_71__c50.toList ++ m2v2B2Fn_71__c51.toList ++ m2v2B2Fn_71__c52.toList ++ m2v2B2Fn_71__c53.toList ++ m2v2B2Fn_71__c54.toList ++ m2v2B2Fn_71__c55.toList ++ m2v2B2Fn_71__c56.toList ++ m2v2B2Fn_71__c57.toList ++ m2v2B2Fn_71__c58.toList ++ m2v2B2Fn_71__c59.toList ++ m2v2B2Fn_71__c60.toList ++ m2v2B2Fn_71__c61.toList ++ m2v2B2Fn_71__c62.toList ++ m2v2B2Fn_71__c63.toList ++ m2v2B2Fn_71__c64.toList ++ m2v2B2Fn_71__c65.toList ++ m2v2B2Fn_71__c66.toList ++ m2v2B2Fn_71__c67.toList ++ m2v2B2Fn_71__c68.toList ++ m2v2B2Fn_71__c69.toList) := by
  simp only [m2v2B2FnOps_71, m2v2B2Fn_71__t5_0, m2v2B2Fn_71__t4_1, m2v2B2Fn_71__t4_0, m2v2B2Fn_71__t3_3, m2v2B2Fn_71__t3_2, m2v2B2Fn_71__t3_1, m2v2B2Fn_71__t3_0, m2v2B2Fn_71__t2_8, m2v2B2Fn_71__t2_7, m2v2B2Fn_71__t2_6, m2v2B2Fn_71__t2_5, m2v2B2Fn_71__t2_4, m2v2B2Fn_71__t2_3, m2v2B2Fn_71__t2_2, m2v2B2Fn_71__t2_1, m2v2B2Fn_71__t2_0, m2v2B2Fn_71__t1_16, m2v2B2Fn_71__t1_15, m2v2B2Fn_71__t1_14, m2v2B2Fn_71__t1_13, m2v2B2Fn_71__t1_12, m2v2B2Fn_71__t1_11, m2v2B2Fn_71__t1_10, m2v2B2Fn_71__t1_9, m2v2B2Fn_71__t1_8, m2v2B2Fn_71__t1_7, m2v2B2Fn_71__t1_6, m2v2B2Fn_71__t1_5, m2v2B2Fn_71__t1_4, m2v2B2Fn_71__t1_3, m2v2B2Fn_71__t1_2, m2v2B2Fn_71__t1_1, m2v2B2Fn_71__t1_0, m2v2B2Fn_71__t0_34, m2v2B2Fn_71__t0_33, m2v2B2Fn_71__t0_32, m2v2B2Fn_71__t0_31, m2v2B2Fn_71__t0_30, m2v2B2Fn_71__t0_29, m2v2B2Fn_71__t0_28, m2v2B2Fn_71__t0_27, m2v2B2Fn_71__t0_26, m2v2B2Fn_71__t0_25, m2v2B2Fn_71__t0_24, m2v2B2Fn_71__t0_23, m2v2B2Fn_71__t0_22, m2v2B2Fn_71__t0_21, m2v2B2Fn_71__t0_20, m2v2B2Fn_71__t0_19, m2v2B2Fn_71__t0_18, m2v2B2Fn_71__t0_17, m2v2B2Fn_71__t0_16, m2v2B2Fn_71__t0_15, m2v2B2Fn_71__t0_14, m2v2B2Fn_71__t0_13, m2v2B2Fn_71__t0_12, m2v2B2Fn_71__t0_11, m2v2B2Fn_71__t0_10, m2v2B2Fn_71__t0_9, m2v2B2Fn_71__t0_8, m2v2B2Fn_71__t0_7, m2v2B2Fn_71__t0_6, m2v2B2Fn_71__t0_5, m2v2B2Fn_71__t0_4, m2v2B2Fn_71__t0_3, m2v2B2Fn_71__t0_2, m2v2B2Fn_71__t0_1, m2v2B2Fn_71__t0_0, Array.toList_append, List.append_assoc]
private def m2v2B2Fn_71BEqRem_0 : List UInt8 := []
private def m2v2B2Fn_71BEqRem_1 : List UInt8 := [0x79, 0x01, 0x14, 0x01, 0x55, 0x8a, 0x01, 0x45, 0x79, 0x01, 0x19, 0x01, 0x55, 0x8a, 0x01, 0x4d, 0x79, 0x01, 0x1e, 0x01, 0x6f, 0x8a, 0x01, 0x46, 0x79, 0x53, 0x01, 0x6f, 0x8a, 0x01, 0x47, 0x79, 0x5d, 0x01, 0x6f, 0x8a, 0x01, 0x49, 0x79, 0x02, 0x70, 0x02, 0x58, 0x8a, 0x56, 0x8d, 0x01, 0x4a, 0x79, 0x02, 0x58, 0x02, 0x01, 0x58]
private def m2v2B2Fn_71BEqRem_2 : List UInt8 := [0x79, 0x52, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x42, 0x8a, 0x01, 0x3d, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95, 0x01, 0x3d, 0x79, 0x05, 0x85, 0xae, 0x67, 0xbb, 0x00, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x04, 0x72, 0xf3, 0x6e, 0x3c]
private def m2v2B2Fn_71BEqRem_3 : List UInt8 := [0x8a, 0x01, 0x2d, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x28, 0x79, 0x5d, 0x5f, 0x8a, 0x01, 0x46, 0x8a, 0x01, 0x47, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x22, 0x79, 0x01, 0x19, 0x5c, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x26, 0x5c, 0x8a, 0x01, 0x2e]
private def m2v2B2Fn_71BEqRem_4 : List UInt8 := [0x52, 0x79, 0x65, 0x01, 0x33, 0x7f, 0x6b]
private def m2v2B2Fn_71BEqRem_5 : List UInt8 := [0x8a, 0x57, 0x5d, 0x8a, 0x52, 0x01, 0x5f, 0x8a, 0x93, 0x01, 0x5f, 0x79, 0x5c, 0x01, 0x40, 0x8a, 0x59, 0x01, 0x3e, 0x8a, 0x5f, 0x5b, 0x8a, 0x01, 0x63, 0x01, 0x5b, 0x8a, 0x53, 0x95, 0x01, 0x5b, 0x79, 0x5a, 0x01, 0x3f, 0x8a, 0x5d, 0x5d, 0x8a, 0x57, 0x01, 0x3d, 0x8a, 0x56, 0x01, 0x45, 0x8a, 0x59, 0x01, 0x40, 0x8a, 0x5b, 0x01, 0x3e, 0x8a, 0x53]
private def m2v2B2Fn_71BEqRem_6 : List UInt8 := [0x79, 0x53, 0x01, 0x40, 0x8a, 0x5a, 0x01, 0x3e, 0x8a, 0x56, 0x95, 0x93, 0x01, 0x62, 0x79, 0x57, 0x5b, 0x8a, 0x01, 0x68, 0x01, 0x5c, 0x8a, 0x5f, 0x95, 0x01, 0x5d, 0x79, 0x59, 0x01, 0x3d, 0x8a, 0x56]
private def m2v2B2Fn_71BEqRem_7 : List UInt8 := [0x79, 0x02, 0x50, 0x01, 0x58, 0x8a, 0x01, 0x61, 0x8a, 0x53, 0x01, 0x76, 0x8a, 0x01, 0x4a, 0x01, 0x4a, 0x8a, 0x01, 0x60, 0x5a, 0x8a, 0x01, 0x18, 0x01, 0x4c, 0x8a, 0x01, 0x78, 0x5a]
private def m2v2B2Fn_71BEqRem_8 : List UInt8 := [0x01, 0x30, 0x79, 0x59, 0x93, 0x60, 0x8a, 0x02]
private def m2v2B2Fn_71BEqRem_9 : List UInt8 := [0x59, 0x93, 0x60, 0x8a, 0x01, 0x57, 0x79, 0x01, 0x53, 0x8a, 0x01, 0x74, 0x8a, 0x01, 0x2d]
private def m2v2B2Fn_71BEqLG_0 : List (List UInt8) := [m2v2B2FnBody_71_k0.toList, m2v2B2FnBody_71_k1.toList, m2v2B2FnBody_71_k2.toList, m2v2B2FnBody_71_k3.toList, m2v2B2FnBody_71_k4.toList, m2v2B2FnBody_71_k5.toList, m2v2B2FnBody_71_k6.toList]
private def m2v2B2Fn_71BEqRG_0 : List (List UInt8) := [m2v2B2Fn_71__b0, m2v2B2Fn_71__b1, m2v2B2Fn_71__b2, m2v2B2Fn_71__b3, m2v2B2Fn_71__b4, m2v2B2Fn_71__b5, m2v2B2Fn_71__b6, m2v2B2Fn_71__b7]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_0 : m2v2B2Fn_71BEqRem_0 ++ m2v2B2Fn_71BEqLG_0.flatten = m2v2B2Fn_71BEqRG_0.flatten ++ m2v2B2Fn_71BEqRem_1 := by
  have h := p3EqChunkStreams_sound 548 m2v2B2Fn_71BEqRem_0 m2v2B2Fn_71BEqLG_0 [] (m2v2B2Fn_71BEqRG_0 ++ [m2v2B2Fn_71BEqRem_1]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_1 : List (List UInt8) := [m2v2B2FnBody_71_k7.toList, m2v2B2FnBody_71_k8.toList, m2v2B2FnBody_71_k9.toList, m2v2B2FnBody_71_k10.toList, m2v2B2FnBody_71_k11.toList, m2v2B2FnBody_71_k12.toList]
private def m2v2B2Fn_71BEqRG_1 : List (List UInt8) := [m2v2B2Fn_71__b8, m2v2B2Fn_71__b9, m2v2B2Fn_71__b10, m2v2B2Fn_71__b11, m2v2B2Fn_71__b12, m2v2B2Fn_71__b13, m2v2B2Fn_71__b14]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_1 : m2v2B2Fn_71BEqRem_1 ++ m2v2B2Fn_71BEqLG_1.flatten = m2v2B2Fn_71BEqRG_1.flatten ++ m2v2B2Fn_71BEqRem_2 := by
  have h := p3EqChunkStreams_sound 538 m2v2B2Fn_71BEqRem_1 m2v2B2Fn_71BEqLG_1 [] (m2v2B2Fn_71BEqRG_1 ++ [m2v2B2Fn_71BEqRem_2]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_2 : List (List UInt8) := [m2v2B2FnBody_71_k13.toList, m2v2B2FnBody_71_k14.toList, m2v2B2FnBody_71_k15.toList, m2v2B2FnBody_71_k16.toList, m2v2B2FnBody_71_k17.toList, m2v2B2FnBody_71_k18.toList, m2v2B2FnBody_71_k19.toList]
private def m2v2B2Fn_71BEqRG_2 : List (List UInt8) := [m2v2B2Fn_71__b15, m2v2B2Fn_71__b16, m2v2B2Fn_71__b17, m2v2B2Fn_71__b18, m2v2B2Fn_71__b19, m2v2B2Fn_71__b20, m2v2B2Fn_71__b21]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_2 : m2v2B2Fn_71BEqRem_2 ++ m2v2B2Fn_71BEqLG_2.flatten = m2v2B2Fn_71BEqRG_2.flatten ++ m2v2B2Fn_71BEqRem_3 := by
  have h := p3EqChunkStreams_sound 585 m2v2B2Fn_71BEqRem_2 m2v2B2Fn_71BEqLG_2 [] (m2v2B2Fn_71BEqRG_2 ++ [m2v2B2Fn_71BEqRem_3]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_3 : List (List UInt8) := [m2v2B2FnBody_71_k20.toList, m2v2B2FnBody_71_k21.toList, m2v2B2FnBody_71_k22.toList, m2v2B2FnBody_71_k23.toList, m2v2B2FnBody_71_k24.toList, m2v2B2FnBody_71_k25.toList]
private def m2v2B2Fn_71BEqRG_3 : List (List UInt8) := [m2v2B2Fn_71__b22, m2v2B2Fn_71__b23, m2v2B2Fn_71__b24, m2v2B2Fn_71__b25, m2v2B2Fn_71__b26, m2v2B2Fn_71__b27, m2v2B2Fn_71__b28, m2v2B2Fn_71__b29]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_3 : m2v2B2Fn_71BEqRem_3 ++ m2v2B2Fn_71BEqLG_3.flatten = m2v2B2Fn_71BEqRG_3.flatten ++ m2v2B2Fn_71BEqRem_4 := by
  have h := p3EqChunkStreams_sound 525 m2v2B2Fn_71BEqRem_3 m2v2B2Fn_71BEqLG_3 [] (m2v2B2Fn_71BEqRG_3 ++ [m2v2B2Fn_71BEqRem_4]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_4 : List (List UInt8) := [m2v2B2FnBody_71_k26.toList, m2v2B2FnBody_71_k27.toList, m2v2B2FnBody_71_k28.toList, m2v2B2FnBody_71_k29.toList, m2v2B2FnBody_71_k30.toList, m2v2B2FnBody_71_k31.toList, m2v2B2FnBody_71_k32.toList]
private def m2v2B2Fn_71BEqRG_4 : List (List UInt8) := [m2v2B2Fn_71__b30, m2v2B2Fn_71__b31, m2v2B2Fn_71__b32, m2v2B2Fn_71__b33, m2v2B2Fn_71__b34, m2v2B2Fn_71__b35, m2v2B2Fn_71__b36, m2v2B2Fn_71__b37]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_4 : m2v2B2Fn_71BEqRem_4 ++ m2v2B2Fn_71BEqLG_4.flatten = m2v2B2Fn_71BEqRG_4.flatten ++ m2v2B2Fn_71BEqRem_5 := by
  have h := p3EqChunkStreams_sound 555 m2v2B2Fn_71BEqRem_4 m2v2B2Fn_71BEqLG_4 [] (m2v2B2Fn_71BEqRG_4 ++ [m2v2B2Fn_71BEqRem_5]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_5 : List (List UInt8) := [m2v2B2FnBody_71_k33.toList, m2v2B2FnBody_71_k34.toList, m2v2B2FnBody_71_k35.toList, m2v2B2FnBody_71_k36.toList, m2v2B2FnBody_71_k37.toList, m2v2B2FnBody_71_k38.toList]
private def m2v2B2Fn_71BEqRG_5 : List (List UInt8) := [m2v2B2Fn_71__b38, m2v2B2Fn_71__b39, m2v2B2Fn_71__b40, m2v2B2Fn_71__b41, m2v2B2Fn_71__b42, m2v2B2Fn_71__b43, m2v2B2Fn_71__b44, m2v2B2Fn_71__b45]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_5 : m2v2B2Fn_71BEqRem_5 ++ m2v2B2Fn_71BEqLG_5.flatten = m2v2B2Fn_71BEqRG_5.flatten ++ m2v2B2Fn_71BEqRem_6 := by
  have h := p3EqChunkStreams_sound 541 m2v2B2Fn_71BEqRem_5 m2v2B2Fn_71BEqLG_5 [] (m2v2B2Fn_71BEqRG_5 ++ [m2v2B2Fn_71BEqRem_6]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_6 : List (List UInt8) := [m2v2B2FnBody_71_k39.toList, m2v2B2FnBody_71_k40.toList, m2v2B2FnBody_71_k41.toList, m2v2B2FnBody_71_k42.toList, m2v2B2FnBody_71_k43.toList, m2v2B2FnBody_71_k44.toList]
private def m2v2B2Fn_71BEqRG_6 : List (List UInt8) := [m2v2B2Fn_71__b46, m2v2B2Fn_71__b47, m2v2B2Fn_71__b48, m2v2B2Fn_71__b49, m2v2B2Fn_71__b50, m2v2B2Fn_71__b51, m2v2B2Fn_71__b52]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_6 : m2v2B2Fn_71BEqRem_6 ++ m2v2B2Fn_71BEqLG_6.flatten = m2v2B2Fn_71BEqRG_6.flatten ++ m2v2B2Fn_71BEqRem_7 := by
  have h := p3EqChunkStreams_sound 517 m2v2B2Fn_71BEqRem_6 m2v2B2Fn_71BEqLG_6 [] (m2v2B2Fn_71BEqRG_6 ++ [m2v2B2Fn_71BEqRem_7]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_7 : List (List UInt8) := [m2v2B2FnBody_71_k45.toList, m2v2B2FnBody_71_k46.toList, m2v2B2FnBody_71_k47.toList, m2v2B2FnBody_71_k48.toList, m2v2B2FnBody_71_k49.toList, m2v2B2FnBody_71_k50.toList]
private def m2v2B2Fn_71BEqRG_7 : List (List UInt8) := [m2v2B2Fn_71__b53, m2v2B2Fn_71__b54, m2v2B2Fn_71__b55, m2v2B2Fn_71__b56, m2v2B2Fn_71__b57, m2v2B2Fn_71__b58]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_7 : m2v2B2Fn_71BEqRem_7 ++ m2v2B2Fn_71BEqLG_7.flatten = m2v2B2Fn_71BEqRG_7.flatten ++ m2v2B2Fn_71BEqRem_8 := by
  have h := p3EqChunkStreams_sound 514 m2v2B2Fn_71BEqRem_7 m2v2B2Fn_71BEqLG_7 [] (m2v2B2Fn_71BEqRG_7 ++ [m2v2B2Fn_71BEqRem_8]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_8 : List (List UInt8) := [m2v2B2FnBody_71_k51.toList, m2v2B2FnBody_71_k52.toList, m2v2B2FnBody_71_k53.toList, m2v2B2FnBody_71_k54.toList, m2v2B2FnBody_71_k55.toList, m2v2B2FnBody_71_k56.toList, m2v2B2FnBody_71_k57.toList]
private def m2v2B2Fn_71BEqRG_8 : List (List UInt8) := [m2v2B2Fn_71__b59, m2v2B2Fn_71__b60, m2v2B2Fn_71__b61, m2v2B2Fn_71__b62, m2v2B2Fn_71__b63, m2v2B2Fn_71__b64, m2v2B2Fn_71__b65]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_8 : m2v2B2Fn_71BEqRem_8 ++ m2v2B2Fn_71BEqLG_8.flatten = m2v2B2Fn_71BEqRG_8.flatten ++ m2v2B2Fn_71BEqRem_9 := by
  have h := p3EqChunkStreams_sound 556 m2v2B2Fn_71BEqRem_8 m2v2B2Fn_71BEqLG_8 [] (m2v2B2Fn_71BEqRG_8 ++ [m2v2B2Fn_71BEqRem_9]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B2Fn_71BEqLG_9 : List (List UInt8) := [m2v2B2FnBody_71_k58.toList, m2v2B2FnBody_71_k59.toList, m2v2B2FnBody_71_k60.toList]
private def m2v2B2Fn_71BEqRG_9 : List (List UInt8) := [m2v2B2Fn_71__b66, m2v2B2Fn_71__b67, m2v2B2Fn_71__b68, m2v2B2Fn_71__b69]
set_option maxRecDepth 60000 in
private theorem m2v2B2Fn_71BEqGM_9 : m2v2B2Fn_71BEqRem_9 ++ m2v2B2Fn_71BEqLG_9.flatten = m2v2B2Fn_71BEqRG_9.flatten := by
  have h := p3EqChunkStreams_sound 303 m2v2B2Fn_71BEqRem_9 m2v2B2Fn_71BEqLG_9 [] m2v2B2Fn_71BEqRG_9 (by decide)
  simpa [List.flatten_append] using h
private theorem m2v2B2Fn_71__be_match : (m2v2B2Fn_71BEqLG_0 ++ m2v2B2Fn_71BEqLG_1 ++ m2v2B2Fn_71BEqLG_2 ++ m2v2B2Fn_71BEqLG_3 ++ m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9).flatten = (m2v2B2Fn_71BEqRG_0 ++ m2v2B2Fn_71BEqRG_1 ++ m2v2B2Fn_71BEqRG_2 ++ m2v2B2Fn_71BEqRG_3 ++ m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9).flatten := by
  have h0 : m2v2B2Fn_71BEqRem_0 ++ (m2v2B2Fn_71BEqLG_0 ++ m2v2B2Fn_71BEqLG_1 ++ m2v2B2Fn_71BEqLG_2 ++ m2v2B2Fn_71BEqLG_3 ++ m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9).flatten = (m2v2B2Fn_71BEqRG_0 ++ m2v2B2Fn_71BEqRG_1 ++ m2v2B2Fn_71BEqRG_2 ++ m2v2B2Fn_71BEqRG_3 ++ m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9).flatten := by
    have h_8 := p3_stream_step_eq m2v2B2Fn_71BEqRem_8 m2v2B2Fn_71BEqRem_9 m2v2B2Fn_71BEqLG_8 (m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_8 (m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_8 m2v2B2Fn_71BEqGM_9
    have h_7 := p3_stream_step_eq m2v2B2Fn_71BEqRem_7 m2v2B2Fn_71BEqRem_8 m2v2B2Fn_71BEqLG_7 (m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_7 (m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_7 h_8
    have h_6 := p3_stream_step_eq m2v2B2Fn_71BEqRem_6 m2v2B2Fn_71BEqRem_7 m2v2B2Fn_71BEqLG_6 (m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_6 (m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_6 h_7
    have h_5 := p3_stream_step_eq m2v2B2Fn_71BEqRem_5 m2v2B2Fn_71BEqRem_6 m2v2B2Fn_71BEqLG_5 (m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_5 (m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_5 h_6
    have h_4 := p3_stream_step_eq m2v2B2Fn_71BEqRem_4 m2v2B2Fn_71BEqRem_5 m2v2B2Fn_71BEqLG_4 (m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_4 (m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_4 h_5
    have h_3 := p3_stream_step_eq m2v2B2Fn_71BEqRem_3 m2v2B2Fn_71BEqRem_4 m2v2B2Fn_71BEqLG_3 (m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_3 (m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_3 h_4
    have h_2 := p3_stream_step_eq m2v2B2Fn_71BEqRem_2 m2v2B2Fn_71BEqRem_3 m2v2B2Fn_71BEqLG_2 (m2v2B2Fn_71BEqLG_3 ++ m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_2 (m2v2B2Fn_71BEqRG_3 ++ m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_2 h_3
    have h_1 := p3_stream_step_eq m2v2B2Fn_71BEqRem_1 m2v2B2Fn_71BEqRem_2 m2v2B2Fn_71BEqLG_1 (m2v2B2Fn_71BEqLG_2 ++ m2v2B2Fn_71BEqLG_3 ++ m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_1 (m2v2B2Fn_71BEqRG_2 ++ m2v2B2Fn_71BEqRG_3 ++ m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_1 h_2
    have h_0 := p3_stream_step_eq m2v2B2Fn_71BEqRem_0 m2v2B2Fn_71BEqRem_1 m2v2B2Fn_71BEqLG_0 (m2v2B2Fn_71BEqLG_1 ++ m2v2B2Fn_71BEqLG_2 ++ m2v2B2Fn_71BEqLG_3 ++ m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) m2v2B2Fn_71BEqRG_0 (m2v2B2Fn_71BEqRG_1 ++ m2v2B2Fn_71BEqRG_2 ++ m2v2B2Fn_71BEqRG_3 ++ m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) m2v2B2Fn_71BEqGM_0 h_1
    simpa only [List.append_assoc] using h_0
  simpa [m2v2B2Fn_71BEqRem_0] using h0
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__l_eq : [m2v2B2FnBody_71_k0.toList, m2v2B2FnBody_71_k1.toList, m2v2B2FnBody_71_k2.toList, m2v2B2FnBody_71_k3.toList, m2v2B2FnBody_71_k4.toList, m2v2B2FnBody_71_k5.toList, m2v2B2FnBody_71_k6.toList, m2v2B2FnBody_71_k7.toList, m2v2B2FnBody_71_k8.toList, m2v2B2FnBody_71_k9.toList, m2v2B2FnBody_71_k10.toList, m2v2B2FnBody_71_k11.toList, m2v2B2FnBody_71_k12.toList, m2v2B2FnBody_71_k13.toList, m2v2B2FnBody_71_k14.toList, m2v2B2FnBody_71_k15.toList, m2v2B2FnBody_71_k16.toList, m2v2B2FnBody_71_k17.toList, m2v2B2FnBody_71_k18.toList, m2v2B2FnBody_71_k19.toList, m2v2B2FnBody_71_k20.toList, m2v2B2FnBody_71_k21.toList, m2v2B2FnBody_71_k22.toList, m2v2B2FnBody_71_k23.toList, m2v2B2FnBody_71_k24.toList, m2v2B2FnBody_71_k25.toList, m2v2B2FnBody_71_k26.toList, m2v2B2FnBody_71_k27.toList, m2v2B2FnBody_71_k28.toList, m2v2B2FnBody_71_k29.toList, m2v2B2FnBody_71_k30.toList, m2v2B2FnBody_71_k31.toList, m2v2B2FnBody_71_k32.toList, m2v2B2FnBody_71_k33.toList, m2v2B2FnBody_71_k34.toList, m2v2B2FnBody_71_k35.toList, m2v2B2FnBody_71_k36.toList, m2v2B2FnBody_71_k37.toList, m2v2B2FnBody_71_k38.toList, m2v2B2FnBody_71_k39.toList, m2v2B2FnBody_71_k40.toList, m2v2B2FnBody_71_k41.toList, m2v2B2FnBody_71_k42.toList, m2v2B2FnBody_71_k43.toList, m2v2B2FnBody_71_k44.toList, m2v2B2FnBody_71_k45.toList, m2v2B2FnBody_71_k46.toList, m2v2B2FnBody_71_k47.toList, m2v2B2FnBody_71_k48.toList, m2v2B2FnBody_71_k49.toList, m2v2B2FnBody_71_k50.toList, m2v2B2FnBody_71_k51.toList, m2v2B2FnBody_71_k52.toList, m2v2B2FnBody_71_k53.toList, m2v2B2FnBody_71_k54.toList, m2v2B2FnBody_71_k55.toList, m2v2B2FnBody_71_k56.toList, m2v2B2FnBody_71_k57.toList, m2v2B2FnBody_71_k58.toList, m2v2B2FnBody_71_k59.toList, m2v2B2FnBody_71_k60.toList] = (m2v2B2Fn_71BEqLG_0 ++ m2v2B2Fn_71BEqLG_1 ++ m2v2B2Fn_71BEqLG_2 ++ m2v2B2Fn_71BEqLG_3 ++ m2v2B2Fn_71BEqLG_4 ++ m2v2B2Fn_71BEqLG_5 ++ m2v2B2Fn_71BEqLG_6 ++ m2v2B2Fn_71BEqLG_7 ++ m2v2B2Fn_71BEqLG_8 ++ m2v2B2Fn_71BEqLG_9) := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B2Fn_71__r_eq : [m2v2B2Fn_71__b0, m2v2B2Fn_71__b1, m2v2B2Fn_71__b2, m2v2B2Fn_71__b3, m2v2B2Fn_71__b4, m2v2B2Fn_71__b5, m2v2B2Fn_71__b6, m2v2B2Fn_71__b7, m2v2B2Fn_71__b8, m2v2B2Fn_71__b9, m2v2B2Fn_71__b10, m2v2B2Fn_71__b11, m2v2B2Fn_71__b12, m2v2B2Fn_71__b13, m2v2B2Fn_71__b14, m2v2B2Fn_71__b15, m2v2B2Fn_71__b16, m2v2B2Fn_71__b17, m2v2B2Fn_71__b18, m2v2B2Fn_71__b19, m2v2B2Fn_71__b20, m2v2B2Fn_71__b21, m2v2B2Fn_71__b22, m2v2B2Fn_71__b23, m2v2B2Fn_71__b24, m2v2B2Fn_71__b25, m2v2B2Fn_71__b26, m2v2B2Fn_71__b27, m2v2B2Fn_71__b28, m2v2B2Fn_71__b29, m2v2B2Fn_71__b30, m2v2B2Fn_71__b31, m2v2B2Fn_71__b32, m2v2B2Fn_71__b33, m2v2B2Fn_71__b34, m2v2B2Fn_71__b35, m2v2B2Fn_71__b36, m2v2B2Fn_71__b37, m2v2B2Fn_71__b38, m2v2B2Fn_71__b39, m2v2B2Fn_71__b40, m2v2B2Fn_71__b41, m2v2B2Fn_71__b42, m2v2B2Fn_71__b43, m2v2B2Fn_71__b44, m2v2B2Fn_71__b45, m2v2B2Fn_71__b46, m2v2B2Fn_71__b47, m2v2B2Fn_71__b48, m2v2B2Fn_71__b49, m2v2B2Fn_71__b50, m2v2B2Fn_71__b51, m2v2B2Fn_71__b52, m2v2B2Fn_71__b53, m2v2B2Fn_71__b54, m2v2B2Fn_71__b55, m2v2B2Fn_71__b56, m2v2B2Fn_71__b57, m2v2B2Fn_71__b58, m2v2B2Fn_71__b59, m2v2B2Fn_71__b60, m2v2B2Fn_71__b61, m2v2B2Fn_71__b62, m2v2B2Fn_71__b63, m2v2B2Fn_71__b64, m2v2B2Fn_71__b65, m2v2B2Fn_71__b66, m2v2B2Fn_71__b67, m2v2B2Fn_71__b68, m2v2B2Fn_71__b69] = (m2v2B2Fn_71BEqRG_0 ++ m2v2B2Fn_71BEqRG_1 ++ m2v2B2Fn_71BEqRG_2 ++ m2v2B2Fn_71BEqRG_3 ++ m2v2B2Fn_71BEqRG_4 ++ m2v2B2Fn_71BEqRG_5 ++ m2v2B2Fn_71BEqRG_6 ++ m2v2B2Fn_71BEqRG_7 ++ m2v2B2Fn_71BEqRG_8 ++ m2v2B2Fn_71BEqRG_9) := rfl
private theorem m2v2B2Fn_71__body_eq : m2v2B2FnBody_71.data.toList = [m2v2B2Fn_71__b0, m2v2B2Fn_71__b1, m2v2B2Fn_71__b2, m2v2B2Fn_71__b3, m2v2B2Fn_71__b4, m2v2B2Fn_71__b5, m2v2B2Fn_71__b6, m2v2B2Fn_71__b7, m2v2B2Fn_71__b8, m2v2B2Fn_71__b9, m2v2B2Fn_71__b10, m2v2B2Fn_71__b11, m2v2B2Fn_71__b12, m2v2B2Fn_71__b13, m2v2B2Fn_71__b14, m2v2B2Fn_71__b15, m2v2B2Fn_71__b16, m2v2B2Fn_71__b17, m2v2B2Fn_71__b18, m2v2B2Fn_71__b19, m2v2B2Fn_71__b20, m2v2B2Fn_71__b21, m2v2B2Fn_71__b22, m2v2B2Fn_71__b23, m2v2B2Fn_71__b24, m2v2B2Fn_71__b25, m2v2B2Fn_71__b26, m2v2B2Fn_71__b27, m2v2B2Fn_71__b28, m2v2B2Fn_71__b29, m2v2B2Fn_71__b30, m2v2B2Fn_71__b31, m2v2B2Fn_71__b32, m2v2B2Fn_71__b33, m2v2B2Fn_71__b34, m2v2B2Fn_71__b35, m2v2B2Fn_71__b36, m2v2B2Fn_71__b37, m2v2B2Fn_71__b38, m2v2B2Fn_71__b39, m2v2B2Fn_71__b40, m2v2B2Fn_71__b41, m2v2B2Fn_71__b42, m2v2B2Fn_71__b43, m2v2B2Fn_71__b44, m2v2B2Fn_71__b45, m2v2B2Fn_71__b46, m2v2B2Fn_71__b47, m2v2B2Fn_71__b48, m2v2B2Fn_71__b49, m2v2B2Fn_71__b50, m2v2B2Fn_71__b51, m2v2B2Fn_71__b52, m2v2B2Fn_71__b53, m2v2B2Fn_71__b54, m2v2B2Fn_71__b55, m2v2B2Fn_71__b56, m2v2B2Fn_71__b57, m2v2B2Fn_71__b58, m2v2B2Fn_71__b59, m2v2B2Fn_71__b60, m2v2B2Fn_71__b61, m2v2B2Fn_71__b62, m2v2B2Fn_71__b63, m2v2B2Fn_71__b64, m2v2B2Fn_71__b65, m2v2B2Fn_71__b66, m2v2B2Fn_71__b67, m2v2B2Fn_71__b68, m2v2B2Fn_71__b69].flatten := by
  rw [m2v2B2FnBody_71_toList_eq, m2v2B2Fn_71__l_eq, m2v2B2Fn_71__r_eq]; exact m2v2B2Fn_71__be_match
private theorem m2v2B2Fn_71__val_all : m2v2B2FnOps_71.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B2Fn_71__c0.toList ++ m2v2B2Fn_71__c1.toList ++ m2v2B2Fn_71__c2.toList ++ m2v2B2Fn_71__c3.toList ++ m2v2B2Fn_71__c4.toList ++ m2v2B2Fn_71__c5.toList ++ m2v2B2Fn_71__c6.toList ++ m2v2B2Fn_71__c7.toList ++ m2v2B2Fn_71__c8.toList ++ m2v2B2Fn_71__c9.toList ++ m2v2B2Fn_71__c10.toList ++ m2v2B2Fn_71__c11.toList ++ m2v2B2Fn_71__c12.toList ++ m2v2B2Fn_71__c13.toList ++ m2v2B2Fn_71__c14.toList ++ m2v2B2Fn_71__c15.toList ++ m2v2B2Fn_71__c16.toList ++ m2v2B2Fn_71__c17.toList ++ m2v2B2Fn_71__c18.toList ++ m2v2B2Fn_71__c19.toList ++ m2v2B2Fn_71__c20.toList ++ m2v2B2Fn_71__c21.toList ++ m2v2B2Fn_71__c22.toList ++ m2v2B2Fn_71__c23.toList ++ m2v2B2Fn_71__c24.toList ++ m2v2B2Fn_71__c25.toList ++ m2v2B2Fn_71__c26.toList ++ m2v2B2Fn_71__c27.toList ++ m2v2B2Fn_71__c28.toList ++ m2v2B2Fn_71__c29.toList ++ m2v2B2Fn_71__c30.toList ++ m2v2B2Fn_71__c31.toList ++ m2v2B2Fn_71__c32.toList ++ m2v2B2Fn_71__c33.toList ++ m2v2B2Fn_71__c34.toList ++ m2v2B2Fn_71__c35.toList ++ m2v2B2Fn_71__c36.toList ++ m2v2B2Fn_71__c37.toList ++ m2v2B2Fn_71__c38.toList ++ m2v2B2Fn_71__c39.toList ++ m2v2B2Fn_71__c40.toList ++ m2v2B2Fn_71__c41.toList ++ m2v2B2Fn_71__c42.toList ++ m2v2B2Fn_71__c43.toList ++ m2v2B2Fn_71__c44.toList ++ m2v2B2Fn_71__c45.toList ++ m2v2B2Fn_71__c46.toList ++ m2v2B2Fn_71__c47.toList ++ m2v2B2Fn_71__c48.toList ++ m2v2B2Fn_71__c49.toList ++ m2v2B2Fn_71__c50.toList ++ m2v2B2Fn_71__c51.toList ++ m2v2B2Fn_71__c52.toList ++ m2v2B2Fn_71__c53.toList ++ m2v2B2Fn_71__c54.toList ++ m2v2B2Fn_71__c55.toList ++ m2v2B2Fn_71__c56.toList ++ m2v2B2Fn_71__c57.toList ++ m2v2B2Fn_71__c58.toList ++ m2v2B2Fn_71__c59.toList ++ m2v2B2Fn_71__c60.toList ++ m2v2B2Fn_71__c61.toList ++ m2v2B2Fn_71__c62.toList ++ m2v2B2Fn_71__c63.toList ++ m2v2B2Fn_71__c64.toList ++ m2v2B2Fn_71__c65.toList ++ m2v2B2Fn_71__c66.toList ++ m2v2B2Fn_71__c67.toList ++ m2v2B2Fn_71__c68.toList ++ m2v2B2Fn_71__c69.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c0, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c1, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c2, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c3, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c4, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c5, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c6, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c7, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c8, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c9, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c10, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c11, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c12, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c13, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c14, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c15, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c16, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c17, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c18, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c19, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c20, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c21, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c22, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c23, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c24, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c25, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c26, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c27, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c28, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c29, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c30, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c31, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c32, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c33, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c34, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c35, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c36, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c37, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c38, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c39, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c40, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c41, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c42, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c43, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c44, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c45, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c46, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c47, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c48, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c49, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c50, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c51, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c52, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c53, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c54, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c55, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c56, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c57, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c58, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c59, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c60, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c61, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c62, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c63, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c64, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c65, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c66, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c67, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c68, m2v2_toList_all_of_array_all m2v2B2Fn_71__val_c69, Bool.and_self]
  rw [m2v2B2Fn_71__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B2Fn_71__enc_all : (m2v2B2FnOps_71.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B2Fn_71__b0, m2v2B2Fn_71__b1, m2v2B2Fn_71__b2, m2v2B2Fn_71__b3, m2v2B2Fn_71__b4, m2v2B2Fn_71__b5, m2v2B2Fn_71__b6, m2v2B2Fn_71__b7, m2v2B2Fn_71__b8, m2v2B2Fn_71__b9, m2v2B2Fn_71__b10, m2v2B2Fn_71__b11, m2v2B2Fn_71__b12, m2v2B2Fn_71__b13, m2v2B2Fn_71__b14, m2v2B2Fn_71__b15, m2v2B2Fn_71__b16, m2v2B2Fn_71__b17, m2v2B2Fn_71__b18, m2v2B2Fn_71__b19, m2v2B2Fn_71__b20, m2v2B2Fn_71__b21, m2v2B2Fn_71__b22, m2v2B2Fn_71__b23, m2v2B2Fn_71__b24, m2v2B2Fn_71__b25, m2v2B2Fn_71__b26, m2v2B2Fn_71__b27, m2v2B2Fn_71__b28, m2v2B2Fn_71__b29, m2v2B2Fn_71__b30, m2v2B2Fn_71__b31, m2v2B2Fn_71__b32, m2v2B2Fn_71__b33, m2v2B2Fn_71__b34, m2v2B2Fn_71__b35, m2v2B2Fn_71__b36, m2v2B2Fn_71__b37, m2v2B2Fn_71__b38, m2v2B2Fn_71__b39, m2v2B2Fn_71__b40, m2v2B2Fn_71__b41, m2v2B2Fn_71__b42, m2v2B2Fn_71__b43, m2v2B2Fn_71__b44, m2v2B2Fn_71__b45, m2v2B2Fn_71__b46, m2v2B2Fn_71__b47, m2v2B2Fn_71__b48, m2v2B2Fn_71__b49, m2v2B2Fn_71__b50, m2v2B2Fn_71__b51, m2v2B2Fn_71__b52, m2v2B2Fn_71__b53, m2v2B2Fn_71__b54, m2v2B2Fn_71__b55, m2v2B2Fn_71__b56, m2v2B2Fn_71__b57, m2v2B2Fn_71__b58, m2v2B2Fn_71__b59, m2v2B2Fn_71__b60, m2v2B2Fn_71__b61, m2v2B2Fn_71__b62, m2v2B2Fn_71__b63, m2v2B2Fn_71__b64, m2v2B2Fn_71__b65, m2v2B2Fn_71__b66, m2v2B2Fn_71__b67, m2v2B2Fn_71__b68, m2v2B2Fn_71__b69].flatten := by
  have he0 : ((m2v2B2Fn_71__c0.toList ++ m2v2B2Fn_71__c1.toList ++ m2v2B2Fn_71__c2.toList ++ m2v2B2Fn_71__c3.toList ++ m2v2B2Fn_71__c4.toList ++ m2v2B2Fn_71__c5.toList ++ m2v2B2Fn_71__c6.toList ++ m2v2B2Fn_71__c7.toList ++ m2v2B2Fn_71__c8.toList ++ m2v2B2Fn_71__c9.toList ++ m2v2B2Fn_71__c10.toList ++ m2v2B2Fn_71__c11.toList ++ m2v2B2Fn_71__c12.toList ++ m2v2B2Fn_71__c13.toList ++ m2v2B2Fn_71__c14.toList ++ m2v2B2Fn_71__c15.toList ++ m2v2B2Fn_71__c16.toList ++ m2v2B2Fn_71__c17.toList ++ m2v2B2Fn_71__c18.toList ++ m2v2B2Fn_71__c19.toList ++ m2v2B2Fn_71__c20.toList ++ m2v2B2Fn_71__c21.toList ++ m2v2B2Fn_71__c22.toList ++ m2v2B2Fn_71__c23.toList ++ m2v2B2Fn_71__c24.toList ++ m2v2B2Fn_71__c25.toList ++ m2v2B2Fn_71__c26.toList ++ m2v2B2Fn_71__c27.toList ++ m2v2B2Fn_71__c28.toList ++ m2v2B2Fn_71__c29.toList ++ m2v2B2Fn_71__c30.toList ++ m2v2B2Fn_71__c31.toList ++ m2v2B2Fn_71__c32.toList ++ m2v2B2Fn_71__c33.toList ++ m2v2B2Fn_71__c34.toList ++ m2v2B2Fn_71__c35.toList ++ m2v2B2Fn_71__c36.toList ++ m2v2B2Fn_71__c37.toList ++ m2v2B2Fn_71__c38.toList ++ m2v2B2Fn_71__c39.toList ++ m2v2B2Fn_71__c40.toList ++ m2v2B2Fn_71__c41.toList ++ m2v2B2Fn_71__c42.toList ++ m2v2B2Fn_71__c43.toList ++ m2v2B2Fn_71__c44.toList ++ m2v2B2Fn_71__c45.toList ++ m2v2B2Fn_71__c46.toList ++ m2v2B2Fn_71__c47.toList ++ m2v2B2Fn_71__c48.toList ++ m2v2B2Fn_71__c49.toList ++ m2v2B2Fn_71__c50.toList ++ m2v2B2Fn_71__c51.toList ++ m2v2B2Fn_71__c52.toList ++ m2v2B2Fn_71__c53.toList ++ m2v2B2Fn_71__c54.toList ++ m2v2B2Fn_71__c55.toList ++ m2v2B2Fn_71__c56.toList ++ m2v2B2Fn_71__c57.toList ++ m2v2B2Fn_71__c58.toList ++ m2v2B2Fn_71__c59.toList ++ m2v2B2Fn_71__c60.toList ++ m2v2B2Fn_71__c61.toList ++ m2v2B2Fn_71__c62.toList ++ m2v2B2Fn_71__c63.toList ++ m2v2B2Fn_71__c64.toList ++ m2v2B2Fn_71__c65.toList ++ m2v2B2Fn_71__c66.toList ++ m2v2B2Fn_71__c67.toList ++ m2v2B2Fn_71__c68.toList ++ m2v2B2Fn_71__c69.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B2Fn_71__b0 ++ m2v2B2Fn_71__b1 ++ m2v2B2Fn_71__b2 ++ m2v2B2Fn_71__b3 ++ m2v2B2Fn_71__b4 ++ m2v2B2Fn_71__b5 ++ m2v2B2Fn_71__b6 ++ m2v2B2Fn_71__b7 ++ m2v2B2Fn_71__b8 ++ m2v2B2Fn_71__b9 ++ m2v2B2Fn_71__b10 ++ m2v2B2Fn_71__b11 ++ m2v2B2Fn_71__b12 ++ m2v2B2Fn_71__b13 ++ m2v2B2Fn_71__b14 ++ m2v2B2Fn_71__b15 ++ m2v2B2Fn_71__b16 ++ m2v2B2Fn_71__b17 ++ m2v2B2Fn_71__b18 ++ m2v2B2Fn_71__b19 ++ m2v2B2Fn_71__b20 ++ m2v2B2Fn_71__b21 ++ m2v2B2Fn_71__b22 ++ m2v2B2Fn_71__b23 ++ m2v2B2Fn_71__b24 ++ m2v2B2Fn_71__b25 ++ m2v2B2Fn_71__b26 ++ m2v2B2Fn_71__b27 ++ m2v2B2Fn_71__b28 ++ m2v2B2Fn_71__b29 ++ m2v2B2Fn_71__b30 ++ m2v2B2Fn_71__b31 ++ m2v2B2Fn_71__b32 ++ m2v2B2Fn_71__b33 ++ m2v2B2Fn_71__b34 ++ m2v2B2Fn_71__b35 ++ m2v2B2Fn_71__b36 ++ m2v2B2Fn_71__b37 ++ m2v2B2Fn_71__b38 ++ m2v2B2Fn_71__b39 ++ m2v2B2Fn_71__b40 ++ m2v2B2Fn_71__b41 ++ m2v2B2Fn_71__b42 ++ m2v2B2Fn_71__b43 ++ m2v2B2Fn_71__b44 ++ m2v2B2Fn_71__b45 ++ m2v2B2Fn_71__b46 ++ m2v2B2Fn_71__b47 ++ m2v2B2Fn_71__b48 ++ m2v2B2Fn_71__b49 ++ m2v2B2Fn_71__b50 ++ m2v2B2Fn_71__b51 ++ m2v2B2Fn_71__b52 ++ m2v2B2Fn_71__b53 ++ m2v2B2Fn_71__b54 ++ m2v2B2Fn_71__b55 ++ m2v2B2Fn_71__b56 ++ m2v2B2Fn_71__b57 ++ m2v2B2Fn_71__b58 ++ m2v2B2Fn_71__b59 ++ m2v2B2Fn_71__b60 ++ m2v2B2Fn_71__b61 ++ m2v2B2Fn_71__b62 ++ m2v2B2Fn_71__b63 ++ m2v2B2Fn_71__b64 ++ m2v2B2Fn_71__b65 ++ m2v2B2Fn_71__b66 ++ m2v2B2Fn_71__b67 ++ m2v2B2Fn_71__b68 ++ m2v2B2Fn_71__b69) := by
    simp only [List.map_append, List.flatten_append, m2v2B2Fn_71__enc_c0, m2v2B2Fn_71__enc_c1, m2v2B2Fn_71__enc_c2, m2v2B2Fn_71__enc_c3, m2v2B2Fn_71__enc_c4, m2v2B2Fn_71__enc_c5, m2v2B2Fn_71__enc_c6, m2v2B2Fn_71__enc_c7, m2v2B2Fn_71__enc_c8, m2v2B2Fn_71__enc_c9, m2v2B2Fn_71__enc_c10, m2v2B2Fn_71__enc_c11, m2v2B2Fn_71__enc_c12, m2v2B2Fn_71__enc_c13, m2v2B2Fn_71__enc_c14, m2v2B2Fn_71__enc_c15, m2v2B2Fn_71__enc_c16, m2v2B2Fn_71__enc_c17, m2v2B2Fn_71__enc_c18, m2v2B2Fn_71__enc_c19, m2v2B2Fn_71__enc_c20, m2v2B2Fn_71__enc_c21, m2v2B2Fn_71__enc_c22, m2v2B2Fn_71__enc_c23, m2v2B2Fn_71__enc_c24, m2v2B2Fn_71__enc_c25, m2v2B2Fn_71__enc_c26, m2v2B2Fn_71__enc_c27, m2v2B2Fn_71__enc_c28, m2v2B2Fn_71__enc_c29, m2v2B2Fn_71__enc_c30, m2v2B2Fn_71__enc_c31, m2v2B2Fn_71__enc_c32, m2v2B2Fn_71__enc_c33, m2v2B2Fn_71__enc_c34, m2v2B2Fn_71__enc_c35, m2v2B2Fn_71__enc_c36, m2v2B2Fn_71__enc_c37, m2v2B2Fn_71__enc_c38, m2v2B2Fn_71__enc_c39, m2v2B2Fn_71__enc_c40, m2v2B2Fn_71__enc_c41, m2v2B2Fn_71__enc_c42, m2v2B2Fn_71__enc_c43, m2v2B2Fn_71__enc_c44, m2v2B2Fn_71__enc_c45, m2v2B2Fn_71__enc_c46, m2v2B2Fn_71__enc_c47, m2v2B2Fn_71__enc_c48, m2v2B2Fn_71__enc_c49, m2v2B2Fn_71__enc_c50, m2v2B2Fn_71__enc_c51, m2v2B2Fn_71__enc_c52, m2v2B2Fn_71__enc_c53, m2v2B2Fn_71__enc_c54, m2v2B2Fn_71__enc_c55, m2v2B2Fn_71__enc_c56, m2v2B2Fn_71__enc_c57, m2v2B2Fn_71__enc_c58, m2v2B2Fn_71__enc_c59, m2v2B2Fn_71__enc_c60, m2v2B2Fn_71__enc_c61, m2v2B2Fn_71__enc_c62, m2v2B2Fn_71__enc_c63, m2v2B2Fn_71__enc_c64, m2v2B2Fn_71__enc_c65, m2v2B2Fn_71__enc_c66, m2v2B2Fn_71__enc_c67, m2v2B2Fn_71__enc_c68, m2v2B2Fn_71__enc_c69]
  rw [m2v2B2Fn_71__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B2FnBody_71 : decodeBytecode m2v2B2FnBody_71 = some m2v2B2FnOps_71 := by
  have hval : m2v2B2FnOps_71.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B2Fn_71__val_all
  have henc : m2v2B2FnBody_71.data.toList = (m2v2B2FnOps_71.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B2Fn_71__body_eq, m2v2B2Fn_71__enc_all]
  exact decode_of_list_eq m2v2B2FnBody_71 m2v2B2FnOps_71 henc hval
end CashVM.WhirM2Blake3V2Decode
