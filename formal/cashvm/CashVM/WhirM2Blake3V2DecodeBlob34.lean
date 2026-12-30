import CashVM.WhirM2Blake3V2Decode
import CashVM.WhirM2Blake3V2BytesAux

namespace CashVM.WhirM2Blake3V2Decode
set_option maxRecDepth 20000
open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes CashVM.WhirM2Blake3V2Bytes

def m2v2B3FnOps_0 : Array Opcode := #[.opPick, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_0 : decodeBytecode m2v2B3FnBody_0 = some m2v2B3FnOps_0 :=
  m2v2_decode_direct_small m2v2B3FnBody_0 m2v2B3FnOps_0 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_0_size : m2v2B3FnOps_0.size = 6 := rfl
def m2v2B3FnOps_1 : Array Opcode := #[.opRoll, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 16, .opRoll, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSwap, .opSmallInt 3, .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_1 : decodeBytecode m2v2B3FnBody_1 = some m2v2B3FnOps_1 :=
  m2v2_decode_direct_small m2v2B3FnBody_1 m2v2B3FnOps_1 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_1_size : m2v2B3FnOps_1.size = 18 := rfl
def m2v2B3FnOps_2 : Array Opcode := #[.opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_2 : decodeBytecode m2v2B3FnBody_2 = some m2v2B3FnOps_2 :=
  m2v2_decode_direct_small m2v2B3FnBody_2 m2v2B3FnOps_2 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_2_size : m2v2B3FnOps_2.size = 5 := rfl
def m2v2B3FnOps_3 : Array Opcode := #[.opRoll, .opSmallInt 2, .opPick, .opSmallInt 9, .opInvoke, .opRot, .opSmallInt 4, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 1, .opPick, .opSmallInt 11, .opSmallInt 11, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 11, .opPick, .push .op0 ByteArray.empty, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_3 : decodeBytecode m2v2B3FnBody_3 = some m2v2B3FnOps_3 :=
  m2v2_decode_direct_small m2v2B3FnBody_3 m2v2B3FnOps_3 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_3_size : m2v2B3FnOps_3.size = 21 := rfl
def m2v2B3FnOps_4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opNum2Bin, .opCat, .opSmallInt 16, .opRoll, .opSmallInt 16, .opRoll, .opSmallInt 16, .opRoll, .opSmallInt 16, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opSplit, .opSmallInt 5, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 3, .opRoll]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_4 : decodeBytecode m2v2B3FnBody_4 = some m2v2B3FnOps_4 :=
  m2v2_decode_direct_small m2v2B3FnBody_4 m2v2B3FnOps_4 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_4_size : m2v2B3FnOps_4.size = 24 := rfl
def m2v2B3FnOps_5 : Array Opcode := #[.opSplit, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opSwap, .opCat, .opSmallInt 3, .opRoll, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSplit, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opSwap, .opSwap]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_5 : decodeBytecode m2v2B3FnBody_5 = some m2v2B3FnOps_5 :=
  m2v2_decode_direct_small m2v2B3FnBody_5 m2v2B3FnOps_5 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_5_size : m2v2B3FnOps_5.size = 28 := rfl
def m2v2B3FnOps_6 : Array Opcode := #[.opRoll, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .opSplit, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 6, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00])]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_6 : decodeBytecode m2v2B3FnBody_6 = some m2v2B3FnOps_6 :=
  m2v2_decode_direct_small m2v2B3FnBody_6 m2v2B3FnOps_6 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_6_size : m2v2B3FnOps_6.size = 17 := rfl
def m2v2B3FnOps_7 : Array Opcode := #[.opSmallInt 16, .opRoll, .opSmallInt 16, .opRoll, .opSmallInt 16, .opRoll, .opSmallInt 16, .opRoll, .opSmallInt 14, .opPick, .opSmallInt 14, .opPick, .opSmallInt 15, .opInvoke, .opSwap, .opSwap, .opSmallInt 5, .opSmallInt 11, .opInvoke, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opSmallInt 7, .opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opSwap, .opSwap, .opCat, .opSmallInt 10, .opRoll, .opCat, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18])]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_7 : decodeBytecode m2v2B3FnBody_7 = some m2v2B3FnOps_7 :=
  m2v2_decode_direct_small m2v2B3FnBody_7 m2v2B3FnOps_7 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_7_size : m2v2B3FnOps_7.size = 36 := rfl
def m2v2B3FnOps_8 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opRoll, .opSmallInt 16, .opPick, .opCat, .push (.direct 1) (ByteArray.mk #[0x12]), .opRoll, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opCat, .push (.direct 1) (ByteArray.mk #[0x12]), .opRoll, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x33])]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_8 : decodeBytecode m2v2B3FnBody_8 = some m2v2B3FnOps_8 :=
  m2v2_decode_direct_small m2v2B3FnBody_8 m2v2B3FnOps_8 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_8_size : m2v2B3FnOps_8.size = 24 := rfl
def m2v2B3FnOps_9 : Array Opcode := #[.opDup, .opToAltStack, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 12, .opRoll, .opNumEqualVerify, .opSmallInt 11, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 9, .opInvoke, .opFromAltStack, .opSmallInt 13, .opRoll, .opSwap, .opSmallInt 13, .opSmallInt 11, .opInvoke, .opSmallInt 12, .opRoll, .opSmallInt 16, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opRot, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_9 : decodeBytecode m2v2B3FnBody_9 = some m2v2B3FnOps_9 :=
  m2v2_decode_direct_small m2v2B3FnBody_9 m2v2B3FnOps_9 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_9_size : m2v2B3FnOps_9.size = 36 := rfl
def m2v2B3FnOps_10 : Array Opcode := #[.opSmallInt 2, .opPick, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opInvoke, .opRot, .opRot, .opSmallInt 3, .opInvoke, .opAdd, .opSmallInt 1, .opInvoke, .opFromAltStack]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_10 : decodeBytecode m2v2B3FnBody_10 = some m2v2B3FnOps_10 :=
  m2v2_decode_direct_small m2v2B3FnBody_10 m2v2B3FnOps_10 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_10_size : m2v2B3FnOps_10.size = 18 := rfl
def m2v2B3FnOps_11 : Array Opcode := #[.opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 14, .opInvoke, .opToAltStack, .opToAltStack, .opSmallInt 14, .opInvoke, .opFromAltStack, .opFromAltStack, .opSmallInt 14, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_11 : decodeBytecode m2v2B3FnBody_11 = some m2v2B3FnOps_11 :=
  m2v2_decode_direct_small m2v2B3FnBody_11 m2v2B3FnOps_11 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_11_size : m2v2B3FnOps_11.size = 26 := rfl
def m2v2B3FnOps_12 : Array Opcode := #[.opRot, .opDup, .opToAltStack, .opRot, .opSwap, .opSub, .opSmallInt 2, .opInvoke, .opAdd, .opSmallInt 3, .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_12 : decodeBytecode m2v2B3FnBody_12 = some m2v2B3FnOps_12 :=
  m2v2_decode_direct_small m2v2B3FnBody_12 m2v2B3FnOps_12 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_12_size : m2v2B3FnOps_12.size = 15 := rfl
def m2v2B3FnOps_13 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_13 : decodeBytecode m2v2B3FnBody_13 = some m2v2B3FnOps_13 :=
  m2v2_decode_direct_small m2v2B3FnBody_13 m2v2B3FnOps_13 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_13_size : m2v2B3FnOps_13.size = 11 := rfl
def m2v2B3Fn_14__c0 : Array Opcode := #[.opSmallInt 9, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 10, .opInvoke, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 10, .opInvoke, .opFromAltStack, .opSwap, .opSmallInt 2, .opPick, .opSmallInt 10, .opInvoke, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 10, .opInvoke, .opToAltStack, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 10]
private def m2v2B3Fn_14__b0 : List UInt8 := [0x59, 0x7a, 0x58, 0x7a, 0x53, 0x79, 0x5a, 0x8a, 0x6b, 0x55, 0x7a, 0x54, 0x7a, 0x53, 0x79, 0x5a, 0x8a, 0x6c, 0x7c, 0x52, 0x79, 0x5a, 0x8a, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x53, 0x79, 0x5a, 0x8a, 0x6b, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x5a]
theorem m2v2B3Fn_14__sz_c0 : m2v2B3Fn_14__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_14__val_c0 : m2v2B3Fn_14__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_14__enc_c0 : (m2v2B3Fn_14__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_14__b0 := by decide
def m2v2B3Fn_14__c1 : Array Opcode := #[.opInvoke, .opFromAltStack, .opSwap, .opRot, .opSmallInt 10, .opInvoke, .opFromAltStack, .opSwap]
private def m2v2B3Fn_14__b1 : List UInt8 := [0x8a, 0x6c, 0x7c, 0x7b, 0x5a, 0x8a, 0x6c, 0x7c]
theorem m2v2B3Fn_14__sz_c1 : m2v2B3Fn_14__c1.size = 8 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_14__val_c1 : m2v2B3Fn_14__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_14__enc_c1 : (m2v2B3Fn_14__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_14__b1 := by decide
def m2v2B3FnOps_14 : Array Opcode := m2v2B3Fn_14__c0 ++ m2v2B3Fn_14__c1
theorem m2v2B3FnOps_14_size : m2v2B3FnOps_14.size = 48 := by simp [m2v2B3FnOps_14, m2v2B3Fn_14__sz_c0, m2v2B3Fn_14__sz_c1]
private theorem m2v2B3Fn_14__toList_eq : m2v2B3FnOps_14.toList = (m2v2B3Fn_14__c0.toList ++ m2v2B3Fn_14__c1.toList) := by
  simp only [m2v2B3FnOps_14, Array.toList_append, List.append_assoc]
set_option maxRecDepth 60000 in
private theorem m2v2B3Fn_14__body_eq : m2v2B3FnBody_14.data.toList = [m2v2B3Fn_14__b0, m2v2B3Fn_14__b1].flatten := by
  have h := p3EqChunkStreams_sound 148 [] [m2v2B3FnBody_14.data.toList] [] [m2v2B3Fn_14__b0, m2v2B3Fn_14__b1] (by decide)
  simpa using h
private theorem m2v2B3Fn_14__val_all : m2v2B3FnOps_14.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B3Fn_14__c0.toList ++ m2v2B3Fn_14__c1.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B3Fn_14__val_c0, m2v2_toList_all_of_array_all m2v2B3Fn_14__val_c1, Bool.and_self]
  rw [m2v2B3Fn_14__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B3Fn_14__enc_all : (m2v2B3FnOps_14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B3Fn_14__b0, m2v2B3Fn_14__b1].flatten := by
  have he0 : ((m2v2B3Fn_14__c0.toList ++ m2v2B3Fn_14__c1.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B3Fn_14__b0 ++ m2v2B3Fn_14__b1) := by
    simp only [List.map_append, List.flatten_append, m2v2B3Fn_14__enc_c0, m2v2B3Fn_14__enc_c1]
  rw [m2v2B3Fn_14__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B3FnBody_14 : decodeBytecode m2v2B3FnBody_14 = some m2v2B3FnOps_14 := by
  have hval : m2v2B3FnOps_14.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B3Fn_14__val_all
  have henc : m2v2B3FnBody_14.data.toList = (m2v2B3FnOps_14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B3Fn_14__body_eq, m2v2B3Fn_14__enc_all]
  exact decode_of_list_eq m2v2B3FnBody_14 m2v2B3FnOps_14 henc hval
def m2v2B3FnOps_15 : Array Opcode := #[.opSmallInt 1, .opRot, .opRot, .opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSwap, .opBin2Num, .op2Dup, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opAdd, .opSwap, .opSub, .opSwap, .opSub, .opSmallInt 2, .opInvoke, .opDup, .opAdd, .opAdd, .op1Add, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_15 : decodeBytecode m2v2B3FnBody_15 = some m2v2B3FnOps_15 :=
  m2v2_decode_direct_small m2v2B3FnBody_15 m2v2B3FnOps_15 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_15_size : m2v2B3FnOps_15.size = 37 := rfl
def m2v2B3FnOps_16 : Array Opcode := #[.push .op0 ByteArray.empty, .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 5, .opInvoke, .opCat, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 40000 in
theorem decode_m2v2B3FnBody_16 : decodeBytecode m2v2B3FnBody_16 = some m2v2B3FnOps_16 :=
  m2v2_decode_direct_small m2v2B3FnBody_16 m2v2B3FnOps_16 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B3FnOps_16_size : m2v2B3FnOps_16.size = 15 := rfl
def m2v2B3Fn_17__c0 : Array Opcode := #[.opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 1, .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSwap, .opToAltStack, .opDup, .opToAltStack, .opSmallInt 6, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opRot, .opBegin, .opSize, .push (.direct 1) (ByteArray.mk #[0x18]), .opSub, .opSplit, .opSwap, .opToAltStack, .opSmallInt 4, .opInvoke, .opDup, .opSmallInt 3]
private def m2v2B3Fn_17__b0 : List UInt8 := [0x52, 0x7a, 0x01, 0x00, 0x7e, 0x51, 0x79, 0x7e, 0xa8, 0x01, 0x32, 0x8a, 0x7c, 0x6b, 0x76, 0x6b, 0x56, 0x8a, 0x57, 0x8a, 0x53, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x54, 0x8a, 0x6b, 0x00, 0x00, 0x7b, 0x65, 0x82, 0x01, 0x18, 0x94, 0x7f, 0x7c, 0x6b, 0x54, 0x8a, 0x76, 0x53]
theorem m2v2B3Fn_17__sz_c0 : m2v2B3Fn_17__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_17__val_c0 : m2v2B3Fn_17__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_17__enc_c0 : (m2v2B3Fn_17__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_17__b0 := by decide
def m2v2B3Fn_17__c1 : Array Opcode := #[.opRoll, .opAdd, .opRot, .opRot, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opSwap, .opFromAltStack, .opDup, .opToAltStack, .opDup, .opAdd, .opAdd, .opSmallInt 5, .opRoll, .opSwap, .opSub, .push (.direct 43) (ByteArray.mk #[0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09]), .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4]
private def m2v2B3Fn_17__b1 : List UInt8 := [0x7a, 0x93, 0x7b, 0x7b, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x7c, 0x6c, 0x76, 0x6b, 0x76, 0x93, 0x93, 0x55, 0x7a, 0x7c, 0x94, 0x2b, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x00, 0x00, 0xf6, 0xff, 0xff, 0xff, 0x09, 0x93, 0x51, 0x8a, 0x54, 0x79, 0x54, 0x79, 0x54]
theorem m2v2B3Fn_17__sz_c1 : m2v2B3Fn_17__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_17__val_c1 : m2v2B3Fn_17__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_17__enc_c1 : (m2v2B3Fn_17__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_17__b1 := by decide
def m2v2B3Fn_17__c2 : Array Opcode := #[.opPick, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 1, .opInvoke, .opFromAltStack, .opFromAltStack, .opRot, .opRot]
private def m2v2B3Fn_17__b2 : List UInt8 := [0x79, 0x54, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x01, 0x29, 0x8a, 0x6c, 0x93, 0x51, 0x8a, 0x6c, 0x6c, 0x7b, 0x7b]
theorem m2v2B3Fn_17__sz_c2 : m2v2B3Fn_17__c2.size = 16 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_17__val_c2 : m2v2B3Fn_17__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_17__enc_c2 : (m2v2B3Fn_17__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_17__b2 := by decide
def m2v2B3Fn_17__t0_0 : Array Opcode := m2v2B3Fn_17__c0 ++ m2v2B3Fn_17__c1
theorem m2v2B3Fn_17__sz_t0_0 : m2v2B3Fn_17__t0_0.size = 80 := by simp [m2v2B3Fn_17__t0_0, m2v2B3Fn_17__sz_c0, m2v2B3Fn_17__sz_c1]
def m2v2B3FnOps_17 : Array Opcode := m2v2B3Fn_17__t0_0 ++ m2v2B3Fn_17__c2
theorem m2v2B3FnOps_17_size : m2v2B3FnOps_17.size = 96 := by simp [m2v2B3FnOps_17, m2v2B3Fn_17__sz_t0_0, m2v2B3Fn_17__sz_c2]
private theorem m2v2B3Fn_17__toList_eq : m2v2B3FnOps_17.toList = (m2v2B3Fn_17__c0.toList ++ m2v2B3Fn_17__c1.toList ++ m2v2B3Fn_17__c2.toList) := by
  simp only [m2v2B3FnOps_17, m2v2B3Fn_17__t0_0, Array.toList_append, List.append_assoc]
set_option maxRecDepth 60000 in
private theorem m2v2B3Fn_17__body_eq : m2v2B3FnBody_17.data.toList = [m2v2B3Fn_17__b0, m2v2B3Fn_17__b1, m2v2B3Fn_17__b2].flatten := by
  have h := p3EqChunkStreams_sound 246 [] [m2v2B3FnBody_17.data.toList] [] [m2v2B3Fn_17__b0, m2v2B3Fn_17__b1, m2v2B3Fn_17__b2] (by decide)
  simpa using h
private theorem m2v2B3Fn_17__val_all : m2v2B3FnOps_17.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B3Fn_17__c0.toList ++ m2v2B3Fn_17__c1.toList ++ m2v2B3Fn_17__c2.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B3Fn_17__val_c0, m2v2_toList_all_of_array_all m2v2B3Fn_17__val_c1, m2v2_toList_all_of_array_all m2v2B3Fn_17__val_c2, Bool.and_self]
  rw [m2v2B3Fn_17__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B3Fn_17__enc_all : (m2v2B3FnOps_17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B3Fn_17__b0, m2v2B3Fn_17__b1, m2v2B3Fn_17__b2].flatten := by
  have he0 : ((m2v2B3Fn_17__c0.toList ++ m2v2B3Fn_17__c1.toList ++ m2v2B3Fn_17__c2.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B3Fn_17__b0 ++ m2v2B3Fn_17__b1 ++ m2v2B3Fn_17__b2) := by
    simp only [List.map_append, List.flatten_append, m2v2B3Fn_17__enc_c0, m2v2B3Fn_17__enc_c1, m2v2B3Fn_17__enc_c2]
  rw [m2v2B3Fn_17__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B3FnBody_17 : decodeBytecode m2v2B3FnBody_17 = some m2v2B3FnOps_17 := by
  have hval : m2v2B3FnOps_17.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B3Fn_17__val_all
  have henc : m2v2B3FnBody_17.data.toList = (m2v2B3FnOps_17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B3Fn_17__body_eq, m2v2B3Fn_17__enc_all]
  exact decode_of_list_eq m2v2B3FnBody_17 m2v2B3FnOps_17 henc hval
def m2v2B3Fn_18__c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .opSmallInt 6, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap]
private def m2v2B3Fn_18__b0 : List UInt8 := [0x00, 0x6b, 0x65, 0x01, 0x78, 0x7f, 0x53, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x01, 0x32, 0x8a, 0x76, 0x01, 0x33, 0x80, 0x6c, 0x7c, 0x7e, 0x6b, 0x56, 0x8a, 0x57, 0x8a, 0x55, 0x7a, 0x01, 0x18, 0x7f, 0x7c, 0x54, 0x8a, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x54, 0x8a, 0x7c]
theorem m2v2B3Fn_18__sz_c0 : m2v2B3Fn_18__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__val_c0 : m2v2B3Fn_18__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__enc_c0 : (m2v2B3Fn_18__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_18__b0 := by decide
def m2v2B3Fn_18__c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 4, .opInvoke, .opSwap, .opSmallInt 4, .opInvoke, .op2Dup, .opAdd, .opSmallInt 3, .opPick, .opAdd, .opSmallInt 4, .opPick, .opAdd, .opSmallInt 5, .opPick, .opDup, .opAdd, .opAdd, .opSmallInt 11, .opRoll, .opSwap, .opSub, .push (.direct 43) (ByteArray.mk #[0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05]), .opAdd, .opToAltStack, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick]
private def m2v2B3Fn_18__b1 : List UInt8 := [0x01, 0x18, 0x7f, 0x7c, 0x54, 0x8a, 0x7c, 0x01, 0x18, 0x7f, 0x7c, 0x54, 0x8a, 0x7c, 0x54, 0x8a, 0x6e, 0x93, 0x53, 0x79, 0x93, 0x54, 0x79, 0x93, 0x55, 0x79, 0x76, 0x93, 0x93, 0x5b, 0x7a, 0x7c, 0x94, 0x2b, 0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xff, 0xff, 0x05, 0x93, 0x6b, 0x57, 0x79, 0x57, 0x79, 0x57, 0x79]
theorem m2v2B3Fn_18__sz_c1 : m2v2B3Fn_18__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__val_c1 : m2v2B3Fn_18__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__enc_c1 : (m2v2B3Fn_18__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_18__b1 := by decide
def m2v2B3Fn_18__c2 : Array Opcode := #[.opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opAdd, .opSwap]
private def m2v2B3Fn_18__b2 : List UInt8 := [0x53, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x56, 0x79, 0x56, 0x79, 0x56, 0x79, 0x53, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x7a, 0x01, 0x29, 0x8a, 0x93, 0x54, 0x79, 0x54, 0x79, 0x54, 0x79, 0x53, 0x7a, 0x01, 0x29, 0x8a, 0x6c, 0x93, 0x7c]
theorem m2v2B3Fn_18__sz_c2 : m2v2B3Fn_18__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__val_c2 : m2v2B3Fn_18__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__enc_c2 : (m2v2B3Fn_18__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_18__b2 := by decide
def m2v2B3Fn_18__c3 : Array Opcode := #[.opToAltStack, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opFromAltStack, .opAdd, .opSmallInt 1, .opInvoke, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack]
private def m2v2B3Fn_18__b3 : List UInt8 := [0x6b, 0x01, 0x29, 0x8a, 0x6c, 0x93, 0x51, 0x8a, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x6c]
theorem m2v2B3Fn_18__sz_c3 : m2v2B3Fn_18__c3.size = 13 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__val_c3 : m2v2B3Fn_18__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_18__enc_c3 : (m2v2B3Fn_18__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_18__b3 := by decide
def m2v2B3Fn_18__t0_0 : Array Opcode := m2v2B3Fn_18__c0 ++ m2v2B3Fn_18__c1
theorem m2v2B3Fn_18__sz_t0_0 : m2v2B3Fn_18__t0_0.size = 80 := by simp [m2v2B3Fn_18__t0_0, m2v2B3Fn_18__sz_c0, m2v2B3Fn_18__sz_c1]
def m2v2B3Fn_18__t0_1 : Array Opcode := m2v2B3Fn_18__c2 ++ m2v2B3Fn_18__c3
theorem m2v2B3Fn_18__sz_t0_1 : m2v2B3Fn_18__t0_1.size = 53 := by simp [m2v2B3Fn_18__t0_1, m2v2B3Fn_18__sz_c2, m2v2B3Fn_18__sz_c3]
def m2v2B3FnOps_18 : Array Opcode := m2v2B3Fn_18__t0_0 ++ m2v2B3Fn_18__t0_1
theorem m2v2B3FnOps_18_size : m2v2B3FnOps_18.size = 133 := by simp [m2v2B3FnOps_18, m2v2B3Fn_18__sz_t0_0, m2v2B3Fn_18__sz_t0_1]
private theorem m2v2B3Fn_18__toList_eq : m2v2B3FnOps_18.toList = (m2v2B3Fn_18__c0.toList ++ m2v2B3Fn_18__c1.toList ++ m2v2B3Fn_18__c2.toList ++ m2v2B3Fn_18__c3.toList) := by
  simp only [m2v2B3FnOps_18, m2v2B3Fn_18__t0_1, m2v2B3Fn_18__t0_0, Array.toList_append, List.append_assoc]
set_option maxRecDepth 60000 in
private theorem m2v2B3Fn_18__body_eq : m2v2B3FnBody_18.data.toList = [m2v2B3Fn_18__b0, m2v2B3Fn_18__b1, m2v2B3Fn_18__b2, m2v2B3Fn_18__b3].flatten := by
  have h := p3EqChunkStreams_sound 289 [] [m2v2B3FnBody_18.data.toList] [] [m2v2B3Fn_18__b0, m2v2B3Fn_18__b1, m2v2B3Fn_18__b2, m2v2B3Fn_18__b3] (by decide)
  simpa using h
private theorem m2v2B3Fn_18__val_all : m2v2B3FnOps_18.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B3Fn_18__c0.toList ++ m2v2B3Fn_18__c1.toList ++ m2v2B3Fn_18__c2.toList ++ m2v2B3Fn_18__c3.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B3Fn_18__val_c0, m2v2_toList_all_of_array_all m2v2B3Fn_18__val_c1, m2v2_toList_all_of_array_all m2v2B3Fn_18__val_c2, m2v2_toList_all_of_array_all m2v2B3Fn_18__val_c3, Bool.and_self]
  rw [m2v2B3Fn_18__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B3Fn_18__enc_all : (m2v2B3FnOps_18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B3Fn_18__b0, m2v2B3Fn_18__b1, m2v2B3Fn_18__b2, m2v2B3Fn_18__b3].flatten := by
  have he0 : ((m2v2B3Fn_18__c0.toList ++ m2v2B3Fn_18__c1.toList ++ m2v2B3Fn_18__c2.toList ++ m2v2B3Fn_18__c3.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B3Fn_18__b0 ++ m2v2B3Fn_18__b1 ++ m2v2B3Fn_18__b2 ++ m2v2B3Fn_18__b3) := by
    simp only [List.map_append, List.flatten_append, m2v2B3Fn_18__enc_c0, m2v2B3Fn_18__enc_c1, m2v2B3Fn_18__enc_c2, m2v2B3Fn_18__enc_c3]
  rw [m2v2B3Fn_18__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B3FnBody_18 : decodeBytecode m2v2B3FnBody_18 = some m2v2B3FnOps_18 := by
  have hval : m2v2B3FnOps_18.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B3Fn_18__val_all
  have henc : m2v2B3FnBody_18.data.toList = (m2v2B3FnOps_18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B3Fn_18__body_eq, m2v2B3Fn_18__enc_all]
  exact decode_of_list_eq m2v2B3FnBody_18 m2v2B3FnOps_18 henc hval
def m2v2B3Fn_19__c0 : Array Opcode := #[.opSmallInt 1, .opPick, .opSize, .opNip, .push (.direct 2) (ByteArray.mk #[0x68, 0x1c]), .opNumEqualVerify, .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 6, .opRoll, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 9, .opRoll, .opSmallInt 3, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opSwap, .push .op0 ByteArray.empty, .opNumEqualVerify, .opSmallInt 11, .opRoll, .opSmallInt 4, .opInvoke, .push .op0 ByteArray.empty, .opInvoke]
private def m2v2B3Fn_19__b0 : List UInt8 := [0x51, 0x79, 0x82, 0x77, 0x02, 0x68, 0x1c, 0x9d, 0x54, 0x8a, 0x00, 0x51, 0x00, 0x00, 0x00, 0x56, 0x7a, 0x02, 0xc0, 0x00, 0x7f, 0x01, 0x18, 0x7f, 0x59, 0x7a, 0x53, 0x79, 0x59, 0x8a, 0x53, 0x7a, 0x01, 0x3c, 0x8a, 0x01, 0x3b, 0x8a, 0x7c, 0x00, 0x9d, 0x5b, 0x7a, 0x54, 0x8a, 0x00, 0x8a]
theorem m2v2B3Fn_19__sz_c0 : m2v2B3Fn_19__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__val_c0 : m2v2B3Fn_19__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__enc_c0 : (m2v2B3Fn_19__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_19__b0 := by decide
def m2v2B3Fn_19__c1 : Array Opcode := #[.opSmallInt 1, .opNumEqualVerify, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opRot, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 10]
private def m2v2B3Fn_19__b1 : List UInt8 := [0x51, 0x9d, 0x58, 0x7a, 0x01, 0x32, 0x8a, 0x00, 0x79, 0x01, 0x33, 0x80, 0x7b, 0x01, 0x32, 0x8a, 0x00, 0x79, 0x01, 0x33, 0x80, 0x53, 0x7a, 0x7c, 0x7e, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5a]
theorem m2v2B3Fn_19__sz_c1 : m2v2B3Fn_19__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__val_c1 : m2v2B3Fn_19__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__enc_c1 : (m2v2B3Fn_19__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_19__b1 := by decide
def m2v2B3Fn_19__c2 : Array Opcode := #[.opRoll, .opSmallInt 15, .opInvoke, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 2, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 1, .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opSplit, .opSmallInt 5, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke]
private def m2v2B3Fn_19__b2 : List UInt8 := [0x7a, 0x5f, 0x8a, 0x53, 0x7a, 0x01, 0x32, 0x8a, 0x53, 0x7a, 0x53, 0x7a, 0x52, 0x5b, 0x8a, 0x54, 0x7a, 0x01, 0x18, 0x7f, 0x54, 0x01, 0x3e, 0x8a, 0x55, 0x7a, 0x53, 0x7a, 0x93, 0x51, 0x8a, 0x54, 0x7a, 0x02, 0xd8, 0x00, 0x7f, 0x55, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x01, 0x3d, 0x8a]
theorem m2v2B3Fn_19__sz_c2 : m2v2B3Fn_19__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__val_c2 : m2v2B3Fn_19__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__enc_c2 : (m2v2B3Fn_19__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_19__b2 := by decide
def m2v2B3Fn_19__c3 : Array Opcode := #[.opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x78]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .opSmallInt 13, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .opSmallInt 13, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x48, 0x03]), .opSmallInt 13, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x38, 0x04]), .opSmallInt 13, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x28, 0x05]), .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll]
private def m2v2B3Fn_19__b3 : List UInt8 := [0x53, 0x7a, 0x01, 0x78, 0x60, 0x8a, 0x01, 0x11, 0x01, 0x40, 0x8a, 0x02, 0x68, 0x01, 0x5d, 0x8a, 0x02, 0x58, 0x02, 0x5d, 0x8a, 0x02, 0x48, 0x03, 0x5d, 0x8a, 0x02, 0x38, 0x04, 0x5d, 0x8a, 0x02, 0x28, 0x05, 0x60, 0x8a, 0x01, 0x15, 0x01, 0x3f, 0x8a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a]
theorem m2v2B3Fn_19__sz_c3 : m2v2B3Fn_19__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__val_c3 : m2v2B3Fn_19__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__enc_c3 : (m2v2B3Fn_19__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_19__b3 := by decide
def m2v2B3Fn_19__c4 : Array Opcode := #[.opSmallInt 13, .opRoll, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 15, .opInvoke, .opSwap, .opSwap, .opSmallInt 2, .opSmallInt 11, .opInvoke, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x33]), .opNum2Bin, .opSwap, .opSwap, .opCat, .opSmallInt 7, .opRoll, .opCat, .opSmallInt 6, .opRoll, .opSize, .opNip, .opNot, .opVerify, .opSmallInt 3, .opRoll, .opSwap, .opSmallInt 12, .opInvoke, .opCat, .opSwap]
private def m2v2B3Fn_19__b4 : List UInt8 := [0x5d, 0x7a, 0x5b, 0x79, 0x5b, 0x79, 0x5f, 0x8a, 0x7c, 0x7c, 0x52, 0x5b, 0x8a, 0x54, 0x7a, 0x01, 0x33, 0x80, 0x54, 0x7a, 0x01, 0x33, 0x80, 0x7c, 0x7c, 0x7e, 0x57, 0x7a, 0x7e, 0x56, 0x7a, 0x82, 0x77, 0x91, 0x69, 0x53, 0x7a, 0x7c, 0x5c, 0x8a, 0x7e, 0x7c]
theorem m2v2B3Fn_19__sz_c4 : m2v2B3Fn_19__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__val_c4 : m2v2B3Fn_19__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__enc_c4 : (m2v2B3Fn_19__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_19__b4 := by decide
def m2v2B3Fn_19__c5 : Array Opcode := #[.opSmallInt 5, .opInvoke, .opCat, .opSwap, .opSmallInt 5, .opInvoke, .opCat, .opRot, .opSmallInt 5, .opInvoke, .opCat, .opSmallInt 4, .opRoll, .opSmallInt 12, .opInvoke, .opCat, .opSmallInt 3, .opRoll, .opSmallInt 12, .opInvoke, .opCat, .opRot, .opSmallInt 12, .opInvoke, .opCat, .opToAltStack, .op2Drop, .opFromAltStack]
private def m2v2B3Fn_19__b5 : List UInt8 := [0x55, 0x8a, 0x7e, 0x7c, 0x55, 0x8a, 0x7e, 0x7b, 0x55, 0x8a, 0x7e, 0x54, 0x7a, 0x5c, 0x8a, 0x7e, 0x53, 0x7a, 0x5c, 0x8a, 0x7e, 0x7b, 0x5c, 0x8a, 0x7e, 0x6b, 0x6d, 0x6c]
theorem m2v2B3Fn_19__sz_c5 : m2v2B3Fn_19__c5.size = 28 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__val_c5 : m2v2B3Fn_19__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__enc_c5 : (m2v2B3Fn_19__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B3Fn_19__b5 := by decide
def m2v2B3Fn_19__t0_0 : Array Opcode := m2v2B3Fn_19__c0 ++ m2v2B3Fn_19__c1
theorem m2v2B3Fn_19__sz_t0_0 : m2v2B3Fn_19__t0_0.size = 80 := by simp [m2v2B3Fn_19__t0_0, m2v2B3Fn_19__sz_c0, m2v2B3Fn_19__sz_c1]
def m2v2B3Fn_19__t0_1 : Array Opcode := m2v2B3Fn_19__c2 ++ m2v2B3Fn_19__c3
theorem m2v2B3Fn_19__sz_t0_1 : m2v2B3Fn_19__t0_1.size = 80 := by simp [m2v2B3Fn_19__t0_1, m2v2B3Fn_19__sz_c2, m2v2B3Fn_19__sz_c3]
def m2v2B3Fn_19__t0_2 : Array Opcode := m2v2B3Fn_19__c4 ++ m2v2B3Fn_19__c5
theorem m2v2B3Fn_19__sz_t0_2 : m2v2B3Fn_19__t0_2.size = 68 := by simp [m2v2B3Fn_19__t0_2, m2v2B3Fn_19__sz_c4, m2v2B3Fn_19__sz_c5]
def m2v2B3Fn_19__t1_0 : Array Opcode := m2v2B3Fn_19__t0_0 ++ m2v2B3Fn_19__t0_1
theorem m2v2B3Fn_19__sz_t1_0 : m2v2B3Fn_19__t1_0.size = 160 := by simp [m2v2B3Fn_19__t1_0, m2v2B3Fn_19__sz_t0_0, m2v2B3Fn_19__sz_t0_1]
def m2v2B3FnOps_19 : Array Opcode := m2v2B3Fn_19__t1_0 ++ m2v2B3Fn_19__t0_2
theorem m2v2B3FnOps_19_size : m2v2B3FnOps_19.size = 228 := by simp [m2v2B3FnOps_19, m2v2B3Fn_19__sz_t1_0, m2v2B3Fn_19__sz_t0_2]
private theorem m2v2B3Fn_19__toList_eq : m2v2B3FnOps_19.toList = (m2v2B3Fn_19__c0.toList ++ m2v2B3Fn_19__c1.toList ++ m2v2B3Fn_19__c2.toList ++ m2v2B3Fn_19__c3.toList ++ m2v2B3Fn_19__c4.toList ++ m2v2B3Fn_19__c5.toList) := by
  simp only [m2v2B3FnOps_19, m2v2B3Fn_19__t1_0, m2v2B3Fn_19__t0_2, m2v2B3Fn_19__t0_1, m2v2B3Fn_19__t0_0, Array.toList_append, List.append_assoc]
private def m2v2B3Fn_19BEqRem_0 : List UInt8 := []
private def m2v2B3Fn_19BEqLG_0 : List (List UInt8) := [m2v2B3FnBody_19_k0.toList, m2v2B3FnBody_19_k1.toList, m2v2B3FnBody_19_k2.toList, m2v2B3FnBody_19_k3.toList, m2v2B3FnBody_19_k4.toList]
private def m2v2B3Fn_19BEqRG_0 : List (List UInt8) := [m2v2B3Fn_19__b0, m2v2B3Fn_19__b1, m2v2B3Fn_19__b2, m2v2B3Fn_19__b3, m2v2B3Fn_19__b4, m2v2B3Fn_19__b5]
set_option maxRecDepth 60000 in
private theorem m2v2B3Fn_19BEqGM_0 : m2v2B3Fn_19BEqRem_0 ++ m2v2B3Fn_19BEqLG_0.flatten = m2v2B3Fn_19BEqRG_0.flatten := by
  have h := p3EqChunkStreams_sound 362 m2v2B3Fn_19BEqRem_0 m2v2B3Fn_19BEqLG_0 [] m2v2B3Fn_19BEqRG_0 (by decide)
  simpa [List.flatten_append] using h
private theorem m2v2B3Fn_19__be_match : (m2v2B3Fn_19BEqLG_0).flatten = (m2v2B3Fn_19BEqRG_0).flatten := by
  simpa [m2v2B3Fn_19BEqRem_0] using m2v2B3Fn_19BEqGM_0
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__l_eq : [m2v2B3FnBody_19_k0.toList, m2v2B3FnBody_19_k1.toList, m2v2B3FnBody_19_k2.toList, m2v2B3FnBody_19_k3.toList, m2v2B3FnBody_19_k4.toList] = (m2v2B3Fn_19BEqLG_0) := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B3Fn_19__r_eq : [m2v2B3Fn_19__b0, m2v2B3Fn_19__b1, m2v2B3Fn_19__b2, m2v2B3Fn_19__b3, m2v2B3Fn_19__b4, m2v2B3Fn_19__b5] = (m2v2B3Fn_19BEqRG_0) := rfl
private theorem m2v2B3Fn_19__body_eq : m2v2B3FnBody_19.data.toList = [m2v2B3Fn_19__b0, m2v2B3Fn_19__b1, m2v2B3Fn_19__b2, m2v2B3Fn_19__b3, m2v2B3Fn_19__b4, m2v2B3Fn_19__b5].flatten := by
  rw [m2v2B3FnBody_19_toList_eq, m2v2B3Fn_19__l_eq, m2v2B3Fn_19__r_eq]; exact m2v2B3Fn_19__be_match
private theorem m2v2B3Fn_19__val_all : m2v2B3FnOps_19.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B3Fn_19__c0.toList ++ m2v2B3Fn_19__c1.toList ++ m2v2B3Fn_19__c2.toList ++ m2v2B3Fn_19__c3.toList ++ m2v2B3Fn_19__c4.toList ++ m2v2B3Fn_19__c5.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B3Fn_19__val_c0, m2v2_toList_all_of_array_all m2v2B3Fn_19__val_c1, m2v2_toList_all_of_array_all m2v2B3Fn_19__val_c2, m2v2_toList_all_of_array_all m2v2B3Fn_19__val_c3, m2v2_toList_all_of_array_all m2v2B3Fn_19__val_c4, m2v2_toList_all_of_array_all m2v2B3Fn_19__val_c5, Bool.and_self]
  rw [m2v2B3Fn_19__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B3Fn_19__enc_all : (m2v2B3FnOps_19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B3Fn_19__b0, m2v2B3Fn_19__b1, m2v2B3Fn_19__b2, m2v2B3Fn_19__b3, m2v2B3Fn_19__b4, m2v2B3Fn_19__b5].flatten := by
  have he0 : ((m2v2B3Fn_19__c0.toList ++ m2v2B3Fn_19__c1.toList ++ m2v2B3Fn_19__c2.toList ++ m2v2B3Fn_19__c3.toList ++ m2v2B3Fn_19__c4.toList ++ m2v2B3Fn_19__c5.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B3Fn_19__b0 ++ m2v2B3Fn_19__b1 ++ m2v2B3Fn_19__b2 ++ m2v2B3Fn_19__b3 ++ m2v2B3Fn_19__b4 ++ m2v2B3Fn_19__b5) := by
    simp only [List.map_append, List.flatten_append, m2v2B3Fn_19__enc_c0, m2v2B3Fn_19__enc_c1, m2v2B3Fn_19__enc_c2, m2v2B3Fn_19__enc_c3, m2v2B3Fn_19__enc_c4, m2v2B3Fn_19__enc_c5]
  rw [m2v2B3Fn_19__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B3FnBody_19 : decodeBytecode m2v2B3FnBody_19 = some m2v2B3FnOps_19 := by
  have hval : m2v2B3FnOps_19.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B3Fn_19__val_all
  have henc : m2v2B3FnBody_19.data.toList = (m2v2B3FnOps_19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B3Fn_19__body_eq, m2v2B3Fn_19__enc_all]
  exact decode_of_list_eq m2v2B3FnBody_19 m2v2B3FnOps_19 henc hval
def m2v2B4Fn_0__c0 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 4, .opToAltStack, .opBegin, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00])]
private def m2v2B4Fn_0__b0 : List UInt8 := [0x02, 0x80, 0x01, 0x7f, 0x02, 0x80, 0x01, 0x7f, 0x02, 0x80, 0x01, 0x7f, 0x6b, 0x6b, 0x6b, 0x6b, 0x54, 0x6b, 0x65, 0x6c, 0x6c, 0x7c, 0x6b, 0x01, 0x60, 0x7f, 0x01, 0x60, 0x7f, 0x01, 0x60, 0x7f, 0x6b, 0x6b, 0x6b, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x6b, 0x6b, 0x6b, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00]
theorem m2v2B4Fn_0__sz_c0 : m2v2B4Fn_0__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c0 : m2v2B4Fn_0__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c0 : (m2v2B4Fn_0__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b0 := by decide
def m2v2B4Fn_0__c1 : Array Opcode := #[.opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat]
private def m2v2B4Fn_0__b1 : List UInt8 := [0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e]
theorem m2v2B4Fn_0__sz_c1 : m2v2B4Fn_0__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c1 : m2v2B4Fn_0__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c1 : (m2v2B4Fn_0__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b1 := by decide
def m2v2B4Fn_0__c2 : Array Opcode := #[.opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap]
private def m2v2B4Fn_0__b2 : List UInt8 := [0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x6b, 0x6b, 0x6b, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c]
theorem m2v2B4Fn_0__sz_c2 : m2v2B4Fn_0__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c2 : m2v2B4Fn_0__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c2 : (m2v2B4Fn_0__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b2 := by decide
def m2v2B4Fn_0__c3 : Array Opcode := #[.opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit]
private def m2v2B4Fn_0__b3 : List UInt8 := [0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f]
theorem m2v2B4Fn_0__sz_c3 : m2v2B4Fn_0__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c3 : m2v2B4Fn_0__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c3 : (m2v2B4Fn_0__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b3 := by decide
def m2v2B4Fn_0__c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8]
private def m2v2B4Fn_0__b4 : List UInt8 := [0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x6b, 0x6b, 0x6b, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58]
theorem m2v2B4Fn_0__sz_c4 : m2v2B4Fn_0__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c4 : m2v2B4Fn_0__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c4 : (m2v2B4Fn_0__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b4 := by decide
def m2v2B4Fn_0__c5 : Array Opcode := #[.opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])]
private def m2v2B4Fn_0__b5 : List UInt8 := [0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
theorem m2v2B4Fn_0__sz_c5 : m2v2B4Fn_0__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c5 : m2v2B4Fn_0__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c5 : (m2v2B4Fn_0__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b5 := by decide
def m2v2B4Fn_0__c6 : Array Opcode := #[.opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat]
private def m2v2B4Fn_0__b6 : List UInt8 := [0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x01, 0x18, 0x7f, 0x6b, 0x6b, 0x6b, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e]
theorem m2v2B4Fn_0__sz_c6 : m2v2B4Fn_0__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c6 : m2v2B4Fn_0__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c6 : (m2v2B4Fn_0__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b6 := by decide
def m2v2B4Fn_0__c7 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opSwap, .opCat, .opCat, .opBin2Num, .opFromAltStack, .op1Sub, .opDup]
private def m2v2B4Fn_0__b7 : List UInt8 := [0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x8c, 0x76]
theorem m2v2B4Fn_0__sz_c7 : m2v2B4Fn_0__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c7 : m2v2B4Fn_0__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c7 : (m2v2B4Fn_0__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b7 := by decide
def m2v2B4Fn_0__c8 : Array Opcode := #[.opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop]
private def m2v2B4Fn_0__b8 : List UInt8 := [0x6b, 0x91, 0x66, 0x6c, 0x75]
theorem m2v2B4Fn_0__sz_c8 : m2v2B4Fn_0__c8.size = 5 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__val_c8 : m2v2B4Fn_0__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__enc_c8 : (m2v2B4Fn_0__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_0__b8 := by decide
def m2v2B4Fn_0__t0_0 : Array Opcode := m2v2B4Fn_0__c0 ++ m2v2B4Fn_0__c1
theorem m2v2B4Fn_0__sz_t0_0 : m2v2B4Fn_0__t0_0.size = 80 := by simp [m2v2B4Fn_0__t0_0, m2v2B4Fn_0__sz_c0, m2v2B4Fn_0__sz_c1]
def m2v2B4Fn_0__t0_1 : Array Opcode := m2v2B4Fn_0__c2 ++ m2v2B4Fn_0__c3
theorem m2v2B4Fn_0__sz_t0_1 : m2v2B4Fn_0__t0_1.size = 80 := by simp [m2v2B4Fn_0__t0_1, m2v2B4Fn_0__sz_c2, m2v2B4Fn_0__sz_c3]
def m2v2B4Fn_0__t0_2 : Array Opcode := m2v2B4Fn_0__c4 ++ m2v2B4Fn_0__c5
theorem m2v2B4Fn_0__sz_t0_2 : m2v2B4Fn_0__t0_2.size = 80 := by simp [m2v2B4Fn_0__t0_2, m2v2B4Fn_0__sz_c4, m2v2B4Fn_0__sz_c5]
def m2v2B4Fn_0__t0_3 : Array Opcode := m2v2B4Fn_0__c6 ++ m2v2B4Fn_0__c7
theorem m2v2B4Fn_0__sz_t0_3 : m2v2B4Fn_0__t0_3.size = 80 := by simp [m2v2B4Fn_0__t0_3, m2v2B4Fn_0__sz_c6, m2v2B4Fn_0__sz_c7]
def m2v2B4Fn_0__t1_0 : Array Opcode := m2v2B4Fn_0__t0_0 ++ m2v2B4Fn_0__t0_1
theorem m2v2B4Fn_0__sz_t1_0 : m2v2B4Fn_0__t1_0.size = 160 := by simp [m2v2B4Fn_0__t1_0, m2v2B4Fn_0__sz_t0_0, m2v2B4Fn_0__sz_t0_1]
def m2v2B4Fn_0__t1_1 : Array Opcode := m2v2B4Fn_0__t0_2 ++ m2v2B4Fn_0__t0_3
theorem m2v2B4Fn_0__sz_t1_1 : m2v2B4Fn_0__t1_1.size = 160 := by simp [m2v2B4Fn_0__t1_1, m2v2B4Fn_0__sz_t0_2, m2v2B4Fn_0__sz_t0_3]
def m2v2B4Fn_0__t2_0 : Array Opcode := m2v2B4Fn_0__t1_0 ++ m2v2B4Fn_0__t1_1
theorem m2v2B4Fn_0__sz_t2_0 : m2v2B4Fn_0__t2_0.size = 320 := by simp [m2v2B4Fn_0__t2_0, m2v2B4Fn_0__sz_t1_0, m2v2B4Fn_0__sz_t1_1]
def m2v2B4FnOps_0 : Array Opcode := m2v2B4Fn_0__t2_0 ++ m2v2B4Fn_0__c8
theorem m2v2B4FnOps_0_size : m2v2B4FnOps_0.size = 325 := by simp [m2v2B4FnOps_0, m2v2B4Fn_0__sz_t2_0, m2v2B4Fn_0__sz_c8]
private theorem m2v2B4Fn_0__toList_eq : m2v2B4FnOps_0.toList = (m2v2B4Fn_0__c0.toList ++ m2v2B4Fn_0__c1.toList ++ m2v2B4Fn_0__c2.toList ++ m2v2B4Fn_0__c3.toList ++ m2v2B4Fn_0__c4.toList ++ m2v2B4Fn_0__c5.toList ++ m2v2B4Fn_0__c6.toList ++ m2v2B4Fn_0__c7.toList ++ m2v2B4Fn_0__c8.toList) := by
  simp only [m2v2B4FnOps_0, m2v2B4Fn_0__t2_0, m2v2B4Fn_0__t1_1, m2v2B4Fn_0__t1_0, m2v2B4Fn_0__t0_3, m2v2B4Fn_0__t0_2, m2v2B4Fn_0__t0_1, m2v2B4Fn_0__t0_0, Array.toList_append, List.append_assoc]
private def m2v2B4Fn_0BEqRem_0 : List UInt8 := []
private def m2v2B4Fn_0BEqRem_1 : List UInt8 := [0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x81, 0x6c, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7c, 0x7e, 0x7e, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
private def m2v2B4Fn_0BEqLG_0 : List (List UInt8) := [m2v2B4FnBody_0_k0.toList, m2v2B4FnBody_0_k1.toList, m2v2B4FnBody_0_k2.toList, m2v2B4FnBody_0_k3.toList, m2v2B4FnBody_0_k4.toList, m2v2B4FnBody_0_k5.toList, m2v2B4FnBody_0_k6.toList]
private def m2v2B4Fn_0BEqRG_0 : List (List UInt8) := [m2v2B4Fn_0__b0, m2v2B4Fn_0__b1, m2v2B4Fn_0__b2, m2v2B4Fn_0__b3, m2v2B4Fn_0__b4]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_0BEqGM_0 : m2v2B4Fn_0BEqRem_0 ++ m2v2B4Fn_0BEqLG_0.flatten = m2v2B4Fn_0BEqRG_0.flatten ++ m2v2B4Fn_0BEqRem_1 := by
  have h := p3EqChunkStreams_sound 548 m2v2B4Fn_0BEqRem_0 m2v2B4Fn_0BEqLG_0 [] (m2v2B4Fn_0BEqRG_0 ++ [m2v2B4Fn_0BEqRem_1]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_0BEqLG_1 : List (List UInt8) := [m2v2B4FnBody_0_k7.toList, m2v2B4FnBody_0_k8.toList, m2v2B4FnBody_0_k9.toList, m2v2B4FnBody_0_k10.toList]
private def m2v2B4Fn_0BEqRG_1 : List (List UInt8) := [m2v2B4Fn_0__b5, m2v2B4Fn_0__b6, m2v2B4Fn_0__b7, m2v2B4Fn_0__b8]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_0BEqGM_1 : m2v2B4Fn_0BEqRem_1 ++ m2v2B4Fn_0BEqLG_1.flatten = m2v2B4Fn_0BEqRG_1.flatten := by
  have h := p3EqChunkStreams_sound 361 m2v2B4Fn_0BEqRem_1 m2v2B4Fn_0BEqLG_1 [] m2v2B4Fn_0BEqRG_1 (by decide)
  simpa [List.flatten_append] using h
private theorem m2v2B4Fn_0__be_match : (m2v2B4Fn_0BEqLG_0 ++ m2v2B4Fn_0BEqLG_1).flatten = (m2v2B4Fn_0BEqRG_0 ++ m2v2B4Fn_0BEqRG_1).flatten := by
  have h0 : m2v2B4Fn_0BEqRem_0 ++ (m2v2B4Fn_0BEqLG_0 ++ m2v2B4Fn_0BEqLG_1).flatten = (m2v2B4Fn_0BEqRG_0 ++ m2v2B4Fn_0BEqRG_1).flatten := by
    have h_0 := p3_stream_step_eq m2v2B4Fn_0BEqRem_0 m2v2B4Fn_0BEqRem_1 m2v2B4Fn_0BEqLG_0 (m2v2B4Fn_0BEqLG_1) m2v2B4Fn_0BEqRG_0 (m2v2B4Fn_0BEqRG_1) m2v2B4Fn_0BEqGM_0 m2v2B4Fn_0BEqGM_1
    simpa only [List.append_assoc] using h_0
  simpa [m2v2B4Fn_0BEqRem_0] using h0
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__l_eq : [m2v2B4FnBody_0_k0.toList, m2v2B4FnBody_0_k1.toList, m2v2B4FnBody_0_k2.toList, m2v2B4FnBody_0_k3.toList, m2v2B4FnBody_0_k4.toList, m2v2B4FnBody_0_k5.toList, m2v2B4FnBody_0_k6.toList, m2v2B4FnBody_0_k7.toList, m2v2B4FnBody_0_k8.toList, m2v2B4FnBody_0_k9.toList, m2v2B4FnBody_0_k10.toList] = (m2v2B4Fn_0BEqLG_0 ++ m2v2B4Fn_0BEqLG_1) := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_0__r_eq : [m2v2B4Fn_0__b0, m2v2B4Fn_0__b1, m2v2B4Fn_0__b2, m2v2B4Fn_0__b3, m2v2B4Fn_0__b4, m2v2B4Fn_0__b5, m2v2B4Fn_0__b6, m2v2B4Fn_0__b7, m2v2B4Fn_0__b8] = (m2v2B4Fn_0BEqRG_0 ++ m2v2B4Fn_0BEqRG_1) := rfl
private theorem m2v2B4Fn_0__body_eq : m2v2B4FnBody_0.data.toList = [m2v2B4Fn_0__b0, m2v2B4Fn_0__b1, m2v2B4Fn_0__b2, m2v2B4Fn_0__b3, m2v2B4Fn_0__b4, m2v2B4Fn_0__b5, m2v2B4Fn_0__b6, m2v2B4Fn_0__b7, m2v2B4Fn_0__b8].flatten := by
  rw [m2v2B4FnBody_0_toList_eq, m2v2B4Fn_0__l_eq, m2v2B4Fn_0__r_eq]; exact m2v2B4Fn_0__be_match
private theorem m2v2B4Fn_0__val_all : m2v2B4FnOps_0.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B4Fn_0__c0.toList ++ m2v2B4Fn_0__c1.toList ++ m2v2B4Fn_0__c2.toList ++ m2v2B4Fn_0__c3.toList ++ m2v2B4Fn_0__c4.toList ++ m2v2B4Fn_0__c5.toList ++ m2v2B4Fn_0__c6.toList ++ m2v2B4Fn_0__c7.toList ++ m2v2B4Fn_0__c8.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c0, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c1, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c2, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c3, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c4, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c5, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c6, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c7, m2v2_toList_all_of_array_all m2v2B4Fn_0__val_c8, Bool.and_self]
  rw [m2v2B4Fn_0__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B4Fn_0__enc_all : (m2v2B4FnOps_0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B4Fn_0__b0, m2v2B4Fn_0__b1, m2v2B4Fn_0__b2, m2v2B4Fn_0__b3, m2v2B4Fn_0__b4, m2v2B4Fn_0__b5, m2v2B4Fn_0__b6, m2v2B4Fn_0__b7, m2v2B4Fn_0__b8].flatten := by
  have he0 : ((m2v2B4Fn_0__c0.toList ++ m2v2B4Fn_0__c1.toList ++ m2v2B4Fn_0__c2.toList ++ m2v2B4Fn_0__c3.toList ++ m2v2B4Fn_0__c4.toList ++ m2v2B4Fn_0__c5.toList ++ m2v2B4Fn_0__c6.toList ++ m2v2B4Fn_0__c7.toList ++ m2v2B4Fn_0__c8.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B4Fn_0__b0 ++ m2v2B4Fn_0__b1 ++ m2v2B4Fn_0__b2 ++ m2v2B4Fn_0__b3 ++ m2v2B4Fn_0__b4 ++ m2v2B4Fn_0__b5 ++ m2v2B4Fn_0__b6 ++ m2v2B4Fn_0__b7 ++ m2v2B4Fn_0__b8) := by
    simp only [List.map_append, List.flatten_append, m2v2B4Fn_0__enc_c0, m2v2B4Fn_0__enc_c1, m2v2B4Fn_0__enc_c2, m2v2B4Fn_0__enc_c3, m2v2B4Fn_0__enc_c4, m2v2B4Fn_0__enc_c5, m2v2B4Fn_0__enc_c6, m2v2B4Fn_0__enc_c7, m2v2B4Fn_0__enc_c8]
  rw [m2v2B4Fn_0__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B4FnBody_0 : decodeBytecode m2v2B4FnBody_0 = some m2v2B4FnOps_0 := by
  have hval : m2v2B4FnOps_0.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B4Fn_0__val_all
  have henc : m2v2B4FnBody_0.data.toList = (m2v2B4FnOps_0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B4Fn_0__body_eq, m2v2B4Fn_0__enc_all]
  exact decode_of_list_eq m2v2B4FnBody_0 m2v2B4FnOps_0 henc hval
def m2v2B4FnOps_1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x00, 0x06]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opFromAltStack, .push (.direct 2) (ByteArray.mk #[0x00, 0x06]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke]
set_option maxRecDepth 40000 in
theorem decode_m2v2B4FnBody_1 : decodeBytecode m2v2B4FnBody_1 = some m2v2B4FnOps_1 :=
  m2v2_decode_direct_small m2v2B4FnBody_1 m2v2B4FnOps_1 (by decide) (m2v2_array_all_of_toList_all (by decide))
theorem m2v2B4FnOps_1_size : m2v2B4FnOps_1.size = 20 := rfl
def m2v2B4Fn_2__c0 : Array Opcode := #[.opDup, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul]
private def m2v2B4Fn_2__b0 : List UInt8 := [0x76, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95]
theorem m2v2B4Fn_2__sz_c0 : m2v2B4Fn_2__c0.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c0 : m2v2B4Fn_2__c0.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c0 : (m2v2B4Fn_2__c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b0 := by decide
def m2v2B4Fn_2__c1 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver]
private def m2v2B4Fn_2__b1 : List UInt8 := [0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78]
theorem m2v2B4Fn_2__sz_c1 : m2v2B4Fn_2__c1.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c1 : m2v2B4Fn_2__c1.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c1 : (m2v2B4Fn_2__c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b1 := by decide
def m2v2B4Fn_2__c2 : Array Opcode := #[.opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
private def m2v2B4Fn_2__b2 : List UInt8 := [0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97]
theorem m2v2B4Fn_2__sz_c2 : m2v2B4Fn_2__c2.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c2 : m2v2B4Fn_2__c2.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c2 : (m2v2B4Fn_2__c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b2 := by decide
def m2v2B4Fn_2__c3 : Array Opcode := #[.opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul]
private def m2v2B4Fn_2__b3 : List UInt8 := [0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95]
theorem m2v2B4Fn_2__sz_c3 : m2v2B4Fn_2__c3.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c3 : m2v2B4Fn_2__c3.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c3 : (m2v2B4Fn_2__c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b3 := by decide
def m2v2B4Fn_2__c4 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opOver, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opDrop, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 2) (ByteArray.mk #[0x02, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x03, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick]
private def m2v2B4Fn_2__b4 : List UInt8 := [0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x75, 0x02, 0x00, 0x01, 0x79, 0x02, 0x02, 0x01, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x02, 0x03, 0x01, 0x79, 0x01, 0x20, 0x79]
theorem m2v2B4Fn_2__sz_c4 : m2v2B4Fn_2__c4.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c4 : m2v2B4Fn_2__c4.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c4 : (m2v2B4Fn_2__c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b4 := by decide
def m2v2B4Fn_2__c5 : Array Opcode := #[.opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x04, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x05, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x06, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x07, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x09, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x0a, 0x01]), .opPick]
private def m2v2B4Fn_2__b5 : List UInt8 := [0x95, 0x93, 0x02, 0x04, 0x01, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x02, 0x05, 0x01, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x02, 0x06, 0x01, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x02, 0x07, 0x01, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x02, 0x08, 0x01, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x02, 0x09, 0x01, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x02, 0x0a, 0x01, 0x79]
theorem m2v2B4Fn_2__sz_c5 : m2v2B4Fn_2__c5.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c5 : m2v2B4Fn_2__c5.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c5 : (m2v2B4Fn_2__c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b5 := by decide
def m2v2B4Fn_2__c6 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x0b, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x0c, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x0d, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x0e, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x0f, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x10, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd]
private def m2v2B4Fn_2__b6 : List UInt8 := [0x01, 0x19, 0x79, 0x95, 0x93, 0x02, 0x0b, 0x01, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x02, 0x0c, 0x01, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x02, 0x0d, 0x01, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x02, 0x0e, 0x01, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x02, 0x0f, 0x01, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x02, 0x10, 0x01, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93]
theorem m2v2B4Fn_2__sz_c6 : m2v2B4Fn_2__c6.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c6 : m2v2B4Fn_2__c6.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c6 : (m2v2B4Fn_2__c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b6 := by decide
def m2v2B4Fn_2__c7 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x11, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x12, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x13, 0x01]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x14, 0x01]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x15, 0x01]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x16, 0x01]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x17, 0x01]), .opPick, .opSmallInt 12, .opPick]
private def m2v2B4Fn_2__b7 : List UInt8 := [0x02, 0x11, 0x01, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x02, 0x12, 0x01, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x13, 0x01, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x14, 0x01, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x15, 0x01, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x16, 0x01, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x17, 0x01, 0x79, 0x5c, 0x79]
theorem m2v2B4Fn_2__sz_c7 : m2v2B4Fn_2__c7.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c7 : m2v2B4Fn_2__c7.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c7 : (m2v2B4Fn_2__c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b7 := by decide
def m2v2B4Fn_2__c8 : Array Opcode := #[.opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x18, 0x01]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x19, 0x01]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x1a, 0x01]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x1b, 0x01]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x1c, 0x01]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x1d, 0x01]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x1e, 0x01]), .opPick]
private def m2v2B4Fn_2__b8 : List UInt8 := [0x95, 0x93, 0x02, 0x18, 0x01, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x19, 0x01, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x1a, 0x01, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x1b, 0x01, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x1c, 0x01, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x1d, 0x01, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x1e, 0x01, 0x79]
theorem m2v2B4Fn_2__sz_c8 : m2v2B4Fn_2__c8.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c8 : m2v2B4Fn_2__c8.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c8 : (m2v2B4Fn_2__c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b8 := by decide
def m2v2B4Fn_2__c9 : Array Opcode := #[.opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x1f, 0x01]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 2) (ByteArray.mk #[0xe1, 0x00]), .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe2, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe3, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe4, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul]
private def m2v2B4Fn_2__b9 : List UInt8 := [0x55, 0x79, 0x95, 0x93, 0x02, 0x1f, 0x01, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x20, 0x01, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x02, 0xe1, 0x00, 0x79, 0x93, 0x02, 0xe2, 0x00, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x02, 0xe3, 0x00, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x02, 0xe4, 0x00, 0x79, 0x01, 0x1f, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c9 : m2v2B4Fn_2__c9.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c9 : m2v2B4Fn_2__c9.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c9 : (m2v2B4Fn_2__c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b9 := by decide
def m2v2B4Fn_2__c10 : Array Opcode := #[.opAdd, .push (.direct 2) (ByteArray.mk #[0xe5, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe6, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe7, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe8, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe9, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xea, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xeb, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18])]
private def m2v2B4Fn_2__b10 : List UInt8 := [0x93, 0x02, 0xe5, 0x00, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x02, 0xe6, 0x00, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x02, 0xe7, 0x00, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x02, 0xe8, 0x00, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x02, 0xe9, 0x00, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x02, 0xea, 0x00, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x02, 0xeb, 0x00, 0x79, 0x01, 0x18]
theorem m2v2B4Fn_2__sz_c10 : m2v2B4Fn_2__c10.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c10 : m2v2B4Fn_2__c10.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c10 : (m2v2B4Fn_2__c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b10 := by decide
def m2v2B4Fn_2__c11 : Array Opcode := #[.opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xec, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xed, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xee, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xef, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf1, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf2, 0x00])]
private def m2v2B4Fn_2__b11 : List UInt8 := [0x79, 0x95, 0x93, 0x02, 0xec, 0x00, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x02, 0xed, 0x00, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x02, 0xee, 0x00, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x02, 0xef, 0x00, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x02, 0xf0, 0x00, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x02, 0xf1, 0x00, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x02, 0xf2, 0x00]
theorem m2v2B4Fn_2__sz_c11 : m2v2B4Fn_2__c11.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c11 : m2v2B4Fn_2__c11.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c11 : (m2v2B4Fn_2__c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b11 := by decide
def m2v2B4Fn_2__c12 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf3, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf4, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf6, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf7, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xf8, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul]
private def m2v2B4Fn_2__b12 : List UInt8 := [0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0xf3, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0xf4, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0xf5, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0xf6, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0xf7, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0xf8, 0x00, 0x79, 0x5b, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c12 : m2v2B4Fn_2__c12.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c12 : m2v2B4Fn_2__c12.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c12 : (m2v2B4Fn_2__c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b12 := by decide
def m2v2B4Fn_2__c13 : Array Opcode := #[.opAdd, .push (.direct 2) (ByteArray.mk #[0xf9, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xfa, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xfb, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xfc, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xfd, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xfe, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xff, 0x00]), .opPick, .opSmallInt 4]
private def m2v2B4Fn_2__b13 : List UInt8 := [0x93, 0x02, 0xf9, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0xfa, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0xfb, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0xfc, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0xfd, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0xfe, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0xff, 0x00, 0x79, 0x54]
theorem m2v2B4Fn_2__sz_c13 : m2v2B4Fn_2__c13.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c13 : m2v2B4Fn_2__c13.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c13 : (m2v2B4Fn_2__c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b13 := by decide
def m2v2B4Fn_2__c14 : Array Opcode := #[.opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 2) (ByteArray.mk #[0xc1, 0x00]), .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc2, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc3, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc4, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc5, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd]
private def m2v2B4Fn_2__b14 : List UInt8 := [0x79, 0x95, 0x93, 0x02, 0x00, 0x01, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x02, 0xc1, 0x00, 0x79, 0x93, 0x02, 0xc2, 0x00, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x02, 0xc3, 0x00, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x02, 0xc4, 0x00, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x02, 0xc5, 0x00, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93]
theorem m2v2B4Fn_2__sz_c14 : m2v2B4Fn_2__c14.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c14 : m2v2B4Fn_2__c14.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c14 : (m2v2B4Fn_2__c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b14 := by decide
def m2v2B4Fn_2__c15 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xc6, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc7, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc8, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc9, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xca, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xcb, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xcc, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick]
private def m2v2B4Fn_2__b15 : List UInt8 := [0x02, 0xc6, 0x00, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x02, 0xc7, 0x00, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x02, 0xc8, 0x00, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x02, 0xc9, 0x00, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x02, 0xca, 0x00, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x02, 0xcb, 0x00, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x02, 0xcc, 0x00, 0x79, 0x01, 0x17, 0x79]
theorem m2v2B4Fn_2__sz_c15 : m2v2B4Fn_2__c15.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c15 : m2v2B4Fn_2__c15.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c15 : (m2v2B4Fn_2__c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b15 := by decide
def m2v2B4Fn_2__c16 : Array Opcode := #[.opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xcd, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xce, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xcf, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd0, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd1, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd2, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd3, 0x00]), .opPick]
private def m2v2B4Fn_2__b16 : List UInt8 := [0x95, 0x93, 0x02, 0xcd, 0x00, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x02, 0xce, 0x00, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x02, 0xcf, 0x00, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x02, 0xd0, 0x00, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x02, 0xd1, 0x00, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x02, 0xd2, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0xd3, 0x00, 0x79]
theorem m2v2B4Fn_2__sz_c16 : m2v2B4Fn_2__c16.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c16 : m2v2B4Fn_2__c16.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c16 : (m2v2B4Fn_2__c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b16 := by decide
def m2v2B4Fn_2__c17 : Array Opcode := #[.opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd4, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd5, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd6, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd7, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd9, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd]
private def m2v2B4Fn_2__b17 : List UInt8 := [0x60, 0x79, 0x95, 0x93, 0x02, 0xd4, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0xd5, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0xd6, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0xd7, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0xd8, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0xd9, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93]
theorem m2v2B4Fn_2__sz_c17 : m2v2B4Fn_2__c17.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c17 : m2v2B4Fn_2__c17.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c17 : (m2v2B4Fn_2__c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b17 := by decide
def m2v2B4Fn_2__c18 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xda, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xdb, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xdc, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xdd, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xde, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xdf, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xe0, 0x00]), .opPick, .opSmallInt 3, .opPick]
private def m2v2B4Fn_2__b18 : List UInt8 := [0x02, 0xda, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0xdb, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0xdc, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0xdd, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0xde, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0xdf, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0xe0, 0x00, 0x79, 0x53, 0x79]
theorem m2v2B4Fn_2__sz_c18 : m2v2B4Fn_2__c18.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c18 : m2v2B4Fn_2__c18.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c18 : (m2v2B4Fn_2__c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b18 := by decide
def m2v2B4Fn_2__c19 : Array Opcode := #[.opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 2) (ByteArray.mk #[0xa1, 0x00]), .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa3, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa4, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa5, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa6, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa7, 0x00])]
private def m2v2B4Fn_2__b19 : List UInt8 := [0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x02, 0xa1, 0x00, 0x79, 0x93, 0x02, 0xa2, 0x00, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x02, 0xa3, 0x00, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x02, 0xa4, 0x00, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x02, 0xa5, 0x00, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x02, 0xa6, 0x00, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x02, 0xa7, 0x00]
theorem m2v2B4Fn_2__sz_c19 : m2v2B4Fn_2__c19.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c19 : m2v2B4Fn_2__c19.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c19 : (m2v2B4Fn_2__c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b19 := by decide
def m2v2B4Fn_2__c20 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa9, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xaa, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xab, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xac, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xad, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul]
private def m2v2B4Fn_2__b20 : List UInt8 := [0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x02, 0xa8, 0x00, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x02, 0xa9, 0x00, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x02, 0xaa, 0x00, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x02, 0xab, 0x00, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x02, 0xac, 0x00, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x02, 0xad, 0x00, 0x79, 0x01, 0x16, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c20 : m2v2B4Fn_2__c20.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c20 : m2v2B4Fn_2__c20.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c20 : (m2v2B4Fn_2__c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b20 := by decide
def m2v2B4Fn_2__c21 : Array Opcode := #[.opAdd, .push (.direct 2) (ByteArray.mk #[0xae, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xaf, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb0, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb1, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb2, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb3, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb4, 0x00]), .opPick, .opSmallInt 15]
private def m2v2B4Fn_2__b21 : List UInt8 := [0x93, 0x02, 0xae, 0x00, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x02, 0xaf, 0x00, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x02, 0xb0, 0x00, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x02, 0xb1, 0x00, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x02, 0xb2, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0xb3, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0xb4, 0x00, 0x79, 0x5f]
theorem m2v2B4Fn_2__sz_c21 : m2v2B4Fn_2__c21.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c21 : m2v2B4Fn_2__c21.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c21 : (m2v2B4Fn_2__c21.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b21 := by decide
def m2v2B4Fn_2__c22 : Array Opcode := #[.opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb5, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb6, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb7, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb8, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xb9, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xba, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xbb, 0x00])]
private def m2v2B4Fn_2__b22 : List UInt8 := [0x79, 0x95, 0x93, 0x02, 0xb5, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0xb6, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0xb7, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0xb8, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0xb9, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0xba, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0xbb, 0x00]
theorem m2v2B4Fn_2__sz_c22 : m2v2B4Fn_2__c22.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c22 : m2v2B4Fn_2__c22.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c22 : (m2v2B4Fn_2__c22.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b22 := by decide
def m2v2B4Fn_2__c23 : Array Opcode := #[.opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xbc, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xbd, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xbe, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xbf, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 2) (ByteArray.mk #[0x81, 0x00])]
private def m2v2B4Fn_2__b23 : List UInt8 := [0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0xbc, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0xbd, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0xbe, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0xbf, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0xc0, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x02, 0x81, 0x00]
theorem m2v2B4Fn_2__sz_c23 : m2v2B4Fn_2__c23.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c23 : m2v2B4Fn_2__c23.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c23 : (m2v2B4Fn_2__c23.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b23 := by decide
def m2v2B4Fn_2__c24 : Array Opcode := #[.opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick]
private def m2v2B4Fn_2__b24 : List UInt8 := [0x79, 0x93, 0x02, 0x82, 0x00, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79]
theorem m2v2B4Fn_2__sz_c24 : m2v2B4Fn_2__c24.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c24 : m2v2B4Fn_2__c24.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c24 : (m2v2B4Fn_2__c24.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b24 := by decide
def m2v2B4Fn_2__c25 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd]
private def m2v2B4Fn_2__b25 : List UInt8 := [0x01, 0x1b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93]
theorem m2v2B4Fn_2__sz_c25 : m2v2B4Fn_2__c25.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c25 : m2v2B4Fn_2__c25.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c25 : (m2v2B4Fn_2__c25.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b25 := by decide
def m2v2B4Fn_2__c26 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x91, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x92, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x93, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x94, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x95, 0x00]), .opPick, .opSmallInt 14, .opPick]
private def m2v2B4Fn_2__b26 : List UInt8 := [0x02, 0x8f, 0x00, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x02, 0x91, 0x00, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x02, 0x92, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x93, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x94, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x95, 0x00, 0x79, 0x5e, 0x79]
theorem m2v2B4Fn_2__sz_c26 : m2v2B4Fn_2__c26.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c26 : m2v2B4Fn_2__c26.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c26 : (m2v2B4Fn_2__c26.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b26 := by decide
def m2v2B4Fn_2__c27 : Array Opcode := #[.opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x96, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x97, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x98, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x99, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x9a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x9b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .opPick]
private def m2v2B4Fn_2__b27 : List UInt8 := [0x95, 0x93, 0x02, 0x96, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x97, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x98, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x99, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x9a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x9b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x9c, 0x00, 0x79]
theorem m2v2B4Fn_2__sz_c27 : m2v2B4Fn_2__c27.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c27 : m2v2B4Fn_2__c27.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c27 : (m2v2B4Fn_2__c27.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b27 := by decide
def m2v2B4Fn_2__c28 : Array Opcode := #[.opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x9d, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x9e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul]
private def m2v2B4Fn_2__b28 : List UInt8 := [0x57, 0x79, 0x95, 0x93, 0x02, 0x9d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x9e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x9f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0xa0, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x21, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c28 : m2v2B4Fn_2__c28.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c28 : m2v2B4Fn_2__c28.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c28 : (m2v2B4Fn_2__c28.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b28 := by decide
def m2v2B4Fn_2__c29 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a])]
private def m2v2B4Fn_2__b29 : List UInt8 := [0x93, 0x01, 0x63, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x01, 0x1a]
theorem m2v2B4Fn_2__sz_c29 : m2v2B4Fn_2__c29.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c29 : m2v2B4Fn_2__c29.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c29 : (m2v2B4Fn_2__c29.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b29 := by decide
def m2v2B4Fn_2__c30 : Array Opcode := #[.opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70])]
private def m2v2B4Fn_2__b30 : List UInt8 := [0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x01, 0x70]
theorem m2v2B4Fn_2__sz_c30 : m2v2B4Fn_2__c30.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c30 : m2v2B4Fn_2__c30.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c30 : (m2v2B4Fn_2__c30.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b30 := by decide
def m2v2B4Fn_2__c31 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul]
private def m2v2B4Fn_2__b31 : List UInt8 := [0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x01, 0x71, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c31 : m2v2B4Fn_2__c31.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c31 : m2v2B4Fn_2__c31.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c31 : (m2v2B4Fn_2__c31.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b31 := by decide
def m2v2B4Fn_2__c32 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6]
private def m2v2B4Fn_2__b32 : List UInt8 := [0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56]
theorem m2v2B4Fn_2__sz_c32 : m2v2B4Fn_2__c32.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c32 : m2v2B4Fn_2__c32.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c32 : (m2v2B4Fn_2__c32.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b32 := by decide
def m2v2B4Fn_2__c33 : Array Opcode := #[.opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd]
private def m2v2B4Fn_2__b33 : List UInt8 := [0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93]
theorem m2v2B4Fn_2__sz_c33 : m2v2B4Fn_2__c33.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c33 : m2v2B4Fn_2__c33.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c33 : (m2v2B4Fn_2__c33.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b33 := by decide
def m2v2B4Fn_2__c34 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick]
private def m2v2B4Fn_2__b34 : List UInt8 := [0x01, 0x44, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x01, 0x19, 0x79]
theorem m2v2B4Fn_2__sz_c34 : m2v2B4Fn_2__c34.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c34 : m2v2B4Fn_2__c34.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c34 : (m2v2B4Fn_2__c34.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b34 := by decide
def m2v2B4Fn_2__c35 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick]
private def m2v2B4Fn_2__b35 : List UInt8 := [0x95, 0x93, 0x01, 0x4b, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x01, 0x50, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x01, 0x51, 0x79]
theorem m2v2B4Fn_2__sz_c35 : m2v2B4Fn_2__c35.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c35 : m2v2B4Fn_2__c35.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c35 : (m2v2B4Fn_2__c35.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b35 := by decide
def m2v2B4Fn_2__c36 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd]
private def m2v2B4Fn_2__b36 : List UInt8 := [0x01, 0x12, 0x79, 0x95, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93]
theorem m2v2B4Fn_2__sz_c36 : m2v2B4Fn_2__c36.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c36 : m2v2B4Fn_2__c36.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c36 : (m2v2B4Fn_2__c36.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b36 := by decide
def m2v2B4Fn_2__c37 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick]
private def m2v2B4Fn_2__b37 : List UInt8 := [0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79]
theorem m2v2B4Fn_2__sz_c37 : m2v2B4Fn_2__c37.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c37 : m2v2B4Fn_2__c37.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c37 : (m2v2B4Fn_2__c37.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b37 := by decide
def m2v2B4Fn_2__c38 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 1, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25])]
private def m2v2B4Fn_2__b38 : List UInt8 := [0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x01, 0x25]
theorem m2v2B4Fn_2__sz_c38 : m2v2B4Fn_2__c38.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c38 : m2v2B4Fn_2__c38.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c38 : (m2v2B4Fn_2__c38.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b38 := by decide
def m2v2B4Fn_2__c39 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opMul]
private def m2v2B4Fn_2__b39 : List UInt8 := [0x79, 0x01, 0x1e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x01, 0x1d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x01, 0x1c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x01, 0x1b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x01, 0x18, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c39 : m2v2B4Fn_2__c39.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c39 : m2v2B4Fn_2__c39.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c39 : (m2v2B4Fn_2__c39.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b39 := by decide
def m2v2B4Fn_2__c40 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11])]
private def m2v2B4Fn_2__b40 : List UInt8 := [0x93, 0x01, 0x2c, 0x79, 0x01, 0x17, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x01, 0x16, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x01, 0x15, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x01, 0x14, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x01, 0x13, 0x79, 0x95, 0x93, 0x01, 0x31, 0x79, 0x01, 0x12, 0x79, 0x95, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11]
theorem m2v2B4Fn_2__sz_c40 : m2v2B4Fn_2__c40.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c40 : m2v2B4Fn_2__c40.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c40 : (m2v2B4Fn_2__c40.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b40 := by decide
def m2v2B4Fn_2__c41 : Array Opcode := #[.opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2v2B4Fn_2__b41 : List UInt8 := [0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39]
theorem m2v2B4Fn_2__sz_c41 : m2v2B4Fn_2__c41.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c41 : m2v2B4Fn_2__c41.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c41 : (m2v2B4Fn_2__c41.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b41 := by decide
def m2v2B4Fn_2__c42 : Array Opcode := #[.opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul]
private def m2v2B4Fn_2__b42 : List UInt8 := [0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95]
theorem m2v2B4Fn_2__sz_c42 : m2v2B4Fn_2__c42.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c42 : m2v2B4Fn_2__c42.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c42 : (m2v2B4Fn_2__c42.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b42 := by decide
def m2v2B4Fn_2__c43 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
private def m2v2B4Fn_2__b43 : List UInt8 := [0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d]
theorem m2v2B4Fn_2__sz_c43 : m2v2B4Fn_2__c43.size = 40 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c43 : m2v2B4Fn_2__c43.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c43 : (m2v2B4Fn_2__c43.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b43 := by decide
def m2v2B4Fn_2__c44 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def m2v2B4Fn_2__b44 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
theorem m2v2B4Fn_2__sz_c44 : m2v2B4Fn_2__c44.size = 11 := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__val_c44 : m2v2B4Fn_2__c44.all validOpEncoding = true := m2v2_array_all_of_toList_all (by decide)
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__enc_c44 : (m2v2B4Fn_2__c44.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = m2v2B4Fn_2__b44 := by decide
def m2v2B4Fn_2__t0_0 : Array Opcode := m2v2B4Fn_2__c0 ++ m2v2B4Fn_2__c1
theorem m2v2B4Fn_2__sz_t0_0 : m2v2B4Fn_2__t0_0.size = 80 := by simp [m2v2B4Fn_2__t0_0, m2v2B4Fn_2__sz_c0, m2v2B4Fn_2__sz_c1]
def m2v2B4Fn_2__t0_1 : Array Opcode := m2v2B4Fn_2__c2 ++ m2v2B4Fn_2__c3
theorem m2v2B4Fn_2__sz_t0_1 : m2v2B4Fn_2__t0_1.size = 80 := by simp [m2v2B4Fn_2__t0_1, m2v2B4Fn_2__sz_c2, m2v2B4Fn_2__sz_c3]
def m2v2B4Fn_2__t0_2 : Array Opcode := m2v2B4Fn_2__c4 ++ m2v2B4Fn_2__c5
theorem m2v2B4Fn_2__sz_t0_2 : m2v2B4Fn_2__t0_2.size = 80 := by simp [m2v2B4Fn_2__t0_2, m2v2B4Fn_2__sz_c4, m2v2B4Fn_2__sz_c5]
def m2v2B4Fn_2__t0_3 : Array Opcode := m2v2B4Fn_2__c6 ++ m2v2B4Fn_2__c7
theorem m2v2B4Fn_2__sz_t0_3 : m2v2B4Fn_2__t0_3.size = 80 := by simp [m2v2B4Fn_2__t0_3, m2v2B4Fn_2__sz_c6, m2v2B4Fn_2__sz_c7]
def m2v2B4Fn_2__t0_4 : Array Opcode := m2v2B4Fn_2__c8 ++ m2v2B4Fn_2__c9
theorem m2v2B4Fn_2__sz_t0_4 : m2v2B4Fn_2__t0_4.size = 80 := by simp [m2v2B4Fn_2__t0_4, m2v2B4Fn_2__sz_c8, m2v2B4Fn_2__sz_c9]
def m2v2B4Fn_2__t0_5 : Array Opcode := m2v2B4Fn_2__c10 ++ m2v2B4Fn_2__c11
theorem m2v2B4Fn_2__sz_t0_5 : m2v2B4Fn_2__t0_5.size = 80 := by simp [m2v2B4Fn_2__t0_5, m2v2B4Fn_2__sz_c10, m2v2B4Fn_2__sz_c11]
def m2v2B4Fn_2__t0_6 : Array Opcode := m2v2B4Fn_2__c12 ++ m2v2B4Fn_2__c13
theorem m2v2B4Fn_2__sz_t0_6 : m2v2B4Fn_2__t0_6.size = 80 := by simp [m2v2B4Fn_2__t0_6, m2v2B4Fn_2__sz_c12, m2v2B4Fn_2__sz_c13]
def m2v2B4Fn_2__t0_7 : Array Opcode := m2v2B4Fn_2__c14 ++ m2v2B4Fn_2__c15
theorem m2v2B4Fn_2__sz_t0_7 : m2v2B4Fn_2__t0_7.size = 80 := by simp [m2v2B4Fn_2__t0_7, m2v2B4Fn_2__sz_c14, m2v2B4Fn_2__sz_c15]
def m2v2B4Fn_2__t0_8 : Array Opcode := m2v2B4Fn_2__c16 ++ m2v2B4Fn_2__c17
theorem m2v2B4Fn_2__sz_t0_8 : m2v2B4Fn_2__t0_8.size = 80 := by simp [m2v2B4Fn_2__t0_8, m2v2B4Fn_2__sz_c16, m2v2B4Fn_2__sz_c17]
def m2v2B4Fn_2__t0_9 : Array Opcode := m2v2B4Fn_2__c18 ++ m2v2B4Fn_2__c19
theorem m2v2B4Fn_2__sz_t0_9 : m2v2B4Fn_2__t0_9.size = 80 := by simp [m2v2B4Fn_2__t0_9, m2v2B4Fn_2__sz_c18, m2v2B4Fn_2__sz_c19]
def m2v2B4Fn_2__t0_10 : Array Opcode := m2v2B4Fn_2__c20 ++ m2v2B4Fn_2__c21
theorem m2v2B4Fn_2__sz_t0_10 : m2v2B4Fn_2__t0_10.size = 80 := by simp [m2v2B4Fn_2__t0_10, m2v2B4Fn_2__sz_c20, m2v2B4Fn_2__sz_c21]
def m2v2B4Fn_2__t0_11 : Array Opcode := m2v2B4Fn_2__c22 ++ m2v2B4Fn_2__c23
theorem m2v2B4Fn_2__sz_t0_11 : m2v2B4Fn_2__t0_11.size = 80 := by simp [m2v2B4Fn_2__t0_11, m2v2B4Fn_2__sz_c22, m2v2B4Fn_2__sz_c23]
def m2v2B4Fn_2__t0_12 : Array Opcode := m2v2B4Fn_2__c24 ++ m2v2B4Fn_2__c25
theorem m2v2B4Fn_2__sz_t0_12 : m2v2B4Fn_2__t0_12.size = 80 := by simp [m2v2B4Fn_2__t0_12, m2v2B4Fn_2__sz_c24, m2v2B4Fn_2__sz_c25]
def m2v2B4Fn_2__t0_13 : Array Opcode := m2v2B4Fn_2__c26 ++ m2v2B4Fn_2__c27
theorem m2v2B4Fn_2__sz_t0_13 : m2v2B4Fn_2__t0_13.size = 80 := by simp [m2v2B4Fn_2__t0_13, m2v2B4Fn_2__sz_c26, m2v2B4Fn_2__sz_c27]
def m2v2B4Fn_2__t0_14 : Array Opcode := m2v2B4Fn_2__c28 ++ m2v2B4Fn_2__c29
theorem m2v2B4Fn_2__sz_t0_14 : m2v2B4Fn_2__t0_14.size = 80 := by simp [m2v2B4Fn_2__t0_14, m2v2B4Fn_2__sz_c28, m2v2B4Fn_2__sz_c29]
def m2v2B4Fn_2__t0_15 : Array Opcode := m2v2B4Fn_2__c30 ++ m2v2B4Fn_2__c31
theorem m2v2B4Fn_2__sz_t0_15 : m2v2B4Fn_2__t0_15.size = 80 := by simp [m2v2B4Fn_2__t0_15, m2v2B4Fn_2__sz_c30, m2v2B4Fn_2__sz_c31]
def m2v2B4Fn_2__t0_16 : Array Opcode := m2v2B4Fn_2__c32 ++ m2v2B4Fn_2__c33
theorem m2v2B4Fn_2__sz_t0_16 : m2v2B4Fn_2__t0_16.size = 80 := by simp [m2v2B4Fn_2__t0_16, m2v2B4Fn_2__sz_c32, m2v2B4Fn_2__sz_c33]
def m2v2B4Fn_2__t0_17 : Array Opcode := m2v2B4Fn_2__c34 ++ m2v2B4Fn_2__c35
theorem m2v2B4Fn_2__sz_t0_17 : m2v2B4Fn_2__t0_17.size = 80 := by simp [m2v2B4Fn_2__t0_17, m2v2B4Fn_2__sz_c34, m2v2B4Fn_2__sz_c35]
def m2v2B4Fn_2__t0_18 : Array Opcode := m2v2B4Fn_2__c36 ++ m2v2B4Fn_2__c37
theorem m2v2B4Fn_2__sz_t0_18 : m2v2B4Fn_2__t0_18.size = 80 := by simp [m2v2B4Fn_2__t0_18, m2v2B4Fn_2__sz_c36, m2v2B4Fn_2__sz_c37]
def m2v2B4Fn_2__t0_19 : Array Opcode := m2v2B4Fn_2__c38 ++ m2v2B4Fn_2__c39
theorem m2v2B4Fn_2__sz_t0_19 : m2v2B4Fn_2__t0_19.size = 80 := by simp [m2v2B4Fn_2__t0_19, m2v2B4Fn_2__sz_c38, m2v2B4Fn_2__sz_c39]
def m2v2B4Fn_2__t0_20 : Array Opcode := m2v2B4Fn_2__c40 ++ m2v2B4Fn_2__c41
theorem m2v2B4Fn_2__sz_t0_20 : m2v2B4Fn_2__t0_20.size = 80 := by simp [m2v2B4Fn_2__t0_20, m2v2B4Fn_2__sz_c40, m2v2B4Fn_2__sz_c41]
def m2v2B4Fn_2__t0_21 : Array Opcode := m2v2B4Fn_2__c42 ++ m2v2B4Fn_2__c43
theorem m2v2B4Fn_2__sz_t0_21 : m2v2B4Fn_2__t0_21.size = 80 := by simp [m2v2B4Fn_2__t0_21, m2v2B4Fn_2__sz_c42, m2v2B4Fn_2__sz_c43]
def m2v2B4Fn_2__t1_0 : Array Opcode := m2v2B4Fn_2__t0_0 ++ m2v2B4Fn_2__t0_1
theorem m2v2B4Fn_2__sz_t1_0 : m2v2B4Fn_2__t1_0.size = 160 := by simp [m2v2B4Fn_2__t1_0, m2v2B4Fn_2__sz_t0_0, m2v2B4Fn_2__sz_t0_1]
def m2v2B4Fn_2__t1_1 : Array Opcode := m2v2B4Fn_2__t0_2 ++ m2v2B4Fn_2__t0_3
theorem m2v2B4Fn_2__sz_t1_1 : m2v2B4Fn_2__t1_1.size = 160 := by simp [m2v2B4Fn_2__t1_1, m2v2B4Fn_2__sz_t0_2, m2v2B4Fn_2__sz_t0_3]
def m2v2B4Fn_2__t1_2 : Array Opcode := m2v2B4Fn_2__t0_4 ++ m2v2B4Fn_2__t0_5
theorem m2v2B4Fn_2__sz_t1_2 : m2v2B4Fn_2__t1_2.size = 160 := by simp [m2v2B4Fn_2__t1_2, m2v2B4Fn_2__sz_t0_4, m2v2B4Fn_2__sz_t0_5]
def m2v2B4Fn_2__t1_3 : Array Opcode := m2v2B4Fn_2__t0_6 ++ m2v2B4Fn_2__t0_7
theorem m2v2B4Fn_2__sz_t1_3 : m2v2B4Fn_2__t1_3.size = 160 := by simp [m2v2B4Fn_2__t1_3, m2v2B4Fn_2__sz_t0_6, m2v2B4Fn_2__sz_t0_7]
def m2v2B4Fn_2__t1_4 : Array Opcode := m2v2B4Fn_2__t0_8 ++ m2v2B4Fn_2__t0_9
theorem m2v2B4Fn_2__sz_t1_4 : m2v2B4Fn_2__t1_4.size = 160 := by simp [m2v2B4Fn_2__t1_4, m2v2B4Fn_2__sz_t0_8, m2v2B4Fn_2__sz_t0_9]
def m2v2B4Fn_2__t1_5 : Array Opcode := m2v2B4Fn_2__t0_10 ++ m2v2B4Fn_2__t0_11
theorem m2v2B4Fn_2__sz_t1_5 : m2v2B4Fn_2__t1_5.size = 160 := by simp [m2v2B4Fn_2__t1_5, m2v2B4Fn_2__sz_t0_10, m2v2B4Fn_2__sz_t0_11]
def m2v2B4Fn_2__t1_6 : Array Opcode := m2v2B4Fn_2__t0_12 ++ m2v2B4Fn_2__t0_13
theorem m2v2B4Fn_2__sz_t1_6 : m2v2B4Fn_2__t1_6.size = 160 := by simp [m2v2B4Fn_2__t1_6, m2v2B4Fn_2__sz_t0_12, m2v2B4Fn_2__sz_t0_13]
def m2v2B4Fn_2__t1_7 : Array Opcode := m2v2B4Fn_2__t0_14 ++ m2v2B4Fn_2__t0_15
theorem m2v2B4Fn_2__sz_t1_7 : m2v2B4Fn_2__t1_7.size = 160 := by simp [m2v2B4Fn_2__t1_7, m2v2B4Fn_2__sz_t0_14, m2v2B4Fn_2__sz_t0_15]
def m2v2B4Fn_2__t1_8 : Array Opcode := m2v2B4Fn_2__t0_16 ++ m2v2B4Fn_2__t0_17
theorem m2v2B4Fn_2__sz_t1_8 : m2v2B4Fn_2__t1_8.size = 160 := by simp [m2v2B4Fn_2__t1_8, m2v2B4Fn_2__sz_t0_16, m2v2B4Fn_2__sz_t0_17]
def m2v2B4Fn_2__t1_9 : Array Opcode := m2v2B4Fn_2__t0_18 ++ m2v2B4Fn_2__t0_19
theorem m2v2B4Fn_2__sz_t1_9 : m2v2B4Fn_2__t1_9.size = 160 := by simp [m2v2B4Fn_2__t1_9, m2v2B4Fn_2__sz_t0_18, m2v2B4Fn_2__sz_t0_19]
def m2v2B4Fn_2__t1_10 : Array Opcode := m2v2B4Fn_2__t0_20 ++ m2v2B4Fn_2__t0_21
theorem m2v2B4Fn_2__sz_t1_10 : m2v2B4Fn_2__t1_10.size = 160 := by simp [m2v2B4Fn_2__t1_10, m2v2B4Fn_2__sz_t0_20, m2v2B4Fn_2__sz_t0_21]
def m2v2B4Fn_2__t2_0 : Array Opcode := m2v2B4Fn_2__t1_0 ++ m2v2B4Fn_2__t1_1
theorem m2v2B4Fn_2__sz_t2_0 : m2v2B4Fn_2__t2_0.size = 320 := by simp [m2v2B4Fn_2__t2_0, m2v2B4Fn_2__sz_t1_0, m2v2B4Fn_2__sz_t1_1]
def m2v2B4Fn_2__t2_1 : Array Opcode := m2v2B4Fn_2__t1_2 ++ m2v2B4Fn_2__t1_3
theorem m2v2B4Fn_2__sz_t2_1 : m2v2B4Fn_2__t2_1.size = 320 := by simp [m2v2B4Fn_2__t2_1, m2v2B4Fn_2__sz_t1_2, m2v2B4Fn_2__sz_t1_3]
def m2v2B4Fn_2__t2_2 : Array Opcode := m2v2B4Fn_2__t1_4 ++ m2v2B4Fn_2__t1_5
theorem m2v2B4Fn_2__sz_t2_2 : m2v2B4Fn_2__t2_2.size = 320 := by simp [m2v2B4Fn_2__t2_2, m2v2B4Fn_2__sz_t1_4, m2v2B4Fn_2__sz_t1_5]
def m2v2B4Fn_2__t2_3 : Array Opcode := m2v2B4Fn_2__t1_6 ++ m2v2B4Fn_2__t1_7
theorem m2v2B4Fn_2__sz_t2_3 : m2v2B4Fn_2__t2_3.size = 320 := by simp [m2v2B4Fn_2__t2_3, m2v2B4Fn_2__sz_t1_6, m2v2B4Fn_2__sz_t1_7]
def m2v2B4Fn_2__t2_4 : Array Opcode := m2v2B4Fn_2__t1_8 ++ m2v2B4Fn_2__t1_9
theorem m2v2B4Fn_2__sz_t2_4 : m2v2B4Fn_2__t2_4.size = 320 := by simp [m2v2B4Fn_2__t2_4, m2v2B4Fn_2__sz_t1_8, m2v2B4Fn_2__sz_t1_9]
def m2v2B4Fn_2__t2_5 : Array Opcode := m2v2B4Fn_2__t1_10 ++ m2v2B4Fn_2__c44
theorem m2v2B4Fn_2__sz_t2_5 : m2v2B4Fn_2__t2_5.size = 171 := by simp [m2v2B4Fn_2__t2_5, m2v2B4Fn_2__sz_t1_10, m2v2B4Fn_2__sz_c44]
def m2v2B4Fn_2__t3_0 : Array Opcode := m2v2B4Fn_2__t2_0 ++ m2v2B4Fn_2__t2_1
theorem m2v2B4Fn_2__sz_t3_0 : m2v2B4Fn_2__t3_0.size = 640 := by simp [m2v2B4Fn_2__t3_0, m2v2B4Fn_2__sz_t2_0, m2v2B4Fn_2__sz_t2_1]
def m2v2B4Fn_2__t3_1 : Array Opcode := m2v2B4Fn_2__t2_2 ++ m2v2B4Fn_2__t2_3
theorem m2v2B4Fn_2__sz_t3_1 : m2v2B4Fn_2__t3_1.size = 640 := by simp [m2v2B4Fn_2__t3_1, m2v2B4Fn_2__sz_t2_2, m2v2B4Fn_2__sz_t2_3]
def m2v2B4Fn_2__t3_2 : Array Opcode := m2v2B4Fn_2__t2_4 ++ m2v2B4Fn_2__t2_5
theorem m2v2B4Fn_2__sz_t3_2 : m2v2B4Fn_2__t3_2.size = 491 := by simp [m2v2B4Fn_2__t3_2, m2v2B4Fn_2__sz_t2_4, m2v2B4Fn_2__sz_t2_5]
def m2v2B4Fn_2__t4_0 : Array Opcode := m2v2B4Fn_2__t3_0 ++ m2v2B4Fn_2__t3_1
theorem m2v2B4Fn_2__sz_t4_0 : m2v2B4Fn_2__t4_0.size = 1280 := by simp [m2v2B4Fn_2__t4_0, m2v2B4Fn_2__sz_t3_0, m2v2B4Fn_2__sz_t3_1]
def m2v2B4FnOps_2 : Array Opcode := m2v2B4Fn_2__t4_0 ++ m2v2B4Fn_2__t3_2
theorem m2v2B4FnOps_2_size : m2v2B4FnOps_2.size = 1771 := by simp [m2v2B4FnOps_2, m2v2B4Fn_2__sz_t4_0, m2v2B4Fn_2__sz_t3_2]
private theorem m2v2B4Fn_2__toList_eq : m2v2B4FnOps_2.toList = (m2v2B4Fn_2__c0.toList ++ m2v2B4Fn_2__c1.toList ++ m2v2B4Fn_2__c2.toList ++ m2v2B4Fn_2__c3.toList ++ m2v2B4Fn_2__c4.toList ++ m2v2B4Fn_2__c5.toList ++ m2v2B4Fn_2__c6.toList ++ m2v2B4Fn_2__c7.toList ++ m2v2B4Fn_2__c8.toList ++ m2v2B4Fn_2__c9.toList ++ m2v2B4Fn_2__c10.toList ++ m2v2B4Fn_2__c11.toList ++ m2v2B4Fn_2__c12.toList ++ m2v2B4Fn_2__c13.toList ++ m2v2B4Fn_2__c14.toList ++ m2v2B4Fn_2__c15.toList ++ m2v2B4Fn_2__c16.toList ++ m2v2B4Fn_2__c17.toList ++ m2v2B4Fn_2__c18.toList ++ m2v2B4Fn_2__c19.toList ++ m2v2B4Fn_2__c20.toList ++ m2v2B4Fn_2__c21.toList ++ m2v2B4Fn_2__c22.toList ++ m2v2B4Fn_2__c23.toList ++ m2v2B4Fn_2__c24.toList ++ m2v2B4Fn_2__c25.toList ++ m2v2B4Fn_2__c26.toList ++ m2v2B4Fn_2__c27.toList ++ m2v2B4Fn_2__c28.toList ++ m2v2B4Fn_2__c29.toList ++ m2v2B4Fn_2__c30.toList ++ m2v2B4Fn_2__c31.toList ++ m2v2B4Fn_2__c32.toList ++ m2v2B4Fn_2__c33.toList ++ m2v2B4Fn_2__c34.toList ++ m2v2B4Fn_2__c35.toList ++ m2v2B4Fn_2__c36.toList ++ m2v2B4Fn_2__c37.toList ++ m2v2B4Fn_2__c38.toList ++ m2v2B4Fn_2__c39.toList ++ m2v2B4Fn_2__c40.toList ++ m2v2B4Fn_2__c41.toList ++ m2v2B4Fn_2__c42.toList ++ m2v2B4Fn_2__c43.toList ++ m2v2B4Fn_2__c44.toList) := by
  simp only [m2v2B4FnOps_2, m2v2B4Fn_2__t4_0, m2v2B4Fn_2__t3_2, m2v2B4Fn_2__t3_1, m2v2B4Fn_2__t3_0, m2v2B4Fn_2__t2_5, m2v2B4Fn_2__t2_4, m2v2B4Fn_2__t2_3, m2v2B4Fn_2__t2_2, m2v2B4Fn_2__t2_1, m2v2B4Fn_2__t2_0, m2v2B4Fn_2__t1_10, m2v2B4Fn_2__t1_9, m2v2B4Fn_2__t1_8, m2v2B4Fn_2__t1_7, m2v2B4Fn_2__t1_6, m2v2B4Fn_2__t1_5, m2v2B4Fn_2__t1_4, m2v2B4Fn_2__t1_3, m2v2B4Fn_2__t1_2, m2v2B4Fn_2__t1_1, m2v2B4Fn_2__t1_0, m2v2B4Fn_2__t0_21, m2v2B4Fn_2__t0_20, m2v2B4Fn_2__t0_19, m2v2B4Fn_2__t0_18, m2v2B4Fn_2__t0_17, m2v2B4Fn_2__t0_16, m2v2B4Fn_2__t0_15, m2v2B4Fn_2__t0_14, m2v2B4Fn_2__t0_13, m2v2B4Fn_2__t0_12, m2v2B4Fn_2__t0_11, m2v2B4Fn_2__t0_10, m2v2B4Fn_2__t0_9, m2v2B4Fn_2__t0_8, m2v2B4Fn_2__t0_7, m2v2B4Fn_2__t0_6, m2v2B4Fn_2__t0_5, m2v2B4Fn_2__t0_4, m2v2B4Fn_2__t0_3, m2v2B4Fn_2__t0_2, m2v2B4Fn_2__t0_1, m2v2B4Fn_2__t0_0, Array.toList_append, List.append_assoc]
private def m2v2B4Fn_2BEqRem_0 : List UInt8 := []
private def m2v2B4Fn_2BEqRem_1 : List UInt8 := [0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x78, 0x78, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff]
private def m2v2B4Fn_2BEqRem_2 : List UInt8 := []
private def m2v2B4Fn_2BEqRem_3 : List UInt8 := [0x02, 0xda, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0xdb, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0xdc, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0xdd, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0xde, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0xdf, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0xe0, 0x00, 0x79]
private def m2v2B4Fn_2BEqRem_4 : List UInt8 := [0x01, 0x1b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x01, 0x1a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x01, 0x19, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x01, 0x18, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x01, 0x17, 0x79]
private def m2v2B4Fn_2BEqRem_5 : List UInt8 := [0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x51, 0x8a, 0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x21, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x01, 0x20, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x01, 0x1f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x01, 0x1e]
private def m2v2B4Fn_2BEqRem_6 : List UInt8 := [0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93]
private def m2v2B4Fn_2BEqLG_0 : List (List UInt8) := [m2v2B4FnBody_2_k0.toList, m2v2B4FnBody_2_k1.toList, m2v2B4FnBody_2_k2.toList, m2v2B4FnBody_2_k3.toList, m2v2B4FnBody_2_k4.toList, m2v2B4FnBody_2_k5.toList, m2v2B4FnBody_2_k6.toList]
private def m2v2B4Fn_2BEqRG_0 : List (List UInt8) := [m2v2B4Fn_2__b0, m2v2B4Fn_2__b1, m2v2B4Fn_2__b2, m2v2B4Fn_2__b3]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_0 : m2v2B4Fn_2BEqRem_0 ++ m2v2B4Fn_2BEqLG_0.flatten = m2v2B4Fn_2BEqRG_0.flatten ++ m2v2B4Fn_2BEqRem_1 := by
  have h := p3EqChunkStreams_sound 548 m2v2B4Fn_2BEqRem_0 m2v2B4Fn_2BEqLG_0 [] (m2v2B4Fn_2BEqRG_0 ++ [m2v2B4Fn_2BEqRem_1]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_2BEqLG_1 : List (List UInt8) := [m2v2B4FnBody_2_k7.toList, m2v2B4FnBody_2_k8.toList, m2v2B4FnBody_2_k9.toList, m2v2B4FnBody_2_k10.toList, m2v2B4FnBody_2_k11.toList, m2v2B4FnBody_2_k12.toList]
private def m2v2B4Fn_2BEqRG_1 : List (List UInt8) := [m2v2B4Fn_2__b4, m2v2B4Fn_2__b5, m2v2B4Fn_2__b6, m2v2B4Fn_2__b7, m2v2B4Fn_2__b8, m2v2B4Fn_2__b9, m2v2B4Fn_2__b10]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_1 : m2v2B4Fn_2BEqRem_1 ++ m2v2B4Fn_2BEqLG_1.flatten = m2v2B4Fn_2BEqRG_1.flatten ++ m2v2B4Fn_2BEqRem_2 := by
  have h := p3EqChunkStreams_sound 538 m2v2B4Fn_2BEqRem_1 m2v2B4Fn_2BEqLG_1 [] (m2v2B4Fn_2BEqRG_1 ++ [m2v2B4Fn_2BEqRem_2]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_2BEqLG_2 : List (List UInt8) := [m2v2B4FnBody_2_k13.toList, m2v2B4FnBody_2_k14.toList, m2v2B4FnBody_2_k15.toList, m2v2B4FnBody_2_k16.toList, m2v2B4FnBody_2_k17.toList, m2v2B4FnBody_2_k18.toList, m2v2B4FnBody_2_k19.toList]
private def m2v2B4Fn_2BEqRG_2 : List (List UInt8) := [m2v2B4Fn_2__b11, m2v2B4Fn_2__b12, m2v2B4Fn_2__b13, m2v2B4Fn_2__b14, m2v2B4Fn_2__b15, m2v2B4Fn_2__b16, m2v2B4Fn_2__b17]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_2 : m2v2B4Fn_2BEqRem_2 ++ m2v2B4Fn_2BEqLG_2.flatten = m2v2B4Fn_2BEqRG_2.flatten ++ m2v2B4Fn_2BEqRem_3 := by
  have h := p3EqChunkStreams_sound 548 m2v2B4Fn_2BEqRem_2 m2v2B4Fn_2BEqLG_2 [] (m2v2B4Fn_2BEqRG_2 ++ [m2v2B4Fn_2BEqRem_3]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_2BEqLG_3 : List (List UInt8) := [m2v2B4FnBody_2_k20.toList, m2v2B4FnBody_2_k21.toList, m2v2B4FnBody_2_k22.toList, m2v2B4FnBody_2_k23.toList, m2v2B4FnBody_2_k24.toList, m2v2B4FnBody_2_k25.toList]
private def m2v2B4Fn_2BEqRG_3 : List (List UInt8) := [m2v2B4Fn_2__b18, m2v2B4Fn_2__b19, m2v2B4Fn_2__b20, m2v2B4Fn_2__b21, m2v2B4Fn_2__b22, m2v2B4Fn_2__b23, m2v2B4Fn_2__b24]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_3 : m2v2B4Fn_2BEqRem_3 ++ m2v2B4Fn_2BEqLG_3.flatten = m2v2B4Fn_2BEqRG_3.flatten ++ m2v2B4Fn_2BEqRem_4 := by
  have h := p3EqChunkStreams_sound 536 m2v2B4Fn_2BEqRem_3 m2v2B4Fn_2BEqLG_3 [] (m2v2B4Fn_2BEqRG_3 ++ [m2v2B4Fn_2BEqRem_4]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_2BEqLG_4 : List (List UInt8) := [m2v2B4FnBody_2_k26.toList, m2v2B4FnBody_2_k27.toList, m2v2B4FnBody_2_k28.toList, m2v2B4FnBody_2_k29.toList, m2v2B4FnBody_2_k30.toList, m2v2B4FnBody_2_k31.toList, m2v2B4FnBody_2_k32.toList]
private def m2v2B4Fn_2BEqRG_4 : List (List UInt8) := [m2v2B4Fn_2__b25, m2v2B4Fn_2__b26, m2v2B4Fn_2__b27, m2v2B4Fn_2__b28, m2v2B4Fn_2__b29, m2v2B4Fn_2__b30, m2v2B4Fn_2__b31, m2v2B4Fn_2__b32]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_4 : m2v2B4Fn_2BEqRem_4 ++ m2v2B4Fn_2BEqLG_4.flatten = m2v2B4Fn_2BEqRG_4.flatten ++ m2v2B4Fn_2BEqRem_5 := by
  have h := p3EqChunkStreams_sound 587 m2v2B4Fn_2BEqRem_4 m2v2B4Fn_2BEqLG_4 [] (m2v2B4Fn_2BEqRG_4 ++ [m2v2B4Fn_2BEqRem_5]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_2BEqLG_5 : List (List UInt8) := [m2v2B4FnBody_2_k33.toList, m2v2B4FnBody_2_k34.toList, m2v2B4FnBody_2_k35.toList, m2v2B4FnBody_2_k36.toList, m2v2B4FnBody_2_k37.toList, m2v2B4FnBody_2_k38.toList]
private def m2v2B4Fn_2BEqRG_5 : List (List UInt8) := [m2v2B4Fn_2__b33, m2v2B4Fn_2__b34, m2v2B4Fn_2__b35, m2v2B4Fn_2__b36, m2v2B4Fn_2__b37, m2v2B4Fn_2__b38, m2v2B4Fn_2__b39, m2v2B4Fn_2__b40]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_5 : m2v2B4Fn_2BEqRem_5 ++ m2v2B4Fn_2BEqLG_5.flatten = m2v2B4Fn_2BEqRG_5.flatten ++ m2v2B4Fn_2BEqRem_6 := by
  have h := p3EqChunkStreams_sound 546 m2v2B4Fn_2BEqRem_5 m2v2B4Fn_2BEqLG_5 [] (m2v2B4Fn_2BEqRG_5 ++ [m2v2B4Fn_2BEqRem_6]) (by decide)
  simpa [List.flatten_append] using h
private def m2v2B4Fn_2BEqLG_6 : List (List UInt8) := [m2v2B4FnBody_2_k39.toList, m2v2B4FnBody_2_k40.toList, m2v2B4FnBody_2_k41.toList]
private def m2v2B4Fn_2BEqRG_6 : List (List UInt8) := [m2v2B4Fn_2__b41, m2v2B4Fn_2__b42, m2v2B4Fn_2__b43, m2v2B4Fn_2__b44]
set_option maxRecDepth 60000 in
private theorem m2v2B4Fn_2BEqGM_6 : m2v2B4Fn_2BEqRem_6 ++ m2v2B4Fn_2BEqLG_6.flatten = m2v2B4Fn_2BEqRG_6.flatten := by
  have h := p3EqChunkStreams_sound 290 m2v2B4Fn_2BEqRem_6 m2v2B4Fn_2BEqLG_6 [] m2v2B4Fn_2BEqRG_6 (by decide)
  simpa [List.flatten_append] using h
private theorem m2v2B4Fn_2__be_match : (m2v2B4Fn_2BEqLG_0 ++ m2v2B4Fn_2BEqLG_1 ++ m2v2B4Fn_2BEqLG_2 ++ m2v2B4Fn_2BEqLG_3 ++ m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6).flatten = (m2v2B4Fn_2BEqRG_0 ++ m2v2B4Fn_2BEqRG_1 ++ m2v2B4Fn_2BEqRG_2 ++ m2v2B4Fn_2BEqRG_3 ++ m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6).flatten := by
  have h0 : m2v2B4Fn_2BEqRem_0 ++ (m2v2B4Fn_2BEqLG_0 ++ m2v2B4Fn_2BEqLG_1 ++ m2v2B4Fn_2BEqLG_2 ++ m2v2B4Fn_2BEqLG_3 ++ m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6).flatten = (m2v2B4Fn_2BEqRG_0 ++ m2v2B4Fn_2BEqRG_1 ++ m2v2B4Fn_2BEqRG_2 ++ m2v2B4Fn_2BEqRG_3 ++ m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6).flatten := by
    have h_5 := p3_stream_step_eq m2v2B4Fn_2BEqRem_5 m2v2B4Fn_2BEqRem_6 m2v2B4Fn_2BEqLG_5 (m2v2B4Fn_2BEqLG_6) m2v2B4Fn_2BEqRG_5 (m2v2B4Fn_2BEqRG_6) m2v2B4Fn_2BEqGM_5 m2v2B4Fn_2BEqGM_6
    have h_4 := p3_stream_step_eq m2v2B4Fn_2BEqRem_4 m2v2B4Fn_2BEqRem_5 m2v2B4Fn_2BEqLG_4 (m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6) m2v2B4Fn_2BEqRG_4 (m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6) m2v2B4Fn_2BEqGM_4 h_5
    have h_3 := p3_stream_step_eq m2v2B4Fn_2BEqRem_3 m2v2B4Fn_2BEqRem_4 m2v2B4Fn_2BEqLG_3 (m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6) m2v2B4Fn_2BEqRG_3 (m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6) m2v2B4Fn_2BEqGM_3 h_4
    have h_2 := p3_stream_step_eq m2v2B4Fn_2BEqRem_2 m2v2B4Fn_2BEqRem_3 m2v2B4Fn_2BEqLG_2 (m2v2B4Fn_2BEqLG_3 ++ m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6) m2v2B4Fn_2BEqRG_2 (m2v2B4Fn_2BEqRG_3 ++ m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6) m2v2B4Fn_2BEqGM_2 h_3
    have h_1 := p3_stream_step_eq m2v2B4Fn_2BEqRem_1 m2v2B4Fn_2BEqRem_2 m2v2B4Fn_2BEqLG_1 (m2v2B4Fn_2BEqLG_2 ++ m2v2B4Fn_2BEqLG_3 ++ m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6) m2v2B4Fn_2BEqRG_1 (m2v2B4Fn_2BEqRG_2 ++ m2v2B4Fn_2BEqRG_3 ++ m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6) m2v2B4Fn_2BEqGM_1 h_2
    have h_0 := p3_stream_step_eq m2v2B4Fn_2BEqRem_0 m2v2B4Fn_2BEqRem_1 m2v2B4Fn_2BEqLG_0 (m2v2B4Fn_2BEqLG_1 ++ m2v2B4Fn_2BEqLG_2 ++ m2v2B4Fn_2BEqLG_3 ++ m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6) m2v2B4Fn_2BEqRG_0 (m2v2B4Fn_2BEqRG_1 ++ m2v2B4Fn_2BEqRG_2 ++ m2v2B4Fn_2BEqRG_3 ++ m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6) m2v2B4Fn_2BEqGM_0 h_1
    simpa only [List.append_assoc] using h_0
  simpa [m2v2B4Fn_2BEqRem_0] using h0
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__l_eq : [m2v2B4FnBody_2_k0.toList, m2v2B4FnBody_2_k1.toList, m2v2B4FnBody_2_k2.toList, m2v2B4FnBody_2_k3.toList, m2v2B4FnBody_2_k4.toList, m2v2B4FnBody_2_k5.toList, m2v2B4FnBody_2_k6.toList, m2v2B4FnBody_2_k7.toList, m2v2B4FnBody_2_k8.toList, m2v2B4FnBody_2_k9.toList, m2v2B4FnBody_2_k10.toList, m2v2B4FnBody_2_k11.toList, m2v2B4FnBody_2_k12.toList, m2v2B4FnBody_2_k13.toList, m2v2B4FnBody_2_k14.toList, m2v2B4FnBody_2_k15.toList, m2v2B4FnBody_2_k16.toList, m2v2B4FnBody_2_k17.toList, m2v2B4FnBody_2_k18.toList, m2v2B4FnBody_2_k19.toList, m2v2B4FnBody_2_k20.toList, m2v2B4FnBody_2_k21.toList, m2v2B4FnBody_2_k22.toList, m2v2B4FnBody_2_k23.toList, m2v2B4FnBody_2_k24.toList, m2v2B4FnBody_2_k25.toList, m2v2B4FnBody_2_k26.toList, m2v2B4FnBody_2_k27.toList, m2v2B4FnBody_2_k28.toList, m2v2B4FnBody_2_k29.toList, m2v2B4FnBody_2_k30.toList, m2v2B4FnBody_2_k31.toList, m2v2B4FnBody_2_k32.toList, m2v2B4FnBody_2_k33.toList, m2v2B4FnBody_2_k34.toList, m2v2B4FnBody_2_k35.toList, m2v2B4FnBody_2_k36.toList, m2v2B4FnBody_2_k37.toList, m2v2B4FnBody_2_k38.toList, m2v2B4FnBody_2_k39.toList, m2v2B4FnBody_2_k40.toList, m2v2B4FnBody_2_k41.toList] = (m2v2B4Fn_2BEqLG_0 ++ m2v2B4Fn_2BEqLG_1 ++ m2v2B4Fn_2BEqLG_2 ++ m2v2B4Fn_2BEqLG_3 ++ m2v2B4Fn_2BEqLG_4 ++ m2v2B4Fn_2BEqLG_5 ++ m2v2B4Fn_2BEqLG_6) := rfl
set_option maxRecDepth 40000 in
private theorem m2v2B4Fn_2__r_eq : [m2v2B4Fn_2__b0, m2v2B4Fn_2__b1, m2v2B4Fn_2__b2, m2v2B4Fn_2__b3, m2v2B4Fn_2__b4, m2v2B4Fn_2__b5, m2v2B4Fn_2__b6, m2v2B4Fn_2__b7, m2v2B4Fn_2__b8, m2v2B4Fn_2__b9, m2v2B4Fn_2__b10, m2v2B4Fn_2__b11, m2v2B4Fn_2__b12, m2v2B4Fn_2__b13, m2v2B4Fn_2__b14, m2v2B4Fn_2__b15, m2v2B4Fn_2__b16, m2v2B4Fn_2__b17, m2v2B4Fn_2__b18, m2v2B4Fn_2__b19, m2v2B4Fn_2__b20, m2v2B4Fn_2__b21, m2v2B4Fn_2__b22, m2v2B4Fn_2__b23, m2v2B4Fn_2__b24, m2v2B4Fn_2__b25, m2v2B4Fn_2__b26, m2v2B4Fn_2__b27, m2v2B4Fn_2__b28, m2v2B4Fn_2__b29, m2v2B4Fn_2__b30, m2v2B4Fn_2__b31, m2v2B4Fn_2__b32, m2v2B4Fn_2__b33, m2v2B4Fn_2__b34, m2v2B4Fn_2__b35, m2v2B4Fn_2__b36, m2v2B4Fn_2__b37, m2v2B4Fn_2__b38, m2v2B4Fn_2__b39, m2v2B4Fn_2__b40, m2v2B4Fn_2__b41, m2v2B4Fn_2__b42, m2v2B4Fn_2__b43, m2v2B4Fn_2__b44] = (m2v2B4Fn_2BEqRG_0 ++ m2v2B4Fn_2BEqRG_1 ++ m2v2B4Fn_2BEqRG_2 ++ m2v2B4Fn_2BEqRG_3 ++ m2v2B4Fn_2BEqRG_4 ++ m2v2B4Fn_2BEqRG_5 ++ m2v2B4Fn_2BEqRG_6) := rfl
private theorem m2v2B4Fn_2__body_eq : m2v2B4FnBody_2.data.toList = [m2v2B4Fn_2__b0, m2v2B4Fn_2__b1, m2v2B4Fn_2__b2, m2v2B4Fn_2__b3, m2v2B4Fn_2__b4, m2v2B4Fn_2__b5, m2v2B4Fn_2__b6, m2v2B4Fn_2__b7, m2v2B4Fn_2__b8, m2v2B4Fn_2__b9, m2v2B4Fn_2__b10, m2v2B4Fn_2__b11, m2v2B4Fn_2__b12, m2v2B4Fn_2__b13, m2v2B4Fn_2__b14, m2v2B4Fn_2__b15, m2v2B4Fn_2__b16, m2v2B4Fn_2__b17, m2v2B4Fn_2__b18, m2v2B4Fn_2__b19, m2v2B4Fn_2__b20, m2v2B4Fn_2__b21, m2v2B4Fn_2__b22, m2v2B4Fn_2__b23, m2v2B4Fn_2__b24, m2v2B4Fn_2__b25, m2v2B4Fn_2__b26, m2v2B4Fn_2__b27, m2v2B4Fn_2__b28, m2v2B4Fn_2__b29, m2v2B4Fn_2__b30, m2v2B4Fn_2__b31, m2v2B4Fn_2__b32, m2v2B4Fn_2__b33, m2v2B4Fn_2__b34, m2v2B4Fn_2__b35, m2v2B4Fn_2__b36, m2v2B4Fn_2__b37, m2v2B4Fn_2__b38, m2v2B4Fn_2__b39, m2v2B4Fn_2__b40, m2v2B4Fn_2__b41, m2v2B4Fn_2__b42, m2v2B4Fn_2__b43, m2v2B4Fn_2__b44].flatten := by
  rw [m2v2B4FnBody_2_toList_eq, m2v2B4Fn_2__l_eq, m2v2B4Fn_2__r_eq]; exact m2v2B4Fn_2__be_match
private theorem m2v2B4Fn_2__val_all : m2v2B4FnOps_2.toList.all validOpEncoding = true := by
  have hv0 : (m2v2B4Fn_2__c0.toList ++ m2v2B4Fn_2__c1.toList ++ m2v2B4Fn_2__c2.toList ++ m2v2B4Fn_2__c3.toList ++ m2v2B4Fn_2__c4.toList ++ m2v2B4Fn_2__c5.toList ++ m2v2B4Fn_2__c6.toList ++ m2v2B4Fn_2__c7.toList ++ m2v2B4Fn_2__c8.toList ++ m2v2B4Fn_2__c9.toList ++ m2v2B4Fn_2__c10.toList ++ m2v2B4Fn_2__c11.toList ++ m2v2B4Fn_2__c12.toList ++ m2v2B4Fn_2__c13.toList ++ m2v2B4Fn_2__c14.toList ++ m2v2B4Fn_2__c15.toList ++ m2v2B4Fn_2__c16.toList ++ m2v2B4Fn_2__c17.toList ++ m2v2B4Fn_2__c18.toList ++ m2v2B4Fn_2__c19.toList ++ m2v2B4Fn_2__c20.toList ++ m2v2B4Fn_2__c21.toList ++ m2v2B4Fn_2__c22.toList ++ m2v2B4Fn_2__c23.toList ++ m2v2B4Fn_2__c24.toList ++ m2v2B4Fn_2__c25.toList ++ m2v2B4Fn_2__c26.toList ++ m2v2B4Fn_2__c27.toList ++ m2v2B4Fn_2__c28.toList ++ m2v2B4Fn_2__c29.toList ++ m2v2B4Fn_2__c30.toList ++ m2v2B4Fn_2__c31.toList ++ m2v2B4Fn_2__c32.toList ++ m2v2B4Fn_2__c33.toList ++ m2v2B4Fn_2__c34.toList ++ m2v2B4Fn_2__c35.toList ++ m2v2B4Fn_2__c36.toList ++ m2v2B4Fn_2__c37.toList ++ m2v2B4Fn_2__c38.toList ++ m2v2B4Fn_2__c39.toList ++ m2v2B4Fn_2__c40.toList ++ m2v2B4Fn_2__c41.toList ++ m2v2B4Fn_2__c42.toList ++ m2v2B4Fn_2__c43.toList ++ m2v2B4Fn_2__c44.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c0, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c1, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c2, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c3, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c4, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c5, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c6, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c7, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c8, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c9, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c10, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c11, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c12, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c13, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c14, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c15, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c16, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c17, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c18, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c19, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c20, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c21, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c22, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c23, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c24, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c25, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c26, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c27, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c28, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c29, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c30, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c31, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c32, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c33, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c34, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c35, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c36, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c37, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c38, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c39, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c40, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c41, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c42, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c43, m2v2_toList_all_of_array_all m2v2B4Fn_2__val_c44, Bool.and_self]
  rw [m2v2B4Fn_2__toList_eq]; simpa only [List.append_assoc] using hv0
private theorem m2v2B4Fn_2__enc_all : (m2v2B4FnOps_2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten = [m2v2B4Fn_2__b0, m2v2B4Fn_2__b1, m2v2B4Fn_2__b2, m2v2B4Fn_2__b3, m2v2B4Fn_2__b4, m2v2B4Fn_2__b5, m2v2B4Fn_2__b6, m2v2B4Fn_2__b7, m2v2B4Fn_2__b8, m2v2B4Fn_2__b9, m2v2B4Fn_2__b10, m2v2B4Fn_2__b11, m2v2B4Fn_2__b12, m2v2B4Fn_2__b13, m2v2B4Fn_2__b14, m2v2B4Fn_2__b15, m2v2B4Fn_2__b16, m2v2B4Fn_2__b17, m2v2B4Fn_2__b18, m2v2B4Fn_2__b19, m2v2B4Fn_2__b20, m2v2B4Fn_2__b21, m2v2B4Fn_2__b22, m2v2B4Fn_2__b23, m2v2B4Fn_2__b24, m2v2B4Fn_2__b25, m2v2B4Fn_2__b26, m2v2B4Fn_2__b27, m2v2B4Fn_2__b28, m2v2B4Fn_2__b29, m2v2B4Fn_2__b30, m2v2B4Fn_2__b31, m2v2B4Fn_2__b32, m2v2B4Fn_2__b33, m2v2B4Fn_2__b34, m2v2B4Fn_2__b35, m2v2B4Fn_2__b36, m2v2B4Fn_2__b37, m2v2B4Fn_2__b38, m2v2B4Fn_2__b39, m2v2B4Fn_2__b40, m2v2B4Fn_2__b41, m2v2B4Fn_2__b42, m2v2B4Fn_2__b43, m2v2B4Fn_2__b44].flatten := by
  have he0 : ((m2v2B4Fn_2__c0.toList ++ m2v2B4Fn_2__c1.toList ++ m2v2B4Fn_2__c2.toList ++ m2v2B4Fn_2__c3.toList ++ m2v2B4Fn_2__c4.toList ++ m2v2B4Fn_2__c5.toList ++ m2v2B4Fn_2__c6.toList ++ m2v2B4Fn_2__c7.toList ++ m2v2B4Fn_2__c8.toList ++ m2v2B4Fn_2__c9.toList ++ m2v2B4Fn_2__c10.toList ++ m2v2B4Fn_2__c11.toList ++ m2v2B4Fn_2__c12.toList ++ m2v2B4Fn_2__c13.toList ++ m2v2B4Fn_2__c14.toList ++ m2v2B4Fn_2__c15.toList ++ m2v2B4Fn_2__c16.toList ++ m2v2B4Fn_2__c17.toList ++ m2v2B4Fn_2__c18.toList ++ m2v2B4Fn_2__c19.toList ++ m2v2B4Fn_2__c20.toList ++ m2v2B4Fn_2__c21.toList ++ m2v2B4Fn_2__c22.toList ++ m2v2B4Fn_2__c23.toList ++ m2v2B4Fn_2__c24.toList ++ m2v2B4Fn_2__c25.toList ++ m2v2B4Fn_2__c26.toList ++ m2v2B4Fn_2__c27.toList ++ m2v2B4Fn_2__c28.toList ++ m2v2B4Fn_2__c29.toList ++ m2v2B4Fn_2__c30.toList ++ m2v2B4Fn_2__c31.toList ++ m2v2B4Fn_2__c32.toList ++ m2v2B4Fn_2__c33.toList ++ m2v2B4Fn_2__c34.toList ++ m2v2B4Fn_2__c35.toList ++ m2v2B4Fn_2__c36.toList ++ m2v2B4Fn_2__c37.toList ++ m2v2B4Fn_2__c38.toList ++ m2v2B4Fn_2__c39.toList ++ m2v2B4Fn_2__c40.toList ++ m2v2B4Fn_2__c41.toList ++ m2v2B4Fn_2__c42.toList ++ m2v2B4Fn_2__c43.toList ++ m2v2B4Fn_2__c44.toList).map (fun o => (encodeOpcode o).data.toList)).flatten = (m2v2B4Fn_2__b0 ++ m2v2B4Fn_2__b1 ++ m2v2B4Fn_2__b2 ++ m2v2B4Fn_2__b3 ++ m2v2B4Fn_2__b4 ++ m2v2B4Fn_2__b5 ++ m2v2B4Fn_2__b6 ++ m2v2B4Fn_2__b7 ++ m2v2B4Fn_2__b8 ++ m2v2B4Fn_2__b9 ++ m2v2B4Fn_2__b10 ++ m2v2B4Fn_2__b11 ++ m2v2B4Fn_2__b12 ++ m2v2B4Fn_2__b13 ++ m2v2B4Fn_2__b14 ++ m2v2B4Fn_2__b15 ++ m2v2B4Fn_2__b16 ++ m2v2B4Fn_2__b17 ++ m2v2B4Fn_2__b18 ++ m2v2B4Fn_2__b19 ++ m2v2B4Fn_2__b20 ++ m2v2B4Fn_2__b21 ++ m2v2B4Fn_2__b22 ++ m2v2B4Fn_2__b23 ++ m2v2B4Fn_2__b24 ++ m2v2B4Fn_2__b25 ++ m2v2B4Fn_2__b26 ++ m2v2B4Fn_2__b27 ++ m2v2B4Fn_2__b28 ++ m2v2B4Fn_2__b29 ++ m2v2B4Fn_2__b30 ++ m2v2B4Fn_2__b31 ++ m2v2B4Fn_2__b32 ++ m2v2B4Fn_2__b33 ++ m2v2B4Fn_2__b34 ++ m2v2B4Fn_2__b35 ++ m2v2B4Fn_2__b36 ++ m2v2B4Fn_2__b37 ++ m2v2B4Fn_2__b38 ++ m2v2B4Fn_2__b39 ++ m2v2B4Fn_2__b40 ++ m2v2B4Fn_2__b41 ++ m2v2B4Fn_2__b42 ++ m2v2B4Fn_2__b43 ++ m2v2B4Fn_2__b44) := by
    simp only [List.map_append, List.flatten_append, m2v2B4Fn_2__enc_c0, m2v2B4Fn_2__enc_c1, m2v2B4Fn_2__enc_c2, m2v2B4Fn_2__enc_c3, m2v2B4Fn_2__enc_c4, m2v2B4Fn_2__enc_c5, m2v2B4Fn_2__enc_c6, m2v2B4Fn_2__enc_c7, m2v2B4Fn_2__enc_c8, m2v2B4Fn_2__enc_c9, m2v2B4Fn_2__enc_c10, m2v2B4Fn_2__enc_c11, m2v2B4Fn_2__enc_c12, m2v2B4Fn_2__enc_c13, m2v2B4Fn_2__enc_c14, m2v2B4Fn_2__enc_c15, m2v2B4Fn_2__enc_c16, m2v2B4Fn_2__enc_c17, m2v2B4Fn_2__enc_c18, m2v2B4Fn_2__enc_c19, m2v2B4Fn_2__enc_c20, m2v2B4Fn_2__enc_c21, m2v2B4Fn_2__enc_c22, m2v2B4Fn_2__enc_c23, m2v2B4Fn_2__enc_c24, m2v2B4Fn_2__enc_c25, m2v2B4Fn_2__enc_c26, m2v2B4Fn_2__enc_c27, m2v2B4Fn_2__enc_c28, m2v2B4Fn_2__enc_c29, m2v2B4Fn_2__enc_c30, m2v2B4Fn_2__enc_c31, m2v2B4Fn_2__enc_c32, m2v2B4Fn_2__enc_c33, m2v2B4Fn_2__enc_c34, m2v2B4Fn_2__enc_c35, m2v2B4Fn_2__enc_c36, m2v2B4Fn_2__enc_c37, m2v2B4Fn_2__enc_c38, m2v2B4Fn_2__enc_c39, m2v2B4Fn_2__enc_c40, m2v2B4Fn_2__enc_c41, m2v2B4Fn_2__enc_c42, m2v2B4Fn_2__enc_c43, m2v2B4Fn_2__enc_c44]
  rw [m2v2B4Fn_2__toList_eq]; simpa only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using he0
theorem decode_m2v2B4FnBody_2 : decodeBytecode m2v2B4FnBody_2 = some m2v2B4FnOps_2 := by
  have hval : m2v2B4FnOps_2.all validOpEncoding = true := m2v2_array_all_of_toList_all m2v2B4Fn_2__val_all
  have henc : m2v2B4FnBody_2.data.toList = (m2v2B4FnOps_2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [m2v2B4Fn_2__body_eq, m2v2B4Fn_2__enc_all]
  exact decode_of_list_eq m2v2B4FnBody_2 m2v2B4FnOps_2 henc hval
end CashVM.WhirM2Blake3V2Decode
