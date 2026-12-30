import CashVM.HoareStep
import CashVM.WhirD13Cert
import CashVM.Plonky3D28Bytes

/-!
# CashVM.Plonky3D28Decode

Pure-kernel `decodeBytecode` proofs for ALL **102 / 102** `OP_DEFINE` functions
(`p3FnBody_0 .. p3FnBody_101`) of shipped `d28-p2-1tx-cap5/code/blob1.hex` —
**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.Plonky3D28Decode

set_option maxRecDepth 20000

open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes

private theorem decode_direct_small (body : ByteArray) (ops : Array Opcode)
    (h1 : body.data.toList = (ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (h2 : ops.toList.all validOpEncoding = true) :
    decodeBytecode body = some ops :=
  decode_of_list_eq body ops h1 (array_all_of_list_all h2)

def p3Fn0_c0 : Array Opcode := #[.opDepth, .opSmallInt 2, .opNumEqualVerify, .opDup, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSmallInt 5, .opRoll, .opDrop, .opSmallInt 8, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x1f]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x1e]), .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opRoll]
private def p3Fn0_b0 : List UInt8 := [0x74, 0x52, 0x9d, 0x76, 0x82, 0x77, 0x01, 0x18, 0x9d, 0x01, 0x42, 0x8a, 0x55, 0x7a, 0x75, 0x58, 0x7a, 0x57, 0x7a, 0x54, 0x7a, 0x57, 0x7a, 0x55, 0x7a, 0x58, 0x01, 0x31, 0x8a, 0x01, 0x21, 0x7a, 0x75, 0x01, 0x20, 0x7a, 0x75, 0x01, 0x1f, 0x7a, 0x75, 0x01, 0x1e, 0x01, 0x3a, 0x8a, 0x01, 0x14, 0x7a]
theorem p3Fn0_sz_c0 : p3Fn0_c0.size = 40 := rfl
private theorem p3Fn0_enc_c0 : p3Fn0_b0 = (p3Fn0_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c0 : p3Fn0_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c1 : Array Opcode := #[.opDrop, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke, .opSmallInt 15, .opRoll, .opDrop, .opSmallInt 14, .opRoll, .opDrop, .opSmallInt 13, .opRoll, .opDrop, .opSmallInt 12, .opRoll, .opDrop, .opSmallInt 11, .opRoll, .opDrop, .opSmallInt 10, .opRoll, .opDrop, .opSmallInt 9, .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 1, .opSmallInt 3, .opInvoke, .opSmallInt 6]
private def p3Fn0_b1 : List UInt8 := [0x75, 0x01, 0x3c, 0x8a, 0x5f, 0x7a, 0x75, 0x5e, 0x7a, 0x75, 0x5d, 0x7a, 0x75, 0x5c, 0x7a, 0x75, 0x5b, 0x7a, 0x75, 0x5a, 0x7a, 0x75, 0x59, 0x7a, 0x75, 0x01, 0x20, 0x8a, 0x55, 0x01, 0x16, 0x8a, 0x54, 0x8a, 0x55, 0x01, 0x26, 0x8a, 0x55, 0x79, 0x51, 0x53, 0x8a, 0x56]
theorem p3Fn0_sz_c1 : p3Fn0_c1.size = 40 := rfl
private theorem p3Fn0_enc_c1 : p3Fn0_b1 = (p3Fn0_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c1 : p3Fn0_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c2 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 9, .opPick, .opSmallInt 9, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 4, .opInvoke]
private def p3Fn0_b2 : List UInt8 := [0x79, 0x01, 0x3e, 0x8a, 0x57, 0x79, 0x57, 0x79, 0x53, 0x7a, 0x59, 0x79, 0x59, 0x79, 0x51, 0x8a, 0x53, 0x7a, 0x75, 0x01, 0x20, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x54, 0x8a, 0x55, 0x8a, 0x54, 0x8a, 0x55, 0x8a, 0x54, 0x8a, 0x55, 0x8a, 0x54, 0x8a]
theorem p3Fn0_sz_c2 : p3Fn0_c2.size = 40 := rfl
private theorem p3Fn0_enc_c2 : p3Fn0_b2 = (p3Fn0_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c2 : p3Fn0_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c3 : Array Opcode := #[.opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 6, .opRoll, .opSmallInt 3, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 1, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff, 0x00]), .opSmallInt 2, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .opSmallInt 14, .opRoll, .opSmallInt 14]
private def p3Fn0_b3 : List UInt8 := [0x55, 0x8a, 0x01, 0x12, 0x8a, 0x59, 0x8a, 0x01, 0x12, 0x8a, 0x53, 0x01, 0x15, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x01, 0x12, 0x8a, 0x56, 0x7a, 0x53, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x51, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff, 0x00, 0x52, 0x52, 0x01, 0x27, 0x8a, 0x5e, 0x7a, 0x5e]
theorem p3Fn0_sz_c3 : p3Fn0_c3.size = 40 := rfl
private theorem p3Fn0_enc_c3 : p3Fn0_b3 = (p3Fn0_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c3 : p3Fn0_c3.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c4 : Array Opcode := #[.opRoll, .opSmallInt 14, .opRoll, .opSmallInt 1, .push (.direct 6) (ByteArray.mk #[0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opSmallInt 4, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x1a]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x1a]), .opRoll, .opSmallInt 1, .push (.direct 5) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x10]), .opSmallInt 8, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x27]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x32]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x32]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x32]), .opRoll]
private def p3Fn0_b4 : List UInt8 := [0x7a, 0x5e, 0x7a, 0x51, 0x06, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x54, 0x54, 0x01, 0x27, 0x8a, 0x01, 0x1a, 0x7a, 0x01, 0x1a, 0x7a, 0x01, 0x1a, 0x7a, 0x51, 0x05, 0x00, 0x00, 0x00, 0x00, 0x10, 0x58, 0x58, 0x01, 0x27, 0x8a, 0x01, 0x32, 0x7a, 0x01, 0x32, 0x7a, 0x01, 0x32, 0x7a]
theorem p3Fn0_sz_c4 : p3Fn0_c4.size = 27 := rfl
private theorem p3Fn0_enc_c4 : p3Fn0_b4 = (p3Fn0_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c4 : p3Fn0_c4.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_p5 : ByteArray := ByteArray.mk #[0x00, 0x08, 0x5c, 0xe9, 0xb7, 0xf0, 0x3c, 0x67, 0x80, 0xa0, 0x40, 0x61, 0x39, 0x1f, 0xae, 0x8b, 0x31, 0xdd, 0xe9, 0x1a, 0xfe, 0x9e, 0x29, 0x37, 0x21, 0x46, 0xf7, 0x40, 0xb9, 0xad, 0xe9, 0xee, 0xb8, 0xf6, 0xb1, 0x6b, 0xfe, 0x9d, 0x80, 0x8a, 0xcc, 0xeb, 0xbd, 0x13, 0x81, 0x17, 0x1b, 0x79, 0x1f, 0xfc, 0x40, 0x64, 0x48, 0x01, 0x2d, 0x36, 0xc3, 0xc1, 0x3a, 0xba, 0xae, 0xb8, 0xbd, 0x84, 0x61, 0x01, 0x9a, 0x5e, 0xc2, 0xfb, 0x59, 0x44, 0x39, 0xf2, 0x95, 0x08, 0xed, 0xf9, 0x7a, 0x02, 0xd8, 0x07, 0xd5, 0xc4, 0x40, 0x03, 0x38, 0x89, 0x25, 0xa3, 0x09, 0xae, 0x98, 0x38, 0x88, 0x96, 0x77, 0x50, 0x47, 0xa6, 0xf8, 0x5f, 0x2c, 0x0b, 0xf0, 0x5b, 0x73, 0xb0, 0xce, 0x72, 0xe0, 0x88, 0x38, 0x95, 0x5d, 0x1a, 0x0a, 0x75, 0x44, 0xf9, 0x89, 0x04, 0x19, 0xcb, 0x2f, 0xfc, 0x69, 0xec, 0x0d, 0x27, 0x06, 0xbe, 0xb5, 0x8b, 0xcf, 0x9a, 0xb0, 0x34, 0xb9, 0x9c, 0x73, 0x5b, 0xf2, 0xc7, 0x5e, 0xb7, 0x50, 0x77, 0x53, 0x08, 0x18, 0xa9, 0xaa, 0x74, 0x25, 0xb6, 0xcc, 0x56, 0x40, 0x11, 0x40, 0x29, 0x0b, 0x8e, 0xc8, 0x62, 0xaa, 0x74, 0x9f, 0xce, 0x10, 0xd8, 0xb9, 0x8e, 0x05, 0xe4, 0x9a, 0x34, 0xed, 0xec, 0x23, 0xcb, 0xb3, 0x84, 0x4a, 0x7b, 0xa7, 0x77, 0x81, 0x64, 0xa3, 0x5d, 0xd9, 0x92, 0x59, 0x90, 0x3d, 0x15, 0x43, 0x4b, 0xaa, 0x44, 0xda, 0x7c, 0xa9, 0xe2, 0xf4, 0x2f, 0x68, 0x08, 0xb9, 0x02, 0x27, 0xaa, 0x5b, 0xd1, 0x50, 0xf7, 0xf4, 0xbd, 0x23, 0x29, 0x08, 0x08, 0xc8, 0x72, 0xca, 0x77, 0x5a, 0x52, 0x3b, 0x22, 0x40, 0x46, 0x13, 0x34, 0x7d, 0x19, 0xf1, 0x4e, 0x01, 0x94, 0x73, 0xd0, 0x25, 0x08, 0xe2, 0x25, 0x97, 0x3b, 0xae, 0x5b, 0x2c, 0xef, 0x5a, 0xb2, 0xfd, 0x1e, 0x97, 0x8c, 0x59, 0xdc, 0x02, 0x54, 0xbe, 0x3d, 0xca, 0xcd, 0x04, 0x1f, 0x71, 0xa5, 0x93, 0x7b, 0xb9, 0x8f, 0x2f, 0x5b, 0x9a, 0x5a, 0xc4, 0x45, 0x35, 0x93, 0x24, 0xa9, 0x46, 0x89, 0xfe, 0x1c, 0x09, 0x69, 0x73, 0xa2, 0x97, 0xf9, 0x2a, 0x08, 0x5b, 0x39, 0x37, 0x5f, 0xf3, 0x89, 0x3a, 0x34, 0x08, 0x41, 0xec, 0xa1, 0x01, 0x59, 0x86, 0xb7, 0xfb, 0x08, 0x93, 0xc7, 0x8f, 0xee, 0xe6, 0xda, 0xb2, 0x4f, 0x08, 0x5a, 0x8e, 0x67, 0xdd, 0x8b, 0xfe, 0x24, 0xb5, 0x08, 0xcc, 0x3f, 0x0a, 0x58, 0xde, 0xf0, 0xc8, 0xc0, 0x08, 0x59, 0xc0, 0x62, 0x08, 0xd2, 0xf8, 0xc8, 0xf8, 0x08, 0xc9, 0xfc, 0x49, 0xee, 0x6f, 0x97, 0xd2, 0x9b, 0x08, 0xe6, 0xf3, 0xef, 0x03, 0x71, 0xca, 0x05, 0xf9, 0x08, 0x35, 0xed, 0x66, 0x58, 0x21, 0xb9, 0xee, 0xa7, 0x08, 0x4f, 0x57, 0x98, 0x53, 0x85, 0xe8, 0xac, 0x4e, 0x08, 0x18, 0x22, 0x16, 0xcb, 0x7c, 0x73, 0x40, 0x11, 0x08, 0xcd, 0x03, 0x5f, 0xd4, 0xe1, 0xc2, 0xa0, 0x14, 0x08, 0x56, 0x1f, 0xf5, 0x5f, 0xd8, 0x97, 0x88, 0x48, 0x08, 0xac, 0x5f, 0x1b, 0x7a, 0x60, 0xec, 0x6c, 0x60, 0x40, 0x1b, 0xb1, 0x2f, 0xe8, 0xcc, 0x21, 0xa7, 0xce, 0x81, 0xce, 0x8e, 0x09, 0xb8, 0x5e, 0xb5, 0xe5, 0x66, 0xdd, 0x1d, 0x6f, 0x5c, 0x52, 0x30, 0x4e, 0x87, 0x09, 0x07, 0x27, 0x28, 0x70, 0xc6, 0x43, 0x2a, 0x76, 0xb5, 0xa7, 0x30, 0x84, 0xa6, 0xac, 0x93, 0x9c, 0xdf, 0x34, 0x86, 0x23, 0x74, 0x36, 0x33, 0x34, 0xe3, 0x25, 0xc8, 0xe1, 0xce, 0x88, 0x76, 0x71, 0xb5, 0x74, 0x8d, 0xae, 0x99, 0xde, 0x08, 0x59, 0xf4, 0x72, 0xe7, 0x80, 0x1c, 0x76, 0x1b, 0x40, 0xb2, 0xa6, 0xdc, 0x5d, 0x24, 0xd6, 0x57, 0xce, 0xb1, 0x1e, 0xba, 0x2b, 0x40, 0x8d, 0xfc, 0xb1, 0x04, 0xbd, 0x59, 0xa9, 0x6c, 0x09, 0xc5, 0xb5, 0x7f, 0x1f, 0xd3, 0x06, 0xd3, 0x5c, 0xb5, 0x6d, 0x41, 0x96, 0xcb, 0x81, 0x3a, 0x29, 0x9d, 0xc4, 0x9f, 0x71, 0x79, 0xe9, 0x4f, 0x5a, 0xe5, 0x1c, 0xd1, 0xa4, 0x78, 0xd1, 0xa9, 0x60, 0x2e, 0xa9, 0x8c, 0xfd, 0xbc, 0x73, 0x49, 0xc6, 0x2c, 0x00, 0x08, 0x86, 0xf1, 0x38, 0x39, 0x99, 0xf7, 0xe3, 0xe9, 0x40, 0xb4, 0xfc, 0x9d, 0x25, 0xb9, 0xa5, 0xdd, 0xf1, 0x59, 0x2d, 0x11, 0xbe, 0x10, 0x52, 0x51, 0x27, 0x3f, 0x6c, 0x76, 0x8c, 0x71, 0xd1, 0x27, 0x42, 0x94, 0xd7, 0x5b, 0x1a, 0x16, 0x33, 0xd3, 0x26, 0x26, 0xb0, 0xf4, 0x7b, 0x95, 0x38, 0xb9, 0x49, 0x69, 0x36, 0x21, 0x8b, 0x93, 0xb5, 0x56, 0x4a, 0x3d, 0x35, 0xc8, 0x48, 0x6b, 0x42, 0x20, 0x11, 0xad, 0x6c, 0xa5, 0x10, 0x3f, 0x3c, 0x32, 0x6b, 0x08, 0x69, 0x5c, 0x3d, 0xcb, 0xb0, 0x10, 0x4f, 0x04, 0x40, 0xd9, 0xa5, 0xa5, 0xf2, 0xe7, 0x43, 0x57, 0xdd, 0x4b, 0xa4, 0xad, 0x58, 0x4e, 0x86, 0x3a, 0xcb, 0xdc, 0x8c, 0x2f, 0xd3, 0x9e, 0x44, 0xa2, 0xff, 0xee, 0x13, 0xbd, 0xd6, 0x65, 0x5f, 0x02, 0x42, 0x23, 0x63, 0x50, 0x25, 0x5e, 0x17, 0x89, 0x78, 0x37, 0xb7, 0x24, 0x3d, 0xb0, 0x8b, 0xb9, 0x34, 0x2a, 0xaa, 0x4f, 0xcc, 0x5e, 0x53, 0xcc, 0xbd, 0x33, 0xd0, 0xc0, 0x9f, 0x86, 0xad, 0x20, 0x5b, 0x08, 0xf8, 0xdc, 0x70, 0xeb, 0x84, 0x48, 0x18, 0xf0, 0x00]
theorem p3Fn0_p5_size : p3Fn0_p5.size = 720 := rfl
def p3Fn0_c5 : Array Opcode := #[.push .pushData2 p3Fn0_p5]
private def p3Fn0_b5 : List UInt8 := [0x4d, 0xd0, 0x02] ++ p3Fn0_p5.data.toList
theorem p3Fn0_sz_c5 : p3Fn0_c5.size = 1 := rfl
private theorem p3Fn0_enc_c5 : p3Fn0_b5 = (p3Fn0_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
  simp only [p3Fn0_b5, p3Fn0_c5, List.toList_toArray, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, encodeOpcode, p3Fn0_p5_size, ba_data_append, Array.toList_append]
  rfl
private theorem p3Fn0_val_c5 : p3Fn0_c5.all validOpEncoding = true := by
  have hsz : p3Fn0_p5.data.size = 720 := p3Fn0_p5_size
  simp [p3Fn0_c5, validOpEncoding, isMinimalPush, hsz]
def p3Fn0_c6 : Array Opcode := #[.push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 9) (ByteArray.mk #[0x01, 0x40, 0x00, 0x00, 0xff, 0xbf, 0xff, 0xff, 0x00]), .push (.direct 4) (ByteArray.mk #[0x55, 0x55, 0x95, 0x2a]), .push (.direct 4) (ByteArray.mk #[0xab, 0x56, 0x55, 0x55]), .opSmallInt 16, .opBegin, .push (.direct 1) (ByteArray.mk #[0x49]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 6, .opRoll, .push .op0 ByteArray.empty, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .opRot, .opDrop, .opNip, .opDrop, .opRot, .opRot, .opRot, .push (.direct 1) (ByteArray.mk #[0x4f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x25]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x24]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick]
private def p3Fn0_b6 : List UInt8 := [0x00, 0x00, 0x00, 0x09, 0x01, 0x40, 0x00, 0x00, 0xff, 0xbf, 0xff, 0xff, 0x00, 0x04, 0x55, 0x55, 0x95, 0x2a, 0x04, 0xab, 0x56, 0x55, 0x55, 0x60, 0x65, 0x01, 0x49, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x56, 0x7a, 0x00, 0x88, 0x01, 0x20, 0x8a, 0x7b, 0x75, 0x77, 0x75, 0x7b, 0x7b, 0x7b, 0x01, 0x4f, 0x8a, 0x01, 0x26, 0x7a, 0x75, 0x01, 0x25, 0x7a, 0x75, 0x01, 0x24, 0x7a, 0x75, 0x01, 0x27, 0x79]
theorem p3Fn0_sz_c6 : p3Fn0_c6.size = 40 := rfl
private theorem p3Fn0_enc_c6 : p3Fn0_b6 = (p3Fn0_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c6 : p3Fn0_c6.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c7 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opRoll, .opDrop, .push (.direct 74) (ByteArray.mk #[0x64, 0x0e, 0x6e, 0x04, 0x64, 0x0f, 0x6e, 0x05, 0x64, 0x10, 0x6e, 0x06, 0x64, 0x11, 0x6e, 0x07, 0x64, 0x12, 0x6e, 0x08, 0x64, 0x13, 0x6e, 0x09, 0x64, 0x14, 0x6e, 0x0a, 0x64, 0x15, 0x6e, 0x0b, 0x66, 0x01, 0x6f, 0x0c, 0x6f, 0x03, 0x6f, 0x0d, 0x64, 0x03, 0x6e, 0x38, 0x64, 0x39, 0x6e, 0x0d, 0x66, 0x01, 0x6f, 0x0d, 0x64, 0x18, 0x6c, 0x02, 0x71, 0x18, 0x71, 0x32, 0x64, 0x19, 0x6c, 0x02, 0x71, 0x19, 0x71, 0x33, 0x64, 0x1a, 0x6c, 0x02, 0x71, 0x1a]), .opSmallInt 2, .opInvoke, .push (.direct 74) (ByteArray.mk #[0x71, 0x34, 0x64, 0x1c, 0x71, 0x1c, 0x71, 0x36, 0x64, 0x1d, 0x71, 0x1d, 0x71, 0x37, 0x64, 0x0f, 0x6e, 0x10, 0x64, 0x41, 0x6e, 0x11, 0x64, 0x42, 0x6e, 0x12, 0x64, 0x43, 0x6e, 0x13, 0x64, 0x44, 0x6e, 0x14, 0x64, 0x10, 0x6c, 0x02, 0x64, 0x11, 0x6c, 0x02, 0x64, 0x12, 0x6c, 0x02, 0x64, 0x16, 0x6c, 0x02, 0x71, 0x16, 0x71, 0x30, 0x64, 0x1a, 0x71, 0x1a, 0x71, 0x34, 0x64, 0x1b, 0x6c, 0x02, 0x71, 0x1b, 0x71, 0x35, 0x64, 0x16, 0x71, 0x16, 0x71, 0x30]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b7 : List UInt8 := [0x02, 0x90, 0x00, 0x01, 0x13, 0x8a, 0x01, 0x5a, 0x79, 0x02, 0x70, 0x02, 0x01, 0x13, 0x8a, 0x02, 0x8d, 0x00, 0x7a, 0x75, 0x4a, 0x64, 0x0e, 0x6e, 0x04, 0x64, 0x0f, 0x6e, 0x05, 0x64, 0x10, 0x6e, 0x06, 0x64, 0x11, 0x6e, 0x07, 0x64, 0x12, 0x6e, 0x08, 0x64, 0x13, 0x6e, 0x09, 0x64, 0x14, 0x6e, 0x0a, 0x64, 0x15, 0x6e, 0x0b, 0x66, 0x01, 0x6f, 0x0c, 0x6f, 0x03, 0x6f, 0x0d, 0x64, 0x03, 0x6e, 0x38, 0x64, 0x39, 0x6e, 0x0d, 0x66, 0x01, 0x6f, 0x0d, 0x64, 0x18, 0x6c, 0x02, 0x71, 0x18, 0x71, 0x32, 0x64, 0x19, 0x6c, 0x02, 0x71, 0x19, 0x71, 0x33, 0x64, 0x1a, 0x6c, 0x02, 0x71, 0x1a, 0x52, 0x8a, 0x4a, 0x71, 0x34, 0x64, 0x1c, 0x71, 0x1c, 0x71, 0x36, 0x64, 0x1d, 0x71, 0x1d, 0x71, 0x37, 0x64, 0x0f, 0x6e, 0x10, 0x64, 0x41, 0x6e, 0x11, 0x64, 0x42, 0x6e, 0x12, 0x64, 0x43, 0x6e, 0x13, 0x64, 0x44, 0x6e, 0x14, 0x64, 0x10, 0x6c, 0x02, 0x64, 0x11, 0x6c, 0x02, 0x64, 0x12, 0x6c, 0x02, 0x64, 0x16, 0x6c, 0x02, 0x71, 0x16, 0x71, 0x30, 0x64, 0x1a, 0x71, 0x1a, 0x71, 0x34, 0x64, 0x1b, 0x6c, 0x02, 0x71, 0x1b, 0x71, 0x35, 0x64, 0x16, 0x71, 0x16, 0x71, 0x30, 0x52, 0x8a]
theorem p3Fn0_sz_c7 : p3Fn0_c7.size = 17 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c7 : p3Fn0_b7 = (p3Fn0_c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c7 : p3Fn0_c7.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c8 : Array Opcode := #[.push (.direct 74) (ByteArray.mk #[0x64, 0x0f, 0x6c, 0x02, 0x64, 0x0e, 0x6c, 0x02, 0x64, 0x13, 0x6c, 0x02, 0x64, 0x17, 0x6c, 0x02, 0x71, 0x17, 0x71, 0x31, 0x64, 0x1b, 0x71, 0x1b, 0x71, 0x35, 0x64, 0x1c, 0x6c, 0x02, 0x71, 0x1c, 0x71, 0x36, 0x64, 0x10, 0x6c, 0x03, 0x64, 0x14, 0x6c, 0x02, 0x64, 0x1d, 0x6c, 0x02, 0x71, 0x1d, 0x71, 0x37, 0x64, 0x15, 0x6c, 0x02, 0x64, 0x18, 0x71, 0x18, 0x71, 0x32, 0x64, 0x19, 0x71, 0x19, 0x71, 0x33, 0x64, 0x12, 0x6c, 0x04, 0x64, 0x17, 0x71, 0x17]), .opSmallInt 2, .opInvoke, .push (.direct 75) (ByteArray.mk #[0x71, 0x31, 0x64, 0x0c, 0x6e, 0x03, 0x64, 0x30, 0x71, 0x30, 0x71, 0x30, 0x70, 0x16, 0x6b, 0x71, 0x01, 0x64, 0x31, 0x71, 0x31, 0x71, 0x31, 0x70, 0x17, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x32, 0x71, 0x32, 0x71, 0x32, 0x70, 0x18, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x33, 0x71, 0x33, 0x71, 0x33, 0x70, 0x19, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x34, 0x71, 0x34, 0x71, 0x34, 0x70, 0x1a, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x35, 0x71, 0x35, 0x71, 0x35]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b8 : List UInt8 := [0x4a, 0x64, 0x0f, 0x6c, 0x02, 0x64, 0x0e, 0x6c, 0x02, 0x64, 0x13, 0x6c, 0x02, 0x64, 0x17, 0x6c, 0x02, 0x71, 0x17, 0x71, 0x31, 0x64, 0x1b, 0x71, 0x1b, 0x71, 0x35, 0x64, 0x1c, 0x6c, 0x02, 0x71, 0x1c, 0x71, 0x36, 0x64, 0x10, 0x6c, 0x03, 0x64, 0x14, 0x6c, 0x02, 0x64, 0x1d, 0x6c, 0x02, 0x71, 0x1d, 0x71, 0x37, 0x64, 0x15, 0x6c, 0x02, 0x64, 0x18, 0x71, 0x18, 0x71, 0x32, 0x64, 0x19, 0x71, 0x19, 0x71, 0x33, 0x64, 0x12, 0x6c, 0x04, 0x64, 0x17, 0x71, 0x17, 0x52, 0x8a, 0x4b, 0x71, 0x31, 0x64, 0x0c, 0x6e, 0x03, 0x64, 0x30, 0x71, 0x30, 0x71, 0x30, 0x70, 0x16, 0x6b, 0x71, 0x01, 0x64, 0x31, 0x71, 0x31, 0x71, 0x31, 0x70, 0x17, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x32, 0x71, 0x32, 0x71, 0x32, 0x70, 0x18, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x33, 0x71, 0x33, 0x71, 0x33, 0x70, 0x19, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x34, 0x71, 0x34, 0x71, 0x34, 0x70, 0x1a, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x35, 0x71, 0x35, 0x71, 0x35, 0x52, 0x8a]
theorem p3Fn0_sz_c8 : p3Fn0_c8.size = 6 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c8 : p3Fn0_b8 = (p3Fn0_c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c8 : p3Fn0_c8.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c9 : Array Opcode := #[.push (.direct 75) (ByteArray.mk #[0x70, 0x1b, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x36, 0x71, 0x36, 0x71, 0x36, 0x70, 0x1c, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x37, 0x71, 0x37, 0x71, 0x37, 0x70, 0x1d, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x38, 0x71, 0x16, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x17, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x18, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x19, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x1a, 0x68, 0x71, 0x01, 0x64, 0x3a, 0x71, 0x1b, 0x68, 0x71, 0x01]), .opSmallInt 2, .opInvoke, .push (.direct 75) (ByteArray.mk #[0x64, 0x3a, 0x71, 0x1c, 0x68, 0x71, 0x01, 0x64, 0x3a, 0x71, 0x1d, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x1f, 0x64, 0x16, 0x6c, 0x04, 0x71, 0x16, 0x71, 0x30, 0x64, 0x17, 0x6c, 0x06, 0x71, 0x17, 0x71, 0x31, 0x68, 0x6e, 0x3c, 0x6e, 0x3d, 0x6e, 0x3e, 0x64, 0x1b, 0x6c, 0x03, 0x71, 0x1b, 0x71, 0x35, 0x68, 0x6e, 0x3f, 0x6e, 0x40, 0x71, 0x0c, 0x64, 0x16, 0x6d, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x71, 0x16, 0x71, 0x30, 0x64, 0x45, 0x6e, 0x15]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b9 : List UInt8 := [0x4b, 0x70, 0x1b, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x36, 0x71, 0x36, 0x71, 0x36, 0x70, 0x1c, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x37, 0x71, 0x37, 0x71, 0x37, 0x70, 0x1d, 0x71, 0x0c, 0x68, 0x71, 0x01, 0x64, 0x38, 0x71, 0x16, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x17, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x18, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x19, 0x68, 0x71, 0x01, 0x64, 0x39, 0x71, 0x1a, 0x68, 0x71, 0x01, 0x64, 0x3a, 0x71, 0x1b, 0x68, 0x71, 0x01, 0x52, 0x8a, 0x4b, 0x64, 0x3a, 0x71, 0x1c, 0x68, 0x71, 0x01, 0x64, 0x3a, 0x71, 0x1d, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x1f, 0x64, 0x16, 0x6c, 0x04, 0x71, 0x16, 0x71, 0x30, 0x64, 0x17, 0x6c, 0x06, 0x71, 0x17, 0x71, 0x31, 0x68, 0x6e, 0x3c, 0x6e, 0x3d, 0x6e, 0x3e, 0x64, 0x1b, 0x6c, 0x03, 0x71, 0x1b, 0x71, 0x35, 0x68, 0x6e, 0x3f, 0x6e, 0x40, 0x71, 0x0c, 0x64, 0x16, 0x6d, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x71, 0x16, 0x71, 0x30, 0x64, 0x45, 0x6e, 0x15, 0x52, 0x8a]
theorem p3Fn0_sz_c9 : p3Fn0_c9.size = 6 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c9 : p3Fn0_b9 = (p3Fn0_c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c9 : p3Fn0_c9.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c10 : Array Opcode := #[.push (.direct 75) (ByteArray.mk #[0x68, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6c, 0x04, 0x64, 0x0f, 0x6c, 0x06, 0x68, 0x6e, 0x46, 0x6e, 0x47, 0x6e, 0x48, 0x64, 0x13, 0x6c, 0x03, 0x68, 0x6e, 0x14, 0x6e, 0x15, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x20, 0x64, 0x17, 0x6c, 0x04, 0x71, 0x17, 0x71, 0x31, 0x6e, 0x49, 0x64, 0x18, 0x6c, 0x06, 0x71, 0x18, 0x71, 0x32, 0x68, 0x6e, 0x3d, 0x6e, 0x4a, 0x6e, 0x4b, 0x64, 0x1c, 0x6c, 0x03, 0x71, 0x1c, 0x71, 0x36, 0x68, 0x6e, 0x40]), .opSmallInt 2, .opInvoke, .push (.direct 75) (ByteArray.mk #[0x71, 0x0c, 0x64, 0x4d, 0x6e, 0x10, 0x6e, 0x11, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0f, 0x6c, 0x04, 0x6e, 0x4e, 0x64, 0x10, 0x6c, 0x06, 0x68, 0x6e, 0x47, 0x6e, 0x12, 0x6e, 0x4f, 0x64, 0x14, 0x6c, 0x03, 0x68, 0x6e, 0x15, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x21, 0x64, 0x49, 0x6e, 0x50, 0x64, 0x18, 0x6c, 0x04, 0x71, 0x18, 0x71, 0x32, 0x68, 0x64, 0x19, 0x6c, 0x06, 0x71, 0x19]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b10 : List UInt8 := [0x4b, 0x68, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6c, 0x04, 0x64, 0x0f, 0x6c, 0x06, 0x68, 0x6e, 0x46, 0x6e, 0x47, 0x6e, 0x48, 0x64, 0x13, 0x6c, 0x03, 0x68, 0x6e, 0x14, 0x6e, 0x15, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x20, 0x64, 0x17, 0x6c, 0x04, 0x71, 0x17, 0x71, 0x31, 0x6e, 0x49, 0x64, 0x18, 0x6c, 0x06, 0x71, 0x18, 0x71, 0x32, 0x68, 0x6e, 0x3d, 0x6e, 0x4a, 0x6e, 0x4b, 0x64, 0x1c, 0x6c, 0x03, 0x71, 0x1c, 0x71, 0x36, 0x68, 0x6e, 0x40, 0x52, 0x8a, 0x4b, 0x71, 0x0c, 0x64, 0x4d, 0x6e, 0x10, 0x6e, 0x11, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0f, 0x6c, 0x04, 0x6e, 0x4e, 0x64, 0x10, 0x6c, 0x06, 0x68, 0x6e, 0x47, 0x6e, 0x12, 0x6e, 0x4f, 0x64, 0x14, 0x6c, 0x03, 0x68, 0x6e, 0x15, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x21, 0x64, 0x49, 0x6e, 0x50, 0x64, 0x18, 0x6c, 0x04, 0x71, 0x18, 0x71, 0x32, 0x68, 0x64, 0x19, 0x6c, 0x06, 0x71, 0x19, 0x52, 0x8a]
theorem p3Fn0_sz_c10 : p3Fn0_c10.size = 6 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c10 : p3Fn0_b10 = (p3Fn0_c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c10 : p3Fn0_c10.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c11 : Array Opcode := #[.push (.direct 75) (ByteArray.mk #[0x71, 0x33, 0x68, 0x6e, 0x4a, 0x6e, 0x51, 0x6e, 0x52, 0x64, 0x1d, 0x6c, 0x03, 0x71, 0x1d, 0x71, 0x37, 0x68, 0x71, 0x0c, 0x64, 0x0f, 0x6e, 0x53, 0x6e, 0x11, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x4e, 0x6e, 0x4d, 0x64, 0x10, 0x6c, 0x04, 0x68, 0x64, 0x11, 0x6c, 0x06, 0x68, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x54, 0x64, 0x15, 0x6c, 0x03, 0x68, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x22]), .opSmallInt 2, .opInvoke, .push (.direct 74) (ByteArray.mk #[0x64, 0x16, 0x6c, 0x06, 0x71, 0x16, 0x71, 0x30, 0x6e, 0x50, 0x6e, 0x3c, 0x64, 0x19, 0x6c, 0x04, 0x71, 0x19, 0x71, 0x33, 0x68, 0x64, 0x1a, 0x6c, 0x03, 0x71, 0x1a, 0x71, 0x34, 0x68, 0x6e, 0x51, 0x6e, 0x3f, 0x6e, 0x55, 0x71, 0x0c, 0x64, 0x11, 0x6d, 0x02, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f, 0x6e, 0x41, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6c, 0x06, 0x6e, 0x4d, 0x6e, 0x46, 0x64, 0x11]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b11 : List UInt8 := [0x4b, 0x71, 0x33, 0x68, 0x6e, 0x4a, 0x6e, 0x51, 0x6e, 0x52, 0x64, 0x1d, 0x6c, 0x03, 0x71, 0x1d, 0x71, 0x37, 0x68, 0x71, 0x0c, 0x64, 0x0f, 0x6e, 0x53, 0x6e, 0x11, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x4e, 0x6e, 0x4d, 0x64, 0x10, 0x6c, 0x04, 0x68, 0x64, 0x11, 0x6c, 0x06, 0x68, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x54, 0x64, 0x15, 0x6c, 0x03, 0x68, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x22, 0x52, 0x8a, 0x4a, 0x64, 0x16, 0x6c, 0x06, 0x71, 0x16, 0x71, 0x30, 0x6e, 0x50, 0x6e, 0x3c, 0x64, 0x19, 0x6c, 0x04, 0x71, 0x19, 0x71, 0x33, 0x68, 0x64, 0x1a, 0x6c, 0x03, 0x71, 0x1a, 0x71, 0x34, 0x68, 0x6e, 0x51, 0x6e, 0x3f, 0x6e, 0x55, 0x71, 0x0c, 0x64, 0x11, 0x6d, 0x02, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f, 0x6e, 0x41, 0x6e, 0x12, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6c, 0x06, 0x6e, 0x4d, 0x6e, 0x46, 0x64, 0x11, 0x52, 0x8a]
theorem p3Fn0_sz_c11 : p3Fn0_c11.size = 6 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c11 : p3Fn0_b11 = (p3Fn0_c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c11 : p3Fn0_c11.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c12 : Array Opcode := #[.push (.direct 75) (ByteArray.mk #[0x6c, 0x04, 0x68, 0x64, 0x12, 0x6c, 0x03, 0x68, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x56, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x23, 0x64, 0x17, 0x6c, 0x03, 0x71, 0x17, 0x71, 0x31, 0x6e, 0x49, 0x6e, 0x57, 0x6e, 0x58, 0x64, 0x1a, 0x6c, 0x04, 0x71, 0x1a, 0x71, 0x34, 0x68, 0x64, 0x1b, 0x6c, 0x06, 0x71, 0x1b, 0x71, 0x35, 0x68, 0x6e, 0x52, 0x6e, 0x55, 0x71, 0x0c, 0x64, 0x42, 0x6e, 0x59, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c]), .opSmallInt 2, .opInvoke, .push (.direct 74) (ByteArray.mk #[0x71, 0x03, 0x68, 0x64, 0x0f, 0x6c, 0x03, 0x6e, 0x4e, 0x6e, 0x10, 0x6e, 0x11, 0x6e, 0x59, 0x64, 0x13, 0x6c, 0x06, 0x68, 0x6e, 0x54, 0x6e, 0x56, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x24, 0x64, 0x4c, 0x6e, 0x50, 0x64, 0x18, 0x6c, 0x03, 0x71, 0x18, 0x71, 0x32, 0x68, 0x6e, 0x58, 0x6e, 0x3e, 0x64, 0x1b, 0x6c, 0x04, 0x71, 0x1b, 0x71, 0x35, 0x68, 0x64, 0x1c, 0x6c, 0x06, 0x71, 0x1c, 0x71, 0x36, 0x68, 0x6e, 0x55, 0x71, 0x0c]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b12 : List UInt8 := [0x4b, 0x6c, 0x04, 0x68, 0x64, 0x12, 0x6c, 0x03, 0x68, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x56, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x23, 0x64, 0x17, 0x6c, 0x03, 0x71, 0x17, 0x71, 0x31, 0x6e, 0x49, 0x6e, 0x57, 0x6e, 0x58, 0x64, 0x1a, 0x6c, 0x04, 0x71, 0x1a, 0x71, 0x34, 0x68, 0x64, 0x1b, 0x6c, 0x06, 0x71, 0x1b, 0x71, 0x35, 0x68, 0x6e, 0x52, 0x6e, 0x55, 0x71, 0x0c, 0x64, 0x42, 0x6e, 0x59, 0x6e, 0x13, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x52, 0x8a, 0x4a, 0x71, 0x03, 0x68, 0x64, 0x0f, 0x6c, 0x03, 0x6e, 0x4e, 0x6e, 0x10, 0x6e, 0x11, 0x6e, 0x59, 0x64, 0x13, 0x6c, 0x06, 0x68, 0x6e, 0x54, 0x6e, 0x56, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x24, 0x64, 0x4c, 0x6e, 0x50, 0x64, 0x18, 0x6c, 0x03, 0x71, 0x18, 0x71, 0x32, 0x68, 0x6e, 0x58, 0x6e, 0x3e, 0x64, 0x1b, 0x6c, 0x04, 0x71, 0x1b, 0x71, 0x35, 0x68, 0x64, 0x1c, 0x6c, 0x06, 0x71, 0x1c, 0x71, 0x36, 0x68, 0x6e, 0x55, 0x71, 0x0c, 0x52, 0x8a]
theorem p3Fn0_sz_c12 : p3Fn0_c12.size = 6 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c12 : p3Fn0_b12 = (p3Fn0_c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c12 : p3Fn0_c12.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c13 : Array Opcode := #[.push (.direct 74) (ByteArray.mk #[0x64, 0x13, 0x6d, 0x01, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f, 0x6e, 0x43, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6e, 0x4d, 0x6e, 0x53, 0x6e, 0x11, 0x6e, 0x48, 0x64, 0x13, 0x6c, 0x04, 0x68, 0x64, 0x14, 0x6c, 0x06, 0x68, 0x6e, 0x56, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x25, 0x64, 0x4c, 0x6e, 0x5a, 0x6e, 0x3c, 0x64, 0x19, 0x6c, 0x03, 0x71, 0x19, 0x71, 0x33, 0x68, 0x6e, 0x3e, 0x6e, 0x4b]), .opSmallInt 2, .opInvoke, .push (.direct 74) (ByteArray.mk #[0x64, 0x1c, 0x6c, 0x04, 0x71, 0x1c, 0x71, 0x36, 0x68, 0x64, 0x1d, 0x6c, 0x06, 0x71, 0x1d, 0x71, 0x37, 0x68, 0x71, 0x0c, 0x64, 0x14, 0x6d, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x6e, 0x44, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6e, 0x0f, 0x6e, 0x46, 0x64, 0x11, 0x6c, 0x03, 0x68, 0x6e, 0x48, 0x6e, 0x4f, 0x64, 0x14, 0x6c, 0x04, 0x68, 0x64, 0x15, 0x6c, 0x06, 0x68, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b]), .opSmallInt 2, .opInvoke]
private def p3Fn0_b13 : List UInt8 := [0x4a, 0x64, 0x13, 0x6d, 0x01, 0x00, 0x00, 0x80, 0xff, 0xff, 0xff, 0x7f, 0x6e, 0x43, 0x6e, 0x14, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6e, 0x4d, 0x6e, 0x53, 0x6e, 0x11, 0x6e, 0x48, 0x64, 0x13, 0x6c, 0x04, 0x68, 0x64, 0x14, 0x6c, 0x06, 0x68, 0x6e, 0x56, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x71, 0x25, 0x64, 0x4c, 0x6e, 0x5a, 0x6e, 0x3c, 0x64, 0x19, 0x6c, 0x03, 0x71, 0x19, 0x71, 0x33, 0x68, 0x6e, 0x3e, 0x6e, 0x4b, 0x52, 0x8a, 0x4a, 0x64, 0x1c, 0x6c, 0x04, 0x71, 0x1c, 0x71, 0x36, 0x68, 0x64, 0x1d, 0x6c, 0x06, 0x71, 0x1d, 0x71, 0x37, 0x68, 0x71, 0x0c, 0x64, 0x14, 0x6d, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x6e, 0x44, 0x6e, 0x15, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6e, 0x0f, 0x6e, 0x46, 0x64, 0x11, 0x6c, 0x03, 0x68, 0x6e, 0x48, 0x6e, 0x4f, 0x64, 0x14, 0x6c, 0x04, 0x68, 0x64, 0x15, 0x6c, 0x06, 0x68, 0x71, 0x38, 0x68, 0x69, 0x68, 0x71, 0x01, 0x64, 0x3b, 0x52, 0x8a]
theorem p3Fn0_sz_c13 : p3Fn0_c13.size = 6 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn0_enc_c13 : p3Fn0_b13 = (p3Fn0_c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c13 : p3Fn0_c13.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c14 : Array Opcode := #[.push (.direct 75) (ByteArray.mk #[0x71, 0x26, 0x64, 0x16, 0x6c, 0x03, 0x71, 0x16, 0x71, 0x30, 0x6e, 0x5a, 0x6e, 0x57, 0x6e, 0x3d, 0x64, 0x1a, 0x6c, 0x06, 0x71, 0x1a, 0x71, 0x34, 0x68, 0x6e, 0x4b, 0x6e, 0x52, 0x64, 0x1d, 0x6c, 0x04, 0x71, 0x1d, 0x71, 0x37, 0x68, 0x71, 0x0c, 0x64, 0x15, 0x6d, 0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x6e, 0x45, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6c, 0x03, 0x6e, 0x0f, 0x6e, 0x10, 0x6e, 0x47, 0x64, 0x12, 0x6c, 0x06, 0x68, 0x6e, 0x4f]), .opSmallInt 2, .opInvoke, .push (.direct 12) (ByteArray.mk #[0x6e, 0x54, 0x64, 0x15, 0x6c, 0x04, 0x68, 0x71, 0x38, 0x68, 0x69, 0x68]), .opSmallInt 2, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opBegin, .opNip, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opRoll, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opRoll, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opRoll, .opSmallInt 1, .opInvoke, .opRot, .opRot, .opRot, .opRot, .opRot, .opRot, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opRoll, .opEqualVerify, .opBegin]
private def p3Fn0_b14 : List UInt8 := [0x4b, 0x71, 0x26, 0x64, 0x16, 0x6c, 0x03, 0x71, 0x16, 0x71, 0x30, 0x6e, 0x5a, 0x6e, 0x57, 0x6e, 0x3d, 0x64, 0x1a, 0x6c, 0x06, 0x71, 0x1a, 0x71, 0x34, 0x68, 0x6e, 0x4b, 0x6e, 0x52, 0x64, 0x1d, 0x6c, 0x04, 0x71, 0x1d, 0x71, 0x37, 0x68, 0x71, 0x0c, 0x64, 0x15, 0x6d, 0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x6e, 0x45, 0x6e, 0x4c, 0x71, 0x03, 0x68, 0x64, 0x0e, 0x6c, 0x03, 0x6e, 0x0f, 0x6e, 0x10, 0x6e, 0x47, 0x64, 0x12, 0x6c, 0x06, 0x68, 0x6e, 0x4f, 0x52, 0x8a, 0x0c, 0x6e, 0x54, 0x64, 0x15, 0x6c, 0x04, 0x68, 0x71, 0x38, 0x68, 0x69, 0x68, 0x52, 0x8a, 0x6b, 0x6b, 0x6b, 0x02, 0x81, 0x00, 0x65, 0x77, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6c, 0x6c, 0x6c, 0x02, 0x8c, 0x00, 0x7a, 0x02, 0x8c, 0x00, 0x7a, 0x02, 0x8c, 0x00, 0x7a, 0x51, 0x8a, 0x7b, 0x7b, 0x7b, 0x7b, 0x7b, 0x7b, 0x01, 0x2e, 0x8a, 0x02, 0x8b, 0x00, 0x7a, 0x88, 0x65]
theorem p3Fn0_sz_c14 : p3Fn0_c14.size = 40 := rfl
private theorem p3Fn0_enc_c14 : p3Fn0_b14 = (p3Fn0_c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c14 : p3Fn0_c14.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_c15 : Array Opcode := #[.opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def p3Fn0_b15 : List UInt8 := [0x75, 0x74, 0x91, 0x66, 0x51]
theorem p3Fn0_sz_c15 : p3Fn0_c15.size = 5 := rfl
private theorem p3Fn0_enc_c15 : p3Fn0_b15 = (p3Fn0_c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn0_val_c15 : p3Fn0_c15.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn0_t0_0 : Array Opcode := p3Fn0_c0 ++ p3Fn0_c1
theorem p3Fn0_t0_0_size : p3Fn0_t0_0.size = 80 := by simp [p3Fn0_t0_0, Array.size_append, p3Fn0_sz_c0, p3Fn0_sz_c1]
def p3Fn0_t0_1 : Array Opcode := p3Fn0_c2 ++ p3Fn0_c3
theorem p3Fn0_t0_1_size : p3Fn0_t0_1.size = 80 := by simp [p3Fn0_t0_1, Array.size_append, p3Fn0_sz_c2, p3Fn0_sz_c3]
def p3Fn0_t0_2 : Array Opcode := p3Fn0_c4 ++ p3Fn0_c5
theorem p3Fn0_t0_2_size : p3Fn0_t0_2.size = 28 := by simp [p3Fn0_t0_2, Array.size_append, p3Fn0_sz_c4, p3Fn0_sz_c5]
def p3Fn0_t0_3 : Array Opcode := p3Fn0_c6 ++ p3Fn0_c7
theorem p3Fn0_t0_3_size : p3Fn0_t0_3.size = 57 := by simp [p3Fn0_t0_3, Array.size_append, p3Fn0_sz_c6, p3Fn0_sz_c7]
def p3Fn0_t0_4 : Array Opcode := p3Fn0_c8 ++ p3Fn0_c9
theorem p3Fn0_t0_4_size : p3Fn0_t0_4.size = 12 := by simp [p3Fn0_t0_4, Array.size_append, p3Fn0_sz_c8, p3Fn0_sz_c9]
def p3Fn0_t0_5 : Array Opcode := p3Fn0_c10 ++ p3Fn0_c11
theorem p3Fn0_t0_5_size : p3Fn0_t0_5.size = 12 := by simp [p3Fn0_t0_5, Array.size_append, p3Fn0_sz_c10, p3Fn0_sz_c11]
def p3Fn0_t0_6 : Array Opcode := p3Fn0_c12 ++ p3Fn0_c13
theorem p3Fn0_t0_6_size : p3Fn0_t0_6.size = 12 := by simp [p3Fn0_t0_6, Array.size_append, p3Fn0_sz_c12, p3Fn0_sz_c13]
def p3Fn0_t0_7 : Array Opcode := p3Fn0_c14 ++ p3Fn0_c15
theorem p3Fn0_t0_7_size : p3Fn0_t0_7.size = 45 := by simp [p3Fn0_t0_7, Array.size_append, p3Fn0_sz_c14, p3Fn0_sz_c15]
def p3Fn0_t1_0 : Array Opcode := p3Fn0_t0_0 ++ p3Fn0_t0_1
theorem p3Fn0_t1_0_size : p3Fn0_t1_0.size = 160 := by simp [p3Fn0_t1_0, Array.size_append, p3Fn0_t0_0_size, p3Fn0_t0_1_size]
def p3Fn0_t1_1 : Array Opcode := p3Fn0_t0_2 ++ p3Fn0_t0_3
theorem p3Fn0_t1_1_size : p3Fn0_t1_1.size = 85 := by simp [p3Fn0_t1_1, Array.size_append, p3Fn0_t0_2_size, p3Fn0_t0_3_size]
def p3Fn0_t1_2 : Array Opcode := p3Fn0_t0_4 ++ p3Fn0_t0_5
theorem p3Fn0_t1_2_size : p3Fn0_t1_2.size = 24 := by simp [p3Fn0_t1_2, Array.size_append, p3Fn0_t0_4_size, p3Fn0_t0_5_size]
def p3Fn0_t1_3 : Array Opcode := p3Fn0_t0_6 ++ p3Fn0_t0_7
theorem p3Fn0_t1_3_size : p3Fn0_t1_3.size = 57 := by simp [p3Fn0_t1_3, Array.size_append, p3Fn0_t0_6_size, p3Fn0_t0_7_size]
def p3Fn0_t2_0 : Array Opcode := p3Fn0_t1_0 ++ p3Fn0_t1_1
theorem p3Fn0_t2_0_size : p3Fn0_t2_0.size = 245 := by simp [p3Fn0_t2_0, Array.size_append, p3Fn0_t1_0_size, p3Fn0_t1_1_size]
def p3Fn0_t2_1 : Array Opcode := p3Fn0_t1_2 ++ p3Fn0_t1_3
theorem p3Fn0_t2_1_size : p3Fn0_t2_1.size = 81 := by simp [p3Fn0_t2_1, Array.size_append, p3Fn0_t1_2_size, p3Fn0_t1_3_size]
def p3FnOps_0 : Array Opcode := p3Fn0_t2_0 ++ p3Fn0_t2_1
theorem p3FnOps_0_size : p3FnOps_0.size = 326 := by simp [p3FnOps_0, Array.size_append, p3Fn0_t2_0_size, p3Fn0_t2_1_size]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_0 : decodeBytecode p3FnBody_0 = some p3FnOps_0 := by
  apply decode_of_chunks_eq p3FnBody_0 p3FnOps_0
    [p3Fn0_b0, p3Fn0_b1, p3Fn0_b2, p3Fn0_b3, p3Fn0_b4, p3Fn0_b5, p3Fn0_b6, p3Fn0_b7, p3Fn0_b8, p3Fn0_b9, p3Fn0_b10, p3Fn0_b11, p3Fn0_b12, p3Fn0_b13, p3Fn0_b14, p3Fn0_b15]
    [p3Fn0_c0, p3Fn0_c1, p3Fn0_c2, p3Fn0_c3, p3Fn0_c4, p3Fn0_c5, p3Fn0_c6, p3Fn0_c7, p3Fn0_c8, p3Fn0_c9, p3Fn0_c10, p3Fn0_c11, p3Fn0_c12, p3Fn0_c13, p3Fn0_c14, p3Fn0_c15]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_0.data.toList [] [] [p3Fn0_b0, p3Fn0_b1, p3Fn0_b2, p3Fn0_b3, p3Fn0_b4, p3Fn0_b5, p3Fn0_b6, p3Fn0_b7, p3Fn0_b8, p3Fn0_b9, p3Fn0_b10, p3Fn0_b11, p3Fn0_b12, p3Fn0_b13, p3Fn0_b14, p3Fn0_b15] (by decide)
    simpa using h
  · simp only [p3Fn0_t0_0, p3Fn0_t0_1, p3Fn0_t0_2, p3Fn0_t0_3, p3Fn0_t0_4, p3Fn0_t0_5, p3Fn0_t0_6, p3Fn0_t0_7, p3Fn0_t1_0, p3Fn0_t1_1, p3Fn0_t1_2, p3Fn0_t1_3, p3Fn0_t2_0, p3Fn0_t2_1, p3FnOps_0, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn0_enc_c0
    · exact p3Fn0_enc_c1
    · exact p3Fn0_enc_c2
    · exact p3Fn0_enc_c3
    · exact p3Fn0_enc_c4
    · exact p3Fn0_enc_c5
    · exact p3Fn0_enc_c6
    · exact p3Fn0_enc_c7
    · exact p3Fn0_enc_c8
    · exact p3Fn0_enc_c9
    · exact p3Fn0_enc_c10
    · exact p3Fn0_enc_c11
    · exact p3Fn0_enc_c12
    · exact p3Fn0_enc_c13
    · exact p3Fn0_enc_c14
    · exact p3Fn0_enc_c15
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn0_val_c0
    · exact p3Fn0_val_c1
    · exact p3Fn0_val_c2
    · exact p3Fn0_val_c3
    · exact p3Fn0_val_c4
    · exact p3Fn0_val_c5
    · exact p3Fn0_val_c6
    · exact p3Fn0_val_c7
    · exact p3Fn0_val_c8
    · exact p3Fn0_val_c9
    · exact p3Fn0_val_c10
    · exact p3Fn0_val_c11
    · exact p3Fn0_val_c12
    · exact p3Fn0_val_c13
    · exact p3Fn0_val_c14
    · exact p3Fn0_val_c15
theorem p3Fn0_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_0[0 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c0[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_0_size]; omega)]
  unfold p3Fn0_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_0_size]; omega)]
  unfold p3Fn0_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_0[40 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c1[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_0_size]; omega)]
  unfold p3Fn0_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_0_size]; omega)]
  unfold p3Fn0_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c0]; omega)]
  simp only [p3Fn0_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c2 (i : Nat) (hi : i < 40) :
    p3FnOps_0[80 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c2[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_0_size]; omega)]
  unfold p3Fn0_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_0_size]; omega)]
  simp only [p3Fn0_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn0_t0_1
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c3 (i : Nat) (hi : i < 40) :
    p3FnOps_0[120 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c3[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_0_size]; omega)]
  unfold p3Fn0_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_0_size]; omega)]
  simp only [p3Fn0_t0_0_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn0_t0_1
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c2]; omega)]
  simp only [p3Fn0_sz_c2, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c4 (i : Nat) (hi : i < 27) :
    p3FnOps_0[160 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c4[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_0_size]; omega)]
  simp only [p3Fn0_t1_0_size, show 160 + i - 160 = 0 + i by omega]
  unfold p3Fn0_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_2_size]; omega)]
  unfold p3Fn0_t0_2
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c5 (i : Nat) (hi : i < 1) :
    p3FnOps_0[187 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c5[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_0_size]; omega)]
  simp only [p3Fn0_t1_0_size, show 187 + i - 160 = 27 + i by omega]
  unfold p3Fn0_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_2_size]; omega)]
  unfold p3Fn0_t0_2
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c4]; omega)]
  simp only [p3Fn0_sz_c4, show 27 + i - 27 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c6 (i : Nat) (hi : i < 40) :
    p3FnOps_0[188 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c6[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_0_size]; omega)]
  simp only [p3Fn0_t1_0_size, show 188 + i - 160 = 28 + i by omega]
  unfold p3Fn0_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_2_size]; omega)]
  simp only [p3Fn0_t0_2_size, show 28 + i - 28 = 0 + i by omega]
  unfold p3Fn0_t0_3
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c6]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c7 (i : Nat) (hi : i < 17) :
    p3FnOps_0[228 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c7[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_left (by rw [p3Fn0_t2_0_size]; omega)]
  unfold p3Fn0_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_0_size]; omega)]
  simp only [p3Fn0_t1_0_size, show 228 + i - 160 = 68 + i by omega]
  unfold p3Fn0_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_2_size]; omega)]
  simp only [p3Fn0_t0_2_size, show 68 + i - 28 = 40 + i by omega]
  unfold p3Fn0_t0_3
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c6]; omega)]
  simp only [p3Fn0_sz_c6, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c8 (i : Nat) (hi : i < 6) :
    p3FnOps_0[245 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c8[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 245 + i - 245 = 0 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_2_size]; omega)]
  unfold p3Fn0_t1_2
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_4_size]; omega)]
  unfold p3Fn0_t0_4
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c8]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c9 (i : Nat) (hi : i < 6) :
    p3FnOps_0[251 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c9[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 251 + i - 245 = 6 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_2_size]; omega)]
  unfold p3Fn0_t1_2
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_4_size]; omega)]
  unfold p3Fn0_t0_4
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c8]; omega)]
  simp only [p3Fn0_sz_c8, show 6 + i - 6 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c10 (i : Nat) (hi : i < 6) :
    p3FnOps_0[257 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c10[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 257 + i - 245 = 12 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_2_size]; omega)]
  unfold p3Fn0_t1_2
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_4_size]; omega)]
  simp only [p3Fn0_t0_4_size, show 12 + i - 12 = 0 + i by omega]
  unfold p3Fn0_t0_5
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c10]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c11 (i : Nat) (hi : i < 6) :
    p3FnOps_0[263 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c11[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 263 + i - 245 = 18 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn0_t1_2_size]; omega)]
  unfold p3Fn0_t1_2
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_4_size]; omega)]
  simp only [p3Fn0_t0_4_size, show 18 + i - 12 = 6 + i by omega]
  unfold p3Fn0_t0_5
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c10]; omega)]
  simp only [p3Fn0_sz_c10, show 6 + i - 6 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c12 (i : Nat) (hi : i < 6) :
    p3FnOps_0[269 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c12[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 269 + i - 245 = 24 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_2_size]; omega)]
  simp only [p3Fn0_t1_2_size, show 24 + i - 24 = 0 + i by omega]
  unfold p3Fn0_t1_3
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_6_size]; omega)]
  unfold p3Fn0_t0_6
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c12]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c13 (i : Nat) (hi : i < 6) :
    p3FnOps_0[275 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c13[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 275 + i - 245 = 30 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_2_size]; omega)]
  simp only [p3Fn0_t1_2_size, show 30 + i - 24 = 6 + i by omega]
  unfold p3Fn0_t1_3
  rw [Array.getElem_append_left (by rw [p3Fn0_t0_6_size]; omega)]
  unfold p3Fn0_t0_6
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c12]; omega)]
  simp only [p3Fn0_sz_c12, show 6 + i - 6 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c14 (i : Nat) (hi : i < 40) :
    p3FnOps_0[281 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c14[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 281 + i - 245 = 36 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_2_size]; omega)]
  simp only [p3Fn0_t1_2_size, show 36 + i - 24 = 12 + i by omega]
  unfold p3Fn0_t1_3
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_6_size]; omega)]
  simp only [p3Fn0_t0_6_size, show 12 + i - 12 = 0 + i by omega]
  unfold p3Fn0_t0_7
  rw [Array.getElem_append_left (by rw [p3Fn0_sz_c14]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn0_op_c15 (i : Nat) (hi : i < 5) :
    p3FnOps_0[321 + i]'(by rw [p3FnOps_0_size]; omega) = p3Fn0_c15[i]'hi := by
  unfold p3FnOps_0
  rw [Array.getElem_append_right (by rw [p3Fn0_t2_0_size]; omega)]
  simp only [p3Fn0_t2_0_size, show 321 + i - 245 = 76 + i by omega]
  unfold p3Fn0_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn0_t1_2_size]; omega)]
  simp only [p3Fn0_t1_2_size, show 76 + i - 24 = 52 + i by omega]
  unfold p3Fn0_t1_3
  rw [Array.getElem_append_right (by rw [p3Fn0_t0_6_size]; omega)]
  simp only [p3Fn0_t0_6_size, show 52 + i - 12 = 40 + i by omega]
  unfold p3Fn0_t0_7
  rw [Array.getElem_append_right (by rw [p3Fn0_sz_c14]; omega)]
  simp only [p3Fn0_sz_c14, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn1_c0 : Array Opcode := #[.opDepth, .opSmallInt 1, .opNumEqualVerify, .opSize, .push (.direct 2) (ByteArray.mk #[0x4b, 0x26]), .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke, .opSmallInt 3, .opPick, .opTxOutputCount, .opDup, .opSmallInt 4, .opNum2Bin, .opSwap, .push .op0 ByteArray.empty, .opBegin, .opDup, .opOutputValue, .opSmallInt 8, .opNum2Bin, .opOver, .opOutputTokenCategory, .opSize, .opSmallInt 1, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenCommitment, .opSize, .opSmallInt 2, .opNum2Bin, .opSwap, .opCat, .opCat, .opOver, .opOutputTokenAmount, .opSmallInt 8]
private def p3Fn1_b0 : List UInt8 := [0x74, 0x51, 0x9d, 0x82, 0x02, 0x4b, 0x26, 0x9d, 0x01, 0x43, 0x8a, 0x53, 0x79, 0xc4, 0x76, 0x54, 0x80, 0x7c, 0x00, 0x65, 0x76, 0xcc, 0x58, 0x80, 0x78, 0xd1, 0x82, 0x51, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd2, 0x82, 0x52, 0x80, 0x7c, 0x7e, 0x7e, 0x78, 0xd3, 0x58]
theorem p3Fn1_sz_c0 : p3Fn1_c0.size = 40 := rfl
private theorem p3Fn1_enc_c0 : p3Fn1_b0 = (p3Fn1_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c0 : p3Fn1_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c1 : Array Opcode := #[.opNum2Bin, .opCat, .opOver, .opOutputBytecode, .opSize, .opSmallInt 4, .opNum2Bin, .opSwap, .opCat, .opCat, .opSmallInt 3, .opRoll, .opSwap, .opCat, .opRot, .opRot, .op1Add, .op2Dup, .opNumEqual, .opUntil, .opDrop, .opDrop, .opSha256, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opSmallInt 7, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap]
private def p3Fn1_b1 : List UInt8 := [0x80, 0x7e, 0x78, 0xcd, 0x82, 0x54, 0x80, 0x7c, 0x7e, 0x7e, 0x53, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b, 0x8b, 0x6e, 0x9c, 0x66, 0x75, 0x75, 0xa8, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x57, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c]
theorem p3Fn1_sz_c1 : p3Fn1_c1.size = 40 := rfl
private theorem p3Fn1_enc_c1 : p3Fn1_b1 = (p3Fn1_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c1 : p3Fn1_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .opCat, .opEqualVerify, .opSmallInt 9, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x31]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 9) (ByteArray.mk #[0x72, 0xd9, 0xfe, 0x8b, 0xd7, 0x2a, 0x8f, 0x9d, 0x00]), .opSmallInt 9]
private def p3Fn1_b2 : List UInt8 := [0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x01, 0x00, 0x7e, 0x7c, 0x7e, 0x88, 0x59, 0x7a, 0x58, 0x7a, 0x54, 0x7a, 0x58, 0x7a, 0x55, 0x7a, 0x59, 0x01, 0x31, 0x8a, 0x75, 0x01, 0x19, 0x79, 0x01, 0x19, 0x79, 0x01, 0x19, 0x79, 0x01, 0x2c, 0x8a, 0x01, 0x22, 0x79, 0x01, 0x22, 0x79, 0x01, 0x22, 0x79, 0x09, 0x72, 0xd9, 0xfe, 0x8b, 0xd7, 0x2a, 0x8f, 0x9d, 0x00, 0x59]
theorem p3Fn1_sz_c2 : p3Fn1_c2.size = 40 := rfl
private theorem p3Fn1_enc_c2 : p3Fn1_b2 = (p3Fn1_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c2 : p3Fn1_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c3 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x1a]), .opBegin, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x14]), .opBegin, .push (.direct 1) (ByteArray.mk #[0x44]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x30]), .opBegin]
private def p3Fn1_b3 : List UInt8 := [0x8a, 0x01, 0x2c, 0x8a, 0x01, 0x33, 0x79, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x51, 0x00, 0x00, 0x01, 0x32, 0x79, 0x01, 0x32, 0x79, 0x01, 0x32, 0x79, 0x5c, 0x7a, 0x01, 0x1a, 0x65, 0x01, 0x2a, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x01, 0x14, 0x65, 0x01, 0x44, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x01, 0x30, 0x65]
theorem p3Fn1_sz_c3 : p3Fn1_c3.size = 40 := rfl
private theorem p3Fn1_enc_c3 : p3Fn1_b3 = (p3Fn1_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c3 : p3Fn1_c3.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c4 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .push .op0 ByteArray.empty, .opEqualVerify, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x11]), .opBegin, .opDup, .push (.direct 1) (ByteArray.mk #[0x19]), .opAdd, .opRoll, .opSmallInt 3, .opNum2Bin, .opRot, .opSwap, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x1e]), .opBegin, .opDup, .op1Add, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit]
private def p3Fn1_b4 : List UInt8 := [0x01, 0x2a, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x00, 0x88, 0x55, 0x01, 0x16, 0x8a, 0x00, 0x01, 0x11, 0x65, 0x76, 0x01, 0x19, 0x93, 0x7a, 0x53, 0x80, 0x7b, 0x7c, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x01, 0x1e, 0x65, 0x76, 0x8b, 0x7a, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x59, 0x80, 0x58, 0x7f]
theorem p3Fn1_sz_c4 : p3Fn1_c4.size = 40 := rfl
private theorem p3Fn1_enc_c4 : p3Fn1_b4 = (p3Fn1_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c4 : p3Fn1_c4.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c5 : Array Opcode := #[.opDrop, .opRot, .opSwap, .opCat, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 12, .opRoll, .opEqualVerify, .opSmallInt 4, .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 1, .opSmallInt 3, .opInvoke, .opSmallInt 4, .opInvoke, .opSmallInt 2, .opPick, .opBoolOr, .opOver, .opBoolOr, .opVerify, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opSmallInt 5]
private def p3Fn1_b5 : List UInt8 := [0x75, 0x7b, 0x7c, 0x7e, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x5c, 0x7a, 0x88, 0x54, 0x8a, 0x55, 0x01, 0x26, 0x8a, 0x54, 0x8a, 0x55, 0x01, 0x26, 0x8a, 0x52, 0x79, 0x51, 0x53, 0x8a, 0x54, 0x8a, 0x52, 0x79, 0x9b, 0x78, 0x9b, 0x69, 0x55, 0x01, 0x38, 0x8a, 0x55]
theorem p3Fn1_sz_c5 : p3Fn1_c5.size = 40 := rfl
private theorem p3Fn1_enc_c5 : p3Fn1_b5 = (p3Fn1_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c5 : p3Fn1_c5.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c6 : Array Opcode := #[.opPick, .opBoolOr, .opSmallInt 4, .opPick, .opBoolOr, .opVerify, .opSmallInt 11, .opPick, .opSmallInt 1, .opSmallInt 3, .opInvoke, .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x3e]), .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 3, .opPick, .opSmallInt 16, .opPick, .opSmallInt 16, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 1]
private def p3Fn1_b6 : List UInt8 := [0x79, 0x9b, 0x54, 0x79, 0x9b, 0x69, 0x5b, 0x79, 0x51, 0x53, 0x8a, 0x5c, 0x7a, 0x01, 0x3e, 0x8a, 0x5d, 0x79, 0x5d, 0x79, 0x53, 0x79, 0x60, 0x79, 0x60, 0x79, 0x51, 0x8a, 0x57, 0x79, 0x57, 0x79, 0x57, 0x79, 0x56, 0x79, 0x01, 0x13, 0x79, 0x01, 0x13, 0x79, 0x51]
theorem p3Fn1_sz_c6 : p3Fn1_c6.size = 40 := rfl
private theorem p3Fn1_enc_c6 : p3Fn1_b6 = (p3Fn1_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c6 : p3Fn1_c6.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c7 : Array Opcode := #[.opInvoke, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opRoll, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x17]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x17]), .opRoll, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 6) (ByteArray.mk #[0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f]), .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke]
private def p3Fn1_b7 : List UInt8 := [0x8a, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x7a, 0x01, 0x15, 0x79, 0x01, 0x15, 0x79, 0x51, 0x8a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x5c, 0x7a, 0x01, 0x17, 0x7a, 0x01, 0x17, 0x7a, 0x51, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x06, 0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f, 0x59, 0x8a, 0x01, 0x12, 0x8a]
theorem p3Fn1_sz_c7 : p3Fn1_c7.size = 40 := rfl
private theorem p3Fn1_enc_c7 : p3Fn1_b7 = (p3Fn1_c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c7 : p3Fn1_c7.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c8 : Array Opcode := #[.push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 5, .opBegin, .push (.direct 1) (ByteArray.mk #[0x46]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 5, .opRoll, .opDrop, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .push (.direct 75) (ByteArray.mk #[0x64, 0x08, 0x71, 0x09, 0x64, 0x09, 0x71, 0x1a, 0x64, 0x12, 0x6f, 0x0a, 0x71, 0x16, 0x6e, 0x0a, 0x70, 0x1b, 0x71, 0x2c, 0x71, 0x02, 0x64, 0x13, 0x6f, 0x0b, 0x71, 0x16, 0x6e, 0x0b, 0x70, 0x1c, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x14, 0x6f, 0x0c, 0x71, 0x16, 0x6e, 0x0c, 0x70, 0x1d, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x15, 0x6f, 0x0d, 0x71, 0x16, 0x6e, 0x0d, 0x70, 0x1e, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0a, 0x6f, 0x12, 0x71, 0x16, 0x6e, 0x12]), .opSmallInt 2, .opInvoke, .push (.direct 75) (ByteArray.mk #[0x70, 0x1f, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0b, 0x6f, 0x13, 0x71, 0x16, 0x6e, 0x13, 0x70, 0x20, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0c, 0x6f, 0x14, 0x71, 0x16, 0x6e, 0x14, 0x70, 0x21, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0d, 0x6f, 0x15, 0x71, 0x16, 0x6e, 0x15, 0x70, 0x22, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x09, 0x71, 0x16, 0x66, 0x01, 0x70, 0x16, 0x6b, 0x71, 0x05, 0x68, 0x71, 0x02, 0x66, 0x01, 0x70, 0x1a, 0x71, 0x06, 0x68, 0x71, 0x02]), .opSmallInt 2, .opInvoke]
private def p3Fn1_b8 : List UInt8 := [0x00, 0x00, 0x55, 0x65, 0x01, 0x46, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x55, 0x7a, 0x75, 0x54, 0x7a, 0x75, 0x53, 0x01, 0x3a, 0x8a, 0x01, 0x1c, 0x79, 0x02, 0x90, 0x00, 0x01, 0x13, 0x8a, 0x01, 0x4f, 0x79, 0x02, 0x70, 0x02, 0x01, 0x13, 0x8a, 0x4b, 0x64, 0x08, 0x71, 0x09, 0x64, 0x09, 0x71, 0x1a, 0x64, 0x12, 0x6f, 0x0a, 0x71, 0x16, 0x6e, 0x0a, 0x70, 0x1b, 0x71, 0x2c, 0x71, 0x02, 0x64, 0x13, 0x6f, 0x0b, 0x71, 0x16, 0x6e, 0x0b, 0x70, 0x1c, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x14, 0x6f, 0x0c, 0x71, 0x16, 0x6e, 0x0c, 0x70, 0x1d, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x15, 0x6f, 0x0d, 0x71, 0x16, 0x6e, 0x0d, 0x70, 0x1e, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0a, 0x6f, 0x12, 0x71, 0x16, 0x6e, 0x12, 0x52, 0x8a, 0x4b, 0x70, 0x1f, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0b, 0x6f, 0x13, 0x71, 0x16, 0x6e, 0x13, 0x70, 0x20, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0c, 0x6f, 0x14, 0x71, 0x16, 0x6e, 0x14, 0x70, 0x21, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x0d, 0x6f, 0x15, 0x71, 0x16, 0x6e, 0x15, 0x70, 0x22, 0x71, 0x2c, 0x68, 0x71, 0x02, 0x64, 0x09, 0x71, 0x16, 0x66, 0x01, 0x70, 0x16, 0x6b, 0x71, 0x05, 0x68, 0x71, 0x02, 0x66, 0x01, 0x70, 0x1a, 0x71, 0x06, 0x68, 0x71, 0x02, 0x52, 0x8a]
theorem p3Fn1_sz_c8 : p3Fn1_c8.size = 35 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn1_enc_c8 : p3Fn1_b8 = (p3Fn1_c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c8 : p3Fn1_c8.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c9 : Array Opcode := #[.push (.direct 74) (ByteArray.mk #[0x66, 0x01, 0x6f, 0x09, 0x71, 0x1a, 0x70, 0x2b, 0x71, 0x08, 0x68, 0x71, 0x02, 0x64, 0x2d, 0x71, 0x16, 0x71, 0x05, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x0e, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x0f, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x10, 0x68, 0x71, 0x02, 0x67, 0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76, 0x70, 0x11, 0x71, 0x06, 0x68, 0x71, 0x02, 0x65, 0x01, 0x70, 0x0a, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x02, 0x70, 0x0b]), .opSmallInt 2, .opInvoke, .push (.direct 75) (ByteArray.mk #[0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x03, 0x70, 0x0c, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x04, 0x70, 0x0d, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x67, 0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x70, 0x0a, 0x71, 0x07, 0x68, 0x71, 0x02, 0x67, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x70, 0x0b, 0x71, 0x07, 0x68, 0x71, 0x02, 0x67, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x70, 0x0c, 0x71, 0x07, 0x68]), .opSmallInt 2, .opInvoke, .push (.direct 51) (ByteArray.mk #[0x71, 0x02, 0x67, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x70, 0x0d, 0x71, 0x07, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x12, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x13, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x14, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x15, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x16, 0x68]), .opSmallInt 2, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 6, .opBegin, .opNip, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]
private def p3Fn1_b9 : List UInt8 := [0x4a, 0x66, 0x01, 0x6f, 0x09, 0x71, 0x1a, 0x70, 0x2b, 0x71, 0x08, 0x68, 0x71, 0x02, 0x64, 0x2d, 0x71, 0x16, 0x71, 0x05, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x0e, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x0f, 0x68, 0x71, 0x02, 0x64, 0x06, 0x71, 0x10, 0x68, 0x71, 0x02, 0x67, 0x31, 0x30, 0x76, 0x66, 0x6e, 0x2e, 0x63, 0x76, 0x70, 0x11, 0x71, 0x06, 0x68, 0x71, 0x02, 0x65, 0x01, 0x70, 0x0a, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x02, 0x70, 0x0b, 0x52, 0x8a, 0x4b, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x03, 0x70, 0x0c, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x65, 0x04, 0x70, 0x0d, 0x71, 0x2d, 0x71, 0x05, 0x68, 0x71, 0x02, 0x67, 0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x70, 0x0a, 0x71, 0x07, 0x68, 0x71, 0x02, 0x67, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x70, 0x0b, 0x71, 0x07, 0x68, 0x71, 0x02, 0x67, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x70, 0x0c, 0x71, 0x07, 0x68, 0x52, 0x8a, 0x33, 0x71, 0x02, 0x67, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x70, 0x0d, 0x71, 0x07, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x12, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x13, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x14, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x15, 0x68, 0x71, 0x02, 0x64, 0x07, 0x71, 0x16, 0x68, 0x52, 0x8a, 0x6b, 0x6b, 0x6b, 0x56, 0x65, 0x77, 0x8c, 0x76, 0x91, 0x66, 0x75]
theorem p3Fn1_sz_c9 : p3Fn1_c9.size = 20 := rfl
set_option maxHeartbeats 800000 in
private theorem p3Fn1_enc_c9 : p3Fn1_b9 = (p3Fn1_c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c9 : p3Fn1_c9.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c10 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opFromAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x6f]), .opBegin, .opNip, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInputBytecode, .opSize, .push (.direct 1) (ByteArray.mk #[0x19]), .opSub, .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opEqualVerify, .opSmallInt 11, .opInvoke, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 9) (ByteArray.mk #[0xc1, 0x01, 0xc6, 0x87, 0xf8, 0x49, 0x28, 0xfe, 0x00]), .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15])]
private def p3Fn1_b10 : List UInt8 := [0x6c, 0x6c, 0x6c, 0x6b, 0x6b, 0x6b, 0x01, 0x6f, 0x65, 0x77, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6c, 0x6c, 0x6c, 0x51, 0xca, 0x82, 0x01, 0x19, 0x94, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x01, 0x18, 0x88, 0x5b, 0x8a, 0x51, 0x00, 0x00, 0x09, 0xc1, 0x01, 0xc6, 0x87, 0xf8, 0x49, 0x28, 0xfe, 0x00, 0x01, 0x15, 0x79, 0x01, 0x15, 0x79, 0x01, 0x15]
theorem p3Fn1_sz_c10 : p3Fn1_c10.size = 40 := rfl
private theorem p3Fn1_enc_c10 : p3Fn1_b10 = (p3Fn1_c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c10 : p3Fn1_c10.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c11 : Array Opcode := #[.opPick, .opSmallInt 7, .opBegin, .push (.direct 1) (ByteArray.mk #[0x4d]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 6, .opRoll, .opToAltStack, .opSmallInt 5, .opRoll, .opToAltStack, .opSmallInt 4, .opRoll, .opToAltStack, .opSmallInt 3, .opRoll, .opDrop, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 9) (ByteArray.mk #[0x79, 0x46, 0xb4, 0x11, 0x01, 0xc0, 0x01, 0xc6, 0x00]), .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 2) (ByteArray.mk #[0x50, 0x04]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x38, 0x04]), .opSplit, .opDrop, .opSmallInt 8, .opBegin, .push (.direct 1) (ByteArray.mk #[0x4c]), .opInvoke]
private def p3Fn1_b11 : List UInt8 := [0x79, 0x57, 0x65, 0x01, 0x4d, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x56, 0x7a, 0x6b, 0x55, 0x7a, 0x6b, 0x54, 0x7a, 0x6b, 0x53, 0x7a, 0x75, 0x00, 0x00, 0x00, 0x51, 0x00, 0x00, 0x09, 0x79, 0x46, 0xb4, 0x11, 0x01, 0xc0, 0x01, 0xc6, 0x00, 0x01, 0x23, 0x79, 0x02, 0x50, 0x04, 0x7f, 0x77, 0x02, 0x38, 0x04, 0x7f, 0x75, 0x58, 0x65, 0x01, 0x4c, 0x8a]
theorem p3Fn1_sz_c11 : p3Fn1_c11.size = 40 := rfl
private theorem p3Fn1_enc_c11 : p3Fn1_b11 = (p3Fn1_c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c11 : p3Fn1_c11.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c12 : Array Opcode := #[.opDup, .opNot, .opUntil, .opDrop, .push .op0 ByteArray.empty, .opEqualVerify, .opSmallInt 9, .opRoll, .opDrop, .opSmallInt 8, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop, .opRot, .opDrop, .opNip, .opDrop, .push (.direct 1) (ByteArray.mk #[0x14]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x13]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x12]), .opRoll, .opDrop, .push (.direct 8) (ByteArray.mk #[0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x1f]), .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll]
private def p3Fn1_b12 : List UInt8 := [0x76, 0x91, 0x66, 0x75, 0x00, 0x88, 0x59, 0x7a, 0x75, 0x58, 0x7a, 0x75, 0x57, 0x7a, 0x75, 0x53, 0x7a, 0x75, 0x7b, 0x75, 0x77, 0x75, 0x01, 0x14, 0x7a, 0x75, 0x01, 0x13, 0x7a, 0x75, 0x01, 0x12, 0x7a, 0x75, 0x08, 0x00, 0x00, 0x00, 0xe0, 0xff, 0xff, 0xff, 0x1f, 0x59, 0x8a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a]
theorem p3Fn1_sz_c12 : p3Fn1_c12.size = 40 := rfl
private theorem p3Fn1_enc_c12 : p3Fn1_b12 = (p3Fn1_c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c12 : p3Fn1_c12.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c13 : Array Opcode := #[.opSmallInt 1, .opInvoke, .opSmallInt 14, .opRoll, .opSmallInt 14, .opRoll, .opSmallInt 14, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 14, .opPick, .opSmallInt 14, .opPick, .opSmallInt 14, .opPick, .opSmallInt 5, .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 10, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3d]), .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll]
private def p3Fn1_b13 : List UInt8 := [0x51, 0x8a, 0x5e, 0x7a, 0x5e, 0x7a, 0x5e, 0x7a, 0x51, 0x8a, 0x5e, 0x79, 0x5e, 0x79, 0x5e, 0x79, 0x55, 0x8a, 0x55, 0x8a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a, 0x01, 0x3d, 0x8a, 0x5a, 0x8a, 0x01, 0x3d, 0x8a, 0x51, 0x8a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a]
theorem p3Fn1_sz_c13 : p3Fn1_c13.size = 40 := rfl
private theorem p3Fn1_enc_c13 : p3Fn1_b13 = (p3Fn1_c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c13 : p3Fn1_c13.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_c14 : Array Opcode := #[.opSmallInt 10, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 16, .opInvoke, .opRot, .opSmallInt 5, .opRoll, .opNumEqualVerify, .opSwap, .opSmallInt 3, .opRoll, .opNumEqualVerify, .opNumEqualVerify, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def p3Fn1_b14 : List UInt8 := [0x5a, 0x8a, 0x51, 0x8a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x60, 0x8a, 0x7b, 0x55, 0x7a, 0x9d, 0x7c, 0x53, 0x7a, 0x9d, 0x9d, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]
theorem p3Fn1_sz_c14 : p3Fn1_c14.size = 27 := rfl
private theorem p3Fn1_enc_c14 : p3Fn1_b14 = (p3Fn1_c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn1_val_c14 : p3Fn1_c14.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn1_t0_0 : Array Opcode := p3Fn1_c0 ++ p3Fn1_c1
theorem p3Fn1_t0_0_size : p3Fn1_t0_0.size = 80 := by simp [p3Fn1_t0_0, Array.size_append, p3Fn1_sz_c0, p3Fn1_sz_c1]
def p3Fn1_t0_1 : Array Opcode := p3Fn1_c2 ++ p3Fn1_c3
theorem p3Fn1_t0_1_size : p3Fn1_t0_1.size = 80 := by simp [p3Fn1_t0_1, Array.size_append, p3Fn1_sz_c2, p3Fn1_sz_c3]
def p3Fn1_t0_2 : Array Opcode := p3Fn1_c4 ++ p3Fn1_c5
theorem p3Fn1_t0_2_size : p3Fn1_t0_2.size = 80 := by simp [p3Fn1_t0_2, Array.size_append, p3Fn1_sz_c4, p3Fn1_sz_c5]
def p3Fn1_t0_3 : Array Opcode := p3Fn1_c6 ++ p3Fn1_c7
theorem p3Fn1_t0_3_size : p3Fn1_t0_3.size = 80 := by simp [p3Fn1_t0_3, Array.size_append, p3Fn1_sz_c6, p3Fn1_sz_c7]
def p3Fn1_t0_4 : Array Opcode := p3Fn1_c8 ++ p3Fn1_c9
theorem p3Fn1_t0_4_size : p3Fn1_t0_4.size = 55 := by simp [p3Fn1_t0_4, Array.size_append, p3Fn1_sz_c8, p3Fn1_sz_c9]
def p3Fn1_t0_5 : Array Opcode := p3Fn1_c10 ++ p3Fn1_c11
theorem p3Fn1_t0_5_size : p3Fn1_t0_5.size = 80 := by simp [p3Fn1_t0_5, Array.size_append, p3Fn1_sz_c10, p3Fn1_sz_c11]
def p3Fn1_t0_6 : Array Opcode := p3Fn1_c12 ++ p3Fn1_c13
theorem p3Fn1_t0_6_size : p3Fn1_t0_6.size = 80 := by simp [p3Fn1_t0_6, Array.size_append, p3Fn1_sz_c12, p3Fn1_sz_c13]
def p3Fn1_t1_0 : Array Opcode := p3Fn1_t0_0 ++ p3Fn1_t0_1
theorem p3Fn1_t1_0_size : p3Fn1_t1_0.size = 160 := by simp [p3Fn1_t1_0, Array.size_append, p3Fn1_t0_0_size, p3Fn1_t0_1_size]
def p3Fn1_t1_1 : Array Opcode := p3Fn1_t0_2 ++ p3Fn1_t0_3
theorem p3Fn1_t1_1_size : p3Fn1_t1_1.size = 160 := by simp [p3Fn1_t1_1, Array.size_append, p3Fn1_t0_2_size, p3Fn1_t0_3_size]
def p3Fn1_t1_2 : Array Opcode := p3Fn1_t0_4 ++ p3Fn1_t0_5
theorem p3Fn1_t1_2_size : p3Fn1_t1_2.size = 135 := by simp [p3Fn1_t1_2, Array.size_append, p3Fn1_t0_4_size, p3Fn1_t0_5_size]
def p3Fn1_t1_3 : Array Opcode := p3Fn1_t0_6 ++ p3Fn1_c14
theorem p3Fn1_t1_3_size : p3Fn1_t1_3.size = 107 := by simp [p3Fn1_t1_3, Array.size_append, p3Fn1_t0_6_size, p3Fn1_sz_c14]
def p3Fn1_t2_0 : Array Opcode := p3Fn1_t1_0 ++ p3Fn1_t1_1
theorem p3Fn1_t2_0_size : p3Fn1_t2_0.size = 320 := by simp [p3Fn1_t2_0, Array.size_append, p3Fn1_t1_0_size, p3Fn1_t1_1_size]
def p3Fn1_t2_1 : Array Opcode := p3Fn1_t1_2 ++ p3Fn1_t1_3
theorem p3Fn1_t2_1_size : p3Fn1_t2_1.size = 242 := by simp [p3Fn1_t2_1, Array.size_append, p3Fn1_t1_2_size, p3Fn1_t1_3_size]
def p3FnOps_1 : Array Opcode := p3Fn1_t2_0 ++ p3Fn1_t2_1
theorem p3FnOps_1_size : p3FnOps_1.size = 562 := by simp [p3FnOps_1, Array.size_append, p3Fn1_t2_0_size, p3Fn1_t2_1_size]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_1 : decodeBytecode p3FnBody_1 = some p3FnOps_1 := by
  apply decode_of_chunks_eq p3FnBody_1 p3FnOps_1
    [p3Fn1_b0, p3Fn1_b1, p3Fn1_b2, p3Fn1_b3, p3Fn1_b4, p3Fn1_b5, p3Fn1_b6, p3Fn1_b7, p3Fn1_b8, p3Fn1_b9, p3Fn1_b10, p3Fn1_b11, p3Fn1_b12, p3Fn1_b13, p3Fn1_b14]
    [p3Fn1_c0, p3Fn1_c1, p3Fn1_c2, p3Fn1_c3, p3Fn1_c4, p3Fn1_c5, p3Fn1_c6, p3Fn1_c7, p3Fn1_c8, p3Fn1_c9, p3Fn1_c10, p3Fn1_c11, p3Fn1_c12, p3Fn1_c13, p3Fn1_c14]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_1.data.toList [] [] [p3Fn1_b0, p3Fn1_b1, p3Fn1_b2, p3Fn1_b3, p3Fn1_b4, p3Fn1_b5, p3Fn1_b6, p3Fn1_b7, p3Fn1_b8, p3Fn1_b9, p3Fn1_b10, p3Fn1_b11, p3Fn1_b12, p3Fn1_b13, p3Fn1_b14] (by decide)
    simpa using h
  · simp only [p3Fn1_t0_0, p3Fn1_t0_1, p3Fn1_t0_2, p3Fn1_t0_3, p3Fn1_t0_4, p3Fn1_t0_5, p3Fn1_t0_6, p3Fn1_t1_0, p3Fn1_t1_1, p3Fn1_t1_2, p3Fn1_t1_3, p3Fn1_t2_0, p3Fn1_t2_1, p3FnOps_1, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn1_enc_c0
    · exact p3Fn1_enc_c1
    · exact p3Fn1_enc_c2
    · exact p3Fn1_enc_c3
    · exact p3Fn1_enc_c4
    · exact p3Fn1_enc_c5
    · exact p3Fn1_enc_c6
    · exact p3Fn1_enc_c7
    · exact p3Fn1_enc_c8
    · exact p3Fn1_enc_c9
    · exact p3Fn1_enc_c10
    · exact p3Fn1_enc_c11
    · exact p3Fn1_enc_c12
    · exact p3Fn1_enc_c13
    · exact p3Fn1_enc_c14
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn1_val_c0
    · exact p3Fn1_val_c1
    · exact p3Fn1_val_c2
    · exact p3Fn1_val_c3
    · exact p3Fn1_val_c4
    · exact p3Fn1_val_c5
    · exact p3Fn1_val_c6
    · exact p3Fn1_val_c7
    · exact p3Fn1_val_c8
    · exact p3Fn1_val_c9
    · exact p3Fn1_val_c10
    · exact p3Fn1_val_c11
    · exact p3Fn1_val_c12
    · exact p3Fn1_val_c13
    · exact p3Fn1_val_c14
theorem p3Fn1_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_1[0 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c0[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_0_size]; omega)]
  unfold p3Fn1_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_0_size]; omega)]
  unfold p3Fn1_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_1[40 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c1[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_0_size]; omega)]
  unfold p3Fn1_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_0_size]; omega)]
  unfold p3Fn1_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c0]; omega)]
  simp only [p3Fn1_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c2 (i : Nat) (hi : i < 40) :
    p3FnOps_1[80 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c2[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_0_size]; omega)]
  unfold p3Fn1_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_0_size]; omega)]
  simp only [p3Fn1_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn1_t0_1
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c3 (i : Nat) (hi : i < 40) :
    p3FnOps_1[120 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c3[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_0_size]; omega)]
  unfold p3Fn1_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_0_size]; omega)]
  simp only [p3Fn1_t0_0_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn1_t0_1
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c2]; omega)]
  simp only [p3Fn1_sz_c2, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c4 (i : Nat) (hi : i < 40) :
    p3FnOps_1[160 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c4[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_0_size]; omega)]
  simp only [p3Fn1_t1_0_size, show 160 + i - 160 = 0 + i by omega]
  unfold p3Fn1_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_2_size]; omega)]
  unfold p3Fn1_t0_2
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c5 (i : Nat) (hi : i < 40) :
    p3FnOps_1[200 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c5[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_0_size]; omega)]
  simp only [p3Fn1_t1_0_size, show 200 + i - 160 = 40 + i by omega]
  unfold p3Fn1_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_2_size]; omega)]
  unfold p3Fn1_t0_2
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c4]; omega)]
  simp only [p3Fn1_sz_c4, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c6 (i : Nat) (hi : i < 40) :
    p3FnOps_1[240 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c6[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_0_size]; omega)]
  simp only [p3Fn1_t1_0_size, show 240 + i - 160 = 80 + i by omega]
  unfold p3Fn1_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_2_size]; omega)]
  simp only [p3Fn1_t0_2_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn1_t0_3
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c6]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c7 (i : Nat) (hi : i < 40) :
    p3FnOps_1[280 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c7[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t2_0_size]; omega)]
  unfold p3Fn1_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_0_size]; omega)]
  simp only [p3Fn1_t1_0_size, show 280 + i - 160 = 120 + i by omega]
  unfold p3Fn1_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_2_size]; omega)]
  simp only [p3Fn1_t0_2_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn1_t0_3
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c6]; omega)]
  simp only [p3Fn1_sz_c6, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c8 (i : Nat) (hi : i < 35) :
    p3FnOps_1[320 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c8[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 320 + i - 320 = 0 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_2_size]; omega)]
  unfold p3Fn1_t1_2
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_4_size]; omega)]
  unfold p3Fn1_t0_4
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c8]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c9 (i : Nat) (hi : i < 20) :
    p3FnOps_1[355 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c9[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 355 + i - 320 = 35 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_2_size]; omega)]
  unfold p3Fn1_t1_2
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_4_size]; omega)]
  unfold p3Fn1_t0_4
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c8]; omega)]
  simp only [p3Fn1_sz_c8, show 35 + i - 35 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c10 (i : Nat) (hi : i < 40) :
    p3FnOps_1[375 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c10[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 375 + i - 320 = 55 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_2_size]; omega)]
  unfold p3Fn1_t1_2
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_4_size]; omega)]
  simp only [p3Fn1_t0_4_size, show 55 + i - 55 = 0 + i by omega]
  unfold p3Fn1_t0_5
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c10]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c11 (i : Nat) (hi : i < 40) :
    p3FnOps_1[415 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c11[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 415 + i - 320 = 95 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn1_t1_2_size]; omega)]
  unfold p3Fn1_t1_2
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_4_size]; omega)]
  simp only [p3Fn1_t0_4_size, show 95 + i - 55 = 40 + i by omega]
  unfold p3Fn1_t0_5
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c10]; omega)]
  simp only [p3Fn1_sz_c10, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c12 (i : Nat) (hi : i < 40) :
    p3FnOps_1[455 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c12[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 455 + i - 320 = 135 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_2_size]; omega)]
  simp only [p3Fn1_t1_2_size, show 135 + i - 135 = 0 + i by omega]
  unfold p3Fn1_t1_3
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_6_size]; omega)]
  unfold p3Fn1_t0_6
  rw [Array.getElem_append_left (by rw [p3Fn1_sz_c12]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c13 (i : Nat) (hi : i < 40) :
    p3FnOps_1[495 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c13[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 495 + i - 320 = 175 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_2_size]; omega)]
  simp only [p3Fn1_t1_2_size, show 175 + i - 135 = 40 + i by omega]
  unfold p3Fn1_t1_3
  rw [Array.getElem_append_left (by rw [p3Fn1_t0_6_size]; omega)]
  unfold p3Fn1_t0_6
  rw [Array.getElem_append_right (by rw [p3Fn1_sz_c12]; omega)]
  simp only [p3Fn1_sz_c12, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn1_op_c14 (i : Nat) (hi : i < 27) :
    p3FnOps_1[535 + i]'(by rw [p3FnOps_1_size]; omega) = p3Fn1_c14[i]'hi := by
  unfold p3FnOps_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t2_0_size]; omega)]
  simp only [p3Fn1_t2_0_size, show 535 + i - 320 = 215 + i by omega]
  unfold p3Fn1_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn1_t1_2_size]; omega)]
  simp only [p3Fn1_t1_2_size, show 215 + i - 135 = 80 + i by omega]
  unfold p3Fn1_t1_3
  rw [Array.getElem_append_right (by rw [p3Fn1_t0_6_size]; omega)]
  simp only [p3Fn1_t0_6_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn2_c0 : Array Opcode := #[.opDup, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opSwap, .opSub, .opPick, .opDepth, .op1Sub, .opRoll, .opSize, .push (.direct 2) (ByteArray.mk #[0xf0, 0x0c]), .opNumEqualVerify, .push (.direct 2) (ByteArray.mk #[0x70, 0x04]), .opSplit, .opToAltStack, .opOver, .opSmallInt 4, .opRShiftNum, .opDup, .opSmallInt 16, .opMod, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opSwap, .opSub, .opPick, .opSwap, .opSmallInt 4, .opRShiftNum, .opDup, .opSmallInt 16, .opMod, .push (.direct 1) (ByteArray.mk #[0x75]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opDup, .opSmallInt 16, .opMod, .push (.direct 1) (ByteArray.mk #[0x65]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opDup]
private def p3Fn2_b0 : List UInt8 := [0x76, 0x02, 0x00, 0x01, 0x7c, 0x94, 0x79, 0x74, 0x8c, 0x7a, 0x82, 0x02, 0xf0, 0x0c, 0x9d, 0x02, 0x70, 0x04, 0x7f, 0x6b, 0x78, 0x54, 0x8e, 0x76, 0x60, 0x97, 0x02, 0x84, 0x00, 0x7c, 0x94, 0x79, 0x7c, 0x54, 0x8e, 0x76, 0x60, 0x97, 0x01, 0x75, 0x01, 0x21, 0x8a, 0x76, 0x60, 0x97, 0x01, 0x65, 0x01, 0x21, 0x8a, 0x76]
theorem p3Fn2_sz_c0 : p3Fn2_c0.size = 40 := rfl
private theorem p3Fn2_enc_c0 : p3Fn2_b0 = (p3Fn2_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c0 : p3Fn2_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c1 : Array Opcode := #[.opSmallInt 16, .opMod, .push (.direct 1) (ByteArray.mk #[0x55]), .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x44]), .opSwap, .opSub, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 16, .opMod, .push (.direct 1) (ByteArray.mk #[0x34]), .opSwap, .opSub, .opPick, .opOver, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opSmallInt 7, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .push (.direct 2) (ByteArray.mk #[0xb0, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x02]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x78, 0x01]), .opSplit, .opSmallInt 8, .opPick]
private def p3Fn2_b1 : List UInt8 := [0x60, 0x97, 0x01, 0x55, 0x01, 0x21, 0x8a, 0x01, 0x44, 0x7c, 0x94, 0x79, 0x00, 0x8a, 0x52, 0x79, 0x60, 0x97, 0x01, 0x34, 0x7c, 0x94, 0x79, 0x78, 0x7c, 0x00, 0x8a, 0x76, 0x57, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x53, 0x7a, 0x01, 0x40, 0x7f, 0x02, 0xb0, 0x00, 0x7f, 0x02, 0x00, 0x02, 0x7f, 0x02, 0x78, 0x01, 0x7f, 0x58, 0x79]
theorem p3Fn2_sz_c1 : p3Fn2_c1.size = 40 := rfl
private theorem p3Fn2_enc_c1 : p3Fn2_b1 = (p3Fn2_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c1 : p3Fn2_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c2 : Array Opcode := #[.opSmallInt 4, .opNum2Bin, .opSmallInt 5, .opPick, .opSha256, .opSwap, .opSwap, .opCat, .opSmallInt 4, .opPick, .opSha256, .opSwap, .opSwap, .opCat, .opSmallInt 3, .opPick, .opSha256, .opSwap, .opSwap, .opCat, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop, .opSmallInt 11, .opInvoke, .opSmallInt 10, .opRoll, .push (.direct 2) (ByteArray.mk #[0xa0, 0x00]), .opSplit, .opDrop, .opSmallInt 11, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opToAltStack]
private def p3Fn2_b2 : List UInt8 := [0x54, 0x80, 0x55, 0x79, 0xa8, 0x7c, 0x7c, 0x7e, 0x54, 0x79, 0xa8, 0x7c, 0x7c, 0x7e, 0x53, 0x79, 0xa8, 0x7c, 0x7c, 0x7e, 0x55, 0x7a, 0x01, 0x30, 0x7f, 0x75, 0x5b, 0x8a, 0x5a, 0x7a, 0x02, 0xa0, 0x00, 0x7f, 0x75, 0x5b, 0x8a, 0x01, 0x1d, 0x7a, 0x65, 0x01, 0x30, 0x7f, 0x6b]
theorem p3Fn2_sz_c2 : p3Fn2_c2.size = 40 := rfl
private theorem p3Fn2_enc_c2 : p3Fn2_b2 = (p3Fn2_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c2 : p3Fn2_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c3 : Array Opcode := #[.opSmallInt 11, .opInvoke, .opFromAltStack, .opSmallInt 16, .opSplit, .opNip, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x4b]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opLessThan, .opVerify, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x4a]), .opBegin, .opDup, .opSmallInt 2, .opAdd, .opRoll, .push (.direct 2) (ByteArray.mk #[0xe1, 0x00]), .opPick, .opMul, .opRot, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 4, .opPick, .opSmallInt 5]
private def p3Fn2_b3 : List UInt8 := [0x5b, 0x8a, 0x6c, 0x60, 0x7f, 0x77, 0x82, 0x91, 0x66, 0x75, 0x01, 0x4b, 0x7a, 0x01, 0x00, 0x7e, 0x81, 0x01, 0x14, 0x8a, 0x9f, 0x69, 0x00, 0x01, 0x4a, 0x65, 0x76, 0x52, 0x93, 0x7a, 0x02, 0xe1, 0x00, 0x79, 0x95, 0x7b, 0x93, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x54, 0x79, 0x55]
theorem p3Fn2_sz_c3 : p3Fn2_c3.size = 40 := rfl
private theorem p3Fn2_enc_c3 : p3Fn2_b3 = (p3Fn2_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c3 : p3Fn2_c3.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c4 : Array Opcode := #[.opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xf9, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf9, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf9, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0xf1, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf1, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf1, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .opOver, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opPick, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opSmallInt 11, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 1, .opNumEqualVerify]
private def p3Fn2_b4 : List UInt8 := [0x79, 0x00, 0x8a, 0x55, 0x79, 0x02, 0xf9, 0x00, 0x79, 0x02, 0xf9, 0x00, 0x79, 0x02, 0xf9, 0x00, 0x79, 0x01, 0x2b, 0x8a, 0x56, 0x79, 0x02, 0xf1, 0x00, 0x79, 0x02, 0xf1, 0x00, 0x79, 0x02, 0xf1, 0x00, 0x79, 0x01, 0x2b, 0x8a, 0x78, 0x78, 0x00, 0x8a, 0x55, 0x79, 0x7c, 0x00, 0x8a, 0x76, 0x5b, 0x79, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x51, 0x9d]
theorem p3Fn2_sz_c4 : p3Fn2_c4.size = 40 := rfl
private theorem p3Fn2_enc_c4 : p3Fn2_b4 = (p3Fn2_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c4 : p3Fn2_c4.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c5 : Array Opcode := #[.opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x6c]), .opNum2Bin, .opBegin, .push (.direct 1) (ByteArray.mk #[0x12]), .opSplit, .opSwap, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opSize, .opNot, .opUntil, .opDrop, .opSmallInt 10, .opRoll, .opSmallInt 15, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opSmallInt 9, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .opSmallInt 9, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 12, .opPick, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xee, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xee, 0x00]), .opPick]
private def p3Fn2_b5 : List UInt8 := [0x54, 0x7a, 0x01, 0x6c, 0x80, 0x65, 0x01, 0x12, 0x7f, 0x7c, 0x81, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x82, 0x91, 0x66, 0x75, 0x5a, 0x7a, 0x5f, 0x7a, 0x00, 0x8a, 0x76, 0x59, 0x7a, 0x00, 0x8a, 0x7c, 0x59, 0x7a, 0x00, 0x8a, 0x5c, 0x79, 0x5a, 0x79, 0x02, 0xee, 0x00, 0x79, 0x02, 0xee, 0x00, 0x79]
theorem p3Fn2_sz_c5 : p3Fn2_c5.size = 40 := rfl
private theorem p3Fn2_enc_c5 : p3Fn2_b5 = (p3Fn2_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c5 : p3Fn2_c5.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c6 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xee, 0x00]), .opPick, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opSmallInt 12, .opRoll, .opSmallInt 10, .opRoll, .push (.direct 2) (ByteArray.mk #[0xe9, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe9, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe9, 0x00]), .opPick, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .opSmallInt 12, .opRoll, .push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick]
private def p3Fn2_b6 : List UInt8 := [0x02, 0xee, 0x00, 0x79, 0x5c, 0x7a, 0x5c, 0x7a, 0x5c, 0x7a, 0x02, 0x00, 0x01, 0x79, 0x02, 0x00, 0x01, 0x79, 0x02, 0x00, 0x01, 0x79, 0x02, 0x00, 0x01, 0x79, 0x02, 0x00, 0x01, 0x79, 0x02, 0x00, 0x01, 0x79, 0x01, 0x2d, 0x8a, 0x5c, 0x7a, 0x5a, 0x7a, 0x02, 0xe9, 0x00, 0x79, 0x02, 0xe9, 0x00, 0x79, 0x02, 0xe9, 0x00, 0x79, 0x5c, 0x7a, 0x5c, 0x7a, 0x5c, 0x7a, 0x02, 0xf5, 0x00, 0x79]
theorem p3Fn2_sz_c6 : p3Fn2_c6.size = 40 := rfl
private theorem p3Fn2_enc_c6 : p3Fn2_b6 = (p3Fn2_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c6 : p3Fn2_c6.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c7 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf5, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 7, .opPick, .opMul, .opSmallInt 3, .opRoll, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 6, .opPick, .opMul, .opSmallInt 3, .opRoll, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 5, .opRoll, .opMul, .opSmallInt 3]
private def p3Fn2_b7 : List UInt8 := [0x02, 0xf5, 0x00, 0x79, 0x02, 0xf5, 0x00, 0x79, 0x02, 0xf5, 0x00, 0x79, 0x02, 0xf5, 0x00, 0x79, 0x02, 0xf5, 0x00, 0x79, 0x01, 0x2d, 0x8a, 0x55, 0x7a, 0x57, 0x79, 0x95, 0x53, 0x7a, 0x56, 0x79, 0x01, 0x1d, 0x8a, 0x54, 0x7a, 0x56, 0x79, 0x95, 0x53, 0x7a, 0x55, 0x79, 0x01, 0x1d, 0x8a, 0x53, 0x7a, 0x55, 0x7a, 0x95, 0x53]
theorem p3Fn2_sz_c7 : p3Fn2_c7.size = 40 := rfl
private theorem p3Fn2_enc_c7 : p3Fn2_b7 = (p3Fn2_c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c7 : p3Fn2_c7.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c8 : Array Opcode := #[.opRoll, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 6, .opRoll, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .opSplit, .opSwap, .opSmallInt 9, .opPick, .opSmallInt 16, .opMod, .push (.direct 1) (ByteArray.mk #[0x18]), .opMul, .opSplit, .opSwap, .opSmallInt 3, .opRoll, .opCat, .opSwap, .opCat, .opDup, .opRot, .opCat, .opSha256, .opSmallInt 6, .opRoll, .opSwap, .opCat, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll]
private def p3Fn2_b8 : List UInt8 := [0x7a, 0x54, 0x7a, 0x01, 0x1d, 0x8a, 0x54, 0x8a, 0x01, 0x2e, 0x8a, 0x56, 0x7a, 0x02, 0x68, 0x01, 0x7f, 0x7c, 0x59, 0x79, 0x60, 0x97, 0x01, 0x18, 0x95, 0x7f, 0x7c, 0x53, 0x7a, 0x7e, 0x7c, 0x7e, 0x76, 0x7b, 0x7e, 0xa8, 0x56, 0x7a, 0x7c, 0x7e, 0x54, 0x7a, 0x75, 0x53, 0x7a]
theorem p3Fn2_sz_c8 : p3Fn2_c8.size = 40 := rfl
private theorem p3Fn2_enc_c8 : p3Fn2_b8 = (p3Fn2_c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c8 : p3Fn2_c8.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c9 : Array Opcode := #[.opDrop, .opRot, .opDrop, .opSwap, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x45]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4e]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x1a]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x1a]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x22]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x34]), .opInvoke, .opDup, .push (.direct 1) (ByteArray.mk #[0x1f]), .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opFromAltStack]
private def p3Fn2_b9 : List UInt8 := [0x75, 0x7b, 0x75, 0x7c, 0x01, 0x48, 0x8a, 0x01, 0x19, 0x8a, 0x01, 0x19, 0x8a, 0x01, 0x19, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x45, 0x8a, 0x01, 0x4e, 0x80, 0x01, 0x1a, 0x7f, 0x01, 0x1a, 0x7f, 0x01, 0x22, 0x8a, 0x01, 0x22, 0x8a, 0x01, 0x22, 0x8a, 0x01, 0x34, 0x8a, 0x75, 0x01, 0x34, 0x8a, 0x76, 0x01, 0x1f, 0x6b, 0x65, 0x01, 0x4a, 0x8a, 0x6c]
theorem p3Fn2_sz_c9 : p3Fn2_c9.size = 40 := rfl
private theorem p3Fn2_enc_c9 : p3Fn2_b9 = (p3Fn2_c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c9 : p3Fn2_c9.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c10 : Array Opcode := #[.op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .op2Drop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opBegin, .opSmallInt 2, .opRoll, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opMul, .opRot, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 2) (ByteArray.mk #[0xcc, 0x00]), .opNum2Bin, .opBegin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opSize, .push (.direct 1) (ByteArray.mk #[0x11]), .opNumEqual, .opUntil, .opSmallInt 2, .opRoll, .opBin2Num, .opSmallInt 2, .opRoll, .opBin2Num]
private def p3Fn2_b10 : List UInt8 := [0x8c, 0x76, 0x6b, 0x91, 0x66, 0x6c, 0x6d, 0x6b, 0x01, 0x45, 0x79, 0x01, 0x1f, 0x65, 0x52, 0x7a, 0x01, 0x28, 0x79, 0x95, 0x7b, 0x93, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x02, 0xcc, 0x00, 0x80, 0x65, 0x01, 0x11, 0x7f, 0x82, 0x01, 0x11, 0x9c, 0x66, 0x52, 0x7a, 0x81, 0x52, 0x7a, 0x81]
theorem p3Fn2_sz_c10 : p3Fn2_c10.size = 40 := rfl
private theorem p3Fn2_enc_c10 : p3Fn2_b10 = (p3Fn2_c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c10 : p3Fn2_c10.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c11 : Array Opcode := #[.opSmallInt 2, .opRoll, .opBin2Num, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opDrop, .opRot, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opNumEqualVerify, .opSwap, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opNumEqualVerify, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap, .opNumEqualVerify, .opNip, .opToAltStack, .opFromAltStack, .opFromAltStack, .opSwap, .opSmallInt 4, .opSplit, .opSwap, .opBin2Num, .opSwap, .opRot, .push (.direct 2) (ByteArray.mk #[0x04, 0x01]), .opPick]
private def p3Fn2_b11 : List UInt8 := [0x52, 0x7a, 0x81, 0x6c, 0x01, 0x24, 0x8a, 0x01, 0x24, 0x8a, 0x01, 0x24, 0x8a, 0x75, 0x7b, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x9d, 0x7c, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x53, 0x7a, 0x9d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7c, 0x9d, 0x77, 0x6b, 0x6c, 0x6c, 0x7c, 0x54, 0x7f, 0x7c, 0x81, 0x7c, 0x7b, 0x02, 0x04, 0x01, 0x79]
theorem p3Fn2_sz_c11 : p3Fn2_c11.size = 40 := rfl
private theorem p3Fn2_enc_c11 : p3Fn2_b11 = (p3Fn2_c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c11 : p3Fn2_c11.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_c12 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x08]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x00, 0x04]), .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSmallInt 4, .push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]), .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push .op0 ByteArray.empty, .opEqualVerify, .push .op0 ByteArray.empty, .opEqualVerify, .opDrop]
private def p3Fn2_b12 : List UInt8 := [0x02, 0x00, 0x08, 0x01, 0x1c, 0x8a, 0x00, 0x01, 0x1c, 0x8a, 0x02, 0x00, 0x04, 0x01, 0x1c, 0x8a, 0x02, 0x00, 0x0c, 0x54, 0x03, 0x00, 0x00, 0x08, 0x57, 0x01, 0x41, 0x8a, 0x00, 0x88, 0x00, 0x88, 0x75]
theorem p3Fn2_sz_c12 : p3Fn2_c12.size = 20 := rfl
private theorem p3Fn2_enc_c12 : p3Fn2_b12 = (p3Fn2_c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn2_val_c12 : p3Fn2_c12.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn2_t0_0 : Array Opcode := p3Fn2_c0 ++ p3Fn2_c1
theorem p3Fn2_t0_0_size : p3Fn2_t0_0.size = 80 := by simp [p3Fn2_t0_0, Array.size_append, p3Fn2_sz_c0, p3Fn2_sz_c1]
def p3Fn2_t0_1 : Array Opcode := p3Fn2_c2 ++ p3Fn2_c3
theorem p3Fn2_t0_1_size : p3Fn2_t0_1.size = 80 := by simp [p3Fn2_t0_1, Array.size_append, p3Fn2_sz_c2, p3Fn2_sz_c3]
def p3Fn2_t0_2 : Array Opcode := p3Fn2_c4 ++ p3Fn2_c5
theorem p3Fn2_t0_2_size : p3Fn2_t0_2.size = 80 := by simp [p3Fn2_t0_2, Array.size_append, p3Fn2_sz_c4, p3Fn2_sz_c5]
def p3Fn2_t0_3 : Array Opcode := p3Fn2_c6 ++ p3Fn2_c7
theorem p3Fn2_t0_3_size : p3Fn2_t0_3.size = 80 := by simp [p3Fn2_t0_3, Array.size_append, p3Fn2_sz_c6, p3Fn2_sz_c7]
def p3Fn2_t0_4 : Array Opcode := p3Fn2_c8 ++ p3Fn2_c9
theorem p3Fn2_t0_4_size : p3Fn2_t0_4.size = 80 := by simp [p3Fn2_t0_4, Array.size_append, p3Fn2_sz_c8, p3Fn2_sz_c9]
def p3Fn2_t0_5 : Array Opcode := p3Fn2_c10 ++ p3Fn2_c11
theorem p3Fn2_t0_5_size : p3Fn2_t0_5.size = 80 := by simp [p3Fn2_t0_5, Array.size_append, p3Fn2_sz_c10, p3Fn2_sz_c11]
def p3Fn2_t1_0 : Array Opcode := p3Fn2_t0_0 ++ p3Fn2_t0_1
theorem p3Fn2_t1_0_size : p3Fn2_t1_0.size = 160 := by simp [p3Fn2_t1_0, Array.size_append, p3Fn2_t0_0_size, p3Fn2_t0_1_size]
def p3Fn2_t1_1 : Array Opcode := p3Fn2_t0_2 ++ p3Fn2_t0_3
theorem p3Fn2_t1_1_size : p3Fn2_t1_1.size = 160 := by simp [p3Fn2_t1_1, Array.size_append, p3Fn2_t0_2_size, p3Fn2_t0_3_size]
def p3Fn2_t1_2 : Array Opcode := p3Fn2_t0_4 ++ p3Fn2_t0_5
theorem p3Fn2_t1_2_size : p3Fn2_t1_2.size = 160 := by simp [p3Fn2_t1_2, Array.size_append, p3Fn2_t0_4_size, p3Fn2_t0_5_size]
def p3Fn2_t2_0 : Array Opcode := p3Fn2_t1_0 ++ p3Fn2_t1_1
theorem p3Fn2_t2_0_size : p3Fn2_t2_0.size = 320 := by simp [p3Fn2_t2_0, Array.size_append, p3Fn2_t1_0_size, p3Fn2_t1_1_size]
def p3Fn2_t2_1 : Array Opcode := p3Fn2_t1_2 ++ p3Fn2_c12
theorem p3Fn2_t2_1_size : p3Fn2_t2_1.size = 180 := by simp [p3Fn2_t2_1, Array.size_append, p3Fn2_t1_2_size, p3Fn2_sz_c12]
def p3FnOps_2 : Array Opcode := p3Fn2_t2_0 ++ p3Fn2_t2_1
theorem p3FnOps_2_size : p3FnOps_2.size = 500 := by simp [p3FnOps_2, Array.size_append, p3Fn2_t2_0_size, p3Fn2_t2_1_size]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_2 : decodeBytecode p3FnBody_2 = some p3FnOps_2 := by
  apply decode_of_chunks_eq p3FnBody_2 p3FnOps_2
    [p3Fn2_b0, p3Fn2_b1, p3Fn2_b2, p3Fn2_b3, p3Fn2_b4, p3Fn2_b5, p3Fn2_b6, p3Fn2_b7, p3Fn2_b8, p3Fn2_b9, p3Fn2_b10, p3Fn2_b11, p3Fn2_b12]
    [p3Fn2_c0, p3Fn2_c1, p3Fn2_c2, p3Fn2_c3, p3Fn2_c4, p3Fn2_c5, p3Fn2_c6, p3Fn2_c7, p3Fn2_c8, p3Fn2_c9, p3Fn2_c10, p3Fn2_c11, p3Fn2_c12]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_2.data.toList [] [] [p3Fn2_b0, p3Fn2_b1, p3Fn2_b2, p3Fn2_b3, p3Fn2_b4, p3Fn2_b5, p3Fn2_b6, p3Fn2_b7, p3Fn2_b8, p3Fn2_b9, p3Fn2_b10, p3Fn2_b11, p3Fn2_b12] (by decide)
    simpa using h
  · simp only [p3Fn2_t0_0, p3Fn2_t0_1, p3Fn2_t0_2, p3Fn2_t0_3, p3Fn2_t0_4, p3Fn2_t0_5, p3Fn2_t1_0, p3Fn2_t1_1, p3Fn2_t1_2, p3Fn2_t2_0, p3Fn2_t2_1, p3FnOps_2, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn2_enc_c0
    · exact p3Fn2_enc_c1
    · exact p3Fn2_enc_c2
    · exact p3Fn2_enc_c3
    · exact p3Fn2_enc_c4
    · exact p3Fn2_enc_c5
    · exact p3Fn2_enc_c6
    · exact p3Fn2_enc_c7
    · exact p3Fn2_enc_c8
    · exact p3Fn2_enc_c9
    · exact p3Fn2_enc_c10
    · exact p3Fn2_enc_c11
    · exact p3Fn2_enc_c12
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn2_val_c0
    · exact p3Fn2_val_c1
    · exact p3Fn2_val_c2
    · exact p3Fn2_val_c3
    · exact p3Fn2_val_c4
    · exact p3Fn2_val_c5
    · exact p3Fn2_val_c6
    · exact p3Fn2_val_c7
    · exact p3Fn2_val_c8
    · exact p3Fn2_val_c9
    · exact p3Fn2_val_c10
    · exact p3Fn2_val_c11
    · exact p3Fn2_val_c12
theorem p3Fn2_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_2[0 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c0[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_0_size]; omega)]
  unfold p3Fn2_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn2_t0_0_size]; omega)]
  unfold p3Fn2_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn2_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_2[40 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c1[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_0_size]; omega)]
  unfold p3Fn2_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn2_t0_0_size]; omega)]
  unfold p3Fn2_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn2_sz_c0]; omega)]
  simp only [p3Fn2_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c2 (i : Nat) (hi : i < 40) :
    p3FnOps_2[80 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c2[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_0_size]; omega)]
  unfold p3Fn2_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn2_t0_0_size]; omega)]
  simp only [p3Fn2_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn2_t0_1
  rw [Array.getElem_append_left (by rw [p3Fn2_sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c3 (i : Nat) (hi : i < 40) :
    p3FnOps_2[120 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c3[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_0_size]; omega)]
  unfold p3Fn2_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn2_t0_0_size]; omega)]
  simp only [p3Fn2_t0_0_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn2_t0_1
  rw [Array.getElem_append_right (by rw [p3Fn2_sz_c2]; omega)]
  simp only [p3Fn2_sz_c2, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c4 (i : Nat) (hi : i < 40) :
    p3FnOps_2[160 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c4[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn2_t1_0_size]; omega)]
  simp only [p3Fn2_t1_0_size, show 160 + i - 160 = 0 + i by omega]
  unfold p3Fn2_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn2_t0_2_size]; omega)]
  unfold p3Fn2_t0_2
  rw [Array.getElem_append_left (by rw [p3Fn2_sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c5 (i : Nat) (hi : i < 40) :
    p3FnOps_2[200 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c5[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn2_t1_0_size]; omega)]
  simp only [p3Fn2_t1_0_size, show 200 + i - 160 = 40 + i by omega]
  unfold p3Fn2_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn2_t0_2_size]; omega)]
  unfold p3Fn2_t0_2
  rw [Array.getElem_append_right (by rw [p3Fn2_sz_c4]; omega)]
  simp only [p3Fn2_sz_c4, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c6 (i : Nat) (hi : i < 40) :
    p3FnOps_2[240 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c6[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn2_t1_0_size]; omega)]
  simp only [p3Fn2_t1_0_size, show 240 + i - 160 = 80 + i by omega]
  unfold p3Fn2_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn2_t0_2_size]; omega)]
  simp only [p3Fn2_t0_2_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn2_t0_3
  rw [Array.getElem_append_left (by rw [p3Fn2_sz_c6]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c7 (i : Nat) (hi : i < 40) :
    p3FnOps_2[280 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c7[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t2_0_size]; omega)]
  unfold p3Fn2_t2_0
  rw [Array.getElem_append_right (by rw [p3Fn2_t1_0_size]; omega)]
  simp only [p3Fn2_t1_0_size, show 280 + i - 160 = 120 + i by omega]
  unfold p3Fn2_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn2_t0_2_size]; omega)]
  simp only [p3Fn2_t0_2_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn2_t0_3
  rw [Array.getElem_append_right (by rw [p3Fn2_sz_c6]; omega)]
  simp only [p3Fn2_sz_c6, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c8 (i : Nat) (hi : i < 40) :
    p3FnOps_2[320 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c8[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t2_0_size]; omega)]
  simp only [p3Fn2_t2_0_size, show 320 + i - 320 = 0 + i by omega]
  unfold p3Fn2_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_2_size]; omega)]
  unfold p3Fn2_t1_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t0_4_size]; omega)]
  unfold p3Fn2_t0_4
  rw [Array.getElem_append_left (by rw [p3Fn2_sz_c8]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c9 (i : Nat) (hi : i < 40) :
    p3FnOps_2[360 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c9[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t2_0_size]; omega)]
  simp only [p3Fn2_t2_0_size, show 360 + i - 320 = 40 + i by omega]
  unfold p3Fn2_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_2_size]; omega)]
  unfold p3Fn2_t1_2
  rw [Array.getElem_append_left (by rw [p3Fn2_t0_4_size]; omega)]
  unfold p3Fn2_t0_4
  rw [Array.getElem_append_right (by rw [p3Fn2_sz_c8]; omega)]
  simp only [p3Fn2_sz_c8, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c10 (i : Nat) (hi : i < 40) :
    p3FnOps_2[400 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c10[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t2_0_size]; omega)]
  simp only [p3Fn2_t2_0_size, show 400 + i - 320 = 80 + i by omega]
  unfold p3Fn2_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_2_size]; omega)]
  unfold p3Fn2_t1_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t0_4_size]; omega)]
  simp only [p3Fn2_t0_4_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn2_t0_5
  rw [Array.getElem_append_left (by rw [p3Fn2_sz_c10]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c11 (i : Nat) (hi : i < 40) :
    p3FnOps_2[440 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c11[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t2_0_size]; omega)]
  simp only [p3Fn2_t2_0_size, show 440 + i - 320 = 120 + i by omega]
  unfold p3Fn2_t2_1
  rw [Array.getElem_append_left (by rw [p3Fn2_t1_2_size]; omega)]
  unfold p3Fn2_t1_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t0_4_size]; omega)]
  simp only [p3Fn2_t0_4_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn2_t0_5
  rw [Array.getElem_append_right (by rw [p3Fn2_sz_c10]; omega)]
  simp only [p3Fn2_sz_c10, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn2_op_c12 (i : Nat) (hi : i < 20) :
    p3FnOps_2[480 + i]'(by rw [p3FnOps_2_size]; omega) = p3Fn2_c12[i]'hi := by
  unfold p3FnOps_2
  rw [Array.getElem_append_right (by rw [p3Fn2_t2_0_size]; omega)]
  simp only [p3Fn2_t2_0_size, show 480 + i - 320 = 160 + i by omega]
  unfold p3Fn2_t2_1
  rw [Array.getElem_append_right (by rw [p3Fn2_t1_2_size]; omega)]
  simp only [p3Fn2_t1_2_size, show 160 + i - 160 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn3_c0 : Array Opcode := #[.opOver, .opBegin, .opSmallInt 8, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opLessThan, .opVerify, .opSwap, .opSize, .opNot, .opUntil, .opDrop, .opSmallInt 4, .opRoll, .opSize, .push (.direct 1) (ByteArray.mk #[0x20]), .opNumEqualVerify, .opDup, .opBegin, .opSmallInt 7, .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opEqualVerify, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x89]), .push .op0 ByteArray.empty, .opSmallInt 7, .opNum2Bin]
private def p3Fn3_b0 : List UInt8 := [0x78, 0x65, 0x58, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x01, 0x14, 0x8a, 0x9f, 0x69, 0x7c, 0x82, 0x91, 0x66, 0x75, 0x54, 0x7a, 0x82, 0x01, 0x20, 0x9d, 0x76, 0x65, 0x57, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x01, 0x00, 0x88, 0x82, 0x91, 0x66, 0x75, 0x01, 0x89, 0x00, 0x57, 0x80]
theorem p3Fn3_sz_c0 : p3Fn3_c0.size = 40 := rfl
private theorem p3Fn3_enc_c0 : p3Fn3_b0 = (p3Fn3_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c0 : p3Fn3_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_c1 : Array Opcode := #[.opCat, .push (.direct 17) (ByteArray.mk #[0x01, 0x70, 0x33, 0x2d, 0x62, 0x61, 0x74, 0x00, 0x63, 0x68, 0x2d, 0x73, 0x74, 0x61, 0x72, 0x00, 0x6b]), .opCat, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x37]), .opNum2Bin, .opCat, .push (.direct 37) (ByteArray.mk #[0x0e, 0x86, 0x2a, 0x1a, 0x46, 0xd7, 0xb3, 0x00, 0x3c, 0x21, 0x9c, 0xb2, 0xa4, 0x1b, 0x8f, 0x00, 0x68, 0x12, 0xff, 0x58, 0x41, 0x53, 0xb0, 0x00, 0xcd, 0x87, 0x2e, 0xb2, 0xea, 0xdf, 0x5b, 0x00, 0xb1, 0x5c, 0xe0, 0x7d, 0x81]), .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .opSmallInt 1, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opNum2Bin, .opCat, .opSmallInt 8, .opCat, .push .op0 ByteArray.empty, .opSmallInt 9, .opNum2Bin, .opCat, .push (.direct 1) (ByteArray.mk #[0x80]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opNum2Bin, .opCat, .opSmallInt 11, .opCat, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x17]), .opNum2Bin, .opCat, .opSmallInt 13, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x04])]
private def p3Fn3_b1 : List UInt8 := [0x7e, 0x11, 0x01, 0x70, 0x33, 0x2d, 0x62, 0x61, 0x74, 0x00, 0x63, 0x68, 0x2d, 0x73, 0x74, 0x61, 0x72, 0x00, 0x6b, 0x7e, 0x00, 0x01, 0x37, 0x80, 0x7e, 0x25, 0x0e, 0x86, 0x2a, 0x1a, 0x46, 0xd7, 0xb3, 0x00, 0x3c, 0x21, 0x9c, 0xb2, 0xa4, 0x1b, 0x8f, 0x00, 0x68, 0x12, 0xff, 0x58, 0x41, 0x53, 0xb0, 0x00, 0xcd, 0x87, 0x2e, 0xb2, 0xea, 0xdf, 0x5b, 0x00, 0xb1, 0x5c, 0xe0, 0x7d, 0x81, 0x01, 0x36, 0x8a, 0x51, 0x58, 0x8a, 0x01, 0x11, 0x7e, 0x00, 0x54, 0x80, 0x7e, 0x58, 0x7e, 0x00, 0x59, 0x80, 0x7e, 0x01, 0x80, 0x7e, 0x00, 0x54, 0x80, 0x7e, 0x5b, 0x7e, 0x00, 0x01, 0x17, 0x80, 0x7e, 0x5d, 0x79, 0x02, 0x00, 0x04]
theorem p3Fn3_sz_c1 : p3Fn3_c1.size = 40 := rfl
private theorem p3Fn3_enc_c1 : p3Fn3_b1 = (p3Fn3_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c1 : p3Fn3_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_c2 : Array Opcode := #[.opSplit, .opDrop, .opCat, .push (.direct 32) (ByteArray.mk #[0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7]), .opCat, .opSmallInt 6, .opRoll, .opCat, .opSwap, .opCat, .opSha256, .opDup, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x04]), .opSplit, .opNip, .opNip, .opSwap, .opSwap, .opCat, .opSha256, .opDup, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opNip, .opSwap, .push (.direct 2) (ByteArray.mk #[0x0d, 0x01])]
private def p3Fn3_b2 : List UInt8 := [0x7f, 0x75, 0x7e, 0x20, 0x24, 0x97, 0x55, 0x08, 0x83, 0x3b, 0x89, 0x32, 0x0f, 0x7b, 0x8a, 0x2a, 0x70, 0x86, 0xbb, 0xca, 0x90, 0xba, 0x9e, 0xfe, 0x3f, 0xd0, 0x71, 0xd9, 0x56, 0x12, 0x64, 0x23, 0xf7, 0xa9, 0x2e, 0xb7, 0x7e, 0x56, 0x7a, 0x7e, 0x7c, 0x7e, 0xa8, 0x76, 0x57, 0x8a, 0x57, 0x8a, 0x57, 0x8a, 0x5f, 0x79, 0x02, 0x00, 0x04, 0x7f, 0x77, 0x77, 0x7c, 0x7c, 0x7e, 0xa8, 0x76, 0x57, 0x8a, 0x57, 0x8a, 0x57, 0x8a, 0x01, 0x11, 0x79, 0x77, 0x7c, 0x02, 0x0d, 0x01]
theorem p3Fn3_sz_c2 : p3Fn3_c2.size = 40 := rfl
private theorem p3Fn3_enc_c2 : p3Fn3_b2 = (p3Fn3_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c2 : p3Fn3_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_c3 : Array Opcode := #[.push .op0 ByteArray.empty, .opSmallInt 6, .opNum2Bin, .opCat, .push (.direct 12) (ByteArray.mk #[0x01, 0x70, 0x33, 0x2d, 0x66, 0x72, 0x69, 0x00, 0x2d, 0x70, 0x63, 0x73]), .opCat, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x3c]), .opNum2Bin, .opCat, .push (.direct 37) (ByteArray.mk #[0x0a, 0x92, 0x57, 0x15, 0x86, 0xe3, 0x1a, 0x00, 0x4b, 0x9c, 0x69, 0x7e, 0xb4, 0xd1, 0x43, 0x00, 0x99, 0x59, 0x1d, 0xae, 0xa2, 0xd5, 0x06, 0x00, 0x3a, 0x09, 0xb2, 0x03, 0x7c, 0xff, 0xa1, 0x00, 0xdf, 0xd8, 0x4a, 0x2f, 0xa5]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opNum2Bin, .opCat, .push (.direct 5) (ByteArray.mk #[0xa8, 0x00, 0x00, 0x00, 0x08]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 8, .opNum2Bin, .opCat, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opSmallInt 2, .opSmallInt 8, .opInvoke, .opSmallInt 8, .opSmallInt 8, .opInvoke, .push (.direct 5) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x08]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 8, .opNum2Bin, .opCat, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke]
private def p3Fn3_b3 : List UInt8 := [0x00, 0x56, 0x80, 0x7e, 0x0c, 0x01, 0x70, 0x33, 0x2d, 0x66, 0x72, 0x69, 0x00, 0x2d, 0x70, 0x63, 0x73, 0x7e, 0x00, 0x01, 0x3c, 0x80, 0x7e, 0x25, 0x0a, 0x92, 0x57, 0x15, 0x86, 0xe3, 0x1a, 0x00, 0x4b, 0x9c, 0x69, 0x7e, 0xb4, 0xd1, 0x43, 0x00, 0x99, 0x59, 0x1d, 0xae, 0xa2, 0xd5, 0x06, 0x00, 0x3a, 0x09, 0xb2, 0x03, 0x7c, 0xff, 0xa1, 0x00, 0xdf, 0xd8, 0x4a, 0x2f, 0xa5, 0x7e, 0x00, 0x54, 0x80, 0x7e, 0x05, 0xa8, 0x00, 0x00, 0x00, 0x08, 0x7e, 0x00, 0x58, 0x80, 0x7e, 0x53, 0x01, 0x30, 0x8a, 0x52, 0x58, 0x8a, 0x58, 0x58, 0x8a, 0x05, 0x01, 0x00, 0x00, 0x00, 0x08, 0x7e, 0x00, 0x58, 0x80, 0x7e, 0x51, 0x01, 0x30, 0x8a]
theorem p3Fn3_sz_c3 : p3Fn3_c3.size = 40 := rfl
private theorem p3Fn3_enc_c3 : p3Fn3_b3 = (p3Fn3_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c3 : p3Fn3_c3.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_c4 : Array Opcode := #[.opSmallInt 1, .opSmallInt 8, .opInvoke, .opSmallInt 1, .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x01, 0x80]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 5, .opNum2Bin, .opCat, .opCat, .opSwap, .opCat, .opSha256, .opDup, .opDrop, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opRot, .opDrop, .opRot, .push (.direct 1) (ByteArray.mk #[0x89]), .push .op0 ByteArray.empty, .opSmallInt 7, .opNum2Bin, .opCat, .push (.direct 7) (ByteArray.mk #[0x01, 0x70, 0x33, 0x2d, 0x66, 0x72, 0x69])]
private def p3Fn3_b4 : List UInt8 := [0x51, 0x58, 0x8a, 0x51, 0x58, 0x8a, 0x02, 0x01, 0x80, 0x7e, 0x00, 0x55, 0x80, 0x7e, 0x7e, 0x7c, 0x7e, 0xa8, 0x76, 0x75, 0x5f, 0x01, 0x3b, 0x8a, 0x57, 0x8a, 0x57, 0x8a, 0x57, 0x8a, 0x01, 0x11, 0x7a, 0x01, 0x12, 0x79, 0x7b, 0x75, 0x7b, 0x01, 0x89, 0x00, 0x57, 0x80, 0x7e, 0x07, 0x01, 0x70, 0x33, 0x2d, 0x66, 0x72, 0x69]
theorem p3Fn3_sz_c4 : p3Fn3_c4.size = 40 := rfl
private theorem p3Fn3_enc_c4 : p3Fn3_b4 = (p3Fn3_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c4 : p3Fn3_c4.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_c5 : Array Opcode := #[.opCat, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x41]), .opNum2Bin, .opCat, .push (.direct 37) (ByteArray.mk #[0x06, 0x77, 0x7e, 0x12, 0x1f, 0x63, 0xbb, 0x00, 0xed, 0xfc, 0xf6, 0xa8, 0xbe, 0x11, 0x3b, 0x00, 0xcf, 0x6d, 0x9b, 0x17, 0xb5, 0x8a, 0xf7, 0x00, 0x36, 0xe0, 0x73, 0x8c, 0xf9, 0xcf, 0xae, 0x00, 0x9e, 0x04, 0xaa, 0xc4, 0x39]), .push (.direct 1) (ByteArray.mk #[0x36]), .opInvoke, .opSmallInt 12, .opSmallInt 8, .opInvoke, .opSmallInt 4, .opSmallInt 8, .opInvoke, .push (.direct 2) (ByteArray.mk #[0x04, 0x80]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opNum2Bin, .opCat, .opCat, .opSwap, .opCat, .opSha256, .opDup, .opRot, .opNip, .opSwap, .opSwap, .opCat, .opSha256, .opDup, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x00, 0x40]), .opMod, .push .op0 ByteArray.empty, .opNumEqualVerify, .opSmallInt 7, .opInvoke]
private def p3Fn3_b5 : List UInt8 := [0x7e, 0x00, 0x01, 0x41, 0x80, 0x7e, 0x25, 0x06, 0x77, 0x7e, 0x12, 0x1f, 0x63, 0xbb, 0x00, 0xed, 0xfc, 0xf6, 0xa8, 0xbe, 0x11, 0x3b, 0x00, 0xcf, 0x6d, 0x9b, 0x17, 0xb5, 0x8a, 0xf7, 0x00, 0x36, 0xe0, 0x73, 0x8c, 0xf9, 0xcf, 0xae, 0x00, 0x9e, 0x04, 0xaa, 0xc4, 0x39, 0x01, 0x36, 0x8a, 0x5c, 0x58, 0x8a, 0x54, 0x58, 0x8a, 0x02, 0x04, 0x80, 0x7e, 0x00, 0x54, 0x80, 0x7e, 0x7e, 0x7c, 0x7e, 0xa8, 0x76, 0x7b, 0x77, 0x7c, 0x7c, 0x7e, 0xa8, 0x76, 0x01, 0x17, 0x8a, 0x02, 0x00, 0x40, 0x97, 0x00, 0x9d, 0x57, 0x8a]
theorem p3Fn3_sz_c5 : p3Fn3_c5.size = 40 := rfl
private theorem p3Fn3_enc_c5 : p3Fn3_b5 = (p3Fn3_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c5 : p3Fn3_c5.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_c6 : Array Opcode := #[.opSmallInt 7, .opInvoke, .opSmallInt 7, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opNip, .opSwap, .opSwap, .opCat, .opSha256, .opDup, .opDrop, .push (.direct 1) (ByteArray.mk #[0x11]), .push (.direct 1) (ByteArray.mk #[0x3b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x80, 0x00]), .opMod, .opRot, .opRot, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opDrop]
private def p3Fn3_b6 : List UInt8 := [0x57, 0x8a, 0x57, 0x8a, 0x01, 0x13, 0x79, 0x77, 0x7c, 0x7c, 0x7e, 0xa8, 0x76, 0x75, 0x01, 0x11, 0x01, 0x3b, 0x8a, 0x01, 0x11, 0x6b, 0x65, 0x01, 0x17, 0x8a, 0x04, 0x00, 0x00, 0x80, 0x00, 0x97, 0x7b, 0x7b, 0x6c, 0x8c, 0x76, 0x6b, 0x91, 0x66, 0x6c, 0x75, 0x75]
theorem p3Fn3_sz_c6 : p3Fn3_c6.size = 34 := rfl
private theorem p3Fn3_enc_c6 : p3Fn3_b6 = (p3Fn3_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn3_val_c6 : p3Fn3_c6.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn3_t0_0 : Array Opcode := p3Fn3_c0 ++ p3Fn3_c1
theorem p3Fn3_t0_0_size : p3Fn3_t0_0.size = 80 := by simp [p3Fn3_t0_0, Array.size_append, p3Fn3_sz_c0, p3Fn3_sz_c1]
def p3Fn3_t0_1 : Array Opcode := p3Fn3_c2 ++ p3Fn3_c3
theorem p3Fn3_t0_1_size : p3Fn3_t0_1.size = 80 := by simp [p3Fn3_t0_1, Array.size_append, p3Fn3_sz_c2, p3Fn3_sz_c3]
def p3Fn3_t0_2 : Array Opcode := p3Fn3_c4 ++ p3Fn3_c5
theorem p3Fn3_t0_2_size : p3Fn3_t0_2.size = 80 := by simp [p3Fn3_t0_2, Array.size_append, p3Fn3_sz_c4, p3Fn3_sz_c5]
def p3Fn3_t1_0 : Array Opcode := p3Fn3_t0_0 ++ p3Fn3_t0_1
theorem p3Fn3_t1_0_size : p3Fn3_t1_0.size = 160 := by simp [p3Fn3_t1_0, Array.size_append, p3Fn3_t0_0_size, p3Fn3_t0_1_size]
def p3Fn3_t1_1 : Array Opcode := p3Fn3_t0_2 ++ p3Fn3_c6
theorem p3Fn3_t1_1_size : p3Fn3_t1_1.size = 114 := by simp [p3Fn3_t1_1, Array.size_append, p3Fn3_t0_2_size, p3Fn3_sz_c6]
def p3FnOps_3 : Array Opcode := p3Fn3_t1_0 ++ p3Fn3_t1_1
theorem p3FnOps_3_size : p3FnOps_3.size = 274 := by simp [p3FnOps_3, Array.size_append, p3Fn3_t1_0_size, p3Fn3_t1_1_size]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_3 : decodeBytecode p3FnBody_3 = some p3FnOps_3 := by
  apply decode_of_chunks_eq p3FnBody_3 p3FnOps_3
    [p3Fn3_b0, p3Fn3_b1, p3Fn3_b2, p3Fn3_b3, p3Fn3_b4, p3Fn3_b5, p3Fn3_b6]
    [p3Fn3_c0, p3Fn3_c1, p3Fn3_c2, p3Fn3_c3, p3Fn3_c4, p3Fn3_c5, p3Fn3_c6]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_3.data.toList [] [] [p3Fn3_b0, p3Fn3_b1, p3Fn3_b2, p3Fn3_b3, p3Fn3_b4, p3Fn3_b5, p3Fn3_b6] (by decide)
    simpa using h
  · simp only [p3Fn3_t0_0, p3Fn3_t0_1, p3Fn3_t0_2, p3Fn3_t1_0, p3Fn3_t1_1, p3FnOps_3, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn3_enc_c0
    · exact p3Fn3_enc_c1
    · exact p3Fn3_enc_c2
    · exact p3Fn3_enc_c3
    · exact p3Fn3_enc_c4
    · exact p3Fn3_enc_c5
    · exact p3Fn3_enc_c6
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn3_val_c0
    · exact p3Fn3_val_c1
    · exact p3Fn3_val_c2
    · exact p3Fn3_val_c3
    · exact p3Fn3_val_c4
    · exact p3Fn3_val_c5
    · exact p3Fn3_val_c6
theorem p3Fn3_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_3[0 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c0[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_left (by rw [p3Fn3_t1_0_size]; omega)]
  unfold p3Fn3_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn3_t0_0_size]; omega)]
  unfold p3Fn3_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn3_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn3_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_3[40 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c1[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_left (by rw [p3Fn3_t1_0_size]; omega)]
  unfold p3Fn3_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn3_t0_0_size]; omega)]
  unfold p3Fn3_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn3_sz_c0]; omega)]
  simp only [p3Fn3_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn3_op_c2 (i : Nat) (hi : i < 40) :
    p3FnOps_3[80 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c2[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_left (by rw [p3Fn3_t1_0_size]; omega)]
  unfold p3Fn3_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn3_t0_0_size]; omega)]
  simp only [p3Fn3_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn3_t0_1
  rw [Array.getElem_append_left (by rw [p3Fn3_sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn3_op_c3 (i : Nat) (hi : i < 40) :
    p3FnOps_3[120 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c3[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_left (by rw [p3Fn3_t1_0_size]; omega)]
  unfold p3Fn3_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn3_t0_0_size]; omega)]
  simp only [p3Fn3_t0_0_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn3_t0_1
  rw [Array.getElem_append_right (by rw [p3Fn3_sz_c2]; omega)]
  simp only [p3Fn3_sz_c2, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn3_op_c4 (i : Nat) (hi : i < 40) :
    p3FnOps_3[160 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c4[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_right (by rw [p3Fn3_t1_0_size]; omega)]
  simp only [p3Fn3_t1_0_size, show 160 + i - 160 = 0 + i by omega]
  unfold p3Fn3_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn3_t0_2_size]; omega)]
  unfold p3Fn3_t0_2
  rw [Array.getElem_append_left (by rw [p3Fn3_sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn3_op_c5 (i : Nat) (hi : i < 40) :
    p3FnOps_3[200 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c5[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_right (by rw [p3Fn3_t1_0_size]; omega)]
  simp only [p3Fn3_t1_0_size, show 200 + i - 160 = 40 + i by omega]
  unfold p3Fn3_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn3_t0_2_size]; omega)]
  unfold p3Fn3_t0_2
  rw [Array.getElem_append_right (by rw [p3Fn3_sz_c4]; omega)]
  simp only [p3Fn3_sz_c4, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn3_op_c6 (i : Nat) (hi : i < 34) :
    p3FnOps_3[240 + i]'(by rw [p3FnOps_3_size]; omega) = p3Fn3_c6[i]'hi := by
  unfold p3FnOps_3
  rw [Array.getElem_append_right (by rw [p3Fn3_t1_0_size]; omega)]
  simp only [p3Fn3_t1_0_size, show 240 + i - 160 = 80 + i by omega]
  unfold p3Fn3_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn3_t0_2_size]; omega)]
  simp only [p3Fn3_t0_2_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn4_c0 : Array Opcode := #[.opDup, .opSmallInt 2, .opPick, .opSub, .opSmallInt 3, .opAdd, .opDepth, .opNumEqualVerify, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .opSmallInt 3, .opRoll, .opRot, .opCat, .opSwap, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opSwap, .opBegin, .opSmallInt 3, .opSplit, .opSwap, .opBin2Num, .opSwap, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick]
private def p3Fn4_b0 : List UInt8 := [0x76, 0x52, 0x79, 0x94, 0x53, 0x93, 0x74, 0x9d, 0x01, 0x42, 0x8a, 0x57, 0x01, 0x16, 0x8a, 0x53, 0x7a, 0x7b, 0x7e, 0x7c, 0x01, 0x33, 0x7f, 0x7c, 0x65, 0x53, 0x7f, 0x7c, 0x81, 0x7c, 0x82, 0x91, 0x66, 0x75, 0x01, 0x11, 0x7a, 0x5b, 0x8a, 0x51, 0x00, 0x00, 0x01, 0x20, 0x79]
theorem p3Fn4_sz_c0 : p3Fn4_c0.size = 40 := rfl
private theorem p3Fn4_enc_c0 : p3Fn4_b0 = (p3Fn4_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c0 : p3Fn4_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opBegin, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x14]), .opBegin, .push (.direct 1) (ByteArray.mk #[0x47]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x30]), .opBegin, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .opBegin, .opFromAltStack, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]
private def p3Fn4_b1 : List UInt8 := [0x01, 0x20, 0x79, 0x01, 0x20, 0x79, 0x01, 0x1a, 0x65, 0x01, 0x40, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x01, 0x14, 0x65, 0x01, 0x47, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x01, 0x30, 0x65, 0x01, 0x40, 0x8a, 0x76, 0x91, 0x66, 0x75, 0x55, 0x01, 0x16, 0x8a, 0x01, 0x30, 0x65, 0x6c, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75]
theorem p3Fn4_sz_c1 : p3Fn4_c1.size = 40 := rfl
private theorem p3Fn4_enc_c1 : p3Fn4_b1 = (p3Fn4_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c1 : p3Fn4_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_c2 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x14]), .opBegin, .opFromAltStack, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x14]), .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x15]), .opRoll, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 6, .opBegin, .opFromAltStack, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x67]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x66]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x65]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x64])]
private def p3Fn4_b2 : List UInt8 := [0x01, 0x14, 0x65, 0x6c, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x01, 0x14, 0x65, 0x6c, 0x01, 0x15, 0x7a, 0x93, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x56, 0x65, 0x6c, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x01, 0x67, 0x7a, 0x75, 0x01, 0x66, 0x7a, 0x75, 0x01, 0x65, 0x7a, 0x75, 0x01, 0x64]
theorem p3Fn4_sz_c2 : p3Fn4_c2.size = 40 := rfl
private theorem p3Fn4_enc_c2 : p3Fn4_b2 = (p3Fn4_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c2 : p3Fn4_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_c3 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x67]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x67]), .opRoll, .opSmallInt 5, .opInvoke, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .push (.direct 9) (ByteArray.mk #[0x66, 0xa9, 0x0c, 0xe6, 0x3c, 0x14, 0x79, 0xbf, 0x00]), .opSmallInt 13, .opInvoke, .push (.direct 9) (ByteArray.mk #[0xb6, 0xfc, 0x9d, 0x95, 0x99, 0x51, 0xc3, 0xf2, 0x00]), .opSmallInt 13, .opInvoke, .push (.direct 8) (ByteArray.mk #[0x0e, 0x45, 0x79, 0xbf, 0x30, 0x96, 0xdf, 0x54])]
private def p3Fn4_b3 : List UInt8 := [0x79, 0x01, 0x64, 0x79, 0x01, 0x64, 0x79, 0x01, 0x11, 0x8a, 0x01, 0x67, 0x7a, 0x01, 0x67, 0x7a, 0x01, 0x67, 0x7a, 0x55, 0x8a, 0x54, 0x8a, 0x01, 0x11, 0x8a, 0x5a, 0x8a, 0x55, 0x8a, 0x54, 0x8a, 0x01, 0x11, 0x8a, 0x5a, 0x8a, 0x55, 0x8a, 0x01, 0x11, 0x8a, 0x09, 0x66, 0xa9, 0x0c, 0xe6, 0x3c, 0x14, 0x79, 0xbf, 0x00, 0x5d, 0x8a, 0x09, 0xb6, 0xfc, 0x9d, 0x95, 0x99, 0x51, 0xc3, 0xf2, 0x00, 0x5d, 0x8a, 0x08, 0x0e, 0x45, 0x79, 0xbf, 0x30, 0x96, 0xdf, 0x54]
theorem p3Fn4_sz_c3 : p3Fn4_c3.size = 40 := rfl
private theorem p3Fn4_enc_c3 : p3Fn4_b3 = (p3Fn4_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c3 : p3Fn4_c3.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_c4 : Array Opcode := #[.opSmallInt 13, .opInvoke, .push (.direct 8) (ByteArray.mk #[0x6d, 0xe7, 0x93, 0x5e, 0xcd, 0x2e, 0xba, 0x30]), .opSmallInt 13, .opInvoke, .push (.direct 9) (ByteArray.mk #[0x71, 0xe1, 0x07, 0xc3, 0x31, 0xcc, 0xcd, 0x86, 0x00]), .opSmallInt 13, .opInvoke, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xef, 0x00]), .opSmallInt 13, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opBegin, .push .op0 ByteArray.empty, .opSwap, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opRoll, .opBegin, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opSwap, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opTuck, .opCat, .opRot, .opSmallInt 2, .opPick]
private def p3Fn4_b4 : List UInt8 := [0x5d, 0x8a, 0x08, 0x6d, 0xe7, 0x93, 0x5e, 0xcd, 0x2e, 0xba, 0x30, 0x5d, 0x8a, 0x09, 0x71, 0xe1, 0x07, 0xc3, 0x31, 0xcc, 0xcd, 0x86, 0x00, 0x5d, 0x8a, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xef, 0x00, 0x5d, 0x8a, 0x01, 0x20, 0x65, 0x00, 0x7c, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x02, 0x00, 0x01, 0x7a, 0x65, 0x02, 0x80, 0x01, 0x7f, 0x7c, 0x65, 0x01, 0x18, 0x7f, 0x7c, 0x58, 0x7f, 0x58, 0x7f, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7d, 0x7e, 0x7b, 0x52, 0x79]
theorem p3Fn4_sz_c4 : p3Fn4_c4.size = 40 := rfl
private theorem p3Fn4_enc_c4 : p3Fn4_b4 = (p3Fn4_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c4 : p3Fn4_c4.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_c5 : Array Opcode := #[.opCat, .opSwap, .opCat, .opRot, .opRot, .opCat, .opSwap, .opCat, .push (.direct 1) (ByteArray.mk #[0x22]), .opRoll, .opSwap, .opCat, .opRot, .opRot, .opSize, .opNot, .opUntil, .opDrop, .opSize, .opNot, .opUntil, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x1f]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .push (.direct 2) (ByteArray.mk #[0x00, 0x01]), .opRoll]
private def p3Fn4_b5 : List UInt8 := [0x7e, 0x7c, 0x7e, 0x7b, 0x7b, 0x7e, 0x7c, 0x7e, 0x01, 0x22, 0x7a, 0x7c, 0x7e, 0x7b, 0x7b, 0x82, 0x91, 0x66, 0x75, 0x82, 0x91, 0x66, 0x75, 0x01, 0x20, 0x6b, 0x65, 0x01, 0x1f, 0x7a, 0x01, 0x00, 0x7e, 0x81, 0x6c, 0x8c, 0x76, 0x6b, 0x91, 0x66, 0x6c, 0x75, 0x02, 0x00, 0x01, 0x7a]
theorem p3Fn4_sz_c5 : p3Fn4_c5.size = 40 := rfl
private theorem p3Fn4_enc_c5 : p3Fn4_b5 = (p3Fn4_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c5 : p3Fn4_c5.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_c6 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x01, 0x01]), .opRoll, .opBegin, .push (.direct 1) (ByteArray.mk #[0x4b]), .opInvoke, .op1Add, .op2Dup, .opNumEqual, .opUntil, .opBegin, .opDrop, .opDepth, .opNot, .opUntil, .opSmallInt 1]
private def p3Fn4_b6 : List UInt8 := [0x02, 0x01, 0x01, 0x7a, 0x65, 0x01, 0x4b, 0x8a, 0x8b, 0x6e, 0x9c, 0x66, 0x65, 0x75, 0x74, 0x91, 0x66, 0x51]
theorem p3Fn4_sz_c6 : p3Fn4_c6.size = 15 := rfl
private theorem p3Fn4_enc_c6 : p3Fn4_b6 = (p3Fn4_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn4_val_c6 : p3Fn4_c6.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn4_t0_0 : Array Opcode := p3Fn4_c0 ++ p3Fn4_c1
theorem p3Fn4_t0_0_size : p3Fn4_t0_0.size = 80 := by simp [p3Fn4_t0_0, Array.size_append, p3Fn4_sz_c0, p3Fn4_sz_c1]
def p3Fn4_t0_1 : Array Opcode := p3Fn4_c2 ++ p3Fn4_c3
theorem p3Fn4_t0_1_size : p3Fn4_t0_1.size = 80 := by simp [p3Fn4_t0_1, Array.size_append, p3Fn4_sz_c2, p3Fn4_sz_c3]
def p3Fn4_t0_2 : Array Opcode := p3Fn4_c4 ++ p3Fn4_c5
theorem p3Fn4_t0_2_size : p3Fn4_t0_2.size = 80 := by simp [p3Fn4_t0_2, Array.size_append, p3Fn4_sz_c4, p3Fn4_sz_c5]
def p3Fn4_t1_0 : Array Opcode := p3Fn4_t0_0 ++ p3Fn4_t0_1
theorem p3Fn4_t1_0_size : p3Fn4_t1_0.size = 160 := by simp [p3Fn4_t1_0, Array.size_append, p3Fn4_t0_0_size, p3Fn4_t0_1_size]
def p3Fn4_t1_1 : Array Opcode := p3Fn4_t0_2 ++ p3Fn4_c6
theorem p3Fn4_t1_1_size : p3Fn4_t1_1.size = 95 := by simp [p3Fn4_t1_1, Array.size_append, p3Fn4_t0_2_size, p3Fn4_sz_c6]
def p3FnOps_4 : Array Opcode := p3Fn4_t1_0 ++ p3Fn4_t1_1
theorem p3FnOps_4_size : p3FnOps_4.size = 255 := by simp [p3FnOps_4, Array.size_append, p3Fn4_t1_0_size, p3Fn4_t1_1_size]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_4 : decodeBytecode p3FnBody_4 = some p3FnOps_4 := by
  apply decode_of_chunks_eq p3FnBody_4 p3FnOps_4
    [p3Fn4_b0, p3Fn4_b1, p3Fn4_b2, p3Fn4_b3, p3Fn4_b4, p3Fn4_b5, p3Fn4_b6]
    [p3Fn4_c0, p3Fn4_c1, p3Fn4_c2, p3Fn4_c3, p3Fn4_c4, p3Fn4_c5, p3Fn4_c6]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_4.data.toList [] [] [p3Fn4_b0, p3Fn4_b1, p3Fn4_b2, p3Fn4_b3, p3Fn4_b4, p3Fn4_b5, p3Fn4_b6] (by decide)
    simpa using h
  · simp only [p3Fn4_t0_0, p3Fn4_t0_1, p3Fn4_t0_2, p3Fn4_t1_0, p3Fn4_t1_1, p3FnOps_4, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn4_enc_c0
    · exact p3Fn4_enc_c1
    · exact p3Fn4_enc_c2
    · exact p3Fn4_enc_c3
    · exact p3Fn4_enc_c4
    · exact p3Fn4_enc_c5
    · exact p3Fn4_enc_c6
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3Fn4_val_c0
    · exact p3Fn4_val_c1
    · exact p3Fn4_val_c2
    · exact p3Fn4_val_c3
    · exact p3Fn4_val_c4
    · exact p3Fn4_val_c5
    · exact p3Fn4_val_c6
theorem p3Fn4_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_4[0 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c0[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_left (by rw [p3Fn4_t1_0_size]; omega)]
  unfold p3Fn4_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn4_t0_0_size]; omega)]
  unfold p3Fn4_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn4_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn4_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_4[40 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c1[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_left (by rw [p3Fn4_t1_0_size]; omega)]
  unfold p3Fn4_t1_0
  rw [Array.getElem_append_left (by rw [p3Fn4_t0_0_size]; omega)]
  unfold p3Fn4_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn4_sz_c0]; omega)]
  simp only [p3Fn4_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn4_op_c2 (i : Nat) (hi : i < 40) :
    p3FnOps_4[80 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c2[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_left (by rw [p3Fn4_t1_0_size]; omega)]
  unfold p3Fn4_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn4_t0_0_size]; omega)]
  simp only [p3Fn4_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn4_t0_1
  rw [Array.getElem_append_left (by rw [p3Fn4_sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn4_op_c3 (i : Nat) (hi : i < 40) :
    p3FnOps_4[120 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c3[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_left (by rw [p3Fn4_t1_0_size]; omega)]
  unfold p3Fn4_t1_0
  rw [Array.getElem_append_right (by rw [p3Fn4_t0_0_size]; omega)]
  simp only [p3Fn4_t0_0_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn4_t0_1
  rw [Array.getElem_append_right (by rw [p3Fn4_sz_c2]; omega)]
  simp only [p3Fn4_sz_c2, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn4_op_c4 (i : Nat) (hi : i < 40) :
    p3FnOps_4[160 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c4[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_right (by rw [p3Fn4_t1_0_size]; omega)]
  simp only [p3Fn4_t1_0_size, show 160 + i - 160 = 0 + i by omega]
  unfold p3Fn4_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn4_t0_2_size]; omega)]
  unfold p3Fn4_t0_2
  rw [Array.getElem_append_left (by rw [p3Fn4_sz_c4]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn4_op_c5 (i : Nat) (hi : i < 40) :
    p3FnOps_4[200 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c5[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_right (by rw [p3Fn4_t1_0_size]; omega)]
  simp only [p3Fn4_t1_0_size, show 200 + i - 160 = 40 + i by omega]
  unfold p3Fn4_t1_1
  rw [Array.getElem_append_left (by rw [p3Fn4_t0_2_size]; omega)]
  unfold p3Fn4_t0_2
  rw [Array.getElem_append_right (by rw [p3Fn4_sz_c4]; omega)]
  simp only [p3Fn4_sz_c4, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn4_op_c6 (i : Nat) (hi : i < 15) :
    p3FnOps_4[240 + i]'(by rw [p3FnOps_4_size]; omega) = p3Fn4_c6[i]'hi := by
  unfold p3FnOps_4
  rw [Array.getElem_append_right (by rw [p3Fn4_t1_0_size]; omega)]
  simp only [p3Fn4_t1_0_size, show 240 + i - 160 = 80 + i by omega]
  unfold p3Fn4_t1_1
  rw [Array.getElem_append_right (by rw [p3Fn4_t0_2_size]; omega)]
  simp only [p3Fn4_t0_2_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn5_c0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opSmallInt 9, .opPick, .opSmallInt 6, .opPick, .opSmallInt 8, .opPick, .opSmallInt 11, .opPick, .opSmallInt 14, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opPick, .opSmallInt 11, .opPick, .opSmallInt 14, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 4, .opPick, .opSmallInt 6, .opPick, .opSmallInt 9, .opPick, .opSmallInt 14, .opInvoke]
private def p3Fn5_b0 : List UInt8 := [0x01, 0x3f, 0x8a, 0x01, 0x3f, 0x8a, 0x58, 0x79, 0x55, 0x79, 0x01, 0x37, 0x8a, 0x59, 0x79, 0x56, 0x79, 0x58, 0x79, 0x5b, 0x79, 0x5e, 0x8a, 0x5a, 0x79, 0x53, 0x79, 0x56, 0x79, 0x5b, 0x79, 0x5e, 0x8a, 0x57, 0x79, 0x54, 0x79, 0x56, 0x79, 0x59, 0x79, 0x5e, 0x8a]
theorem p3Fn5_sz_c0 : p3Fn5_c0.size = 40 := rfl
private theorem p3Fn5_enc_c0 : p3Fn5_b0 = (p3Fn5_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn5_val_c0 : p3Fn5_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn5_c1 : Array Opcode := #[.opRot, .opRot, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opSmallInt 11, .opPick, .opRot, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 7, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 10, .opPick, .opSmallInt 14, .opInvoke, .opSmallInt 6, .opRoll, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 8, .opPick, .opSmallInt 14, .opInvoke, .opSmallInt 5, .opRoll, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opRot]
private def p3Fn5_b1 : List UInt8 := [0x7b, 0x7b, 0x01, 0x37, 0x8a, 0x5b, 0x79, 0x7b, 0x00, 0x8a, 0x5a, 0x79, 0x57, 0x7a, 0x58, 0x7a, 0x5a, 0x79, 0x5e, 0x8a, 0x56, 0x7a, 0x7c, 0x00, 0x8a, 0x58, 0x79, 0x55, 0x7a, 0x56, 0x7a, 0x58, 0x79, 0x5e, 0x8a, 0x55, 0x7a, 0x7c, 0x00, 0x8a, 0x7b]
theorem p3Fn5_sz_c1 : p3Fn5_c1.size = 40 := rfl
private theorem p3Fn5_enc_c1 : p3Fn5_b1 = (p3Fn5_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn5_val_c1 : p3Fn5_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn5_c2 : Array Opcode := #[.opRot, .opAdd, .opSwap, .opSmallInt 3, .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 5, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opPick, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opRot, .opSmallInt 7, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opRot]
private def p3Fn5_b2 : List UInt8 := [0x7b, 0x93, 0x7c, 0x53, 0x8a, 0x55, 0x79, 0x53, 0x79, 0x53, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x55, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x79, 0x59, 0x8a, 0x01, 0x28, 0x8a, 0x7b, 0x57, 0x01, 0x15, 0x8a, 0x7b]
theorem p3Fn5_sz_c2 : p3Fn5_c2.size = 40 := rfl
private theorem p3Fn5_enc_c2 : p3Fn5_b2 = (p3Fn5_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn5_val_c2 : p3Fn5_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn5_c3 : Array Opcode := #[.opRot]
private def p3Fn5_b3 : List UInt8 := [0x7b]
theorem p3Fn5_sz_c3 : p3Fn5_c3.size = 1 := rfl
private theorem p3Fn5_enc_c3 : p3Fn5_b3 = (p3Fn5_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn5_val_c3 : p3Fn5_c3.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn5_t0_0 : Array Opcode := p3Fn5_c0 ++ p3Fn5_c1
theorem p3Fn5_t0_0_size : p3Fn5_t0_0.size = 80 := by simp [p3Fn5_t0_0, Array.size_append, p3Fn5_sz_c0, p3Fn5_sz_c1]
def p3Fn5_t0_1 : Array Opcode := p3Fn5_c2 ++ p3Fn5_c3
theorem p3Fn5_t0_1_size : p3Fn5_t0_1.size = 41 := by simp [p3Fn5_t0_1, Array.size_append, p3Fn5_sz_c2, p3Fn5_sz_c3]
def p3FnOps_5 : Array Opcode := p3Fn5_t0_0 ++ p3Fn5_t0_1
theorem p3FnOps_5_size : p3FnOps_5.size = 121 := by simp [p3FnOps_5, Array.size_append, p3Fn5_t0_0_size, p3Fn5_t0_1_size]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_5 : decodeBytecode p3FnBody_5 = some p3FnOps_5 := by
  apply decode_of_chunks_eq p3FnBody_5 p3FnOps_5
    [p3Fn5_b0, p3Fn5_b1, p3Fn5_b2, p3Fn5_b3]
    [p3Fn5_c0, p3Fn5_c1, p3Fn5_c2, p3Fn5_c3]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_5.data.toList [] [] [p3Fn5_b0, p3Fn5_b1, p3Fn5_b2, p3Fn5_b3] (by decide)
    simpa using h
  · simp only [p3Fn5_t0_0, p3Fn5_t0_1, p3FnOps_5, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact p3Fn5_enc_c0
    · exact p3Fn5_enc_c1
    · exact p3Fn5_enc_c2
    · exact p3Fn5_enc_c3
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact p3Fn5_val_c0
    · exact p3Fn5_val_c1
    · exact p3Fn5_val_c2
    · exact p3Fn5_val_c3
theorem p3Fn5_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_5[0 + i]'(by rw [p3FnOps_5_size]; omega) = p3Fn5_c0[i]'hi := by
  unfold p3FnOps_5
  rw [Array.getElem_append_left (by rw [p3Fn5_t0_0_size]; omega)]
  unfold p3Fn5_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn5_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn5_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_5[40 + i]'(by rw [p3FnOps_5_size]; omega) = p3Fn5_c1[i]'hi := by
  unfold p3FnOps_5
  rw [Array.getElem_append_left (by rw [p3Fn5_t0_0_size]; omega)]
  unfold p3Fn5_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn5_sz_c0]; omega)]
  simp only [p3Fn5_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn5_op_c2 (i : Nat) (hi : i < 40) :
    p3FnOps_5[80 + i]'(by rw [p3FnOps_5_size]; omega) = p3Fn5_c2[i]'hi := by
  unfold p3FnOps_5
  rw [Array.getElem_append_right (by rw [p3Fn5_t0_0_size]; omega)]
  simp only [p3Fn5_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  unfold p3Fn5_t0_1
  rw [Array.getElem_append_left (by rw [p3Fn5_sz_c2]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn5_op_c3 (i : Nat) (hi : i < 1) :
    p3FnOps_5[120 + i]'(by rw [p3FnOps_5_size]; omega) = p3Fn5_c3[i]'hi := by
  unfold p3FnOps_5
  rw [Array.getElem_append_right (by rw [p3Fn5_t0_0_size]; omega)]
  simp only [p3Fn5_t0_0_size, show 120 + i - 80 = 40 + i by omega]
  unfold p3Fn5_t0_1
  rw [Array.getElem_append_right (by rw [p3Fn5_sz_c2]; omega)]
  simp only [p3Fn5_sz_c2, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn6_c0 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opSize, .opIf, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opNip, .opEndIf, .opSwap, .opSmallInt 11, .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 4, .opPick, .opAdd, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 6, .opRoll, .opAdd, .opAdd, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]
private def p3Fn6_b0 : List UInt8 := [0x6c, 0x6c, 0x6c, 0x54, 0x7a, 0x01, 0x48, 0x7f, 0x82, 0x63, 0x01, 0x48, 0x7f, 0x77, 0x68, 0x7c, 0x5b, 0x8a, 0x58, 0x7a, 0x54, 0x79, 0x93, 0x52, 0x01, 0x15, 0x8a, 0x58, 0x7a, 0x57, 0x7a, 0x56, 0x7a, 0x93, 0x93, 0x52, 0x79, 0x01, 0x35, 0x8a, 0x55, 0x7a, 0x55, 0x7a]
theorem p3Fn6_sz_c0 : p3Fn6_c0.size = 40 := rfl
private theorem p3Fn6_enc_c0 : p3Fn6_b0 = (p3Fn6_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn6_val_c0 : p3Fn6_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn6_c1 : Array Opcode := #[.opAdd, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 7, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 10, .opInvoke, .opSmallInt 16, .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 8]
private def p3Fn6_b1 : List UInt8 := [0x93, 0x54, 0x7a, 0x01, 0x35, 0x8a, 0x5b, 0x79, 0x5b, 0x79, 0x5b, 0x79, 0x57, 0x7a, 0x58, 0x7a, 0x59, 0x7a, 0x51, 0x8a, 0x5a, 0x8a, 0x51, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5a, 0x8a, 0x60, 0x8a, 0x5b, 0x79, 0x5b, 0x79, 0x5b, 0x79, 0x58]
theorem p3Fn6_sz_c1 : p3Fn6_c1.size = 40 := rfl
private theorem p3Fn6_enc_c1 : p3Fn6_b1 = (p3Fn6_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn6_val_c1 : p3Fn6_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn6_c2 : Array Opcode := #[.opPick, .opSmallInt 9, .opInvoke, .opRot, .opSmallInt 1, .opSmallInt 3, .opInvoke, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opRoll, .push (.direct 6) (ByteArray.mk #[0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opRoll, .op1Sub, .opSmallInt 8, .opRoll, .opSwap]
private def p3Fn6_b2 : List UInt8 := [0x79, 0x59, 0x8a, 0x7b, 0x51, 0x53, 0x8a, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x53, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x51, 0x8a, 0x58, 0x7a, 0x06, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x8a, 0x58, 0x7a, 0x8c, 0x58, 0x7a, 0x7c]
theorem p3Fn6_sz_c2 : p3Fn6_c2.size = 32 := rfl
private theorem p3Fn6_enc_c2 : p3Fn6_b2 = (p3Fn6_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn6_val_c2 : p3Fn6_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn6_t0_0 : Array Opcode := p3Fn6_c0 ++ p3Fn6_c1
theorem p3Fn6_t0_0_size : p3Fn6_t0_0.size = 80 := by simp [p3Fn6_t0_0, Array.size_append, p3Fn6_sz_c0, p3Fn6_sz_c1]
def p3FnOps_6 : Array Opcode := p3Fn6_t0_0 ++ p3Fn6_c2
theorem p3FnOps_6_size : p3FnOps_6.size = 112 := by simp [p3FnOps_6, Array.size_append, p3Fn6_t0_0_size, p3Fn6_sz_c2]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_6 : decodeBytecode p3FnBody_6 = some p3FnOps_6 := by
  apply decode_of_chunks_eq p3FnBody_6 p3FnOps_6
    [p3Fn6_b0, p3Fn6_b1, p3Fn6_b2]
    [p3Fn6_c0, p3Fn6_c1, p3Fn6_c2]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_6.data.toList [] [] [p3Fn6_b0, p3Fn6_b1, p3Fn6_b2] (by decide)
    simpa using h
  · simp only [p3Fn6_t0_0, p3FnOps_6, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl
    · exact p3Fn6_enc_c0
    · exact p3Fn6_enc_c1
    · exact p3Fn6_enc_c2
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact p3Fn6_val_c0
    · exact p3Fn6_val_c1
    · exact p3Fn6_val_c2
theorem p3Fn6_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_6[0 + i]'(by rw [p3FnOps_6_size]; omega) = p3Fn6_c0[i]'hi := by
  unfold p3FnOps_6
  rw [Array.getElem_append_left (by rw [p3Fn6_t0_0_size]; omega)]
  unfold p3Fn6_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn6_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn6_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_6[40 + i]'(by rw [p3FnOps_6_size]; omega) = p3Fn6_c1[i]'hi := by
  unfold p3FnOps_6
  rw [Array.getElem_append_left (by rw [p3Fn6_t0_0_size]; omega)]
  unfold p3Fn6_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn6_sz_c0]; omega)]
  simp only [p3Fn6_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn6_op_c2 (i : Nat) (hi : i < 32) :
    p3FnOps_6[80 + i]'(by rw [p3FnOps_6_size]; omega) = p3Fn6_c2[i]'hi := by
  unfold p3FnOps_6
  rw [Array.getElem_append_right (by rw [p3Fn6_t0_0_size]; omega)]
  simp only [p3Fn6_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn7_c0 : Array Opcode := #[.opBegin, .opOver, .opSmallInt 3, .opMul, .opSmallInt 6, .opAdd, .opDup, .op1Add, .opRoll, .opOver, .op1Add, .opRoll, .opRot, .opRoll, .opSmallInt 4, .opInvoke, .opSmallInt 12, .opPick, .opSmallInt 12, .opPick, .opSmallInt 12, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 9, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick]
private def p3Fn7_b0 : List UInt8 := [0x65, 0x78, 0x53, 0x95, 0x56, 0x93, 0x76, 0x8b, 0x7a, 0x78, 0x8b, 0x7a, 0x7b, 0x7a, 0x54, 0x8a, 0x5c, 0x79, 0x5c, 0x79, 0x5c, 0x79, 0x51, 0x8a, 0x59, 0x79, 0x59, 0x8a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79]
theorem p3Fn7_sz_c0 : p3Fn7_c0.size = 40 := rfl
private theorem p3Fn7_enc_c0 : p3Fn7_b0 = (p3Fn7_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn7_val_c0 : p3Fn7_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn7_c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 16, .opInvoke, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opToAltStack, .op2Drop, .op2Drop, .opDrop, .opFromAltStack, .opDup, .opBegin, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def p3Fn7_b1 : List UInt8 := [0x01, 0x28, 0x8a, 0x6b, 0x6b, 0x6b, 0x60, 0x8a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x79, 0x00, 0x8a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x6b, 0x6d, 0x6d, 0x75, 0x6c, 0x76, 0x65, 0x6c, 0x6c, 0x6c]
theorem p3Fn7_sz_c1 : p3Fn7_c1.size = 40 := rfl
private theorem p3Fn7_enc_c1 : p3Fn7_b1 = (p3Fn7_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn7_val_c1 : p3Fn7_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn7_c2 : Array Opcode := #[.opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .op1Sub, .opDup, .opNot, .opUntil, .opDrop, .opSmallInt 1, .opBegin, .opDup, .opSmallInt 3, .opMul, .opSmallInt 4, .opAdd, .opDup, .op1Add, .opRoll, .opOver, .op1Add, .opRoll, .opRot, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .op1Add, .op2Dup, .opNumEqual, .opUntil, .op2Drop]
private def p3Fn7_b2 : List UInt8 := [0x54, 0x7a, 0x54, 0x7a, 0x8c, 0x76, 0x91, 0x66, 0x75, 0x51, 0x65, 0x76, 0x53, 0x95, 0x54, 0x93, 0x76, 0x8b, 0x7a, 0x78, 0x8b, 0x7a, 0x7b, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x8b, 0x6e, 0x9c, 0x66, 0x6d]
theorem p3Fn7_sz_c2 : p3Fn7_c2.size = 33 := rfl
private theorem p3Fn7_enc_c2 : p3Fn7_b2 = (p3Fn7_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn7_val_c2 : p3Fn7_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn7_t0_0 : Array Opcode := p3Fn7_c0 ++ p3Fn7_c1
theorem p3Fn7_t0_0_size : p3Fn7_t0_0.size = 80 := by simp [p3Fn7_t0_0, Array.size_append, p3Fn7_sz_c0, p3Fn7_sz_c1]
def p3FnOps_7 : Array Opcode := p3Fn7_t0_0 ++ p3Fn7_c2
theorem p3FnOps_7_size : p3FnOps_7.size = 113 := by simp [p3FnOps_7, Array.size_append, p3Fn7_t0_0_size, p3Fn7_sz_c2]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_7 : decodeBytecode p3FnBody_7 = some p3FnOps_7 := by
  apply decode_of_chunks_eq p3FnBody_7 p3FnOps_7
    [p3Fn7_b0, p3Fn7_b1, p3Fn7_b2]
    [p3Fn7_c0, p3Fn7_c1, p3Fn7_c2]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_7.data.toList [] [] [p3Fn7_b0, p3Fn7_b1, p3Fn7_b2] (by decide)
    simpa using h
  · simp only [p3Fn7_t0_0, p3FnOps_7, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl
    · exact p3Fn7_enc_c0
    · exact p3Fn7_enc_c1
    · exact p3Fn7_enc_c2
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact p3Fn7_val_c0
    · exact p3Fn7_val_c1
    · exact p3Fn7_val_c2
theorem p3Fn7_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_7[0 + i]'(by rw [p3FnOps_7_size]; omega) = p3Fn7_c0[i]'hi := by
  unfold p3FnOps_7
  rw [Array.getElem_append_left (by rw [p3Fn7_t0_0_size]; omega)]
  unfold p3Fn7_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn7_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn7_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_7[40 + i]'(by rw [p3FnOps_7_size]; omega) = p3Fn7_c1[i]'hi := by
  unfold p3FnOps_7
  rw [Array.getElem_append_left (by rw [p3Fn7_t0_0_size]; omega)]
  unfold p3Fn7_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn7_sz_c0]; omega)]
  simp only [p3Fn7_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn7_op_c2 (i : Nat) (hi : i < 33) :
    p3FnOps_7[80 + i]'(by rw [p3FnOps_7_size]; omega) = p3Fn7_c2[i]'hi := by
  unfold p3FnOps_7
  rw [Array.getElem_append_right (by rw [p3Fn7_t0_0_size]; omega)]
  simp only [p3Fn7_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn8_c0 : Array Opcode := #[.push (.direct 32) (ByteArray.mk #[0x01, 0xf0, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opBegin, .opSmallInt 8, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opToAltStack, .opSize, .opNot, .opUntil]
private def p3Fn8_b0 : List UInt8 := [0x20, 0x01, 0xf0, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x65, 0x58, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x52, 0x79, 0x00, 0x8a, 0x6b, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x7a, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x6c, 0x01, 0x2f, 0x8a, 0x6b, 0x82, 0x91, 0x66]
theorem p3Fn8_sz_c0 : p3Fn8_c0.size = 40 := rfl
private theorem p3Fn8_enc_c0 : p3Fn8_b0 = (p3Fn8_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn8_val_c0 : p3Fn8_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn8_c1 : Array Opcode := #[.opDrop, .opDup, .push .op0 ByteArray.empty, .opInvoke, .opDup, .push .op0 ByteArray.empty, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 15, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 10, .opRoll, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opNip, .opNip, .opNip, .opNip, .opNip, .opNip]
private def p3Fn8_b1 : List UInt8 := [0x75, 0x76, 0x00, 0x8a, 0x76, 0x00, 0x8a, 0x6c, 0x6c, 0x6c, 0x6c, 0x5f, 0x8a, 0x5f, 0x8a, 0x5a, 0x7a, 0x01, 0x2f, 0x8a, 0x77, 0x77, 0x77, 0x77, 0x77, 0x77]
theorem p3Fn8_sz_c1 : p3Fn8_c1.size = 25 := rfl
private theorem p3Fn8_enc_c1 : p3Fn8_b1 = (p3Fn8_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn8_val_c1 : p3Fn8_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3FnOps_8 : Array Opcode := p3Fn8_c0 ++ p3Fn8_c1
theorem p3FnOps_8_size : p3FnOps_8.size = 65 := by simp [p3FnOps_8, Array.size_append, p3Fn8_sz_c0, p3Fn8_sz_c1]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_8 : decodeBytecode p3FnBody_8 = some p3FnOps_8 := by
  apply decode_of_chunks_eq p3FnBody_8 p3FnOps_8
    [p3Fn8_b0, p3Fn8_b1]
    [p3Fn8_c0, p3Fn8_c1]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_8.data.toList [] [] [p3Fn8_b0, p3Fn8_b1] (by decide)
    simpa using h
  · simp only [p3FnOps_8, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl
    · exact p3Fn8_enc_c0
    · exact p3Fn8_enc_c1
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact p3Fn8_val_c0
    · exact p3Fn8_val_c1
theorem p3Fn8_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_8[0 + i]'(by rw [p3FnOps_8_size]; omega) = p3Fn8_c0[i]'hi := by
  unfold p3FnOps_8
  rw [Array.getElem_append_left (by rw [p3Fn8_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn8_op_c1 (i : Nat) (hi : i < 25) :
    p3FnOps_8[40 + i]'(by rw [p3FnOps_8_size]; omega) = p3Fn8_c1[i]'hi := by
  unfold p3FnOps_8
  rw [Array.getElem_append_right (by rw [p3Fn8_sz_c0]; omega)]
  simp only [p3Fn8_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn9_c0 : Array Opcode := #[.opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 13, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 9, .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 16, .opPick, .opSmallInt 16, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 16, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opRoll, .push (.direct 1) (ByteArray.mk #[0x13]), .opRoll, .opSmallInt 8, .opRoll]
private def p3Fn9_b0 : List UInt8 := [0x5d, 0x79, 0x5d, 0x79, 0x5d, 0x79, 0x5d, 0x79, 0x5d, 0x79, 0x5d, 0x79, 0x51, 0x8a, 0x56, 0x79, 0x59, 0x8a, 0x60, 0x79, 0x60, 0x79, 0x60, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x60, 0x8a, 0x01, 0x13, 0x7a, 0x01, 0x13, 0x7a, 0x01, 0x13, 0x7a, 0x58, 0x7a]
theorem p3Fn9_sz_c0 : p3Fn9_c0.size = 40 := rfl
private theorem p3Fn9_enc_c0 : p3Fn9_b0 = (p3Fn9_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn9_val_c0 : p3Fn9_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn9_c1 : Array Opcode := #[.opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .opSmallInt 9, .opRoll, .push (.direct 6) (ByteArray.mk #[0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 12, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 9]
private def p3Fn9_b1 : List UInt8 := [0x58, 0x7a, 0x58, 0x7a, 0x01, 0x28, 0x8a, 0x59, 0x7a, 0x06, 0x00, 0xc0, 0xff, 0xff, 0xff, 0x3f, 0x00, 0x8a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5d, 0x7a, 0x5c, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x58, 0x7a, 0x01, 0x29, 0x8a, 0x54, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x54, 0x7a, 0x5a, 0x7a, 0x59]
theorem p3Fn9_sz_c1 : p3Fn9_c1.size = 40 := rfl
private theorem p3Fn9_enc_c1 : p3Fn9_b1 = (p3Fn9_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn9_val_c1 : p3Fn9_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn9_c2 : Array Opcode := #[.opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0x29]), .opInvoke, .opSmallInt 7, .opRoll, .op1Sub, .opSmallInt 7, .opRoll, .opRot, .opSmallInt 7, .opRoll, .opSmallInt 3, .opRoll]
private def p3Fn9_b2 : List UInt8 := [0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x01, 0x29, 0x8a, 0x57, 0x7a, 0x8c, 0x57, 0x7a, 0x7b, 0x57, 0x7a, 0x53, 0x7a]
theorem p3Fn9_sz_c2 : p3Fn9_c2.size = 17 := rfl
private theorem p3Fn9_enc_c2 : p3Fn9_b2 = (p3Fn9_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn9_val_c2 : p3Fn9_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn9_t0_0 : Array Opcode := p3Fn9_c0 ++ p3Fn9_c1
theorem p3Fn9_t0_0_size : p3Fn9_t0_0.size = 80 := by simp [p3Fn9_t0_0, Array.size_append, p3Fn9_sz_c0, p3Fn9_sz_c1]
def p3FnOps_9 : Array Opcode := p3Fn9_t0_0 ++ p3Fn9_c2
theorem p3FnOps_9_size : p3FnOps_9.size = 97 := by simp [p3FnOps_9, Array.size_append, p3Fn9_t0_0_size, p3Fn9_sz_c2]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_9 : decodeBytecode p3FnBody_9 = some p3FnOps_9 := by
  apply decode_of_chunks_eq p3FnBody_9 p3FnOps_9
    [p3Fn9_b0, p3Fn9_b1, p3Fn9_b2]
    [p3Fn9_c0, p3Fn9_c1, p3Fn9_c2]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_9.data.toList [] [] [p3Fn9_b0, p3Fn9_b1, p3Fn9_b2] (by decide)
    simpa using h
  · simp only [p3Fn9_t0_0, p3FnOps_9, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl
    · exact p3Fn9_enc_c0
    · exact p3Fn9_enc_c1
    · exact p3Fn9_enc_c2
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact p3Fn9_val_c0
    · exact p3Fn9_val_c1
    · exact p3Fn9_val_c2
theorem p3Fn9_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_9[0 + i]'(by rw [p3FnOps_9_size]; omega) = p3Fn9_c0[i]'hi := by
  unfold p3FnOps_9
  rw [Array.getElem_append_left (by rw [p3Fn9_t0_0_size]; omega)]
  unfold p3Fn9_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn9_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn9_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_9[40 + i]'(by rw [p3FnOps_9_size]; omega) = p3Fn9_c1[i]'hi := by
  unfold p3FnOps_9
  rw [Array.getElem_append_left (by rw [p3Fn9_t0_0_size]; omega)]
  unfold p3Fn9_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn9_sz_c0]; omega)]
  simp only [p3Fn9_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn9_op_c2 (i : Nat) (hi : i < 17) :
    p3FnOps_9[80 + i]'(by rw [p3FnOps_9_size]; omega) = p3Fn9_c2[i]'hi := by
  unfold p3FnOps_9
  rw [Array.getElem_append_right (by rw [p3Fn9_t0_0_size]; omega)]
  simp only [p3Fn9_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn10_c0 : Array Opcode := #[.opDup, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opOver, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opDup, .opSmallInt 2, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opOver, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opOver, .opSmallInt 5, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .opInvoke]
private def p3Fn10_b0 : List UInt8 := [0x76, 0x78, 0x00, 0x8a, 0x76, 0x78, 0x00, 0x8a, 0x76, 0x78, 0x00, 0x8a, 0x51, 0x76, 0x52, 0x79, 0x00, 0x8a, 0x78, 0x54, 0x79, 0x00, 0x8a, 0x78, 0x55, 0x79, 0x00, 0x8a, 0x53, 0x79, 0x57, 0x79, 0x00, 0x8a, 0x53, 0x79, 0x58, 0x79, 0x00, 0x8a]
theorem p3Fn10_sz_c0 : p3Fn10_c0.size = 40 := rfl
private theorem p3Fn10_enc_c0 : p3Fn10_b0 = (p3Fn10_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn10_val_c0 : p3Fn10_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn10_c1 : Array Opcode := #[.opSmallInt 3, .opPick, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 12, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 13, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 14, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 15, .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 16, .opPick]
private def p3Fn10_b1 : List UInt8 := [0x53, 0x79, 0x59, 0x79, 0x00, 0x8a, 0x53, 0x79, 0x5a, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x5c, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x5d, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x5e, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x5f, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x60, 0x79]
theorem p3Fn10_sz_c1 : p3Fn10_c1.size = 40 := rfl
private theorem p3Fn10_enc_c1 : p3Fn10_b1 = (p3Fn10_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn10_val_c1 : p3Fn10_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn10_c2 : Array Opcode := #[.push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3c]), .opInvoke]
private def p3Fn10_b2 : List UInt8 := [0x00, 0x8a, 0x57, 0x79, 0x01, 0x11, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x01, 0x12, 0x79, 0x00, 0x8a, 0x57, 0x79, 0x01, 0x13, 0x79, 0x00, 0x8a, 0x01, 0x3c, 0x8a]
theorem p3Fn10_sz_c2 : p3Fn10_c2.size = 22 := rfl
private theorem p3Fn10_enc_c2 : p3Fn10_b2 = (p3Fn10_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn10_val_c2 : p3Fn10_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn10_t0_0 : Array Opcode := p3Fn10_c0 ++ p3Fn10_c1
theorem p3Fn10_t0_0_size : p3Fn10_t0_0.size = 80 := by simp [p3Fn10_t0_0, Array.size_append, p3Fn10_sz_c0, p3Fn10_sz_c1]
def p3FnOps_10 : Array Opcode := p3Fn10_t0_0 ++ p3Fn10_c2
theorem p3FnOps_10_size : p3FnOps_10.size = 102 := by simp [p3FnOps_10, Array.size_append, p3Fn10_t0_0_size, p3Fn10_sz_c2]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_10 : decodeBytecode p3FnBody_10 = some p3FnOps_10 := by
  apply decode_of_chunks_eq p3FnBody_10 p3FnOps_10
    [p3Fn10_b0, p3Fn10_b1, p3Fn10_b2]
    [p3Fn10_c0, p3Fn10_c1, p3Fn10_c2]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_10.data.toList [] [] [p3Fn10_b0, p3Fn10_b1, p3Fn10_b2] (by decide)
    simpa using h
  · simp only [p3Fn10_t0_0, p3FnOps_10, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl
    · exact p3Fn10_enc_c0
    · exact p3Fn10_enc_c1
    · exact p3Fn10_enc_c2
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact p3Fn10_val_c0
    · exact p3Fn10_val_c1
    · exact p3Fn10_val_c2
theorem p3Fn10_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_10[0 + i]'(by rw [p3FnOps_10_size]; omega) = p3Fn10_c0[i]'hi := by
  unfold p3FnOps_10
  rw [Array.getElem_append_left (by rw [p3Fn10_t0_0_size]; omega)]
  unfold p3Fn10_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn10_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn10_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_10[40 + i]'(by rw [p3FnOps_10_size]; omega) = p3Fn10_c1[i]'hi := by
  unfold p3FnOps_10
  rw [Array.getElem_append_left (by rw [p3Fn10_t0_0_size]; omega)]
  unfold p3Fn10_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn10_sz_c0]; omega)]
  simp only [p3Fn10_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn10_op_c2 (i : Nat) (hi : i < 22) :
    p3FnOps_10[80 + i]'(by rw [p3FnOps_10_size]; omega) = p3Fn10_c2[i]'hi := by
  unfold p3FnOps_10
  rw [Array.getElem_append_right (by rw [p3Fn10_t0_0_size]; omega)]
  simp only [p3Fn10_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn11_c0 : Array Opcode := #[.opSmallInt 7, .opRoll, .opSmallInt 1, .opSplit, .opSwap, .opBin2Num, .opSplit, .opSwap, .opSize, .opIf, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x11]), .opNum2Bin, .opSwap, .opBegin, .opSmallInt 8, .opSplit, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opRot, .opSwap, .opCat, .opSwap, .opSize, .opNot, .opUntil, .opDrop, .opBin2Num, .opElse, .opDrop, .push .op0 ByteArray.empty, .opEndIf, .opSmallInt 5, .opRoll, .opDup, .opSmallInt 4, .opMod, .opSwap, .opSmallInt 2]
private def p3Fn11_b0 : List UInt8 := [0x57, 0x7a, 0x51, 0x7f, 0x7c, 0x81, 0x7f, 0x7c, 0x82, 0x63, 0x00, 0x01, 0x11, 0x80, 0x7c, 0x65, 0x58, 0x7f, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7b, 0x7c, 0x7e, 0x7c, 0x82, 0x91, 0x66, 0x75, 0x81, 0x67, 0x75, 0x00, 0x68, 0x55, 0x7a, 0x76, 0x54, 0x97, 0x7c, 0x52]
theorem p3Fn11_sz_c0 : p3Fn11_c0.size = 40 := rfl
private theorem p3Fn11_enc_c0 : p3Fn11_b0 = (p3Fn11_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn11_val_c0 : p3Fn11_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn11_c1 : Array Opcode := #[.opRShiftNum, .opSwap, .opRot, .opSwap, .opDup, .opIf, .opDup, .opSmallInt 1, .opNumEqual, .opIf, .opDrop, .op1Add, .opElse, .opSmallInt 7, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opMul, .opSmallInt 1, .opSwap, .opLShiftNum, .opAdd, .opEndIf, .opElse, .opDrop, .opEndIf, .opSmallInt 5, .opRoll, .opOver, .opMul, .opSmallInt 8, .opRoll, .opAdd, .opSmallInt 5, .opRoll, .opSmallInt 2, .opPick, .opMul, .opSmallInt 7, .opRoll, .opAdd]
private def p3Fn11_b1 : List UInt8 := [0x8e, 0x7c, 0x7b, 0x7c, 0x76, 0x63, 0x76, 0x51, 0x9c, 0x63, 0x75, 0x8b, 0x67, 0x57, 0x93, 0x02, 0x88, 0x00, 0x95, 0x51, 0x7c, 0x8d, 0x93, 0x68, 0x67, 0x75, 0x68, 0x55, 0x7a, 0x78, 0x95, 0x58, 0x7a, 0x93, 0x55, 0x7a, 0x52, 0x79, 0x95, 0x57, 0x7a, 0x93]
theorem p3Fn11_sz_c1 : p3Fn11_c1.size = 40 := rfl
private theorem p3Fn11_enc_c1 : p3Fn11_b1 = (p3Fn11_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn11_val_c1 : p3Fn11_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn11_c2 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 3, .opPick, .opMul, .opSmallInt 6, .opRoll, .opAdd, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 3, .opRoll]
private def p3Fn11_b2 : List UInt8 := [0x55, 0x7a, 0x53, 0x79, 0x95, 0x56, 0x7a, 0x93, 0x53, 0x7a, 0x75, 0x53, 0x7a]
theorem p3Fn11_sz_c2 : p3Fn11_c2.size = 13 := rfl
private theorem p3Fn11_enc_c2 : p3Fn11_b2 = (p3Fn11_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn11_val_c2 : p3Fn11_c2.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn11_t0_0 : Array Opcode := p3Fn11_c0 ++ p3Fn11_c1
theorem p3Fn11_t0_0_size : p3Fn11_t0_0.size = 80 := by simp [p3Fn11_t0_0, Array.size_append, p3Fn11_sz_c0, p3Fn11_sz_c1]
def p3FnOps_11 : Array Opcode := p3Fn11_t0_0 ++ p3Fn11_c2
theorem p3FnOps_11_size : p3FnOps_11.size = 93 := by simp [p3FnOps_11, Array.size_append, p3Fn11_t0_0_size, p3Fn11_sz_c2]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_11 : decodeBytecode p3FnBody_11 = some p3FnOps_11 := by
  apply decode_of_chunks_eq p3FnBody_11 p3FnOps_11
    [p3Fn11_b0, p3Fn11_b1, p3Fn11_b2]
    [p3Fn11_c0, p3Fn11_c1, p3Fn11_c2]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_11.data.toList [] [] [p3Fn11_b0, p3Fn11_b1, p3Fn11_b2] (by decide)
    simpa using h
  · simp only [p3Fn11_t0_0, p3FnOps_11, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl
    · exact p3Fn11_enc_c0
    · exact p3Fn11_enc_c1
    · exact p3Fn11_enc_c2
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact p3Fn11_val_c0
    · exact p3Fn11_val_c1
    · exact p3Fn11_val_c2
theorem p3Fn11_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_11[0 + i]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c0[i]'hi := by
  unfold p3FnOps_11
  rw [Array.getElem_append_left (by rw [p3Fn11_t0_0_size]; omega)]
  unfold p3Fn11_t0_0
  rw [Array.getElem_append_left (by rw [p3Fn11_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn11_op_c1 (i : Nat) (hi : i < 40) :
    p3FnOps_11[40 + i]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c1[i]'hi := by
  unfold p3FnOps_11
  rw [Array.getElem_append_left (by rw [p3Fn11_t0_0_size]; omega)]
  unfold p3Fn11_t0_0
  rw [Array.getElem_append_right (by rw [p3Fn11_sz_c0]; omega)]
  simp only [p3Fn11_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
theorem p3Fn11_op_c2 (i : Nat) (hi : i < 13) :
    p3FnOps_11[80 + i]'(by rw [p3FnOps_11_size]; omega) = p3Fn11_c2[i]'hi := by
  unfold p3FnOps_11
  rw [Array.getElem_append_right (by rw [p3Fn11_t0_0_size]; omega)]
  simp only [p3Fn11_t0_0_size, show 80 + i - 80 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn12_c0 : Array Opcode := #[.opSmallInt 3, .opRoll, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 4, .opRoll, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opSmallInt 4, .opRoll, .opAdd, .opTuck, .opMul, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opOver, .opSmallInt 3, .opRoll, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opRot, .opRot, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opBin2Num, .opSwap, .opBin2Num]
private def p3Fn12_b0 : List UInt8 := [0x53, 0x7a, 0x02, 0x88, 0x00, 0x8d, 0x54, 0x7a, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x54, 0x7a, 0x93, 0x7d, 0x95, 0x02, 0x88, 0x00, 0x8d, 0x78, 0x53, 0x7a, 0x95, 0x93, 0x02, 0x88, 0x00, 0x8d, 0x7b, 0x7b, 0x95, 0x93, 0x01, 0x55, 0x80, 0x01, 0x11, 0x7f, 0x01, 0x11, 0x7f, 0x01, 0x11, 0x7f, 0x01, 0x11, 0x7f, 0x81, 0x7c, 0x81]
theorem p3Fn12_sz_c0 : p3Fn12_c0.size = 40 := rfl
private theorem p3Fn12_enc_c0 : p3Fn12_b0 = (p3Fn12_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn12_val_c0 : p3Fn12_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn12_c1 : Array Opcode := #[.op2Dup, .opAdd, .opSmallInt 4, .opRoll, .opBin2Num, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opSmallInt 3, .opRoll, .opBin2Num, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opBin2Num, .opRot, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opSwap]
private def p3Fn12_b1 : List UInt8 := [0x6e, 0x93, 0x54, 0x7a, 0x81, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x53, 0x7a, 0x81, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x7b, 0x81, 0x7b, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x7c]
theorem p3Fn12_sz_c1 : p3Fn12_c1.size = 23 := rfl
private theorem p3Fn12_enc_c1 : p3Fn12_b1 = (p3Fn12_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn12_val_c1 : p3Fn12_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3FnOps_12 : Array Opcode := p3Fn12_c0 ++ p3Fn12_c1
theorem p3FnOps_12_size : p3FnOps_12.size = 63 := by simp [p3FnOps_12, Array.size_append, p3Fn12_sz_c0, p3Fn12_sz_c1]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_12 : decodeBytecode p3FnBody_12 = some p3FnOps_12 := by
  apply decode_of_chunks_eq p3FnBody_12 p3FnOps_12
    [p3Fn12_b0, p3Fn12_b1]
    [p3Fn12_c0, p3Fn12_c1]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_12.data.toList [] [] [p3Fn12_b0, p3Fn12_b1] (by decide)
    simpa using h
  · simp only [p3FnOps_12, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl
    · exact p3Fn12_enc_c0
    · exact p3Fn12_enc_c1
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact p3Fn12_val_c0
    · exact p3Fn12_val_c1
theorem p3Fn12_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_12[0 + i]'(by rw [p3FnOps_12_size]; omega) = p3Fn12_c0[i]'hi := by
  unfold p3FnOps_12
  rw [Array.getElem_append_left (by rw [p3Fn12_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn12_op_c1 (i : Nat) (hi : i < 23) :
    p3FnOps_12[40 + i]'(by rw [p3FnOps_12_size]; omega) = p3Fn12_c1[i]'hi := by
  unfold p3FnOps_12
  rw [Array.getElem_append_right (by rw [p3Fn12_sz_c0]; omega)]
  simp only [p3Fn12_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3Fn13_c0 : Array Opcode := #[.op2Dup, .opAdd, .opRot, .opRot, .opSub, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x11]), .opNum2Bin, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opCat, .opDup, .opDup, .opCat, .opCat, .opBin2Num, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x1a]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x1a]), .opSplit, .opSmallInt 2, .opRoll, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 2, .opRoll, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 2, .opRoll, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opMul]
private def p3Fn13_b0 : List UInt8 := [0x6e, 0x93, 0x7b, 0x7b, 0x94, 0x00, 0x01, 0x11, 0x80, 0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x7e, 0x76, 0x76, 0x7e, 0x7e, 0x81, 0x93, 0x01, 0x4e, 0x80, 0x01, 0x1a, 0x7f, 0x01, 0x1a, 0x7f, 0x52, 0x7a, 0x81, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x52, 0x7a, 0x81, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x52, 0x7a, 0x81, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x95]
theorem p3Fn13_sz_c0 : p3Fn13_c0.size = 40 := rfl
private theorem p3Fn13_enc_c0 : p3Fn13_b0 = (p3Fn13_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn13_val_c0 : p3Fn13_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn13_c1 : Array Opcode := #[.opSwap, .opSmallInt 5, .opRoll, .opMul, .opAdd, .opSwap, .opSmallInt 4, .opRoll, .opMul, .opAdd, .opRot, .opMul, .opAdd]
private def p3Fn13_b1 : List UInt8 := [0x7c, 0x55, 0x7a, 0x95, 0x93, 0x7c, 0x54, 0x7a, 0x95, 0x93, 0x7b, 0x95, 0x93]
theorem p3Fn13_sz_c1 : p3Fn13_c1.size = 13 := rfl
private theorem p3Fn13_enc_c1 : p3Fn13_b1 = (p3Fn13_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn13_val_c1 : p3Fn13_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3FnOps_13 : Array Opcode := p3Fn13_c0 ++ p3Fn13_c1
theorem p3FnOps_13_size : p3FnOps_13.size = 53 := by simp [p3FnOps_13, Array.size_append, p3Fn13_sz_c0, p3Fn13_sz_c1]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_13 : decodeBytecode p3FnBody_13 = some p3FnOps_13 := by
  apply decode_of_chunks_eq p3FnBody_13 p3FnOps_13
    [p3Fn13_b0, p3Fn13_b1]
    [p3Fn13_c0, p3Fn13_c1]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_13.data.toList [] [] [p3Fn13_b0, p3Fn13_b1] (by decide)
    simpa using h
  · simp only [p3FnOps_13, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl
    · exact p3Fn13_enc_c0
    · exact p3Fn13_enc_c1
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact p3Fn13_val_c0
    · exact p3Fn13_val_c1
theorem p3Fn13_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_13[0 + i]'(by rw [p3FnOps_13_size]; omega) = p3Fn13_c0[i]'hi := by
  unfold p3FnOps_13
  rw [Array.getElem_append_left (by rw [p3Fn13_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn13_op_c1 (i : Nat) (hi : i < 13) :
    p3FnOps_13[40 + i]'(by rw [p3FnOps_13_size]; omega) = p3Fn13_c1[i]'hi := by
  unfold p3FnOps_13
  rw [Array.getElem_append_right (by rw [p3Fn13_sz_c0]; omega)]
  simp only [p3Fn13_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3FnOps_14 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xbb, 0x00]), .opNum2Bin, .opRot, .push (.direct 2) (ByteArray.mk #[0xbb, 0x00]), .opNum2Bin, .opRot, .push (.direct 2) (ByteArray.mk #[0xbb, 0x00]), .opNum2Bin, .opRot, .opBegin, .opRot, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opToAltStack, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opToAltStack, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .push (.direct 1) (ByteArray.mk #[0x11]), .opSplit, .opToAltStack, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSwap, .opRot, .opSize, .opNot, .opUntil, .op2Drop, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_14 : decodeBytecode p3FnBody_14 = some p3FnOps_14 :=
  decode_direct_small p3FnBody_14 p3FnOps_14 (by decide) (by decide)
theorem p3FnOps_14_size : p3FnOps_14.size = 41 := rfl
def p3Fn15_c0 : Array Opcode := #[.opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 8, .opPick, .opSmallInt 5, .opRoll, .opRShiftNum, .opSmallInt 4, .opRoll, .opAdd, .opSmallInt 6, .opRoll, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .opMul, .opSplit, .opRot, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 1, .opRShiftNum, .opBegin, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]
private def p3Fn15_b0 : List UInt8 := [0x56, 0x7a, 0x01, 0x20, 0x7f, 0x58, 0x79, 0x55, 0x7a, 0x8e, 0x54, 0x7a, 0x93, 0x56, 0x7a, 0x54, 0x79, 0x01, 0x40, 0x95, 0x7f, 0x7b, 0x54, 0x7a, 0x53, 0x7a, 0x55, 0x7a, 0x51, 0x8e, 0x65, 0x6b, 0x01, 0x18, 0x8a, 0x01, 0x18, 0x8a, 0x6c, 0x8c, 0x76, 0x91, 0x66, 0x75]
theorem p3Fn15_sz_c0 : p3Fn15_c0.size = 40 := rfl
private theorem p3Fn15_enc_c0 : p3Fn15_b0 = (p3Fn15_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn15_val_c0 : p3Fn15_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn15_c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push .op0 ByteArray.empty, .opEqualVerify, .opSmallInt 5, .opRoll, .opRot, .opSmallInt 5, .opRoll, .opSwap, .push (.direct 1) (ByteArray.mk #[0x20]), .opSub, .push (.direct 1) (ByteArray.mk #[0x20]), .opMul, .opAdd, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop, .opEqualVerify]
private def p3Fn15_b1 : List UInt8 := [0x01, 0x18, 0x8a, 0x00, 0x88, 0x55, 0x7a, 0x7b, 0x55, 0x7a, 0x7c, 0x01, 0x20, 0x94, 0x01, 0x20, 0x95, 0x93, 0x7f, 0x77, 0x01, 0x20, 0x7f, 0x75, 0x88]
theorem p3Fn15_sz_c1 : p3Fn15_c1.size = 21 := rfl
private theorem p3Fn15_enc_c1 : p3Fn15_b1 = (p3Fn15_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn15_val_c1 : p3Fn15_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3FnOps_15 : Array Opcode := p3Fn15_c0 ++ p3Fn15_c1
theorem p3FnOps_15_size : p3FnOps_15.size = 61 := by simp [p3FnOps_15, Array.size_append, p3Fn15_sz_c0, p3Fn15_sz_c1]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_15 : decodeBytecode p3FnBody_15 = some p3FnOps_15 := by
  apply decode_of_chunks_eq p3FnBody_15 p3FnOps_15
    [p3Fn15_b0, p3Fn15_b1]
    [p3Fn15_c0, p3Fn15_c1]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_15.data.toList [] [] [p3Fn15_b0, p3Fn15_b1] (by decide)
    simpa using h
  · simp only [p3FnOps_15, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl
    · exact p3Fn15_enc_c0
    · exact p3Fn15_enc_c1
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact p3Fn15_val_c0
    · exact p3Fn15_val_c1
theorem p3Fn15_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_15[0 + i]'(by rw [p3FnOps_15_size]; omega) = p3Fn15_c0[i]'hi := by
  unfold p3FnOps_15
  rw [Array.getElem_append_left (by rw [p3Fn15_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn15_op_c1 (i : Nat) (hi : i < 21) :
    p3FnOps_15[40 + i]'(by rw [p3FnOps_15_size]; omega) = p3Fn15_c1[i]'hi := by
  unfold p3FnOps_15
  rw [Array.getElem_append_right (by rw [p3Fn15_sz_c0]; omega)]
  simp only [p3Fn15_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3FnOps_16 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 3, .opMul, .opDepth, .opSwap, .opSub, .opDup, .opPick, .opOver, .opPick, .opRot, .op1Sub, .opPick, .opSmallInt 5, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_16 : decodeBytecode p3FnBody_16 = some p3FnOps_16 :=
  decode_direct_small p3FnBody_16 p3FnOps_16 (by decide) (by decide)
theorem p3FnOps_16_size : p3FnOps_16.size = 38 := rfl
def p3Fn17_c0 : Array Opcode := #[.opSmallInt 7, .opPick, .opToAltStack, .opSmallInt 6, .opPick, .opToAltStack, .opSmallInt 5, .opPick, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 7, .opPick, .opSmallInt 9, .opInvoke, .opRot, .opSmallInt 1, .opSmallInt 3, .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 7, .opRoll, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 4, .opRoll]
private def p3Fn17_b0 : List UInt8 := [0x57, 0x79, 0x6b, 0x56, 0x79, 0x6b, 0x55, 0x79, 0x6b, 0x53, 0x79, 0x53, 0x79, 0x53, 0x79, 0x57, 0x79, 0x59, 0x8a, 0x7b, 0x51, 0x53, 0x8a, 0x5f, 0x8a, 0x53, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x51, 0x8a, 0x57, 0x7a, 0x09, 0x01, 0x00, 0x00, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x00, 0x8a, 0x54, 0x7a]
theorem p3Fn17_sz_c0 : p3Fn17_c0.size = 40 := rfl
private theorem p3Fn17_enc_c0 : p3Fn17_b0 = (p3Fn17_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn17_val_c0 : p3Fn17_c0.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3Fn17_c1 : Array Opcode := #[.op1Sub, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 7, .opRoll, .opSmallInt 3, .opRoll]
private def p3Fn17_b1 : List UInt8 := [0x8c, 0x57, 0x7a, 0x57, 0x7a, 0x57, 0x7a, 0x53, 0x7a]
theorem p3Fn17_sz_c1 : p3Fn17_c1.size = 9 := rfl
private theorem p3Fn17_enc_c1 : p3Fn17_b1 = (p3Fn17_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem p3Fn17_val_c1 : p3Fn17_c1.all validOpEncoding = true := array_all_of_list_all (by decide)
def p3FnOps_17 : Array Opcode := p3Fn17_c0 ++ p3Fn17_c1
theorem p3FnOps_17_size : p3FnOps_17.size = 49 := by simp [p3FnOps_17, Array.size_append, p3Fn17_sz_c0, p3Fn17_sz_c1]
set_option maxRecDepth 100000 in
theorem decode_p3FnBody_17 : decodeBytecode p3FnBody_17 = some p3FnOps_17 := by
  apply decode_of_chunks_eq p3FnBody_17 p3FnOps_17
    [p3Fn17_b0, p3Fn17_b1]
    [p3Fn17_c0, p3Fn17_c1]
  · have h := p3EqChunkStreams_sound 2000 p3FnBody_17.data.toList [] [] [p3Fn17_b0, p3Fn17_b1] (by decide)
    simpa using h
  · simp only [p3FnOps_17, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl
    · exact p3Fn17_enc_c0
    · exact p3Fn17_enc_c1
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact p3Fn17_val_c0
    · exact p3Fn17_val_c1
theorem p3Fn17_op_c0 (i : Nat) (hi : i < 40) :
    p3FnOps_17[0 + i]'(by rw [p3FnOps_17_size]; omega) = p3Fn17_c0[i]'hi := by
  unfold p3FnOps_17
  rw [Array.getElem_append_left (by rw [p3Fn17_sz_c0]; omega)]
  simp only [Nat.zero_add]; rfl
theorem p3Fn17_op_c1 (i : Nat) (hi : i < 9) :
    p3FnOps_17[40 + i]'(by rw [p3FnOps_17_size]; omega) = p3Fn17_c1[i]'hi := by
  unfold p3FnOps_17
  rw [Array.getElem_append_right (by rw [p3Fn17_sz_c0]; omega)]
  simp only [p3Fn17_sz_c0, show 40 + i - 40 = 0 + i by omega]
  simp only [Nat.zero_add]; rfl
def p3FnOps_18 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x00]), .opLShiftNum, .opAdd, .opOver, .push (.direct 2) (ByteArray.mk #[0xa0, 0x01]), .opLShiftNum, .opAdd, .opOver, .opSmallInt 4, .opPick, .opSmallInt 3, .opPick, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd0, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 3, .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x01]), .opLShiftNum, .opAdd, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 5, .opRoll, .opAdd, .push (.direct 2) (ByteArray.mk #[0xd0, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opAdd, .push (.direct 2) (ByteArray.mk #[0xa0, 0x01]), .opLShiftNum, .opAdd]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_18 : decodeBytecode p3FnBody_18 = some p3FnOps_18 :=
  decode_direct_small p3FnBody_18 p3FnOps_18 (by decide) (by decide)
theorem p3FnOps_18_size : p3FnOps_18.size = 43 := rfl
def p3FnOps_19 : Array Opcode := #[.opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 3, .opPick, .opSmallInt 14, .opRoll, .opSmallInt 14, .opRoll, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opOver, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xfe, 0xff, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 3, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opRot, .opRot, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_19 : decodeBytecode p3FnBody_19 = some p3FnOps_19 :=
  decode_direct_small p3FnBody_19 p3FnOps_19 (by decide) (by decide)
theorem p3FnOps_19_size : p3FnOps_19.size = 42 := rfl
def p3FnOps_20 : Array Opcode := #[.opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_20 : decodeBytecode p3FnBody_20 = some p3FnOps_20 :=
  decode_direct_small p3FnBody_20 p3FnOps_20 (by decide) (by decide)
theorem p3FnOps_20_size : p3FnOps_20.size = 23 := rfl
def p3FnOps_21 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_21 : decodeBytecode p3FnBody_21 = some p3FnOps_21 :=
  decode_direct_small p3FnBody_21 p3FnOps_21 (by decide) (by decide)
theorem p3FnOps_21_size : p3FnOps_21.size = 21 := rfl
def p3FnOps_22 : Array Opcode := #[.opSmallInt 11, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 3, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 3, .opInvoke, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 3, .opInvoke, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 7, .opRoll, .opSmallInt 8, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 6, .opRoll, .opSmallInt 7, .opRoll, .opMul, .push (.direct 1) (ByteArray.mk #[0x1e]), .opInvoke, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_22 : decodeBytecode p3FnBody_22 = some p3FnOps_22 :=
  decode_direct_small p3FnBody_22 p3FnOps_22 (by decide) (by decide)
theorem p3FnOps_22_size : p3FnOps_22.size = 44 := rfl
def p3FnOps_23 : Array Opcode := #[.opSmallInt 3, .opRoll, .opOver, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opSmallInt 2, .opPick, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_23 : decodeBytecode p3FnBody_23 = some p3FnOps_23 :=
  decode_direct_small p3FnBody_23 p3FnOps_23 (by decide) (by decide)
theorem p3FnOps_23_size : p3FnOps_23.size = 20 := rfl
def p3FnOps_24 : Array Opcode := #[.opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .opLShiftNum, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .opLShiftNum, .opAdd, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .opLShiftNum, .opAdd, .opToAltStack, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .op1Sub, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 3, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_24 : decodeBytecode p3FnBody_24 = some p3FnOps_24 :=
  decode_direct_small p3FnBody_24 p3FnOps_24 (by decide) (by decide)
theorem p3FnOps_24_size : p3FnOps_24.size = 40 := rfl
def p3FnOps_25 : Array Opcode := #[.opToAltStack, .opSwap, .opToAltStack, .opFromAltStack, .opDup, .opSmallInt 2, .opMod, .opSwap, .opSmallInt 1, .opRShiftNum, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opRoll, .opCat, .opSha256, .opFromAltStack, .opDup, .opSmallInt 2, .opMod, .opSwap, .opSmallInt 1, .opRShiftNum, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opToAltStack, .opSwap, .opToAltStack, .opSwap, .opRoll, .opCat, .opSha256, .opFromAltStack, .opFromAltStack, .opRot, .opSwap]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_25 : decodeBytecode p3FnBody_25 = some p3FnOps_25 :=
  decode_direct_small p3FnBody_25 p3FnOps_25 (by decide) (by decide)
theorem p3FnOps_25_size : p3FnOps_25.size = 41 := rfl
def p3FnOps_26 : Array Opcode := #[.opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opLShiftNum, .opAdd, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .opLShiftNum, .opAdd, .opToAltStack, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .op1Sub, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 3, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_26 : decodeBytecode p3FnBody_26 = some p3FnOps_26 :=
  decode_direct_small p3FnBody_26 p3FnOps_26 (by decide) (by decide)
theorem p3FnOps_26_size : p3FnOps_26.size = 38 := rfl
def p3FnOps_27 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opSmallInt 16, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 15, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 13, .opRoll, .opSmallInt 10, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_27 : decodeBytecode p3FnBody_27 = some p3FnOps_27 :=
  decode_direct_small p3FnBody_27 p3FnOps_27 (by decide) (by decide)
theorem p3FnOps_27_size : p3FnOps_27.size = 37 := rfl
def p3FnOps_28 : Array Opcode := #[.opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 4, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 6, .opPick, .opSmallInt 6, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 5, .opInvoke, .opSmallInt 6, .opRoll, .op1Sub, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 3, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_28 : decodeBytecode p3FnBody_28 = some p3FnOps_28 :=
  decode_direct_small p3FnBody_28 p3FnOps_28 (by decide) (by decide)
theorem p3FnOps_28_size : p3FnOps_28.size = 36 := rfl
def p3FnOps_29 : Array Opcode := #[.opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 8, .opSplit, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x12]), .opNum2Bin, .opSwap, .opCat, .opCat, .push (.direct 1) (ByteArray.mk #[0x22]), .opSplit, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x12]), .opNum2Bin, .opSwap, .opCat, .opCat, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_29 : decodeBytecode p3FnBody_29 = some p3FnOps_29 :=
  decode_direct_small p3FnBody_29 p3FnOps_29 (by decide) (by decide)
theorem p3FnOps_29_size : p3FnOps_29.size = 28 := rfl
def p3FnOps_30 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 3, .opMul, .opDepth, .opSwap, .opSub, .opDup, .opPick, .opOver, .opPick, .opRot, .op1Sub, .opPick, .opSmallInt 5, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_30 : decodeBytecode p3FnBody_30 = some p3FnOps_30 :=
  decode_direct_small p3FnBody_30 p3FnOps_30 (by decide) (by decide)
theorem p3FnOps_30_size : p3FnOps_30.size = 32 := rfl
def p3FnOps_31 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x0c]), .opSplit, .push (.direct 2) (ByteArray.mk #[0xd0, 0x08]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x04]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x23, 0x01]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_31 : decodeBytecode p3FnBody_31 = some p3FnOps_31 :=
  decode_direct_small p3FnBody_31 p3FnOps_31 (by decide) (by decide)
theorem p3FnOps_31_size : p3FnOps_31.size = 18 := rfl
def p3FnOps_32 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 3, .opMul, .opDepth, .opSwap, .opSub, .opDup, .opPick, .opOver, .opPick, .opRot, .op1Sub, .opPick, .opRot, .opSmallInt 5, .opSmallInt 6, .opInvoke, .opRot, .opSmallInt 4, .opSmallInt 6, .opInvoke, .opRot, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_32 : decodeBytecode p3FnBody_32 = some p3FnOps_32 :=
  decode_direct_small p3FnBody_32 p3FnOps_32 (by decide) (by decide)
theorem p3FnOps_32_size : p3FnOps_32.size = 29 := rfl
def p3FnOps_33 : Array Opcode := #[.opSmallInt 3, .opPick, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opAdd, .opSmallInt 3, .opPick, .opMul, .opRot, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_33 : decodeBytecode p3FnBody_33 = some p3FnOps_33 :=
  decode_direct_small p3FnBody_33 p3FnOps_33 (by decide) (by decide)
theorem p3FnOps_33_size : p3FnOps_33.size = 18 := rfl
def p3FnOps_34 : Array Opcode := #[.opSmallInt 8, .opInvoke, .opSmallInt 1, .opSmallInt 8, .opInvoke, .push (.direct 5) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x08]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 9, .opNum2Bin, .opCat, .push (.direct 5) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x08]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 8, .opNum2Bin, .opCat]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_34 : decodeBytecode p3FnBody_34 = some p3FnOps_34 :=
  decode_direct_small p3FnBody_34 p3FnOps_34 (by decide) (by decide)
theorem p3FnOps_34_size : p3FnOps_34.size = 17 := rfl
def p3FnOps_35 : Array Opcode := #[.opSmallInt 2, .opRoll, .opBin2Num, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x10, 0xff, 0xff, 0xff, 0xef, 0x00]), .push .op0 ByteArray.empty, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_35 : decodeBytecode p3FnBody_35 = some p3FnOps_35 :=
  decode_direct_small p3FnBody_35 p3FnOps_35 (by decide) (by decide)
theorem p3FnOps_35_size : p3FnOps_35.size = 8 := rfl
def p3FnOps_36 : Array Opcode := #[.opSmallInt 2, .opRoll, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opSmallInt 2, .opRoll, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opCat, .opSmallInt 1, .opRoll, .opSmallInt 9, .opNum2Bin, .opSmallInt 8, .opSplit, .opDrop, .opCat]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_36 : decodeBytecode p3FnBody_36 = some p3FnOps_36 :=
  decode_direct_small p3FnBody_36 p3FnOps_36 (by decide) (by decide)
theorem p3FnOps_36_size : p3FnOps_36.size = 23 := rfl
def p3FnOps_37 : Array Opcode := #[.opSmallInt 6, .opRoll, .opBin2Num, .opSmallInt 6, .opRoll, .opBin2Num, .opSmallInt 6, .opRoll, .opBin2Num, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 5, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 3, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_37 : decodeBytecode p3FnBody_37 = some p3FnOps_37 :=
  decode_direct_small p3FnBody_37 p3FnOps_37 (by decide) (by decide)
theorem p3FnOps_37_size : p3FnOps_37.size = 20 := rfl
def p3FnOps_38 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opSmallInt 13, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 12, .opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 11, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSmallInt 15, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 4, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_38 : decodeBytecode p3FnBody_38 = some p3FnOps_38 :=
  decode_direct_small p3FnBody_38 p3FnOps_38 (by decide) (by decide)
theorem p3FnOps_38_size : p3FnOps_38.size = 21 := rfl
def p3FnOps_39 : Array Opcode := #[.opRoll, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_39 : decodeBytecode p3FnBody_39 = some p3FnOps_39 :=
  decode_direct_small p3FnBody_39 p3FnOps_39 (by decide) (by decide)
theorem p3FnOps_39_size : p3FnOps_39.size = 6 := rfl
def p3FnOps_40 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opMod, .opSmallInt 3, .opPick, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_40 : decodeBytecode p3FnBody_40 = some p3FnOps_40 :=
  decode_direct_small p3FnBody_40 p3FnOps_40 (by decide) (by decide)
theorem p3FnOps_40_size : p3FnOps_40.size = 12 := rfl
def p3FnOps_41 : Array Opcode := #[.opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_41 : decodeBytecode p3FnBody_41 = some p3FnOps_41 :=
  decode_direct_small p3FnBody_41 p3FnOps_41 (by decide) (by decide)
theorem p3FnOps_41_size : p3FnOps_41.size = 5 := rfl
def p3FnOps_42 : Array Opcode := #[.opRoll, .opSmallInt 6, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .push (.direct 1) (ByteArray.mk #[0x4e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x23]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x22]), .opRoll, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_42 : decodeBytecode p3FnBody_42 = some p3FnOps_42 :=
  decode_direct_small p3FnBody_42 p3FnOps_42 (by decide) (by decide)
theorem p3FnOps_42_size : p3FnOps_42.size = 18 := rfl
def p3FnOps_43 : Array Opcode := #[.push .op0 ByteArray.empty, .opInputBytecode, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0x4b, 0x26]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0x4b, 0x26]), .opSplit, .push .op0 ByteArray.empty, .opEqualVerify, .push (.direct 1) (ByteArray.mk #[0x43]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_43 : decodeBytecode p3FnBody_43 = some p3FnOps_43 :=
  decode_direct_small p3FnBody_43 p3FnOps_43 (by decide) (by decide)
theorem p3FnOps_43_size : p3FnOps_43.size = 13 := rfl
def p3FnOps_44 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 3, .opMul, .opDepth, .opSwap, .opSub, .opDup, .opPick, .opOver, .opPick, .opRot, .op1Sub, .opPick, .opSmallInt 1, .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_44 : decodeBytecode p3FnBody_44 = some p3FnOps_44 :=
  decode_direct_small p3FnBody_44 p3FnOps_44 (by decide) (by decide)
theorem p3FnOps_44_size : p3FnOps_44.size = 19 := rfl
def p3FnOps_45 : Array Opcode := #[.opRoll, .opSmallInt 4, .opPick, .opMul, .opSmallInt 3, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_45 : decodeBytecode p3FnBody_45 = some p3FnOps_45 :=
  decode_direct_small p3FnBody_45 p3FnOps_45 (by decide) (by decide)
theorem p3FnOps_45_size : p3FnOps_45.size = 9 := rfl
def p3FnOps_46 : Array Opcode := #[.opSmallInt 4, .opPick, .opSmallInt 5, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opSwap, .push .op0 ByteArray.empty, .opInvoke, .opDup, .opSwap, .push .op0 ByteArray.empty, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_46 : decodeBytecode p3FnBody_46 = some p3FnOps_46 :=
  decode_direct_small p3FnBody_46 p3FnOps_46 (by decide) (by decide)
theorem p3FnOps_46_size : p3FnOps_46.size = 18 := rfl
def p3FnOps_47 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .opSmallInt 3, .opMul, .opDepth, .opSwap, .opSub, .opDup, .opPick, .opOver, .opPick, .opRot, .op1Sub, .opPick, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_47 : decodeBytecode p3FnBody_47 = some p3FnOps_47 :=
  decode_direct_small p3FnBody_47 p3FnOps_47 (by decide) (by decide)
theorem p3FnOps_47_size : p3FnOps_47.size = 17 := rfl
def p3FnOps_48 : Array Opcode := #[.opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_48 : decodeBytecode p3FnBody_48 = some p3FnOps_48 :=
  decode_direct_small p3FnBody_48 p3FnOps_48 (by decide) (by decide)
theorem p3FnOps_48_size : p3FnOps_48.size = 17 := rfl
def p3FnOps_49 : Array Opcode := #[.opRoll, .opSmallInt 3, .opRoll, .opAdd, .opSmallInt 15, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 7, .opRoll, .op1Sub]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_49 : decodeBytecode p3FnBody_49 = some p3FnOps_49 :=
  decode_direct_small p3FnBody_49 p3FnOps_49 (by decide) (by decide)
theorem p3FnOps_49_size : p3FnOps_49.size = 17 := rfl
def p3FnOps_50 : Array Opcode := #[.opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSwap, .opSmallInt 11, .opInvoke, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opInvoke, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_50 : decodeBytecode p3FnBody_50 = some p3FnOps_50 :=
  decode_direct_small p3FnBody_50 p3FnOps_50 (by decide) (by decide)
theorem p3FnOps_50_size : p3FnOps_50.size = 16 := rfl
def p3FnOps_51 : Array Opcode := #[.opSize, .opNot, .opIf, .opDrop, .opSha256, .opDup, .opEndIf, .opSize, .opSmallInt 8, .opSub, .opSplit, .opReverseBytes, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_51 : decodeBytecode p3FnBody_51 = some p3FnOps_51 :=
  decode_direct_small p3FnBody_51 p3FnOps_51 (by decide) (by decide)
theorem p3FnOps_51_size : p3FnOps_51.size = 15 := rfl
def p3FnOps_52 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xa1, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa1, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa1, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa1, 0x00]), .opPick]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_52 : decodeBytecode p3FnBody_52 = some p3FnOps_52 :=
  decode_direct_small p3FnBody_52 p3FnOps_52 (by decide) (by decide)
theorem p3FnOps_52_size : p3FnOps_52.size = 8 := rfl
def p3FnOps_53 : Array Opcode := #[.opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opNum2Bin, .opCat, .push (.direct 5) (ByteArray.mk #[0x24, 0x00, 0x00, 0x00, 0x08]), .opCat, .push .op0 ByteArray.empty, .opSmallInt 8, .opNum2Bin, .opCat]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_53 : decodeBytecode p3FnBody_53 = some p3FnOps_53 :=
  decode_direct_small p3FnBody_53 p3FnOps_53 (by decide) (by decide)
theorem p3FnOps_53_size : p3FnOps_53.size = 11 := rfl
def p3FnOps_54 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opSmallInt 4, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opSmallInt 6, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_54 : decodeBytecode p3FnBody_54 = some p3FnOps_54 :=
  decode_direct_small p3FnBody_54 p3FnOps_54 (by decide) (by decide)
theorem p3FnOps_54_size : p3FnOps_54.size = 15 := rfl
def p3FnOps_55 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_55 : decodeBytecode p3FnBody_55 = some p3FnOps_55 :=
  decode_direct_small p3FnBody_55 p3FnOps_55 (by decide) (by decide)
theorem p3FnOps_55_size : p3FnOps_55.size = 5 := rfl
def p3FnOps_56 : Array Opcode := #[.opSmallInt 4, .opRoll, .opAdd, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_56 : decodeBytecode p3FnBody_56 = some p3FnOps_56 :=
  decode_direct_small p3FnBody_56 p3FnOps_56 (by decide) (by decide)
theorem p3FnOps_56_size : p3FnOps_56.size = 6 := rfl
def p3FnOps_57 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x1f]), .opInvoke, .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_57 : decodeBytecode p3FnBody_57 = some p3FnOps_57 :=
  decode_direct_small p3FnBody_57 p3FnOps_57 (by decide) (by decide)
theorem p3FnOps_57_size : p3FnOps_57.size = 5 := rfl
def p3FnOps_58 : Array Opcode := #[.opRoll, .opCat, .opSha256, .opDup, .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x00, 0x10]), .opMod, .push .op0 ByteArray.empty, .opNumEqualVerify]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_58 : decodeBytecode p3FnBody_58 = some p3FnOps_58 :=
  decode_direct_small p3FnBody_58 p3FnOps_58 (by decide) (by decide)
theorem p3FnOps_58_size : p3FnOps_58.size = 10 := rfl
def p3FnOps_59 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x13]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x12]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x11]), .opRoll, .opDrop, .opSmallInt 16, .opRoll, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_59 : decodeBytecode p3FnBody_59 = some p3FnOps_59 :=
  decode_direct_small p3FnBody_59 p3FnOps_59 (by decide) (by decide)
theorem p3FnOps_59_size : p3FnOps_59.size = 12 := rfl
def p3FnOps_60 : Array Opcode := #[.op2Dup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSwap]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_60 : decodeBytecode p3FnBody_60 = some p3FnOps_60 :=
  decode_direct_small p3FnBody_60 p3FnOps_60 (by decide) (by decide)
theorem p3FnOps_60_size : p3FnOps_60.size = 5 := rfl
def p3FnOps_61 : Array Opcode := #[.push .op0 ByteArray.empty, .push (.direct 4) (ByteArray.mk #[0x00, 0x00, 0x80, 0x00]), .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x04, 0x01]), .opPick]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_61 : decodeBytecode p3FnBody_61 = some p3FnOps_61 :=
  decode_direct_small p3FnBody_61 p3FnOps_61 (by decide) (by decide)
theorem p3FnOps_61_size : p3FnOps_61.size = 7 := rfl
def p3FnOps_62 : Array Opcode := #[.opSmallInt 6, .opRoll, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_62 : decodeBytecode p3FnBody_62 = some p3FnOps_62 :=
  decode_direct_small p3FnBody_62 p3FnOps_62 (by decide) (by decide)
theorem p3FnOps_62_size : p3FnOps_62.size = 5 := rfl
def p3FnOps_63 : Array Opcode := #[.opAdd, .opOver, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_63 : decodeBytecode p3FnBody_63 = some p3FnOps_63 :=
  decode_direct_small p3FnBody_63 p3FnOps_63 (by decide) (by decide)
theorem p3FnOps_63_size : p3FnOps_63.size = 5 := rfl
def p3FnOps_64 : Array Opcode := #[.opPick, .opSmallInt 1, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_64 : decodeBytecode p3FnBody_64 = some p3FnOps_64 :=
  decode_direct_small p3FnBody_64 p3FnOps_64 (by decide) (by decide)
theorem p3FnOps_64_size : p3FnOps_64.size = 5 := rfl
def p3FnOps_65 : Array Opcode := #[.opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x17]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x16]), .opRoll, .opDrop, .push (.direct 1) (ByteArray.mk #[0x15]), .opRoll, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_65 : decodeBytecode p3FnBody_65 = some p3FnOps_65 :=
  decode_direct_small p3FnBody_65 p3FnOps_65 (by decide) (by decide)
theorem p3FnOps_65_size : p3FnOps_65.size = 11 := rfl
def p3FnOps_66 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .opDepth, .opSmallInt 2, .opSub, .opSwap, .opSub, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_66 : decodeBytecode p3FnBody_66 = some p3FnOps_66 :=
  decode_direct_small p3FnBody_66 p3FnOps_66 (by decide) (by decide)
theorem p3FnOps_66_size : p3FnOps_66.size = 13 := rfl
def p3FnOps_67 : Array Opcode := #[.opPick, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_67 : decodeBytecode p3FnBody_67 = some p3FnOps_67 :=
  decode_direct_small p3FnBody_67 p3FnOps_67 (by decide) (by decide)
theorem p3FnOps_67_size : p3FnOps_67.size = 4 := rfl
def p3FnOps_68 : Array Opcode := #[.opMul, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_68 : decodeBytecode p3FnBody_68 = some p3FnOps_68 :=
  decode_direct_small p3FnBody_68 p3FnOps_68 (by decide) (by decide)
theorem p3FnOps_68_size : p3FnOps_68.size = 4 := rfl
def p3FnOps_69 : Array Opcode := #[.opBegin, .opSmallInt 8, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opSwap, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_69 : decodeBytecode p3FnBody_69 = some p3FnOps_69 :=
  decode_direct_small p3FnBody_69 p3FnOps_69 (by decide) (by decide)
theorem p3FnOps_69_size : p3FnOps_69.size = 12 := rfl
def p3FnOps_70 : Array Opcode := #[.opRoll, .opSub, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_70 : decodeBytecode p3FnBody_70 = some p3FnOps_70 :=
  decode_direct_small p3FnBody_70 p3FnOps_70 (by decide) (by decide)
theorem p3FnOps_70_size : p3FnOps_70.size = 3 := rfl
def p3FnOps_71 : Array Opcode := #[.opRoll, .opDrop, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop, .opRot, .opDrop, .opNip, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_71 : decodeBytecode p3FnBody_71 = some p3FnOps_71 :=
  decode_direct_small p3FnBody_71 p3FnOps_71 (by decide) (by decide)
theorem p3FnOps_71_size : p3FnOps_71.size = 12 := rfl
def p3FnOps_72 : Array Opcode := #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opInvoke, .opSmallInt 5, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_72 : decodeBytecode p3FnBody_72 = some p3FnOps_72 :=
  decode_direct_small p3FnBody_72 p3FnOps_72 (by decide) (by decide)
theorem p3FnOps_72_size : p3FnOps_72.size = 12 := rfl
def p3FnOps_73 : Array Opcode := #[.push (.direct 8) (ByteArray.mk #[0x89, 0x75, 0xd8, 0xd8, 0xd1, 0xe9, 0x9a, 0x3b]), .opSmallInt 3, .opInvoke, .opOver]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_73 : decodeBytecode p3FnBody_73 = some p3FnOps_73 :=
  decode_direct_small p3FnBody_73 p3FnOps_73 (by decide) (by decide)
theorem p3FnOps_73_size : p3FnOps_73.size = 4 := rfl
def p3FnOps_74 : Array Opcode := #[.opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_74 : decodeBytecode p3FnBody_74 = some p3FnOps_74 :=
  decode_direct_small p3FnBody_74 p3FnOps_74 (by decide) (by decide)
theorem p3FnOps_74_size : p3FnOps_74.size = 3 := rfl
def p3FnOps_75 : Array Opcode := #[.opToAltStack, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_75 : decodeBytecode p3FnBody_75 = some p3FnOps_75 :=
  decode_direct_small p3FnBody_75 p3FnOps_75 (by decide) (by decide)
theorem p3FnOps_75_size : p3FnOps_75.size = 8 := rfl
def p3FnOps_76 : Array Opcode := #[.opSmallInt 8, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_76 : decodeBytecode p3FnBody_76 = some p3FnOps_76 :=
  decode_direct_small p3FnBody_76 p3FnOps_76 (by decide) (by decide)
theorem p3FnOps_76_size : p3FnOps_76.size = 9 := rfl
def p3FnOps_77 : Array Opcode := #[.opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .push .op0 ByteArray.empty, .opInvoke, .opRot, .opRot, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 3, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_77 : decodeBytecode p3FnBody_77 = some p3FnOps_77 :=
  decode_direct_small p3FnBody_77 p3FnOps_77 (by decide) (by decide)
theorem p3FnOps_77_size : p3FnOps_77.size = 12 := rfl
def p3FnOps_78 : Array Opcode := #[.opDup, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00])]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_78 : decodeBytecode p3FnBody_78 = some p3FnOps_78 :=
  decode_direct_small p3FnBody_78 p3FnOps_78 (by decide) (by decide)
theorem p3FnOps_78_size : p3FnOps_78.size = 2 := rfl
def p3FnOps_79 : Array Opcode := #[.opBegin, .opToAltStack, .opSmallInt 5, .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_79 : decodeBytecode p3FnBody_79 = some p3FnOps_79 :=
  decode_direct_small p3FnBody_79 p3FnOps_79 (by decide) (by decide)
theorem p3FnOps_79_size : p3FnOps_79.size = 10 := rfl
def p3FnOps_80 : Array Opcode := #[.opSmallInt 8, .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_80 : decodeBytecode p3FnBody_80 = some p3FnOps_80 :=
  decode_direct_small p3FnBody_80 p3FnOps_80 (by decide) (by decide)
theorem p3FnOps_80_size : p3FnOps_80.size = 9 := rfl
def p3FnOps_81 : Array Opcode := #[.opCat, .push .op0 ByteArray.empty, .opSmallInt 4, .opNum2Bin, .opCat, .opSmallInt 8, .opCat, .push .op0 ByteArray.empty, .opSmallInt 8, .opNum2Bin, .opCat]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_81 : decodeBytecode p3FnBody_81 = some p3FnOps_81 :=
  decode_direct_small p3FnBody_81 p3FnOps_81 (by decide) (by decide)
theorem p3FnOps_81_size : p3FnOps_81.size = 11 := rfl
def p3FnOps_82 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x08, 0xff, 0xff, 0xff, 0xf7, 0x00])]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_82 : decodeBytecode p3FnBody_82 = some p3FnOps_82 :=
  decode_direct_small p3FnBody_82 p3FnOps_82 (by decide) (by decide)
theorem p3FnOps_82_size : p3FnOps_82.size = 1 := rfl
def p3FnOps_83 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opInvoke, .opLessThan, .opVerify, .opRot, .opRot]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_83 : decodeBytecode p3FnBody_83 = some p3FnOps_83 :=
  decode_direct_small p3FnBody_83 p3FnOps_83 (by decide) (by decide)
theorem p3FnOps_83_size : p3FnOps_83.size = 8 := rfl
def p3FnOps_84 : Array Opcode := #[.opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .opSplit, .opDrop, .opSmallInt 11, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_84 : decodeBytecode p3FnBody_84 = some p3FnOps_84 :=
  decode_direct_small p3FnBody_84 p3FnOps_84 (by decide) (by decide)
theorem p3FnOps_84_size : p3FnOps_84.size = 7 := rfl
def p3FnOps_85 : Array Opcode := #[.opSmallInt 8, .opRoll, .opDrop, .opSmallInt 7, .opRoll, .opDrop, .opSmallInt 6, .opRoll, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_85 : decodeBytecode p3FnBody_85 = some p3FnOps_85 :=
  decode_direct_small p3FnBody_85 p3FnOps_85 (by decide) (by decide)
theorem p3FnOps_85_size : p3FnOps_85.size = 9 := rfl
def p3FnOps_86 : Array Opcode := #[.opSwap, .opSub, .opPick, .opRot, .push .op0 ByteArray.empty, .opInvoke, .opSwap, .opSmallInt 4, .opRShiftNum]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_86 : decodeBytecode p3FnBody_86 = some p3FnOps_86 :=
  decode_direct_small p3FnBody_86 p3FnOps_86 (by decide) (by decide)
theorem p3FnOps_86_size : p3FnOps_86.size = 9 := rfl
def p3FnOps_87 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_87 : decodeBytecode p3FnBody_87 = some p3FnOps_87 :=
  decode_direct_small p3FnBody_87 p3FnOps_87 (by decide) (by decide)
theorem p3FnOps_87_size : p3FnOps_87.size = 7 := rfl
def p3FnOps_88 : Array Opcode := #[.opBegin, .opSmallInt 1, .opSplit, .opSwap, .opInvoke, .opSize, .opNot, .opUntil, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_88 : decodeBytecode p3FnBody_88 = some p3FnOps_88 :=
  decode_direct_small p3FnBody_88 p3FnOps_88 (by decide) (by decide)
theorem p3FnOps_88_size : p3FnOps_88.size = 9 := rfl
def p3FnOps_89 : Array Opcode := #[.opSmallInt 1, .opSplit, .opToAltStack, .opBin2Num, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_89 : decodeBytecode p3FnBody_89 = some p3FnOps_89 :=
  decode_direct_small p3FnBody_89 p3FnOps_89 (by decide) (by decide)
theorem p3FnOps_89_size : p3FnOps_89.size = 7 := rfl
def p3FnOps_90 : Array Opcode := #[.opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x11]), .opSmallInt 12, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_90 : decodeBytecode p3FnBody_90 = some p3FnOps_90 :=
  decode_direct_small p3FnBody_90 p3FnOps_90 (by decide) (by decide)
theorem p3FnOps_90_size : p3FnOps_90.size = 4 := rfl
def p3FnOps_91 : Array Opcode := #[.push .op0 ByteArray.empty, .opSmallInt 3, .opSmallInt 12, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_91 : decodeBytecode p3FnBody_91 = some p3FnOps_91 :=
  decode_direct_small p3FnBody_91 p3FnOps_91 (by decide) (by decide)
theorem p3FnOps_91_size : p3FnOps_91.size = 4 := rfl
def p3FnOps_92 : Array Opcode := #[.opSmallInt 3, .opSmallInt 6, .opSmallInt 12, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_92 : decodeBytecode p3FnBody_92 = some p3FnOps_92 :=
  decode_direct_small p3FnBody_92 p3FnOps_92 (by decide) (by decide)
theorem p3FnOps_92_size : p3FnOps_92.size = 4 := rfl
def p3FnOps_93 : Array Opcode := #[.opSmallInt 6, .opSmallInt 9, .opSmallInt 12, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_93 : decodeBytecode p3FnBody_93 = some p3FnOps_93 :=
  decode_direct_small p3FnBody_93 p3FnOps_93 (by decide) (by decide)
theorem p3FnOps_93_size : p3FnOps_93.size = 4 := rfl
def p3FnOps_94 : Array Opcode := #[.opSmallInt 9, .opSmallInt 12, .opSmallInt 12, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_94 : decodeBytecode p3FnBody_94 = some p3FnOps_94 :=
  decode_direct_small p3FnBody_94 p3FnOps_94 (by decide) (by decide)
theorem p3FnOps_94_size : p3FnOps_94.size = 4 := rfl
def p3FnOps_95 : Array Opcode := #[.opSmallInt 12, .opSmallInt 15, .opSmallInt 12, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_95 : decodeBytecode p3FnBody_95 = some p3FnOps_95 :=
  decode_direct_small p3FnBody_95 p3FnOps_95 (by decide) (by decide)
theorem p3FnOps_95_size : p3FnOps_95.size = 4 := rfl
def p3FnOps_96 : Array Opcode := #[.opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_96 : decodeBytecode p3FnBody_96 = some p3FnOps_96 :=
  decode_direct_small p3FnBody_96 p3FnOps_96 (by decide) (by decide)
theorem p3FnOps_96_size : p3FnOps_96.size = 6 := rfl
def p3FnOps_97 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_97 : decodeBytecode p3FnBody_97 = some p3FnOps_97 :=
  decode_direct_small p3FnBody_97 p3FnOps_97 (by decide) (by decide)
theorem p3FnOps_97_size : p3FnOps_97.size = 6 := rfl
def p3FnOps_98 : Array Opcode := #[.opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_98 : decodeBytecode p3FnBody_98 = some p3FnOps_98 :=
  decode_direct_small p3FnBody_98 p3FnOps_98 (by decide) (by decide)
theorem p3FnOps_98_size : p3FnOps_98.size = 6 := rfl
def p3FnOps_99 : Array Opcode := #[.opToAltStack, .opSmallInt 1, .opInvoke, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_99 : decodeBytecode p3FnBody_99 = some p3FnOps_99 :=
  decode_direct_small p3FnBody_99 p3FnOps_99 (by decide) (by decide)
theorem p3FnOps_99_size : p3FnOps_99.size = 4 := rfl
def p3FnOps_100 : Array Opcode := #[.opSmallInt 4, .opInvoke, .opSmallInt 1, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_100 : decodeBytecode p3FnBody_100 = some p3FnOps_100 :=
  decode_direct_small p3FnBody_100 p3FnOps_100 (by decide) (by decide)
theorem p3FnOps_100_size : p3FnOps_100.size = 4 := rfl
def p3FnOps_101 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_p3FnBody_101 : decodeBytecode p3FnBody_101 = some p3FnOps_101 :=
  decode_direct_small p3FnBody_101 p3FnOps_101 (by decide) (by decide)
theorem p3FnOps_101_size : p3FnOps_101.size = 2 := rfl

end CashVM.Plonky3D28Decode
