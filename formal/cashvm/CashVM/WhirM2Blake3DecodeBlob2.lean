import CashVM.HoareStep
import CashVM.WhirD13Cert
import CashVM.WhirM2Blake3Decode

/-!
# CashVM.WhirM2Blake3DecodeBlob2

Pure-kernel `decodeBytecode` proof for 100% of shipped `whir-m2-blake3/code/blob2.hex`
(`5,329 B`, `3,879` opcodes = `EVAL_M2_AIR_AND_LEAF`) —
**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Decode

set_option maxRecDepth 40000

open CashVM CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Bytes CashVM.WhirD13Cert CashVM.Plonky3D28Bytes CashVM.WhirM2Blake3Bytes

def m2B2_c0 : Array Opcode := #[.opDup, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opNumEqualVerify, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0x54, 0x1e]), .opSplit, .opNip, .opSmallInt 1, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x4d]), .opEqualVerify, .opSmallInt 2, .opSplit, .opSwap, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opOver, .opSize, .opNip, .opNumEqualVerify, .opDup, .push (.direct 2) (ByteArray.mk #[0x78, 0x02]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .push (.direct 2) (ByteArray.mk #[0xac, 0x07]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opDrop, .push .op0 ByteArray.empty, .opInputBytecode, .opSmallInt 1, .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opDrop]
private def m2B2_b0 : List UInt8 := [0x76, 0x82, 0x77, 0x01, 0x30, 0x9d, 0x00, 0xca, 0x02, 0x54, 0x1e, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x01, 0x4d, 0x88, 0x52, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x78, 0x82, 0x77, 0x9d, 0x76, 0x02, 0x78, 0x02, 0x7f, 0x77, 0x02, 0x38, 0x01, 0x7f, 0x75, 0x00, 0xca, 0x02, 0xac, 0x07, 0x7f, 0x77, 0x02, 0x00, 0x03, 0x7f, 0x01, 0x60, 0x7f, 0x75, 0x00, 0xca, 0x51, 0x7f, 0x77, 0x01, 0x20, 0x7f, 0x75]
theorem m2B2_sz_c0 : m2B2_c0.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c0 : m2B2_b0 = (m2B2_c0.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c0 : m2B2_c0.all validOpEncoding = true := by decide
def m2B2_c1 : Array Opcode := #[.opSmallInt 4, .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x04]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 5, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x98, 0x00]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 10, .opInputBytecode, .opSmallInt 3, .opSplit, .opSwap, .push (.direct 3) (ByteArray.mk #[0x4d, 0xb8, 0x01]), .opEqualVerify, .push (.direct 2) (ByteArray.mk #[0xb8, 0x01]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opDrop, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x00, 0x05]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opDrop, .opSmallInt 8, .opPick]
private def m2B2_b1 : List UInt8 := [0x54, 0x79, 0x02, 0xe8, 0x04, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x55, 0x79, 0x02, 0x80, 0x00, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x56, 0x79, 0x02, 0x98, 0x00, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x5a, 0xca, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0xb8, 0x01, 0x88, 0x02, 0xb8, 0x01, 0x7f, 0x75, 0x01, 0x20, 0x7f, 0x77, 0x01, 0x30, 0x7f, 0x75, 0x58, 0x79, 0x02, 0x00, 0x05, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x58, 0x79]
theorem m2B2_sz_c1 : m2B2_c1.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c1 : m2B2_b1 = (m2B2_c1.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c1 : m2B2_c1.all validOpEncoding = true := by decide
def m2B2_c2 : Array Opcode := #[.push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 15, .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 16, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick]
private def m2B2_b2 : List UInt8 := [0x00, 0x01, 0x24, 0x8a, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x5a, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x5b, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x5c, 0x79, 0x01, 0x60, 0x01, 0x24, 0x8a, 0x5d, 0x79, 0x01, 0x78, 0x01, 0x24, 0x8a, 0x5e, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x5f, 0x79, 0x02, 0xa8, 0x00, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xd8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79]
theorem m2B2_sz_c2 : m2B2_c2.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c2 : m2B2_b2 = (m2B2_c2.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c2 : m2B2_c2.all validOpEncoding = true := by decide
def m2B2_c3 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 13, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f])]
private def m2B2_b3 : List UInt8 := [0x02, 0xf0, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x02, 0x08, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x02, 0x20, 0x01, 0x01, 0x24, 0x8a, 0x57, 0x79, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x01, 0x2f, 0x8a, 0x5e, 0x79, 0x01, 0x2f, 0x8a, 0x5e, 0x79, 0x01, 0x2f, 0x8a, 0x5d, 0x79, 0x01, 0x2f, 0x8a, 0x5d, 0x79, 0x01, 0x2f, 0x8a, 0x5a, 0x79, 0x01, 0x2f, 0x8a, 0x5a, 0x79, 0x01, 0x2f]
theorem m2B2_sz_c3 : m2B2_c3.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c3 : m2B2_b3 = (m2B2_c3.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c3 : m2B2_c3.all validOpEncoding = true := by decide
def m2B2_c4 : Array Opcode := #[.opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 11, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 14, .opPick, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2B2_b4 : List UInt8 := [0x8a, 0x59, 0x79, 0x01, 0x2f, 0x8a, 0x59, 0x79, 0x01, 0x2f, 0x8a, 0x00, 0x79, 0x5b, 0x79, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x53, 0x79, 0x5e, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x51, 0x79, 0x01, 0x39]
theorem m2B2_sz_c4 : m2B2_c4.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c4 : m2B2_b4 = (m2B2_c4.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c4 : m2B2_c4.all validOpEncoding = true := by decide
def m2B2_c5 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 16]
private def m2B2_b5 : List UInt8 := [0x8a, 0x01, 0x11, 0x79, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x60, 0x79, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x59, 0x79, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x54, 0x79, 0x01, 0x2d, 0x8a, 0x52, 0x79, 0x01, 0x2d, 0x8a, 0x60, 0x79, 0x60]
theorem m2B2_sz_c5 : m2B2_c5.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c5 : m2B2_b5 = (m2B2_c5.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c5 : m2B2_c5.all validOpEncoding = true := by decide
def m2B2_c6 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e])]
private def m2B2_b6 : List UInt8 := [0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x79, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x79, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x22, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x23, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x17, 0x79, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x18, 0x79, 0x01, 0x23, 0x79, 0x01, 0x23, 0x79, 0x01, 0x2e]
theorem m2B2_sz_c6 : m2B2_c6.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c6 : m2B2_b6 = (m2B2_c6.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c6 : m2B2_c6.all validOpEncoding = true := by decide
def m2B2_c7 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .push .op0 ByteArray.empty, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x37])]
private def m2B2_b7 : List UInt8 := [0x8a, 0x01, 0x24, 0x79, 0x01, 0x24, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x24, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x23, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x27, 0x79, 0x01, 0x27, 0x79, 0x01, 0x27, 0x79, 0x01, 0x30, 0x8a, 0x00, 0x79, 0x01, 0x36, 0x79, 0x00, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x52, 0x79, 0x01, 0x37]
theorem m2B2_sz_c7 : m2B2_c7.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c7 : m2B2_b7 = (m2B2_c7.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c7 : m2B2_c7.all validOpEncoding = true := by decide
def m2B2_c8 : Array Opcode := #[.opPick, .opSmallInt 4, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opAdd, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 8, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opAdd, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opAdd, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 16, .opSplit, .opNip, .opSmallInt 4]
private def m2B2_b8 : List UInt8 := [0x79, 0x54, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x53, 0x79, 0x01, 0x37, 0x79, 0x58, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x54, 0x79, 0x01, 0x37, 0x79, 0x5c, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x55, 0x79, 0x01, 0x37, 0x79, 0x60, 0x7f, 0x77, 0x54]
theorem m2B2_sz_c8 : m2B2_c8.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c8 : m2B2_b8 = (m2B2_c8.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c8 : m2B2_c8.all validOpEncoding = true := by decide
def m2B2_c9 : Array Opcode := #[.opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opAdd, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opAdd, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opMul, .opAdd, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opSplit, .opNip, .opSmallInt 4, .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num]
private def m2B2_b9 : List UInt8 := [0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x56, 0x79, 0x01, 0x37, 0x79, 0x01, 0x14, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x57, 0x79, 0x01, 0x37, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x58, 0x79, 0x01, 0x37, 0x79, 0x01, 0x1c, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81]
theorem m2B2_sz_c9 : m2B2_c9.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c9 : m2B2_b9 = (m2B2_c9.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c9 : m2B2_c9.all validOpEncoding = true := by decide
def m2B2_c10 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 4) (ByteArray.mk #[0x35, 0x06, 0x84, 0x24]), .opMul, .opSmallInt 3, .opPick, .push (.direct 4) (ByteArray.mk #[0x22, 0xd8, 0xf3, 0x7e]), .opMul, .opAdd, .opSmallInt 4, .opPick, .push (.direct 4) (ByteArray.mk #[0xa2, 0x22, 0x99, 0x70]), .opMul, .opAdd, .opSmallInt 5, .opPick, .push (.direct 5) (ByteArray.mk #[0xa8, 0x40, 0x51, 0x94, 0x00]), .opMul, .opAdd, .opSmallInt 6, .opPick, .push (.direct 4) (ByteArray.mk #[0x23, 0x16, 0x82, 0x51]), .opMul, .opAdd, .opSmallInt 7, .opPick, .push (.direct 5) (ByteArray.mk #[0x63, 0x66, 0xb5, 0xa7, 0x00]), .opMul, .opAdd, .opSmallInt 8, .opPick, .push (.direct 5) (ByteArray.mk #[0xcd, 0x42, 0xfa, 0x87, 0x00]), .opMul, .opAdd, .opSmallInt 9, .opPick, .push (.direct 5) (ByteArray.mk #[0xa6, 0xff, 0x29, 0xab, 0x00]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 4) (ByteArray.mk #[0x67, 0xe6, 0x09, 0x6a]), .opMul, .opSmallInt 4]
private def m2B2_b10 : List UInt8 := [0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x04, 0x35, 0x06, 0x84, 0x24, 0x95, 0x53, 0x79, 0x04, 0x22, 0xd8, 0xf3, 0x7e, 0x95, 0x93, 0x54, 0x79, 0x04, 0xa2, 0x22, 0x99, 0x70, 0x95, 0x93, 0x55, 0x79, 0x05, 0xa8, 0x40, 0x51, 0x94, 0x00, 0x95, 0x93, 0x56, 0x79, 0x04, 0x23, 0x16, 0x82, 0x51, 0x95, 0x93, 0x57, 0x79, 0x05, 0x63, 0x66, 0xb5, 0xa7, 0x00, 0x95, 0x93, 0x58, 0x79, 0x05, 0xcd, 0x42, 0xfa, 0x87, 0x00, 0x95, 0x93, 0x59, 0x79, 0x05, 0xa6, 0xff, 0x29, 0xab, 0x00, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95, 0x54]
theorem m2B2_sz_c10 : m2B2_c10.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c10 : m2B2_b10 = (m2B2_c10.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c10 : m2B2_c10.all validOpEncoding = true := by decide
def m2B2_c11 : Array Opcode := #[.opPick, .push (.direct 5) (ByteArray.mk #[0x85, 0xae, 0x67, 0xbb, 0x00]), .opMul, .opAdd, .opSmallInt 5, .opPick, .push (.direct 4) (ByteArray.mk #[0x72, 0xf3, 0x6e, 0x3c]), .opMul, .opAdd, .opSmallInt 6, .opPick, .push (.direct 5) (ByteArray.mk #[0x3a, 0xf5, 0x4f, 0xa5, 0x00]), .opMul, .opAdd, .opSmallInt 7, .opPick, .push (.direct 4) (ByteArray.mk #[0x7f, 0x52, 0x0e, 0x51]), .opMul, .opAdd, .opSmallInt 8, .opPick, .push (.direct 5) (ByteArray.mk #[0x8c, 0x68, 0x05, 0x9b, 0x00]), .opMul, .opAdd, .opSmallInt 9, .opPick, .push (.direct 4) (ByteArray.mk #[0xab, 0xd9, 0x83, 0x1f]), .opMul, .opAdd, .opSmallInt 10, .opPick, .push (.direct 4) (ByteArray.mk #[0x19, 0xcd, 0xe0, 0x5b]), .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 4) (ByteArray.mk #[0x67, 0xe6, 0x09, 0x6a]), .opMul, .opSmallInt 5, .opPick, .push (.direct 5) (ByteArray.mk #[0x85, 0xae, 0x67, 0xbb, 0x00]), .opMul, .opAdd, .opSmallInt 6]
private def m2B2_b11 : List UInt8 := [0x79, 0x05, 0x85, 0xae, 0x67, 0xbb, 0x00, 0x95, 0x93, 0x55, 0x79, 0x04, 0x72, 0xf3, 0x6e, 0x3c, 0x95, 0x93, 0x56, 0x79, 0x05, 0x3a, 0xf5, 0x4f, 0xa5, 0x00, 0x95, 0x93, 0x57, 0x79, 0x04, 0x7f, 0x52, 0x0e, 0x51, 0x95, 0x93, 0x58, 0x79, 0x05, 0x8c, 0x68, 0x05, 0x9b, 0x00, 0x95, 0x93, 0x59, 0x79, 0x04, 0xab, 0xd9, 0x83, 0x1f, 0x95, 0x93, 0x5a, 0x79, 0x04, 0x19, 0xcd, 0xe0, 0x5b, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95, 0x55, 0x79, 0x05, 0x85, 0xae, 0x67, 0xbb, 0x00, 0x95, 0x93, 0x56]
theorem m2B2_sz_c11 : m2B2_c11.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c11 : m2B2_b11 = (m2B2_c11.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c11 : m2B2_c11.all validOpEncoding = true := by decide
def m2B2_c12 : Array Opcode := #[.opPick, .push (.direct 4) (ByteArray.mk #[0x72, 0xf3, 0x6e, 0x3c]), .opMul, .opAdd, .opSmallInt 7, .opPick, .push (.direct 5) (ByteArray.mk #[0x3a, 0xf5, 0x4f, 0xa5, 0x00]), .opMul, .opAdd, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .opMul, .opAdd, .opSmallInt 11, .opPick, .opSmallInt 11, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 14, .opPick, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0x28])]
private def m2B2_b12 : List UInt8 := [0x79, 0x04, 0x72, 0xf3, 0x6e, 0x3c, 0x95, 0x93, 0x57, 0x79, 0x05, 0x3a, 0xf5, 0x4f, 0xa5, 0x00, 0x95, 0x93, 0x5a, 0x79, 0x01, 0x40, 0x95, 0x93, 0x5b, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2f, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2e, 0x79, 0x5b, 0x79, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x5c, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x3c, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x28, 0x8a, 0x01, 0x3d, 0x79, 0x02, 0x80, 0x01, 0x01, 0x28]
theorem m2B2_sz_c12 : m2B2_c12.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c12 : m2B2_b12 = (m2B2_c12.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c12 : m2B2_c12.all validOpEncoding = true := by decide
def m2B2_c13 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .push (.direct 1) (ByteArray.mk #[0x28]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke]
private def m2B2_b13 : List UInt8 := [0x8a, 0x01, 0x3e, 0x79, 0x02, 0x40, 0x02, 0x01, 0x28, 0x8a, 0x01, 0x3f, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a]
theorem m2B2_sz_c13 : m2B2_c13.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c13 : m2B2_b13 = (m2B2_c13.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c13 : m2B2_c13.all validOpEncoding = true := by decide
def m2B2_c14 : Array Opcode := #[.opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum]
private def m2B2_b14 : List UInt8 := [0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x40, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d]
theorem m2B2_sz_c14 : m2B2_c14.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c14 : m2B2_b14 = (m2B2_c14.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c14 : m2B2_c14.all validOpEncoding = true := by decide
def m2B2_c15 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02])]
private def m2B2_b15 : List UInt8 := [0x01, 0x41, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x41, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xe8, 0x02]
theorem m2B2_sz_c15 : m2B2_c15.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c15 : m2B2_b15 = (m2B2_c15.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c15 : m2B2_c15.all validOpEncoding = true := by decide
def m2B2_c16 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke]
private def m2B2_b16 : List UInt8 := [0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x42, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a]
theorem m2B2_sz_c16 : m2B2_c16.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c16 : m2B2_b16 = (m2B2_c16.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c16 : m2B2_c16.all validOpEncoding = true := by decide
def m2B2_c17 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 3, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 4, .opLShiftNum]
private def m2B2_b17 : List UInt8 := [0x01, 0x43, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x53, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x43, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d]
theorem m2B2_sz_c17 : m2B2_c17.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c17 : m2B2_b17 = (m2B2_c17.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c17 : m2B2_c17.all validOpEncoding = true := by decide
def m2B2_c18 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 4, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick]
private def m2B2_b18 : List UInt8 := [0x01, 0x44, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x51, 0x8d, 0x01, 0x44, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x54, 0x8d, 0x01, 0x45, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x19, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x44, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x45, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x46, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x47, 0x79]
theorem m2B2_sz_c18 : m2B2_c18.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c18 : m2B2_b18 = (m2B2_c18.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c18 : m2B2_c18.all validOpEncoding = true := by decide
def m2B2_c19 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick]
private def m2B2_b19 : List UInt8 := [0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x48, 0x79, 0x01, 0x60, 0x01, 0x24, 0x8a, 0x01, 0x49, 0x79, 0x01, 0x78, 0x01, 0x24, 0x8a, 0x01, 0x4a, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x4b, 0x79, 0x02, 0xa8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x44, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x43, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x00, 0x79, 0x01, 0x43, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x42, 0x79, 0x01, 0x42, 0x79]
theorem m2B2_sz_c19 : m2B2_c19.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c19 : m2B2_b19 = (m2B2_c19.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c19 : m2B2_c19.all validOpEncoding = true := by decide
def m2B2_c20 : Array Opcode := #[.opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d])]
private def m2B2_b20 : List UInt8 := [0x51, 0x8d, 0x93, 0x01, 0x41, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x40, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x43, 0x79, 0x01, 0x48, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x49, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x43, 0x79, 0x01, 0x48, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x49, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d]
theorem m2B2_sz_c20 : m2B2_c20.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c20 : m2B2_b20 = (m2B2_c20.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c20 : m2B2_c20.all validOpEncoding = true := by decide
def m2B2_c21 : Array Opcode := #[.opInvoke, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick]
private def m2B2_b21 : List UInt8 := [0x8a, 0x51, 0x8d, 0x93, 0x01, 0x42, 0x79, 0x01, 0x47, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x43, 0x79, 0x01, 0x48, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x52, 0x8d, 0x93, 0x01, 0x41, 0x79, 0x01, 0x46, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x42, 0x79, 0x01, 0x47, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x31, 0x79]
theorem m2B2_sz_c21 : m2B2_c21.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c21 : m2B2_b21 = (m2B2_c21.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c21 : m2B2_c21.all validOpEncoding = true := by decide
def m2B2_c22 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])]
private def m2B2_b22 : List UInt8 := [0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x32, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x33, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x35, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x36, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x54, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
theorem m2B2_sz_c22 : m2B2_c22.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c22 : m2B2_b22 = (m2B2_c22.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c22 : m2B2_c22.all validOpEncoding = true := by decide
def m2B2_c23 : Array Opcode := #[.opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opNip, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick]
private def m2B2_b23 : List UInt8 := [0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x00, 0x01, 0x35, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x22, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x77, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x23, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79]
theorem m2B2_sz_c23 : m2B2_c23.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c23 : m2B2_b23 = (m2B2_c23.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c23 : m2B2_c23.all validOpEncoding = true := by decide
def m2B2_c24 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 12, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 15, .opPick]
private def m2B2_b24 : List UInt8 := [0x01, 0x11, 0x79, 0x5b, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x01, 0x5a, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x5c, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x39, 0x8a, 0x5f, 0x79]
theorem m2B2_sz_c24 : m2B2_c24.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c24 : m2B2_b24 = (m2B2_c24.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c24 : m2B2_c24.all validOpEncoding = true := by decide
def m2B2_c25 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33])]
private def m2B2_b25 : List UInt8 := [0x01, 0x16, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x5f, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x38, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x33]
theorem m2B2_sz_c25 : m2B2_c25.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c25 : m2B2_b25 = (m2B2_c25.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c25 : m2B2_c25.all validOpEncoding = true := by decide
def m2B2_c26 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick]
private def m2B2_b26 : List UInt8 := [0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x5f, 0x79, 0x01, 0x13, 0x79, 0x01, 0x15, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x33, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x13, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79]
theorem m2B2_sz_c26 : m2B2_c26.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c26 : m2B2_b26 = (m2B2_c26.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c26 : m2B2_c26.all validOpEncoding = true := by decide
def m2B2_c27 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 5, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 6, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd]
private def m2B2_b27 : List UInt8 := [0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2b, 0x79, 0x01, 0x3b, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x22, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x20, 0x79, 0x01, 0x3b, 0x79, 0x55, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x3b, 0x79, 0x56, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93]
theorem m2B2_sz_c27 : m2B2_c27.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c27 : m2B2_b27 = (m2B2_c27.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c27 : m2B2_c27.all validOpEncoding = true := by decide
def m2B2_c28 : Array Opcode := #[.opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x15])]
private def m2B2_b28 : List UInt8 := [0x51, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x11, 0x79, 0x01, 0x18, 0x79, 0x58, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x5e, 0x79, 0x01, 0x17, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x3a, 0x79, 0x01, 0x31, 0x79, 0x01, 0x2e, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x01, 0x15]
theorem m2B2_sz_c28 : m2B2_c28.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c28 : m2B2_b28 = (m2B2_c28.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c28 : m2B2_c28.all validOpEncoding = true := by decide
def m2B2_c29 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick]
private def m2B2_b29 : List UInt8 := [0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79]
theorem m2B2_sz_c29 : m2B2_c29.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c29 : m2B2_b29 = (m2B2_c29.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c29 : m2B2_c29.all validOpEncoding = true := by decide
def m2B2_c30 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke]
private def m2B2_b30 : List UInt8 := [0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a]
theorem m2B2_sz_c30 : m2B2_c30.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c30 : m2B2_b30 = (m2B2_c30.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c30 : m2B2_c30.all validOpEncoding = true := by decide
def m2B2_c31 : Array Opcode := #[.opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd]
private def m2B2_b31 : List UInt8 := [0x55, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x16, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93]
theorem m2B2_sz_c31 : m2B2_c31.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c31 : m2B2_b31 = (m2B2_c31.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c31 : m2B2_c31.all validOpEncoding = true := by decide
def m2B2_c32 : Array Opcode := #[.opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d])]
private def m2B2_b32 : List UInt8 := [0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x1b, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x2d]
theorem m2B2_sz_c32 : m2B2_c32.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c32 : m2B2_b32 = (m2B2_c32.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c32 : m2B2_c32.all validOpEncoding = true := by decide
def m2B2_c33 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2B2_b33 : List UInt8 := [0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x15, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39]
theorem m2B2_sz_c33 : m2B2_c33.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c33 : m2B2_b33 = (m2B2_c33.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c33 : m2B2_c33.all validOpEncoding = true := by decide
def m2B2_c34 : Array Opcode := #[.opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2B2_b34 : List UInt8 := [0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x16, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x57, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x15, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x13, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39]
theorem m2B2_sz_c34 : m2B2_c34.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c34 : m2B2_b34 = (m2B2_c34.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c34 : m2B2_c34.all validOpEncoding = true := by decide
def m2B2_c35 : Array Opcode := #[.opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke]
private def m2B2_b35 : List UInt8 := [0x8a, 0x57, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x11, 0x79, 0x01, 0x20, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x11, 0x79, 0x01, 0x20, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x16, 0x79, 0x01, 0x16, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x2e, 0x8a]
theorem m2B2_sz_c35 : m2B2_c35.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c35 : m2B2_b35 = (m2B2_c35.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c35 : m2B2_c35.all validOpEncoding = true := by decide
def m2B2_c36 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick]
private def m2B2_b36 : List UInt8 := [0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x3a, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x12, 0x79, 0x76, 0x51, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79]
theorem m2B2_sz_c36 : m2B2_c36.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c36 : m2B2_b36 = (m2B2_c36.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c36 : m2B2_c36.all validOpEncoding = true := by decide
def m2B2_c37 : Array Opcode := #[.opSmallInt 15, .opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 7, .opPick, .opSmallInt 16, .opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 16, .opPick, .opDup, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 2, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2B2_b37 : List UInt8 := [0x5f, 0x79, 0x76, 0x51, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x57, 0x79, 0x60, 0x79, 0x76, 0x51, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x60, 0x79, 0x76, 0x51, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x52, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39]
theorem m2B2_sz_c37 : m2B2_c37.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c37 : m2B2_b37 = (m2B2_c37.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c37 : m2B2_c37.all validOpEncoding = true := by decide
def m2B2_c38 : Array Opcode := #[.opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 3, .opPick, .opSmallInt 2, .opMul, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 3, .opMul, .opAdd, .opSmallInt 6, .opPick, .opAdd, .opSmallInt 7, .opPick, .opSmallInt 2, .opMul, .opAdd, .opSmallInt 8, .opPick, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 4, .opMul, .opSmallInt 3, .opPick, .opSmallInt 5, .opMul]
private def m2B2_b38 : List UInt8 := [0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x33, 0x8a, 0x6b, 0x01, 0x4e, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x30, 0x8a, 0x51, 0x79, 0x53, 0x79, 0x52, 0x95, 0x93, 0x54, 0x79, 0x53, 0x95, 0x93, 0x56, 0x79, 0x93, 0x57, 0x79, 0x52, 0x95, 0x93, 0x58, 0x79, 0x53, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x54, 0x95, 0x53, 0x79, 0x55, 0x95]
theorem m2B2_sz_c38 : m2B2_c38.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c38 : m2B2_b38 = (m2B2_c38.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c38 : m2B2_c38.all validOpEncoding = true := by decide
def m2B2_c39 : Array Opcode := #[.opAdd, .opSmallInt 4, .opPick, .opSmallInt 6, .opMul, .opAdd, .opSmallInt 5, .opPick, .opSmallInt 7, .opMul, .opAdd, .opSmallInt 6, .opPick, .opSmallInt 5, .opMul, .opAdd, .opSmallInt 7, .opPick, .opSmallInt 6, .opMul, .opAdd, .opSmallInt 8, .opPick, .opSmallInt 7, .opMul, .opAdd, .opSmallInt 9, .opPick, .opSmallInt 4, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 8, .opMul, .opSmallInt 4, .opPick, .opSmallInt 9, .opMul, .opAdd, .opSmallInt 5, .opPick, .opSmallInt 10, .opMul, .opAdd, .opSmallInt 6, .opPick, .opSmallInt 11]
private def m2B2_b39 : List UInt8 := [0x93, 0x54, 0x79, 0x56, 0x95, 0x93, 0x55, 0x79, 0x57, 0x95, 0x93, 0x56, 0x79, 0x55, 0x95, 0x93, 0x57, 0x79, 0x56, 0x95, 0x93, 0x58, 0x79, 0x57, 0x95, 0x93, 0x59, 0x79, 0x54, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x58, 0x95, 0x54, 0x79, 0x59, 0x95, 0x93, 0x55, 0x79, 0x5a, 0x95, 0x93, 0x56, 0x79, 0x5b]
theorem m2B2_sz_c39 : m2B2_c39.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c39 : m2B2_b39 = (m2B2_c39.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c39 : m2B2_c39.all validOpEncoding = true := by decide
def m2B2_c40 : Array Opcode := #[.opMul, .opAdd, .opSmallInt 7, .opPick, .opSmallInt 10, .opMul, .opAdd, .opSmallInt 8, .opPick, .opSmallInt 11, .opMul, .opAdd, .opSmallInt 9, .opPick, .opSmallInt 8, .opMul, .opAdd, .opSmallInt 10, .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 12, .opMul, .opSmallInt 5, .opPick, .opSmallInt 13, .opMul, .opAdd, .opSmallInt 6, .opPick, .opSmallInt 14, .opMul, .opAdd, .opSmallInt 7, .opPick, .opSmallInt 15, .opMul, .opAdd, .opSmallInt 8, .opPick, .opSmallInt 15, .opMul, .opAdd, .opSmallInt 9, .opPick]
private def m2B2_b40 : List UInt8 := [0x95, 0x93, 0x57, 0x79, 0x5a, 0x95, 0x93, 0x58, 0x79, 0x5b, 0x95, 0x93, 0x59, 0x79, 0x58, 0x95, 0x93, 0x5a, 0x79, 0x59, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x53, 0x79, 0x5c, 0x95, 0x55, 0x79, 0x5d, 0x95, 0x93, 0x56, 0x79, 0x5e, 0x95, 0x93, 0x57, 0x79, 0x5f, 0x95, 0x93, 0x58, 0x79, 0x5f, 0x95, 0x93, 0x59, 0x79]
theorem m2B2_sz_c40 : m2B2_c40.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c40 : m2B2_b40 = (m2B2_c40.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c40 : m2B2_c40.all validOpEncoding = true := by decide
def m2B2_c41 : Array Opcode := #[.opSmallInt 12, .opMul, .opAdd, .opSmallInt 10, .opPick, .opSmallInt 13, .opMul, .opAdd, .opSmallInt 11, .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 2, .opMul, .opSmallInt 15, .opPick, .opSmallInt 4, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 8, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 10, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 12]
private def m2B2_b41 : List UInt8 := [0x5c, 0x95, 0x93, 0x5a, 0x79, 0x5d, 0x95, 0x93, 0x5b, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x57, 0x79, 0x01, 0x57, 0x79, 0x01, 0x57, 0x79, 0x01, 0x30, 0x8a, 0x5d, 0x79, 0x52, 0x95, 0x5f, 0x79, 0x54, 0x95, 0x93, 0x60, 0x79, 0x56, 0x95, 0x93, 0x01, 0x11, 0x79, 0x58, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5c]
theorem m2B2_sz_c41 : m2B2_c41.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c41 : m2B2_b41 = (m2B2_c41.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c41 : m2B2_c41.all validOpEncoding = true := by decide
def m2B2_c42 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 2, .opMul, .opSmallInt 15, .opPick, .opSmallInt 3, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 7, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 4, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 12, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 15, .opMul, .opAdd]
private def m2B2_b42 : List UInt8 := [0x95, 0x93, 0x01, 0x14, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x5d, 0x79, 0x52, 0x95, 0x5f, 0x79, 0x53, 0x95, 0x93, 0x60, 0x79, 0x57, 0x95, 0x93, 0x01, 0x11, 0x79, 0x54, 0x95, 0x93, 0x01, 0x12, 0x79, 0x93, 0x01, 0x13, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x14, 0x79, 0x59, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5f, 0x95, 0x93]
theorem m2B2_sz_c42 : m2B2_c42.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c42 : m2B2_b42 = (m2B2_c42.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c42 : m2B2_c42.all validOpEncoding = true := by decide
def m2B2_c43 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 13, .opPick, .opSmallInt 3, .opMul, .opSmallInt 15, .opPick, .opSmallInt 10, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 7, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 11, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 8, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 4, .opPick]
private def m2B2_b43 : List UInt8 := [0x01, 0x2a, 0x8a, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x53, 0x95, 0x5f, 0x79, 0x5a, 0x95, 0x93, 0x60, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x11, 0x79, 0x57, 0x95, 0x93, 0x01, 0x12, 0x79, 0x56, 0x95, 0x93, 0x01, 0x13, 0x79, 0x59, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x15, 0x79, 0x58, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x54, 0x79]
theorem m2B2_sz_c43 : m2B2_c43.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c43 : m2B2_b43 = (m2B2_c43.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c43 : m2B2_c43.all validOpEncoding = true := by decide
def m2B2_c44 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 13, .opPick, .opSmallInt 10, .opMul, .opSmallInt 15, .opPick, .opSmallInt 12, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 4, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 11, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 13, .opPick, .opSmallInt 12]
private def m2B2_b44 : List UInt8 := [0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x5a, 0x95, 0x5f, 0x79, 0x5c, 0x95, 0x93, 0x60, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x12, 0x79, 0x54, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x14, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x93, 0x01, 0x2a, 0x8a, 0x55, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x5c]
theorem m2B2_sz_c44 : m2B2_c44.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c44 : m2B2_b44 = (m2B2_c44.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c44 : m2B2_c44.all validOpEncoding = true := by decide
def m2B2_c45 : Array Opcode := #[.opMul, .opSmallInt 15, .opPick, .opSmallInt 9, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 15, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 7, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 13, .opPick, .opSmallInt 9, .opMul, .opSmallInt 15, .opPick, .opSmallInt 11, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 8]
private def m2B2_b45 : List UInt8 := [0x95, 0x5f, 0x79, 0x59, 0x95, 0x93, 0x60, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x12, 0x79, 0x57, 0x95, 0x93, 0x01, 0x13, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x56, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x59, 0x95, 0x5f, 0x79, 0x5b, 0x95, 0x93, 0x60, 0x79, 0x58]
theorem m2B2_sz_c45 : m2B2_c45.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c45 : m2B2_b45 = (m2B2_c45.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c45 : m2B2_c45.all validOpEncoding = true := by decide
def m2B2_c46 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 15, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 2, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 4, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 13, .opPick, .opSmallInt 11, .opMul, .opSmallInt 15, .opPick, .opSmallInt 5, .opMul, .opAdd, .opSmallInt 16, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 8, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 14, .opMul]
private def m2B2_b46 : List UInt8 := [0x95, 0x93, 0x01, 0x11, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x14, 0x79, 0x52, 0x95, 0x93, 0x01, 0x15, 0x79, 0x54, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x5b, 0x95, 0x5f, 0x79, 0x55, 0x95, 0x93, 0x60, 0x79, 0x93, 0x01, 0x11, 0x79, 0x58, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5e, 0x95]
theorem m2B2_sz_c46 : m2B2_c46.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c46 : m2B2_b46 = (m2B2_c46.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c46 : m2B2_c46.all validOpEncoding = true := by decide
def m2B2_c47 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 2, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 7, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 13, .opPick, .opSmallInt 15, .opPick, .opSmallInt 3, .opMul, .opAdd, .opSmallInt 16, .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 7, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 11]
private def m2B2_b47 : List UInt8 := [0x93, 0x01, 0x13, 0x79, 0x52, 0x95, 0x93, 0x01, 0x14, 0x79, 0x53, 0x95, 0x93, 0x01, 0x15, 0x79, 0x57, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x5d, 0x79, 0x5f, 0x79, 0x53, 0x95, 0x93, 0x60, 0x79, 0x55, 0x95, 0x93, 0x01, 0x11, 0x79, 0x57, 0x95, 0x93, 0x01, 0x12, 0x79, 0x59, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5b]
theorem m2B2_sz_c47 : m2B2_c47.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c47 : m2B2_b47 = (m2B2_c47.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c47 : m2B2_c47.all validOpEncoding = true := by decide
def m2B2_c48 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 15, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 14, .opPick, .opSmallInt 6, .opMul, .opSmallInt 16, .opPick, .opSmallInt 10, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 11, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 8]
private def m2B2_b48 : List UInt8 := [0x95, 0x93, 0x01, 0x14, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x56, 0x95, 0x60, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x14, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x16, 0x79, 0x58]
theorem m2B2_sz_c48 : m2B2_c48.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c48 : m2B2_b48 = (m2B2_c48.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c48 : m2B2_c48.all validOpEncoding = true := by decide
def m2B2_c49 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 14, .opPick, .opSmallInt 4, .opMul, .opSmallInt 16, .opPick, .opSmallInt 12, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 2, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 14, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 15, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 5, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 14, .opPick]
private def m2B2_b49 : List UInt8 := [0x95, 0x93, 0x01, 0x2a, 0x8a, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x54, 0x95, 0x60, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x11, 0x79, 0x52, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x13, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x16, 0x79, 0x93, 0x01, 0x2a, 0x8a, 0x55, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79]
theorem m2B2_sz_c49 : m2B2_c49.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c49 : m2B2_b49 = (m2B2_c49.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c49 : m2B2_c49.all validOpEncoding = true := by decide
def m2B2_c50 : Array Opcode := #[.opSmallInt 7, .opMul, .opSmallInt 16, .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 15, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 2, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 8, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 6, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 14, .opPick, .opSmallInt 13, .opMul, .opSmallInt 16, .opPick, .opSmallInt 11, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick]
private def m2B2_b50 : List UInt8 := [0x57, 0x95, 0x60, 0x79, 0x59, 0x95, 0x93, 0x01, 0x11, 0x79, 0x53, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x14, 0x79, 0x52, 0x95, 0x93, 0x01, 0x15, 0x79, 0x58, 0x95, 0x93, 0x01, 0x16, 0x79, 0x56, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5d, 0x95, 0x60, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x11, 0x79]
theorem m2B2_sz_c50 : m2B2_c50.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c50 : m2B2_b50 = (m2B2_c50.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c50 : m2B2_c50.all validOpEncoding = true := by decide
def m2B2_c51 : Array Opcode := #[.opSmallInt 10, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 8, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 2, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 4, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 14, .opPick, .opSmallInt 14, .opMul, .opSmallInt 16, .opPick, .opSmallInt 5, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 12, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opAdd]
private def m2B2_b51 : List UInt8 := [0x5a, 0x95, 0x93, 0x01, 0x12, 0x79, 0x58, 0x95, 0x93, 0x01, 0x13, 0x79, 0x52, 0x95, 0x93, 0x01, 0x14, 0x79, 0x53, 0x95, 0x93, 0x01, 0x15, 0x79, 0x93, 0x01, 0x16, 0x79, 0x54, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5e, 0x95, 0x60, 0x79, 0x55, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x12, 0x79, 0x93]
theorem m2B2_sz_c51 : m2B2_c51.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c51 : m2B2_b51 = (m2B2_c51.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c51 : m2B2_c51.all validOpEncoding = true := by decide
def m2B2_c52 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 10, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 7, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 14, .opPick, .opSmallInt 15, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 9, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 6, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 10, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 12, .opMul]
private def m2B2_b52 : List UInt8 := [0x01, 0x13, 0x79, 0x53, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x15, 0x79, 0x56, 0x95, 0x93, 0x01, 0x16, 0x79, 0x57, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5f, 0x95, 0x01, 0x11, 0x79, 0x59, 0x95, 0x93, 0x01, 0x12, 0x79, 0x56, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5c, 0x95]
theorem m2B2_sz_c52 : m2B2_c52.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c52 : m2B2_b52 = (m2B2_c52.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c52 : m2B2_c52.all validOpEncoding = true := by decide
def m2B2_c53 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 4, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat]
private def m2B2_b53 : List UInt8 := [0x93, 0x01, 0x15, 0x79, 0x54, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x59, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x6a, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x01, 0x6a, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e]
theorem m2B2_sz_c53 : m2B2_c53.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c53 : m2B2_b53 = (m2B2_c53.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c53 : m2B2_c53.all validOpEncoding = true := by decide
def m2B2_c54 : Array Opcode := #[.opSwap, .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .push .op0 ByteArray.empty, .opPick, .opDup, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 1, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 4, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67])]
private def m2B2_b54 : List UInt8 := [0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x00, 0x79, 0x76, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x63, 0x79, 0x01, 0x63, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x62, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x61, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x60, 0x79, 0x54, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x67]
theorem m2B2_sz_c54 : m2B2_c54.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c54 : m2B2_b54 = (m2B2_c54.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c54 : m2B2_c54.all validOpEncoding = true := by decide
def m2B2_c55 : Array Opcode := #[.opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 2, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 3, .opLShiftNum, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick]
private def m2B2_b55 : List UInt8 := [0x79, 0x51, 0x8d, 0x01, 0x67, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x66, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x69, 0x79, 0x51, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x57, 0x79, 0x01, 0x61, 0x79, 0x01, 0x4b, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x65, 0x79, 0x01, 0x67, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x68, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x49, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x01, 0x66, 0x79, 0x01, 0x66, 0x79]
theorem m2B2_sz_c55 : m2B2_c55.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c55 : m2B2_b55 = (m2B2_c55.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c55 : m2B2_c55.all validOpEncoding = true := by decide
def m2B2_c56 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 1, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2B2_b56 : List UInt8 := [0x01, 0x5d, 0x79, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x53, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x01, 0x72, 0x79, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x66, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x67, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x68, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x51, 0x01, 0x67, 0x79, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x68, 0x79, 0x01, 0x39]
theorem m2B2_sz_c56 : m2B2_c56.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c56 : m2B2_b56 = (m2B2_c56.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c56 : m2B2_c56.all validOpEncoding = true := by decide
def m2B2_c57 : Array Opcode := #[.opInvoke, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 3, .opPick, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 5, .opPick, .opSmallInt 6, .opPick, .opSmallInt 15, .opPick, .opSmallInt 6, .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick]
private def m2B2_b57 : List UInt8 := [0x8a, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x51, 0x79, 0x01, 0x2e, 0x8a, 0x54, 0x79, 0x55, 0x79, 0x56, 0x79, 0x5f, 0x79, 0x56, 0x79, 0x93, 0x01, 0x7f, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x7f, 0x79, 0x02, 0x80, 0x01, 0x01, 0x24, 0x8a, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x7f, 0x79]
theorem m2B2_sz_c57 : m2B2_c57.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c57 : m2B2_b57 = (m2B2_c57.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c57 : m2B2_c57.all validOpEncoding = true := by decide
def m2B2_c58 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x40, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .opSmallInt 16, .opPick, .opSmallInt 1, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x58, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 15, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 1, .opAdd]
private def m2B2_b58 : List UInt8 := [0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x5e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x60, 0x79, 0x51, 0x93, 0x02, 0x80, 0x00, 0x79, 0x02, 0xd8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x80, 0x00, 0x79, 0x02, 0x98, 0x01, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x80, 0x00, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x11, 0x79, 0x51, 0x93]
theorem m2B2_sz_c58 : m2B2_c58.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c58 : m2B2_b58 = (m2B2_c58.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c58 : m2B2_c58.all validOpEncoding = true := by decide
def m2B2_c59 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 1, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24])]
private def m2B2_b59 : List UInt8 := [0x02, 0x81, 0x00, 0x79, 0x02, 0xf0, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xb0, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x12, 0x79, 0x51, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0x08, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0xc8, 0x01, 0x01, 0x24]
theorem m2B2_sz_c59 : m2B2_c59.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c59 : m2B2_b59 = (m2B2_c59.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c59 : m2B2_c59.all validOpEncoding = true := by decide
def m2B2_c60 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opSmallInt 5, .opPick, .opSmallInt 6, .opPick, .opSmallInt 7, .opPick, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 1, .opAdd, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39])]
private def m2B2_b60 : List UInt8 := [0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x55, 0x79, 0x56, 0x79, 0x57, 0x79, 0x58, 0x79, 0x01, 0x11, 0x79, 0x51, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0x20, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xe0, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39]
theorem m2B2_sz_c60 : m2B2_c60.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c60 : m2B2_b60 = (m2B2_c60.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c60 : m2B2_c60.all validOpEncoding = true := by decide
def m2B2_c61 : Array Opcode := #[.opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 16, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .opSmallInt 1, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x38, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf8, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke]
private def m2B2_b61 : List UInt8 := [0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x12, 0x79, 0x51, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0x38, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0xf8, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a]
theorem m2B2_sz_c61 : m2B2_c61.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c61 : m2B2_b61 = (m2B2_c61.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c61 : m2B2_c61.all validOpEncoding = true := by decide
def m2B2_c62 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 1, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x50, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x10, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 1, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x68, 0x01]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd]
private def m2B2_b62 : List UInt8 := [0x01, 0x13, 0x79, 0x51, 0x93, 0x02, 0x83, 0x00, 0x79, 0x02, 0x50, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x83, 0x00, 0x79, 0x02, 0x10, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x83, 0x00, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x14, 0x79, 0x51, 0x93, 0x02, 0x84, 0x00, 0x79, 0x02, 0x68, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x39, 0x8a, 0x93]
theorem m2B2_sz_c62 : m2B2_c62.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c62 : m2B2_b62 = (m2B2_c62.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c62 : m2B2_c62.all validOpEncoding = true := by decide
def m2B2_c63 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick]
private def m2B2_b63 : List UInt8 := [0x02, 0x84, 0x00, 0x79, 0x02, 0x28, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x84, 0x00, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x01, 0x69, 0x79, 0x01, 0x73, 0x79, 0x01, 0x39, 0x8a, 0x5a, 0x79, 0x01, 0x6a, 0x79, 0x01, 0x79, 0x79, 0x01, 0x76, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x51, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x79]
theorem m2B2_sz_c63 : m2B2_c63.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c63 : m2B2_b63 = (m2B2_c63.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c63 : m2B2_c63.all validOpEncoding = true := by decide
def m2B2_c64 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 3, .opLShiftNum, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 2, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick]
private def m2B2_b64 : List UInt8 := [0x01, 0x2b, 0x79, 0x01, 0x2d, 0x8a, 0x00, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x60, 0x79, 0x01, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x6c, 0x79, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x6e, 0x79, 0x01, 0x37, 0x79, 0x01, 0x79, 0x79, 0x53, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x51, 0x79, 0x52, 0x79, 0x54, 0x79, 0x01, 0x33, 0x79, 0x01, 0x66, 0x79]
theorem m2B2_sz_c64 : m2B2_c64.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c64 : m2B2_b64 = (m2B2_c64.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c64 : m2B2_c64.all validOpEncoding = true := by decide
def m2B2_c65 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 2, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 11, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke]
private def m2B2_b65 : List UInt8 := [0x01, 0x5b, 0x79, 0x01, 0x5a, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x18, 0x79, 0x52, 0x93, 0x01, 0x14, 0x79, 0x01, 0x67, 0x79, 0x5b, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x58, 0x79, 0x01, 0x18, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x72, 0x79, 0x01, 0x28, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x74, 0x79, 0x01, 0x3d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a]
theorem m2B2_sz_c65 : m2B2_c65.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c65 : m2B2_b65 = (m2B2_c65.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c65 : m2B2_c65.all validOpEncoding = true := by decide
def m2B2_c66 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 2, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18])]
private def m2B2_b66 : List UInt8 := [0x01, 0x17, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x43, 0x79, 0x01, 0x16, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x19, 0x79, 0x52, 0x93, 0x01, 0x15, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x59, 0x79, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x73, 0x79, 0x01, 0x28, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x75, 0x79, 0x01, 0x3e, 0x79, 0x58, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x18]
theorem m2B2_sz_c66 : m2B2_c66.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c66 : m2B2_b66 = (m2B2_c66.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c66 : m2B2_c66.all validOpEncoding = true := by decide
def m2B2_c67 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 2, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a])]
private def m2B2_b67 : List UInt8 := [0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x3d, 0x79, 0x01, 0x17, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1a, 0x79, 0x52, 0x93, 0x01, 0x16, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x14, 0x79, 0x02, 0x83, 0x00, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x26, 0x79, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x42, 0x79, 0x01, 0x18, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a]
theorem m2B2_sz_c67 : m2B2_c67.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c67 : m2B2_b67 = (m2B2_c67.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c67 : m2B2_c67.all validOpEncoding = true := by decide
def m2B2_c68 : Array Opcode := #[.opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 2, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 14, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick]
private def m2B2_b68 : List UInt8 := [0x8a, 0x01, 0x1b, 0x79, 0x52, 0x93, 0x01, 0x17, 0x79, 0x01, 0x6b, 0x79, 0x5e, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1c, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x16, 0x79, 0x01, 0x76, 0x79, 0x02, 0x81, 0x00, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x77, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x1b, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x58, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44, 0x79, 0x01, 0x19, 0x79]
theorem m2B2_sz_c68 : m2B2_c68.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c68 : m2B2_b68 = (m2B2_c68.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c68 : m2B2_c68.all validOpEncoding = true := by decide
def m2B2_c69 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .opSmallInt 7, .opMul, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x6a])]
private def m2B2_b69 : List UInt8 := [0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x71, 0x79, 0x01, 0x6d, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x01, 0x67, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x60, 0x79, 0x01, 0x5a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x66, 0x79, 0x01, 0x66, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x59, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x57, 0x95, 0x01, 0x2a, 0x8a, 0x00, 0x01, 0x32, 0x79, 0x01, 0x6a]
theorem m2B2_sz_c69 : m2B2_c69.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c69 : m2B2_b69 = (m2B2_c69.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c69 : m2B2_c69.all validOpEncoding = true := by decide
def m2B2_c70 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push .op0 ByteArray.empty, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 2, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke]
private def m2B2_b70 : List UInt8 := [0x79, 0x01, 0x5c, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x32, 0x79, 0x01, 0x64, 0x79, 0x01, 0x3e, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x38, 0x79, 0x53, 0x79, 0x01, 0x2d, 0x8a, 0x00, 0x54, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x1c, 0x79, 0x52, 0x93, 0x01, 0x18, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x76, 0x79, 0x01, 0x17, 0x79, 0x51, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a]
theorem m2B2_sz_c70 : m2B2_c70.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c70 : m2B2_b70 = (m2B2_c70.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c70 : m2B2_c70.all validOpEncoding = true := by decide
def m2B2_c71 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 1, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x2d]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44])]
private def m2B2_b71 : List UInt8 := [0x01, 0x1c, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x59, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x4e, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1d, 0x79, 0x51, 0x93, 0x01, 0x4a, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x58, 0x01, 0x69, 0x79, 0x01, 0x41, 0x79, 0x58, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44]
theorem m2B2_sz_c71 : m2B2_c71.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c71 : m2B2_b71 = (m2B2_c71.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c71 : m2B2_c71.all validOpEncoding = true := by decide
def m2B2_c72 : Array Opcode := #[.opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 3, .opAdd, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick]
private def m2B2_b72 : List UInt8 := [0x79, 0x01, 0x1c, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1e, 0x79, 0x53, 0x93, 0x58, 0x79, 0x01, 0x1f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x76, 0x79, 0x01, 0x22, 0x79, 0x01, 0x39, 0x8a, 0x02, 0x86, 0x00, 0x79, 0x01, 0x22, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x7a, 0x79, 0x01, 0x43, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x45, 0x79, 0x01, 0x1d, 0x79]
theorem m2B2_sz_c72 : m2B2_c72.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c72 : m2B2_b72 = (m2B2_c72.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c72 : m2B2_c72.all validOpEncoding = true := by decide
def m2B2_c73 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 3, .opAdd, .opSmallInt 9, .opPick, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .opSmallInt 8, .push (.direct 1) (ByteArray.mk #[0x2e]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat]
private def m2B2_b73 : List UInt8 := [0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1f, 0x79, 0x53, 0x93, 0x59, 0x79, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x42, 0x79, 0x58, 0x01, 0x2e, 0x8a, 0x01, 0x1f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x02, 0x82, 0x00, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e]
theorem m2B2_sz_c73 : m2B2_c73.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c73 : m2B2_b73 = (m2B2_c73.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c73 : m2B2_c73.all validOpEncoding = true := by decide
def m2B2_c74 : Array Opcode := #[.opSwap, .push (.direct 9) (ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]), .opCat, .opSwap, .opCat, .opBin2Num, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opSmallInt 1, .opPick, .opSmallInt 1, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 7, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 2, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push (.direct 1) (ByteArray.mk #[0x13])]
private def m2B2_b74 : List UInt8 := [0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x02, 0x84, 0x00, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x02, 0x85, 0x00, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x51, 0x79, 0x01, 0x2f, 0x8a, 0x51, 0x79, 0x01, 0x2f, 0x8a, 0x51, 0x79, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x13]
theorem m2B2_sz_c74 : m2B2_c74.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c74 : m2B2_b74 = (m2B2_c74.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c74 : m2B2_c74.all validOpEncoding = true := by decide
def m2B2_c75 : Array Opcode := #[.opPick, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 2, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 12, .opPick, .opSmallInt 12, .opPick, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x33]), .opInvoke, .opToAltStack]
private def m2B2_b75 : List UInt8 := [0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x93, 0x52, 0x79, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x5c, 0x79, 0x5c, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x93, 0x54, 0x79, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x33, 0x8a, 0x6b]
theorem m2B2_sz_c75 : m2B2_c75.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c75 : m2B2_b75 = (m2B2_c75.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c75 : m2B2_c75.all validOpEncoding = true := by decide
def m2B2_c76 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
private def m2B2_b76 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d]
theorem m2B2_sz_c76 : m2B2_c76.size = 50 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c76 : m2B2_b76 = (m2B2_c76.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c76 : m2B2_c76.all validOpEncoding = true := by decide
def m2B2_c77 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opSwap, .opCat, .opNip, .opEqualVerify, .opSmallInt 1]
private def m2B2_b77 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x7c, 0x7e, 0x77, 0x88, 0x51]
theorem m2B2_sz_c77 : m2B2_c77.size = 29 := rfl
set_option maxHeartbeats 800000 in
private theorem m2B2_enc_c77 : m2B2_b77 = (m2B2_c77.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by decide
private theorem m2B2_val_c77 : m2B2_c77.all validOpEncoding = true := by decide
def m2B2_t0_0 : Array Opcode := m2B2_c0 ++ m2B2_c1
theorem m2B2_sz_t0_0 : m2B2_t0_0.size = 100 := by simp [m2B2_t0_0, m2B2_sz_c0, m2B2_sz_c1]
def m2B2_t0_1 : Array Opcode := m2B2_c2 ++ m2B2_c3
theorem m2B2_sz_t0_1 : m2B2_t0_1.size = 100 := by simp [m2B2_t0_1, m2B2_sz_c2, m2B2_sz_c3]
def m2B2_t0_2 : Array Opcode := m2B2_c4 ++ m2B2_c5
theorem m2B2_sz_t0_2 : m2B2_t0_2.size = 100 := by simp [m2B2_t0_2, m2B2_sz_c4, m2B2_sz_c5]
def m2B2_t0_3 : Array Opcode := m2B2_c6 ++ m2B2_c7
theorem m2B2_sz_t0_3 : m2B2_t0_3.size = 100 := by simp [m2B2_t0_3, m2B2_sz_c6, m2B2_sz_c7]
def m2B2_t0_4 : Array Opcode := m2B2_c8 ++ m2B2_c9
theorem m2B2_sz_t0_4 : m2B2_t0_4.size = 100 := by simp [m2B2_t0_4, m2B2_sz_c8, m2B2_sz_c9]
def m2B2_t0_5 : Array Opcode := m2B2_c10 ++ m2B2_c11
theorem m2B2_sz_t0_5 : m2B2_t0_5.size = 100 := by simp [m2B2_t0_5, m2B2_sz_c10, m2B2_sz_c11]
def m2B2_t0_6 : Array Opcode := m2B2_c12 ++ m2B2_c13
theorem m2B2_sz_t0_6 : m2B2_t0_6.size = 100 := by simp [m2B2_t0_6, m2B2_sz_c12, m2B2_sz_c13]
def m2B2_t0_7 : Array Opcode := m2B2_c14 ++ m2B2_c15
theorem m2B2_sz_t0_7 : m2B2_t0_7.size = 100 := by simp [m2B2_t0_7, m2B2_sz_c14, m2B2_sz_c15]
def m2B2_t0_8 : Array Opcode := m2B2_c16 ++ m2B2_c17
theorem m2B2_sz_t0_8 : m2B2_t0_8.size = 100 := by simp [m2B2_t0_8, m2B2_sz_c16, m2B2_sz_c17]
def m2B2_t0_9 : Array Opcode := m2B2_c18 ++ m2B2_c19
theorem m2B2_sz_t0_9 : m2B2_t0_9.size = 100 := by simp [m2B2_t0_9, m2B2_sz_c18, m2B2_sz_c19]
def m2B2_t0_10 : Array Opcode := m2B2_c20 ++ m2B2_c21
theorem m2B2_sz_t0_10 : m2B2_t0_10.size = 100 := by simp [m2B2_t0_10, m2B2_sz_c20, m2B2_sz_c21]
def m2B2_t0_11 : Array Opcode := m2B2_c22 ++ m2B2_c23
theorem m2B2_sz_t0_11 : m2B2_t0_11.size = 100 := by simp [m2B2_t0_11, m2B2_sz_c22, m2B2_sz_c23]
def m2B2_t0_12 : Array Opcode := m2B2_c24 ++ m2B2_c25
theorem m2B2_sz_t0_12 : m2B2_t0_12.size = 100 := by simp [m2B2_t0_12, m2B2_sz_c24, m2B2_sz_c25]
def m2B2_t0_13 : Array Opcode := m2B2_c26 ++ m2B2_c27
theorem m2B2_sz_t0_13 : m2B2_t0_13.size = 100 := by simp [m2B2_t0_13, m2B2_sz_c26, m2B2_sz_c27]
def m2B2_t0_14 : Array Opcode := m2B2_c28 ++ m2B2_c29
theorem m2B2_sz_t0_14 : m2B2_t0_14.size = 100 := by simp [m2B2_t0_14, m2B2_sz_c28, m2B2_sz_c29]
def m2B2_t0_15 : Array Opcode := m2B2_c30 ++ m2B2_c31
theorem m2B2_sz_t0_15 : m2B2_t0_15.size = 100 := by simp [m2B2_t0_15, m2B2_sz_c30, m2B2_sz_c31]
def m2B2_t0_16 : Array Opcode := m2B2_c32 ++ m2B2_c33
theorem m2B2_sz_t0_16 : m2B2_t0_16.size = 100 := by simp [m2B2_t0_16, m2B2_sz_c32, m2B2_sz_c33]
def m2B2_t0_17 : Array Opcode := m2B2_c34 ++ m2B2_c35
theorem m2B2_sz_t0_17 : m2B2_t0_17.size = 100 := by simp [m2B2_t0_17, m2B2_sz_c34, m2B2_sz_c35]
def m2B2_t0_18 : Array Opcode := m2B2_c36 ++ m2B2_c37
theorem m2B2_sz_t0_18 : m2B2_t0_18.size = 100 := by simp [m2B2_t0_18, m2B2_sz_c36, m2B2_sz_c37]
def m2B2_t0_19 : Array Opcode := m2B2_c38 ++ m2B2_c39
theorem m2B2_sz_t0_19 : m2B2_t0_19.size = 100 := by simp [m2B2_t0_19, m2B2_sz_c38, m2B2_sz_c39]
def m2B2_t0_20 : Array Opcode := m2B2_c40 ++ m2B2_c41
theorem m2B2_sz_t0_20 : m2B2_t0_20.size = 100 := by simp [m2B2_t0_20, m2B2_sz_c40, m2B2_sz_c41]
def m2B2_t0_21 : Array Opcode := m2B2_c42 ++ m2B2_c43
theorem m2B2_sz_t0_21 : m2B2_t0_21.size = 100 := by simp [m2B2_t0_21, m2B2_sz_c42, m2B2_sz_c43]
def m2B2_t0_22 : Array Opcode := m2B2_c44 ++ m2B2_c45
theorem m2B2_sz_t0_22 : m2B2_t0_22.size = 100 := by simp [m2B2_t0_22, m2B2_sz_c44, m2B2_sz_c45]
def m2B2_t0_23 : Array Opcode := m2B2_c46 ++ m2B2_c47
theorem m2B2_sz_t0_23 : m2B2_t0_23.size = 100 := by simp [m2B2_t0_23, m2B2_sz_c46, m2B2_sz_c47]
def m2B2_t0_24 : Array Opcode := m2B2_c48 ++ m2B2_c49
theorem m2B2_sz_t0_24 : m2B2_t0_24.size = 100 := by simp [m2B2_t0_24, m2B2_sz_c48, m2B2_sz_c49]
def m2B2_t0_25 : Array Opcode := m2B2_c50 ++ m2B2_c51
theorem m2B2_sz_t0_25 : m2B2_t0_25.size = 100 := by simp [m2B2_t0_25, m2B2_sz_c50, m2B2_sz_c51]
def m2B2_t0_26 : Array Opcode := m2B2_c52 ++ m2B2_c53
theorem m2B2_sz_t0_26 : m2B2_t0_26.size = 100 := by simp [m2B2_t0_26, m2B2_sz_c52, m2B2_sz_c53]
def m2B2_t0_27 : Array Opcode := m2B2_c54 ++ m2B2_c55
theorem m2B2_sz_t0_27 : m2B2_t0_27.size = 100 := by simp [m2B2_t0_27, m2B2_sz_c54, m2B2_sz_c55]
def m2B2_t0_28 : Array Opcode := m2B2_c56 ++ m2B2_c57
theorem m2B2_sz_t0_28 : m2B2_t0_28.size = 100 := by simp [m2B2_t0_28, m2B2_sz_c56, m2B2_sz_c57]
def m2B2_t0_29 : Array Opcode := m2B2_c58 ++ m2B2_c59
theorem m2B2_sz_t0_29 : m2B2_t0_29.size = 100 := by simp [m2B2_t0_29, m2B2_sz_c58, m2B2_sz_c59]
def m2B2_t0_30 : Array Opcode := m2B2_c60 ++ m2B2_c61
theorem m2B2_sz_t0_30 : m2B2_t0_30.size = 100 := by simp [m2B2_t0_30, m2B2_sz_c60, m2B2_sz_c61]
def m2B2_t0_31 : Array Opcode := m2B2_c62 ++ m2B2_c63
theorem m2B2_sz_t0_31 : m2B2_t0_31.size = 100 := by simp [m2B2_t0_31, m2B2_sz_c62, m2B2_sz_c63]
def m2B2_t0_32 : Array Opcode := m2B2_c64 ++ m2B2_c65
theorem m2B2_sz_t0_32 : m2B2_t0_32.size = 100 := by simp [m2B2_t0_32, m2B2_sz_c64, m2B2_sz_c65]
def m2B2_t0_33 : Array Opcode := m2B2_c66 ++ m2B2_c67
theorem m2B2_sz_t0_33 : m2B2_t0_33.size = 100 := by simp [m2B2_t0_33, m2B2_sz_c66, m2B2_sz_c67]
def m2B2_t0_34 : Array Opcode := m2B2_c68 ++ m2B2_c69
theorem m2B2_sz_t0_34 : m2B2_t0_34.size = 100 := by simp [m2B2_t0_34, m2B2_sz_c68, m2B2_sz_c69]
def m2B2_t0_35 : Array Opcode := m2B2_c70 ++ m2B2_c71
theorem m2B2_sz_t0_35 : m2B2_t0_35.size = 100 := by simp [m2B2_t0_35, m2B2_sz_c70, m2B2_sz_c71]
def m2B2_t0_36 : Array Opcode := m2B2_c72 ++ m2B2_c73
theorem m2B2_sz_t0_36 : m2B2_t0_36.size = 100 := by simp [m2B2_t0_36, m2B2_sz_c72, m2B2_sz_c73]
def m2B2_t0_37 : Array Opcode := m2B2_c74 ++ m2B2_c75
theorem m2B2_sz_t0_37 : m2B2_t0_37.size = 100 := by simp [m2B2_t0_37, m2B2_sz_c74, m2B2_sz_c75]
def m2B2_t0_38 : Array Opcode := m2B2_c76 ++ m2B2_c77
theorem m2B2_sz_t0_38 : m2B2_t0_38.size = 79 := by simp [m2B2_t0_38, m2B2_sz_c76, m2B2_sz_c77]
def m2B2_t1_0 : Array Opcode := m2B2_t0_0 ++ m2B2_t0_1
theorem m2B2_sz_t1_0 : m2B2_t1_0.size = 200 := by simp [m2B2_t1_0, m2B2_sz_t0_0, m2B2_sz_t0_1]
def m2B2_t1_1 : Array Opcode := m2B2_t0_2 ++ m2B2_t0_3
theorem m2B2_sz_t1_1 : m2B2_t1_1.size = 200 := by simp [m2B2_t1_1, m2B2_sz_t0_2, m2B2_sz_t0_3]
def m2B2_t1_2 : Array Opcode := m2B2_t0_4 ++ m2B2_t0_5
theorem m2B2_sz_t1_2 : m2B2_t1_2.size = 200 := by simp [m2B2_t1_2, m2B2_sz_t0_4, m2B2_sz_t0_5]
def m2B2_t1_3 : Array Opcode := m2B2_t0_6 ++ m2B2_t0_7
theorem m2B2_sz_t1_3 : m2B2_t1_3.size = 200 := by simp [m2B2_t1_3, m2B2_sz_t0_6, m2B2_sz_t0_7]
def m2B2_t1_4 : Array Opcode := m2B2_t0_8 ++ m2B2_t0_9
theorem m2B2_sz_t1_4 : m2B2_t1_4.size = 200 := by simp [m2B2_t1_4, m2B2_sz_t0_8, m2B2_sz_t0_9]
def m2B2_t1_5 : Array Opcode := m2B2_t0_10 ++ m2B2_t0_11
theorem m2B2_sz_t1_5 : m2B2_t1_5.size = 200 := by simp [m2B2_t1_5, m2B2_sz_t0_10, m2B2_sz_t0_11]
def m2B2_t1_6 : Array Opcode := m2B2_t0_12 ++ m2B2_t0_13
theorem m2B2_sz_t1_6 : m2B2_t1_6.size = 200 := by simp [m2B2_t1_6, m2B2_sz_t0_12, m2B2_sz_t0_13]
def m2B2_t1_7 : Array Opcode := m2B2_t0_14 ++ m2B2_t0_15
theorem m2B2_sz_t1_7 : m2B2_t1_7.size = 200 := by simp [m2B2_t1_7, m2B2_sz_t0_14, m2B2_sz_t0_15]
def m2B2_t1_8 : Array Opcode := m2B2_t0_16 ++ m2B2_t0_17
theorem m2B2_sz_t1_8 : m2B2_t1_8.size = 200 := by simp [m2B2_t1_8, m2B2_sz_t0_16, m2B2_sz_t0_17]
def m2B2_t1_9 : Array Opcode := m2B2_t0_18 ++ m2B2_t0_19
theorem m2B2_sz_t1_9 : m2B2_t1_9.size = 200 := by simp [m2B2_t1_9, m2B2_sz_t0_18, m2B2_sz_t0_19]
def m2B2_t1_10 : Array Opcode := m2B2_t0_20 ++ m2B2_t0_21
theorem m2B2_sz_t1_10 : m2B2_t1_10.size = 200 := by simp [m2B2_t1_10, m2B2_sz_t0_20, m2B2_sz_t0_21]
def m2B2_t1_11 : Array Opcode := m2B2_t0_22 ++ m2B2_t0_23
theorem m2B2_sz_t1_11 : m2B2_t1_11.size = 200 := by simp [m2B2_t1_11, m2B2_sz_t0_22, m2B2_sz_t0_23]
def m2B2_t1_12 : Array Opcode := m2B2_t0_24 ++ m2B2_t0_25
theorem m2B2_sz_t1_12 : m2B2_t1_12.size = 200 := by simp [m2B2_t1_12, m2B2_sz_t0_24, m2B2_sz_t0_25]
def m2B2_t1_13 : Array Opcode := m2B2_t0_26 ++ m2B2_t0_27
theorem m2B2_sz_t1_13 : m2B2_t1_13.size = 200 := by simp [m2B2_t1_13, m2B2_sz_t0_26, m2B2_sz_t0_27]
def m2B2_t1_14 : Array Opcode := m2B2_t0_28 ++ m2B2_t0_29
theorem m2B2_sz_t1_14 : m2B2_t1_14.size = 200 := by simp [m2B2_t1_14, m2B2_sz_t0_28, m2B2_sz_t0_29]
def m2B2_t1_15 : Array Opcode := m2B2_t0_30 ++ m2B2_t0_31
theorem m2B2_sz_t1_15 : m2B2_t1_15.size = 200 := by simp [m2B2_t1_15, m2B2_sz_t0_30, m2B2_sz_t0_31]
def m2B2_t1_16 : Array Opcode := m2B2_t0_32 ++ m2B2_t0_33
theorem m2B2_sz_t1_16 : m2B2_t1_16.size = 200 := by simp [m2B2_t1_16, m2B2_sz_t0_32, m2B2_sz_t0_33]
def m2B2_t1_17 : Array Opcode := m2B2_t0_34 ++ m2B2_t0_35
theorem m2B2_sz_t1_17 : m2B2_t1_17.size = 200 := by simp [m2B2_t1_17, m2B2_sz_t0_34, m2B2_sz_t0_35]
def m2B2_t1_18 : Array Opcode := m2B2_t0_36 ++ m2B2_t0_37
theorem m2B2_sz_t1_18 : m2B2_t1_18.size = 200 := by simp [m2B2_t1_18, m2B2_sz_t0_36, m2B2_sz_t0_37]
def m2B2_t2_0 : Array Opcode := m2B2_t1_0 ++ m2B2_t1_1
theorem m2B2_sz_t2_0 : m2B2_t2_0.size = 400 := by simp [m2B2_t2_0, m2B2_sz_t1_0, m2B2_sz_t1_1]
def m2B2_t2_1 : Array Opcode := m2B2_t1_2 ++ m2B2_t1_3
theorem m2B2_sz_t2_1 : m2B2_t2_1.size = 400 := by simp [m2B2_t2_1, m2B2_sz_t1_2, m2B2_sz_t1_3]
def m2B2_t2_2 : Array Opcode := m2B2_t1_4 ++ m2B2_t1_5
theorem m2B2_sz_t2_2 : m2B2_t2_2.size = 400 := by simp [m2B2_t2_2, m2B2_sz_t1_4, m2B2_sz_t1_5]
def m2B2_t2_3 : Array Opcode := m2B2_t1_6 ++ m2B2_t1_7
theorem m2B2_sz_t2_3 : m2B2_t2_3.size = 400 := by simp [m2B2_t2_3, m2B2_sz_t1_6, m2B2_sz_t1_7]
def m2B2_t2_4 : Array Opcode := m2B2_t1_8 ++ m2B2_t1_9
theorem m2B2_sz_t2_4 : m2B2_t2_4.size = 400 := by simp [m2B2_t2_4, m2B2_sz_t1_8, m2B2_sz_t1_9]
def m2B2_t2_5 : Array Opcode := m2B2_t1_10 ++ m2B2_t1_11
theorem m2B2_sz_t2_5 : m2B2_t2_5.size = 400 := by simp [m2B2_t2_5, m2B2_sz_t1_10, m2B2_sz_t1_11]
def m2B2_t2_6 : Array Opcode := m2B2_t1_12 ++ m2B2_t1_13
theorem m2B2_sz_t2_6 : m2B2_t2_6.size = 400 := by simp [m2B2_t2_6, m2B2_sz_t1_12, m2B2_sz_t1_13]
def m2B2_t2_7 : Array Opcode := m2B2_t1_14 ++ m2B2_t1_15
theorem m2B2_sz_t2_7 : m2B2_t2_7.size = 400 := by simp [m2B2_t2_7, m2B2_sz_t1_14, m2B2_sz_t1_15]
def m2B2_t2_8 : Array Opcode := m2B2_t1_16 ++ m2B2_t1_17
theorem m2B2_sz_t2_8 : m2B2_t2_8.size = 400 := by simp [m2B2_t2_8, m2B2_sz_t1_16, m2B2_sz_t1_17]
def m2B2_t2_9 : Array Opcode := m2B2_t1_18 ++ m2B2_t0_38
theorem m2B2_sz_t2_9 : m2B2_t2_9.size = 279 := by simp [m2B2_t2_9, m2B2_sz_t1_18, m2B2_sz_t0_38]
def m2B2_t3_0 : Array Opcode := m2B2_t2_0 ++ m2B2_t2_1
theorem m2B2_sz_t3_0 : m2B2_t3_0.size = 800 := by simp [m2B2_t3_0, m2B2_sz_t2_0, m2B2_sz_t2_1]
def m2B2_t3_1 : Array Opcode := m2B2_t2_2 ++ m2B2_t2_3
theorem m2B2_sz_t3_1 : m2B2_t3_1.size = 800 := by simp [m2B2_t3_1, m2B2_sz_t2_2, m2B2_sz_t2_3]
def m2B2_t3_2 : Array Opcode := m2B2_t2_4 ++ m2B2_t2_5
theorem m2B2_sz_t3_2 : m2B2_t3_2.size = 800 := by simp [m2B2_t3_2, m2B2_sz_t2_4, m2B2_sz_t2_5]
def m2B2_t3_3 : Array Opcode := m2B2_t2_6 ++ m2B2_t2_7
theorem m2B2_sz_t3_3 : m2B2_t3_3.size = 800 := by simp [m2B2_t3_3, m2B2_sz_t2_6, m2B2_sz_t2_7]
def m2B2_t3_4 : Array Opcode := m2B2_t2_8 ++ m2B2_t2_9
theorem m2B2_sz_t3_4 : m2B2_t3_4.size = 679 := by simp [m2B2_t3_4, m2B2_sz_t2_8, m2B2_sz_t2_9]
def m2B2_t4_0 : Array Opcode := m2B2_t3_0 ++ m2B2_t3_1
theorem m2B2_sz_t4_0 : m2B2_t4_0.size = 1600 := by simp [m2B2_t4_0, m2B2_sz_t3_0, m2B2_sz_t3_1]
def m2B2_t4_1 : Array Opcode := m2B2_t3_2 ++ m2B2_t3_3
theorem m2B2_sz_t4_1 : m2B2_t4_1.size = 1600 := by simp [m2B2_t4_1, m2B2_sz_t3_2, m2B2_sz_t3_3]
def m2B2_t5_0 : Array Opcode := m2B2_t4_0 ++ m2B2_t4_1
theorem m2B2_sz_t5_0 : m2B2_t5_0.size = 3200 := by simp [m2B2_t5_0, m2B2_sz_t4_0, m2B2_sz_t4_1]
def whirM2Blake3_blob2_ops : Array Opcode := m2B2_t5_0 ++ m2B2_t3_4
theorem whirM2Blake3_blob2_ops_size : whirM2Blake3_blob2_ops.size = 3879 := by simp [whirM2Blake3_blob2_ops, m2B2_sz_t5_0, m2B2_sz_t3_4]
private def m2B2Rem_0 : List UInt8 := []
private def m2B2Rem_1 : List UInt8 := [0x82, 0x51, 0x95, 0x93, 0x57, 0x79, 0x05, 0x63, 0x66, 0xb5, 0xa7, 0x00, 0x95, 0x93, 0x58, 0x79, 0x05, 0xcd, 0x42, 0xfa, 0x87, 0x00, 0x95, 0x93, 0x59, 0x79, 0x05, 0xa6, 0xff, 0x29, 0xab, 0x00, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95, 0x54]
private def m2B2Rem_2 : List UInt8 := [0x4b, 0x79, 0x02, 0xa8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x44, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x43, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x00, 0x79, 0x01, 0x43, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x42, 0x79, 0x01, 0x42, 0x79]
private def m2B2Rem_3 : List UInt8 := [0x48, 0x01, 0x24, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79]
private def m2B2Rem_4 : List UInt8 := [0x79, 0x5a, 0x95, 0x93, 0x58, 0x79, 0x5b, 0x95, 0x93, 0x59, 0x79, 0x58, 0x95, 0x93, 0x5a, 0x79, 0x59, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x53, 0x79, 0x5c, 0x95, 0x55, 0x79, 0x5d, 0x95, 0x93, 0x56, 0x79, 0x5e, 0x95, 0x93, 0x57, 0x79, 0x5f, 0x95, 0x93, 0x58, 0x79, 0x5f, 0x95, 0x93, 0x59, 0x79]
private def m2B2Rem_5 : List UInt8 := [0x95, 0x93, 0x01, 0x16, 0x79, 0x57, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5f, 0x95, 0x01, 0x11, 0x79, 0x59, 0x95, 0x93, 0x01, 0x12, 0x79, 0x56, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5c, 0x95]
private def m2B2Rem_6 : List UInt8 := [0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a]
private def m2B2Rem_7 : List UInt8 := [0x51, 0x93, 0x01, 0x4a, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x58, 0x01, 0x69, 0x79, 0x01, 0x41, 0x79, 0x58, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44]
private def m2B2StreamGrp_0 : List (List UInt8) := [m2B2_b0, m2B2_b1, m2B2_b2, m2B2_b3, m2B2_b4, m2B2_b5, m2B2_b6, m2B2_b7, m2B2_b8, m2B2_b9, m2B2_b10]
private def m2B2RawGrp_0 : List (List UInt8) := [[0x76, 0x82, 0x77, 0x01, 0x30, 0x9d, 0x00, 0xca, 0x02, 0x54, 0x1e, 0x7f, 0x77, 0x51, 0x7f, 0x7c, 0x01, 0x4d, 0x88, 0x52, 0x7f, 0x7c, 0x01, 0x00, 0x7e, 0x81, 0x78, 0x82, 0x77, 0x9d, 0x76, 0x02, 0x78, 0x02, 0x7f, 0x77, 0x02, 0x38, 0x01, 0x7f, 0x75, 0x00, 0xca, 0x02, 0xac, 0x07, 0x7f, 0x77, 0x02, 0x00, 0x03, 0x7f, 0x01, 0x60, 0x7f, 0x75, 0x00, 0xca, 0x51, 0x7f, 0x77, 0x01, 0x20, 0x7f], [0x75, 0x54, 0x79, 0x02, 0xe8, 0x04, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x55, 0x79, 0x02, 0x80, 0x00, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x56, 0x79, 0x02, 0x98, 0x00, 0x7f, 0x77, 0x01, 0x18, 0x7f, 0x75, 0x5a, 0xca, 0x53, 0x7f, 0x7c, 0x03, 0x4d, 0xb8, 0x01, 0x88, 0x02, 0xb8, 0x01, 0x7f, 0x75, 0x01, 0x20, 0x7f, 0x77, 0x01, 0x30, 0x7f, 0x75, 0x58, 0x79, 0x02, 0x00, 0x05, 0x7f, 0x77], [0x01, 0x18, 0x7f, 0x75, 0x58, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x5a, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x5b, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x5c, 0x79, 0x01, 0x60, 0x01, 0x24, 0x8a, 0x5d, 0x79, 0x01, 0x78, 0x01, 0x24, 0x8a, 0x5e, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x5f, 0x79, 0x02, 0xa8, 0x00, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x02], [0xc0, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xd8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x02, 0xf0, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x02, 0x08, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x02, 0x20, 0x01, 0x01, 0x24, 0x8a, 0x57, 0x79, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x01, 0x2f, 0x8a, 0x5e, 0x79, 0x01, 0x2f, 0x8a, 0x5e], [0x79, 0x01, 0x2f, 0x8a, 0x5d, 0x79, 0x01, 0x2f, 0x8a, 0x5d, 0x79, 0x01, 0x2f, 0x8a, 0x5a, 0x79, 0x01, 0x2f, 0x8a, 0x5a, 0x79, 0x01, 0x2f, 0x8a, 0x59, 0x79, 0x01, 0x2f, 0x8a, 0x59, 0x79, 0x01, 0x2f, 0x8a, 0x00, 0x79, 0x5b, 0x79, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x53, 0x79, 0x5e, 0x79, 0x01], [0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x60, 0x79, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x59, 0x79, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x52], [0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x54, 0x79, 0x01, 0x2d, 0x8a, 0x52, 0x79, 0x01, 0x2d, 0x8a, 0x60, 0x79, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x79, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x79, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x22, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x23, 0x79, 0x01, 0x39, 0x8a], [0x01, 0x17, 0x79, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x18, 0x79, 0x01, 0x23, 0x79, 0x01, 0x23, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x24, 0x79, 0x01, 0x24, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x24, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x23, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x27], [0x79, 0x01, 0x27, 0x79, 0x01, 0x27, 0x79, 0x01, 0x30, 0x8a, 0x00, 0x79, 0x01, 0x36, 0x79, 0x00, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x52, 0x79, 0x01, 0x37, 0x79, 0x54, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x53, 0x79, 0x01, 0x37, 0x79, 0x58, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x54, 0x79, 0x01, 0x37], [0x79, 0x5c, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x55, 0x79, 0x01, 0x37, 0x79, 0x60, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x56, 0x79, 0x01, 0x37, 0x79, 0x01, 0x14, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x57, 0x79, 0x01, 0x37, 0x79, 0x01, 0x18, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81], [0x95, 0x93, 0x58, 0x79, 0x01, 0x37, 0x79, 0x01, 0x1c, 0x7f, 0x77, 0x54, 0x7f, 0x75, 0x01, 0x00, 0x7e, 0x81, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x04, 0x35, 0x06, 0x84, 0x24, 0x95, 0x53, 0x79, 0x04, 0x22, 0xd8, 0xf3, 0x7e, 0x95, 0x93, 0x54, 0x79, 0x04, 0xa2, 0x22, 0x99, 0x70, 0x95, 0x93, 0x55, 0x79, 0x05, 0xa8, 0x40, 0x51, 0x94, 0x00, 0x95, 0x93, 0x56, 0x79, 0x04, 0x23, 0x16]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_0 : m2B2Rem_0 ++ m2B2StreamGrp_0.flatten = m2B2RawGrp_0.flatten ++ m2B2Rem_1 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_0 m2B2StreamGrp_0 [] (m2B2RawGrp_0 ++ [m2B2Rem_1]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_1 : List (List UInt8) := [m2B2_b11, m2B2_b12, m2B2_b13, m2B2_b14, m2B2_b15, m2B2_b16, m2B2_b17, m2B2_b18, m2B2_b19]
private def m2B2RawGrp_1 : List (List UInt8) := [[0x82, 0x51, 0x95, 0x93, 0x57, 0x79, 0x05, 0x63, 0x66, 0xb5, 0xa7, 0x00, 0x95, 0x93, 0x58, 0x79, 0x05, 0xcd, 0x42, 0xfa, 0x87, 0x00, 0x95, 0x93, 0x59, 0x79, 0x05, 0xa6, 0xff, 0x29, 0xab, 0x00, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95, 0x54, 0x79, 0x05, 0x85, 0xae, 0x67, 0xbb, 0x00, 0x95, 0x93, 0x55, 0x79, 0x04, 0x72, 0xf3, 0x6e, 0x3c, 0x95, 0x93], [0x56, 0x79, 0x05, 0x3a, 0xf5, 0x4f, 0xa5, 0x00, 0x95, 0x93, 0x57, 0x79, 0x04, 0x7f, 0x52, 0x0e, 0x51, 0x95, 0x93, 0x58, 0x79, 0x05, 0x8c, 0x68, 0x05, 0x9b, 0x00, 0x95, 0x93, 0x59, 0x79, 0x04, 0xab, 0xd9, 0x83, 0x1f, 0x95, 0x93, 0x5a, 0x79, 0x04, 0x19, 0xcd, 0xe0, 0x5b, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x04, 0x67, 0xe6, 0x09, 0x6a, 0x95], [0x55, 0x79, 0x05, 0x85, 0xae, 0x67, 0xbb, 0x00, 0x95, 0x93, 0x56, 0x79, 0x04, 0x72, 0xf3, 0x6e, 0x3c, 0x95, 0x93, 0x57, 0x79, 0x05, 0x3a, 0xf5, 0x4f, 0xa5, 0x00, 0x95, 0x93, 0x5a, 0x79, 0x01, 0x40, 0x95, 0x93, 0x5b, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2f, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2e, 0x79, 0x5b, 0x79, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x5c, 0x79], [0x01, 0x2f, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x3c, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x28, 0x8a, 0x01, 0x3d, 0x79, 0x02, 0x80, 0x01, 0x01, 0x28, 0x8a, 0x01, 0x3e, 0x79, 0x02, 0x40, 0x02, 0x01, 0x28, 0x8a, 0x01, 0x3f, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24], [0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x40, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a], [0x8a, 0x01, 0x40, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02], [0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x41, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x41, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24], [0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x42, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a], [0x8a, 0x01, 0x42, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x43, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x53, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x43, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44], [0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x54, 0x8d, 0x01, 0x44, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x51, 0x8d, 0x01, 0x44, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x54, 0x8d, 0x01, 0x45, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x93, 0x01, 0x2a, 0x8a], [0x01, 0x19, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x44, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x45, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x46, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x47, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x48, 0x79, 0x01, 0x60, 0x01, 0x24, 0x8a, 0x01, 0x49, 0x79, 0x01, 0x78, 0x01, 0x24, 0x8a, 0x01, 0x4a, 0x79, 0x02, 0x90, 0x00, 0x01, 0x24, 0x8a, 0x01]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_1 : m2B2Rem_1 ++ m2B2StreamGrp_1.flatten = m2B2RawGrp_1.flatten ++ m2B2Rem_2 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_1 m2B2StreamGrp_1 [] (m2B2RawGrp_1 ++ [m2B2Rem_2]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_2 : List (List UInt8) := [m2B2_b20, m2B2_b21, m2B2_b22, m2B2_b23, m2B2_b24, m2B2_b25, m2B2_b26, m2B2_b27, m2B2_b28, m2B2_b29]
private def m2B2RawGrp_2 : List (List UInt8) := [[0x4b, 0x79, 0x02, 0xa8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x44, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x43, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x00, 0x79, 0x01, 0x43, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x42, 0x79, 0x01, 0x42, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x41, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x40, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x43, 0x79], [0x01, 0x48, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x49, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x43, 0x79, 0x01, 0x48, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x44, 0x79, 0x01, 0x49, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x51, 0x8d, 0x93, 0x01, 0x42, 0x79, 0x01, 0x47, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x43, 0x79], [0x01, 0x48, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x52, 0x8d, 0x93, 0x01, 0x41, 0x79, 0x01, 0x46, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x42, 0x79, 0x01, 0x47, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x31, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x32, 0x79, 0x01, 0x2a, 0x79], [0x01, 0x39, 0x8a, 0x01, 0x33, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x35, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x36, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x54, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00], [0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x00, 0x01, 0x35, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x22, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x77, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x13, 0x79, 0x01], [0x23, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x01, 0x11, 0x79, 0x5b, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x34, 0x79, 0x01, 0x5a, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x5c, 0x79, 0x01, 0x2d], [0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x39, 0x8a, 0x5f, 0x79, 0x01, 0x16, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x37, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x5f, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x38], [0x79, 0x01, 0x2b, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x33, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x5f, 0x79, 0x01, 0x13, 0x79, 0x01, 0x15, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01], [0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x33, 0x79, 0x01, 0x2d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x13, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2b, 0x79, 0x01, 0x3b, 0x79, 0x01, 0x1d], [0x79, 0x01, 0x22, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x20, 0x79, 0x01, 0x3b, 0x79, 0x55, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x3b, 0x79, 0x56, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x11, 0x79, 0x01, 0x18, 0x79, 0x58, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39], [0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x5e, 0x79, 0x01, 0x17, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x3a, 0x79, 0x01, 0x31, 0x79, 0x01, 0x2e, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x01, 0x15, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x01]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_2 : m2B2Rem_2 ++ m2B2StreamGrp_2.flatten = m2B2RawGrp_2.flatten ++ m2B2Rem_3 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_2 m2B2StreamGrp_2 [] (m2B2RawGrp_2 ++ [m2B2Rem_3]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_3 : List (List UInt8) := [m2B2_b30, m2B2_b31, m2B2_b32, m2B2_b33, m2B2_b34, m2B2_b35, m2B2_b36, m2B2_b37, m2B2_b38, m2B2_b39, m2B2_b40]
private def m2B2RawGrp_3 : List (List UInt8) := [[0x48, 0x01, 0x24, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93], [0x51, 0x79, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x01, 0x59, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a], [0x01, 0x1d, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x55, 0x79, 0x01, 0x59, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x16, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a], [0x56, 0x79, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x1b, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x01, 0x30, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x01, 0x15, 0x79, 0x01], [0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x56, 0x79, 0x01, 0x59, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x14, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x15, 0x79, 0x01], [0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x16, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x57, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x15, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x13, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39], [0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x57, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x11, 0x79, 0x01, 0x20, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x11, 0x79, 0x01, 0x20, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x16], [0x79, 0x01, 0x16, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x3a, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x59, 0x79, 0x01, 0x48, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x52, 0x79, 0x01, 0x12, 0x79, 0x76, 0x51], [0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x5f, 0x79, 0x76, 0x51, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x57, 0x79, 0x60, 0x79, 0x76, 0x51, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x60, 0x79, 0x76, 0x51, 0x01], [0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x11, 0x79, 0x52, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x33, 0x8a, 0x6b, 0x01, 0x4e, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x4e, 0x79, 0x01, 0x30, 0x8a, 0x51, 0x79, 0x53, 0x79, 0x52, 0x95, 0x93, 0x54, 0x79, 0x53, 0x95, 0x93, 0x56, 0x79, 0x93, 0x57, 0x79, 0x52, 0x95, 0x93, 0x58, 0x79, 0x53, 0x95, 0x93, 0x01], [0x2a, 0x8a, 0x51, 0x79, 0x54, 0x95, 0x53, 0x79, 0x55, 0x95, 0x93, 0x54, 0x79, 0x56, 0x95, 0x93, 0x55, 0x79, 0x57, 0x95, 0x93, 0x56, 0x79, 0x55, 0x95, 0x93, 0x57, 0x79, 0x56, 0x95, 0x93, 0x58, 0x79, 0x57, 0x95, 0x93, 0x59, 0x79, 0x54, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x58, 0x95, 0x54, 0x79, 0x59, 0x95, 0x93, 0x55, 0x79, 0x5a, 0x95, 0x93, 0x56, 0x79, 0x5b, 0x95, 0x93, 0x57]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_3 : m2B2Rem_3 ++ m2B2StreamGrp_3.flatten = m2B2RawGrp_3.flatten ++ m2B2Rem_4 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_3 m2B2StreamGrp_3 [] (m2B2RawGrp_3 ++ [m2B2Rem_4]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_4 : List (List UInt8) := [m2B2_b41, m2B2_b42, m2B2_b43, m2B2_b44, m2B2_b45, m2B2_b46, m2B2_b47, m2B2_b48, m2B2_b49, m2B2_b50, m2B2_b51, m2B2_b52]
private def m2B2RawGrp_4 : List (List UInt8) := [[0x79, 0x5a, 0x95, 0x93, 0x58, 0x79, 0x5b, 0x95, 0x93, 0x59, 0x79, 0x58, 0x95, 0x93, 0x5a, 0x79, 0x59, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x53, 0x79, 0x5c, 0x95, 0x55, 0x79, 0x5d, 0x95, 0x93, 0x56, 0x79, 0x5e, 0x95, 0x93, 0x57, 0x79, 0x5f, 0x95, 0x93, 0x58, 0x79, 0x5f, 0x95, 0x93, 0x59, 0x79, 0x5c, 0x95, 0x93, 0x5a, 0x79, 0x5d, 0x95, 0x93, 0x5b, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x2a, 0x8a], [0x01, 0x57, 0x79, 0x01, 0x57, 0x79, 0x01, 0x57, 0x79, 0x01, 0x30, 0x8a, 0x5d, 0x79, 0x52, 0x95, 0x5f, 0x79, 0x54, 0x95, 0x93, 0x60, 0x79, 0x56, 0x95, 0x93, 0x01, 0x11, 0x79, 0x58, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x5d, 0x79, 0x52, 0x95, 0x5f, 0x79], [0x53, 0x95, 0x93, 0x60, 0x79, 0x57, 0x95, 0x93, 0x01, 0x11, 0x79, 0x54, 0x95, 0x93, 0x01, 0x12, 0x79, 0x93, 0x01, 0x13, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x14, 0x79, 0x59, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x53, 0x95, 0x5f, 0x79, 0x5a, 0x95, 0x93, 0x60, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x11, 0x79, 0x57, 0x95], [0x93, 0x01, 0x12, 0x79, 0x56, 0x95, 0x93, 0x01, 0x13, 0x79, 0x59, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x15, 0x79, 0x58, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x5a, 0x95, 0x5f, 0x79, 0x5c, 0x95, 0x93, 0x60, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x12, 0x79, 0x54, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5b], [0x95, 0x93, 0x01, 0x14, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x93, 0x01, 0x2a, 0x8a, 0x55, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x5c, 0x95, 0x5f, 0x79, 0x59, 0x95, 0x93, 0x60, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x12, 0x79, 0x57, 0x95, 0x93, 0x01, 0x13, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x56, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x56, 0x79], [0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x59, 0x95, 0x5f, 0x79, 0x5b, 0x95, 0x93, 0x60, 0x79, 0x58, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x14, 0x79, 0x52, 0x95, 0x93, 0x01, 0x15, 0x79, 0x54, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5d, 0x79, 0x5b, 0x95, 0x5f, 0x79, 0x55, 0x95, 0x93, 0x60, 0x79, 0x93, 0x01], [0x11, 0x79, 0x58, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x13, 0x79, 0x52, 0x95, 0x93, 0x01, 0x14, 0x79, 0x53, 0x95, 0x93, 0x01, 0x15, 0x79, 0x57, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x5d, 0x79, 0x5f, 0x79, 0x53, 0x95, 0x93, 0x60, 0x79, 0x55, 0x95, 0x93, 0x01, 0x11, 0x79, 0x57, 0x95, 0x93, 0x01, 0x12, 0x79, 0x59, 0x95], [0x93, 0x01, 0x13, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x5e, 0x79, 0x56, 0x95, 0x60, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x14, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x16, 0x79, 0x58], [0x95, 0x93, 0x01, 0x2a, 0x8a, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x54, 0x95, 0x60, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x11, 0x79, 0x52, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5e, 0x95, 0x93, 0x01, 0x13, 0x79, 0x55, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x16, 0x79, 0x93, 0x01, 0x2a, 0x8a, 0x55, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x57, 0x95, 0x60, 0x79, 0x59], [0x95, 0x93, 0x01, 0x11, 0x79, 0x53, 0x95, 0x93, 0x01, 0x12, 0x79, 0x5f, 0x95, 0x93, 0x01, 0x14, 0x79, 0x52, 0x95, 0x93, 0x01, 0x15, 0x79, 0x58, 0x95, 0x93, 0x01, 0x16, 0x79, 0x56, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x56, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5d, 0x95, 0x60, 0x79, 0x5b, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x12, 0x79, 0x58, 0x95, 0x93, 0x01, 0x13], [0x79, 0x52, 0x95, 0x93, 0x01, 0x14, 0x79, 0x53, 0x95, 0x93, 0x01, 0x15, 0x79, 0x93, 0x01, 0x16, 0x79, 0x54, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5e, 0x95, 0x60, 0x79, 0x55, 0x95, 0x93, 0x01, 0x11, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x12, 0x79, 0x93, 0x01, 0x13, 0x79, 0x53, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x15, 0x79, 0x56]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_4 : m2B2Rem_4 ++ m2B2StreamGrp_4.flatten = m2B2RawGrp_4.flatten ++ m2B2Rem_5 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_4 m2B2StreamGrp_4 [] (m2B2RawGrp_4 ++ [m2B2Rem_5]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_5 : List (List UInt8) := [m2B2_b53, m2B2_b54, m2B2_b55, m2B2_b56, m2B2_b57, m2B2_b58, m2B2_b59, m2B2_b60, m2B2_b61]
private def m2B2RawGrp_5 : List (List UInt8) := [[0x95, 0x93, 0x01, 0x16, 0x79, 0x57, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x5e, 0x79, 0x5f, 0x95, 0x01, 0x11, 0x79, 0x59, 0x95, 0x93, 0x01, 0x12, 0x79, 0x56, 0x95, 0x93, 0x01, 0x13, 0x79, 0x5a, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5c, 0x95, 0x93, 0x01, 0x15, 0x79, 0x54, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x59, 0x79, 0x01, 0x39], [0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x6a, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x01, 0x6a, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00], [0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x00, 0x79, 0x76, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x52, 0x79, 0x01, 0x39, 0x8a, 0x00, 0x79, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x63, 0x79, 0x01, 0x63, 0x79, 0x51, 0x8d, 0x93, 0x01, 0x62, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x61, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x60, 0x79, 0x54], [0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x67, 0x79, 0x51, 0x8d, 0x01, 0x67, 0x79, 0x52, 0x8d, 0x93, 0x01, 0x66, 0x79, 0x53, 0x8d, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x69, 0x79, 0x51, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x57, 0x79, 0x01, 0x61, 0x79, 0x01, 0x4b, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x65, 0x79, 0x01, 0x67, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x68, 0x79, 0x01, 0x39, 0x8a, 0x01], [0x49, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x01, 0x66, 0x79, 0x01, 0x66, 0x79, 0x01, 0x5d, 0x79, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x53, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x51, 0x01, 0x72, 0x79, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x66, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x67, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x68, 0x79, 0x01, 0x2f, 0x8a, 0x01, 0x39], [0x8a, 0x51, 0x01, 0x67, 0x79, 0x51, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x68, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2e, 0x79, 0x01, 0x39, 0x8a, 0x53, 0x79, 0x51, 0x79, 0x01, 0x2e, 0x8a, 0x54, 0x79, 0x55, 0x79, 0x56, 0x79, 0x5f, 0x79, 0x56, 0x79, 0x93, 0x01, 0x7f, 0x79, 0x02, 0xc0, 0x00, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39], [0x8a, 0x93, 0x01, 0x7f, 0x79, 0x02, 0x80, 0x01, 0x01, 0x24, 0x8a, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x7f, 0x79, 0x02, 0x40, 0x02, 0x01, 0x24, 0x8a, 0x5e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x60, 0x79, 0x51, 0x93, 0x02, 0x80, 0x00, 0x79, 0x02, 0xd8, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x80, 0x00, 0x79, 0x02, 0x98, 0x01, 0x01], [0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x80, 0x00, 0x79, 0x02, 0x58, 0x02, 0x01, 0x24, 0x8a, 0x5f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x11, 0x79, 0x51, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xf0, 0x00, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xb0, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39], [0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0x70, 0x02, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x12, 0x79, 0x51, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0x08, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0xc8, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79], [0x02, 0x88, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x55, 0x79, 0x56, 0x79, 0x57, 0x79, 0x58, 0x79, 0x01, 0x11, 0x79, 0x51, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0x20, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xe0, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39], [0x8a, 0x93, 0x02, 0x81, 0x00, 0x79, 0x02, 0xa0, 0x02, 0x01, 0x24, 0x8a, 0x60, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x12, 0x79, 0x51, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0x38, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79, 0x02, 0xf8, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x82, 0x00, 0x79]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_5 : m2B2Rem_5 ++ m2B2StreamGrp_5.flatten = m2B2RawGrp_5.flatten ++ m2B2Rem_6 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_5 m2B2StreamGrp_5 [] (m2B2RawGrp_5 ++ [m2B2Rem_6]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_6 : List (List UInt8) := [m2B2_b62, m2B2_b63, m2B2_b64, m2B2_b65, m2B2_b66, m2B2_b67, m2B2_b68, m2B2_b69, m2B2_b70, m2B2_b71]
private def m2B2RawGrp_6 : List (List UInt8) := [[0x02, 0xb8, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x13, 0x79, 0x51, 0x93, 0x02, 0x83, 0x00, 0x79, 0x02, 0x50, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x83, 0x00, 0x79, 0x02, 0x10, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x83, 0x00, 0x79, 0x02, 0xd0, 0x02, 0x01, 0x24], [0x8a, 0x01, 0x12, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x14, 0x79, 0x51, 0x93, 0x02, 0x84, 0x00, 0x79, 0x02, 0x68, 0x01, 0x01, 0x24, 0x8a, 0x01, 0x15, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x84, 0x00, 0x79, 0x02, 0x28, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x02, 0x84, 0x00, 0x79, 0x02, 0xe8, 0x02, 0x01, 0x24, 0x8a, 0x01, 0x13, 0x79, 0x01], [0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x01, 0x69, 0x79, 0x01, 0x73, 0x79, 0x01, 0x39, 0x8a, 0x5a, 0x79, 0x01, 0x6a, 0x79, 0x01, 0x79, 0x79, 0x01, 0x76, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x51, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x2d, 0x8a, 0x00, 0x79, 0x01, 0x2b, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x60, 0x79, 0x01], [0x54, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x6c, 0x79, 0x01, 0x20, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x6e, 0x79, 0x01, 0x37, 0x79, 0x01, 0x79, 0x79, 0x53, 0x8d, 0x01, 0x2a, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x51, 0x79, 0x52, 0x79, 0x54, 0x79, 0x01, 0x33, 0x79, 0x01, 0x66, 0x79, 0x01, 0x5b, 0x79, 0x01, 0x5a, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a], [0x01, 0x2d, 0x8a, 0x01, 0x18, 0x79, 0x52, 0x93, 0x01, 0x14, 0x79, 0x01, 0x67, 0x79, 0x5b, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x58, 0x79, 0x01, 0x18, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x72, 0x79, 0x01, 0x28, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x74, 0x79, 0x01, 0x3d, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x17, 0x79, 0x01, 0x39], [0x8a, 0x93, 0x01, 0x43, 0x79, 0x01, 0x16, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x19, 0x79, 0x52, 0x93, 0x01, 0x15, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x59, 0x79, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x73, 0x79, 0x01, 0x28, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x75, 0x79, 0x01, 0x3e, 0x79, 0x58, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a], [0x01, 0x18, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x3d, 0x79, 0x01, 0x17, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1a, 0x79, 0x52, 0x93, 0x01, 0x16, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x14, 0x79, 0x02, 0x83, 0x00, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x26, 0x79, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x42], [0x79, 0x01, 0x18, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1b, 0x79, 0x52, 0x93, 0x01, 0x17, 0x79, 0x01, 0x6b, 0x79, 0x5e, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1c, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x16, 0x79, 0x01, 0x76, 0x79, 0x02, 0x81, 0x00, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x77, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x1b, 0x79, 0x01, 0x39], [0x8a, 0x93, 0x58, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44, 0x79, 0x01, 0x19, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x01, 0x11, 0x79, 0x01, 0x71, 0x79, 0x01, 0x6d, 0x79, 0x01, 0x39, 0x8a, 0x51, 0x01, 0x67, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x60, 0x79, 0x01, 0x5a, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x66, 0x79], [0x01, 0x66, 0x79, 0x01, 0x2e, 0x8a, 0x01, 0x59, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x57, 0x95, 0x01, 0x2a, 0x8a, 0x00, 0x01, 0x32, 0x79, 0x01, 0x6a, 0x79, 0x01, 0x5c, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x32, 0x79, 0x01, 0x64, 0x79, 0x01, 0x3e, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2d, 0x8a, 0x01, 0x38, 0x79, 0x53, 0x79, 0x01, 0x2d, 0x8a, 0x00, 0x54], [0x79, 0x01, 0x2d, 0x8a, 0x01, 0x1c, 0x79, 0x52, 0x93, 0x01, 0x18, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x76, 0x79, 0x01, 0x17, 0x79, 0x51, 0x01, 0x2e, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x1c, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x59, 0x79, 0x01, 0x1b, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x4e, 0x79, 0x01, 0x1a, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1d, 0x79]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_6 : m2B2Rem_6 ++ m2B2StreamGrp_6.flatten = m2B2RawGrp_6.flatten ++ m2B2Rem_7 := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_6 m2B2StreamGrp_6 [] (m2B2RawGrp_6 ++ [m2B2Rem_7]) (by decide)
  simpa [List.flatten_append] using h
private def m2B2StreamGrp_7 : List (List UInt8) := [m2B2_b72, m2B2_b73, m2B2_b74, m2B2_b75, m2B2_b76, m2B2_b77]
private def m2B2RawGrp_7 : List (List UInt8) := [[0x51, 0x93, 0x01, 0x4a, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x58, 0x01, 0x69, 0x79, 0x01, 0x41, 0x79, 0x58, 0x01, 0x2d, 0x8a, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1d, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1e, 0x79, 0x53, 0x93, 0x58, 0x79, 0x01, 0x1f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01], [0x76, 0x79, 0x01, 0x22, 0x79, 0x01, 0x39, 0x8a, 0x02, 0x86, 0x00, 0x79, 0x01, 0x22, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x7a, 0x79, 0x01, 0x43, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x2e, 0x8a, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x45, 0x79, 0x01, 0x1d, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x1f, 0x79, 0x53, 0x93, 0x59, 0x79, 0x01, 0x20, 0x79, 0x01], [0x39, 0x8a, 0x93, 0x01, 0x42, 0x79, 0x58, 0x01, 0x2e, 0x8a, 0x01, 0x1f, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x44, 0x79, 0x01, 0x1e, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x2c, 0x8a, 0x02, 0x82, 0x00, 0x79, 0x58, 0x7f, 0x58, 0x7f, 0x01, 0x00, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x7c, 0x09, 0x00, 0x00, 0x00, 0x00], [0x00, 0x00, 0x00, 0x00, 0x00, 0x7e, 0x7c, 0x7e, 0x81, 0x02, 0x84, 0x00, 0x79, 0x00, 0x01, 0x24, 0x8a, 0x02, 0x85, 0x00, 0x79, 0x01, 0x18, 0x01, 0x24, 0x8a, 0x51, 0x79, 0x01, 0x2f, 0x8a, 0x51, 0x79, 0x01, 0x2f, 0x8a, 0x51, 0x79, 0x51, 0x79, 0x01, 0x39, 0x8a, 0x01, 0x14, 0x79, 0x01, 0x14, 0x79, 0x57, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x54, 0x79, 0x52, 0x79, 0x01, 0x39], [0x8a, 0x01, 0x13, 0x79, 0x01, 0x13, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x93, 0x52, 0x79, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x5c, 0x79, 0x5c, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x93, 0x54, 0x79, 0x54, 0x79, 0x01, 0x39, 0x8a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x39, 0x8a, 0x93, 0x01, 0x2a, 0x8a, 0x01, 0x33], [0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d], [0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x7c, 0x7e, 0x77, 0x88, 0x51]]
set_option maxRecDepth 40000 in
private theorem m2B2Grp_match_7 : m2B2Rem_7 ++ m2B2StreamGrp_7.flatten = m2B2RawGrp_7.flatten := by
  have h := p3EqChunkStreams_sound 1200 m2B2Rem_7 m2B2StreamGrp_7 [] m2B2RawGrp_7 (by decide)
  simpa using h
private theorem m2B2AllStreams_match : (m2B2StreamGrp_0 ++ m2B2StreamGrp_1 ++ m2B2StreamGrp_2 ++ m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7).flatten = (m2B2RawGrp_0 ++ m2B2RawGrp_1 ++ m2B2RawGrp_2 ++ m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7).flatten := by
  have h0 : m2B2Rem_0 ++ (m2B2StreamGrp_0 ++ m2B2StreamGrp_1 ++ m2B2StreamGrp_2 ++ m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7).flatten = (m2B2RawGrp_0 ++ m2B2RawGrp_1 ++ m2B2RawGrp_2 ++ m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7).flatten := by
    have h_6 := p3_stream_step_eq m2B2Rem_6 m2B2Rem_7 m2B2StreamGrp_6 (m2B2StreamGrp_7) m2B2RawGrp_6 (m2B2RawGrp_7) m2B2Grp_match_6 m2B2Grp_match_7
    have h_5 := p3_stream_step_eq m2B2Rem_5 m2B2Rem_6 m2B2StreamGrp_5 (m2B2StreamGrp_6 ++ m2B2StreamGrp_7) m2B2RawGrp_5 (m2B2RawGrp_6 ++ m2B2RawGrp_7) m2B2Grp_match_5 h_6
    have h_4 := p3_stream_step_eq m2B2Rem_4 m2B2Rem_5 m2B2StreamGrp_4 (m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7) m2B2RawGrp_4 (m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7) m2B2Grp_match_4 h_5
    have h_3 := p3_stream_step_eq m2B2Rem_3 m2B2Rem_4 m2B2StreamGrp_3 (m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7) m2B2RawGrp_3 (m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7) m2B2Grp_match_3 h_4
    have h_2 := p3_stream_step_eq m2B2Rem_2 m2B2Rem_3 m2B2StreamGrp_2 (m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7) m2B2RawGrp_2 (m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7) m2B2Grp_match_2 h_3
    have h_1 := p3_stream_step_eq m2B2Rem_1 m2B2Rem_2 m2B2StreamGrp_1 (m2B2StreamGrp_2 ++ m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7) m2B2RawGrp_1 (m2B2RawGrp_2 ++ m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7) m2B2Grp_match_1 h_2
    have h_0 := p3_stream_step_eq m2B2Rem_0 m2B2Rem_1 m2B2StreamGrp_0 (m2B2StreamGrp_1 ++ m2B2StreamGrp_2 ++ m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7) m2B2RawGrp_0 (m2B2RawGrp_1 ++ m2B2RawGrp_2 ++ m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7) m2B2Grp_match_0 h_1
    simpa only [List.append_assoc] using h_0
  simpa [m2B2Rem_0] using h0
set_option maxRecDepth 20000 in
private theorem m2B2Raw_eq_concat : (m2Blob2First83 ++ [m2Blob2Last17]).map Array.toList = m2B2RawGrp_0 ++ m2B2RawGrp_1 ++ m2B2RawGrp_2 ++ m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7 := rfl
private theorem m2B2RawGrps_eq_blob2 : (m2B2RawGrp_0 ++ m2B2RawGrp_1 ++ m2B2RawGrp_2 ++ m2B2RawGrp_3 ++ m2B2RawGrp_4 ++ m2B2RawGrp_5 ++ m2B2RawGrp_6 ++ m2B2RawGrp_7).flatten = whirM2Blake3_blob2.data.toList := by
  change _ = (flattenChunks (m2Blob2First83 ++ [m2Blob2Last17])).toList; rw [p3_flattenChunks_toList, m2B2Raw_eq_concat]
private theorem m2B2_toList_eq : whirM2Blake3_blob2_ops.toList = (m2B2_c0.toList ++ m2B2_c1.toList ++ m2B2_c2.toList ++ m2B2_c3.toList ++ m2B2_c4.toList ++ m2B2_c5.toList ++ m2B2_c6.toList ++ m2B2_c7.toList ++ m2B2_c8.toList ++ m2B2_c9.toList ++ m2B2_c10.toList ++ m2B2_c11.toList ++ m2B2_c12.toList ++ m2B2_c13.toList ++ m2B2_c14.toList ++ m2B2_c15.toList ++ m2B2_c16.toList ++ m2B2_c17.toList ++ m2B2_c18.toList ++ m2B2_c19.toList ++ m2B2_c20.toList ++ m2B2_c21.toList ++ m2B2_c22.toList ++ m2B2_c23.toList ++ m2B2_c24.toList ++ m2B2_c25.toList ++ m2B2_c26.toList ++ m2B2_c27.toList ++ m2B2_c28.toList ++ m2B2_c29.toList ++ m2B2_c30.toList ++ m2B2_c31.toList ++ m2B2_c32.toList ++ m2B2_c33.toList ++ m2B2_c34.toList ++ m2B2_c35.toList ++ m2B2_c36.toList ++ m2B2_c37.toList ++ m2B2_c38.toList ++ m2B2_c39.toList ++ m2B2_c40.toList ++ m2B2_c41.toList ++ m2B2_c42.toList ++ m2B2_c43.toList ++ m2B2_c44.toList ++ m2B2_c45.toList ++ m2B2_c46.toList ++ m2B2_c47.toList ++ m2B2_c48.toList ++ m2B2_c49.toList ++ m2B2_c50.toList ++ m2B2_c51.toList ++ m2B2_c52.toList ++ m2B2_c53.toList ++ m2B2_c54.toList ++ m2B2_c55.toList ++ m2B2_c56.toList ++ m2B2_c57.toList ++ m2B2_c58.toList ++ m2B2_c59.toList ++ m2B2_c60.toList ++ m2B2_c61.toList ++ m2B2_c62.toList ++ m2B2_c63.toList ++ m2B2_c64.toList ++ m2B2_c65.toList ++ m2B2_c66.toList ++ m2B2_c67.toList ++ m2B2_c68.toList ++ m2B2_c69.toList ++ m2B2_c70.toList ++ m2B2_c71.toList ++ m2B2_c72.toList ++ m2B2_c73.toList ++ m2B2_c74.toList ++ m2B2_c75.toList ++ m2B2_c76.toList ++ m2B2_c77.toList) := by
  simp only [whirM2Blake3_blob2_ops, m2B2_t5_0, m2B2_t4_1, m2B2_t4_0, m2B2_t3_4, m2B2_t3_3, m2B2_t3_2, m2B2_t3_1, m2B2_t3_0, m2B2_t2_9, m2B2_t2_8, m2B2_t2_7, m2B2_t2_6, m2B2_t2_5, m2B2_t2_4, m2B2_t2_3, m2B2_t2_2, m2B2_t2_1, m2B2_t2_0, m2B2_t1_18, m2B2_t1_17, m2B2_t1_16, m2B2_t1_15, m2B2_t1_14, m2B2_t1_13, m2B2_t1_12, m2B2_t1_11, m2B2_t1_10, m2B2_t1_9, m2B2_t1_8, m2B2_t1_7, m2B2_t1_6, m2B2_t1_5, m2B2_t1_4, m2B2_t1_3, m2B2_t1_2, m2B2_t1_1, m2B2_t1_0, m2B2_t0_38, m2B2_t0_37, m2B2_t0_36, m2B2_t0_35, m2B2_t0_34, m2B2_t0_33, m2B2_t0_32, m2B2_t0_31, m2B2_t0_30, m2B2_t0_29, m2B2_t0_28, m2B2_t0_27, m2B2_t0_26, m2B2_t0_25, m2B2_t0_24, m2B2_t0_23, m2B2_t0_22, m2B2_t0_21, m2B2_t0_20, m2B2_t0_19, m2B2_t0_18, m2B2_t0_17, m2B2_t0_16, m2B2_t0_15, m2B2_t0_14, m2B2_t0_13, m2B2_t0_12, m2B2_t0_11, m2B2_t0_10, m2B2_t0_9, m2B2_t0_8, m2B2_t0_7, m2B2_t0_6, m2B2_t0_5, m2B2_t0_4, m2B2_t0_3, m2B2_t0_2, m2B2_t0_1, m2B2_t0_0, Array.toList_append, List.append_assoc]
private theorem m2B2_all_append {a b : List Opcode}
    (ha : a.all validOpEncoding = true) (hb : b.all validOpEncoding = true) :
    (a ++ b).all validOpEncoding = true := by
  rw [List.all_append, ha, hb]; rfl

private theorem m2B2_enc_append {a b : List Opcode} {ba bb : List UInt8}
    (ha : ba = (a.map (fun o => (encodeOpcode o).data.toList)).flatten)
    (hb : bb = (b.map (fun o => (encodeOpcode o).data.toList)).flatten) :
    ba ++ bb = ((a ++ b).map (fun o => (encodeOpcode o).data.toList)).flatten := by
  rw [List.map_append, List.flatten_append, ← ha, ← hb]

private theorem m2B2_val_all : whirM2Blake3_blob2_ops.toList.all validOpEncoding = true := by
  have hv0 : (m2B2_c0.toList ++ m2B2_c1.toList ++ m2B2_c2.toList ++ m2B2_c3.toList ++ m2B2_c4.toList ++ m2B2_c5.toList ++ m2B2_c6.toList ++ m2B2_c7.toList ++ m2B2_c8.toList ++ m2B2_c9.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c0, m2_toList_all_of_array_all m2B2_val_c1, m2_toList_all_of_array_all m2B2_val_c2, m2_toList_all_of_array_all m2B2_val_c3, m2_toList_all_of_array_all m2B2_val_c4, m2_toList_all_of_array_all m2B2_val_c5, m2_toList_all_of_array_all m2B2_val_c6, m2_toList_all_of_array_all m2B2_val_c7, m2_toList_all_of_array_all m2B2_val_c8, m2_toList_all_of_array_all m2B2_val_c9, Bool.and_self]
  have hv1 : (m2B2_c10.toList ++ m2B2_c11.toList ++ m2B2_c12.toList ++ m2B2_c13.toList ++ m2B2_c14.toList ++ m2B2_c15.toList ++ m2B2_c16.toList ++ m2B2_c17.toList ++ m2B2_c18.toList ++ m2B2_c19.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c10, m2_toList_all_of_array_all m2B2_val_c11, m2_toList_all_of_array_all m2B2_val_c12, m2_toList_all_of_array_all m2B2_val_c13, m2_toList_all_of_array_all m2B2_val_c14, m2_toList_all_of_array_all m2B2_val_c15, m2_toList_all_of_array_all m2B2_val_c16, m2_toList_all_of_array_all m2B2_val_c17, m2_toList_all_of_array_all m2B2_val_c18, m2_toList_all_of_array_all m2B2_val_c19, Bool.and_self]
  have hv2 : (m2B2_c20.toList ++ m2B2_c21.toList ++ m2B2_c22.toList ++ m2B2_c23.toList ++ m2B2_c24.toList ++ m2B2_c25.toList ++ m2B2_c26.toList ++ m2B2_c27.toList ++ m2B2_c28.toList ++ m2B2_c29.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c20, m2_toList_all_of_array_all m2B2_val_c21, m2_toList_all_of_array_all m2B2_val_c22, m2_toList_all_of_array_all m2B2_val_c23, m2_toList_all_of_array_all m2B2_val_c24, m2_toList_all_of_array_all m2B2_val_c25, m2_toList_all_of_array_all m2B2_val_c26, m2_toList_all_of_array_all m2B2_val_c27, m2_toList_all_of_array_all m2B2_val_c28, m2_toList_all_of_array_all m2B2_val_c29, Bool.and_self]
  have hv3 : (m2B2_c30.toList ++ m2B2_c31.toList ++ m2B2_c32.toList ++ m2B2_c33.toList ++ m2B2_c34.toList ++ m2B2_c35.toList ++ m2B2_c36.toList ++ m2B2_c37.toList ++ m2B2_c38.toList ++ m2B2_c39.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c30, m2_toList_all_of_array_all m2B2_val_c31, m2_toList_all_of_array_all m2B2_val_c32, m2_toList_all_of_array_all m2B2_val_c33, m2_toList_all_of_array_all m2B2_val_c34, m2_toList_all_of_array_all m2B2_val_c35, m2_toList_all_of_array_all m2B2_val_c36, m2_toList_all_of_array_all m2B2_val_c37, m2_toList_all_of_array_all m2B2_val_c38, m2_toList_all_of_array_all m2B2_val_c39, Bool.and_self]
  have hv4 : (m2B2_c40.toList ++ m2B2_c41.toList ++ m2B2_c42.toList ++ m2B2_c43.toList ++ m2B2_c44.toList ++ m2B2_c45.toList ++ m2B2_c46.toList ++ m2B2_c47.toList ++ m2B2_c48.toList ++ m2B2_c49.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c40, m2_toList_all_of_array_all m2B2_val_c41, m2_toList_all_of_array_all m2B2_val_c42, m2_toList_all_of_array_all m2B2_val_c43, m2_toList_all_of_array_all m2B2_val_c44, m2_toList_all_of_array_all m2B2_val_c45, m2_toList_all_of_array_all m2B2_val_c46, m2_toList_all_of_array_all m2B2_val_c47, m2_toList_all_of_array_all m2B2_val_c48, m2_toList_all_of_array_all m2B2_val_c49, Bool.and_self]
  have hv5 : (m2B2_c50.toList ++ m2B2_c51.toList ++ m2B2_c52.toList ++ m2B2_c53.toList ++ m2B2_c54.toList ++ m2B2_c55.toList ++ m2B2_c56.toList ++ m2B2_c57.toList ++ m2B2_c58.toList ++ m2B2_c59.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c50, m2_toList_all_of_array_all m2B2_val_c51, m2_toList_all_of_array_all m2B2_val_c52, m2_toList_all_of_array_all m2B2_val_c53, m2_toList_all_of_array_all m2B2_val_c54, m2_toList_all_of_array_all m2B2_val_c55, m2_toList_all_of_array_all m2B2_val_c56, m2_toList_all_of_array_all m2B2_val_c57, m2_toList_all_of_array_all m2B2_val_c58, m2_toList_all_of_array_all m2B2_val_c59, Bool.and_self]
  have hv6 : (m2B2_c60.toList ++ m2B2_c61.toList ++ m2B2_c62.toList ++ m2B2_c63.toList ++ m2B2_c64.toList ++ m2B2_c65.toList ++ m2B2_c66.toList ++ m2B2_c67.toList ++ m2B2_c68.toList ++ m2B2_c69.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c60, m2_toList_all_of_array_all m2B2_val_c61, m2_toList_all_of_array_all m2B2_val_c62, m2_toList_all_of_array_all m2B2_val_c63, m2_toList_all_of_array_all m2B2_val_c64, m2_toList_all_of_array_all m2B2_val_c65, m2_toList_all_of_array_all m2B2_val_c66, m2_toList_all_of_array_all m2B2_val_c67, m2_toList_all_of_array_all m2B2_val_c68, m2_toList_all_of_array_all m2B2_val_c69, Bool.and_self]
  have hv7 : (m2B2_c70.toList ++ m2B2_c71.toList ++ m2B2_c72.toList ++ m2B2_c73.toList ++ m2B2_c74.toList ++ m2B2_c75.toList ++ m2B2_c76.toList ++ m2B2_c77.toList).all validOpEncoding = true := by
    simp only [List.all_append, m2_toList_all_of_array_all m2B2_val_c70, m2_toList_all_of_array_all m2B2_val_c71, m2_toList_all_of_array_all m2B2_val_c72, m2_toList_all_of_array_all m2B2_val_c73, m2_toList_all_of_array_all m2B2_val_c74, m2_toList_all_of_array_all m2B2_val_c75, m2_toList_all_of_array_all m2B2_val_c76, m2_toList_all_of_array_all m2B2_val_c77, Bool.and_self]
  rw [m2B2_toList_eq]
  have hall := m2B2_all_append (m2B2_all_append (m2B2_all_append (m2B2_all_append (m2B2_all_append (m2B2_all_append (m2B2_all_append hv0 hv1) hv2) hv3) hv4) hv5) hv6) hv7
  simpa only [List.append_assoc] using hall

private theorem m2B2_enc_all :
    (m2B2StreamGrp_0 ++ m2B2StreamGrp_1 ++ m2B2StreamGrp_2 ++ m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7).flatten =
    (whirM2Blake3_blob2_ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
  have h0 : (m2B2_b0 ++ m2B2_b1 ++ m2B2_b2 ++ m2B2_b3 ++ m2B2_b4 ++ m2B2_b5 ++ m2B2_b6 ++ m2B2_b7 ++ m2B2_b8 ++ m2B2_b9) =
      ((m2B2_c0.toList ++ m2B2_c1.toList ++ m2B2_c2.toList ++ m2B2_c3.toList ++ m2B2_c4.toList ++ m2B2_c5.toList ++ m2B2_c6.toList ++ m2B2_c7.toList ++ m2B2_c8.toList ++ m2B2_c9.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c0, m2B2_enc_c1, m2B2_enc_c2, m2B2_enc_c3, m2B2_enc_c4, m2B2_enc_c5, m2B2_enc_c6, m2B2_enc_c7, m2B2_enc_c8, m2B2_enc_c9]
  have h1 : (m2B2_b10 ++ m2B2_b11 ++ m2B2_b12 ++ m2B2_b13 ++ m2B2_b14 ++ m2B2_b15 ++ m2B2_b16 ++ m2B2_b17 ++ m2B2_b18 ++ m2B2_b19) =
      ((m2B2_c10.toList ++ m2B2_c11.toList ++ m2B2_c12.toList ++ m2B2_c13.toList ++ m2B2_c14.toList ++ m2B2_c15.toList ++ m2B2_c16.toList ++ m2B2_c17.toList ++ m2B2_c18.toList ++ m2B2_c19.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c10, m2B2_enc_c11, m2B2_enc_c12, m2B2_enc_c13, m2B2_enc_c14, m2B2_enc_c15, m2B2_enc_c16, m2B2_enc_c17, m2B2_enc_c18, m2B2_enc_c19]
  have h2 : (m2B2_b20 ++ m2B2_b21 ++ m2B2_b22 ++ m2B2_b23 ++ m2B2_b24 ++ m2B2_b25 ++ m2B2_b26 ++ m2B2_b27 ++ m2B2_b28 ++ m2B2_b29) =
      ((m2B2_c20.toList ++ m2B2_c21.toList ++ m2B2_c22.toList ++ m2B2_c23.toList ++ m2B2_c24.toList ++ m2B2_c25.toList ++ m2B2_c26.toList ++ m2B2_c27.toList ++ m2B2_c28.toList ++ m2B2_c29.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c20, m2B2_enc_c21, m2B2_enc_c22, m2B2_enc_c23, m2B2_enc_c24, m2B2_enc_c25, m2B2_enc_c26, m2B2_enc_c27, m2B2_enc_c28, m2B2_enc_c29]
  have h3 : (m2B2_b30 ++ m2B2_b31 ++ m2B2_b32 ++ m2B2_b33 ++ m2B2_b34 ++ m2B2_b35 ++ m2B2_b36 ++ m2B2_b37 ++ m2B2_b38 ++ m2B2_b39) =
      ((m2B2_c30.toList ++ m2B2_c31.toList ++ m2B2_c32.toList ++ m2B2_c33.toList ++ m2B2_c34.toList ++ m2B2_c35.toList ++ m2B2_c36.toList ++ m2B2_c37.toList ++ m2B2_c38.toList ++ m2B2_c39.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c30, m2B2_enc_c31, m2B2_enc_c32, m2B2_enc_c33, m2B2_enc_c34, m2B2_enc_c35, m2B2_enc_c36, m2B2_enc_c37, m2B2_enc_c38, m2B2_enc_c39]
  have h4 : (m2B2_b40 ++ m2B2_b41 ++ m2B2_b42 ++ m2B2_b43 ++ m2B2_b44 ++ m2B2_b45 ++ m2B2_b46 ++ m2B2_b47 ++ m2B2_b48 ++ m2B2_b49) =
      ((m2B2_c40.toList ++ m2B2_c41.toList ++ m2B2_c42.toList ++ m2B2_c43.toList ++ m2B2_c44.toList ++ m2B2_c45.toList ++ m2B2_c46.toList ++ m2B2_c47.toList ++ m2B2_c48.toList ++ m2B2_c49.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c40, m2B2_enc_c41, m2B2_enc_c42, m2B2_enc_c43, m2B2_enc_c44, m2B2_enc_c45, m2B2_enc_c46, m2B2_enc_c47, m2B2_enc_c48, m2B2_enc_c49]
  have h5 : (m2B2_b50 ++ m2B2_b51 ++ m2B2_b52 ++ m2B2_b53 ++ m2B2_b54 ++ m2B2_b55 ++ m2B2_b56 ++ m2B2_b57 ++ m2B2_b58 ++ m2B2_b59) =
      ((m2B2_c50.toList ++ m2B2_c51.toList ++ m2B2_c52.toList ++ m2B2_c53.toList ++ m2B2_c54.toList ++ m2B2_c55.toList ++ m2B2_c56.toList ++ m2B2_c57.toList ++ m2B2_c58.toList ++ m2B2_c59.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c50, m2B2_enc_c51, m2B2_enc_c52, m2B2_enc_c53, m2B2_enc_c54, m2B2_enc_c55, m2B2_enc_c56, m2B2_enc_c57, m2B2_enc_c58, m2B2_enc_c59]
  have h6 : (m2B2_b60 ++ m2B2_b61 ++ m2B2_b62 ++ m2B2_b63 ++ m2B2_b64 ++ m2B2_b65 ++ m2B2_b66 ++ m2B2_b67 ++ m2B2_b68 ++ m2B2_b69) =
      ((m2B2_c60.toList ++ m2B2_c61.toList ++ m2B2_c62.toList ++ m2B2_c63.toList ++ m2B2_c64.toList ++ m2B2_c65.toList ++ m2B2_c66.toList ++ m2B2_c67.toList ++ m2B2_c68.toList ++ m2B2_c69.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c60, m2B2_enc_c61, m2B2_enc_c62, m2B2_enc_c63, m2B2_enc_c64, m2B2_enc_c65, m2B2_enc_c66, m2B2_enc_c67, m2B2_enc_c68, m2B2_enc_c69]
  have h7 : (m2B2_b70 ++ m2B2_b71 ++ m2B2_b72 ++ m2B2_b73 ++ m2B2_b74 ++ m2B2_b75 ++ m2B2_b76 ++ m2B2_b77) =
      ((m2B2_c70.toList ++ m2B2_c71.toList ++ m2B2_c72.toList ++ m2B2_c73.toList ++ m2B2_c74.toList ++ m2B2_c75.toList ++ m2B2_c76.toList ++ m2B2_c77.toList).map (fun o => (encodeOpcode o).data.toList)).flatten := by
    simp only [List.map_append, List.flatten_append, m2B2_enc_c70, m2B2_enc_c71, m2B2_enc_c72, m2B2_enc_c73, m2B2_enc_c74, m2B2_enc_c75, m2B2_enc_c76, m2B2_enc_c77]
  have hall := m2B2_enc_append (m2B2_enc_append (m2B2_enc_append (m2B2_enc_append (m2B2_enc_append (m2B2_enc_append (m2B2_enc_append h0 h1) h2) h3) h4) h5) h6) h7
  have hL : (m2B2StreamGrp_0 ++ m2B2StreamGrp_1 ++ m2B2StreamGrp_2 ++ m2B2StreamGrp_3 ++ m2B2StreamGrp_4 ++ m2B2StreamGrp_5 ++ m2B2StreamGrp_6 ++ m2B2StreamGrp_7).flatten =
      m2B2_b0 ++ m2B2_b1 ++ m2B2_b2 ++ m2B2_b3 ++ m2B2_b4 ++ m2B2_b5 ++ m2B2_b6 ++ m2B2_b7 ++ m2B2_b8 ++ m2B2_b9 ++
      (m2B2_b10 ++ m2B2_b11 ++ m2B2_b12 ++ m2B2_b13 ++ m2B2_b14 ++ m2B2_b15 ++ m2B2_b16 ++ m2B2_b17 ++ m2B2_b18 ++ m2B2_b19) ++
      (m2B2_b20 ++ m2B2_b21 ++ m2B2_b22 ++ m2B2_b23 ++ m2B2_b24 ++ m2B2_b25 ++ m2B2_b26 ++ m2B2_b27 ++ m2B2_b28 ++ m2B2_b29) ++
      (m2B2_b30 ++ m2B2_b31 ++ m2B2_b32 ++ m2B2_b33 ++ m2B2_b34 ++ m2B2_b35 ++ m2B2_b36 ++ m2B2_b37 ++ m2B2_b38 ++ m2B2_b39) ++
      (m2B2_b40 ++ m2B2_b41 ++ m2B2_b42 ++ m2B2_b43 ++ m2B2_b44 ++ m2B2_b45 ++ m2B2_b46 ++ m2B2_b47 ++ m2B2_b48 ++ m2B2_b49) ++
      (m2B2_b50 ++ m2B2_b51 ++ m2B2_b52 ++ m2B2_b53 ++ m2B2_b54 ++ m2B2_b55 ++ m2B2_b56 ++ m2B2_b57 ++ m2B2_b58 ++ m2B2_b59) ++
      (m2B2_b60 ++ m2B2_b61 ++ m2B2_b62 ++ m2B2_b63 ++ m2B2_b64 ++ m2B2_b65 ++ m2B2_b66 ++ m2B2_b67 ++ m2B2_b68 ++ m2B2_b69) ++
      (m2B2_b70 ++ m2B2_b71 ++ m2B2_b72 ++ m2B2_b73 ++ m2B2_b74 ++ m2B2_b75 ++ m2B2_b76 ++ m2B2_b77) := by
    unfold m2B2StreamGrp_0 m2B2StreamGrp_1 m2B2StreamGrp_2 m2B2StreamGrp_3 m2B2StreamGrp_4 m2B2StreamGrp_5 m2B2StreamGrp_6 m2B2StreamGrp_7
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hL, m2B2_toList_eq]
  simpa only [List.append_assoc] using hall

private theorem m2B2_array_all_of_toList_all {α : Type} {p : α → Bool} {a : Array α}
    (h : a.toList.all p = true) : a.all p = true := by
  rw [Array.all_eq_true]; intro i hi
  exact List.all_eq_true.mp h (a[i]'hi) (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

theorem whirM2Blake3_decode_blob2 : decodeBytecode whirM2Blake3_blob2 = some whirM2Blake3_blob2_ops := by
  have hval : whirM2Blake3_blob2_ops.all validOpEncoding = true := m2B2_array_all_of_toList_all m2B2_val_all
  have henc : whirM2Blake3_blob2.data.toList = (whirM2Blake3_blob2_ops.toList.map (fun o => (encodeOpcode o).data.toList)).flatten := by
    rw [← m2B2RawGrps_eq_blob2, ← m2B2AllStreams_match, m2B2_enc_all]
  exact decode_of_list_eq whirM2Blake3_blob2 whirM2Blake3_blob2_ops henc hval
theorem m2B2_op_c0 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[0 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c0[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_0]; omega)]
  unfold m2B2_t1_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_0]; omega)]
  unfold m2B2_t0_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_c0]; omega)]
  simp only [Nat.zero_add]
theorem m2B2_op_c1 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[50 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c1[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_0]; omega)]
  unfold m2B2_t1_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_0]; omega)]
  unfold m2B2_t0_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_c0]; omega)]
  simp only [m2B2_sz_c0, show 50 + i - 50 = i by omega]
theorem m2B2_op_c2 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[100 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c2[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_0]; omega)]
  unfold m2B2_t1_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_0]; omega)]
  simp only [m2B2_sz_t0_0, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_c2]; omega)]
theorem m2B2_op_c3 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[150 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c3[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_0]; omega)]
  unfold m2B2_t1_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_0]; omega)]
  simp only [m2B2_sz_t0_0, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_c2]; omega)]
  simp only [m2B2_sz_c2, show 50 + i - 50 = i by omega]
theorem m2B2_op_c4 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[200 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c4[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_0]; omega)]
  simp only [m2B2_sz_t1_0, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_2]; omega)]
  unfold m2B2_t0_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_c4]; omega)]
theorem m2B2_op_c5 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[250 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c5[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_0]; omega)]
  simp only [m2B2_sz_t1_0, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_2]; omega)]
  unfold m2B2_t0_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_c4]; omega)]
  simp only [m2B2_sz_c4, show 50 + i - 50 = i by omega]
theorem m2B2_op_c6 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[300 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c6[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_0]; omega)]
  simp only [m2B2_sz_t1_0, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_2]; omega)]
  simp only [m2B2_sz_t0_2, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_c6]; omega)]
theorem m2B2_op_c7 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[350 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c7[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_0]; omega)]
  unfold m2B2_t2_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_0]; omega)]
  simp only [m2B2_sz_t1_0, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_2]; omega)]
  simp only [m2B2_sz_t0_2, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_c6]; omega)]
  simp only [m2B2_sz_c6, show 50 + i - 50 = i by omega]
theorem m2B2_op_c8 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[400 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c8[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 400 + i - 400 = i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_2]; omega)]
  unfold m2B2_t1_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_4]; omega)]
  unfold m2B2_t0_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_c8]; omega)]
theorem m2B2_op_c9 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[450 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c9[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 450 + i - 400 = 50 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_2]; omega)]
  unfold m2B2_t1_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_4]; omega)]
  unfold m2B2_t0_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_c8]; omega)]
  simp only [m2B2_sz_c8, show 50 + i - 50 = i by omega]
theorem m2B2_op_c10 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[500 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c10[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 500 + i - 400 = 100 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_2]; omega)]
  unfold m2B2_t1_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_4]; omega)]
  simp only [m2B2_sz_t0_4, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_c10]; omega)]
theorem m2B2_op_c11 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[550 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c11[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 550 + i - 400 = 150 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_2]; omega)]
  unfold m2B2_t1_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_4]; omega)]
  simp only [m2B2_sz_t0_4, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_c10]; omega)]
  simp only [m2B2_sz_c10, show 50 + i - 50 = i by omega]
theorem m2B2_op_c12 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[600 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c12[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 600 + i - 400 = 200 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_2]; omega)]
  simp only [m2B2_sz_t1_2, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_6]; omega)]
  unfold m2B2_t0_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_c12]; omega)]
theorem m2B2_op_c13 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[650 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c13[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 650 + i - 400 = 250 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_2]; omega)]
  simp only [m2B2_sz_t1_2, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_6]; omega)]
  unfold m2B2_t0_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_c12]; omega)]
  simp only [m2B2_sz_c12, show 50 + i - 50 = i by omega]
theorem m2B2_op_c14 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[700 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c14[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 700 + i - 400 = 300 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_2]; omega)]
  simp only [m2B2_sz_t1_2, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_6]; omega)]
  simp only [m2B2_sz_t0_6, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_c14]; omega)]
theorem m2B2_op_c15 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[750 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c15[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_0]; omega)]
  unfold m2B2_t3_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_0]; omega)]
  simp only [m2B2_sz_t2_0, show 750 + i - 400 = 350 + i by omega]
  unfold m2B2_t2_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_2]; omega)]
  simp only [m2B2_sz_t1_2, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_6]; omega)]
  simp only [m2B2_sz_t0_6, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_c14]; omega)]
  simp only [m2B2_sz_c14, show 50 + i - 50 = i by omega]
theorem m2B2_op_c16 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[800 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c16[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 800 + i - 800 = i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_4]; omega)]
  unfold m2B2_t1_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_8]; omega)]
  unfold m2B2_t0_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_c16]; omega)]
theorem m2B2_op_c17 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[850 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c17[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 850 + i - 800 = 50 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_4]; omega)]
  unfold m2B2_t1_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_8]; omega)]
  unfold m2B2_t0_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_c16]; omega)]
  simp only [m2B2_sz_c16, show 50 + i - 50 = i by omega]
theorem m2B2_op_c18 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[900 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c18[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 900 + i - 800 = 100 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_4]; omega)]
  unfold m2B2_t1_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_8]; omega)]
  simp only [m2B2_sz_t0_8, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_c18]; omega)]
theorem m2B2_op_c19 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[950 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c19[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 950 + i - 800 = 150 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_4]; omega)]
  unfold m2B2_t1_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_8]; omega)]
  simp only [m2B2_sz_t0_8, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_9
  rw [Array.getElem_append_right (by rw [m2B2_sz_c18]; omega)]
  simp only [m2B2_sz_c18, show 50 + i - 50 = i by omega]
theorem m2B2_op_c20 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1000 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c20[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1000 + i - 800 = 200 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_4]; omega)]
  simp only [m2B2_sz_t1_4, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_10]; omega)]
  unfold m2B2_t0_10
  rw [Array.getElem_append_left (by rw [m2B2_sz_c20]; omega)]
theorem m2B2_op_c21 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1050 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c21[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1050 + i - 800 = 250 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_4]; omega)]
  simp only [m2B2_sz_t1_4, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_10]; omega)]
  unfold m2B2_t0_10
  rw [Array.getElem_append_right (by rw [m2B2_sz_c20]; omega)]
  simp only [m2B2_sz_c20, show 50 + i - 50 = i by omega]
theorem m2B2_op_c22 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1100 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c22[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1100 + i - 800 = 300 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_4]; omega)]
  simp only [m2B2_sz_t1_4, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_10]; omega)]
  simp only [m2B2_sz_t0_10, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_11
  rw [Array.getElem_append_left (by rw [m2B2_sz_c22]; omega)]
theorem m2B2_op_c23 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1150 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c23[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1150 + i - 800 = 350 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_2]; omega)]
  unfold m2B2_t2_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_4]; omega)]
  simp only [m2B2_sz_t1_4, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_10]; omega)]
  simp only [m2B2_sz_t0_10, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_11
  rw [Array.getElem_append_right (by rw [m2B2_sz_c22]; omega)]
  simp only [m2B2_sz_c22, show 50 + i - 50 = i by omega]
theorem m2B2_op_c24 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1200 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c24[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1200 + i - 800 = 400 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 400 + i - 400 = i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_6]; omega)]
  unfold m2B2_t1_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_12]; omega)]
  unfold m2B2_t0_12
  rw [Array.getElem_append_left (by rw [m2B2_sz_c24]; omega)]
theorem m2B2_op_c25 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1250 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c25[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1250 + i - 800 = 450 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 450 + i - 400 = 50 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_6]; omega)]
  unfold m2B2_t1_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_12]; omega)]
  unfold m2B2_t0_12
  rw [Array.getElem_append_right (by rw [m2B2_sz_c24]; omega)]
  simp only [m2B2_sz_c24, show 50 + i - 50 = i by omega]
theorem m2B2_op_c26 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1300 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c26[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1300 + i - 800 = 500 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 500 + i - 400 = 100 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_6]; omega)]
  unfold m2B2_t1_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_12]; omega)]
  simp only [m2B2_sz_t0_12, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_13
  rw [Array.getElem_append_left (by rw [m2B2_sz_c26]; omega)]
theorem m2B2_op_c27 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1350 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c27[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1350 + i - 800 = 550 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 550 + i - 400 = 150 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_6]; omega)]
  unfold m2B2_t1_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_12]; omega)]
  simp only [m2B2_sz_t0_12, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_13
  rw [Array.getElem_append_right (by rw [m2B2_sz_c26]; omega)]
  simp only [m2B2_sz_c26, show 50 + i - 50 = i by omega]
theorem m2B2_op_c28 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1400 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c28[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1400 + i - 800 = 600 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 600 + i - 400 = 200 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_6]; omega)]
  simp only [m2B2_sz_t1_6, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_14]; omega)]
  unfold m2B2_t0_14
  rw [Array.getElem_append_left (by rw [m2B2_sz_c28]; omega)]
theorem m2B2_op_c29 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1450 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c29[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1450 + i - 800 = 650 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 650 + i - 400 = 250 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_6]; omega)]
  simp only [m2B2_sz_t1_6, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_14]; omega)]
  unfold m2B2_t0_14
  rw [Array.getElem_append_right (by rw [m2B2_sz_c28]; omega)]
  simp only [m2B2_sz_c28, show 50 + i - 50 = i by omega]
theorem m2B2_op_c30 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1500 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c30[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1500 + i - 800 = 700 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 700 + i - 400 = 300 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_6]; omega)]
  simp only [m2B2_sz_t1_6, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_14]; omega)]
  simp only [m2B2_sz_t0_14, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_15
  rw [Array.getElem_append_left (by rw [m2B2_sz_c30]; omega)]
theorem m2B2_op_c31 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1550 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c31[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_left (by rw [m2B2_sz_t4_0]; omega)]
  unfold m2B2_t4_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_0]; omega)]
  simp only [m2B2_sz_t3_0, show 1550 + i - 800 = 750 + i by omega]
  unfold m2B2_t3_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_2]; omega)]
  simp only [m2B2_sz_t2_2, show 750 + i - 400 = 350 + i by omega]
  unfold m2B2_t2_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_6]; omega)]
  simp only [m2B2_sz_t1_6, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_14]; omega)]
  simp only [m2B2_sz_t0_14, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_15
  rw [Array.getElem_append_right (by rw [m2B2_sz_c30]; omega)]
  simp only [m2B2_sz_c30, show 50 + i - 50 = i by omega]
theorem m2B2_op_c32 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1600 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c32[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1600 + i - 1600 = i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_8]; omega)]
  unfold m2B2_t1_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_16]; omega)]
  unfold m2B2_t0_16
  rw [Array.getElem_append_left (by rw [m2B2_sz_c32]; omega)]
theorem m2B2_op_c33 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1650 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c33[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1650 + i - 1600 = 50 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_8]; omega)]
  unfold m2B2_t1_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_16]; omega)]
  unfold m2B2_t0_16
  rw [Array.getElem_append_right (by rw [m2B2_sz_c32]; omega)]
  simp only [m2B2_sz_c32, show 50 + i - 50 = i by omega]
theorem m2B2_op_c34 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1700 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c34[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1700 + i - 1600 = 100 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_8]; omega)]
  unfold m2B2_t1_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_16]; omega)]
  simp only [m2B2_sz_t0_16, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_17
  rw [Array.getElem_append_left (by rw [m2B2_sz_c34]; omega)]
theorem m2B2_op_c35 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1750 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c35[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1750 + i - 1600 = 150 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_8]; omega)]
  unfold m2B2_t1_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_16]; omega)]
  simp only [m2B2_sz_t0_16, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_17
  rw [Array.getElem_append_right (by rw [m2B2_sz_c34]; omega)]
  simp only [m2B2_sz_c34, show 50 + i - 50 = i by omega]
theorem m2B2_op_c36 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1800 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c36[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1800 + i - 1600 = 200 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_8]; omega)]
  simp only [m2B2_sz_t1_8, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_18]; omega)]
  unfold m2B2_t0_18
  rw [Array.getElem_append_left (by rw [m2B2_sz_c36]; omega)]
theorem m2B2_op_c37 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1850 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c37[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1850 + i - 1600 = 250 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_8]; omega)]
  simp only [m2B2_sz_t1_8, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_18]; omega)]
  unfold m2B2_t0_18
  rw [Array.getElem_append_right (by rw [m2B2_sz_c36]; omega)]
  simp only [m2B2_sz_c36, show 50 + i - 50 = i by omega]
theorem m2B2_op_c38 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1900 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c38[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1900 + i - 1600 = 300 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_8]; omega)]
  simp only [m2B2_sz_t1_8, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_9
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_18]; omega)]
  simp only [m2B2_sz_t0_18, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_19
  rw [Array.getElem_append_left (by rw [m2B2_sz_c38]; omega)]
theorem m2B2_op_c39 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[1950 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c39[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 1950 + i - 1600 = 350 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_4]; omega)]
  unfold m2B2_t2_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_8]; omega)]
  simp only [m2B2_sz_t1_8, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_9
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_18]; omega)]
  simp only [m2B2_sz_t0_18, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_19
  rw [Array.getElem_append_right (by rw [m2B2_sz_c38]; omega)]
  simp only [m2B2_sz_c38, show 50 + i - 50 = i by omega]
theorem m2B2_op_c40 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2000 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c40[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2000 + i - 1600 = 400 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 400 + i - 400 = i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_10]; omega)]
  unfold m2B2_t1_10
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_20]; omega)]
  unfold m2B2_t0_20
  rw [Array.getElem_append_left (by rw [m2B2_sz_c40]; omega)]
theorem m2B2_op_c41 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2050 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c41[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2050 + i - 1600 = 450 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 450 + i - 400 = 50 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_10]; omega)]
  unfold m2B2_t1_10
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_20]; omega)]
  unfold m2B2_t0_20
  rw [Array.getElem_append_right (by rw [m2B2_sz_c40]; omega)]
  simp only [m2B2_sz_c40, show 50 + i - 50 = i by omega]
theorem m2B2_op_c42 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2100 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c42[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2100 + i - 1600 = 500 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 500 + i - 400 = 100 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_10]; omega)]
  unfold m2B2_t1_10
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_20]; omega)]
  simp only [m2B2_sz_t0_20, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_21
  rw [Array.getElem_append_left (by rw [m2B2_sz_c42]; omega)]
theorem m2B2_op_c43 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2150 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c43[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2150 + i - 1600 = 550 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 550 + i - 400 = 150 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_10]; omega)]
  unfold m2B2_t1_10
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_20]; omega)]
  simp only [m2B2_sz_t0_20, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_21
  rw [Array.getElem_append_right (by rw [m2B2_sz_c42]; omega)]
  simp only [m2B2_sz_c42, show 50 + i - 50 = i by omega]
theorem m2B2_op_c44 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2200 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c44[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2200 + i - 1600 = 600 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 600 + i - 400 = 200 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_10]; omega)]
  simp only [m2B2_sz_t1_10, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_11
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_22]; omega)]
  unfold m2B2_t0_22
  rw [Array.getElem_append_left (by rw [m2B2_sz_c44]; omega)]
theorem m2B2_op_c45 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2250 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c45[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2250 + i - 1600 = 650 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 650 + i - 400 = 250 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_10]; omega)]
  simp only [m2B2_sz_t1_10, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_11
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_22]; omega)]
  unfold m2B2_t0_22
  rw [Array.getElem_append_right (by rw [m2B2_sz_c44]; omega)]
  simp only [m2B2_sz_c44, show 50 + i - 50 = i by omega]
theorem m2B2_op_c46 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2300 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c46[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2300 + i - 1600 = 700 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 700 + i - 400 = 300 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_10]; omega)]
  simp only [m2B2_sz_t1_10, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_11
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_22]; omega)]
  simp only [m2B2_sz_t0_22, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_23
  rw [Array.getElem_append_left (by rw [m2B2_sz_c46]; omega)]
theorem m2B2_op_c47 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2350 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c47[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2350 + i - 1600 = 750 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_left (by rw [m2B2_sz_t3_2]; omega)]
  unfold m2B2_t3_2
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_4]; omega)]
  simp only [m2B2_sz_t2_4, show 750 + i - 400 = 350 + i by omega]
  unfold m2B2_t2_5
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_10]; omega)]
  simp only [m2B2_sz_t1_10, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_11
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_22]; omega)]
  simp only [m2B2_sz_t0_22, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_23
  rw [Array.getElem_append_right (by rw [m2B2_sz_c46]; omega)]
  simp only [m2B2_sz_c46, show 50 + i - 50 = i by omega]
theorem m2B2_op_c48 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2400 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c48[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2400 + i - 1600 = 800 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 800 + i - 800 = i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_12]; omega)]
  unfold m2B2_t1_12
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_24]; omega)]
  unfold m2B2_t0_24
  rw [Array.getElem_append_left (by rw [m2B2_sz_c48]; omega)]
theorem m2B2_op_c49 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2450 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c49[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2450 + i - 1600 = 850 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 850 + i - 800 = 50 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_12]; omega)]
  unfold m2B2_t1_12
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_24]; omega)]
  unfold m2B2_t0_24
  rw [Array.getElem_append_right (by rw [m2B2_sz_c48]; omega)]
  simp only [m2B2_sz_c48, show 50 + i - 50 = i by omega]
theorem m2B2_op_c50 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2500 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c50[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2500 + i - 1600 = 900 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 900 + i - 800 = 100 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_12]; omega)]
  unfold m2B2_t1_12
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_24]; omega)]
  simp only [m2B2_sz_t0_24, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_25
  rw [Array.getElem_append_left (by rw [m2B2_sz_c50]; omega)]
theorem m2B2_op_c51 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2550 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c51[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2550 + i - 1600 = 950 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 950 + i - 800 = 150 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_12]; omega)]
  unfold m2B2_t1_12
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_24]; omega)]
  simp only [m2B2_sz_t0_24, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_25
  rw [Array.getElem_append_right (by rw [m2B2_sz_c50]; omega)]
  simp only [m2B2_sz_c50, show 50 + i - 50 = i by omega]
theorem m2B2_op_c52 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2600 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c52[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2600 + i - 1600 = 1000 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1000 + i - 800 = 200 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_12]; omega)]
  simp only [m2B2_sz_t1_12, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_13
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_26]; omega)]
  unfold m2B2_t0_26
  rw [Array.getElem_append_left (by rw [m2B2_sz_c52]; omega)]
theorem m2B2_op_c53 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2650 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c53[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2650 + i - 1600 = 1050 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1050 + i - 800 = 250 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_12]; omega)]
  simp only [m2B2_sz_t1_12, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_13
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_26]; omega)]
  unfold m2B2_t0_26
  rw [Array.getElem_append_right (by rw [m2B2_sz_c52]; omega)]
  simp only [m2B2_sz_c52, show 50 + i - 50 = i by omega]
theorem m2B2_op_c54 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2700 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c54[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2700 + i - 1600 = 1100 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1100 + i - 800 = 300 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_12]; omega)]
  simp only [m2B2_sz_t1_12, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_13
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_26]; omega)]
  simp only [m2B2_sz_t0_26, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_27
  rw [Array.getElem_append_left (by rw [m2B2_sz_c54]; omega)]
theorem m2B2_op_c55 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2750 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c55[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2750 + i - 1600 = 1150 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1150 + i - 800 = 350 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_6]; omega)]
  unfold m2B2_t2_6
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_12]; omega)]
  simp only [m2B2_sz_t1_12, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_13
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_26]; omega)]
  simp only [m2B2_sz_t0_26, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_27
  rw [Array.getElem_append_right (by rw [m2B2_sz_c54]; omega)]
  simp only [m2B2_sz_c54, show 50 + i - 50 = i by omega]
theorem m2B2_op_c56 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2800 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c56[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2800 + i - 1600 = 1200 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1200 + i - 800 = 400 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 400 + i - 400 = i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_14]; omega)]
  unfold m2B2_t1_14
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_28]; omega)]
  unfold m2B2_t0_28
  rw [Array.getElem_append_left (by rw [m2B2_sz_c56]; omega)]
theorem m2B2_op_c57 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2850 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c57[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2850 + i - 1600 = 1250 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1250 + i - 800 = 450 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 450 + i - 400 = 50 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_14]; omega)]
  unfold m2B2_t1_14
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_28]; omega)]
  unfold m2B2_t0_28
  rw [Array.getElem_append_right (by rw [m2B2_sz_c56]; omega)]
  simp only [m2B2_sz_c56, show 50 + i - 50 = i by omega]
theorem m2B2_op_c58 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2900 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c58[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2900 + i - 1600 = 1300 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1300 + i - 800 = 500 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 500 + i - 400 = 100 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_14]; omega)]
  unfold m2B2_t1_14
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_28]; omega)]
  simp only [m2B2_sz_t0_28, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_29
  rw [Array.getElem_append_left (by rw [m2B2_sz_c58]; omega)]
theorem m2B2_op_c59 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[2950 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c59[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 2950 + i - 1600 = 1350 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1350 + i - 800 = 550 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 550 + i - 400 = 150 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_14]; omega)]
  unfold m2B2_t1_14
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_28]; omega)]
  simp only [m2B2_sz_t0_28, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_29
  rw [Array.getElem_append_right (by rw [m2B2_sz_c58]; omega)]
  simp only [m2B2_sz_c58, show 50 + i - 50 = i by omega]
theorem m2B2_op_c60 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3000 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c60[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 3000 + i - 1600 = 1400 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1400 + i - 800 = 600 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 600 + i - 400 = 200 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_14]; omega)]
  simp only [m2B2_sz_t1_14, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_15
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_30]; omega)]
  unfold m2B2_t0_30
  rw [Array.getElem_append_left (by rw [m2B2_sz_c60]; omega)]
theorem m2B2_op_c61 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3050 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c61[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 3050 + i - 1600 = 1450 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1450 + i - 800 = 650 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 650 + i - 400 = 250 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_14]; omega)]
  simp only [m2B2_sz_t1_14, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_15
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_30]; omega)]
  unfold m2B2_t0_30
  rw [Array.getElem_append_right (by rw [m2B2_sz_c60]; omega)]
  simp only [m2B2_sz_c60, show 50 + i - 50 = i by omega]
theorem m2B2_op_c62 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3100 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c62[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 3100 + i - 1600 = 1500 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1500 + i - 800 = 700 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 700 + i - 400 = 300 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_14]; omega)]
  simp only [m2B2_sz_t1_14, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_15
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_30]; omega)]
  simp only [m2B2_sz_t0_30, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_31
  rw [Array.getElem_append_left (by rw [m2B2_sz_c62]; omega)]
theorem m2B2_op_c63 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3150 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c63[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_left (by rw [m2B2_sz_t5_0]; omega)]
  unfold m2B2_t5_0
  rw [Array.getElem_append_right (by rw [m2B2_sz_t4_0]; omega)]
  simp only [m2B2_sz_t4_0, show 3150 + i - 1600 = 1550 + i by omega]
  unfold m2B2_t4_1
  rw [Array.getElem_append_right (by rw [m2B2_sz_t3_2]; omega)]
  simp only [m2B2_sz_t3_2, show 1550 + i - 800 = 750 + i by omega]
  unfold m2B2_t3_3
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_6]; omega)]
  simp only [m2B2_sz_t2_6, show 750 + i - 400 = 350 + i by omega]
  unfold m2B2_t2_7
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_14]; omega)]
  simp only [m2B2_sz_t1_14, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_15
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_30]; omega)]
  simp only [m2B2_sz_t0_30, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_31
  rw [Array.getElem_append_right (by rw [m2B2_sz_c62]; omega)]
  simp only [m2B2_sz_c62, show 50 + i - 50 = i by omega]
theorem m2B2_op_c64 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3200 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c64[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3200 + i - 3200 = i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_16]; omega)]
  unfold m2B2_t1_16
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_32]; omega)]
  unfold m2B2_t0_32
  rw [Array.getElem_append_left (by rw [m2B2_sz_c64]; omega)]
theorem m2B2_op_c65 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3250 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c65[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3250 + i - 3200 = 50 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_16]; omega)]
  unfold m2B2_t1_16
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_32]; omega)]
  unfold m2B2_t0_32
  rw [Array.getElem_append_right (by rw [m2B2_sz_c64]; omega)]
  simp only [m2B2_sz_c64, show 50 + i - 50 = i by omega]
theorem m2B2_op_c66 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3300 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c66[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3300 + i - 3200 = 100 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_16]; omega)]
  unfold m2B2_t1_16
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_32]; omega)]
  simp only [m2B2_sz_t0_32, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_33
  rw [Array.getElem_append_left (by rw [m2B2_sz_c66]; omega)]
theorem m2B2_op_c67 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3350 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c67[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3350 + i - 3200 = 150 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_16]; omega)]
  unfold m2B2_t1_16
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_32]; omega)]
  simp only [m2B2_sz_t0_32, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_33
  rw [Array.getElem_append_right (by rw [m2B2_sz_c66]; omega)]
  simp only [m2B2_sz_c66, show 50 + i - 50 = i by omega]
theorem m2B2_op_c68 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3400 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c68[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3400 + i - 3200 = 200 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_16]; omega)]
  simp only [m2B2_sz_t1_16, show 200 + i - 200 = i by omega]
  unfold m2B2_t1_17
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_34]; omega)]
  unfold m2B2_t0_34
  rw [Array.getElem_append_left (by rw [m2B2_sz_c68]; omega)]
theorem m2B2_op_c69 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3450 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c69[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3450 + i - 3200 = 250 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_16]; omega)]
  simp only [m2B2_sz_t1_16, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t1_17
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_34]; omega)]
  unfold m2B2_t0_34
  rw [Array.getElem_append_right (by rw [m2B2_sz_c68]; omega)]
  simp only [m2B2_sz_c68, show 50 + i - 50 = i by omega]
theorem m2B2_op_c70 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3500 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c70[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3500 + i - 3200 = 300 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_16]; omega)]
  simp only [m2B2_sz_t1_16, show 300 + i - 200 = 100 + i by omega]
  unfold m2B2_t1_17
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_34]; omega)]
  simp only [m2B2_sz_t0_34, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_35
  rw [Array.getElem_append_left (by rw [m2B2_sz_c70]; omega)]
theorem m2B2_op_c71 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3550 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c71[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3550 + i - 3200 = 350 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_left (by rw [m2B2_sz_t2_8]; omega)]
  unfold m2B2_t2_8
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_16]; omega)]
  simp only [m2B2_sz_t1_16, show 350 + i - 200 = 150 + i by omega]
  unfold m2B2_t1_17
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_34]; omega)]
  simp only [m2B2_sz_t0_34, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_35
  rw [Array.getElem_append_right (by rw [m2B2_sz_c70]; omega)]
  simp only [m2B2_sz_c70, show 50 + i - 50 = i by omega]
theorem m2B2_op_c72 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3600 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c72[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3600 + i - 3200 = 400 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_8]; omega)]
  simp only [m2B2_sz_t2_8, show 400 + i - 400 = i by omega]
  unfold m2B2_t2_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_18]; omega)]
  unfold m2B2_t1_18
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_36]; omega)]
  unfold m2B2_t0_36
  rw [Array.getElem_append_left (by rw [m2B2_sz_c72]; omega)]
theorem m2B2_op_c73 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3650 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c73[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3650 + i - 3200 = 450 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_8]; omega)]
  simp only [m2B2_sz_t2_8, show 450 + i - 400 = 50 + i by omega]
  unfold m2B2_t2_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_18]; omega)]
  unfold m2B2_t1_18
  rw [Array.getElem_append_left (by rw [m2B2_sz_t0_36]; omega)]
  unfold m2B2_t0_36
  rw [Array.getElem_append_right (by rw [m2B2_sz_c72]; omega)]
  simp only [m2B2_sz_c72, show 50 + i - 50 = i by omega]
theorem m2B2_op_c74 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3700 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c74[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3700 + i - 3200 = 500 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_8]; omega)]
  simp only [m2B2_sz_t2_8, show 500 + i - 400 = 100 + i by omega]
  unfold m2B2_t2_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_18]; omega)]
  unfold m2B2_t1_18
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_36]; omega)]
  simp only [m2B2_sz_t0_36, show 100 + i - 100 = i by omega]
  unfold m2B2_t0_37
  rw [Array.getElem_append_left (by rw [m2B2_sz_c74]; omega)]
theorem m2B2_op_c75 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3750 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c75[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3750 + i - 3200 = 550 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_8]; omega)]
  simp only [m2B2_sz_t2_8, show 550 + i - 400 = 150 + i by omega]
  unfold m2B2_t2_9
  rw [Array.getElem_append_left (by rw [m2B2_sz_t1_18]; omega)]
  unfold m2B2_t1_18
  rw [Array.getElem_append_right (by rw [m2B2_sz_t0_36]; omega)]
  simp only [m2B2_sz_t0_36, show 150 + i - 100 = 50 + i by omega]
  unfold m2B2_t0_37
  rw [Array.getElem_append_right (by rw [m2B2_sz_c74]; omega)]
  simp only [m2B2_sz_c74, show 50 + i - 50 = i by omega]
theorem m2B2_op_c76 (i : Nat) (hi : i < 50) :
    whirM2Blake3_blob2_ops[3800 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c76[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3800 + i - 3200 = 600 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_8]; omega)]
  simp only [m2B2_sz_t2_8, show 600 + i - 400 = 200 + i by omega]
  unfold m2B2_t2_9
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_18]; omega)]
  simp only [m2B2_sz_t1_18, show 200 + i - 200 = i by omega]
  unfold m2B2_t0_38
  rw [Array.getElem_append_left (by rw [m2B2_sz_c76]; omega)]
theorem m2B2_op_c77 (i : Nat) (hi : i < 29) :
    whirM2Blake3_blob2_ops[3850 + i]'(by rw [whirM2Blake3_blob2_ops_size]; omega) = m2B2_c77[i]'hi := by
  unfold whirM2Blake3_blob2_ops
  rw [Array.getElem_append_right (by rw [m2B2_sz_t5_0]; omega)]
  simp only [m2B2_sz_t5_0, show 3850 + i - 3200 = 650 + i by omega]
  unfold m2B2_t3_4
  rw [Array.getElem_append_right (by rw [m2B2_sz_t2_8]; omega)]
  simp only [m2B2_sz_t2_8, show 650 + i - 400 = 250 + i by omega]
  unfold m2B2_t2_9
  rw [Array.getElem_append_right (by rw [m2B2_sz_t1_18]; omega)]
  simp only [m2B2_sz_t1_18, show 250 + i - 200 = 50 + i by omega]
  unfold m2B2_t0_38
  rw [Array.getElem_append_right (by rw [m2B2_sz_c76]; omega)]
  simp only [m2B2_sz_c76, show 50 + i - 50 = i by omega]
end CashVM.WhirM2Blake3Decode
