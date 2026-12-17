import CashVM.MiniVmV2CertW0
import CashVM.MiniVmV2CertAirMacros

/-!
# CashVM.MiniVmV2CertAir

Direct zero-`sorry` Lean 4 bytecode certification of shipped `mv2FnBody_80`
(`EVAL_AIR`, 1,376 B, 1,092 ops, 6 loops, 0 branches) extracted from
`minivm-v2/code/blob1.hex` — the **universal 62-constraint 13-opcode `G1` zkVM AIR**
with zero hardcoded program constants (dynamic `prog320`, `stateIn`, `stateOut`)!

Advances direct certification from `80 / 83` to **`81 / 83`**!
**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec

/-! ## Section 1: Exact Shipped Bytecode Decoding (`mv2FnBody_80`, 1,376 B, 1,092 ops) -/

private def mv2Fn80_c0 : Array Opcode := #[
  .opSmallInt 3, .opInvoke, .opSmallInt 6, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opSmallInt 3, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opSplit, .opDrop, .opToAltStack, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 1, .opInvoke]
private def mv2Fn80_b0 : List UInt8 := [0x53, 0x8a, 0x56, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x51, 0x00, 0x00, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x54, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x53, 0x8a, 0x57, 0x79, 0x02, 0x90, 0x00, 0x7f, 0x75, 0x6b, 0x51, 0x00, 0x00, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x54, 0x8a, 0x51, 0x8a]
private def mv2Fn80_c1 : Array Opcode := #[
  .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 6, .opInvoke, .opSmallInt 3, .opInvoke, .opFromAltStack, .opSwap, .opSmallInt 8, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x23]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .push (.direct 1) (ByteArray.mk #[0x40]), .opSplit, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opBegin, .opSmallInt 3, .opRoll, .opSize, .opSmallInt 2, .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack]
private def mv2Fn80_b1 : List UInt8 := [0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x53, 0x8a, 0x6b, 0x56, 0x8a, 0x53, 0x8a, 0x6c, 0x7c, 0x58, 0x79, 0x02, 0x08, 0x01, 0x7f, 0x77, 0x01, 0x78, 0x7f, 0x75, 0x01, 0x23, 0x8a, 0x01, 0x26, 0x79, 0x01, 0x40, 0x7f, 0x00, 0x00, 0x65, 0x53, 0x7a, 0x82, 0x52, 0x94, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x6b]
private def mv2Fn80_c2 : Array Opcode := #[
  .opSmallInt 3, .opRoll, .opSize, .opSmallInt 8, .opSub, .opSplit, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opBin2Num, .opToAltStack, .opSmallInt 4, .opRoll, .opDup, .opFromAltStack, .opMul, .opSmallInt 4, .opRoll, .opAdd, .opSwap, .opFromAltStack, .opMul, .opSmallInt 4, .opRoll, .opAdd, .opSwap, .opSmallInt 2, .opPick, .opSize, .opNip, .opNot, .opUntil, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opInvoke, .opToAltStack, .opSmallInt 9, .opInvoke, .opSmallInt 3, .opInvoke, .opNip, .opNip, .opFromAltStack, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit]
private def mv2Fn80_b2 : List UInt8 := [0x53, 0x7a, 0x82, 0x58, 0x94, 0x7f, 0x01, 0x00, 0x7e, 0x81, 0x6b, 0x54, 0x7a, 0x76, 0x6c, 0x95, 0x54, 0x7a, 0x93, 0x7c, 0x6c, 0x95, 0x54, 0x7a, 0x93, 0x7c, 0x52, 0x79, 0x82, 0x77, 0x91, 0x66, 0x59, 0x8a, 0x53, 0x8a, 0x6b, 0x59, 0x8a, 0x53, 0x8a, 0x77, 0x77, 0x6c, 0x5a, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x01, 0x60, 0x7f]
private def mv2Fn80_c3 : Array Opcode := #[
  .opDrop, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 11, .opPick, .push (.direct 2) (ByteArray.mk #[0xe0, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .push .op0 ByteArray.empty, .opPick, .opSmallInt 13, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 13, .opPick, .push (.direct 2) (ByteArray.mk #[0x28, 0x02]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x48]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x26]), .opInvoke, .opSmallInt 14, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .push (.direct 1) (ByteArray.mk #[0x40]), .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 9, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 16, .opInvoke]
private def mv2Fn80_b3 : List UInt8 := [0x75, 0x01, 0x26, 0x8a, 0x5b, 0x79, 0x02, 0xe0, 0x01, 0x7f, 0x77, 0x01, 0x48, 0x7f, 0x75, 0x01, 0x26, 0x8a, 0x00, 0x79, 0x5d, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x01, 0x40, 0x8a, 0x53, 0x8a, 0x5d, 0x79, 0x02, 0x28, 0x02, 0x7f, 0x77, 0x01, 0x48, 0x7f, 0x75, 0x01, 0x26, 0x8a, 0x5e, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x01, 0x40, 0x8a, 0x53, 0x8a, 0x59, 0x79, 0x00, 0x00, 0x8a, 0x60, 0x8a]
private def mv2Fn80_c4 : Array Opcode := #[
  .push .op0 ByteArray.empty, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opDrop, .opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opSmallInt 8, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x35]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x98, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke]
private def mv2Fn80_b4 : List UInt8 := [0x00, 0x01, 0x12, 0x79, 0x02, 0xf0, 0x00, 0x7f, 0x77, 0x02, 0x80, 0x01, 0x7f, 0x75, 0x6b, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x54, 0x8a, 0x01, 0x25, 0x8a, 0x58, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x01, 0x12, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x01, 0x25, 0x8a, 0x01, 0x35, 0x8a, 0x02, 0x80, 0x01, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x35, 0x8a, 0x02, 0x98, 0x01, 0x00, 0x8a, 0x51, 0x8a]
private def mv2Fn80_c5 : Array Opcode := #[
  .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .opSplit, .opNip, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0x80, 0x01]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push (.direct 1) (ByteArray.mk #[0x38]), .opInvoke, .opSmallInt 12, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 11, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke]
private def mv2Fn80_b5 : List UInt8 := [0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x15, 0x79, 0x02, 0x08, 0x01, 0x7f, 0x77, 0x01, 0x78, 0x01, 0x38, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0x80, 0x01, 0x7f, 0x77, 0x02, 0xf0, 0x00, 0x01, 0x38, 0x8a, 0x5c, 0x79, 0x00, 0x00, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x5b, 0x79, 0x00, 0x00, 0x8a, 0x55, 0x8a, 0x58, 0x8a]
private def mv2Fn80_c6 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 8, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10]
private def mv2Fn80_b6 : List UInt8 := [0x01, 0x12, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x58, 0x79, 0x00, 0x00, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x57, 0x79, 0x00, 0x00, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x5a, 0x79, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x58, 0x8a, 0x57, 0x79, 0x00, 0x00, 0x8a, 0x5a]
private def mv2Fn80_c7 : Array Opcode := #[
  .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .push (.direct 1) (ByteArray.mk #[0x16])]
private def mv2Fn80_b7 : List UInt8 := [0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xb8, 0x02, 0x00, 0x8a, 0x01, 0x18, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x5a, 0x79, 0x01, 0x18, 0x01, 0x20, 0x8a, 0x01, 0x2b, 0x8a, 0x01, 0x30, 0x01, 0x20, 0x8a, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x01, 0x48, 0x01, 0x16]
private def mv2Fn80_c8 : Array Opcode := #[
  .opInvoke, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x20]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2b]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2a]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x16]), .opInvoke, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push (.direct 1) (ByteArray.mk #[0x16])]
private def mv2Fn80_b8 : List UInt8 := [0x8a, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x01, 0x1e, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x01, 0x60, 0x01, 0x20, 0x8a, 0x01, 0x2a, 0x8a, 0x01, 0x78, 0x01, 0x16, 0x8a, 0x01, 0x2b, 0x8a, 0x02, 0x90, 0x00, 0x01, 0x16, 0x8a, 0x01, 0x2a, 0x8a, 0x02, 0xa8, 0x00, 0x01, 0x16, 0x8a, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x02, 0x20, 0x01, 0x01, 0x16]
private def mv2Fn80_c9 : Array Opcode := #[
  .opInvoke, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 13, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15])]
private def mv2Fn80_b9 : List UInt8 := [0x8a, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x5d, 0x8a, 0x01, 0x1e, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x01, 0x21, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x21, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x51, 0x8a, 0x55, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x1c, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x15]
private def mv2Fn80_c10 : Array Opcode := #[
  .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke]
private def mv2Fn80_b10 : List UInt8 := [0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x1c, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x01, 0x18, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x18, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x56, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x58, 0x8a, 0x57, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x01, 0x32, 0x8a, 0x01, 0x18, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a]
private def mv2Fn80_c11 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x25]), .opInvoke, .opSmallInt 5, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x32]), .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 4, .push (.direct 1) (ByteArray.mk #[0x12]), .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opRot, .push (.direct 9) (ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 5, .opRoll, .push (.direct 9) (ByteArray.mk #[0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5]
private def mv2Fn80_b11 : List UInt8 := [0x01, 0x1b, 0x79, 0x02, 0xb8, 0x02, 0x00, 0x8a, 0x54, 0x01, 0x12, 0x8a, 0x55, 0x8a, 0x01, 0x25, 0x8a, 0x55, 0x8a, 0x01, 0x32, 0x8a, 0x51, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x01, 0x18, 0x79, 0x02, 0xb8, 0x02, 0x00, 0x8a, 0x54, 0x01, 0x12, 0x8a, 0x55, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x7b, 0x09, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x01, 0x1b, 0x8a, 0x55, 0x7a, 0x09, 0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55]
private def mv2Fn80_c12 : Array Opcode := #[
  .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke, .opSmallInt 7, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .push (.direct 2) (ByteArray.mk #[0x88, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xa0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opInvoke]
private def mv2Fn80_b12 : List UInt8 := [0x7a, 0x55, 0x7a, 0x51, 0x8a, 0x51, 0x8a, 0x58, 0x8a, 0x57, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x01, 0x18, 0x79, 0x02, 0x88, 0x02, 0x00, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0xa0, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x52, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x5d, 0x8a, 0x51, 0x8a, 0x55, 0x8a]
private def mv2Fn80_c13 : Array Opcode := #[
  .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x08, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 10, .opPick, .push (.direct 2) (ByteArray.mk #[0x20, 0x01]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opInvoke, .opSmallInt 6, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd0, 0x02]), .push .op0 ByteArray.empty, .opInvoke]
private def mv2Fn80_b13 : List UInt8 := [0x51, 0x8a, 0x01, 0x1c, 0x8a, 0x5a, 0x79, 0x02, 0x08, 0x01, 0x00, 0x8a, 0x52, 0x8a, 0x5a, 0x79, 0x02, 0x20, 0x01, 0x00, 0x8a, 0x52, 0x8a, 0x56, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x01, 0x1c, 0x8a, 0x56, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x51, 0x8a, 0x58, 0x8a, 0x01, 0x12, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xd0, 0x02, 0x00, 0x8a]
private def mv2Fn80_c14 : Array Opcode := #[
  .opSmallInt 1, .opInvoke, .opSmallInt 8, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 6, .opPick, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .opSplit, .opDrop, .opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSwap, .opToAltStack, .opSmallInt 2, .opRoll, .opToAltStack, .opRot, .opSmallInt 4, .opInvoke, .opSmallInt 4, .opPick, .opSmallInt 4, .opInvoke, .opSmallInt 6, .opRoll, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick]
private def mv2Fn80_b14 : List UInt8 := [0x51, 0x8a, 0x58, 0x8a, 0x6b, 0x00, 0x56, 0x79, 0x6b, 0x01, 0x12, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x6b, 0x01, 0x11, 0x79, 0x02, 0xc0, 0x00, 0x7f, 0x75, 0x6b, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6c, 0x01, 0x18, 0x7f, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x7c, 0x6b, 0x52, 0x7a, 0x6b, 0x7b, 0x54, 0x8a, 0x54, 0x79, 0x54, 0x8a, 0x56, 0x7a, 0x54, 0x8a, 0x01, 0x1c, 0x79]
private def mv2Fn80_c15 : Array Opcode := #[
  .push (.direct 2) (ByteArray.mk #[0xb8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 12, .opRoll, .opSmallInt 4, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .opFromAltStack, .opDrop, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 13, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke]
private def mv2Fn80_b15 : List UInt8 := [0x02, 0xb8, 0x02, 0x00, 0x8a, 0x5c, 0x7a, 0x54, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66, 0x6c, 0x75, 0x6c, 0x75, 0x6c, 0x75, 0x01, 0x11, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x7b, 0x51, 0x01, 0x1b, 0x8a, 0x5d, 0x79, 0x00, 0x00, 0x8a, 0x55, 0x8a]
private def mv2Fn80_c16 : Array Opcode := #[
  .opSmallInt 13, .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0xe8, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .push (.direct 2) (ByteArray.mk #[0x70, 0x02]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .push (.direct 2) (ByteArray.mk #[0xc0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1, .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .push (.direct 2) (ByteArray.mk #[0xd8, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opRot, .opSmallInt 1]
private def mv2Fn80_b16 : List UInt8 := [0x5d, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0xe8, 0x02, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x01, 0x1b, 0x79, 0x02, 0x70, 0x02, 0x00, 0x8a, 0x01, 0x1e, 0x79, 0x02, 0xc0, 0x00, 0x00, 0x8a, 0x7b, 0x51, 0x01, 0x1b, 0x8a, 0x55, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xd8, 0x00, 0x00, 0x8a, 0x01, 0x15, 0x79, 0x02, 0xd8, 0x00, 0x00, 0x8a, 0x7b, 0x51]
private def mv2Fn80_c17 : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x1b]), .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 2) (ByteArray.mk #[0xf0, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 10, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opInvoke, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 15, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opDrop, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opNip, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSplit, .opDrop, .opToAltStack, .opBegin, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 8, .opInvoke, .opFromAltStack, .opSize, .opNot, .opSwap, .opToAltStack, .opUntil]
private def mv2Fn80_b17 : List UInt8 := [0x01, 0x1b, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x01, 0x11, 0x79, 0x02, 0xf0, 0x00, 0x00, 0x8a, 0x5a, 0x79, 0x00, 0x00, 0x8a, 0x55, 0x8a, 0x58, 0x8a, 0x6b, 0x00, 0x5f, 0x01, 0x39, 0x8a, 0x75, 0x01, 0x12, 0x79, 0x01, 0x60, 0x7f, 0x77, 0x02, 0xa8, 0x00, 0x7f, 0x75, 0x6b, 0x65, 0x6c, 0x01, 0x18, 0x7f, 0x6b, 0x54, 0x8a, 0x58, 0x8a, 0x6c, 0x82, 0x91, 0x7c, 0x6b, 0x66]
private def mv2Fn80_c18 : Array Opcode := #[
  .opFromAltStack, .opDrop, .opToAltStack, .push .op0 ByteArray.empty, .opSmallInt 14, .push (.direct 1) (ByteArray.mk #[0x39]), .opInvoke, .opDrop, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 8, .opInvoke, .opToAltStack, .opSmallInt 12, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 13, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8]
private def mv2Fn80_b18 : List UInt8 := [0x6c, 0x75, 0x6b, 0x00, 0x5e, 0x01, 0x39, 0x8a, 0x75, 0x57, 0x79, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x58, 0x8a, 0x6b, 0x5c, 0x79, 0x00, 0x00, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x5d, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x5d, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x5d, 0x8a, 0x58, 0x79, 0x58]
private def mv2Fn80_c19 : Array Opcode := #[
  .opPick, .opSmallInt 8, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 11, .opPick, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 3, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 9, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opInvoke, .opSmallInt 4, .opRoll, .opDrop, .opSmallInt 3, .opRoll, .opDrop, .opSmallInt 2, .opRoll, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 9, .opInvoke, .opSmallInt 7, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty]
private def mv2Fn80_b19 : List UInt8 := [0x79, 0x58, 0x79, 0x51, 0x8a, 0x5b, 0x79, 0x5b, 0x79, 0x5b, 0x79, 0x51, 0x8a, 0x53, 0x8a, 0x53, 0x7a, 0x53, 0x7a, 0x53, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x59, 0x7a, 0x51, 0x8a, 0x53, 0x8a, 0x54, 0x7a, 0x75, 0x53, 0x7a, 0x75, 0x52, 0x7a, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x59, 0x8a, 0x57, 0x79, 0x00, 0x00]
private def mv2Fn80_c20 : Array Opcode := #[
  .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 6, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 4, .opPick, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 9, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push .op0 ByteArray.empty]
private def mv2Fn80_b20 : List UInt8 := [0x8a, 0x51, 0x8a, 0x53, 0x7a, 0x59, 0x8a, 0x01, 0x13, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x56, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x53, 0x7a, 0x59, 0x8a, 0x01, 0x14, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x54, 0x79, 0x00, 0x00, 0x8a, 0x51, 0x8a, 0x53, 0x7a, 0x59, 0x8a, 0x01, 0x12, 0x79, 0x00]
private def mv2Fn80_c21 : Array Opcode := #[
  .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .push .op0 ByteArray.empty, .opInvoke, .opSmallInt 6, .opInvoke, .opSmallInt 1, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv2Fn80_b21 : List UInt8 := [0x00, 0x8a, 0x51, 0x8a, 0x52, 0x8a, 0x01, 0x17, 0x79, 0x02, 0x90, 0x00, 0x00, 0x8a, 0x56, 0x8a, 0x51, 0x8a, 0x6b, 0x6b, 0x6b, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x75, 0x6c, 0x6c, 0x6c]
private def mv2Fn80_t0_0 : Array Opcode := mv2Fn80_c0 ++ mv2Fn80_c1
private def mv2Fn80_t0_1 : Array Opcode := mv2Fn80_c2 ++ mv2Fn80_c3
private def mv2Fn80_t0_2 : Array Opcode := mv2Fn80_c4 ++ mv2Fn80_c5
private def mv2Fn80_t0_3 : Array Opcode := mv2Fn80_c6 ++ mv2Fn80_c7
private def mv2Fn80_t0_4 : Array Opcode := mv2Fn80_c8 ++ mv2Fn80_c9
private def mv2Fn80_t0_5 : Array Opcode := mv2Fn80_c10 ++ mv2Fn80_c11
private def mv2Fn80_t0_6 : Array Opcode := mv2Fn80_c12 ++ mv2Fn80_c13
private def mv2Fn80_t0_7 : Array Opcode := mv2Fn80_c14 ++ mv2Fn80_c15
private def mv2Fn80_t0_8 : Array Opcode := mv2Fn80_c16 ++ mv2Fn80_c17
private def mv2Fn80_t0_9 : Array Opcode := mv2Fn80_c18 ++ mv2Fn80_c19
private def mv2Fn80_t0_10 : Array Opcode := mv2Fn80_c20 ++ mv2Fn80_c21
private def mv2Fn80_t1_0 : Array Opcode := mv2Fn80_t0_0 ++ mv2Fn80_t0_1
private def mv2Fn80_t1_1 : Array Opcode := mv2Fn80_t0_2 ++ mv2Fn80_t0_3
private def mv2Fn80_t1_2 : Array Opcode := mv2Fn80_t0_4 ++ mv2Fn80_t0_5
private def mv2Fn80_t1_3 : Array Opcode := mv2Fn80_t0_6 ++ mv2Fn80_t0_7
private def mv2Fn80_t1_4 : Array Opcode := mv2Fn80_t0_8 ++ mv2Fn80_t0_9
private def mv2Fn80_t2_0 : Array Opcode := mv2Fn80_t1_0 ++ mv2Fn80_t1_1
private def mv2Fn80_t2_1 : Array Opcode := mv2Fn80_t1_2 ++ mv2Fn80_t1_3
private def mv2Fn80_t2_2 : Array Opcode := mv2Fn80_t1_4 ++ mv2Fn80_t0_10
private def mv2Fn80_t3_0 : Array Opcode := mv2Fn80_t2_0 ++ mv2Fn80_t2_1
def mv2FnOps_80 : Array Opcode := mv2Fn80_t3_0 ++ mv2Fn80_t2_2

set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_80 : decodeBytecode mv2FnBody_80 = some mv2FnOps_80 := by
  apply decode_of_chunks_eq mv2FnBody_80 mv2FnOps_80
    [mv2Fn80_b0, mv2Fn80_b1, mv2Fn80_b2, mv2Fn80_b3, mv2Fn80_b4, mv2Fn80_b5, mv2Fn80_b6, mv2Fn80_b7, mv2Fn80_b8, mv2Fn80_b9, mv2Fn80_b10, mv2Fn80_b11, mv2Fn80_b12, mv2Fn80_b13, mv2Fn80_b14, mv2Fn80_b15, mv2Fn80_b16, mv2Fn80_b17, mv2Fn80_b18, mv2Fn80_b19, mv2Fn80_b20, mv2Fn80_b21]
    [mv2Fn80_c0, mv2Fn80_c1, mv2Fn80_c2, mv2Fn80_c3, mv2Fn80_c4, mv2Fn80_c5, mv2Fn80_c6, mv2Fn80_c7, mv2Fn80_c8, mv2Fn80_c9, mv2Fn80_c10, mv2Fn80_c11, mv2Fn80_c12, mv2Fn80_c13, mv2Fn80_c14, mv2Fn80_c15, mv2Fn80_c16, mv2Fn80_c17, mv2Fn80_c18, mv2Fn80_c19, mv2Fn80_c20, mv2Fn80_c21]
  · decide
  · simp only [mv2Fn80_t0_0, mv2Fn80_t0_1, mv2Fn80_t0_2, mv2Fn80_t0_3, mv2Fn80_t0_4, mv2Fn80_t0_5, mv2Fn80_t0_6, mv2Fn80_t0_7, mv2Fn80_t0_8, mv2Fn80_t0_9, mv2Fn80_t0_10, mv2Fn80_t1_0, mv2Fn80_t1_1, mv2Fn80_t1_2, mv2Fn80_t1_3, mv2Fn80_t1_4, mv2Fn80_t2_0, mv2Fn80_t2_1, mv2Fn80_t2_2, mv2Fn80_t3_0, mv2FnOps_80, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mv2Fn80_sz_c0 : mv2Fn80_c0.size = 50 := rfl
private theorem mv2Fn80_sz_c1 : mv2Fn80_c1.size = 50 := rfl
private theorem mv2Fn80_sz_c2 : mv2Fn80_c2.size = 50 := rfl
private theorem mv2Fn80_sz_c3 : mv2Fn80_c3.size = 50 := rfl
private theorem mv2Fn80_sz_c4 : mv2Fn80_c4.size = 50 := rfl
private theorem mv2Fn80_sz_c5 : mv2Fn80_c5.size = 50 := rfl
private theorem mv2Fn80_sz_c6 : mv2Fn80_c6.size = 50 := rfl
private theorem mv2Fn80_sz_c7 : mv2Fn80_c7.size = 50 := rfl
private theorem mv2Fn80_sz_c8 : mv2Fn80_c8.size = 50 := rfl
private theorem mv2Fn80_sz_c9 : mv2Fn80_c9.size = 50 := rfl
private theorem mv2Fn80_sz_c10 : mv2Fn80_c10.size = 50 := rfl
private theorem mv2Fn80_sz_c11 : mv2Fn80_c11.size = 50 := rfl
private theorem mv2Fn80_sz_c12 : mv2Fn80_c12.size = 50 := rfl
private theorem mv2Fn80_sz_c13 : mv2Fn80_c13.size = 50 := rfl
private theorem mv2Fn80_sz_c14 : mv2Fn80_c14.size = 50 := rfl
private theorem mv2Fn80_sz_c15 : mv2Fn80_c15.size = 50 := rfl
private theorem mv2Fn80_sz_c16 : mv2Fn80_c16.size = 50 := rfl
private theorem mv2Fn80_sz_c17 : mv2Fn80_c17.size = 50 := rfl
private theorem mv2Fn80_sz_c18 : mv2Fn80_c18.size = 50 := rfl
private theorem mv2Fn80_sz_c19 : mv2Fn80_c19.size = 50 := rfl
private theorem mv2Fn80_sz_c20 : mv2Fn80_c20.size = 50 := rfl
private theorem mv2Fn80_sz_c21 : mv2Fn80_c21.size = 42 := rfl
private theorem mv2Fn80_sz_mv2Fn80_t0_0 : mv2Fn80_t0_0.size = 100 := by simp [mv2Fn80_t0_0, Array.size_append, mv2Fn80_sz_c0, mv2Fn80_sz_c1]
private theorem mv2Fn80_sz_mv2Fn80_t0_1 : mv2Fn80_t0_1.size = 100 := by simp [mv2Fn80_t0_1, Array.size_append, mv2Fn80_sz_c2, mv2Fn80_sz_c3]
private theorem mv2Fn80_sz_mv2Fn80_t0_2 : mv2Fn80_t0_2.size = 100 := by simp [mv2Fn80_t0_2, Array.size_append, mv2Fn80_sz_c4, mv2Fn80_sz_c5]
private theorem mv2Fn80_sz_mv2Fn80_t0_3 : mv2Fn80_t0_3.size = 100 := by simp [mv2Fn80_t0_3, Array.size_append, mv2Fn80_sz_c6, mv2Fn80_sz_c7]
private theorem mv2Fn80_sz_mv2Fn80_t0_4 : mv2Fn80_t0_4.size = 100 := by simp [mv2Fn80_t0_4, Array.size_append, mv2Fn80_sz_c8, mv2Fn80_sz_c9]
private theorem mv2Fn80_sz_mv2Fn80_t0_5 : mv2Fn80_t0_5.size = 100 := by simp [mv2Fn80_t0_5, Array.size_append, mv2Fn80_sz_c10, mv2Fn80_sz_c11]
private theorem mv2Fn80_sz_mv2Fn80_t0_6 : mv2Fn80_t0_6.size = 100 := by simp [mv2Fn80_t0_6, Array.size_append, mv2Fn80_sz_c12, mv2Fn80_sz_c13]
private theorem mv2Fn80_sz_mv2Fn80_t0_7 : mv2Fn80_t0_7.size = 100 := by simp [mv2Fn80_t0_7, Array.size_append, mv2Fn80_sz_c14, mv2Fn80_sz_c15]
private theorem mv2Fn80_sz_mv2Fn80_t0_8 : mv2Fn80_t0_8.size = 100 := by simp [mv2Fn80_t0_8, Array.size_append, mv2Fn80_sz_c16, mv2Fn80_sz_c17]
private theorem mv2Fn80_sz_mv2Fn80_t0_9 : mv2Fn80_t0_9.size = 100 := by simp [mv2Fn80_t0_9, Array.size_append, mv2Fn80_sz_c18, mv2Fn80_sz_c19]
private theorem mv2Fn80_sz_mv2Fn80_t0_10 : mv2Fn80_t0_10.size = 92 := by simp [mv2Fn80_t0_10, Array.size_append, mv2Fn80_sz_c20, mv2Fn80_sz_c21]
private theorem mv2Fn80_sz_mv2Fn80_t1_0 : mv2Fn80_t1_0.size = 200 := by simp [mv2Fn80_t1_0, Array.size_append, mv2Fn80_sz_mv2Fn80_t0_0, mv2Fn80_sz_mv2Fn80_t0_1]
private theorem mv2Fn80_sz_mv2Fn80_t1_1 : mv2Fn80_t1_1.size = 200 := by simp [mv2Fn80_t1_1, Array.size_append, mv2Fn80_sz_mv2Fn80_t0_2, mv2Fn80_sz_mv2Fn80_t0_3]
private theorem mv2Fn80_sz_mv2Fn80_t1_2 : mv2Fn80_t1_2.size = 200 := by simp [mv2Fn80_t1_2, Array.size_append, mv2Fn80_sz_mv2Fn80_t0_4, mv2Fn80_sz_mv2Fn80_t0_5]
private theorem mv2Fn80_sz_mv2Fn80_t1_3 : mv2Fn80_t1_3.size = 200 := by simp [mv2Fn80_t1_3, Array.size_append, mv2Fn80_sz_mv2Fn80_t0_6, mv2Fn80_sz_mv2Fn80_t0_7]
private theorem mv2Fn80_sz_mv2Fn80_t1_4 : mv2Fn80_t1_4.size = 200 := by simp [mv2Fn80_t1_4, Array.size_append, mv2Fn80_sz_mv2Fn80_t0_8, mv2Fn80_sz_mv2Fn80_t0_9]
private theorem mv2Fn80_sz_mv2Fn80_t2_0 : mv2Fn80_t2_0.size = 400 := by simp [mv2Fn80_t2_0, Array.size_append, mv2Fn80_sz_mv2Fn80_t1_0, mv2Fn80_sz_mv2Fn80_t1_1]
private theorem mv2Fn80_sz_mv2Fn80_t2_1 : mv2Fn80_t2_1.size = 400 := by simp [mv2Fn80_t2_1, Array.size_append, mv2Fn80_sz_mv2Fn80_t1_2, mv2Fn80_sz_mv2Fn80_t1_3]
private theorem mv2Fn80_sz_mv2Fn80_t2_2 : mv2Fn80_t2_2.size = 292 := by simp [mv2Fn80_t2_2, Array.size_append, mv2Fn80_sz_mv2Fn80_t1_4, mv2Fn80_sz_mv2Fn80_t0_10]
private theorem mv2Fn80_sz_mv2Fn80_t3_0 : mv2Fn80_t3_0.size = 800 := by simp [mv2Fn80_t3_0, Array.size_append, mv2Fn80_sz_mv2Fn80_t2_0, mv2Fn80_sz_mv2Fn80_t2_1]
private theorem mv2FnOps_80_size : mv2FnOps_80.size = 1092 := by simp [mv2FnOps_80, Array.size_append, mv2Fn80_sz_mv2Fn80_t3_0, mv2Fn80_sz_mv2Fn80_t2_2]

private theorem mv2Fn80_op_c0 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c0[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  unfold mv2Fn80_t1_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_0]; omega)]
  unfold mv2Fn80_t0_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c0]; omega)]
private theorem mv2Fn80_op_c1 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[50 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c1[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  unfold mv2Fn80_t1_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_0]; omega)]
  unfold mv2Fn80_t0_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c0]; omega)]
  simp only [mv2Fn80_sz_c0, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c2 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[100 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c2[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  unfold mv2Fn80_t1_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_0, show 100 + i - 100 = i by omega]
  unfold mv2Fn80_t0_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c2]; omega)]
private theorem mv2Fn80_op_c3 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[150 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c3[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  unfold mv2Fn80_t1_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_0, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn80_t0_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c2]; omega)]
  simp only [mv2Fn80_sz_c2, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c4 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[200 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c4[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_0, show 200 + i - 200 = i by omega]
  unfold mv2Fn80_t1_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_2]; omega)]
  unfold mv2Fn80_t0_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c4]; omega)]
private theorem mv2Fn80_op_c5 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[250 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c5[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_0, show 250 + i - 200 = 50 + i by omega]
  unfold mv2Fn80_t1_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_2]; omega)]
  unfold mv2Fn80_t0_2
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c4]; omega)]
  simp only [mv2Fn80_sz_c4, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c6 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[300 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c6[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_0, show 300 + i - 200 = 100 + i by omega]
  unfold mv2Fn80_t1_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_2]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_2, show 100 + i - 100 = i by omega]
  unfold mv2Fn80_t0_3
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c6]; omega)]
private theorem mv2Fn80_op_c7 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[350 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c7[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  unfold mv2Fn80_t2_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_0, show 350 + i - 200 = 150 + i by omega]
  unfold mv2Fn80_t1_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_2]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_2, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn80_t0_3
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c6]; omega)]
  simp only [mv2Fn80_sz_c6, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c8 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[400 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c8[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 400 + i - 400 = i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  unfold mv2Fn80_t1_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_4]; omega)]
  unfold mv2Fn80_t0_4
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c8]; omega)]
private theorem mv2Fn80_op_c9 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[450 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c9[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 450 + i - 400 = 50 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  unfold mv2Fn80_t1_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_4]; omega)]
  unfold mv2Fn80_t0_4
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c8]; omega)]
  simp only [mv2Fn80_sz_c8, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c10 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[500 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c10[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 500 + i - 400 = 100 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  unfold mv2Fn80_t1_2
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_4]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_4, show 100 + i - 100 = i by omega]
  unfold mv2Fn80_t0_5
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c10]; omega)]
private theorem mv2Fn80_op_c11 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[550 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c11[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 550 + i - 400 = 150 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  unfold mv2Fn80_t1_2
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_4]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_4, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn80_t0_5
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c10]; omega)]
  simp only [mv2Fn80_sz_c10, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c12 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[600 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c12[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 600 + i - 400 = 200 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_2, show 200 + i - 200 = i by omega]
  unfold mv2Fn80_t1_3
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_6]; omega)]
  unfold mv2Fn80_t0_6
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c12]; omega)]
private theorem mv2Fn80_op_c13 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[650 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c13[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 650 + i - 400 = 250 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_2, show 250 + i - 200 = 50 + i by omega]
  unfold mv2Fn80_t1_3
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_6]; omega)]
  unfold mv2Fn80_t0_6
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c12]; omega)]
  simp only [mv2Fn80_sz_c12, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c14 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[700 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c14[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 700 + i - 400 = 300 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_2, show 300 + i - 200 = 100 + i by omega]
  unfold mv2Fn80_t1_3
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_6]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_6, show 100 + i - 100 = i by omega]
  unfold mv2Fn80_t0_7
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c14]; omega)]
private theorem mv2Fn80_op_c15 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[750 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c15[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  unfold mv2Fn80_t3_0
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t2_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t2_0, show 750 + i - 400 = 350 + i by omega]
  unfold mv2Fn80_t2_1
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_2]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_2, show 350 + i - 200 = 150 + i by omega]
  unfold mv2Fn80_t1_3
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_6]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_6, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn80_t0_7
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c14]; omega)]
  simp only [mv2Fn80_sz_c14, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c16 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[800 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c16[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t3_0, show 800 + i - 800 = i by omega]
  unfold mv2Fn80_t2_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_4]; omega)]
  unfold mv2Fn80_t1_4
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_8]; omega)]
  unfold mv2Fn80_t0_8
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c16]; omega)]
private theorem mv2Fn80_op_c17 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[850 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c17[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t3_0, show 850 + i - 800 = 50 + i by omega]
  unfold mv2Fn80_t2_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_4]; omega)]
  unfold mv2Fn80_t1_4
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t0_8]; omega)]
  unfold mv2Fn80_t0_8
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c16]; omega)]
  simp only [mv2Fn80_sz_c16, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c18 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[900 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c18[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t3_0, show 900 + i - 800 = 100 + i by omega]
  unfold mv2Fn80_t2_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_4]; omega)]
  unfold mv2Fn80_t1_4
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_8]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_8, show 100 + i - 100 = i by omega]
  unfold mv2Fn80_t0_9
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c18]; omega)]
private theorem mv2Fn80_op_c19 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[950 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c19[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t3_0, show 950 + i - 800 = 150 + i by omega]
  unfold mv2Fn80_t2_2
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_mv2Fn80_t1_4]; omega)]
  unfold mv2Fn80_t1_4
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t0_8]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t0_8, show 150 + i - 100 = 50 + i by omega]
  unfold mv2Fn80_t0_9
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c18]; omega)]
  simp only [mv2Fn80_sz_c18, show 50 + i - 50 = i by omega]
private theorem mv2Fn80_op_c20 (i : Nat) (hi : i < 50) :
    mv2FnOps_80[1000 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c20[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t3_0, show 1000 + i - 800 = 200 + i by omega]
  unfold mv2Fn80_t2_2
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_4]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_4, show 200 + i - 200 = i by omega]
  unfold mv2Fn80_t0_10
  rw [Array.getElem_append_left (by rw [mv2Fn80_sz_c20]; omega)]
private theorem mv2Fn80_op_c21 (i : Nat) (hi : i < 42) :
    mv2FnOps_80[1050 + i]'(by rw [mv2FnOps_80_size]; omega) = mv2Fn80_c21[i]'hi := by
  unfold mv2FnOps_80
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t3_0]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t3_0, show 1050 + i - 800 = 250 + i by omega]
  unfold mv2Fn80_t2_2
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_mv2Fn80_t1_4]; omega)]
  simp only [mv2Fn80_sz_mv2Fn80_t1_4, show 250 + i - 200 = 50 + i by omega]
  unfold mv2Fn80_t0_10
  rw [Array.getElem_append_right (by rw [mv2Fn80_sz_c20]; omega)]
  simp only [mv2Fn80_sz_c20, show 50 + i - 50 = i by omega]


/-! ## Section 2: Pure Algebraic & Hoare Step Helpers -/

private theorem air_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_28 : ByteArray.mk #[0x1c] = encodeScriptNum (Int.ofNat 28) :=
  (encodeScriptNum_of_pos_bytes 28 [0x1c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_38 : ByteArray.mk #[0x26] = encodeScriptNum (Int.ofNat 38) :=
  (encodeScriptNum_of_pos_bytes 38 [0x26] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum (Int.ofNat 120) :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
  (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum (Int.ofNat 168) :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_192 : ByteArray.mk #[0xc0, 0x00] = encodeScriptNum (Int.ofNat 192) :=
  (encodeScriptNum_of_pos_bytes 192 [0xc0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_240 : ByteArray.mk #[0xf0, 0x00] = encodeScriptNum (Int.ofNat 240) :=
  (encodeScriptNum_of_pos_bytes 240 [0xf0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_264 : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_480 : ByteArray.mk #[0xe0, 0x01] = encodeScriptNum (Int.ofNat 480) :=
  (encodeScriptNum_of_pos_bytes 480 [0xe0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_552 : ByteArray.mk #[0x28, 0x02] = encodeScriptNum (Int.ofNat 552) :=
  (encodeScriptNum_of_pos_bytes 552 [0x28, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_696 : ByteArray.mk #[0xb8, 0x02] = encodeScriptNum (Int.ofNat 696) :=
  (encodeScriptNum_of_pos_bytes 696 [0xb8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_744 : ByteArray.mk #[0xe8, 0x02] = encodeScriptNum (Int.ofNat 744) :=
  (encodeScriptNum_of_pos_bytes 744 [0xe8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_408 : ByteArray.mk #[0x98, 0x01] = encodeScriptNum (Int.ofNat 408) :=
  (encodeScriptNum_of_pos_bytes 408 [0x98, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_21 : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_624 : ByteArray.mk #[0x70, 0x02] = encodeScriptNum (Int.ofNat 624) :=
  (encodeScriptNum_of_pos_bytes 624 [0x70, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_648 : ByteArray.mk #[0x88, 0x02] = encodeScriptNum (Int.ofNat 648) :=
  (encodeScriptNum_of_pos_bytes 648 [0x88, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_672 : ByteArray.mk #[0xa0, 0x02] = encodeScriptNum (Int.ofNat 672) :=
  (encodeScriptNum_of_pos_bytes 672 [0xa0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_30 : ByteArray.mk #[0x1e] = encodeScriptNum (Int.ofNat 30) :=
  (encodeScriptNum_of_pos_bytes 30 [0x1e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_288 : ByteArray.mk #[0x20, 0x01] = encodeScriptNum (Int.ofNat 288) :=
  (encodeScriptNum_of_pos_bytes 288 [0x20, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_720 : ByteArray.mk #[0xd0, 0x02] = encodeScriptNum (Int.ofNat 720) :=
  (encodeScriptNum_of_pos_bytes 720 [0xd0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_33 : ByteArray.mk #[0x21] = encodeScriptNum (Int.ofNat 33) :=
  (encodeScriptNum_of_pos_bytes 33 [0x21] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_27 : ByteArray.mk #[0x1b] = encodeScriptNum (Int.ofNat 27) :=
  (encodeScriptNum_of_pos_bytes 27 [0x1b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_216 : ByteArray.mk #[0xd8, 0x00] = encodeScriptNum (Int.ofNat 216) :=
  (encodeScriptNum_of_pos_bytes 216 [0xd8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_19 : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem air_enc_23 : ByteArray.mk #[0x17] = encodeScriptNum (Int.ofNat 23) :=
  (encodeScriptNum_of_pos_bytes 23 [0x17] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem air_pGoldilocksBytes_eq : pGoldilocksBytes = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes PNat [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem air_pMinus2_eq : ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 2) :=
  (encodeScriptNum_of_pos_bytes (PNat - 2) [0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem air_pMinus3_eq : ByteArray.mk #[0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum (P - 3) :=
  (encodeScriptNum_of_pos_bytes (PNat - 3) [0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem air_fitsNum_P : FitsNum P :=
  fitsNum_of_nonneg_lt (bound := P + 1) (by decide) (by decide) (by decide)

private theorem air_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

private theorem air_ef3_scale_canon (a : EF3) (s : Int) : (EF3.scale a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem air_ef3SubBase_canon (a : EF3) (s : Int) : (ef3SubBase a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem air_ef3AddBase_canon (a : EF3) (s : Int) : (ef3AddBase a s).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem air_unpack17_canon (w : Int) : (unpack17 w).canonical :=
  ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
   ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem air_packedBound_zero : PackedBound (4 * PNat ^ 2) 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

private theorem air_packedBound_one : PackedBound 1 0 :=
  ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

private theorem air_unpack17_zero : unpack17 0 = EF3.zero := by
  have h := unpack17_of_packed (x0 := 0) (x1 := 0) (x2 := 0) (by decide) (by decide) (by decide)
  simpa [EF3.zero] using h

private theorem air_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (h1 : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (h2 : fnLookup miniVmV2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [h1]; exact mv2FnLookup_of_hasTable htbl h2

private theorem air_enc_small : ∀ (n : Nat), 1 ≤ n → n ≤ 16 →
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

private theorem air_ba_extract_full (bs : ByteArray) (n : Nat) (h : bs.size = n) :
    bs.extract 0 n = bs := by
  apply ba_ext; rw [ba_data_extract bs 0 n (by omega)]
  apply Array.ext
  · simp [Array.size_extract]; change min n bs.size = bs.size; omega
  · intro k hk1 hk2; rw [Array.getElem_extract]; simp only [Nat.zero_add]

private theorem air_decodeEF3List_getD (bs : ByteArray) (n i : Nat) (hi : i < n) :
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

private theorem air_ef3_zero_add (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  cases a; dsimp only [EF3.add, EF3.zero, fAdd, EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.zero_add, Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2,
             Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem air_ef3_add_zero (a : EF3) (ha : a.canonical) : EF3.add a EF3.zero = a := by
  unfold EF3.add fAdd; simp only [EF3.zero, Int.add_zero]
  cases a; dsimp only [EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem air_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [Int.add_comm]

private theorem air_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  cases a; cases b; cases c; unfold EF3.add fAdd
  congr 1 <;> simp only [Int.add_emod_emod, Int.emod_add_emod, Int.add_assoc]

private theorem air_ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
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

private theorem air_ef3_mul_one (a : EF3) (ha : a.canonical) : EF3.mul a EF3.one = a := by
  cases a; unfold EF3.mul EF3.one; dsimp only [EF3.canonical, FpCanon] at ha ⊢
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add,
             Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2,
             Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2]

private theorem air_ef3_one_mul (a : EF3) (ha : a.canonical) : EF3.mul EF3.one a = a := by
  rw [air_ef3_mul_comm]; exact air_ef3_mul_one a ha

private theorem air_ef3_mul_zero (a : EF3) : EF3.mul a EF3.zero = EF3.zero := by
  cases a; unfold EF3.mul EF3.zero; simp

private theorem air_ef3_zero_mul (a : EF3) : EF3.mul EF3.zero a = EF3.zero := by
  rw [air_ef3_mul_comm]; exact air_ef3_mul_zero a

private theorem air_int_add_mod_l (x y : Int) : (x % P + y) % P = (x + y) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem air_int_add_mod_r (x y : Int) : (x + y % P) % P = (x + y) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
private theorem air_int_mul_mod_l (x y : Int) : (x % P * y) % P = (x * y) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
private theorem air_int_mul_mod_r (x y : Int) : (x * (y % P)) % P = (x * y) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
private theorem air_int_add_mod_congr {x1 x2 y1 y2 : Int} (h1 : x1 % P = y1 % P) (h2 : x2 % P = y2 % P) :
    (x1 + x2) % P = (y1 + y2) % P := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]
private theorem air_int_mul7_mod_congr {x y : Int} (h : x % P = y % P) :
    (7 * x) % P = (7 * y) % P := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

private theorem air_ef3_mul_add (a b c : EF3) : EF3.mul a (EF3.add b c) = EF3.add (EF3.mul a b) (EF3.mul a c) := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  cases c with | mk c0 c1 c2 =>
  unfold EF3.mul EF3.add fAdd
  have stripM : ∀ u v : Int, (u % P + v % P) % P = (u + v) % P := fun u v => by
    rw [air_int_add_mod_l, air_int_add_mod_r]
  congr 1
  · rw [stripM]
    refine (air_int_add_mod_congr (air_int_mul_mod_r _ _)
      (air_int_mul7_mod_congr (air_int_add_mod_congr (air_int_mul_mod_r _ _) (air_int_mul_mod_r _ _)))).trans ?_
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega
  · rw [stripM]
    refine (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_r _ _) (air_int_mul_mod_r _ _))
      (air_int_mul7_mod_congr (air_int_mul_mod_r _ _))).trans ?_
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega
  · rw [stripM]
    refine (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_r _ _) (air_int_mul_mod_r _ _))
      (air_int_mul_mod_r _ _)).trans ?_
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega

private theorem air_ef3_add_mul (a b c : EF3) : EF3.mul (EF3.add a b) c = EF3.add (EF3.mul a c) (EF3.mul b c) := by
  rw [air_ef3_mul_comm, air_ef3_mul_add, air_ef3_mul_comm c a, air_ef3_mul_comm c b]

private theorem air_ef3_mul_assoc (a b c : EF3) : EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  cases c with | mk c0 c1 c2 =>
  unfold EF3.mul
  have hc7 : ∀ u v : Int, u * (7 * v) = 7 * (u * v) := fun u v => by
    rw [← Int.mul_assoc, Int.mul_comm u 7, Int.mul_assoc]
  have hc7' : ∀ u v : Int, (7 * u) * v = 7 * (u * v) := fun u v => Int.mul_assoc 7 u v
  congr 1
  · refine (air_int_add_mod_congr (air_int_mul_mod_l _ _)
      (air_int_mul7_mod_congr (air_int_add_mod_congr (air_int_mul_mod_l _ _) (air_int_mul_mod_l _ _)))).trans ?_
    refine Eq.trans ?_ (air_int_add_mod_congr (air_int_mul_mod_r _ _)
      (air_int_mul7_mod_congr (air_int_add_mod_congr (air_int_mul_mod_r _ _) (air_int_mul_mod_r _ _)))).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega
  · refine (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_l _ _) (air_int_mul_mod_l _ _))
      (air_int_mul7_mod_congr (air_int_mul_mod_l _ _))).trans ?_
    refine Eq.trans ?_ (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_r _ _) (air_int_mul_mod_r _ _))
      (air_int_mul7_mod_congr (air_int_mul_mod_r _ _))).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega
  · refine (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_l _ _) (air_int_mul_mod_l _ _))
      (air_int_mul_mod_l _ _)).trans ?_
    refine Eq.trans ?_ (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_r _ _) (air_int_mul_mod_r _ _))
      (air_int_mul_mod_r _ _)).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega

private theorem air_foldl_ef3_add_rev {α : Type} (f : α → EF3) (hf : ∀ x, (f x).canonical) :
    ∀ (xs : List α), xs.reverse.foldl (fun a x => EF3.add a (f x)) EF3.zero =
      xs.foldl (fun a x => EF3.add a (f x)) EF3.zero := by
  have hshift : ∀ (l : List α) (acc : EF3), acc.canonical →
      l.foldl (fun a x => EF3.add a (f x)) acc = EF3.add acc (l.foldl (fun a x => EF3.add a (f x)) EF3.zero) := by
    intro l; induction l with
    | nil => intro acc ha; simp only [List.foldl_nil]; rw [air_ef3_add_zero _ ha]
    | cons x xs ih =>
      intro acc ha; simp only [List.foldl_cons]
      rw [ih _ (mv2_ef3_add_canon _ _), ih _ (mv2_ef3_add_canon _ _), air_ef3_zero_add _ (hf x), air_ef3_add_assoc]
  intro xs; induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih, air_ef3_zero_add _ (hf x), hshift xs (f x) (hf x), air_ef3_add_comm]

/-! ### Packed Horner Accumulator Abstraction (`airAccStep`) -/

private noncomputable def airAccStep (alpha c : EF3) (acc : Int) : Int :=
  mulCol17Pk (colsk alpha) (unpack17 acc) + pack17 c

private theorem airAccStep_bound {alpha c : EF3} {acc : Int}
    (ha : alpha.canonical) (hc : c.canonical) (_hacc : PackedBound (4 * PNat ^ 2) acc) :
    PackedBound (4 * PNat ^ 2) (airAccStep alpha c acc) := by
  have h1 := mv2_mulCol17Pk_packedBound alpha (unpack17 acc) ha (air_unpack17_canon acc)
  have h2 := pack17_packedBound c hc
  refine packedBound_mono (by decide : 3 * PNat * PNat + PNat ≤ 4 * PNat ^ 2) (mv2_packedBound_add h1 h2)

private theorem airAccStep_unpack {alpha c : EF3} {acc : Int}
    (ha : alpha.canonical) (hc : c.canonical) :
    unpack17 (airAccStep alpha c acc) = EF3.add (EF3.mul alpha (unpack17 acc)) c := by
  have h1 := mv2_mulCol17Pk_packedBound alpha (unpack17 acc) ha (air_unpack17_canon acc)
  have h2 := pack17_packedBound c hc
  have h17 : 3 * PNat * PNat + PNat < 256 ^ 17 := by decide
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hxe⟩ := h1
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, hye⟩ := h2
  have hsum : airAccStep alpha c acc =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    unfold airAccStep; rw [hxe, hye]
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]; omega
  have hu1 : unpack17 (mulCol17Pk (colsk alpha) (unpack17 acc)) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hxe]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hu2 : unpack17 (pack17 c) = ⟨Int.ofNat y0 % P, Int.ofNat y1 % P, Int.ofNat y2 % P⟩ := by
    rw [hye]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega)]
  rw [← unpack17_mulCol17Pk alpha (unpack17 acc) ha (air_unpack17_canon acc),
      ← unpack17_pack17 c hc, hu1, hu2]
  unfold EF3.add fAdd
  congr 1 <;> simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.add_emod_emod, Int.emod_add_emod]

private theorem air_ef3Horner_foldl (alpha : EF3) (ha : alpha.canonical) (cs : List EF3)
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
    rw [hU, airAccStep_unpack ha hc, air_ef3_mul_comm alpha (unpack17 acc)]

private def airEf3Pow (alpha : EF3) : Nat → EF3
  | 0 => EF3.one
  | n + 1 => EF3.mul (airEf3Pow alpha n) alpha

private theorem air_ef3Horner_shift (alpha : EF3) (ha : alpha.canonical) :
    ∀ (cs : List EF3) (init : EF3), init.canonical →
      cs.foldl (fun a c => EF3.add (EF3.mul a alpha) c) init =
        EF3.add (EF3.mul init (airEf3Pow alpha cs.length)) (ef3Horner alpha cs) := by
  have hpow : ∀ n, EF3.mul alpha (airEf3Pow alpha n) = airEf3Pow alpha (n + 1) := by
    intro n; induction n with
    | zero => simp only [airEf3Pow, air_ef3_mul_one _ ha, air_ef3_one_mul _ ha]
    | succ m ihm =>
      change EF3.mul alpha (EF3.mul (airEf3Pow alpha m) alpha) = EF3.mul (airEf3Pow alpha (m + 1)) alpha
      rw [← air_ef3_mul_assoc, ihm]
  intro cs; induction cs with
  | nil =>
    intro init hi
    simp only [List.foldl_nil, List.length_nil, airEf3Pow, ef3Horner, air_ef3_mul_one _ hi, air_ef3_add_zero _ hi]
  | cons c tl ih =>
    intro init hi
    simp only [ef3Horner, List.foldl_cons, List.length_cons]
    rw [ih _ (mv2_ef3_add_canon _ _), ih _ (mv2_ef3_add_canon _ _)]
    rw [air_ef3_zero_mul, air_ef3_add_mul, air_ef3_add_mul, air_ef3_zero_mul,
        air_ef3_zero_add _ (mv2_ef3_mul_canon _ _), air_ef3_mul_assoc, hpow tl.length, air_ef3_add_assoc]

private theorem air_ef3Horner_append (alpha : EF3) (ha : alpha.canonical) (xs ys : List EF3) :
    ef3Horner alpha (xs ++ ys) =
      EF3.add (EF3.mul (ef3Horner alpha xs) (airEf3Pow alpha ys.length)) (ef3Horner alpha ys) := by
  have hxsC : (ef3Horner alpha xs).canonical := by
    have hgen : ∀ (l : List EF3) (acc : EF3), acc.canonical → (l.foldl (fun a c => EF3.add (EF3.mul a alpha) c) acc).canonical := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons _ tl ih => intro acc _; exact ih _ (mv2_ef3_add_canon _ _)
    exact hgen xs EF3.zero mv2_ef3_zero_canon
  unfold ef3Horner; rw [List.foldl_append]
  exact air_ef3Horner_shift alpha ha ys _ hxsC

private theorem air_ef3Horner_gated (alpha g : EF3) (cs : List EF3) :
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
        rw [air_ef3_add_mul, air_ef3_mul_comm g c, air_ef3_mul_assoc, air_ef3_mul_comm g alpha, ← air_ef3_mul_assoc]
      rw [hstep]; exact ih _
  unfold ef3Horner
  have hz : EF3.zero = EF3.mul EF3.zero g := (air_ef3_zero_mul g).symm
  rw [← hgen cs EF3.zero, ← hz]

private theorem air_pow5 (alpha : EF3) (ha : alpha.canonical) :
    EF3.mul (EF3.sq (EF3.sq alpha)) alpha = airEf3Pow alpha 5 := by
  simp only [airEf3Pow, EF3.sq, air_ef3_one_mul _ ha, air_ef3_mul_assoc]

private theorem air_pow11 (alpha : EF3) (ha : alpha.canonical) :
    EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha = airEf3Pow alpha 11 := by
  simp only [airEf3Pow, EF3.sq, air_ef3_one_mul _ ha, air_ef3_mul_assoc]

/-! ### `expandEqBitsEF3` ↔ `eqTensorEF3` & `expandEqBytesSpec` & Weighted Sum Bounds -/

private theorem air_ef3_sub_eq_add_neg (x y : EF3) (hx : x.canonical) :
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
    refine (air_int_add_mod_congr (air_int_mul_mod_l _ _)
      (air_int_mul7_mod_congr (air_int_add_mod_congr (air_int_mul_mod_l _ _) (air_int_mul_mod_l _ _)))).trans ?_
    rw [show (1 - y0 + P) * x0 + 7 * ((0 - y1 + P) * x2 + (0 - y2 + P) * x1) =
             (x0 - (y0 * x0 + 7 * (y1 * x2 + y2 * x1))) + P * (x0 + 7 * (x2 + x1)) by
        have hc7P : ∀ u : Int, P * (7 * u) = 7 * (P * u) := fun u => by rw [← Int.mul_assoc, Int.mul_comm P 7, Int.mul_assoc]
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul, hc7P]; omega]
    rw [Int.add_mul_emod_self_left]
  · rw [hsub]
    refine (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_l _ _) (air_int_mul_mod_l _ _))
      (air_int_mul7_mod_congr (air_int_mul_mod_l _ _))).trans ?_
    rw [show (1 - y0 + P) * x1 + (0 - y1 + P) * x0 + 7 * ((0 - y2 + P) * x2) =
             (x1 - (y0 * x1 + y1 * x0 + 7 * (y2 * x2))) + P * (x1 + x0 + 7 * x2) by
        have hc7P : ∀ u : Int, P * (7 * u) = 7 * (P * u) := fun u => by rw [← Int.mul_assoc, Int.mul_comm P 7, Int.mul_assoc]
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul, hc7P]; omega]
    rw [Int.add_mul_emod_self_left]
  · rw [hsub]
    refine (air_int_add_mod_congr
      (air_int_add_mod_congr (air_int_mul_mod_l _ _) (air_int_mul_mod_l _ _))
      (air_int_mul_mod_l _ _)).trans ?_
    rw [show (1 - y0 + P) * x2 + (0 - y1 + P) * x1 + (0 - y2 + P) * x0 =
             (x2 - (y0 * x2 + y1 * x1 + y2 * x0)) + P * (x2 + x1 + x0) by
        simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.zero_mul]
        rw [Int.mul_comm P x2, Int.mul_comm P x1, Int.mul_comm P x0]; omega]
    rw [Int.add_mul_emod_self_left]

private def airInterleaveEq (r : EF3) : List EF3 → List EF3
  | [] => []
  | v :: vs => EF3.mul (ef3OneMinus r) v :: EF3.mul r v :: airInterleaveEq r vs

private theorem air_interleave_rev (r : EF3) (xs : List EF3) (hxs : ∀ x ∈ xs, x.canonical) :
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
    rw [air_ef3_sub_eq_add_neg x r hx]

private theorem air_interleave_step_comm (r0 r : EF3) (xs : List EF3) :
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
      simp only [List.map_cons, airInterleaveEq, ihl, air_ef3_mul_assoc]
  unfold expandEqEF3Step; rw [happ, hmap, hmap]

private theorem air_expandEqBits_canon (rs : List EF3) :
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
  exact hgen rs [EF3.one] (fun x hx => by simp at hx; subst hx; exact air_ef3_one_canon)

private theorem air_expandEqBits_length (rs : List EF3) :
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

private theorem air_eqTensor_eq_reverse_expandEqBits (rs : List EF3) (hne : rs ≠ [])
    (hcan : ∀ r ∈ rs, r.canonical) :
    eqTensorEF3 rs = (expandEqBitsEF3 rs).reverse := by
  have hfoldInter : ∀ (r0 : EF3) (tl acc : List EF3),
      tl.foldl (fun a r => expandEqEF3Step r a) (airInterleaveEq r0 acc) =
      airInterleaveEq r0 (tl.foldl (fun a r => expandEqEF3Step r a) acc) := by
    intro r0 tl; induction tl with
    | nil => intro acc; rfl
    | cons r rest ih =>
      intro acc; simp only [List.foldl_cons, ← air_interleave_step_comm]; exact ih _
  have hcons : ∀ (r0 : EF3) (tl : List EF3), r0.canonical →
      expandEqBitsEF3 (r0 :: tl) = airInterleaveEq r0 (expandEqBitsEF3 tl) := by
    intro r0 tl hr0
    unfold expandEqBitsEF3; simp only [List.foldl_cons]
    have hbase : expandEqEF3Step r0 [EF3.one] = airInterleaveEq r0 [EF3.one] := by
      have h1mC : (ef3OneMinus r0).canonical := mv2_ef3_sub_canon _ _
      unfold expandEqEF3Step airInterleaveEq; dsimp only
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, airInterleaveEq,
                 air_ef3_one_mul _ h1mC, air_ef3_mul_one _ h1mC,
                 air_ef3_one_mul _ hr0, air_ef3_mul_one _ hr0]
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
                 List.map_cons, List.map_nil, List.cons_append, air_ef3_one_mul _ hr0,
                 air_ef3_one_mul _ (mv2_ef3_sub_canon _ _), ef3OneMinus]
    | cons r1 tl' =>
      have htlNe : r1 :: tl' ≠ [] := List.cons_ne_nil _ _
      have htlC : ∀ x ∈ r1 :: tl', x.canonical := fun x hx => hcan x (List.Mem.tail _ hx)
      have hrec := ih htlNe htlC
      rw [hcons r0 (r1 :: tl') hr0, air_interleave_rev r0 _ (air_expandEqBits_canon _), ← hrec]
      unfold eqTensorEF3
      cases hrev : (r1 :: tl').reverse with
      | nil => exact absurd (congrArg List.length hrev) (by simp)
      | cons rLast rPrev =>
        simp only [List.reverse_cons, hrev, List.cons_append, hroundsApp, eqTensorRoundsEF3]

private theorem air_expandEqSpec_map (rs : List EF3) (h1 : 1 ≤ rs.length) (h2 : rs.length ≤ 8)
    (hcan : ∀ r ∈ rs, r.canonical) :
    (expandEqSpec rs).length = 2 ^ rs.length ∧
    (expandEqSpec rs).map unpack17 = (expandEqBitsEF3 rs).reverse := by
  have ⟨hl, _⟩ := mv2_expandEqSpec_props rs (by omega) hcan
  refine ⟨hl, ?_⟩
  rw [← air_eqTensor_eq_reverse_expandEqBits rs (by intro h; rw [h] at h1; simp at h1) hcan]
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
      have := Int.ofNat_sub h; simpa only [Int.ofNat_eq_coe] using this
    unfold pack17 P_PACKED; rw [h136, h272, hP]
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at he0 he1 he2 ⊢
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
            simp only [Int.ofNat_eq_coe, Int.natCast_add] at hs hbe hP ⊢; omega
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
      have g0 : Int.ofNat (1 + PNat - rLast.c0.toNat) = 1 - rLast.c0 + P := by simp only [Int.ofNat_eq_coe, Int.natCast_add] at hs0 he0 hP ⊢; omega
      have g1 : Int.ofNat (0 + PNat - rLast.c1.toNat) = 0 - rLast.c1 + P := by simp only [Int.ofNat_eq_coe, Int.natCast_add] at hs1 he1 hP ⊢; omega
      have g2 : Int.ofNat (0 + PNat - rLast.c2.toNat) = 0 - rLast.c2 + P := by simp only [Int.ofNat_eq_coe, Int.natCast_add] at hs2 he2 hP ⊢; omega
      rw [g0, g1, g2]

private theorem air_list_sum_append : ∀ l1 l2 : List Nat, (l1 ++ l2).sum = l1.sum + l2.sum
  | [], l2 => by simp
  | x :: xs, l2 => by simp only [List.cons_append, List.sum_cons, air_list_sum_append xs l2]; omega

private theorem air_range_succ_cons : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | k + 1 => by
    conv => lhs; rw [List.range_succ, air_range_succ_cons k]
    conv => rhs; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rfl

/-- Tight sum-of-bounds invariant for `expandEqSpec` on 5 bits: `Σ bounds ≤ 62 * PNat + 2`,
    ensuring `accImm = Σ w_i * imm_i` fits strictly inside `128 * 256^16`! -/
private theorem air_expandEqSpec_sumBound5 (rs : List EF3) (hlen : rs.length = 5)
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
      have := Int.ofNat_sub h; simpa only [Int.ofNat_eq_coe] using this
    unfold pack17 P_PACKED; rw [h136, h272, hP]
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at he0 he1 he2 ⊢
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

private theorem air_expandEqBytes_props (rs : List EF3) (h1 : 2 ≤ rs.length) (h2 : rs.length ≤ 8)
    (hcan : ∀ r ∈ rs, r.canonical) :
    let buf := expandEqBytesSpec rs
    let eq := expandEqBitsEF3 rs
    buf.size = 24 * 2 ^ rs.length ∧
    (∀ i < 2 ^ rs.length, decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))) = eq.getD i EF3.zero) ∧
    (∀ i < 2 ^ rs.length, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
    decodeEF3List buf (2 ^ rs.length) = eq := by
  have ⟨hLen, hMap⟩ := air_expandEqSpec_map rs (by omega) h2 hcan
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
  have heqLen := air_expandEqBits_length rs
  have heqCan := air_expandEqBits_canon rs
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
    have hg1 := air_decodeEF3List_getD (expandEqBytesSpec rs) (2 ^ rs.length) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1'] at hg1
    have hg2 := hext i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2'] at hg2
    exact hg1.trans hg2

private theorem air_hornerBit2_5 (c11 c12 c13 c14 c15 : EF3)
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
                air_int_mul_mod_l, air_int_mul_mod_r, Int.mul_add, Int.add_mul];
     apply congrArg (· % P); omega)

private theorem air_hornerBit2_10 (c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 : EF3) :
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
                air_int_mul_mod_l, air_int_mul_mod_r, Int.mul_add, Int.add_mul];
     apply congrArg (· % P); omega)

/-! ### Hoare Wrappers for `fn80` Invokes & Inline Patterns -/

private theorem air_rt_accStep {ops ip cs alpha c acc rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk8 : fnLookup fn (encodeScriptNum (Int.ofNat 8)) = some mv2FnBody_8)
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
        stack := encodeScriptNum (Int.ofNat 8) ::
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
  apply rt_invoke cert_mv2_fn8_ACC_STEP hact hip hop hlk8 decode_mv2FnBody_8
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, rest, ha, hc, by omega, by omega, by omega,
     by rw [← hu]; exact packedBound_fitsNum (by decide) hresB, by rw [← haccEq], rfl⟩
  rw [← hu]; exact hnext

private theorem air_rt_unpkSk {ops ip cs w M rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hlk9 : fnLookup fn (encodeScriptNum (Int.ofNat 9)) = some mv2FnBody_9)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hw : PackedBound M w) (hM : M ≤ 128 * 256 ^ 16 := by decide)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 :: encodeScriptNum (unpack17 w).c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 19 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 9) :: encodeScriptNum w :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hw
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 w = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  apply rt_invoke cert_mv2_fn9_UNPK_SK hact hip hop hlk9 decode_mv2FnBody_9
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, by omega, by omega, by omega, by rw [← hwEq], rfl⟩
  rw [hu] at hnext; exact hnext

private theorem air_inline_add1 {ops ip cs a rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hlk27 : fnLookup fn (ByteArray.mk #[0x1b]) = some mv2FnBody_27)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opRot)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opSmallInt 1)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 1) (ByteArray.mk #[0x1b]))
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
  apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact h2 hop2 (by decide) (by decide)
  apply rt_invoke cert_mv2_fn27_ADD_MOD_P_ROT2 hact h3 hop3 hlk27 decode_mv2FnBody_27
    ⟨hcfg, rfl, rfl, rfl, a.c0, Int.ofNat 1, encodeScriptNum a.c2, encodeScriptNum a.c1, rest,
     fitsNum_canon ha.1, fitsNum_small 1 (by decide), hfSum, hfMod, rfl, rfl⟩
  rw [hfeq] at hnext; exact hnext

private theorem air_inline_sub2 {ops ip cs a rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hlk27 : fnLookup fn (ByteArray.mk #[0x1b]) = some mv2FnBody_27)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opRot)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .push (.direct 9) (ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]))
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 1) (ByteArray.mk #[0x1b]))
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
  rw [air_pMinus2_eq]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact h2 hop2 (by decide) (by decide)
  apply rt_invoke cert_mv2_fn27_ADD_MOD_P_ROT2 hact h3 hop3 hlk27 decode_mv2FnBody_27
    ⟨hcfg, rfl, rfl, rfl, a.c0, P - 2, encodeScriptNum a.c2, encodeScriptNum a.c1, rest,
     fitsNum_canon ha.1, hfP2, hfSum, hfMod, rfl, rfl⟩
  rw [hfeq] at hnext; exact hnext

private theorem air_inline_sub3_under {ops ip cs} {a b : EF3} {rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (h0 : ip < ops.size) (hop0 : ops[ip]'h0 = .opSmallInt 5)
    (h1 : ip + 1 < ops.size) (hop1 : ops[ip + 1]'h1 = .opRoll)
    (h2 : ip + 2 < ops.size) (hop2 : ops[ip + 2]'h2 = .push (.direct 9) (ByteArray.mk #[0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]))
    (h3 : ip + 3 < ops.size) (hop3 : ops[ip + 3]'h3 = .opAdd)
    (h4 : ip + 4 < ops.size) (hop4 : ops[ip + 4]'h4 = .push (.direct 9) pGoldilocksBytes)
    (h5 : ip + 5 < ops.size) (hop5 : ops[ip + 5]'h5 = .opMod)
    (h6 : ip + 6 < ops.size) (hop6 : ops[ip + 6]'h6 = .opSmallInt 5)
    (h7 : ip + 7 < ops.size) (hop7 : ops[ip + 7]'h7 = .opRoll)
    (h8 : ip + 8 < ops.size) (hop8 : ops[ip + 8]'h8 = .opSmallInt 5)
    (h9 : ip + 9 < ops.size) (hop9 : ops[ip + 9]'h9 = .opRoll)
    (hb : b.canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 10, codeSep := cs,
        stack := encodeScriptNum (ef3SubBase b 3).c2 :: encodeScriptNum (ef3SubBase b 3).c1 :: encodeScriptNum (ef3SubBase b 3).c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (10 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have hP3 : (3 : Int) < P := by decide
  have hfeq : ef3SubBase b 3 = ⟨Int.tmod (b.c0 + (P - 3)) P, b.c1, b.c2⟩ := by
    unfold ef3SubBase
    have htm : Int.tmod (b.c0 + (P - 3)) P = (b.c0 - 3 % P + P) % P := by
      rw [Int.tmod_eq_emod_of_nonneg (by have := hb.1.1; omega)]
      have : (3 : Int) % P = 3 := by decide
      rw [this]; congr 1; omega
    rw [htm, Int.emod_eq_of_lt hb.2.1.1 hb.2.1.2, Int.emod_eq_of_lt hb.2.2.1 hb.2.2.2]
  have hfP3 : FitsNum (P - 3) := fitsNum_of_nonneg_lt (bound := P) (by omega) (by omega) (by decide)
  have hfSum : FitsNum (b.c0 + (P - 3)) :=
    fitsNum_of_nonneg_lt (bound := P + P) (by have := hb.1.1; omega) (by have := hb.1.2; omega) (by decide)
  have hfMod : FitsNum (Int.tmod (b.c0 + (P - 3)) P) := by
    rw [Int.tmod_eq_emod_of_nonneg (by have := hb.1.1; omega)]
    exact fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + cost)))))))))) (by omega)
  apply rt_smallInt 5 hact h0 hop0
  apply rt_roll hcfg hact h1 hop1 (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 9) (ByteArray.mk #[0xfe, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xff, 0xff, 0x00]) hcfg hact h2 hop2 (by decide) (by decide)
  rw [air_pMinus3_eq]
  apply rt_add hcfg hact h3 hop3 (fitsNum_canon hb.1) hfP3 hfSum
  apply rt_push (.direct 9) pGoldilocksBytes hcfg hact h4 hop4 (by decide) (by decide)
  rw [air_pGoldilocksBytes_eq]
  apply rt_mod hcfg hact h5 hop5 hfSum air_fitsNum_P pGoldilocks_ne_zero hfMod
  apply rt_smallInt 5 hact h6 hop6
  apply rt_roll hcfg hact h7 hop7 (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 5 hact h8 hop8
  apply rt_roll hcfg hact h9 hop9 (fitsNum_small 5 (by decide)) rfl
  rw [hfeq] at hnext; exact hnext

private theorem air_rt_fn22 {ops ip cs blob col off m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk22 : fnLookup fn (ByteArray.mk #[0x16]) = some mv2FnBody_22)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hoffF : FitsNum (Int.ofNat off)) (hoffSz : off + 24 ≤ blob.size) (hcolSz : 720 ≤ col.size)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := col ::
                 encodeScriptNum (decodeEF3_24 (col.extract 696 720)).c2 ::
                 encodeScriptNum (decodeEF3_24 (col.extract 696 720)).c1 ::
                 encodeScriptNum (decodeEF3_24 (col.extract 696 720)).c0 ::
                 encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
                 encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
                 encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: m15 :: m16 :: m17 :: m18 :: m19 :: m20 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 71 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x16] :: encodeScriptNum (Int.ofNat off) :: blob ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: m15 :: m16 :: m17 :: m18 :: m19 :: m20 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20]
  apply rt_invoke cert_mv2_fn22_AIR_GET_RES_PICK hact hip hop hlk22 decode_mv2FnBody_22
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, rfl, rfl, rfl⟩
  exact hnext

private theorem air_rt_fn32 {ops ip cs blob col off m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk32 : fnLookup fn (ByteArray.mk #[0x20]) = some mv2FnBody_32)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hoffF : FitsNum (Int.ofNat off)) (hoffSz : off + 24 ≤ blob.size) (hcolSz : 720 ≤ col.size)
    (hresC : (decodeEF3_24 (col.extract 696 720)).canonical) (hvdC : (decodeEF3_24 (col.extract 648 672)).canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := col ::
                 encodeScriptNum (EF3.sub (decodeEF3_24 (col.extract 696 720)) (decodeEF3_24 (col.extract 648 672))).c2 ::
                 encodeScriptNum (EF3.sub (decodeEF3_24 (col.extract 696 720)) (decodeEF3_24 (col.extract 648 672))).c1 ::
                 encodeScriptNum (EF3.sub (decodeEF3_24 (col.extract 696 720)) (decodeEF3_24 (col.extract 648 672))).c0 ::
                 encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
                 encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
                 encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: m15 :: m16 :: m17 :: m18 :: m19 :: m20 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 135 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x20] :: encodeScriptNum (Int.ofNat off) :: blob ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: m14 :: m15 :: m16 :: m17 :: m18 :: m19 :: m20 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20]
  apply rt_invoke cert_mv2_fn32_AIR_GET_RES_SUB_VALDST hact hip hop hlk32 decode_mv2FnBody_32
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, rfl, hresC, hvdC, rfl, rfl⟩
  exact hnext

private theorem air_rt_fn28 {ops ip cs alpha c acc t0 t1 t2 isOp rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk28 : fnLookup fn (ByteArray.mk #[0x1c]) = some mv2FnBody_28)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (ha : alpha.canonical) (hc : c.canonical) (hacc : PackedBound (4 * PNat ^ 2) acc)
    (hisOpSz : 216 ≤ isOp.size)
    (hop7C : (decodeEF3_24 (isOp.extract 168 192)).canonical) (hop8C : (decodeEF3_24 (isOp.extract 192 216)).canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (EF3.add (decodeEF3_24 (isOp.extract 168 192)) (decodeEF3_24 (isOp.extract 192 216))).c2 ::
                 encodeScriptNum (EF3.add (decodeEF3_24 (isOp.extract 168 192)) (decodeEF3_24 (isOp.extract 192 216))).c1 ::
                 encodeScriptNum (EF3.add (decodeEF3_24 (isOp.extract 168 192)) (decodeEF3_24 (isOp.extract 192 216))).c0 ::
                 encodeScriptNum (airAccStep alpha c acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 138 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x1c] ::
                 encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
                 encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩ := hacc
  have h4lt : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [haccEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hresB := airAccStep_bound ha hc ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩
  apply rt_invoke cert_mv2_fn28_AIR_ACC_ISZOP hact hip hop hlk28 decode_mv2FnBody_28
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, isOp, t0, t1, t2, rest, ha, hc,
     by omega, by omega, by omega, hisOpSz, by rw [← hu]; exact packedBound_fitsNum (by decide) hresB,
     hop7C, hop8C, by rw [← haccEq], rfl⟩
  rw [← hu]; exact hnext

private theorem air_rt_fn42 {ops ip cs col isOp v mulBy acc m0 m1 m2 m3 m4 m5 m6 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk42 : fnLookup fn (ByteArray.mk #[0x2a]) = some mv2FnBody_42)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hcolSz : 648 ≤ col.size) (hvC : v.canonical) (himmC : (decodeEF3_24 (col.extract 624 648)).canonical)
    (hmulC : mulBy.canonical) (haccC : acc.canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := isOp ::
                 encodeScriptNum (EF3.add acc (EF3.mul mulBy (EF3.sub v (decodeEF3_24 (col.extract 624 648))))).c2 ::
                 encodeScriptNum (EF3.add acc (EF3.mul mulBy (EF3.sub v (decodeEF3_24 (col.extract 624 648))))).c1 ::
                 encodeScriptNum (EF3.add acc (EF3.mul mulBy (EF3.sub v (decodeEF3_24 (col.extract 624 648))))).c0 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: isOp :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 128 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x2a] :: col ::
                 encodeScriptNum v.c2 :: encodeScriptNum v.c1 :: encodeScriptNum v.c0 ::
                 encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
                 encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: isOp :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6]
  apply rt_invoke cert_mv2_fn42_AIR_SUB_IMM_MUL_ADD hact hip hop hlk42 decode_mv2FnBody_42
    ⟨hcfg, htbl, rfl, rfl, rfl, col, isOp, v, mulBy, acc, mid, rest, hcolSz, rfl, hvC, himmC, hmulC, haccC, rfl, rfl⟩
  exact hnext

private theorem air_rt_fn43 {ops ip cs col isOp v mulBy acc m0 m1 m2 m3 m4 m5 m6 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk43 : fnLookup fn (ByteArray.mk #[0x2b]) = some mv2FnBody_43)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hcolSz : 696 ≤ col.size) (hvC : v.canonical) (hvsC : (decodeEF3_24 (col.extract 672 696)).canonical)
    (hmulC : mulBy.canonical) (haccC : acc.canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := isOp ::
                 encodeScriptNum (EF3.add acc (EF3.mul mulBy (EF3.sub v (decodeEF3_24 (col.extract 672 696))))).c2 ::
                 encodeScriptNum (EF3.add acc (EF3.mul mulBy (EF3.sub v (decodeEF3_24 (col.extract 672 696))))).c1 ::
                 encodeScriptNum (EF3.add acc (EF3.mul mulBy (EF3.sub v (decodeEF3_24 (col.extract 672 696))))).c0 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: isOp :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 128 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x2b] :: col ::
                 encodeScriptNum v.c2 :: encodeScriptNum v.c1 :: encodeScriptNum v.c0 ::
                 encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
                 encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: isOp :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6]
  apply rt_invoke cert_mv2_fn43_AIR_SUB_VALSRC_MUL_ADD hact hip hop hlk43 decode_mv2FnBody_43
    ⟨hcfg, htbl, rfl, rfl, rfl, col, isOp, v, mulBy, acc, mid, rest, hcolSz, rfl, hvC, hvsC, hmulC, haccC, rfl, rfl⟩
  exact hnext

private theorem air_rt_fn50 {ops ip cs alpha a b acc isOp col p0 p1 p2 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk50 : fnLookup fn (ByteArray.mk #[0x32]) = some mv2FnBody_50)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (ha : alpha.canonical) (haC : a.canonical) (hbC : b.canonical) (hacc : PackedBound (4 * PNat ^ 2) acc)
    (hisSz : 288 ≤ isOp.size) (hcolSz : 744 ≤ col.size)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := encodeScriptNum (decodeEF3_24 (col.extract 720 744)).c2 ::
                 encodeScriptNum (decodeEF3_24 (col.extract 720 744)).c1 ::
                 encodeScriptNum (decodeEF3_24 (col.extract 720 744)).c0 ::
                 encodeScriptNum (decodeEF3_24 (isOp.extract 264 288)).c2 ::
                 encodeScriptNum (decodeEF3_24 (isOp.extract 264 288)).c1 ::
                 encodeScriptNum (decodeEF3_24 (isOp.extract 264 288)).c0 ::
                 encodeScriptNum (airAccStep alpha (EF3.mul a b) acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 p0 :: p1 :: p2 :: isOp :: q0 :: q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: q8 :: q9 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 168 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x32] ::
                 encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
                 encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
                 encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 p0 :: p1 :: p2 :: isOp :: q0 :: q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: q8 :: q9 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩ := hacc
  have h4lt : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [haccEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hresB := airAccStep_bound ha (mv2_ef3_mul_canon a b) ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩
  let m0 : List ByteArray := [p0, p1, p2]
  let m1 : List ByteArray := [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9]
  apply rt_invoke cert_mv2_fn50_AIR_MUL_ACC_ISOP11_AUX hact hip hop hlk50 decode_mv2FnBody_50
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, a, b, x0, x1, x2, isOp, col, m0, m1, rest,
     ha, haC, hbC, by omega, by omega, by omega, hisSz, hcolSz, rfl, rfl,
     by rw [← hu]; exact packedBound_fitsNum (by decide) hresB, by dsimp only [m0, m1]; rw [← haccEq]; rfl, rfl⟩
  rw [← hu]; exact hnext

private theorem air_rt_fn53 {ops ip cs alpha c acc col m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk53 : fnLookup fn (ByteArray.mk #[0x35]) = some mv2FnBody_53)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (ha : alpha.canonical) (hc : c.canonical) (hacc : PackedBound (4 * PNat ^ 2) acc)
    (hcolSz : 480 ≤ col.size)
    (hc19C : (decodeEF3_24 (col.extract 456 480)).canonical) (hc18C : (decodeEF3_24 (col.extract 432 456)).canonical)
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := col ::
                 encodeScriptNum (EF3.mul (decodeEF3_24 (col.extract 456 480)) (decodeEF3_24 (col.extract 432 456))).c2 ::
                 encodeScriptNum (EF3.mul (decodeEF3_24 (col.extract 456 480)) (decodeEF3_24 (col.extract 432 456))).c1 ::
                 encodeScriptNum (EF3.mul (decodeEF3_24 (col.extract 456 480)) (decodeEF3_24 (col.extract 432 456))).c0 ::
                 encodeScriptNum (airAccStep alpha c acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 170 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x35] ::
                 encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
                 encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩ := hacc
  have h4lt : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hu : unpack17 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [haccEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hresB := airAccStep_bound ha hc ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13]
  apply rt_invoke cert_mv2_fn53_AIR_ACC_OP32 hact hip hop hlk53 decode_mv2FnBody_53
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, col, mid, rest,
     ha, hc, by omega, by omega, by omega, hcolSz, rfl,
     by rw [← hu]; exact packedBound_fitsNum (by decide) hresB, hc19C, hc18C, by dsimp only [mid]; rw [← haccEq]; rfl, rfl⟩
  rw [← hu]; exact hnext

private theorem air_rt_fn57 {ops ip cs alpha acc stPick stBytes col m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 rest alt ctrl fn tx idx cfg cost stEnd}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn) (hact : executionIsActive ctrl = true)
    (hlk57 : fnLookup fn (ByteArray.mk #[0x39]) = some mv2FnBody_57)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (ha : alpha.canonical) (hacc : PackedBound (4 * PNat ^ 2) acc)
    (hstPickF : FitsNum (Int.ofNat stPick))
    (hstSz : stBytes.size = 32) (hcolSz : 96 ≤ col.size)
    (hpick : (encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 ::
              m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: col :: rest)[stPick]? = some stBytes)
    (hcolC : ∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stBytes.extract (8 * i) (8 * (i + 1))).data.toList)))
    (hnext : RunsTo cost
      { ops := ops, ip := ip + 1, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (airStateLoopSpec alpha 4 (col.extract 0 96) stBytes acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + 492 + cost)
      { ops := ops, ip := ip, codeSep := cs,
        stack := ByteArray.mk #[0x39] :: encodeScriptNum (Int.ofNat stPick) :: encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 ::
                 m0 :: m1 :: m2 :: m3 :: m4 :: m5 :: m6 :: m7 :: m8 :: m9 :: m10 :: m11 :: m12 :: m13 :: col :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  let mid : List ByteArray := [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13]
  apply rt_invoke cert_mv2_fn57_AIR_STATE_LOOP hact hip hop hlk57 decode_mv2FnBody_57
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, acc, stPick, stBytes, col, mid, rest,
     ha, hacc, hstPickF, hstSz, hcolSz, rfl, hpick, hcolC, hstC, rfl, rfl⟩
  exact hnext

private theorem air_unpack17EF3_eq {acc : Int} (hacc : PackedBound (4 * PNat ^ 2) acc) :
    unpack17EF3 acc = unpack17 acc := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hacc
  have h4 : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rw [unpack17EF3_of_slots x0 x1 x2 (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]

private theorem airStateLoopSpec_props {alpha : EF3} (ha : alpha.canonical) :
    ∀ (k : Nat) (colBuf stBuf : ByteArray) (acc : Int),
      colBuf.size = 24 * k → stBuf.size = 8 * k →
      (∀ i < k, (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, FpCanon (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList))) →
      PackedBound (4 * PNat ^ 2) acc →
      PackedBound (4 * PNat ^ 2) (airStateLoopSpec alpha k colBuf stBuf acc) ∧
      unpack17 (airStateLoopSpec alpha k colBuf stBuf acc) =
        ((List.range k).map (fun i =>
          ef3SubBase (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1))))
                     (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList) % P))).foldl
          (fun a c => EF3.add (EF3.mul a alpha) c) (unpack17 acc) := by
  intro k; induction k with
  | zero => intro _ _ acc _ _ _ _ hacc; exact ⟨hacc, rfl⟩
  | succ m ih =>
    intro colBuf stBuf acc hcolSz hstSz hcolC hstC hacc
    have hc0 := hcolC 0 (by omega)
    have hs0 := hstC 0 (by omega)
    have hsubEq : EF3.sub (decodeEF3_24 (colBuf.extract 0 24))
                    ⟨Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList), 0, 0⟩ =
                  ef3SubBase (decodeEF3_24 (colBuf.extract 0 24))
                    (Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) % P) := by
      unfold EF3.sub fSub ef3SubBase
      have hs0' : Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) % P =
                  Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) :=
        Int.emod_eq_of_lt hs0.1 hs0.2
      simp only [hs0']
      rcases hdec : decodeEF3_24 (colBuf.extract 0 24) with ⟨c0, c1, c2⟩
      rw [hdec] at hc0
      dsimp only [EF3.canonical, FpCanon] at hc0 ⊢
      congr 1
      · simp only [Int.sub_zero, Int.add_emod_right, Int.emod_eq_of_lt hc0.2.1.1 hc0.2.1.2]
      · simp only [Int.sub_zero, Int.add_emod_right, Int.emod_eq_of_lt hc0.2.2.1 hc0.2.2.2]
    have hstepEq : airStateStep alpha (colBuf.extract 0 24) (stBuf.extract 0 8) acc =
                   airAccStep alpha (ef3SubBase (decodeEF3_24 (colBuf.extract 0 24))
                     (Int.ofNat (decodeNatLE (stBuf.extract 0 8).data.toList) % P)) acc := by
      unfold airStateStep airAccStep; dsimp only
      rw [air_unpack17EF3_eq hacc, hsubEq]
    have hacc'B : PackedBound (4 * PNat ^ 2) (airStateStep alpha (colBuf.extract 0 24) (stBuf.extract 0 8) acc) := by
      rw [hstepEq]; exact airAccStep_bound ha (air_ef3SubBase_canon _ _) hacc
    have hcolTailSz : (colBuf.extract 24 colBuf.size).size = 24 * m := by
      rw [ba_size_extract colBuf 24 colBuf.size (by omega)]; omega
    have hstTailSz : (stBuf.extract 8 stBuf.size).size = 8 * m := by
      rw [ba_size_extract stBuf 8 stBuf.size (by omega)]; omega
    have hcolTailExt : ∀ i < m, (colBuf.extract 24 colBuf.size).extract (24 * i) (24 * (i + 1)) =
        colBuf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
      have h := ba_extract_extract colBuf 24 colBuf.size (24 * i) 24 (by omega) (by omega)
      rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
          show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
    have hstTailExt : ∀ i < m, (stBuf.extract 8 stBuf.size).extract (8 * i) (8 * (i + 1)) =
        stBuf.extract (8 * (i + 1)) (8 * (i + 1 + 1)) := fun i hi => by
      have h := ba_extract_extract stBuf 8 stBuf.size (8 * i) 8 (by omega) (by omega)
      rw [show 8 * i + 8 = 8 * (i + 1) by omega, show 8 + 8 * i = 8 * (i + 1) by omega,
          show 8 * (i + 1) + 8 = 8 * (i + 1 + 1) by omega] at h; exact h
    have ⟨hB, hU⟩ := ih (colBuf.extract 24 colBuf.size) (stBuf.extract 8 stBuf.size) _
      hcolTailSz hstTailSz
      (fun i hi => by rw [hcolTailExt i hi]; exact hcolC (i + 1) (by omega))
      (fun i hi => by rw [hstTailExt i hi]; exact hstC (i + 1) (by omega)) hacc'B
    refine ⟨hB, ?_⟩
    simp only [airStateLoopSpec]; rw [hU, hstepEq, airAccStep_unpack ha (air_ef3SubBase_canon _ _), air_ef3_mul_comm alpha]
    rw [air_range_succ_cons m]; simp only [List.map_cons, List.foldl_cons, List.map_map]
    apply congrArg (List.foldl (fun a c => EF3.add (EF3.mul a alpha) c) _)
    apply List.map_congr_left
    intro i hi; simp only [List.mem_range] at hi
    dsimp only [Function.comp]
    rw [hcolTailExt i hi, hstTailExt i hi]

private theorem airStateLoopSpec_bound {alpha : EF3} (ha : alpha.canonical)
    {colBuf stBuf : ByteArray} {acc : Int}
    (hcolSz : colBuf.size = 96) (hstSz : stBuf.size = 32)
    (hcolC : ∀ i < 4, (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList)))
    (hacc : PackedBound (4 * PNat ^ 2) acc) :
    PackedBound (4 * PNat ^ 2) (airStateLoopSpec alpha 4 colBuf stBuf acc) :=
  (airStateLoopSpec_props ha 4 colBuf stBuf acc hcolSz hstSz hcolC hstC hacc).1

/-! ## Section 3: Phase 1 (`isFirst`, `isLast`, `notLast`, ops 0..73) -/

private theorem air_foldl_congr {α β : Type} (f g : α → β → α) (l : List β) (a : α)
    (h : ∀ x ∈ l, ∀ u, f u x = g u x) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xl ih =>
    simp only [List.foldl_cons, h x (List.Mem.head _) a]
    exact ih _ (fun y hy => h y (List.Mem.tail _ hy))

set_option maxHeartbeats 400000 in
private theorem fn80_phase1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (stateOut stateIn prog320 next col rZc : ByteArray) (rest altOut : List ByteArray)
    (hrSz : rZc.size = 168) (hrC : ∀ i < 7, (decodeEF3_24 (rZc.extract (24 * i) (24 * (i + 1)))).canonical) :
    let rL := decodeEF3List rZc 7
    let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get rL i))) EF3.one
    let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
    let notLast := ef3OneMinus isLast
    RunsTo 1322
      { ops := mv2FnOps_80, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 73, codeSep := cs,
        stack := encodeEF3_24 notLast :: encodeEF3_24 isLast :: encodeEF3_24 isFirst :: encodeEF3_24 alpha ::
                 stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk1 := air_lk_small htbl 1 0x01 mv2FnBody_1 (air_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk3 := air_lk_small htbl 3 0x03 mv2FnBody_3 (air_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk4 := air_lk_small htbl 4 0x04 mv2FnBody_4 (air_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk6 := air_lk_small htbl 6 0x06 mv2FnBody_6 (air_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  let r144 := rZc.extract 0 144
  have hr144Sz : r144.size = 144 := by rw [ba_size_extract rZc 0 144 (by omega), hrSz]; decide
  have hr144Ext : ∀ i < 6, r144.extract (24 * i) (24 * (i + 1)) = rZc.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract rZc 0 144 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; exact h
  have hPre1 : RunsTo 32
      { ops := mv2FnOps_80, ip := 0, codeSep := cs,
        stack := encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
                 stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 12, codeSep := cs,
        stack := encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 ::
                 encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := r144 :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))) (by decide)
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 0 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 1 (by decide)) hlk3 decode_mv2FnBody_3 ⟨hcfg, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 2 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 3 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 4 (by decide)) (by decide) (by decide)
    rw [air_enc_144]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 5 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 6 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 7 (by decide))
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 8 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 9 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 10 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 11 (by decide))
  have hLoop1 : ∀ (k : Nat) (buf : ByteArray) (acc : EF3) (tailStk : List ByteArray),
      1 ≤ k → k ≤ 6 → buf.size = 24 * k → acc.canonical →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (113 * k)
        { ops := mv2FnOps_80, ip := 12, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
          altStack := buf :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 28, codeSep := cs,
          stack := encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc).c2 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc).c1 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc).c0 :: tailStk,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ h1; omega
    | succ m ih =>
      intro buf acc tailStk _ hm hbufSz haccC hbufC
      have hact1 : executionIsActive (.loop 11 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24
      let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let acc' := EF3.mul acc (ef3OneMinus (decodeEF3_24 head))
      have hBody : RunsTo 112
          { ops := mv2FnOps_80, ip := 12, codeSep := cs,
            stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
            altStack := buf :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 27, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 12 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 13 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 14 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 15 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 16 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 17 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 18 (by decide))
        apply rt_invoke cert_mv2_fn6_ONE_M hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 19 (by decide)) hlk6 decode_mv2FnBody_6 ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 head, _, hheadC, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 20 (by decide))
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 21 (by decide)) hlk1 decode_mv2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, acc, _, _, haccC, mv2_ef3_sub_canon _ _, rfl, rfl⟩
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 22 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 23 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 24 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 25 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 26 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv2FnOps_80, ip := 27, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := ByteArray.empty :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          11 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 27 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv2FnOps_80, ip := 27, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 11 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          11 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 27 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' tailStk (by omega) (by omega) hremSz (mv2_ef3_mul_canon _ _) (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := air_range_succ_cons (m' + 1)
        have hfoldEq : (List.range (m' + 1)).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1)))))) acc' =
            (List.range (m' + 2)).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))))) acc := by
          rw [hrange, List.foldl_cons, List.foldl_map]
          have h0 : buf.extract (24 * 0) (24 * (0 + 1)) = head := rfl
          rw [h0]
          exact air_foldl_congr _ _ (List.range (m' + 1)) acc' (fun x hx u => by
            rw [hremExt x (List.mem_range.mp hx)])
        rw [hfoldEq] at hRec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hMid : ∀ (isF : EF3), isF.canonical →
      RunsTo 34
        { ops := mv2FnOps_80, ip := 28, codeSep := cs,
          stack := encodeScriptNum isF.c2 :: encodeScriptNum isF.c1 :: encodeScriptNum isF.c0 ::
                   encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 42, codeSep := cs,
          stack := encodeScriptNum EF3.one.c2 :: encodeScriptNum EF3.one.c1 :: encodeScriptNum EF3.one.c0 ::
                   encodeEF3_24 isF :: encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
          altStack := r144 :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro isF hisFC
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))) (by decide)
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 28 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 29 (by decide))
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 30 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 31 (by decide)) hlk3 decode_mv2FnBody_3 ⟨hcfg, rfl, rfl, rfl, isF, _, hisFC, rfl, rfl⟩
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 32 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 33 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 34 (by decide)) (by decide) (by decide)
    rw [air_enc_144]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 35 (by decide)) (fitsNum_small 144 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 36 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 37 (by decide))
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 38 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 39 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 40 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 41 (by decide))
  have hLoop2 : ∀ (k : Nat) (buf : ByteArray) (acc : EF3) (tailStk : List ByteArray),
      1 ≤ k → k ≤ 6 → buf.size = 24 * k → acc.canonical →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (82 * k)
        { ops := mv2FnOps_80, ip := 42, codeSep := cs,
          stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
          altStack := buf :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 56, codeSep := cs,
          stack := encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc).c2 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc).c1 ::
                   encodeScriptNum ((List.range k).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc).c0 :: tailStk,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ h1; omega
    | succ m ih =>
      intro buf acc tailStk _ hm hbufSz haccC hbufC
      have hact1 : executionIsActive (.loop 41 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24
      let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let acc' := EF3.mul acc (decodeEF3_24 head)
      have hBody : RunsTo 81
          { ops := mv2FnOps_80, ip := 42, codeSep := cs,
            stack := encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: tailStk,
            altStack := buf :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 55, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 42 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 43 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 44 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 45 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 46 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 47 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 48 (by decide))
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c0 49 (by decide)) hlk1 decode_mv2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, acc, _, _, haccC, hheadC, rfl, rfl⟩
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 0 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 1 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 2 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 3 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 4 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv2FnOps_80, ip := 55, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := ByteArray.empty :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          41 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 5 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv2FnOps_80, ip := 55, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: tailStk,
            altStack := rem :: altOut, controlStack := .loop 41 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          41 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 5 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' tailStk (by omega) (by omega) hremSz (mv2_ef3_mul_canon _ _) (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := air_range_succ_cons (m' + 1)
        have hfoldEq : (List.range (m' + 1)).foldl (fun a i => EF3.mul a (decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1))))) acc' =
            (List.range (m' + 2)).foldl (fun a i => EF3.mul a (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))) acc := by
          rw [hrange, List.foldl_cons, List.foldl_map]
          have h0 : buf.extract (24 * 0) (24 * (0 + 1)) = head := rfl
          rw [h0]
          exact air_foldl_congr _ _ (List.range (m' + 1)) acc' (fun x hx u => by
            rw [hremExt x (List.mem_range.mp hx)])
        rw [hfoldEq] at hRec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hPost : ∀ (isF isL : EF3), isL.canonical →
      RunsTo 86
        { ops := mv2FnOps_80, ip := 56, codeSep := cs,
          stack := encodeScriptNum isL.c2 :: encodeScriptNum isL.c1 :: encodeScriptNum isL.c0 ::
                   encodeEF3_24 isF :: encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 73, codeSep := cs,
          stack := encodeEF3_24 (ef3OneMinus isL) :: encodeEF3_24 isL :: encodeEF3_24 isF :: encodeEF3_24 alpha ::
                   stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro isF isL hisLC
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 20 + (1 + (1 + (1 + 29 + (1 + (1 + 20 + (1 + (1 + 0))))))))))))))))) (by decide)
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 6 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 7 (by decide))
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 9 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 10 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 11 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 12 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 13 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 14 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 15 (by decide)) hlk3 decode_mv2FnBody_3 ⟨hcfg, rfl, rfl, rfl, isL, _, hisLC, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 16 (by decide))
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 17 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 18 (by decide)) hlk6 decode_mv2FnBody_6 ⟨hcfg, htbl, rfl, rfl, rfl, isL, _, hisLC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 19 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 20 (by decide)) hlk3 decode_mv2FnBody_3 ⟨hcfg, rfl, rfl, rfl, ef3OneMinus isL, _, mv2_ef3_sub_canon _ _, rfl, rfl⟩
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 21 (by decide))
    apply rt_swap hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 22 (by decide))
    exact runsTo_refl _
  have h1 := hLoop1 6 r144 EF3.one
    (encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest)
    (by decide) (by decide) hr144Sz air_ef3_one_canon (fun i hi => by rw [hr144Ext i hi]; exact hrC i (by omega))
  have hisFEq : (List.range 6).foldl (fun a i => EF3.mul a (ef3OneMinus (decodeEF3_24 (r144.extract (24 * i) (24 * (i + 1)))))) EF3.one =
      (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get (decodeEF3List rZc 7) i))) EF3.one := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, ef3Get]
    rw [hr144Ext 0 (by decide), hr144Ext 1 (by decide), hr144Ext 2 (by decide), hr144Ext 3 (by decide), hr144Ext 4 (by decide), hr144Ext 5 (by decide),
        air_decodeEF3List_getD rZc 7 0 (by decide), air_decodeEF3List_getD rZc 7 1 (by decide), air_decodeEF3List_getD rZc 7 2 (by decide),
        air_decodeEF3List_getD rZc 7 3 (by decide), air_decodeEF3List_getD rZc 7 4 (by decide), air_decodeEF3List_getD rZc 7 5 (by decide)]
  rw [hisFEq] at h1
  have hisFC : ((List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get (decodeEF3List rZc 7) i))) EF3.one).canonical := by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  have h2 := hLoop2 6 r144 EF3.one
    (encodeEF3_24 ((List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get (decodeEF3List rZc 7) i))) EF3.one) ::
     encodeEF3_24 alpha :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest)
    (by decide) (by decide) hr144Sz air_ef3_one_canon (fun i hi => by rw [hr144Ext i hi]; exact hrC i (by omega))
  have hisLEq : (List.range 6).foldl (fun a i => EF3.mul a (decodeEF3_24 (r144.extract (24 * i) (24 * (i + 1))))) EF3.one =
      (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get (decodeEF3List rZc 7) i)) EF3.one := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, ef3Get]
    rw [hr144Ext 0 (by decide), hr144Ext 1 (by decide), hr144Ext 2 (by decide), hr144Ext 3 (by decide), hr144Ext 4 (by decide), hr144Ext 5 (by decide),
        air_decodeEF3List_getD rZc 7 0 (by decide), air_decodeEF3List_getD rZc 7 1 (by decide), air_decodeEF3List_getD rZc 7 2 (by decide),
        air_decodeEF3List_getD rZc 7 3 (by decide), air_decodeEF3List_getD rZc 7 4 (by decide), air_decodeEF3List_getD rZc 7 5 (by decide)]
  rw [hisLEq] at h2
  have hisLC : ((List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get (decodeEF3List rZc 7) i)) EF3.one).canonical := by
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hPre1 h1) (hMid _ hisFC)) h2) (hPost _ _ hisLC))

/-! ## Section 4: Phase 2a (`EXPAND_EQ` + `prog320` Loop 3, ops 73..143) & Phase 2b (ops 143..201) -/

private theorem air_packed_mul_scalar {M : Nat} {w : Int} {s : Nat}
    (hw : PackedBound M w) (hs : s ≤ PNat) (hM : M * PNat < 256 ^ 17) :
    PackedBound (M * s + 1) (w * Int.ofNat s) ∧
    unpack17 (w * Int.ofNat s) = ef3Scale (unpack17 w) (Int.ofNat s % P) := by
  have h17 : M < 256 ^ 17 := by
    have h1 : 1 ≤ PNat := by decide
    have : M * 1 ≤ M * PNat := Nat.mul_le_mul_left M h1
    omega
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hw
  have hmul : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * Int.ofNat s =
      Int.ofNat ((x0 * s) + 256 ^ 17 * ((x1 * s) + 256 ^ 17 * (x2 * s))) := by
    apply congrArg Int.ofNat
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]
  have hlt0 : x0 * s < M * s + 1 := by
    have : x0 * s ≤ M * s := Nat.mul_le_mul_right s (by omega); omega
  have hlt1 : x1 * s < M * s + 1 := by
    have : x1 * s ≤ M * s := Nat.mul_le_mul_right s (by omega); omega
  have hlt2 : x2 * s < M * s + 1 := by
    have : x2 * s ≤ M * s := Nat.mul_le_mul_right s (by omega); omega
  have hMs : M * s < 256 ^ 17 := by
    have : M * s ≤ M * PNat := Nat.mul_le_mul_left M hs; omega
  refine ⟨⟨x0 * s, x1 * s, x2 * s, hlt0, hlt1, hlt2, hmul⟩, ?_⟩
  rw [hmul, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold ef3Scale
  congr 1 <;> (simp only [Int.ofNat_eq_coe, Int.natCast_mul]; rw [air_int_mul_mod_l, air_int_mul_mod_r])

private theorem air_packed_add_unp {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hM : M1 + M2 < 256 ^ 17) :
    PackedBound (M1 + M2) (u + v) ∧ unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  obtain ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩ := hu
  obtain ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩ := hv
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

private theorem air_decodeNatLE_lt : ∀ (l : List UInt8), decodeNatLE l < 256 ^ l.length
  | [] => by decide
  | b :: tl => by
    have ih := air_decodeNatLE_lt tl
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]; omega

private theorem air_bin2num_u16 (bs : ByteArray) (hsz : bs.size = 2) :
    decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) ∧
    decodeNatLE bs.data.toList < 65536 ∧
    (bs ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
  have hle : decodeNatLE bs.data.toList < 256 ^ 2 := by
    have := air_decodeNatLE_lt bs.data.toList
    have hlen : bs.data.toList.length = 2 := by simpa [ByteArray.size] using hsz
    rw [hlen] at this; exact this
  have hsz3 : (bs ++ ByteArray.mk #[0x00]).data.size = 3 := by
    change (bs ++ ByteArray.mk #[0x00]).size = 3; rw [mv2_ba_size_append, hsz]; decide
  exact ⟨decodeScriptNum_append_zero bs, by omega, by omega⟩

private theorem air_bin2num_u64 (bs : ByteArray) (hsz : bs.size = 8) :
    decodeScriptNum (bs ++ ByteArray.mk #[0x00]) = Int.ofNat (decodeNatLE bs.data.toList) ∧
    decodeNatLE bs.data.toList < 256 ^ 8 ∧
    (bs ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
  have hle : decodeNatLE bs.data.toList < 256 ^ 8 := by
    have := air_decodeNatLE_lt bs.data.toList
    have hlen : bs.data.toList.length = 8 := by simpa [ByteArray.size] using hsz
    rw [hlen] at this; exact this
  have hsz9 : (bs ++ ByteArray.mk #[0x00]).data.size = 9 := by
    change (bs ++ ByteArray.mk #[0x00]).size = 9; rw [mv2_ba_size_append, hsz]; decide
  exact ⟨decodeScriptNum_append_zero bs, hle, by omega⟩

set_option maxHeartbeats 800000 in
private theorem fn80_phase2a (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (notLastB isLastB isFirstB alphaB stateOut stateIn prog320 next col rZc : ByteArray) (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hprogSz : prog320.size = 320)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hprogImmC : ∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k))) :
    let colL := decodeEF3List col 32
    let isPc := expandEqBitsEF3 ((colL.drop 11).take 5)
    let progCtlV := (List.range 32).foldl (fun acc k =>
      EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k))))) EF3.zero
    let progImmV := (List.range 32).foldl (fun acc k =>
      EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P))) EF3.zero
    RunsTo 4316
      { ops := mv2FnOps_80, ip := 73, codeSep := cs,
        stack := notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 143, codeSep := cs,
        stack := encodeEF3_24 progImmV :: encodeEF3_24 progCtlV ::
                 notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk3 := air_lk_small htbl 3 0x03 mv2FnBody_3 (air_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk9 := air_lk_small htbl 9 0x09 mv2FnBody_9 (air_enc_small 9 (by decide) (by decide)) mv2FnLookup_9
  have hlk35 := mv2FnLookup_of_hasTable htbl mv2FnLookup_35
  let frame10 := notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
  let colTail := col.extract 264 768
  have hcolTailSz : colTail.size = 504 := by rw [ba_size_extract col 264 768 (by omega), hcolSz]; decide
  have hpcEq : colTail.extract 0 120 = col.extract 264 384 := by
    have h := ba_extract_extract col 264 768 0 120 (by decide) (by omega); simpa only [Nat.add_zero] using h
  have hpcSz : (col.extract 264 384).size = 120 := by rw [ba_size_extract col 264 384 (by omega), hcolSz]; decide
  have hpcSub : ∀ i < 5, (col.extract 264 384).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (11 + i)) (24 * (11 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 264 384 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 264 + 24 * i = 24 * (11 + i) by omega,
        show 24 * (11 + i) + 24 = 24 * (11 + i + 1) by omega] at h; exact h
  have hpcC : ∀ i < 5, (decodeEF3_24 ((col.extract 264 384).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hpcSub i hi]; exact hcolC (11 + i) (by omega)
  have hdecPc : decodeEF3List (col.extract 264 384) 5 = ((decodeEF3List col 32).drop 11).take 5 := by
    apply List.ext_getElem
    · rw [mv2_decodeEF3List_length, List.length_take, List.length_drop, mv2_decodeEF3List_length]; decide
    · intro i h1 h2
      have hi : i < 5 := by rw [mv2_decodeEF3List_length] at h1; exact h1
      have hg1 := air_decodeEF3List_getD (col.extract 264 384) 5 i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hg1
      have hg2 := air_decodeEF3List_getD col 32 (11 + i) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mv2_decodeEF3List_length]; omega)] at hg2
      simp only [Option.getD_some, List.getElem_take, List.getElem_drop] at hg1 hg2 ⊢
      rw [hg1, hpcSub i hi, ← hg2]
  let pcBits := decodeEF3List (col.extract 264 384) 5
  have hpcBitsLen : pcBits.length = 5 := mv2_decodeEF3List_length _ 5
  have hpcBitsC : ∀ r ∈ pcBits, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi5 : i < 5 := by rw [hpcBitsLen] at hi; exact hi
    have hg := air_decodeEF3List_getD (col.extract 264 384) 5 i hi5
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hpcC i hi5
  let ws := expandEqSpec pcBits
  let isPc := expandEqBitsEF3 pcBits
  have ⟨hwsLen, hwsMap⟩ := air_expandEqSpec_map pcBits (by omega) (by omega) hpcBitsC
  have hwsLen32 : ws.length = 32 := by simpa [hpcBitsLen] using hwsLen
  have hisPcLen : isPc.length = 32 := by rw [air_expandEqBits_length, hpcBitsLen]
  have ⟨bs, hbsLen, hbsSum, hbsBd⟩ := air_expandEqSpec_sumBound5 pcBits hpcBitsLen hpcBitsC
  have hpickProg : (ws.map encodeScriptNum ++ frame10)[38]? = some prog320 := by
    rw [List.getElem?_append_right (by simp [hwsLen32]), show 38 - (ws.map encodeScriptNum).length = 6 by simp [hwsLen32]]; rfl
  have hPre : RunsTo 2914
      { ops := mv2FnOps_80, ip := 73, codeSep := cs, stack := frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 90, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: prog320.extract 64 320 :: prog320.extract 0 64 ::
                 (ws.map encodeScriptNum ++ frame10),
        altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2897 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 23 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 24 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 25 (by decide)) (by decide) (by decide)
    rw [air_enc_264]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 26 (by decide)) (fitsNum_small 264 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 27 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 28 (by decide)) (by decide) (by decide)
    rw [air_enc_120]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 29 (by decide)) (fitsNum_small 120 (by decide)) (by rw [hcolTailSz]; decide)
    rw [hpcEq]
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 30 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x23]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn35_EXPAND_EQ hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 32 (by decide)) hlk35 decode_mv2FnBody_35
      ⟨hcfg, htbl, rfl, rfl, 5, col.extract 264 384, frame10, by decide, by decide, hpcSz, hpcC, by decide, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 33 (by decide)) (by decide) (by decide)
    rw [air_enc_38]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 34 (by decide)) (fitsNum_small 38 (by decide)) hpickProg
    apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 35 (by decide)) (by decide) (by decide)
    rw [air_enc_64]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 36 (by decide)) (fitsNum_small 64 (by decide)) (by omega)
    rw [hprogSz]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 37 (by decide)) (by decide) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 38 (by decide)) (by decide) (by decide)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 39 (by decide))
  let ctlTerm (k : Nat) : EF3 := ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k)))
  let immTerm (k : Nat) : EF3 := ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P)
  have hLoop : ∀ (m : Nat) (accImm accCtl : Int),
      1 ≤ m → m ≤ 32 →
      PackedBound ((bs.take (32 - m)).sum * PNat + (32 - m) + 1) accImm →
      PackedBound ((bs.take (32 - m)).sum * 65536 + (32 - m) + 1) accCtl →
      ∃ accImmF accCtlF,
        PackedBound (bs.sum * PNat + 33) accImmF ∧
        PackedBound (bs.sum * 65536 + 33) accCtlF ∧
        unpack17 accImmF = (List.range m).reverse.foldl (fun a j => EF3.add a (immTerm j)) (unpack17 accImm) ∧
        unpack17 accCtlF = (List.range m).reverse.foldl (fun a j => EF3.add a (ctlTerm j)) (unpack17 accCtl) ∧
        RunsTo (41 * m)
          { ops := mv2FnOps_80, ip := 90, codeSep := cs,
            stack := encodeScriptNum accImm :: encodeScriptNum accCtl ::
                     prog320.extract 64 (64 + 8 * m) :: prog320.extract 0 (2 * m) ::
                     ((ws.drop (32 - m)).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 131, codeSep := cs,
            stack := encodeScriptNum accImmF :: encodeScriptNum accCtlF ::
                     ByteArray.empty :: ByteArray.empty :: frame10,
            altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro m; induction m with
    | zero => intro _ _ h1; omega
    | succ k ih =>
      intro accImm accCtl _ hk hImmB hCtlB
      have hact1 : executionIsActive (.loop 89 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let idxW := 32 - (k + 1)
      have hidxW : idxW < ws.length := by dsimp only [idxW]; rw [hwsLen32]; omega
      have hidxB : idxW < bs.length := by dsimp only [idxW]; rw [hbsLen]; omega
      have hkIsPc : k < isPc.length := by rw [hisPcLen]; omega
      let w := ws.getD idxW 0
      let bw := bs.getD idxW 0
      have hwDrop : ws.drop idxW = w :: ws.drop (32 - k) := by
        rw [List.drop_eq_getElem_cons hidxW, show idxW + 1 = 32 - k by omega]
        simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxW, Option.getD_some]
      have hsumStep : (bs.take (32 - k)).sum = (bs.take idxW).sum + bw := by
        have htk : bs.take (32 - k) = bs.take idxW ++ [bw] := by
          rw [show 32 - k = idxW + 1 by omega, List.take_succ, List.getElem?_eq_getElem hidxB]
          simp only [Option.toList, bw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxB, Option.getD_some]
        rw [htk, air_list_sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hsumLe : (bs.take (32 - k)).sum ≤ bs.sum := by
        have hsp := List.take_append_drop (32 - k) bs
        have := congrArg List.sum hsp
        rw [air_list_sum_append] at this; omega
      have hbwLe : bw ≤ bs.sum := by omega
      have hwB : PackedBound bw w := hbsBd idxW (by omega)
      have hwUnp : unpack17 w = ef3Get isPc k := by
        have hmapElem : (ws.map unpack17)[idxW]? = some (unpack17 w) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hidxW]
          simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxW, Option.getD_some]; rfl
        have hrevLen : idxW < isPc.reverse.length := by rw [List.length_reverse, hisPcLen]; omega
        rw [hwsMap, List.getElem?_eq_getElem hrevLen, List.getElem_reverse] at hmapElem
        have heq := Option.some.inj hmapElem
        unfold ef3Get; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkIsPc, Option.getD_some]
        have hgetEq : ∀ {a b : Nat} (ha : a < isPc.length) (hb : b < isPc.length), a = b → isPc[a]'ha = isPc[b]'hb :=
          fun _ _ h => by subst h; rfl
        exact heq.symm.trans (hgetEq _ _ (by rw [hisPcLen]; omega))
      let ctlCur := prog320.extract 0 (2 * (k + 1))
      let immCur := prog320.extract 64 (64 + 8 * (k + 1))
      have hctlCurSz : ctlCur.size = 2 * (k + 1) := by rw [ba_size_extract prog320 0 _ (by omega), hprogSz]; omega
      have himmCurSz : immCur.size = 8 * (k + 1) := by rw [ba_size_extract prog320 64 _ (by omega), hprogSz]; omega
      have hctlPre : ctlCur.extract 0 (2 * k) = prog320.extract 0 (2 * k) := by
        have h := ba_extract_extract prog320 0 (2 * (k + 1)) 0 (2 * k) (by omega) (by omega); simpa using h
      have hctlTail : ctlCur.extract (2 * k) ctlCur.size = prog320.extract (2 * k) (2 * k + 2) := by
        rw [hctlCurSz]; have h := ba_extract_extract prog320 0 (2 * (k + 1)) (2 * k) 2 (by omega) (by omega)
        simpa [show 2 * k + 2 = 2 * (k + 1) by omega] using h
      have himmPre : immCur.extract 0 (8 * k) = prog320.extract 64 (64 + 8 * k) := by
        have h := ba_extract_extract prog320 64 (64 + 8 * (k + 1)) 0 (8 * k) (by omega) (by omega); simpa using h
      have himmTail : immCur.extract (8 * k) immCur.size = prog320.extract (64 + 8 * k) (64 + 8 * k + 8) := by
        rw [himmCurSz]; have h := ba_extract_extract prog320 64 (64 + 8 * (k + 1)) (8 * k) 8 (by omega) (by omega)
        simpa [show 64 + 8 * k + 8 = 64 + 8 * (k + 1) by omega] using h
      let ctlVal := readU16LE prog320 (2 * k)
      let immValN := decodeNatLE (prog320.extract (64 + 8 * k) (64 + 8 * k + 8)).data.toList
      have hctlTailSz : (prog320.extract (2 * k) (2 * k + 2)).size = 2 := by rw [ba_size_extract prog320 _ _ (by omega), hprogSz]; omega
      have himmTailSz : (prog320.extract (64 + 8 * k) (64 + 8 * k + 8)).size = 8 := by rw [ba_size_extract prog320 _ _ (by omega), hprogSz]; omega
      have ⟨hctlDec, hctlLt, hctlCatSz⟩ := air_bin2num_u16 _ hctlTailSz
      have ⟨himmDec, himmLt, himmCatSz⟩ := air_bin2num_u64 _ himmTailSz
      have himmLtP : immValN < PNat := by
        have hc := hprogImmC k (by omega)
        have hP : (P : Int) = Int.ofNat PNat := rfl
        have hlt := hc.2; unfold readU64LEInt at hlt
        rw [hP] at hlt; exact Int.ofNat_lt.mp hlt
      have hctlLtP : ctlVal < PNat := by
        have h1 : 65536 < PNat := by decide
        have h2 : ctlVal < 65536 := hctlLt
        omega
      have hBig : (62 * PNat + 2) * PNat + 33 < 128 * 256 ^ 16 := by decide
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      have hbwPN : bw * PNat < 256 ^ 17 := by
        have : bw * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega); omega
      have ⟨hImmMulB, hImmMulU⟩ := air_packed_mul_scalar hwB (by omega : immValN ≤ PNat) hbwPN
      have ⟨hCtlMulB, hCtlMulU⟩ := air_packed_mul_scalar hwB (by omega : ctlVal ≤ PNat) hbwPN
      have hImmM1 : bw * immValN + 1 + ((bs.take idxW).sum * PNat + idxW + 1) < 256 ^ 17 := by
        have h1 : bw * immValN ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        have h2 : (bs.take idxW).sum * PNat + bw * PNat = (bs.take (32 - k)).sum * PNat := by rw [hsumStep, Nat.add_mul]
        have h3 : (bs.take (32 - k)).sum * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega
      have hctl65 : ctlVal ≤ 65536 := by have : ctlVal < 65536 := hctlLt; omega
      have hCtlM1 : bw * ctlVal + 1 + ((bs.take idxW).sum * 65536 + idxW + 1) < 256 ^ 17 := by
        have h1 : bw * ctlVal ≤ bw * 65536 := Nat.mul_le_mul_left bw hctl65
        have h2 : (bs.take idxW).sum * 65536 + bw * 65536 = (bs.take (32 - k)).sum * 65536 := by rw [hsumStep, Nat.add_mul]
        have h3 : (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * PNat := by
          have : 65536 ≤ PNat := by decide
          calc (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * 65536 := Nat.mul_le_mul_right 65536 (by omega)
            _ ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_left _ this
        omega
      have hImmB' : PackedBound ((bs.take idxW).sum * PNat + idxW + 1) accImm := hImmB
      have hCtlB' : PackedBound ((bs.take idxW).sum * 65536 + idxW + 1) accCtl := hCtlB
      have ⟨hImmAddB0, hImmAddU⟩ := air_packed_add_unp hImmMulB hImmB' hImmM1
      have ⟨hCtlAddB0, hCtlAddU⟩ := air_packed_add_unp hCtlMulB hCtlB' hCtlM1
      have hImmAddB : PackedBound ((bs.take (32 - k)).sum * PNat + (32 - k) + 1) (w * Int.ofNat immValN + accImm) := by
        refine packedBound_mono ?_ hImmAddB0
        have h1 : bw * immValN ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        rw [hsumStep, Nat.add_mul]; omega
      have hCtlAddB : PackedBound ((bs.take (32 - k)).sum * 65536 + (32 - k) + 1) (w * Int.ofNat ctlVal + accCtl) := by
        refine packedBound_mono ?_ hCtlAddB0
        have h1 : bw * ctlVal ≤ bw * 65536 := Nat.mul_le_mul_left bw hctl65
        rw [hsumStep, Nat.add_mul]; omega
      have hCtlModEq : Int.ofNat ctlVal % P = Int.ofNat ctlVal :=
        Int.emod_eq_of_lt (Int.ofNat_nonneg _) (by have : (P : Int) = Int.ofNat PNat := rfl; rw [this]; exact Int.ofNat_lt.mpr hctlLtP)
      have hImmU' : unpack17 (w * Int.ofNat immValN + accImm) = EF3.add (unpack17 accImm) (immTerm k) := by
        rw [hImmAddU, air_ef3_add_comm, hImmMulU, hwUnp]; rfl
      have hCtlU' : unpack17 (w * Int.ofNat ctlVal + accCtl) = EF3.add (unpack17 accCtl) (ctlTerm k) := by
        rw [hCtlAddU, air_ef3_add_comm, hCtlMulU, hwUnp, hCtlModEq]
      have hsubCtl : Int.ofNat ctlCur.data.size - Int.ofNat 2 = Int.ofNat (2 * k) := by
        change Int.ofNat ctlCur.size - Int.ofNat 2 = Int.ofNat (2 * k); rw [hctlCurSz]; simp only [Int.ofNat_eq_coe]; omega
      have hsubImm : Int.ofNat immCur.data.size - Int.ofNat 8 = Int.ofNat (8 * k) := by
        change Int.ofNat immCur.size - Int.ofNat 8 = Int.ofNat (8 * k); rw [himmCurSz]; simp only [Int.ofNat_eq_coe]; omega
      have hctlPreSz : (prog320.extract 0 (2 * k)).data.size = 2 * k := by
        change (prog320.extract 0 (2 * k)).size = 2 * k; rw [ba_size_extract prog320 0 _ (by omega), hprogSz]; omega
      have hfitW : FitsNum w := packedBound_fitsNum (by
        have hsmall : 62 * PNat + 2 < 128 * 256 ^ 16 := by decide
        omega) hwB
      have hfitImmMul : FitsNum (w * Int.ofNat immValN) := packedBound_fitsNum (by
        have h1 : bw * immValN ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        have h2 : bw * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega) hImmMulB
      have hfitCtlMul : FitsNum (w * Int.ofNat ctlVal) := packedBound_fitsNum (by
        have h1 : bw * ctlVal ≤ bw * PNat := Nat.mul_le_mul_left bw (by omega)
        have h2 : bw * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega) hCtlMulB
      have hfitImmAcc : FitsNum accImm := packedBound_fitsNum (by
        have h1 : (bs.take idxW).sum ≤ bs.sum := by
          have := congrArg List.sum (List.take_append_drop idxW bs); rw [air_list_sum_append] at this; omega
        have h2 : (bs.take idxW).sum * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        dsimp only [idxW] at h2 ⊢; omega) hImmB
      have hfitCtlAcc : FitsNum accCtl := packedBound_fitsNum (by
        have h1 : (bs.take idxW).sum ≤ bs.sum := by
          have := congrArg List.sum (List.take_append_drop idxW bs); rw [air_list_sum_append] at this; omega
        have h2 : (bs.take idxW).sum * 65536 ≤ (62 * PNat + 2) * PNat := by
          have : 65536 ≤ PNat := by decide
          calc (bs.take idxW).sum * 65536 ≤ (62 * PNat + 2) * 65536 := Nat.mul_le_mul_right 65536 (by omega)
            _ ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_left _ this
        dsimp only [idxW] at h2 ⊢; omega) hCtlB
      have hfitImmNew : FitsNum (w * Int.ofNat immValN + accImm) := packedBound_fitsNum (by
        have h2 : (bs.take (32 - k)).sum * PNat ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_right PNat (by omega)
        omega) hImmAddB
      have hfitCtlNew : FitsNum (w * Int.ofNat ctlVal + accCtl) := packedBound_fitsNum (by
        have : 65536 ≤ PNat := by decide
        have h2 : (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * PNat :=
          calc (bs.take (32 - k)).sum * 65536 ≤ (62 * PNat + 2) * 65536 := Nat.mul_le_mul_right 65536 (by omega)
            _ ≤ (62 * PNat + 2) * PNat := Nat.mul_le_mul_left _ this
        omega) hCtlAddB
      have himmPreSz : (prog320.extract 64 (64 + 8 * k)).data.size = 8 * k := by
        change (prog320.extract 64 (64 + 8 * k)).size = 8 * k; rw [ba_size_extract prog320 64 _ (by omega), hprogSz]; omega
      have hfitImmVal : FitsNum (Int.ofNat immValN) :=
        fitsNum_small immValN (by have hP10 : PNat < 256 ^ 10 := (by decide); omega)
      have hBody : RunsTo 40
          { ops := mv2FnOps_80, ip := 90, codeSep := cs,
            stack := encodeScriptNum accImm :: encodeScriptNum accCtl :: immCur :: ctlCur ::
                     ((ws.drop idxW).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 130, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (8 * k) == 0) then 1 else 0) ::
                     encodeScriptNum (w * Int.ofNat immValN + accImm) ::
                     encodeScriptNum (w * Int.ofNat ctlVal + accCtl) ::
                     prog320.extract 64 (64 + 8 * k) :: prog320.extract 0 (2 * k) ::
                     ((ws.drop (32 - k)).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        rw [hwDrop]; simp only [List.map_cons, List.cons_append]
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_smallInt 3 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 40 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 41 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 42 (by decide))
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 43 (by decide))
        apply rt_sub hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 44 (by decide)) (fitsNum_small _ (by change ctlCur.size < 256 ^ 10; omega)) (fitsNum_small 2 (by decide)) (by rw [hsubCtl]; exact fitsNum_small _ (by omega))
        rw [hsubCtl]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 45 (by decide)) (fitsNum_small _ (by omega)) (by omega)
        rw [hctlPre, hctlTail]
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 46 (by decide)) (by decide) (by decide)
        apply rt_cat hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 47 (by decide)) hctlCatSz
        have hctlDec' : decodeScriptNum (prog320.extract (2 * k) (2 * k + 2) ++ ByteArray.mk #[0x00]) = Int.ofNat ctlVal := hctlDec
        apply rt_bin2num hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 48 (by decide)) hctlCatSz (by rw [hctlDec']; exact fitsNum_small ctlVal (by have : ctlVal < 65536 := hctlLt; omega))
        rw [hctlDec']
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c1 49 (by decide))
        apply rt_smallInt 3 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 0 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 1 (by decide)) (fitsNum_small 3 (by decide)) rfl
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 2 (by decide))
        apply rt_smallInt 8 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 3 (by decide))
        apply rt_sub hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 4 (by decide)) (fitsNum_small _ (by change immCur.size < 256 ^ 10; omega)) (fitsNum_small 8 (by decide)) (by rw [hsubImm]; exact fitsNum_small _ (by omega))
        rw [hsubImm]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 5 (by decide)) (fitsNum_small _ (by omega)) (by omega)
        rw [himmPre, himmTail]
        apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 6 (by decide)) (by decide) (by decide)
        apply rt_cat hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 7 (by decide)) himmCatSz
        have himmDec' : decodeScriptNum (prog320.extract (64 + 8 * k) (64 + 8 * k + 8) ++ ByteArray.mk #[0x00]) = Int.ofNat immValN := himmDec
        apply rt_bin2num hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 8 (by decide)) himmCatSz (by rw [himmDec']; exact hfitImmVal)
        rw [himmDec']
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 9 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 10 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 11 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_dup hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 12 (by decide))
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 13 (by decide))
        apply rt_mul hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 14 (by decide)) hfitW hfitImmVal hfitImmMul
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 15 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 16 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 17 (by decide)) hfitImmMul hfitImmAcc hfitImmNew
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 18 (by decide))
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 19 (by decide))
        apply rt_mul hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 20 (by decide)) hfitW (fitsNum_small ctlVal (by omega)) hfitCtlMul
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 21 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 22 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_add hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 23 (by decide)) hfitCtlMul hfitCtlAcc hfitCtlNew
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 24 (by decide))
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 25 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 26 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 27 (by decide))
        rw [himmPreSz]
        apply rt_nip hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 28 (by decide))
        apply rt_not hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 29 (by decide)) (fitsNum_small (8 * k) (by omega))
        exact runsTo_refl _
      cases k with
      | zero =>
        have hdrop32 : ws.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
        have hctlE : prog320.extract 0 0 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (prog320.extract 0 0).size = 0; rw [ba_size_extract prog320 0 0 (by omega)]; omega
          · intro _ h; change _ < (prog320.extract 0 0).size at h; rw [ba_size_extract prog320 0 0 (by omega)] at h; omega
        have himmE : prog320.extract 64 64 = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · change (prog320.extract 64 64).size = 0; rw [ba_size_extract prog320 64 64 (by omega)]; omega
          · intro _ h; change _ < (prog320.extract 64 64).size at h; rw [ba_size_extract prog320 64 64 (by omega)] at h; omega
        simp only [Nat.sub_zero, hdrop32, Nat.mul_zero, Nat.add_zero, hctlE, himmE, beq_self_eq_true, ↓reduceIte, List.map_nil, List.nil_append] at hBody
        have htake32 : bs.take 32 = bs := List.take_of_length_le (by omega)
        rw [show 32 - 0 = 32 by decide, htake32] at hImmAddB hCtlAddB
        have hExit := runsTo_until_exit
          { ops := mv2FnOps_80, ip := 130, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum (w * Int.ofNat immValN + accImm) ::
                     encodeScriptNum (w * Int.ofNat ctlVal + accCtl) :: ByteArray.empty :: ByteArray.empty :: frame10,
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          89 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 30 (by decide)) rfl rfl mv2_toBool_one
        exact ⟨w * Int.ofNat immValN + accImm, w * Int.ofNat ctlVal + accCtl,
               packedBound_mono (by omega) hImmAddB, packedBound_mono (by omega) hCtlAddB,
               by simpa using hImmU', by simpa using hCtlU', rt_cast_cost (by decide) (runsTo_trans hBody hExit)⟩
      | succ k' =>
        have hcond : (Int.ofNat (8 * (k' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv2FnOps_80, ip := 130, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum (w * Int.ofNat immValN + accImm) ::
                     encodeScriptNum (w * Int.ofNat ctlVal + accCtl) ::
                     prog320.extract 64 (64 + 8 * (k' + 1)) :: prog320.extract 0 (2 * (k' + 1)) ::
                     ((ws.drop (32 - (k' + 1))).map encodeScriptNum ++ frame10),
            altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          89 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 30 (by decide)) rfl rfl mv2_toBool_zero
        have ⟨accImmF, accCtlF, hIFB, hCFB, hIFU, hCFU, hRec⟩ := ih _ _ (by omega) (by omega) hImmAddB hCtlAddB
        refine ⟨accImmF, accCtlF, hIFB, hCFB, ?_, ?_, rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)⟩
        · rw [hIFU, hImmU']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
        · rw [hCFU, hCtlU']; simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
  have ⟨accImmF, accCtlF, hIFB, hCFB, hIFU, hCFU, hMain⟩ := hLoop 32 0 0 (by decide) (by decide)
    (by simpa using air_packedBound_one) (by simpa using air_packedBound_one)
  have hIFB' : PackedBound ((62 * PNat + 2) * PNat + 33) accImmF :=
    packedBound_mono (by have := Nat.mul_le_mul_right PNat hbsSum; omega) hIFB
  have hCFB' : PackedBound ((62 * PNat + 2) * 65536 + 33) accCtlF :=
    packedBound_mono (by have := Nat.mul_le_mul_right 65536 hbsSum; omega) hCFB
  have hIFU' : unpack17 accImmF = (List.range 32).foldl (fun a j => EF3.add a (immTerm j)) EF3.zero := by
    rw [hIFU, air_unpack17_zero]; exact air_foldl_ef3_add_rev immTerm (fun _ => air_ef3_scale_canon _ _) (List.range 32)
  have hCFU' : unpack17 accCtlF = (List.range 32).foldl (fun a j => EF3.add a (ctlTerm j)) EF3.zero := by
    rw [hCFU, air_unpack17_zero]; exact air_foldl_ef3_add_rev ctlTerm (fun _ => air_ef3_scale_canon _ _) (List.range 32)
  have hPost : RunsTo 90
      { ops := mv2FnOps_80, ip := 131, codeSep := cs,
        stack := encodeScriptNum accImmF :: encodeScriptNum accCtlF :: ByteArray.empty :: ByteArray.empty :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 143, codeSep := cs,
        stack := encodeEF3_24 (unpack17 accImmF) :: encodeEF3_24 (unpack17 accCtlF) :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 19 + (1 + (1 + 20 + (1 + (1 + (1 + 19 + (1 + (1 + 20 + (1 + (1 + (1 + 0)))))))))))) (by decide)
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 31 (by decide))
    apply air_rt_unpkSk hcfg hact hlk9 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 32 (by decide)) hIFB' (by decide)
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 33 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 34 (by decide)) hlk3 decode_mv2FnBody_3 ⟨hcfg, rfl, rfl, rfl, unpack17 accImmF, _, air_unpack17_canon _, rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 35 (by decide))
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 36 (by decide))
    apply air_rt_unpkSk hcfg hact hlk9 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 37 (by decide)) hCFB' (by decide)
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 38 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 39 (by decide)) hlk3 decode_mv2FnBody_3 ⟨hcfg, rfl, rfl, rfl, unpack17 accCtlF, _, air_unpack17_canon _, rfl, rfl⟩
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 40 (by decide))
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 41 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 42 (by decide))
    exact runsTo_refl _
  rw [hIFU', hCFU'] at hPost
  have hpcMatch : isPc = expandEqBitsEF3 (((decodeEF3List col 32).drop 11).take 5) := by
    dsimp only [isPc, pcBits]; rw [hdecPc]
  simp only [immTerm, ctlTerm, hpcMatch] at hPost
  have hMain' : RunsTo (41 * 32)
      { ops := mv2FnOps_80, ip := 90, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum 0 :: prog320.extract 64 320 :: prog320.extract 0 64 ::
                 (ws.map encodeScriptNum ++ frame10),
        altStack := altOut, controlStack := .loop 89 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 131, codeSep := cs,
        stack := encodeScriptNum accImmF :: encodeScriptNum accCtlF :: ByteArray.empty :: ByteArray.empty :: frame10,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    simpa only [show 64 + 8 * 32 = 320 by decide, show 2 * 32 = 64 by decide, show 32 - 32 = 0 by decide, List.drop_zero] using hMain
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain') hPost)

set_option maxHeartbeats 800000 in
private theorem fn80_phase2b (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (progImmB progCtlB notLastB isLastB isFirstB stateOut stateIn prog320 next col rZc : ByteArray) (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
    let muxDst := ef3Dot (expandEqBitsEF3 ((colL.drop 20).take 3)) (colL.take 8)
    let muxSrc := ef3Dot (expandEqBitsEF3 ((colL.drop 23).take 3)) (colL.take 8)
    RunsTo 7184
      { ops := mv2FnOps_80, ip := 143, codeSep := cs,
        stack := progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: encodeEF3_24 alpha ::
                 stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 201, codeSep := cs,
        stack := encodeScriptNum 0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
                 encodeEF3_24 muxSrc :: encodeEF3_24 muxDst :: isDstB :: isOpB ::
                 progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: encodeEF3_24 alpha ::
                 stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk3 := air_lk_small htbl 3 0x03 mv2FnBody_3 (air_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk16 := air_lk_small htbl 16 0x10 mv2FnBody_16 (air_enc_small 16 (by decide) (by decide)) mv2FnLookup_16
  have hlk38 := mv2FnLookup_of_hasTable htbl mv2FnLookup_38
  have hlk64 := mv2FnLookup_of_hasTable htbl mv2FnLookup_64
  let alphaB := encodeEF3_24 alpha
  have halphaBSz : alphaB.size = 24 := encodeEF3_24_size alpha
  have hdecAlpha : decodeEF3_24 (alphaB.extract 0 (0 + 24)) = alpha := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full alphaB 24 halphaBSz, decodeEF3_24_encodeEF3_24 _ halphaC]
  have hcol384Sz : (col.extract 384 768).size = 384 := by rw [ba_size_extract col 384 768 (by omega), hcolSz]; decide
  have hcol480Sz : (col.extract 480 768).size = 288 := by rw [ba_size_extract col 480 768 (by omega), hcolSz]; decide
  have hcol552Sz : (col.extract 552 768).size = 216 := by rw [ba_size_extract col 552 768 (by omega), hcolSz]; decide
  have hcol384_96 : (col.extract 384 768).extract 0 96 = col.extract 384 480 := by
    have h := ba_extract_extract col 384 768 0 96 (by decide) (by omega); simpa using h
  have hcol480_72 : (col.extract 480 768).extract 0 72 = col.extract 480 552 := by
    have h := ba_extract_extract col 480 768 0 72 (by decide) (by omega); simpa using h
  have hcol552_72 : (col.extract 552 768).extract 0 72 = col.extract 552 624 := by
    have h := ba_extract_extract col 552 768 0 72 (by decide) (by omega); simpa using h
  have hcol384_480Sz : (col.extract 384 480).size = 24 * 4 := by rw [ba_size_extract col 384 480 (by omega), hcolSz]; decide
  have hcol480_552Sz : (col.extract 480 552).size = 24 * 3 := by rw [ba_size_extract col 480 552 (by omega), hcolSz]; decide
  have hcol552_624Sz : (col.extract 552 624).size = 24 * 3 := by rw [ba_size_extract col 552 624 (by omega), hcolSz]; decide
  have hcol0_192Sz : (col.extract 0 192).size = 24 * 8 := by rw [ba_size_extract col 0 192 (by omega), hcolSz]; decide
  have hcolSlice : ∀ (s len : Nat), s + len ≤ 32 →
      decodeEF3List (col.extract (24 * s) (24 * (s + len))) len = ((decodeEF3List col 32).drop s).take len ∧
      (∀ i < len, (decodeEF3_24 ((col.extract (24 * s) (24 * (s + len))).extract (24 * i) (24 * (i + 1)))).canonical) := by
    intro s len hle
    have hsub : ∀ i < len, (col.extract (24 * s) (24 * (s + len))).extract (24 * i) (24 * (i + 1)) =
        col.extract (24 * (s + i)) (24 * (s + i + 1)) := fun i hi => by
      have h := ba_extract_extract col (24 * s) (24 * (s + len)) (24 * i) 24 (by omega) (by omega)
      rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 * s + 24 * i = 24 * (s + i) by omega,
          show 24 * (s + i) + 24 = 24 * (s + i + 1) by omega] at h; exact h
    refine ⟨?_, fun i hi => by rw [hsub i hi]; exact hcolC (s + i) (by omega)⟩
    apply List.ext_getElem
    · rw [mv2_decodeEF3List_length, List.length_take, List.length_drop, mv2_decodeEF3List_length]; omega
    · intro i h1 h2
      have hi : i < len := by rw [mv2_decodeEF3List_length] at h1; exact h1
      have hg1 := air_decodeEF3List_getD (col.extract (24 * s) (24 * (s + len))) len i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hg1
      have hg2 := air_decodeEF3List_getD col 32 (s + i) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [mv2_decodeEF3List_length]; omega)] at hg2
      simp only [Option.getD_some, List.getElem_take, List.getElem_drop] at hg1 hg2 ⊢
      rw [hg1, hsub i hi, ← hg2]
  have ⟨hdecOp, hcol384_480C⟩ := hcolSlice 16 4 (by decide)
  have ⟨hdecDst, hcol480_552C⟩ := hcolSlice 20 3 (by decide)
  have ⟨hdecSrc, hcol552_624C⟩ := hcolSlice 23 3 (by decide)
  have ⟨hdecR8, hcol0_192C⟩ := hcolSlice 0 8 (by decide)
  simp only [List.drop_zero] at hdecR8
  let colL := decodeEF3List col 32
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
  let isSrcB := expandEqBytesSpec ((colL.drop 23).take 3)
  have hisOpDef : expandEqBytesSpec (decodeEF3List (col.extract 384 480) 4) = isOpB := by dsimp only [isOpB, colL]; rw [hdecOp]
  have hisDstDef : expandEqBytesSpec (decodeEF3List (col.extract 480 552) 3) = isDstB := by dsimp only [isDstB, colL]; rw [hdecDst]
  have hisSrcDef : expandEqBytesSpec (decodeEF3List (col.extract 552 624) 3) = isSrcB := by dsimp only [isSrcB, colL]; rw [hdecSrc]
  have hdstLen : ((colL.drop 20).take 3).length = 3 := by simp [colL, mv2_decodeEF3List_length]
  have hsrcLen : ((colL.drop 23).take 3).length = 3 := by simp [colL, mv2_decodeEF3List_length]
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hdstCan : ∀ r ∈ (colL.drop 20).take 3, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have hsrcCan : ∀ r ∈ (colL.drop 23).take 3, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisDstSz0, _, hisDstC0, hisDstDec0⟩ := air_expandEqBytes_props _ (by rw [hdstLen]; decide) (by rw [hdstLen]; decide) hdstCan
  have ⟨hisSrcSz0, _, hisSrcC0, hisSrcDec0⟩ := air_expandEqBytes_props _ (by rw [hsrcLen]; decide) (by rw [hsrcLen]; decide) hsrcCan
  rw [hdstLen] at hisDstSz0 hisDstC0 hisDstDec0
  rw [hsrcLen] at hisSrcSz0 hisSrcC0 hisSrcDec0
  have hisDstSz : isDstB.size = 24 * 8 := hisDstSz0
  have hisSrcSz : isSrcB.size = 24 * 8 := hisSrcSz0
  have hisDstC : ∀ i < 8, (decodeEF3_24 (isDstB.extract (24 * i) (24 * (i + 1)))).canonical := hisDstC0
  have hisSrcC : ∀ i < 8, (decodeEF3_24 (isSrcB.extract (24 * i) (24 * (i + 1)))).canonical := hisSrcC0
  let muxDst := ef3Dot (expandEqBitsEF3 ((colL.drop 20).take 3)) (colL.take 8)
  let muxSrc := ef3Dot (expandEqBitsEF3 ((colL.drop 23).take 3)) (colL.take 8)
  have hmuxDstEq : ef3Dot (decodeEF3List isDstB 8) (decodeEF3List (col.extract 0 192) 8) = muxDst := by
    dsimp only [muxDst]; rw [hisDstDec0, hdecR8]
  have hmuxSrcEq : ef3Dot (decodeEF3List isSrcB 8) (decodeEF3List (col.extract 0 192) 8) = muxSrc := by
    dsimp only [muxSrc]; rw [hisSrcDec0, hdecR8]
  have hdotC : ∀ l1 l2, (ef3Dot l1 l2).canonical := by
    intro l1; induction l1 with
    | nil => intro l2; cases l2 <;> exact mv2_ef3_zero_canon
    | cons _ _ _ => intro l2; cases l2 with | nil => exact mv2_ef3_zero_canon | cons _ _ => exact mv2_ef3_add_canon _ _
  have hmuxDstC : muxDst.canonical := hdotC _ _
  have hmuxSrcC : muxSrc.canonical := hdotC _ _
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2364 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1201 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1114 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1201 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1114 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 61 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 43 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 44 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 45 (by decide)) (by decide) (by decide)
  rw [air_enc_384]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 46 (by decide)) (fitsNum_small 384 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 47 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 48 (by decide)) (by decide) (by decide)
  rw [air_enc_96]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c2 49 (by decide)) (fitsNum_small 96 (by decide)) (by rw [hcol384Sz]; decide)
  rw [hcol384_96]
  apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 0 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn38_EXPAND_EQ_BYTES hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 2 (by decide)) hlk38 decode_mv2FnBody_38
    ⟨hcfg, htbl, rfl, rfl, 4, (col.extract 384 480), _, by decide, by decide, hcol384_480Sz, hcol384_480C, by decide, rfl, rfl⟩
  rw [hisOpDef]
  apply rt_smallInt 11 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 3 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 4 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe0, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 5 (by decide)) (by decide) (by decide)
  rw [air_enc_480]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 6 (by decide)) (fitsNum_small 480 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 7 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 8 (by decide)) (by decide) (by decide)
  rw [air_enc_72]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 9 (by decide)) (fitsNum_small 72 (by decide)) (by rw [hcol480Sz]; decide)
  rw [hcol480_72]
  apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 10 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 11 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn38_EXPAND_EQ_BYTES hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 12 (by decide)) hlk38 decode_mv2FnBody_38
    ⟨hcfg, htbl, rfl, rfl, 3, (col.extract 480 552), _, by decide, by decide, hcol480_552Sz, hcol480_552C, by decide, rfl, rfl⟩
  rw [hisDstDef]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 13 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 14 (by decide)) (fitsNum_small 0 (by decide)) rfl
  apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 15 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 16 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 17 (by decide)) (by decide) (by decide)
  rw [air_enc_192]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 18 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 19 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 20 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn64_DOT_EF_8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 21 (by decide)) hlk64 decode_mv2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, 8, isDstB, (col.extract 0 192), _, by decide, by decide, hisDstSz, hcol0_192Sz, hisDstC, hcol0_192C, by decide, rfl, rfl⟩
  rw [hmuxDstEq]
  apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 22 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 23 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, muxDst, _, hmuxDstC, rfl, rfl⟩
  apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 24 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 25 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x28, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 26 (by decide)) (by decide) (by decide)
  rw [air_enc_552]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 27 (by decide)) (fitsNum_small 552 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 28 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 29 (by decide)) (by decide) (by decide)
  rw [air_enc_72]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 30 (by decide)) (fitsNum_small 72 (by decide)) (by rw [hcol552Sz]; decide)
  rw [hcol552_72]
  apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 31 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x26]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn38_EXPAND_EQ_BYTES hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 33 (by decide)) hlk38 decode_mv2FnBody_38
    ⟨hcfg, htbl, rfl, rfl, 3, (col.extract 552 624), _, by decide, by decide, hcol552_624Sz, hcol552_624C, by decide, rfl, rfl⟩
  rw [hisSrcDef]
  apply rt_smallInt 14 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 34 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 35 (by decide)) (fitsNum_small 14 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 36 (by decide)) (by decide) (by decide)
  rw [air_enc_192]
  apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 37 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
  rw [hcolSz]
  apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 38 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 39 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn64_DOT_EF_8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 40 (by decide)) hlk64 decode_mv2FnBody_64
    ⟨hcfg, htbl, rfl, rfl, 8, isSrcB, (col.extract 0 192), _, by decide, by decide, hisSrcSz, hcol0_192Sz, hisSrcC, hcol0_192C, by decide, rfl, rfl⟩
  rw [hmuxSrcEq]
  apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 41 (by decide))
  apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 42 (by decide)) hlk3 decode_mv2FnBody_3
    ⟨hcfg, rfl, rfl, rfl, muxSrc, _, hmuxSrcC, rfl, rfl⟩
  apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 43 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 44 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 45 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 46 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 47 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, alphaB, 0, _, fitsNum_small 0 (by decide), (by rw [halphaBSz]; decide), rfl, rfl⟩
  rw [hdecAlpha]
  apply rt_smallInt 16 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 48 (by decide))
  apply rt_invoke cert_mv2_fn16_COLSK hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c3 49 (by decide)) hlk16 decode_mv2FnBody_16
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 0 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  exact runsTo_refl _

/-! ## Section 5: Loop 4 (`GrpA[0..15]`, ops 201..229) & Straight Block 0 (ops 229..705) -/

set_option maxHeartbeats 800000 in
private theorem fn80_loop4_grpA16 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical)
    (muxSrcB muxDstB isDstB isOpB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 next col rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
    let colL := decodeEF3List col 32
    let csA16 := (List.range 16).map (fun i => EF3.mul (ef3Get colL (10 + i)) (ef3SubBase (ef3Get colL (10 + i)) 1))
    let accA16 := csA16.foldl (fun a c => airAccStep alpha c a) 0
    RunsTo 2332
      { ops := mv2FnOps_80, ip := 201, codeSep := cs,
        stack := encodeScriptNum 0 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 229, codeSep := cs,
        stack := encodeScriptNum accA16 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk4 := air_lk_small htbl 4 0x04 mv2FnBody_4 (air_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk8 := air_lk_small htbl 8 0x08 mv2FnBody_8 (air_enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk37 := mv2FnLookup_of_hasTable htbl mv2FnLookup_37
  let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
  let slice := col.extract 240 624
  have hcol240Sz : (col.extract 240 768).size = 528 := by rw [ba_size_extract col 240 768 (by omega), hcolSz]; decide
  have hsliceEq : (col.extract 240 768).extract 0 384 = slice := by
    have h := ba_extract_extract col 240 768 0 384 (by decide) (by omega); simpa using h
  have hsliceSz : slice.size = 24 * 16 := by rw [ba_size_extract col 240 624 (by omega), hcolSz]; decide
  have hsliceExt : ∀ i < 16, slice.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (10 + i)) (24 * (10 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 240 624 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 240 + 24 * i = 24 * (10 + i) by omega,
        show 24 * (10 + i) + 24 = 24 * (10 + i + 1) by omega] at h; exact h
  have hPre : RunsTo 10
      { ops := mv2FnOps_80, ip := 201, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 211, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := slice :: altOut, controlStack := .loop 210 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 1 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 2 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 3 (by decide)) (by decide) (by decide)
    rw [air_enc_240]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 4 (by decide)) (fitsNum_small 240 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 5 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 6 (by decide)) (by decide) (by decide)
    rw [air_enc_384]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 7 (by decide)) (fitsNum_small 384 (by decide)) (by rw [hcol240Sz]; decide)
    rw [hsliceEq]
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 8 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 9 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 10 (by decide))
  have hLoop : ∀ (k : Nat) (buf : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 16 → buf.size = 24 * k → PackedBound (4 * PNat ^ 2) acc →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      let csList := (List.range k).map (fun i =>
        let x := decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))
        EF3.mul x (ef3SubBase x 1))
      RunsTo (145 * k)
        { ops := mv2FnOps_80, ip := 211, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
          altStack := buf :: altOut, controlStack := .loop 210 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 227, codeSep := cs,
          stack := encodeScriptNum (csList.foldl (fun a c => airAccStep alpha c a) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
          altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ h1; omega
    | succ m ih =>
      intro buf acc _ hm hbufSz haccB hbufC
      have hact1 : executionIsActive (.loop 210 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24; let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let x0 := decodeEF3_24 head; let c0 := EF3.mul x0 (ef3SubBase x0 1)
      let acc' := airAccStep alpha c0 acc
      have hBody : RunsTo 144
          { ops := mv2FnOps_80, ip := 211, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := buf :: altOut, controlStack := .loop 210 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 226, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := rem :: altOut, controlStack := .loop 210 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 61 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 11 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 12 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 13 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 14 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 15 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 16 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 17 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_mv2_fn37_AIR_BOOL_CHK hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 18 (by decide)) hlk37 decode_mv2FnBody_37 ⟨hcfg, htbl, rfl, rfl, rfl, x0, _, hheadC, rfl, rfl⟩
        apply rt_smallInt 8 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 19 (by decide))
        apply air_rt_accStep hcfg htbl hact1 hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 20 (by decide)) halphaC (mv2_ef3_mul_canon _ _) haccB
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 21 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 22 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 23 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 24 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 25 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv2FnOps_80, ip := 226, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := ByteArray.empty :: altOut, controlStack := .loop 210 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          210 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 26 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv2FnOps_80, ip := 226, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := rem :: altOut, controlStack := .loop 210 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          210 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 26 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' (by omega) (by omega) hremSz (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccB)
          (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := air_range_succ_cons (m' + 1)
        have hmapEq : (List.range (m' + 2)).map (fun i => let x := decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))); EF3.mul x (ef3SubBase x 1)) =
            c0 :: (List.range (m' + 1)).map (fun i => let x := decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1))); EF3.mul x (ef3SubBase x 1)) := by
          rw [hrange, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          apply congrArg (c0 :: ·)
          apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; dsimp only [Function.comp]; rw [hremExt i hi]
        dsimp only; rw [hmapEq, List.foldl_cons]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hMain := hLoop 16 slice 0 (by decide) (by decide) hsliceSz air_packedBound_zero (fun i hi => by rw [hsliceExt i hi]; exact hcolC (10 + i) (by omega))
  have hcsEq : (List.range 16).map (fun i => let x := decodeEF3_24 (slice.extract (24 * i) (24 * (i + 1))); EF3.mul x (ef3SubBase x 1)) =
      (List.range 16).map (fun i => EF3.mul (ef3Get (decodeEF3List col 32) (10 + i)) (ef3SubBase (ef3Get (decodeEF3List col 32) (10 + i)) 1)) := by
    apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    dsimp only [ef3Get]; rw [hsliceExt i hi, air_decodeEF3List_getD col 32 (10 + i) (by omega)]
  rw [hcsEq] at hMain
  have hPost : RunsTo 2
      { ops := mv2FnOps_80, ip := 227, codeSep := cs,
        stack := encodeScriptNum (((List.range 16).map (fun i => EF3.mul (ef3Get (decodeEF3List col 32) (10 + i)) (ef3SubBase (ef3Get (decodeEF3List col 32) (10 + i)) 1))).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := ByteArray.empty :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 229, codeSep := cs,
        stack := encodeScriptNum (((List.range 16).map (fun i => EF3.mul (ef3Get (decodeEF3List col 32) (10 + i)) (ef3SubBase (ef3Get (decodeEF3List col 32) (10 + i)) 1))).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + 0)) (by decide)
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 27 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 28 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain) hPost)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem fn80_phase3_blk0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha progCtlV progImmV muxDst muxSrc : EF3)
    (halphaC : alpha.canonical) (hprogCtlC : progCtlV.canonical) (hprogImmC : progImmV.canonical)
    (hmuxDstC : muxDst.canonical) (hmuxSrcC : muxSrc.canonical)
    (accA16 : Int) (haccA16Bd : PackedBound (4 * PNat ^ 2) accA16)
    (isDstB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 next col rZc : ByteArray) (rest altOut : List ByteArray)
    (hcolSz : col.size = 768)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame16 := encodeEF3_24 muxSrc :: encodeEF3_24 muxDst :: isDstB :: isOpB :: encodeEF3_24 progImmV :: encodeEF3_24 progCtlV ::
                   notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
    let getCol i := colL.getD i EF3.zero
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (getCol 11) (ef3Scale (getCol 12) 2)) (ef3Scale (getCol 13) 4)) (ef3Scale (getCol 14) 8)) (ef3Scale (getCol 15) 16)
    let opVal := EF3.add (EF3.add (getCol 16) (ef3Scale (getCol 17) 2)) (EF3.add (ef3Scale (getCol 18) 4) (ef3Scale (getCol 19) 8))
    let dstVal := EF3.add (EF3.add (getCol 20) (ef3Scale (getCol 21) 2)) (ef3Scale (getCol 22) 4)
    let srcVal := EF3.add (EF3.add (getCol 23) (ef3Scale (getCol 24) 2)) (ef3Scale (getCol 25) 4)
    let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
    let csRest : List EF3 := [(EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)), (EF3.sub (getCol 8) pcBits), (EF3.sub ctlWord progCtlV), (EF3.sub (getCol 26) progImmV), (EF3.sub (getCol 27) muxDst), (EF3.sub (getCol 28) muxSrc), (EF3.mul (getCol 10) (EF3.oneMinus (getIsOp 0))), (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))), (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31)), (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.oneMinus (getCol 31)))), (EF3.mul (getIsOp 10) (getCol 28)), (EF3.mul (getIsOp 11) (EF3.sub (getCol 30) (EF3.mul (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 1)))), (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 3))), (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))), (EF3.mul (EF3.oneMinus (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)), (EF3.mul (EF3.oneMinus (EF3.add (getIsOp 7) (getIsOp 8))) (getCol 31)), (EF3.mul (getCol 31) (getCol 30))]
    let acc0 := csRest.foldl (fun a c => airAccStep alpha c a) accA16
    RunsTo 8045
      { ops := mv2FnOps_80, ip := 229, codeSep := cs,
        stack := encodeScriptNum accA16 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 705, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := air_lk_small htbl 1 0x01 mv2FnBody_1 (air_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := air_lk_small htbl 2 0x02 mv2FnBody_2 (air_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk5 := air_lk_small htbl 5 0x05 mv2FnBody_5 (air_enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk6 := air_lk_small htbl 6 0x06 mv2FnBody_6 (air_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk8 := air_lk_small htbl 8 0x08 mv2FnBody_8 (air_enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk13 := air_lk_small htbl 13 0x0d mv2FnBody_13 (air_enc_small 13 (by decide) (by decide)) mv2FnLookup_13
  have hlk18 := mv2FnLookup_of_hasTable htbl mv2FnLookup_18
  have hlk22 := mv2FnLookup_of_hasTable htbl mv2FnLookup_22
  have hlk27 := mv2FnLookup_of_hasTable htbl mv2FnLookup_27
  have hlk28 := mv2FnLookup_of_hasTable htbl mv2FnLookup_28
  have hlk32 := mv2FnLookup_of_hasTable htbl mv2FnLookup_32
  have hlk37 := mv2FnLookup_of_hasTable htbl mv2FnLookup_37
  have hlk42 := mv2FnLookup_of_hasTable htbl mv2FnLookup_42
  have hlk43 := mv2FnLookup_of_hasTable htbl mv2FnLookup_43
  have hlk50 := mv2FnLookup_of_hasTable htbl mv2FnLookup_50
  have hlk53 := mv2FnLookup_of_hasTable htbl mv2FnLookup_53
  have hlk56 := mv2FnLookup_of_hasTable htbl mv2FnLookup_56
  let colL := decodeEF3List col 32
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let progCtlB := encodeEF3_24 progCtlV; let progImmB := encodeEF3_24 progImmV
  let muxDstB := encodeEF3_24 muxDst; let muxSrcB := encodeEF3_24 muxSrc
  let getCol i := colL.getD i EF3.zero
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hgetColC : ∀ i < 32, (getCol i).canonical := fun i hi => by
    dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 i hi]; exact hcolC i hi
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, hisOpExt0, hisOpC0, _⟩ := air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpExt0 hisOpC0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOpC : ∀ i < 16, (decodeEF3_24 (isOpB.extract (24 * i) (24 * (i + 1)))).canonical := hisOpC0
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by dsimp only [getIsOp]; rw [← hisOpExt0 i hi]; exact hisOpC i hi
  have hcol_8 : decodeEF3_24 (col.extract 192 (192 + 24)) = getCol 8 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 8 (by decide)]
  have hcol_10 : decodeEF3_24 (col.extract 240 (240 + 24)) = getCol 10 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 10 (by decide)]
  have hcol_16 : decodeEF3_24 (col.extract 384 (384 + 24)) = getCol 16 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 16 (by decide)]
  have hcol_17 : decodeEF3_24 (col.extract 408 (408 + 24)) = getCol 17 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 17 (by decide)]
  have hcol_18 : decodeEF3_24 (col.extract 432 456) = getCol 18 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 18 (by decide)]
  have hcol_19 : decodeEF3_24 (col.extract 456 480) = getCol 19 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 19 (by decide)]
  have hcol_26 : decodeEF3_24 (col.extract 624 648) = getCol 26 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 26 (by decide)]
  have hcol_27 : decodeEF3_24 (col.extract 648 672) = getCol 27 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 27 (by decide)]
  have hcol_28 : decodeEF3_24 (col.extract 672 696) = getCol 28 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 28 (by decide)]
  have hcol_29 : decodeEF3_24 (col.extract 696 720) = getCol 29 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 29 (by decide)]
  have hcol_30 : decodeEF3_24 (col.extract 720 744) = getCol 30 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 30 (by decide)]
  have hcol_31 : decodeEF3_24 (col.extract 744 (744 + 24)) = getCol 31 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 31 (by decide)]
  have hisOp_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := hisOpExt0 0 (by decide)
  have hisOp_1 : decodeEF3_24 (isOpB.extract 24 (24 + 24)) = getIsOp 1 := hisOpExt0 1 (by decide)
  have hisOp_2 : decodeEF3_24 (isOpB.extract 48 (48 + 24)) = getIsOp 2 := hisOpExt0 2 (by decide)
  have hisOp_3 : decodeEF3_24 (isOpB.extract 72 (72 + 24)) = getIsOp 3 := hisOpExt0 3 (by decide)
  have hisOp_4 : decodeEF3_24 (isOpB.extract 96 (96 + 24)) = getIsOp 4 := hisOpExt0 4 (by decide)
  have hisOp_5 : decodeEF3_24 (isOpB.extract 120 (120 + 24)) = getIsOp 5 := hisOpExt0 5 (by decide)
  have hisOp_6 : decodeEF3_24 (isOpB.extract 144 (144 + 24)) = getIsOp 6 := hisOpExt0 6 (by decide)
  have hisOp_7 : decodeEF3_24 (isOpB.extract 168 192) = getIsOp 7 := hisOpExt0 7 (by decide)
  have hisOp_8 : decodeEF3_24 (isOpB.extract 192 216) = getIsOp 8 := hisOpExt0 8 (by decide)
  have hisOp_10 : decodeEF3_24 (isOpB.extract 240 (240 + 24)) = getIsOp 10 := hisOpExt0 10 (by decide)
  have hisOp_11 : decodeEF3_24 (isOpB.extract 264 288) = getIsOp 11 := hisOpExt0 11 (by decide)
  have hisOp_12 : decodeEF3_24 (isOpB.extract 288 (288 + 24)) = getIsOp 12 := hisOpExt0 12 (by decide)
  have hprogCtlSz : progCtlB.size = 24 := encodeEF3_24_size _
  have hprogImmSz : progImmB.size = 24 := encodeEF3_24_size _
  have hmuxDstSz : muxDstB.size = 24 := encodeEF3_24_size _
  have hmuxSrcSz : muxSrcB.size = 24 := encodeEF3_24_size _
  have hdecProgCtl : decodeEF3_24 (progCtlB.extract 0 (0 + 24)) = progCtlV := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full progCtlB 24 hprogCtlSz, decodeEF3_24_encodeEF3_24 _ hprogCtlC]
  have hdecProgImm : decodeEF3_24 (progImmB.extract 0 (0 + 24)) = progImmV := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full progImmB 24 hprogImmSz, decodeEF3_24_encodeEF3_24 _ hprogImmC]
  have hdecMuxDst : decodeEF3_24 (muxDstB.extract 0 (0 + 24)) = muxDst := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full muxDstB 24 hmuxDstSz, decodeEF3_24_encodeEF3_24 _ hmuxDstC]
  have hdecMuxSrc : decodeEF3_24 (muxSrcB.extract 0 (0 + 24)) = muxSrc := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full muxSrcB 24 hmuxSrcSz, decodeEF3_24_encodeEF3_24 _ hmuxSrcC]
  have hcol264Sz : (col.extract 264 768).size = 504 := by rw [ba_size_extract col 264 768 (by omega), hcolSz]; decide
  have hcol384Sz : (col.extract 384 768).size = 384 := by rw [ba_size_extract col 384 768 (by omega), hcolSz]; decide
  have hcolPcSub : ∀ i < 5, (col.extract 264 768).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (11 + i)) (24 * (11 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 264 768 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 264 + 24 * i = 24 * (11 + i) by omega, show 24 * (11 + i) + 24 = 24 * (11 + i + 1) by omega] at h; exact h
  have hcolCtlSub : ∀ i < 10, (col.extract 384 768).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (16 + i)) (24 * (16 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 384 768 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 384 + 24 * i = 24 * (16 + i) by omega, show 24 * (16 + i) + 24 = 24 * (16 + i + 1) by omega] at h; exact h
  have hcolPcC : ∀ i < 5, (decodeEF3_24 ((col.extract 264 768).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hcolPcSub i hi]; exact hcolC (11 + i) (by omega)
  have hcolCtlC : ∀ i < 10, (decodeEF3_24 ((col.extract 384 768).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hcolCtlSub i hi]; exact hcolC (16 + i) (by omega)
  let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (getCol 11) (ef3Scale (getCol 12) 2)) (ef3Scale (getCol 13) 4)) (ef3Scale (getCol 14) 8)) (ef3Scale (getCol 15) 16)
  let opVal := EF3.add (EF3.add (getCol 16) (ef3Scale (getCol 17) 2)) (EF3.add (ef3Scale (getCol 18) 4) (ef3Scale (getCol 19) 8))
  let dstVal := EF3.add (EF3.add (getCol 20) (ef3Scale (getCol 21) 2)) (ef3Scale (getCol 22) 4)
  let srcVal := EF3.add (EF3.add (getCol 23) (ef3Scale (getCol 24) 2)) (ef3Scale (getCol 25) 4)
  let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
  have hpcBitsC : pcBits.canonical := mv2_ef3_add_canon _ _
  have hctlWordC : ctlWord.canonical := mv2_ef3_add_canon _ _
  have hpcBitsEq : hornerBit2Spec (decodeEF3List ((col.extract 264 768).extract 0 (24 * 5)) 5) = pcBits := by
    have hlist : decodeEF3List ((col.extract 264 768).extract 0 (24 * 5)) 5 = [getCol 11, getCol 12, getCol 13, getCol 14, getCol 15] := by
      have hsub : ∀ i < 5, ((col.extract 264 768).extract 0 120).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (11 + i)) (24 * (11 + i + 1)) := fun i hi => by
        have h1 := ba_extract_extract (col.extract 264 768) 0 120 (24 * i) 24 (by decide) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h1; rw [h1, hcolPcSub i hi]
      simp only [decodeEF3List, List.nil_append, List.cons_append]
      rw [hsub 0 (by decide), hsub 1 (by decide), hsub 2 (by decide), hsub 3 (by decide), hsub 4 (by decide)]
      dsimp only [getCol, colL]
      rw [air_decodeEF3List_getD col 32 11 (by decide), air_decodeEF3List_getD col 32 12 (by decide),
          air_decodeEF3List_getD col 32 13 (by decide), air_decodeEF3List_getD col 32 14 (by decide),
          air_decodeEF3List_getD col 32 15 (by decide)]
    rw [hlist]; exact air_hornerBit2_5 _ _ _ _ _ (hgetColC 11 (by decide)) (hgetColC 12 (by decide)) (hgetColC 13 (by decide)) (hgetColC 14 (by decide)) (hgetColC 15 (by decide))
  have hctlWordEq : hornerBit2Spec (decodeEF3List ((col.extract 384 768).extract 0 (24 * 10)) 10) = ctlWord := by
    have hlist : decodeEF3List ((col.extract 384 768).extract 0 (24 * 10)) 10 =
        [getCol 16, getCol 17, getCol 18, getCol 19, getCol 20, getCol 21, getCol 22, getCol 23, getCol 24, getCol 25] := by
      have hsub : ∀ i < 10, ((col.extract 384 768).extract 0 240).extract (24 * i) (24 * (i + 1)) = col.extract (24 * (16 + i)) (24 * (16 + i + 1)) := fun i hi => by
        have h1 := ba_extract_extract (col.extract 384 768) 0 240 (24 * i) 24 (by decide) (by omega)
        rw [show 0 + 24 * i = 24 * i by omega, show 24 * i + 24 = 24 * (i + 1) by omega] at h1; rw [h1, hcolCtlSub i hi]
      simp only [decodeEF3List, List.nil_append, List.cons_append]
      rw [hsub 0 (by decide), hsub 1 (by decide), hsub 2 (by decide), hsub 3 (by decide), hsub 4 (by decide),
          hsub 5 (by decide), hsub 6 (by decide), hsub 7 (by decide), hsub 8 (by decide), hsub 9 (by decide)]
      dsimp only [getCol, colL]
      rw [air_decodeEF3List_getD col 32 16 (by decide), air_decodeEF3List_getD col 32 17 (by decide),
          air_decodeEF3List_getD col 32 18 (by decide), air_decodeEF3List_getD col 32 19 (by decide),
          air_decodeEF3List_getD col 32 20 (by decide), air_decodeEF3List_getD col 32 21 (by decide),
          air_decodeEF3List_getD col 32 22 (by decide), air_decodeEF3List_getD col 32 23 (by decide),
          air_decodeEF3List_getD col 32 24 (by decide), air_decodeEF3List_getD col 32 25 (by decide)]
    rw [hlist]; exact air_hornerBit2_10 _ _ _ _ _ _ _ _ _ _
  let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
  let accMid1 := (airAccStep alpha (EF3.mul (getCol 10) (EF3.oneMinus (getIsOp 0))) (airAccStep alpha (EF3.sub (getCol 28) muxSrc) (airAccStep alpha (EF3.sub (getCol 27) muxDst) (airAccStep alpha (EF3.sub (getCol 26) progImmV) (airAccStep alpha (EF3.sub ctlWord progCtlV) (airAccStep alpha (EF3.sub (getCol 8) pcBits) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)) (airAccStep alpha (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)) (airAccStep alpha (EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)) accA16)))))))))
  let accMid2 := (airAccStep alpha (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.oneMinus (getCol 31)))) (airAccStep alpha (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31)) (airAccStep alpha (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))) accMid1)))
  have hP3a : RunsTo 2641
      { ops := mv2FnOps_80, ip := 229, codeSep := cs,
        stack := encodeScriptNum accA16 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 344, codeSep := cs,
        stack := encodeScriptNum accMid1 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 61 + (1 + (1 + 170 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 170 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 374 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 739 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 29 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 30 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 31 (by decide)) (by decide) (by decide)
    rw [air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 32 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 33 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_31]
    apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 34 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn37_AIR_BOOL_CHK hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 35 (by decide)) hlk37 decode_mv2FnBody_37
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), _, (hgetColC 31 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 36 (by decide)) (by decide) (by decide)
    apply air_rt_fn53 hcfg htbl hact hlk53 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 37 (by decide)) halphaC (mv2_ef3_mul_canon _ _) haccA16Bd (by omega) (hcolC 19 (by decide)) (hcolC 18 (by decide))
    rw [hcol_19, hcol_18]
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 38 (by decide)) (by decide) (by decide)
    rw [air_enc_384]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 40 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 384, _, fitsNum_small 384 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_16]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 41 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 42 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getCol 19) (getCol 18)), (getCol 16), _, (mv2_ef3_mul_canon _ _), (hgetColC 16 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x35]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 43 (by decide)) (by decide) (by decide)
    apply air_rt_fn53 hcfg htbl hact hlk53 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 44 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd) (by omega) (hcolC 19 (by decide)) (hcolC 18 (by decide))
    rw [hcol_19, hcol_18]
    apply rt_push (.direct 2) (ByteArray.mk #[0x98, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 45 (by decide)) (by decide) (by decide)
    rw [air_enc_408]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 46 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 47 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 408, _, fitsNum_small 408 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_17]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 48 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c4 49 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getCol 19) (getCol 18)), (getCol 17), _, (mv2_ef3_mul_canon _ _), (hgetColC 17 (by decide)), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 0 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 1 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 2 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 3 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 4 (by decide)) (by decide) (by decide)
    rw [air_enc_192]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 5 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 6 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_8]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 7 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 8 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 9 (by decide)) (by decide) (by decide)
    rw [air_enc_264]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 10 (by decide)) (fitsNum_small 264 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 11 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 12 (by decide)) (by decide) (by decide)
    rw [air_enc_120]
    apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn56_AIR_HORNER_BIT hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 14 (by decide)) hlk56 decode_mv2FnBody_56
      ⟨hcfg, htbl, rfl, rfl, 5, (col.extract 264 768), _, by decide, by decide, (by rw [hcol264Sz]; decide), hcolPcC, by decide, rfl, rfl⟩
    rw [hpcBitsEq]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 15 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 16 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 8), pcBits, _, (hgetColC 8 (by decide)), hpcBitsC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 17 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 18 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd)))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 19 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 20 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 21 (by decide)) (by decide) (by decide)
    rw [air_enc_384]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 22 (by decide)) (fitsNum_small 384 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 23 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 24 (by decide)) (by decide) (by decide)
    rw [air_enc_240]
    apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 25 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn56_AIR_HORNER_BIT hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 26 (by decide)) hlk56 decode_mv2FnBody_56
      ⟨hcfg, htbl, rfl, rfl, 10, (col.extract 384 768), _, by decide, by decide, (by rw [hcol384Sz]; decide), hcolCtlC, by decide, rfl, rfl⟩
    rw [hctlWordEq]
    apply rt_smallInt 12 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 28 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 29 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 31 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, progCtlB, 0, _, fitsNum_small 0 (by decide), (by rw [hprogCtlSz]; decide), rfl, rfl⟩
    rw [hdecProgCtl]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 32 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 33 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, ctlWord, progCtlV, _, hctlWordC, hprogCtlC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 34 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 35 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd))))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 36 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 37 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 38 (by decide)) (by decide) (by decide)
    rw [air_enc_624]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 40 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_26]
    apply rt_smallInt 11 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 41 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 42 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 43 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 44 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 45 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, progImmB, 0, _, fitsNum_small 0 (by decide), (by rw [hprogImmSz]; decide), rfl, rfl⟩
    rw [hdecProgImm]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 46 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 47 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 26), progImmV, _, (hgetColC 26 (by decide)), hprogImmC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 48 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c5 49 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd)))))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 0 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 1 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 2 (by decide)) (by decide) (by decide)
    rw [air_enc_648]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 4 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_27]
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 5 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 6 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 7 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 8 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 9 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, muxDstB, 0, _, fitsNum_small 0 (by decide), (by rw [hmuxDstSz]; decide), rfl, rfl⟩
    rw [hdecMuxDst]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 10 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 11 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 27), muxDst, _, (hgetColC 27 (by decide)), hmuxDstC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 12 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 13 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd))))))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 14 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 15 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 16 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 18 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 19 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 20 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 21 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 22 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 23 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, muxSrcB, 0, _, fitsNum_small 0 (by decide), (by rw [hmuxSrcSz]; decide), rfl, rfl⟩
    rw [hdecMuxSrc]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 24 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 25 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 28), muxSrc, _, (hgetColC 28 (by decide)), hmuxSrcC, rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 26 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 27 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd)))))))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 28 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 29 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 30 (by decide)) (by decide) (by decide)
    rw [air_enc_240]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 31 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 32 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 240, _, fitsNum_small 240 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_10]
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 34 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 35 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 37 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_0]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 38 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 39 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 0), _, (hgetIsOpC 0 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 40 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 41 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 10), (EF3.oneMinus (getIsOp 0)), _, (hgetColC 10 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 42 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 43 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd))))))))
    exact runsTo_refl _
  have hP3b : RunsTo 3234
      { ops := mv2FnOps_80, ip := 344, codeSep := cs,
        stack := encodeScriptNum accMid1 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 533, codeSep := cs,
        stack := encodeScriptNum accMid2 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have haccMid1Bd : PackedBound (4 * PNat ^ 2) accMid1 := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd)))))))))
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 135 + (1 + (1 + 128 + (1 + (1 + (1 + 135 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 135 + (1 + (1 + 128 + (1 + (1 + (1 + 71 + (1 + (1 + 128 + (1 + (1 + (1 + 71 + (1 + (1 + 128 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 71 + (1 + (1 + (1 + 31 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 138 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 138 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 46 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 44 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 45 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 46 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 47 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 48 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_0]
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c6 49 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 0 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 1 (by decide)) (by decide) (by decide)
    rw [air_enc_192]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 3 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 192, _, fitsNum_small 192 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_8]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 4 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 5 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (getIsOp 0), (getIsOp 8), _, (hgetIsOpC 0 (by decide)), (hgetIsOpC 8 (by decide)), rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 7 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 8 (by decide)) (by decide) (by decide)
    rw [air_enc_240]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 10 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 240, _, fitsNum_small 240 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_10]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 11 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 12 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (getIsOp 0) (getIsOp 8)), (getIsOp 10), _, (mv2_ef3_add_canon _ _), (hgetIsOpC 10 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 13 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 14 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 15 (by decide)) (by decide) (by decide)
    rw [air_enc_696]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 17 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_29]
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 18 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 19 (by decide)) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 20 (by decide)) (by decide) (by decide)
    rw [air_enc_648]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 22 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_27]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 23 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 24 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 29), (getCol 27), _, (hgetColC 29 (by decide)), (hgetColC 27 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 25 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 26 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)), (EF3.sub (getCol 29) (getCol 27)), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 28 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 29 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 30 (by decide)) (by decide) (by decide)
    apply air_rt_fn32 hcfg htbl hact hlk32 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 31 (by decide)) (fitsNum_small 24 (by decide)) (by rw [hisOpSz]; decide) (by omega) (hcolC 29 (by decide)) (hcolC 27 (by decide))
    rw [hisOp_1]
    rw [hcol_29, hcol_27]
    apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 32 (by decide)) (by decide) (by decide)
    apply air_rt_fn43 hcfg htbl hact hlk43 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 33 (by decide)) (by omega) (mv2_ef3_sub_canon _ _) (hcolC 28 (by decide)) (hgetIsOpC 1 (by decide)) (mv2_ef3_mul_canon _ _)
    rw [hcol_28]
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 34 (by decide)) (by decide) (by decide)
    rw [air_enc_48]
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 35 (by decide)) (by decide) (by decide)
    apply air_rt_fn32 hcfg htbl hact hlk32 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 36 (by decide)) (fitsNum_small 48 (by decide)) (by rw [hisOpSz]; decide) (by omega) (hcolC 29 (by decide)) (hcolC 27 (by decide))
    rw [hisOp_2]
    rw [hcol_29, hcol_27]
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 37 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 38 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 39 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 40 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 41 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.sub (getCol 29) (getCol 27)), (getCol 28), _, (mv2_ef3_sub_canon _ _), (hgetColC 28 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 42 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 43 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 2), (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)), _, (hgetIsOpC 2 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 44 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 45 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))), (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 46 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 47 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 48 (by decide)) (by decide) (by decide)
    rw [air_enc_72]
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c7 49 (by decide)) (by decide) (by decide)
    apply air_rt_fn22 hcfg htbl hact hlk22 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 0 (by decide)) (fitsNum_small 72 (by decide)) (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_3]
    rw [hcol_29]
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 1 (by decide)) (by decide) (by decide)
    rw [air_enc_648]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 3 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_27]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 4 (by decide)) (by decide) (by decide)
    rw [air_enc_30]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 5 (by decide)) (fitsNum_small 30 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 6 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 7 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 8 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 9 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 10 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 27), (getCol 28), _, (hgetColC 27 (by decide)), (hgetColC 28 (by decide)), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 11 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 12 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 29), (EF3.mul (getCol 27) (getCol 28)), _, (hgetColC 29 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 13 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 14 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 3), (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))), _, (hgetIsOpC 3 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 15 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 16 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))), (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28)))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 17 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 18 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 19 (by decide)) (by decide) (by decide)
    rw [air_enc_96]
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 20 (by decide)) (by decide) (by decide)
    apply air_rt_fn32 hcfg htbl hact hlk32 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 21 (by decide)) (fitsNum_small 96 (by decide)) (by rw [hisOpSz]; decide) (by omega) (hcolC 29 (by decide)) (hcolC 27 (by decide))
    rw [hisOp_4]
    rw [hcol_29, hcol_27]
    apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 22 (by decide)) (by decide) (by decide)
    apply air_rt_fn42 hcfg htbl hact hlk42 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 23 (by decide)) (by omega) (mv2_ef3_sub_canon _ _) (hcolC 26 (by decide)) (hgetIsOpC 4 (by decide)) (mv2_ef3_add_canon _ _)
    rw [hcol_26]
    apply rt_push (.direct 1) (ByteArray.mk #[0x78]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 24 (by decide)) (by decide) (by decide)
    rw [air_enc_120]
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 25 (by decide)) (by decide) (by decide)
    apply air_rt_fn22 hcfg htbl hact hlk22 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 26 (by decide)) (fitsNum_small 120 (by decide)) (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_5]
    rw [hcol_29]
    apply rt_push (.direct 1) (ByteArray.mk #[0x2b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 27 (by decide)) (by decide) (by decide)
    apply air_rt_fn43 hcfg htbl hact hlk43 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 28 (by decide)) (by omega) (hgetColC 29 (by decide)) (hcolC 28 (by decide)) (hgetIsOpC 5 (by decide)) (mv2_ef3_add_canon _ _)
    rw [hcol_28]
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 29 (by decide)) (by decide) (by decide)
    rw [air_enc_144]
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 30 (by decide)) (by decide) (by decide)
    apply air_rt_fn22 hcfg htbl hact hlk22 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 31 (by decide)) (fitsNum_small 144 (by decide)) (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_6]
    rw [hcol_29]
    apply rt_push (.direct 1) (ByteArray.mk #[0x2a]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 32 (by decide)) (by decide) (by decide)
    apply air_rt_fn42 hcfg htbl hact hlk42 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 33 (by decide)) (by omega) (hgetColC 29 (by decide)) (hcolC 26 (by decide)) (hgetIsOpC 6 (by decide)) (mv2_ef3_add_canon _ _)
    rw [hcol_26]
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 34 (by decide)) (by decide) (by decide)
    rw [air_enc_168]
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 35 (by decide)) (by decide) (by decide)
    apply air_rt_fn22 hcfg htbl hact hlk22 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 36 (by decide)) (fitsNum_small 168 (by decide)) (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_7]
    rw [hcol_29]
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 37 (by decide)) (by decide) (by decide)
    rw [air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 38 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 39 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_31]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 40 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 41 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 29), (getCol 31), _, (hgetColC 29 (by decide)), (hgetColC 31 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 42 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 43 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 7), (EF3.sub (getCol 29) (getCol 31)), _, (hgetIsOpC 7 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 44 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 45 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))), (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 46 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 47 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 48 (by decide)) (by decide) (by decide)
    rw [air_enc_288]
    apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c8 49 (by decide)) (by decide) (by decide)
    apply air_rt_fn22 hcfg htbl hact hlk22 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 0 (by decide)) (fitsNum_small 288 (by decide)) (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_12]
    rw [hcol_29]
    apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 1 (by decide)) (by decide) (by decide)
    rw [air_enc_720]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 3 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_30]
    apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 4 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 5 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 30), _, (hgetColC 30 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 6 (by decide)) (by decide) (by decide)
    rw [air_enc_30]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 7 (by decide)) (fitsNum_small 30 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 8 (by decide)) (by decide) (by decide)
    rw [air_enc_648]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 10 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_27]
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 11 (by decide)) (by decide) (by decide)
    rw [air_enc_33]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 12 (by decide)) (fitsNum_small 33 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 13 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 15 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 16 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 17 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (getCol 27), (getCol 28), _, (hgetColC 27 (by decide)), (hgetColC 28 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x21]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 18 (by decide)) (by decide) (by decide)
    rw [air_enc_33]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 19 (by decide)) (fitsNum_small 33 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 20 (by decide)) (by decide) (by decide)
    rw [air_enc_624]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 22 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_26]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 23 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 24 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (getCol 27) (getCol 28)), (getCol 26), _, (mv2_ef3_add_canon _ _), (hgetColC 26 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 25 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 26 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (getCol 30)), (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 27 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 28 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 29), (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26))), _, (hgetColC 29 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 29 (by decide)) (by decide) (by decide)
    rw [air_enc_27]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 30 (by decide)) (fitsNum_small 27 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 31 (by decide)) (by decide) (by decide)
    rw [air_enc_648]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 32 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 33 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_27]
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 34 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 35 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))), (getCol 27), _, (mv2_ef3_sub_canon _ _), (hgetColC 27 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 36 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 37 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 12), (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)), _, (hgetIsOpC 12 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 38 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 39 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))), (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 40 (by decide)) (by decide) (by decide)
    apply air_rt_fn28 hcfg htbl hact hlk28 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 41 (by decide)) halphaC (mv2_ef3_add_canon _ _) haccMid1Bd (by rw [hisOpSz]; decide) (hisOpC 7 (by decide)) (hisOpC 8 (by decide))
    rw [hisOp_7, hisOp_8]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 42 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 43 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 44 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 45 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 46 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 47 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 48 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (getIsOp 7) (getIsOp 8)), (getCol 28), _, (mv2_ef3_add_canon _ _), (hgetColC 28 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c9 49 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 0 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 1 (by decide)) (by decide) (by decide)
    rw [air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 2 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 3 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_31]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 4 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 5 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)), (getCol 31), _, (mv2_ef3_mul_canon _ _), (hgetColC 31 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 6 (by decide)) (by decide) (by decide)
    apply air_rt_fn28 hcfg htbl hact hlk28 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 7 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_add_canon _ _) haccMid1Bd) (by rw [hisOpSz]; decide) (hisOpC 7 (by decide)) (hisOpC 8 (by decide))
    rw [hisOp_7, hisOp_8]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 8 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 9 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 10 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 12 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 13 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 14 (by decide)) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 15 (by decide)) (by decide) (by decide)
    rw [air_enc_720]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 16 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 17 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_30]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 18 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 19 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 28), (getCol 30), _, (hgetColC 28 (by decide)), (hgetColC 30 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 20 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 21 (by decide)) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 22 (by decide)) (by decide) (by decide)
    rw [air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 24 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_31]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 25 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 26 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), _, (hgetColC 31 (by decide)), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 27 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 28 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (getCol 28) (getCol 30)), (EF3.oneMinus (getCol 31)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 29 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 30 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (getIsOp 7) (getIsOp 8)), (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.oneMinus (getCol 31))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 31 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 32 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_add_canon _ _) haccMid1Bd))
    exact runsTo_refl _
  have hP3c : RunsTo 2170
      { ops := mv2FnOps_80, ip := 533, codeSep := cs,
        stack := encodeScriptNum accMid2 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 705, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum (airAccStep alpha (EF3.mul (getCol 31) (getCol 30)) (airAccStep alpha (EF3.mul (EF3.oneMinus (EF3.add (getIsOp 7) (getIsOp 8))) (getCol 31)) (airAccStep alpha (EF3.mul (EF3.oneMinus (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)) (airAccStep alpha (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))) (airAccStep alpha (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 3))) (airAccStep alpha (EF3.mul (getIsOp 11) (EF3.sub (getCol 30) (EF3.mul (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 1)))) (airAccStep alpha (EF3.mul (getIsOp 10) (getCol 28)) accMid2))))))) :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have haccMid1Bd : PackedBound (4 * PNat ^ 2) accMid1 := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccA16Bd)))))))))
    have haccMid2Bd : PackedBound (4 * PNat ^ 2) accMid2 := (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_add_canon _ _) haccMid1Bd)))
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 168 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + 24 + (1 + (1 + 61 + (1 + (1 + 24 + (1 + (1 + 168 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + 15 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + (1 + (9 + (10 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + 46 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 138 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 16 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 138 + (1 + (1 + 29 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 46 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 34 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 35 (by decide)) (by decide) (by decide)
    rw [air_enc_240]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 36 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 37 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 240, _, fitsNum_small 240 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_10]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 38 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 39 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 40 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 41 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 42 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 43 (by decide)) (by decide) (by decide)
    apply air_rt_fn50 hcfg htbl hact hlk50 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 44 (by decide)) halphaC (hgetIsOpC 10 (by decide)) (hgetColC 28 (by decide)) haccMid2Bd (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_11, hcol_30]
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 45 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 46 (by decide)) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 47 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 48 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c10 49 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 0 (by decide)) (by decide) (by decide)
    rw [air_enc_27]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 1 (by decide)) (fitsNum_small 27 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 2 (by decide)) (by decide) (by decide)
    rw [air_enc_696]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 3 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 4 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_29]
    apply rt_smallInt 4 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 5 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 6 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn18_MULF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 7 (by decide)) hlk18 decode_mv2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, (getCol 29), 4, _, (hgetColC 29 (by decide)), ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 8 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 9 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 28), (EF3.scale (getCol 29) 4), _, (hgetColC 28 (by decide)), (air_ef3_scale_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x25]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn37_AIR_BOOL_CHK hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 11 (by decide)) hlk37 decode_mv2FnBody_37
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)), _, (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 12 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 13 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 30), (EF3.mul (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 1)), _, (hgetColC 30 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x32]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 14 (by decide)) (by decide) (by decide)
    apply air_rt_fn50 hcfg htbl hact hlk50 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 15 (by decide)) halphaC (hgetIsOpC 11 (by decide)) (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccMid2Bd) (by rw [hisOpSz]; decide) (by omega)
    rw [hisOp_11, hcol_30]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 16 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 17 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 11), (getCol 30), _, (hgetIsOpC 11 (by decide)), (hgetColC 30 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 18 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 19 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 20 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 22 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 23 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 24 (by decide)) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 25 (by decide)) (by decide) (by decide)
    rw [air_enc_696]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 26 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 27 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_29]
    apply rt_smallInt 4 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 28 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 29 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn18_MULF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 30 (by decide)) hlk18 decode_mv2FnBody_18
      ⟨hcfg, rfl, rfl, rfl, (getCol 29), 4, _, (hgetColC 29 (by decide)), ⟨by decide, by decide⟩, rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 31 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 32 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 28), (EF3.scale (getCol 29) 4), _, (hgetColC 28 (by decide)), (air_ef3_scale_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 34 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 35 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 36 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 37 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 38 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply air_inline_sub2 hcfg hact hlk27 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 39 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 40 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 41 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 42 (by decide)) (mv2_ef3_sub_canon _ _)
    apply air_inline_sub3_under hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 43 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 44 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 45 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 46 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 47 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 48 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c11 49 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 0 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 1 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 2 (by decide)) (mv2_ef3_sub_canon _ _)
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 3 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 4 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2), (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 3), _, (air_ef3SubBase_canon _ _), (air_ef3SubBase_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 5 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 6 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getIsOp 11) (getCol 30)), (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 3)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 7 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 8 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccMid2Bd))
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 10 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 11 (by decide)) (by decide) (by decide)
    rw [air_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 12 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 13 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 288, _, fitsNum_small 288 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_12]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 14 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 15 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 16 (by decide)) (by decide) (by decide)
    rw [air_enc_720]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 18 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_30]
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 19 (by decide)) (by decide) (by decide)
    rw [air_enc_24]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 20 (by decide)) (fitsNum_small 24 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 21 (by decide)) (by decide) (by decide)
    rw [air_enc_648]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 22 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 23 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_27]
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 24 (by decide)) (by decide) (by decide)
    rw [air_enc_27]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 25 (by decide)) (fitsNum_small 27 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 26 (by decide)) (by decide) (by decide)
    rw [air_enc_672]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 27 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 28 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_28]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 29 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 30 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (getCol 27), (getCol 28), _, (hgetColC 27 (by decide)), (hgetColC 28 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 31 (by decide)) (by decide) (by decide)
    rw [air_enc_27]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 32 (by decide)) (fitsNum_small 27 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 33 (by decide)) (by decide) (by decide)
    rw [air_enc_624]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 34 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 35 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_26]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 36 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 37 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (getCol 27) (getCol 28)), (getCol 26), _, (mv2_ef3_add_canon _ _), (hgetColC 26 (by decide)), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 38 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 39 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 40 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 41 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 42 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 43 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 44 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 45 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)), _, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 46 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 47 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)), (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26))), _, (mv2_ef3_add_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 48 (by decide))
    apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c12 49 (by decide)) hlk5 decode_mv2FnBody_5
      ⟨hcfg, rfl, rfl, rfl, (getCol 30), (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))), _, (hgetColC 30 (by decide)), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 0 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 1 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 12), (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26))))), _, (hgetIsOpC 12 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 2 (by decide)) (by decide) (by decide)
    apply air_rt_fn28 hcfg htbl hact hlk28 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 3 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccMid2Bd))) (by rw [hisOpSz]; decide) (hisOpC 7 (by decide)) (hisOpC 8 (by decide))
    rw [hisOp_7, hisOp_8]
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 4 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 5 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 6 (by decide)) (by decide) (by decide)
    rw [air_enc_264]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 7 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 8 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 264, _, fitsNum_small 264 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_11]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 9 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 10 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (getIsOp 7) (getIsOp 8)), (getIsOp 11), _, (mv2_ef3_add_canon _ _), (hgetIsOpC 11 (by decide)), rfl, rfl⟩
    apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 11 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 12 (by decide)) (fitsNum_small 10 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x20, 0x01]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 13 (by decide)) (by decide) (by decide)
    rw [air_enc_288]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 15 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 288, _, fitsNum_small 288 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_12]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 16 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 17 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)), (getIsOp 12), _, (mv2_ef3_add_canon _ _), (hgetIsOpC 12 (by decide)), rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 18 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 19 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12)), _, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 20 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 21 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 22 (by decide)) (by decide) (by decide)
    rw [air_enc_720]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 24 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_30]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 25 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 26 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.oneMinus (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))), (getCol 30), _, (mv2_ef3_sub_canon _ _), (hgetColC 30 (by decide)), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 27 (by decide)) (by decide) (by decide)
    apply air_rt_fn28 hcfg htbl hact hlk28 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 28 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccMid2Bd)))) (by rw [hisOpSz]; decide) (hisOpC 7 (by decide)) (hisOpC 8 (by decide))
    rw [hisOp_7, hisOp_8]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 29 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 30 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (getIsOp 7) (getIsOp 8)), _, (mv2_ef3_add_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 31 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 32 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 33 (by decide)) (by decide) (by decide)
    rw [air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 34 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 35 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_31]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 36 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 37 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.oneMinus (EF3.add (getIsOp 7) (getIsOp 8))), (getCol 31), _, (mv2_ef3_sub_canon _ _), (hgetColC 31 (by decide)), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 38 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 39 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccMid2Bd)))))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 40 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 41 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 42 (by decide)) (by decide) (by decide)
    rw [air_enc_744]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 43 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 44 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_31]
    apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 45 (by decide)) (by decide) (by decide)
    rw [air_enc_21]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 46 (by decide)) (fitsNum_small 21 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xd0, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 47 (by decide)) (by decide) (by decide)
    rw [air_enc_720]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 48 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c13 49 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, col, 720, _, fitsNum_small 720 (by decide), (by omega), rfl, rfl⟩
    rw [hcol_30]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 0 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 1 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), (getCol 30), _, (hgetColC 31 (by decide)), (hgetColC 30 (by decide)), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 2 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 3 (by decide)) halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) (airAccStep_bound halphaC (mv2_ef3_mul_canon _ _) haccMid2Bd))))))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 4 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hP3a hP3b) hP3c)

/-! ## Section 6: Loop 5 (`GrpD[0..7]`, ops 705..779) & Straight `GrpD[8..10]` (ops 779..871) -/

set_option maxHeartbeats 800000 in
private theorem fn80_loop5_grpD8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical) (acc0 : Int)
    (muxSrcB muxDstB isOpB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 next col rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hnextSz : next.size = 264)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnextC : ∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
    let isDstL := expandEqBitsEF3 ((colL.drop 20).take 3)
    let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
    let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
    let csD8 := (List.range 8).map (fun k =>
      let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
      EF3.sub (ef3Get nextL k) target)
    let accD8 := csD8.foldl (fun a c => airAccStep alpha c a) 0
    RunsTo 2631
      { ops := mv2FnOps_80, ip := 705, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 779, codeSep := cs,
        stack := encodeScriptNum accD8 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := air_lk_small htbl 1 0x01 mv2FnBody_1 (air_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := air_lk_small htbl 2 0x02 mv2FnBody_2 (air_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk4 := air_lk_small htbl 4 0x04 mv2FnBody_4 (air_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk5 := air_lk_small htbl 5 0x05 mv2FnBody_5 (air_enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk8 := air_lk_small htbl 8 0x08 mv2FnBody_8 (air_enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
  let isDstL := expandEqBitsEF3 ((colL.drop 20).take 3)
  let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
  let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hdstLen : ((colL.drop 20).take 3).length = 3 := by simp [colL, mv2_decodeEF3List_length]
  have hdstCan : ∀ r ∈ (colL.drop 20).take 3, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisDstSz0, hisDstExt0, hisDstC0, _⟩ := air_expandEqBytes_props _ (by rw [hdstLen]; decide) (by rw [hdstLen]; decide) hdstCan
  rw [hdstLen] at hisDstSz0 hisDstExt0 hisDstC0
  have hcol192Sz : (col.extract 0 192).size = 24 * 8 := by rw [ba_size_extract col 0 192 (by omega), hcolSz]; decide
  have hnext192Sz : (next.extract 0 192).size = 24 * 8 := by rw [ba_size_extract next 0 192 (by omega), hnextSz]; decide
  have hPre : RunsTo 17
      { ops := mv2FnOps_80, ip := 705, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 722, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := next.extract 0 192 :: col.extract 0 192 :: isDstB :: encodeScriptNum acc0 :: altOut,
        controlStack := .loop 721 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 5 (by decide)) (by decide) (by decide)
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 6 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 7 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 8 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 9 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 10 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 11 (by decide)) (by decide) (by decide)
    rw [air_enc_192]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 12 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 13 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 14 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 15 (by decide)) (by decide) (by decide)
    rw [air_enc_17]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 16 (by decide)) (fitsNum_small 17 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 17 (by decide)) (by decide) (by decide)
    rw [air_enc_192]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 18 (by decide)) (fitsNum_small 192 (by decide)) (by omega)
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 19 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 20 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 21 (by decide))
  let resEF := decodeEF3_24 (col.extract 696 720)
  have hresC : resEF.canonical := hcolC 29 (by decide)
  have hLoop : ∀ (k : Nat) (nB cB dB : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 8 → nB.size = 24 * k → cB.size = 24 * k → dB.size = 24 * k →
      PackedBound (4 * PNat ^ 2) acc →
      (∀ i < k, (decodeEF3_24 (nB.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, (decodeEF3_24 (cB.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, (decodeEF3_24 (dB.extract (24 * i) (24 * (i + 1)))).canonical) →
      let csList := (List.range k).map (fun i =>
        let ni := decodeEF3_24 (nB.extract (24 * i) (24 * (i + 1)))
        let ci := decodeEF3_24 (cB.extract (24 * i) (24 * (i + 1)))
        let di := decodeEF3_24 (dB.extract (24 * i) (24 * (i + 1)))
        EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci))))
      RunsTo (326 * k)
        { ops := mv2FnOps_80, ip := 722, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
          altStack := nB :: cB :: dB :: encodeScriptNum acc0 :: altOut,
          controlStack := .loop 721 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 773, codeSep := cs,
          stack := encodeScriptNum (csList.foldl (fun a c => airAccStep alpha c a) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
          altStack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum acc0 :: altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ _ _ h1; omega
    | succ m ih =>
      intro nB cB dB acc _ hm hnSz hcSz hdSz haccB hnC hcC hdC
      have hact1 : executionIsActive (.loop 721 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let nH := nB.extract 0 24; let nR := nB.extract 24 nB.size
      let cH := cB.extract 0 24; let cR := cB.extract 24 cB.size
      let dH := dB.extract 0 24; let dR := dB.extract 24 dB.size
      have hnHSz : nH.size = 24 := by rw [ba_size_extract nB 0 24 (by omega)]; omega
      have hcHSz : cH.size = 24 := by rw [ba_size_extract cB 0 24 (by omega)]; omega
      have hdHSz : dH.size = 24 := by rw [ba_size_extract dB 0 24 (by omega)]; omega
      have hnRSz : nR.size = 24 * m := by rw [ba_size_extract nB 24 nB.size (by omega)]; omega
      have hcRSz : cR.size = 24 * m := by rw [ba_size_extract cB 24 cB.size (by omega)]; omega
      have hdRSz : dR.size = 24 * m := by rw [ba_size_extract dB 24 dB.size (by omega)]; omega
      have hnRDataSz : nR.data.size = 24 * m := hnRSz
      let n0 := decodeEF3_24 nH; let c0 := decodeEF3_24 cH; let d0 := decodeEF3_24 dH
      have hn0C : n0.canonical := hnC 0 (by omega)
      have hc0C : c0.canonical := hcC 0 (by omega)
      have hd0C : d0.canonical := hdC 0 (by omega)
      let term0 := EF3.sub n0 (EF3.add c0 (EF3.mul d0 (EF3.sub resEF c0)))
      let acc' := airAccStep alpha term0 acc
      have hBody : RunsTo 325
          { ops := mv2FnOps_80, ip := 722, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := nB :: cB :: dB :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 721 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 772, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := nR :: cR :: dR :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 721 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 22 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 23 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 24 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 25 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 26 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 27 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 28 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 29 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 30 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 31 (by decide))
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 32 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 33 (by decide))
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 34 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 35 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 36 (by decide))
        apply rt_rot hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 37 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 38 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 39 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, nH, _, hnHSz, rfl, rfl⟩
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 40 (by decide))
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 41 (by decide)) (fitsNum_small 4 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 42 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 43 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, cH, _, hcHSz, rfl, rfl⟩
        apply rt_smallInt 6 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 44 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 45 (by decide)) (fitsNum_small 6 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 46 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 47 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, dH, _, hdHSz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 48 (by decide)) (by decide) (by decide)
        rw [air_enc_28]
        apply rt_pick hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c14 49 (by decide)) (fitsNum_small 28 (by decide)) rfl
        apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 0 (by decide)) (by decide) (by decide)
        rw [air_enc_696]
        apply rt_push .op0 ByteArray.empty hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 1 (by decide)) (by decide) (by decide)
        apply rt_invoke cert_mv2_fn0_GET_EF hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 2 (by decide)) hlk0 decode_mv2FnBody_0 ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), by omega, rfl, rfl⟩
        apply rt_smallInt 12 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 3 (by decide))
        apply rt_roll hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 4 (by decide)) (fitsNum_small 12 (by decide)) rfl
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 5 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 6 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, cH, _, hcHSz, rfl, rfl⟩
        apply rt_smallInt 5 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 7 (by decide))
        apply rt_invoke cert_mv2_fn5_SUBE hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 8 (by decide)) hlk5 decode_mv2FnBody_5 ⟨hcfg, rfl, rfl, rfl, resEF, c0, _, hresC, hc0C, rfl, rfl⟩
        apply rt_smallInt 1 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 9 (by decide))
        apply rt_invoke cert_mv2_fn1_MULE hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 10 (by decide)) hlk1 decode_mv2FnBody_1 ⟨hcfg, htbl, rfl, rfl, rfl, d0, _, _, hd0C, mv2_ef3_sub_canon _ _, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 11 (by decide))
        apply rt_invoke cert_mv2_fn2_ADDE hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 12 (by decide)) hlk2 decode_mv2FnBody_2 ⟨hcfg, rfl, rfl, rfl, c0, _, _, hc0C, mv2_ef3_mul_canon _ _, rfl, rfl⟩
        apply rt_smallInt 5 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 13 (by decide))
        apply rt_invoke cert_mv2_fn5_SUBE hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 14 (by decide)) hlk5 decode_mv2FnBody_5 ⟨hcfg, rfl, rfl, rfl, n0, _, _, hn0C, mv2_ef3_add_canon _ _, rfl, rfl⟩
        apply rt_smallInt 8 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 15 (by decide))
        apply air_rt_accStep hcfg htbl hact1 hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 16 (by decide)) halphaC (mv2_ef3_sub_canon _ _) haccB
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 17 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 18 (by decide))
        rw [hnRDataSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 19 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 20 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 21 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hnE : nR = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hnRSz
          · intro _ h; change _ < nR.size at h; omega
        have hcE : cR = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hcRSz
          · intro _ h; change _ < cR.size at h; omega
        have hdE : dR = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hdRSz
          · intro _ h; change _ < dR.size at h; omega
        rw [hnE, hcE, hdE] at hBody
        have hExit := runsTo_until_exit
          { ops := mv2FnOps_80, ip := 772, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 721 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          721 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 22 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv2FnOps_80, ip := 772, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := nR :: cR :: dR :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 721 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          721 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 22 (by decide)) rfl rfl mv2_toBool_zero
        have hext : ∀ (b : ByteArray), b.size = 24 * (m' + 2) → ∀ i < m' + 1,
            (b.extract 24 b.size).extract (24 * i) (24 * (i + 1)) = b.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun b hbsz i hi => by
          have h := ba_extract_extract b 24 b.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih nR cR dR acc' (by omega) (by omega) hnRSz hcRSz hdRSz
          (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccB)
          (fun i hi => by rw [hext nB hnSz i hi]; exact hnC (i + 1) (by omega))
          (fun i hi => by rw [hext cB hcSz i hi]; exact hcC (i + 1) (by omega))
          (fun i hi => by rw [hext dB hdSz i hi]; exact hdC (i + 1) (by omega))
        have hrange := air_range_succ_cons (m' + 1)
        have hmapEq : (List.range (m' + 2)).map (fun i =>
              let ni := decodeEF3_24 (nB.extract (24 * i) (24 * (i + 1)))
              let ci := decodeEF3_24 (cB.extract (24 * i) (24 * (i + 1)))
              let di := decodeEF3_24 (dB.extract (24 * i) (24 * (i + 1)))
              EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci)))) =
            term0 :: (List.range (m' + 1)).map (fun i =>
              let ni := decodeEF3_24 (nR.extract (24 * i) (24 * (i + 1)))
              let ci := decodeEF3_24 (cR.extract (24 * i) (24 * (i + 1)))
              let di := decodeEF3_24 (dR.extract (24 * i) (24 * (i + 1)))
              EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci)))) := by
          rw [hrange, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          apply congrArg (term0 :: ·)
          apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; dsimp only [Function.comp]
          rw [hext nB hnSz i hi, hext cB hcSz i hi, hext dB hdSz i hi]
        dsimp only; rw [hmapEq, List.foldl_cons]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hsub0 : ∀ (b : ByteArray), 192 ≤ b.size → ∀ i < 8, (b.extract 0 192).extract (24 * i) (24 * (i + 1)) = b.extract (24 * i) (24 * (i + 1)) := fun b hbsz i hi => by
    have h := ba_extract_extract b 0 192 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; exact h
  have hMain := hLoop 8 (next.extract 0 192) (col.extract 0 192) isDstB 0 (by decide) (by decide) hnext192Sz hcol192Sz hisDstSz0
    air_packedBound_zero (fun i hi => by rw [hsub0 next (by omega) i hi]; exact hnextC i (by omega))
    (fun i hi => by rw [hsub0 col (by omega) i hi]; exact hcolC i (by omega)) hisDstC0
  have hresEq : resEF = ef3Get colL 29 := by dsimp only [resEF, ef3Get, colL]; rw [air_decodeEF3List_getD col 32 29 (by decide)]
  have hcsEq : (List.range 8).map (fun i =>
        let ni := decodeEF3_24 ((next.extract 0 192).extract (24 * i) (24 * (i + 1)))
        let ci := decodeEF3_24 ((col.extract 0 192).extract (24 * i) (24 * (i + 1)))
        let di := decodeEF3_24 (isDstB.extract (24 * i) (24 * (i + 1)))
        EF3.sub ni (EF3.add ci (EF3.mul di (EF3.sub resEF ci)))) =
      (List.range 8).map (fun k =>
        let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
        EF3.sub (ef3Get nextL k) target) := by
    apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    rw [hsub0 next (by omega) i hi, hsub0 col (by omega) i hi, hisDstExt0 i hi, hresEq]
    dsimp only [ef3Get, colL, nextL, isDstL]
    rw [air_decodeEF3List_getD next 11 i (by omega), air_decodeEF3List_getD col 32 i (by omega)]
  rw [hcsEq] at hMain
  have hPost : RunsTo 6
      { ops := mv2FnOps_80, ip := 773, codeSep := cs,
        stack := encodeScriptNum (((List.range 8).map (fun k =>
          let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
          EF3.sub (ef3Get nextL k) target)).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := ByteArray.empty :: ByteArray.empty :: ByteArray.empty :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 779, codeSep := cs,
        stack := encodeScriptNum (((List.range 8).map (fun k =>
          let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
          EF3.sub (ef3Get nextL k) target)).foldl (fun a c => airAccStep alpha c a) 0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 23 (by decide)); apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 24 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 25 (by decide)); apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 26 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 27 (by decide)); apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 28 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMain) hPost)

set_option maxHeartbeats 800000 in
private theorem fn80_phase4_blkD (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical) (acc0 accD8 : Int) (haccD8Bd : PackedBound (4 * PNat ^ 2) accD8)
    (muxSrcB muxDstB isDstB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 next col rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hnextSz : next.size = 264)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hnextC : ∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) :
    let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
    let getCol i := colL.getD i EF3.zero; let getNext i := nextL.getD i EF3.zero
    let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
    let csD3 : List EF3 := [(EF3.sub (getNext 8) (EF3.add (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)) (EF3.mul (EF3.mul (getIsOp 8) (EF3.oneMinus (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1))))), (EF3.sub (getNext 9) (ef3AddBase (getCol 9) 1)), (EF3.sub (getNext 10) (getIsOp 0))]
    let accD := csD3.foldl (fun a c => airAccStep alpha c a) accD8
    RunsTo 843
      { ops := mv2FnOps_80, ip := 779, codeSep := cs,
        stack := encodeScriptNum accD8 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 871, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := air_lk_small htbl 1 0x01 mv2FnBody_1 (air_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := air_lk_small htbl 2 0x02 mv2FnBody_2 (air_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk5 := air_lk_small htbl 5 0x05 mv2FnBody_5 (air_enc_small 5 (by decide) (by decide)) mv2FnLookup_5
  have hlk6 := air_lk_small htbl 6 0x06 mv2FnBody_6 (air_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk8 := air_lk_small htbl 8 0x08 mv2FnBody_8 (air_enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk27 := mv2FnLookup_of_hasTable htbl mv2FnLookup_27
  let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let getCol i := colL.getD i EF3.zero; let getNext i := nextL.getD i EF3.zero
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, hisOpExt0, hisOpC0, _⟩ := air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpExt0 hisOpC0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hgetColC : ∀ i < 32, (getCol i).canonical := fun i hi => by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 i hi]; exact hcolC i hi
  have hgetNextC : ∀ i < 11, (getNext i).canonical := fun i hi => by dsimp only [getNext, nextL]; rw [air_decodeEF3List_getD next 11 i hi]; exact hnextC i hi
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by dsimp only [getIsOp]; rw [← hisOpExt0 i hi]; exact hisOpC0 i hi
  have hcol_8 : decodeEF3_24 (col.extract 192 (192 + 24)) = getCol 8 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 8 (by decide)]
  have hcol_9 : decodeEF3_24 (col.extract 216 (216 + 24)) = getCol 9 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 9 (by decide)]
  have hcol_26 : decodeEF3_24 (col.extract 624 (624 + 24)) = getCol 26 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 26 (by decide)]
  have hcol_31 : decodeEF3_24 (col.extract 744 (744 + 24)) = getCol 31 := by dsimp only [getCol, colL]; rw [air_decodeEF3List_getD col 32 31 (by decide)]
  have hnext_8 : decodeEF3_24 (next.extract 192 (192 + 24)) = getNext 8 := by dsimp only [getNext, nextL]; rw [air_decodeEF3List_getD next 11 8 (by decide)]
  have hnext_9 : decodeEF3_24 (next.extract 216 (216 + 24)) = getNext 9 := by dsimp only [getNext, nextL]; rw [air_decodeEF3List_getD next 11 9 (by decide)]
  have hnext_10 : decodeEF3_24 (next.extract 240 (240 + 24)) = getNext 10 := by dsimp only [getNext, nextL]; rw [air_decodeEF3List_getD next 11 10 (by decide)]
  have hisOp_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := hisOpExt0 0 (by decide)
  have hisOp_8 : decodeEF3_24 (isOpB.extract 192 (192 + 24)) = getIsOp 8 := hisOpExt0 8 (by decide)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (9 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (9 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (9 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 29 (by decide)) (by decide) (by decide)
  rw [air_enc_17]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 30 (by decide)) (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 31 (by decide)) (by decide) (by decide)
  rw [air_enc_192]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 33 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, next, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
  rw [hnext_8]
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 34 (by decide)) (by decide) (by decide)
  rw [air_enc_21]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 35 (by decide)) (fitsNum_small 21 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 36 (by decide)) (by decide) (by decide)
  rw [air_enc_192]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 38 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
  rw [hcol_8]
  apply air_inline_add1 hcfg hact hlk27 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 39 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 40 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 41 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 42 (by decide)) (hgetColC 8 (by decide))
  apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 43 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 44 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 45 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 46 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 47 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOp_0]
  apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 48 (by decide))
  apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c15 49 (by decide)) hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, (ef3AddBase (getCol 8) 1), (getIsOp 0), _, (air_ef3AddBase_canon _ _), (hgetIsOpC 0 (by decide)), rfl, rfl⟩
  apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 0 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 1 (by decide)) (fitsNum_small 13 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 2 (by decide)) (by decide) (by decide)
  rw [air_enc_192]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 3 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 4 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 192, _, fitsNum_small 192 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOp_8]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 5 (by decide)) (by decide) (by decide)
  rw [air_enc_27]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 6 (by decide)) (fitsNum_small 27 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe8, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 7 (by decide)) (by decide) (by decide)
  rw [air_enc_744]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 9 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 744, _, fitsNum_small 744 (by decide), (by omega), rfl, rfl⟩
  rw [hcol_31]
  apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 10 (by decide))
  apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 11 (by decide)) hlk6 decode_mv2FnBody_6
    ⟨hcfg, htbl, rfl, rfl, rfl, (getCol 31), _, (hgetColC 31 (by decide)), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 12 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 13 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 8), (EF3.oneMinus (getCol 31)), _, (hgetIsOpC 8 (by decide)), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1b]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 14 (by decide)) (by decide) (by decide)
  rw [air_enc_27]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 15 (by decide)) (fitsNum_small 27 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x02]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 16 (by decide)) (by decide) (by decide)
  rw [air_enc_624]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 17 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 18 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 624, _, fitsNum_small 624 (by decide), (by omega), rfl, rfl⟩
  rw [hcol_26]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1e]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 19 (by decide)) (by decide) (by decide)
  rw [air_enc_30]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 20 (by decide)) (fitsNum_small 30 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xc0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 21 (by decide)) (by decide) (by decide)
  rw [air_enc_192]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 22 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 23 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 192, _, fitsNum_small 192 (by decide), (by omega), rfl, rfl⟩
  rw [hcol_8]
  apply air_inline_add1 hcfg hact hlk27 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 24 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 25 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 26 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 27 (by decide)) (hgetColC 8 (by decide))
  apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 28 (by decide))
  apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 29 (by decide)) hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, (getCol 26), (ef3AddBase (getCol 8) 1), _, (hgetColC 26 (by decide)), (air_ef3AddBase_canon _ _), rfl, rfl⟩
  apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 30 (by decide))
  apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 31 (by decide)) hlk1 decode_mv2FnBody_1
    ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (getIsOp 8) (EF3.oneMinus (getCol 31))), (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1)), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
  apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 32 (by decide))
  apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 33 (by decide)) hlk2 decode_mv2FnBody_2
    ⟨hcfg, rfl, rfl, rfl, (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)), (EF3.mul (EF3.mul (getIsOp 8) (EF3.oneMinus (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1))), _, (mv2_ef3_sub_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
  apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 34 (by decide))
  apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 35 (by decide)) hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, (getNext 8), (EF3.add (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)) (EF3.mul (EF3.mul (getIsOp 8) (EF3.oneMinus (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1)))), _, (hgetNextC 8 (by decide)), (mv2_ef3_add_canon _ _), rfl, rfl⟩
  apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 36 (by decide))
  apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 37 (by decide)) halphaC (mv2_ef3_sub_canon _ _) haccD8Bd
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 38 (by decide)) (by decide) (by decide)
  rw [air_enc_17]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 39 (by decide)) (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 40 (by decide)) (by decide) (by decide)
  rw [air_enc_216]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 41 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 42 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, next, 216, _, fitsNum_small 216 (by decide), (by omega), rfl, rfl⟩
  rw [hnext_9]
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 43 (by decide)) (by decide) (by decide)
  rw [air_enc_21]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 44 (by decide)) (fitsNum_small 21 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xd8, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 45 (by decide)) (by decide) (by decide)
  rw [air_enc_216]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 46 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 47 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 216, _, fitsNum_small 216 (by decide), (by omega), rfl, rfl⟩
  rw [hcol_9]
  apply air_inline_add1 hcfg hact hlk27 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 48 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c16 49 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 0 (by decide)) (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 1 (by decide)) (hgetColC 9 (by decide))
  apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 2 (by decide))
  apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 3 (by decide)) hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, (getNext 9), (ef3AddBase (getCol 9) 1), _, (hgetNextC 9 (by decide)), (air_ef3AddBase_canon _ _), rfl, rfl⟩
  apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 4 (by decide))
  apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 5 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccD8Bd)
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 6 (by decide)) (by decide) (by decide)
  rw [air_enc_17]
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 7 (by decide)) (fitsNum_small 17 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 8 (by decide)) (by decide) (by decide)
  rw [air_enc_240]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 9 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 10 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, next, 240, _, fitsNum_small 240 (by decide), (by omega), rfl, rfl⟩
  rw [hnext_10]
  apply rt_smallInt 10 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 11 (by decide))
  apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 12 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 13 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 14 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 15 (by decide)) hlk0 decode_mv2FnBody_0
    ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
  rw [hisOp_0]
  apply rt_smallInt 5 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 16 (by decide))
  apply rt_invoke cert_mv2_fn5_SUBE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 17 (by decide)) hlk5 decode_mv2FnBody_5
    ⟨hcfg, rfl, rfl, rfl, (getNext 10), (getIsOp 0), _, (hgetNextC 10 (by decide)), (hgetIsOpC 0 (by decide)), rfl, rfl⟩
  apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 18 (by decide))
  apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 19 (by decide)) halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccD8Bd))
  apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 20 (by decide))
  exact runsTo_refl _

/-! ## Section 7: Phase 5 (`GrpE` + Loop 6, ops 871..903) & Phase 6 (`GrpF` + Horner Combine, ops 903..1092) -/

set_option maxHeartbeats 800000 in
private theorem fn80_phase5_blkE (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha : EF3) (halphaC : alpha.canonical) (acc0 accD : Int)
    (muxSrcB muxDstB isDstB isOpB progImmB progCtlB notLastB isLastB isFirstB alphaB stateOut stateIn prog320 next col rZc : ByteArray)
    (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hstateInSz : stateIn.size = 32)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstateInC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateIn.extract (8 * i) (8 * (i + 1))).data.toList))) :
    let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
    let accE0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateIn 0
    let colL := decodeEF3List col 32
    let csE7 := (List.range 7).map (fun i => ef3Get colL (4 + i))
    let accE := csE7.foldl (fun a c => airAccStep alpha c a) accE0
    RunsTo 1084
      { ops := mv2FnOps_80, ip := 871, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 903, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk4 := air_lk_small htbl 4 0x04 mv2FnBody_4 (air_enc_small 4 (by decide) (by decide)) mv2FnLookup_4
  have hlk8 := air_lk_small htbl 8 0x08 mv2FnBody_8 (air_enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk57 := mv2FnLookup_of_hasTable htbl mv2FnLookup_57
  let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
  let accE0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateIn 0
  have hcol0_4C : ∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hcolC i (by omega)
  have hcol96Sz : (col.extract 0 96).size = 96 := by rw [ba_size_extract col 0 96 (by omega), hcolSz]; decide
  have hcol96C : ∀ i < 4, (decodeEF3_24 ((col.extract 0 96).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract col 0 96 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; rw [h]; exact hcolC i (by omega)
  have haccE0Bd : PackedBound (4 * PNat ^ 2) accE0 :=
    airStateLoopSpec_bound halphaC hcol96Sz hstateInSz hcol96C hstateInC air_packedBound_zero
  have hP5pre : RunsTo 497
      { ops := mv2FnOps_80, ip := 871, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 876, codeSep := cs,
        stack := encodeScriptNum accE0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 492 + (1 + (0)))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 21 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 15 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 22 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 23 (by decide)) (by decide) (by decide)
    apply air_rt_fn57 hcfg htbl hact hlk57 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 24 (by decide)) halphaC air_packedBound_zero (fitsNum_small 15 (by decide)) hstateInSz (by omega) rfl hcol0_4C hstateInC
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 25 (by decide))
    exact runsTo_refl _
  let slice := col.extract 96 264
  have hcol96TailSz : (col.extract 96 768).size = 672 := by rw [ba_size_extract col 96 768 (by omega), hcolSz]; decide
  have hsliceEq : (col.extract 96 768).extract 0 168 = slice := by
    have h := ba_extract_extract col 96 768 0 168 (by decide) (by omega); simpa using h
  have hsliceSz : slice.size = 24 * 7 := by rw [ba_size_extract col 96 264 (by omega), hcolSz]; decide
  have hsliceExt : ∀ i < 7, slice.extract (24 * i) (24 * (i + 1)) = col.extract (24 * (4 + i)) (24 * (4 + i + 1)) := fun i hi => by
    have h := ba_extract_extract col 96 264 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 96 + 24 * i = 24 * (4 + i) by omega,
        show 24 * (4 + i) + 24 = 24 * (4 + i + 1) by omega] at h; exact h
  have hPre6 : RunsTo 10
      { ops := mv2FnOps_80, ip := 876, codeSep := cs,
        stack := encodeScriptNum accE0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 886, codeSep := cs,
        stack := encodeScriptNum accE0 :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := slice :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut, controlStack := .loop 885 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))) (by decide)
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 26 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 27 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 28 (by decide)) (by decide) (by decide)
    rw [air_enc_96]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 29 (by decide)) (fitsNum_small 96 (by decide)) (by omega)
    rw [hcolSz]
    apply rt_nip hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 30 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0xa8, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 31 (by decide)) (by decide) (by decide)
    rw [air_enc_168]
    apply rt_split hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 32 (by decide)) (fitsNum_small 168 (by decide)) (by rw [hcol96TailSz]; decide)
    rw [hsliceEq]
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 33 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 34 (by decide))
    exact runsTo_begin _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 35 (by decide))
  have hLoop6 : ∀ (k : Nat) (buf : ByteArray) (acc : Int),
      1 ≤ k → k ≤ 7 → buf.size = 24 * k → PackedBound (4 * PNat ^ 2) acc →
      (∀ i < k, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      let csList := (List.range k).map (fun i => decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1))))
      RunsTo (82 * k)
        { ops := mv2FnOps_80, ip := 886, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
          altStack := buf :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
          controlStack := .loop 885 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2FnOps_80, ip := 900, codeSep := cs,
          stack := encodeScriptNum (csList.foldl (fun a c => airAccStep alpha c a) acc) ::
                   encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
          altStack := ByteArray.empty :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k; induction k with
    | zero => intro _ _ h1; omega
    | succ m ih =>
      intro buf acc _ hm hbufSz haccB hbufC
      have hact1 : executionIsActive (.loop 885 false :: ctrl) = true := by simpa [executionIsActive] using hact
      let head := buf.extract 0 24; let rem := buf.extract 24 buf.size
      have hheadSz : head.size = 24 := by rw [ba_size_extract buf 0 24 (by omega)]; omega
      have hremSz : rem.size = 24 * m := by rw [ba_size_extract buf 24 buf.size (by omega)]; omega
      have hremDataSz : rem.data.size = 24 * m := hremSz
      have hheadC : (decodeEF3_24 head).canonical := hbufC 0 (by omega)
      let acc' := airAccStep alpha (decodeEF3_24 head) acc
      have hBody : RunsTo 81
          { ops := mv2FnOps_80, ip := 886, codeSep := cs,
            stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := buf :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 885 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv2FnOps_80, ip := 899, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                     encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := rem :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 885 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))) (by decide)
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 36 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 37 (by decide)) (by decide) (by decide)
        rw [air_enc_24]
        apply rt_split hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 38 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 39 (by decide))
        apply rt_smallInt 4 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 40 (by decide))
        apply rt_invoke cert_mv2_fn4_UNPF_FAST hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 41 (by decide)) hlk4 decode_mv2FnBody_4 ⟨hcfg, htbl, rfl, rfl, rfl, head, _, hheadSz, rfl, rfl⟩
        apply rt_smallInt 8 hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 42 (by decide))
        apply air_rt_accStep hcfg htbl hact1 hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 43 (by decide)) halphaC hheadC haccB
        apply rt_fromAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 44 (by decide))
        apply rt_size hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 45 (by decide))
        rw [hremDataSz]
        apply rt_not hcfg hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 46 (by decide)) (fitsNum_small (24 * m) (by omega))
        apply rt_swap hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 47 (by decide))
        apply rt_toAlt hact1 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 48 (by decide))
        exact runsTo_refl _
      cases m with
      | zero =>
        have hremEmpty : rem = ByteArray.empty := by
          apply ba_ext; apply Array.ext
          · exact hremSz
          · intro _ h; change _ < rem.size at h; omega
        rw [hremEmpty] at hBody
        have hExit := runsTo_until_exit
          { ops := mv2FnOps_80, ip := 899, codeSep := cs,
            stack := encodeScriptNum 1 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := ByteArray.empty :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 885 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          885 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 49 (by decide)) rfl rfl mv2_toBool_one
        exact rt_cast_cost (by decide) (runsTo_trans hBody hExit)
      | succ m' =>
        have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBody
        have hCont := runsTo_until_continue
          { ops := mv2FnOps_80, ip := 899, codeSep := cs,
            stack := encodeScriptNum 0 :: encodeScriptNum acc' ::
                     encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
            altStack := rem :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
            controlStack := .loop 885 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          885 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp only; rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c17 49 (by decide)) rfl rfl mv2_toBool_zero
        have hremExt : ∀ i < m' + 1, rem.extract (24 * i) (24 * (i + 1)) = buf.extract (24 * (i + 1)) (24 * (i + 1 + 1)) := fun i hi => by
          have h := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
          rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
              show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at h; exact h
        have hRec := ih rem acc' (by omega) (by omega) hremSz (airAccStep_bound halphaC hheadC haccB)
          (fun i hi => by rw [hremExt i hi]; exact hbufC (i + 1) (by omega))
        have hrange := air_range_succ_cons (m' + 1)
        have hmapEq : (List.range (m' + 2)).map (fun i => decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))) =
            decodeEF3_24 head :: (List.range (m' + 1)).map (fun i => decodeEF3_24 (rem.extract (24 * i) (24 * (i + 1)))) := by
          rw [hrange, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
          apply congrArg (decodeEF3_24 head :: ·)
          apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi; dsimp only [Function.comp]; rw [hremExt i hi]
        dsimp only; rw [hmapEq, List.foldl_cons]
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)
  have hMain6 := hLoop6 7 slice accE0 (by decide) (by decide) hsliceSz haccE0Bd (fun i hi => by rw [hsliceExt i hi]; exact hcolC (4 + i) (by omega))
  have hcs6Eq : (List.range 7).map (fun i => decodeEF3_24 (slice.extract (24 * i) (24 * (i + 1)))) =
      (List.range 7).map (fun i => ef3Get (decodeEF3List col 32) (4 + i)) := by
    apply List.map_congr_left; intro i hi; simp only [List.mem_range] at hi
    dsimp only [ef3Get]; rw [hsliceExt i hi, air_decodeEF3List_getD col 32 (4 + i) (by omega)]
  rw [hcs6Eq] at hMain6
  have hPost6 : RunsTo 3
      { ops := mv2FnOps_80, ip := 900, codeSep := cs,
        stack := encodeScriptNum (((List.range 7).map (fun i => ef3Get (decodeEF3List col 32) (4 + i))).foldl (fun a c => airAccStep alpha c a) accE0) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := ByteArray.empty :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 903, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum (((List.range 7).map (fun i => ef3Get (decodeEF3List col 32) (4 + i))).foldl (fun a c => airAccStep alpha c a) accE0) ::
                    encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 0 (by decide)); apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 1 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 2 (by decide)); exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans (runsTo_trans hP5pre hPre6) hMain6) hPost6)

set_option maxHeartbeats 800000 in
private theorem fn80_phase6_combine (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (alpha notLast isLast isFirst : EF3)
    (halphaC : alpha.canonical) (hnotLastC : notLast.canonical) (hisLastC : isLast.canonical) (hisFirstC : isFirst.canonical)
    (acc0 accD accE : Int)
    (hacc0Bd : PackedBound (4 * PNat ^ 2) acc0) (haccDBd : PackedBound (4 * PNat ^ 2) accD) (haccEBd : PackedBound (4 * PNat ^ 2) accE)
    (muxSrcB muxDstB isDstB progImmB progCtlB stateOut stateIn prog320 next col rZc : ByteArray) (rest altOut : List ByteArray)
    (hcolSz : col.size = 768) (hrSz : rZc.size = 168) (hstateOutSz : stateOut.size = 32)
    (hcolC : ∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical)
    (hrC : ∀ i < 7, (decodeEF3_24 (rZc.extract (24 * i) (24 * (i + 1)))).canonical)
    (hstateOutC : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateOut.extract (8 * i) (8 * (i + 1))).data.toList))) :
    let colL := decodeEF3List col 32; let rL := decodeEF3List rZc 7
    let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
    let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB ::
                   encodeEF3_24 notLast :: encodeEF3_24 isLast :: encodeEF3_24 isFirst :: encodeEF3_24 alpha ::
                   stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
    let accF0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0
    let accF := airAccStep alpha (EF3.oneMinus ((expandEqBitsEF3 ((colL.drop 16).take 4)).getD 0 EF3.zero)) accF0
    let alpha11 := EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha
    let alpha5 := EF3.mul (EF3.sq (EF3.sq alpha)) alpha
    let combined := EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11)
      (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)) alpha5) (EF3.mul (unpack17 accF) isLast)
    let res := EF3.mul combined (EF3.oneMinus (rL.getD 6 EF3.zero))
    RunsTo 1805
      { ops := mv2FnOps_80, ip := 903, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 1092, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hlk0 := mv2FnLookup_of_hasTable htbl mv2FnLookup_0
  have hlk1 := air_lk_small htbl 1 0x01 mv2FnBody_1 (air_enc_small 1 (by decide) (by decide)) mv2FnLookup_1
  have hlk2 := air_lk_small htbl 2 0x02 mv2FnBody_2 (air_enc_small 2 (by decide) (by decide)) mv2FnLookup_2
  have hlk3 := air_lk_small htbl 3 0x03 mv2FnBody_3 (air_enc_small 3 (by decide) (by decide)) mv2FnLookup_3
  have hlk6 := air_lk_small htbl 6 0x06 mv2FnBody_6 (air_enc_small 6 (by decide) (by decide)) mv2FnLookup_6
  have hlk8 := air_lk_small htbl 8 0x08 mv2FnBody_8 (air_enc_small 8 (by decide) (by decide)) mv2FnLookup_8
  have hlk9 := air_lk_small htbl 9 0x09 mv2FnBody_9 (air_enc_small 9 (by decide) (by decide)) mv2FnLookup_9
  have hlk13 := air_lk_small htbl 13 0x0d mv2FnBody_13 (air_enc_small 13 (by decide) (by decide)) mv2FnLookup_13
  have hlk57 := mv2FnLookup_of_hasTable htbl mv2FnLookup_57
  let colL := decodeEF3List col 32; let rL := decodeEF3List rZc 7
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let notLastB := encodeEF3_24 notLast; let isLastB := encodeEF3_24 isLast
  let isFirstB := encodeEF3_24 isFirst; let alphaB := encodeEF3_24 alpha
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  let getR i := rL.getD i EF3.zero
  have hcolLCan : ∀ r ∈ colL, r.canonical := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi32 : i < 32 := by rw [mv2_decodeEF3List_length] at hi; exact hi
    have hg := air_decodeEF3List_getD col 32 i hi32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
    simp only [Option.getD_some] at hg; rw [hg]; exact hcolC i hi32
  have hopLen : ((colL.drop 16).take 4).length = 4 := by simp [colL, mv2_decodeEF3List_length]
  have hopCan : ∀ r ∈ (colL.drop 16).take 4, r.canonical := fun r hr => hcolLCan r (List.mem_of_mem_drop (List.mem_of_mem_take hr))
  have ⟨hisOpSz0, hisOpExt0, hisOpC0, _⟩ := air_expandEqBytes_props _ (by rw [hopLen]; decide) (by rw [hopLen]; decide) hopCan
  rw [hopLen] at hisOpSz0 hisOpExt0 hisOpC0
  have hisOpSz : isOpB.size = 384 := hisOpSz0
  have hisOp_0 : decodeEF3_24 (isOpB.extract 0 (0 + 24)) = getIsOp 0 := hisOpExt0 0 (by decide)
  have hgetIsOpC : ∀ i < 16, (getIsOp i).canonical := fun i hi => by dsimp only [getIsOp]; rw [← hisOpExt0 i hi]; exact hisOpC0 i hi
  have hr_6 : decodeEF3_24 (rZc.extract 144 (144 + 24)) = getR 6 := by dsimp only [getR, rL]; rw [air_decodeEF3List_getD rZc 7 6 (by decide)]
  have hgetRC : ∀ i < 7, (getR i).canonical := fun i hi => by dsimp only [getR, rL]; rw [air_decodeEF3List_getD rZc 7 i hi]; exact hrC i hi
  have halphaBSz : alphaB.size = 24 := encodeEF3_24_size _
  have hnotLastSz : notLastB.size = 24 := encodeEF3_24_size _
  have hisFirstSz : isFirstB.size = 24 := encodeEF3_24_size _
  have hisLastSz : isLastB.size = 24 := encodeEF3_24_size _
  have hdecAlpha : decodeEF3_24 (alphaB.extract 0 (0 + 24)) = alpha := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full alphaB 24 halphaBSz, decodeEF3_24_encodeEF3_24 _ halphaC]
  have hdecNotLast : decodeEF3_24 (notLastB.extract 0 (0 + 24)) = notLast := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full notLastB 24 hnotLastSz, decodeEF3_24_encodeEF3_24 _ hnotLastC]
  have hdecIsFirst : decodeEF3_24 (isFirstB.extract 0 (0 + 24)) = isFirst := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full isFirstB 24 hisFirstSz, decodeEF3_24_encodeEF3_24 _ hisFirstC]
  have hdecIsLast : decodeEF3_24 (isLastB.extract 0 (0 + 24)) = isLast := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full isLastB 24 hisLastSz, decodeEF3_24_encodeEF3_24 _ hisLastC]
  let alpha11 := EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha
  let alpha5 := EF3.mul (EF3.sq (EF3.sq alpha)) alpha
  have halpha11C : alpha11.canonical := mv2_ef3_mul_canon _ _
  have halpha5C : alpha5.canonical := mv2_ef3_mul_canon _ _
  have hdecAlpha11 : decodeEF3_24 ((encodeEF3_24 alpha11).extract 0 (0 + 24)) = alpha11 := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ halpha11C]
  have hdecAlpha5 : decodeEF3_24 ((encodeEF3_24 alpha5).extract 0 (0 + 24)) = alpha5 := by
    rw [show 0 + 24 = 24 by decide, air_ba_extract_full _ 24 (encodeEF3_24_size _), decodeEF3_24_encodeEF3_24 _ halpha5C]
  have hcol0_4C : ∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => hcolC i (by omega)
  have hcol96Sz : (col.extract 0 96).size = 96 := by rw [ba_size_extract col 0 96 (by omega), hcolSz]; decide
  have hcol96C : ∀ i < 4, (decodeEF3_24 ((col.extract 0 96).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := ba_extract_extract col 0 96 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; rw [h]; exact hcolC i (by omega)
  let frame16 := muxSrcB :: muxDstB :: isDstB :: isOpB :: progImmB :: progCtlB :: notLastB :: isLastB :: isFirstB :: alphaB :: stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest
  let accF := airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0)
  have haccF0Bd : PackedBound (4 * PNat ^ 2) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0) :=
    airStateLoopSpec_bound halphaC hcol96Sz hstateOutSz hcol96C hstateOutC air_packedBound_zero
  have hP6a : RunsTo 1011
      { ops := mv2FnOps_80, ip := 903, codeSep := cs,
        stack := encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 990, codeSep := cs,
        stack := encodeEF3_24 alpha5 :: encodeEF3_24 alpha11 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accF :: encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 492 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 39 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 3 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 14 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 4 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x39]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 5 (by decide)) (by decide) (by decide)
    apply air_rt_fn57 hcfg htbl hact hlk57 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 6 (by decide)) halphaC air_packedBound_zero (fitsNum_small 14 (by decide)) hstateOutSz (by omega) rfl hcol0_4C hstateOutC
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 7 (by decide))
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 8 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 9 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 10 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 12 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isOpB, 0, _, fitsNum_small 0 (by decide), (by rw [hisOpSz]; decide), rfl, rfl⟩
    rw [hisOp_0]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 13 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 14 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getIsOp 0), _, (hgetIsOpC 0 (by decide)), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 15 (by decide))
    apply air_rt_accStep hcfg htbl hact hlk8 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 16 (by decide)) halphaC (mv2_ef3_sub_canon _ _) haccF0Bd
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 17 (by decide))
    apply rt_smallInt 12 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 18 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 19 (by decide)) (fitsNum_small 12 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 20 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 21 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 22 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, alphaB, 0, _, fitsNum_small 0 (by decide), (by rw [halphaBSz]; decide), rfl, rfl⟩
    rw [hdecAlpha]
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 23 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 24 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 25 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 26 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 27 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 28 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 29 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 30 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, alpha, _, halphaC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 31 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 32 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 33 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 34 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 35 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 36 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 37 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 38 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq alpha), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 39 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 40 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 41 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 42 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 43 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 44 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_smallInt 13 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 45 (by decide))
    apply rt_invoke cert_mv2_fn13_SQE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 46 (by decide)) hlk13 decode_mv2FnBody_13
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq alpha)), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 47 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 48 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c18 49 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 0 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 1 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 2 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 3 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 4 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq (EF3.sq alpha))), (EF3.sq alpha), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 11 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 5 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 6 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_smallInt 11 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 7 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 8 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_smallInt 11 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 9 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 10 (by decide)) (fitsNum_small 11 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 11 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 12 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)), alpha, _, (mv2_ef3_mul_canon _ _), halphaC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 13 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 14 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 15 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 16 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 17 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 18 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 19 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 20 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 21 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 22 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 23 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 24 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 25 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 26 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 27 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 28 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.sq (EF3.sq alpha)), alpha, _, (mv2_ef3_mul_canon _ _), halphaC, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 29 (by decide))
    apply rt_invoke cert_mv2_fn3_PK_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 30 (by decide)) hlk3 decode_mv2FnBody_3
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.sq (EF3.sq alpha)) alpha), _, (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 31 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 32 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 33 (by decide))
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 34 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 35 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 36 (by decide))
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 37 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 38 (by decide)) (fitsNum_small 2 (by decide)) rfl
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 39 (by decide))
    exact runsTo_refl _
  have hP6b : RunsTo 794
      { ops := mv2FnOps_80, ip := 990, codeSep := cs,
        stack := encodeEF3_24 alpha5 :: encodeEF3_24 alpha11 ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: frame16,
        altStack := encodeScriptNum accF :: encodeScriptNum accE :: encodeScriptNum accD :: encodeScriptNum acc0 :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv2FnOps_80, ip := 1092, codeSep := cs,
        stack := encodeScriptNum (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)) alpha5) (EF3.mul (unpack17 (airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0))) isLast)) (EF3.oneMinus (getR 6))).c2 :: encodeScriptNum (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)) alpha5) (EF3.mul (unpack17 (airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0))) isLast)) (EF3.oneMinus (getR 6))).c1 :: encodeScriptNum (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)) alpha5) (EF3.mul (unpack17 (airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0))) isLast)) (EF3.oneMinus (getR 6))).c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + 19 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 46 + (1 + (1 + 16 + (1 + (1 + (1 + (1 + (1 + 31 + (1 + (1 + 29 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 40 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 41 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 42 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 43 (by decide))
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 44 (by decide))
    apply air_rt_unpkSk hcfg hact hlk9 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 45 (by decide)) hacc0Bd
    apply rt_smallInt 7 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 46 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 47 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 48 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c19 49 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 0 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, rfl⟩
    rw [hdecAlpha11]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 1 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 2 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (unpack17 acc0), alpha11, _, (air_unpack17_canon _), halpha11C, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 3 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 4 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 5 (by decide))
    apply air_rt_unpkSk hcfg hact hlk9 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 6 (by decide)) haccDBd
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 7 (by decide)) (by decide) (by decide)
    rw [air_enc_19]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 8 (by decide)) (fitsNum_small 19 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 9 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 11 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, notLastB, 0, _, fitsNum_small 0 (by decide), (by rw [hnotLastSz]; decide), rfl, rfl⟩
    rw [hdecNotLast]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 12 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 13 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (unpack17 accD), notLast, _, (air_unpack17_canon _), hnotLastC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 14 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 15 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (unpack17 acc0) alpha11), (EF3.mul (unpack17 accD) notLast), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 16 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 17 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 18 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 19 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 20 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha)), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, rfl⟩
    rw [hdecAlpha11]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 21 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 22 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)), alpha11, _, (mv2_ef3_add_canon _ _), halpha11C, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 23 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 24 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 25 (by decide))
    apply air_rt_unpkSk hcfg hact hlk9 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 26 (by decide)) haccEBd
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 27 (by decide)) (by decide) (by decide)
    rw [air_enc_20]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 28 (by decide)) (fitsNum_small 20 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 29 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 31 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isFirstB, 0, _, fitsNum_small 0 (by decide), (by rw [hisFirstSz]; decide), rfl, rfl⟩
    rw [hdecIsFirst]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 32 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 33 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (unpack17 accE), isFirst, _, (air_unpack17_canon _), hisFirstC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 34 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 35 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11), (EF3.mul (unpack17 accE) isFirst), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 36 (by decide))
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 37 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 38 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 40 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, (encodeEF3_24 (EF3.mul (EF3.sq (EF3.sq alpha)) alpha)), 0, _, fitsNum_small 0 (by decide), (by rw [encodeEF3_24_size]; decide), rfl, rfl⟩
    rw [hdecAlpha5]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 41 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 42 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)), alpha5, _, (mv2_ef3_add_canon _ _), halpha5C, rfl, rfl⟩
    apply rt_smallInt 3 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 43 (by decide))
    apply rt_roll hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 44 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 45 (by decide))
    apply air_rt_unpkSk hcfg hact hlk9 (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 46 (by decide)) (airAccStep_bound halphaC (mv2_ef3_sub_canon _ _) haccF0Bd)
    apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 47 (by decide)) (by decide) (by decide)
    rw [air_enc_18]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 48 (by decide)) (fitsNum_small 18 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c20 49 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 0 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 1 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, isLastB, 0, _, fitsNum_small 0 (by decide), (by rw [hisLastSz]; decide), rfl, rfl⟩
    rw [hdecIsLast]
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 2 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 3 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (unpack17 (airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0))), isLast, _, (air_unpack17_canon _), hisLastC, rfl, rfl⟩
    apply rt_smallInt 2 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 4 (by decide))
    apply rt_invoke cert_mv2_fn2_ADDE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 5 (by decide)) hlk2 decode_mv2FnBody_2
      ⟨hcfg, rfl, rfl, rfl, (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)) alpha5), (EF3.mul (unpack17 (airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0))) isLast), _, (mv2_ef3_mul_canon _ _), (mv2_ef3_mul_canon _ _), rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 6 (by decide)) (by decide) (by decide)
    rw [air_enc_23]
    apply rt_pick hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 7 (by decide)) (fitsNum_small 23 (by decide)) rfl
    apply rt_push (.direct 2) (ByteArray.mk #[0x90, 0x00]) hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 8 (by decide)) (by decide) (by decide)
    rw [air_enc_144]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 9 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_mv2_fn0_GET_EF hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 10 (by decide)) hlk0 decode_mv2FnBody_0
      ⟨hcfg, htbl, rfl, rfl, rfl, rZc, 144, _, fitsNum_small 144 (by decide), (by omega), rfl, rfl⟩
    rw [hr_6]
    apply rt_smallInt 6 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 11 (by decide))
    apply rt_invoke cert_mv2_fn6_ONE_M hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 12 (by decide)) hlk6 decode_mv2FnBody_6
      ⟨hcfg, htbl, rfl, rfl, rfl, (getR 6), _, (hgetRC 6 (by decide)), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 13 (by decide))
    apply rt_invoke cert_mv2_fn1_MULE hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 14 (by decide)) hlk1 decode_mv2FnBody_1
      ⟨hcfg, htbl, rfl, rfl, rfl, (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) alpha11) (EF3.mul (unpack17 accD) notLast)) alpha11) (EF3.mul (unpack17 accE) isFirst)) alpha5) (EF3.mul (unpack17 (airAccStep alpha (EF3.oneMinus (getIsOp 0)) (airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0))) isLast)), (EF3.oneMinus (getR 6)), _, (mv2_ef3_add_canon _ _), (mv2_ef3_sub_canon _ _), rfl, rfl⟩
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 15 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 16 (by decide))
    apply rt_toAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 17 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 18 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 19 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 20 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 21 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 22 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 23 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 24 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 25 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 26 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 27 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 28 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 29 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 30 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 31 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 32 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 33 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 34 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 35 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 36 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 37 (by decide))
    apply rt_drop hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 38 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 39 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 40 (by decide))
    apply rt_fromAlt hact (by rw [mv2FnOps_80_size]; omega) (mv2Fn80_op_c21 41 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hP6a hP6b)

/-! ## Section 8: Master Certification Theorem (`cert_mv2_fn80_EVAL_AIR`) -/

set_option maxHeartbeats 1200000 in
/-- **Certified Shipped `mv2FnBody_80` (`EVAL_AIR`, 1,376 B, 1,092 ops, 6 loops, 0 branches):**
    On canonical `alpha`, `stateOut(32B)`, `stateIn(32B)`, `prog320(320B)`, `next(264B)`,
    `col(768B)`, `rZc(168B)`, evaluates the EXACT universal 62-constraint 13-opcode `G1` zkVM AIR
    `evalMinivmAirSpec` over `F_{p³}` with zero hardcoded program constants at exact VM cost `29562`! -/
theorem cert_mv2_fn80_EVAL_AIR :
    FnSpec mv2FnOps_80 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 29562 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha : EF3) (stateOut stateIn prog320 next col rZc : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧
        stateOut.size = 32 ∧ stateIn.size = 32 ∧ prog320.size = 320 ∧
        next.size = 264 ∧ col.size = 768 ∧ rZc.size = 168 ∧
        (∀ i < 32, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 11, (decodeEF3_24 (next.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (rZc.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ k < 32, FpCanon (readU64LEInt prog320 (64 + 8 * k))) ∧
        (∀ k < 4, FpCanon (readU64LEInt stateIn (8 * k))) ∧
        (∀ k < 4, FpCanon (readU64LEInt stateOut (8 * k))) ∧
        let res := evalMinivmAirSpec (decodeEF3List rZc 7) (decodeEF3List col 32) (decodeEF3List next 11)
          prog320 stateIn stateOut alpha
        sin = encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 ::
              stateOut :: stateIn :: prog320 :: next :: col :: rZc :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, stateOut, stateIn, prog320, next, col, rZc, rest,
     halphaC, hsoSz, hsiSz, hprogSz, hnextSz, hcolSz, hrSz, hcolC, hnextC, hrC, hprogImmC, hsiC, hsoC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let colL := decodeEF3List col 32; let nextL := decodeEF3List next 11; let rL := decodeEF3List rZc 7
  let isFirst := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3OneMinus (ef3Get rL i))) EF3.one
  let isLast := (List.range 6).foldl (fun acc i => EF3.mul acc (ef3Get rL i)) EF3.one
  let notLast := ef3OneMinus isLast
  have hisFC : isFirst.canonical := by simp only [isFirst, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  have hisLC : isLast.canonical := by simp only [isLast, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_mul_canon _ _
  have hnotLC : notLast.canonical := mv2_ef3_sub_canon _ _
  let isPc := expandEqBitsEF3 ((colL.drop 11).take 5)
  let progCtlV := (List.range 32).foldl (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (Int.ofNat (readU16LE prog320 (2 * k))))) EF3.zero
  let progImmV := (List.range 32).foldl (fun acc k => EF3.add acc (ef3Scale (ef3Get isPc k) (readU64LEInt prog320 (64 + 8 * k) % P))) EF3.zero
  have hprogCtlC : progCtlV.canonical := by simp only [progCtlV, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_add_canon _ _
  have hprogImmC' : progImmV.canonical := by simp only [progImmV, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact mv2_ef3_add_canon _ _
  let isOpB := expandEqBytesSpec ((colL.drop 16).take 4)
  let isDstB := expandEqBytesSpec ((colL.drop 20).take 3)
  let muxDst := ef3Dot (expandEqBitsEF3 ((colL.drop 20).take 3)) (colL.take 8)
  let muxSrc := ef3Dot (expandEqBitsEF3 ((colL.drop 23).take 3)) (colL.take 8)
  have hdotC : ∀ l1 l2, (ef3Dot l1 l2).canonical := by
    intro l1; induction l1 with
    | nil => intro l2; cases l2 <;> exact mv2_ef3_zero_canon
    | cons _ _ _ => intro l2; cases l2 with | nil => exact mv2_ef3_zero_canon | cons _ _ => exact mv2_ef3_add_canon _ _
  have h1 := fn80_phase1 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC stateOut stateIn prog320 next col rZc rest altOut hrSz hrC
  have h2a := fn80_phase2a tx idx cfg fnOut hcfg htbl cs ctrl hact (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 next col rZc rest altOut hcolSz hprogSz hcolC hprogImmC
  have h2b := fn80_phase2b tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) stateOut stateIn prog320 next col rZc rest altOut hcolSz hcolC
  have h4 := fn80_loop4_grpA16 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB isOpB (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 next col rZc rest altOut hcolSz hcolC
  let csA16 := (List.range 16).map (fun i => EF3.mul (ef3Get colL (10 + i)) (ef3SubBase (ef3Get colL (10 + i)) 1))
  let accA16 := csA16.foldl (fun a c => airAccStep alpha c a) 0
  have ⟨haccA16Bd, haccA16U⟩ := air_ef3Horner_foldl alpha halphaC csA16 (fun c hc => by simp only [csA16, List.mem_map] at hc; rcases hc with ⟨_, _, rfl⟩; exact mv2_ef3_mul_canon _ _) 0 air_packedBound_zero
  have h3 := fn80_phase3_blk0 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha progCtlV progImmV muxDst muxSrc halphaC hprogCtlC hprogImmC' (hdotC _ _) (hdotC _ _) accA16 haccA16Bd isDstB (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 next col rZc rest altOut hcolSz hcolC
  let getCol i := colL.getD i EF3.zero; let getNext i := nextL.getD i EF3.zero
  let getIsOp i := (expandEqBitsEF3 ((colL.drop 16).take 4)).getD i EF3.zero
  let pcBits := EF3.add (EF3.add (EF3.add (EF3.add (getCol 11) (ef3Scale (getCol 12) 2)) (ef3Scale (getCol 13) 4)) (ef3Scale (getCol 14) 8)) (ef3Scale (getCol 15) 16)
  let opVal := EF3.add (EF3.add (getCol 16) (ef3Scale (getCol 17) 2)) (EF3.add (ef3Scale (getCol 18) 4) (ef3Scale (getCol 19) 8))
  let dstVal := EF3.add (EF3.add (getCol 20) (ef3Scale (getCol 21) 2)) (ef3Scale (getCol 22) 4)
  let srcVal := EF3.add (EF3.add (getCol 23) (ef3Scale (getCol 24) 2)) (ef3Scale (getCol 25) 4)
  let ctlWord := EF3.add opVal (EF3.add (ef3Scale dstVal 16) (ef3Scale srcVal 128))
  let csRest : List EF3 := [(EF3.mul (getCol 31) (ef3SubBase (getCol 31) 1)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 16)), (EF3.mul (EF3.mul (getCol 19) (getCol 18)) (getCol 17)), (EF3.sub (getCol 8) pcBits), (EF3.sub ctlWord progCtlV), (EF3.sub (getCol 26) progImmV), (EF3.sub (getCol 27) muxDst), (EF3.sub (getCol 28) muxSrc), (EF3.mul (getCol 10) (EF3.oneMinus (getIsOp 0))), (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.mul (EF3.add (EF3.add (getIsOp 0) (getIsOp 8)) (getIsOp 10)) (EF3.sub (getCol 29) (getCol 27))) (EF3.mul (getIsOp 1) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 2) (EF3.add (EF3.sub (getCol 29) (getCol 27)) (getCol 28)))) (EF3.mul (getIsOp 3) (EF3.sub (getCol 29) (EF3.mul (getCol 27) (getCol 28))))) (EF3.mul (getIsOp 4) (EF3.sub (EF3.sub (getCol 29) (getCol 27)) (getCol 26)))) (EF3.mul (getIsOp 5) (EF3.sub (getCol 29) (getCol 28)))) (EF3.mul (getIsOp 6) (EF3.sub (getCol 29) (getCol 26)))) (EF3.mul (getIsOp 7) (EF3.sub (getCol 29) (getCol 31)))) (EF3.mul (getIsOp 12) (EF3.sub (EF3.sub (getCol 29) (EF3.mul (EF3.sq (getCol 30)) (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))) (getCol 27)))), (EF3.mul (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (getCol 28)) (getCol 31)), (EF3.mul (EF3.add (getIsOp 7) (getIsOp 8)) (EF3.sub (EF3.mul (getCol 28) (getCol 30)) (EF3.oneMinus (getCol 31)))), (EF3.mul (getIsOp 10) (getCol 28)), (EF3.mul (getIsOp 11) (EF3.sub (getCol 30) (EF3.mul (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 1)))), (EF3.mul (EF3.mul (getIsOp 11) (getCol 30)) (EF3.mul (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 2) (ef3SubBase (EF3.sub (getCol 28) (EF3.scale (getCol 29) 4)) 3))), (EF3.mul (getIsOp 12) (EF3.sub (getCol 30) (EF3.mul (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)) (EF3.sq (EF3.add (EF3.add (getCol 27) (getCol 28)) (getCol 26)))))), (EF3.mul (EF3.oneMinus (EF3.add (EF3.add (EF3.add (getIsOp 7) (getIsOp 8)) (getIsOp 11)) (getIsOp 12))) (getCol 30)), (EF3.mul (EF3.oneMinus (EF3.add (getIsOp 7) (getIsOp 8))) (getCol 31)), (EF3.mul (getCol 31) (getCol 30))]
  let acc0 := csRest.foldl (fun a c => airAccStep alpha c a) accA16
  have hcsRestC : ∀ c ∈ csRest, c.canonical := by
    have hcons : ∀ {a : EF3} {l : List EF3}, a.canonical → (∀ x ∈ l, x.canonical) → ∀ x ∈ a :: l, x.canonical := by
      intro a l ha hl x hx; cases hx with | head => exact ha | tail _ ht => exact hl x ht
    dsimp only [csRest]
    exact (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_sub_canon _ _) (hcons (mv2_ef3_sub_canon _ _) (hcons (mv2_ef3_sub_canon _ _) (hcons (mv2_ef3_sub_canon _ _) (hcons (mv2_ef3_sub_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_add_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (hcons (mv2_ef3_mul_canon _ _) (fun _ h => by cases h))))))))))))))))))))
  have ⟨hacc0Bd, hacc0U⟩ := air_ef3Horner_foldl alpha halphaC csRest hcsRestC accA16 haccA16Bd
  have h5 := fn80_loop5_grpD8 tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc0 (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isOpB (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 next col rZc rest altOut hcolSz hnextSz hcolC hnextC
  let isDstL := expandEqBitsEF3 ((colL.drop 20).take 3)
  let csD8 := (List.range 8).map (fun k =>
    let target := EF3.add (ef3Get colL k) (EF3.mul (ef3Get isDstL k) (EF3.sub (ef3Get colL 29) (ef3Get colL k)))
    EF3.sub (ef3Get nextL k) target)
  let accD8 := csD8.foldl (fun a c => airAccStep alpha c a) 0
  have ⟨haccD8Bd, haccD8U⟩ := air_ef3Horner_foldl alpha halphaC csD8 (fun c hc => by simp only [csD8, List.mem_map] at hc; rcases hc with ⟨_, _, rfl⟩; exact mv2_ef3_sub_canon _ _) 0 air_packedBound_zero
  have h4D := fn80_phase4_blkD tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc0 accD8 haccD8Bd (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 next col rZc rest altOut hcolSz hnextSz hcolC hnextC
  let csD3 : List EF3 := [(EF3.sub (getNext 8) (EF3.add (EF3.sub (ef3AddBase (getCol 8) 1) (getIsOp 0)) (EF3.mul (EF3.mul (getIsOp 8) (EF3.oneMinus (getCol 31))) (EF3.sub (getCol 26) (ef3AddBase (getCol 8) 1))))), (EF3.sub (getNext 9) (ef3AddBase (getCol 9) 1)), (EF3.sub (getNext 10) (getIsOp 0))]
  let accD := csD3.foldl (fun a c => airAccStep alpha c a) accD8
  have hcsD3C : ∀ c ∈ csD3, c.canonical := by
    intro c hc; simp only [csD3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl <;> exact mv2_ef3_sub_canon _ _
  have ⟨haccDBd, haccDU⟩ := air_ef3Horner_foldl alpha halphaC csD3 hcsD3C accD8 haccD8Bd
  have hsiC' : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateIn.extract (8 * i) (8 * (i + 1))).data.toList)) := fun i hi => by
    have h := hsiC i hi; unfold readU64LEInt at h; rwa [show 8 * i + 8 = 8 * (i + 1) by omega] at h
  have hsoC' : ∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stateOut.extract (8 * i) (8 * (i + 1))).data.toList)) := fun i hi => by
    have h := hsoC i hi; unfold readU64LEInt at h; rwa [show 8 * i + 8 = 8 * (i + 1) by omega] at h
  have h5E := fn80_phase5_blkE tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halphaC acc0 accD (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB isOpB (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) (encodeEF3_24 notLast) (encodeEF3_24 isLast) (encodeEF3_24 isFirst) (encodeEF3_24 alpha) stateOut stateIn prog320 next col rZc rest altOut hcolSz hsiSz hcolC hsiC'
  let accE0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateIn 0
  have hcol96Sz : (col.extract 0 96).size = 96 := by rw [ba_size_extract col 0 96 (by omega), hcolSz]; decide
  have hcol96Sub : ∀ i < 4, (col.extract 0 96).extract (24 * i) (24 * (i + 1)) = col.extract (24 * i) (24 * (i + 1)) := fun i hi => by
    have h := ba_extract_extract col 0 96 (24 * i) 24 (by decide) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at h; exact h
  have hcol96C : ∀ i < 4, (decodeEF3_24 ((col.extract 0 96).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    rw [hcol96Sub i hi]; exact hcolC i (by omega)
  have ⟨haccE0Bd, haccE0U⟩ := airStateLoopSpec_props halphaC 4 (col.extract 0 96) stateIn 0 hcol96Sz hsiSz hcol96C hsiC' air_packedBound_zero
  let csE7 := (List.range 7).map (fun i => ef3Get colL (4 + i))
  let accE := csE7.foldl (fun a c => airAccStep alpha c a) accE0
  have hcsE7C : ∀ c ∈ csE7, c.canonical := by
    intro c hc; simp only [csE7, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨i, hi, rfl⟩; dsimp only [ef3Get, colL]; rw [air_decodeEF3List_getD col 32 (4 + i) (by omega)]; exact hcolC (4 + i) (by omega)
  have ⟨haccEBd, haccEU⟩ := air_ef3Horner_foldl alpha halphaC csE7 hcsE7C accE0 haccE0Bd
  have h6 := fn80_phase6_combine tx idx cfg fnOut hcfg htbl cs ctrl hact alpha notLast isLast isFirst halphaC hnotLC hisLC hisFC acc0 accD accE hacc0Bd haccDBd haccEBd (encodeEF3_24 muxSrc) (encodeEF3_24 muxDst) isDstB (encodeEF3_24 progImmV) (encodeEF3_24 progCtlV) stateOut stateIn prog320 next col rZc rest altOut hcolSz hrSz hsoSz hcolC hrC hsoC'
  -- Algebraic proof that VM's combined result = evalMinivmAirSpec!
  let accF0 := airStateLoopSpec alpha 4 (col.extract 0 96) stateOut 0
  have ⟨haccF0Bd, haccF0U⟩ := airStateLoopSpec_props halphaC 4 (col.extract 0 96) stateOut 0 hcol96Sz hsoSz hcol96C hsoC' air_packedBound_zero
  let accF := airAccStep alpha (EF3.oneMinus (getIsOp 0)) accF0
  have haccFU : unpack17 accF = EF3.add (EF3.mul (unpack17 accF0) alpha) (ef3OneMinus (getIsOp 0)) := by
    dsimp only [accF, EF3.oneMinus]; rw [airAccStep_unpack halphaC (mv2_ef3_sub_canon _ _), air_ef3_mul_comm alpha]; rfl
  -- Unpack each of the 4 blocks into ef3Horner of the exact MiniVmV2Spec constraint lists!
  have hVmEqSpec :
      EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (EF3.add (EF3.mul (unpack17 acc0) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha))
        (EF3.mul (unpack17 accD) notLast)) (EF3.mul (EF3.mul (EF3.sq (EF3.sq (EF3.sq alpha))) (EF3.sq alpha)) alpha))
        (EF3.mul (unpack17 accE) isFirst)) (EF3.mul (EF3.sq (EF3.sq alpha)) alpha)) (EF3.mul (unpack17 accF) isLast)) (EF3.oneMinus (rL.getD 6 EF3.zero)) =
      evalMinivmAirSpec rL colL nextL prog320 stateIn stateOut alpha := by
    rw [air_pow11 alpha halphaC, air_pow5 alpha halphaC]
    -- Show unpack17 acc0 = ef3Horner alpha (grpA ++ grpB ++ grpC)
    have hu0 : unpack17 acc0 = ef3Horner alpha (csA16 ++ csRest) := by
      unfold ef3Horner; rw [List.foldl_append]; dsimp only [acc0]; rw [hacc0U]; dsimp only [accA16]; rw [haccA16U, air_unpack17_zero]
    have huD : unpack17 accD = ef3Horner alpha (csD8 ++ csD3) := by
      unfold ef3Horner; rw [List.foldl_append]; dsimp only [accD]; rw [haccDU]; dsimp only [accD8]; rw [haccD8U, air_unpack17_zero]
    let csE4 := (List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateIn (8 * k) % P))
    have huE0 : unpack17 accE0 = ef3Horner alpha csE4 := by
      dsimp only [accE0]; rw [haccE0U, air_unpack17_zero]; unfold ef3Horner
      apply congrArg (List.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero)
      apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk
      rw [hcol96Sub k hk]; dsimp only [ef3Get, colL, readU64LEInt]
      rw [air_decodeEF3List_getD col 32 k (by omega), show 8 * k + 8 = 8 * (k + 1) by omega]
    have huE : unpack17 accE = ef3Horner alpha (csE4 ++ csE7) := by
      dsimp only [accE]; rw [haccEU, huE0]; unfold ef3Horner; rw [List.foldl_append]
    let csF4 := (List.range 4).map (fun k => ef3SubBase (ef3Get colL k) (readU64LEInt stateOut (8 * k) % P))
    have huF0 : unpack17 accF0 = ef3Horner alpha csF4 := by
      dsimp only [accF0]; rw [haccF0U, air_unpack17_zero]; unfold ef3Horner
      apply congrArg (List.foldl (fun a c => EF3.add (EF3.mul a alpha) c) EF3.zero)
      apply List.map_congr_left; intro k hk; simp only [List.mem_range] at hk
      rw [hcol96Sub k hk]; dsimp only [ef3Get, colL, readU64LEInt]
      rw [air_decodeEF3List_getD col 32 k (by omega), show 8 * k + 8 = 8 * (k + 1) by omega]
    let csF := csF4 ++ [ef3OneMinus (getIsOp 0)]
    have huF : unpack17 accF = ef3Horner alpha csF := by
      rw [haccFU, huF0]; unfold ef3Horner csF; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hu0, huD, huE, huF]
    have hlenD : ((csD8 ++ csD3).map (EF3.mul notLast)).length = 11 := by simp [csD8, csD3]
    have hlenE : ((csE4 ++ csE7).map (EF3.mul isFirst)).length = 11 := by simp [csE4, csE7]
    have hlenF : (csF.map (EF3.mul isLast)).length = 5 := by simp [csF, csF4]
    have hStepD := air_ef3Horner_append alpha halphaC (csA16 ++ csRest) ((csD8 ++ csD3).map (EF3.mul notLast))
    rw [hlenD] at hStepD
    have hStepE := air_ef3Horner_append alpha halphaC ((csA16 ++ csRest) ++ (csD8 ++ csD3).map (EF3.mul notLast)) ((csE4 ++ csE7).map (EF3.mul isFirst))
    rw [hlenE] at hStepE
    have hStepF := air_ef3Horner_append alpha halphaC (((csA16 ++ csRest) ++ (csD8 ++ csD3).map (EF3.mul notLast)) ++ (csE4 ++ csE7).map (EF3.mul isFirst)) (csF.map (EF3.mul isLast))
    rw [hlenF] at hStepF
    rw [← air_ef3Horner_gated alpha notLast (csD8 ++ csD3), ← air_ef3Horner_gated alpha isFirst (csE4 ++ csE7),
        ← air_ef3Horner_gated alpha isLast csF, ← hStepD, ← hStepE, ← hStepF]
    unfold evalMinivmAirSpec
    rw [air_ef3_mul_comm]; apply congrArg (EF3.mul (ef3OneMinus (ef3Get rL 6)))
    apply congrArg (ef3Horner alpha)
    -- Show exact list equality of all 62 constraints!
    unfold minivmAirConstraints
    dsimp only [csA16, csRest, csD8, csD3, csE4, csE7, csF, csF4, getCol, getNext, getIsOp, ef3Get, pcBits, opVal, dstVal, srcVal, ctlWord, isFirst, isLast, notLast, progCtlV, progImmV, isPc, isDstL, muxDst, muxSrc, ef3OneMinus]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.append_assoc, List.map_append]
    -- Every constraint except GrpC[6] (mul_assoc) and GrpC[7] (mul_comm) is rfl!
    have hc6 : ∀ a b c d : EF3, EF3.mul (EF3.mul a b) (EF3.mul c d) = EF3.mul (EF3.mul (EF3.mul a b) c) d :=
      fun a b c d => (air_ef3_mul_assoc (EF3.mul a b) c d).symm
    have hc7 : ∀ t : EF3, EF3.mul t (EF3.sq t) = EF3.mul (EF3.sq t) t :=
      fun t => air_ef3_mul_comm t (EF3.sq t)
    simp only [EF3.oneMinus, EF3.scale, fMul, ef3Scale, hc6, hc7]
  dsimp only at h6
  rw [hVmEqSpec] at h6
  rw [mv2FnOps_80_size]
  exact rt_cast_cost (by decide)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans h1 h2a) h2b) h4) h3) h5) h4D) h5E) h6)

end CashVM.MiniVmV2Cert
