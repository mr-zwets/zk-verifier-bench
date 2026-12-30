import CashVM.MiniVmV2CertBase
import CashVM.MiniVmV2Bisim
import CashVM.WhirD13V2Cert

/-!
# CashVM.MiniVmV2CertBisim

Certifies **40 additional `OP_DEFINE` functions** of shipped `minivm-v2/code/blob1.hex`
(**21 byte-exact** + **19 closed `OP_INVOKE`-bisimulation**), advancing direct certification
from `16 / 83` to **`56 / 83` `OP_DEFINE` functions** with **ZERO `sorry`**,
**ZERO `native_decide`**, and **ZERO custom axioms**:
- **21 byte-exact functions:** `fn2` (`ADDE`), `fn3` (`PK_EF`), `fn5` (`SUBE`),
  `fn7` (`UNP_EF` + bidirectional `iff`), `fn9` (`UNPK_SK`), `fn10` (`QUAD_STEP`),
  `fn11` (`MUL_COL17_PK`), `fn12` (`PAIRK`), `fn17` (`CANON17`), `fn18` (`MULF`),
  `fn19` (`SQZ_EF`), `fn24` (`MK_POW_ENTRY`), `fn25` (`MUL_MOD_P_STEP`),
  `fn29` (`SWAP_PK24_TO_17`), `fn55` (`MUL2_MOD_P`), `fn63` (`PK24_HEAD_LOOP`),
  `fn66` (`MULE_PK`), `fn69` (`POW5`), `fn70` (`MERKLE_PRUNED`),
  `fn71` (`MUL_COL17_CANON` + packed), `fn76` (`SQZ_Q_VERIFY`).
- **19 closed-bisimulation functions** (transported step-for-step with exact cost via
  `CashVM.MiniVmV2Bisim.bisim_runsTo`): `fn0` (`GET_EF`), `fn1` (`MULE`),
  `fn4` (`UNPF_FAST`), `fn6` (`ONE_M`), `fn13` (`SQE`), `fn20` (`COLW_STEP`),
  `fn26` (`PACK17_HORNER_PART`), `fn33` (`MUL_MOD_P_5X`), `fn36` (`EQ_STEP`),
  `fn39` (`EQ_FOLD_LOOP`), `fn45` (`SC_DEG2_WRAP`), `fn48` (`SPLIT_PAIR_EQ_STEP`),
  `fn65` (`SC_DEG2`), `fn68` (`MK_POW`), `fn72` (`T0_FOLD4`),
  `fn73` (`FOLD_T0_BASE_K6`), `fn74` (`PACK_FP`), `fn75` (`FINAL_EVAL`),
  `fn77` (`ACCUM_COL17_LOOP`).
-/

set_option maxRecDepth 2000

namespace CashVM.MiniVmV2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Bisim

/-! ## Section 1: 21 Byte-Exact `OP_DEFINE` Functions (Zero-Cost Direct Reuse) -/

set_option maxRecDepth 40000 in
theorem mv2FnBody_2_eq_v2 : mv2FnBody_2 = v2FnBody_1 := by decide
theorem decode_mv2FnBody_2 : decodeBytecode mv2FnBody_2 = some fnOps_2 := by
  rw [mv2FnBody_2_eq_v2]; exact decode_v2FnBody_1
abbrev cert_mv2_fn2_ADDE := @cert_v2_fn1_ADDE

set_option maxRecDepth 40000 in
theorem mv2FnBody_3_eq_v2 : mv2FnBody_3 = v2FnBody_2 := by decide
theorem decode_mv2FnBody_3 : decodeBytecode mv2FnBody_3 = some v2FnOps_2 := by
  rw [mv2FnBody_3_eq_v2]; exact decode_v2FnBody_2
abbrev cert_mv2_fn3_PK_EF := @cert_v2_fn2_PK_EF

set_option maxRecDepth 40000 in
theorem mv2FnBody_5_eq_v2 : mv2FnBody_5 = v2FnBody_8 := by decide
theorem decode_mv2FnBody_5 : decodeBytecode mv2FnBody_5 = some fnOps_5 := by
  rw [mv2FnBody_5_eq_v2]; exact decode_v2FnBody_8
abbrev cert_mv2_fn5_SUBE := @cert_v2_fn8_SUBE

set_option maxRecDepth 40000 in
theorem mv2FnBody_7_eq_v2 : mv2FnBody_7 = v2FnBody_5 := by decide
theorem decode_mv2FnBody_7 : decodeBytecode mv2FnBody_7 = some v2FnOps_5 := by
  rw [mv2FnBody_7_eq_v2]; exact decode_v2FnBody_5
abbrev cert_mv2_fn7_UNP_EF := @cert_v2_fn5_UNP_EF
abbrev cert_mv2_fn7_UNP_EF_iff := @cert_v2_fn5_UNP_EF_iff

set_option maxRecDepth 40000 in
theorem mv2FnBody_9_eq_v2 : mv2FnBody_9 = v2FnBody_4 := by decide
theorem decode_mv2FnBody_9 : decodeBytecode mv2FnBody_9 = some v2FnOps_4 := by
  rw [mv2FnBody_9_eq_v2]; exact decode_v2FnBody_4
abbrev cert_mv2_fn9_UNPK_SK := @cert_v2_fn4_UNPK_SK

set_option maxRecDepth 40000 in
theorem mv2FnBody_10_eq_v2 : mv2FnBody_10 = v2FnBody_9 := by decide
theorem decode_mv2FnBody_10 : decodeBytecode mv2FnBody_10 = some v2FnOps_9 := by
  rw [mv2FnBody_10_eq_v2]; exact decode_v2FnBody_9
abbrev cert_mv2_fn10_QUAD_STEP := @cert_v2_fn9_QUAD_STEP

set_option maxRecDepth 40000 in
theorem mv2FnBody_11_eq_v2 : mv2FnBody_11 = v2FnBody_19 := by decide
theorem decode_mv2FnBody_11 : decodeBytecode mv2FnBody_11 = some fnOps_14 := by
  rw [mv2FnBody_11_eq_v2]; exact decode_v2FnBody_19
abbrev cert_mv2_fn11_MUL_COL17_PK := @cert_v2_fn19_MUL_COL17_PK

set_option maxRecDepth 40000 in
theorem mv2FnBody_12_eq_v2 : mv2FnBody_12 = v2FnBody_10 := by decide
theorem decode_mv2FnBody_12 : decodeBytecode mv2FnBody_12 = some v2FnOps_10 := by
  rw [mv2FnBody_12_eq_v2]; exact decode_v2FnBody_10
abbrev cert_mv2_fn12_PAIRK := @cert_v2_fn10_PAIRK

set_option maxRecDepth 40000 in
theorem mv2FnBody_17_eq_v2 : mv2FnBody_17 = v2FnBody_6 := by decide
theorem decode_mv2FnBody_17 : decodeBytecode mv2FnBody_17 = some fnOps_8 := by
  rw [mv2FnBody_17_eq_v2]; exact decode_v2FnBody_6
abbrev cert_mv2_fn17_CANON17 := @cert_v2_fn6_CANON17

set_option maxRecDepth 40000 in
theorem mv2FnBody_18_eq_v2 : mv2FnBody_18 = v2FnBody_31 := by decide
theorem decode_mv2FnBody_18 : decodeBytecode mv2FnBody_18 = some fnOps_29 := by
  rw [mv2FnBody_18_eq_v2]; exact decode_v2FnBody_31
abbrev cert_mv2_fn18_MULF := @cert_v2_fn31_MULF

set_option maxRecDepth 40000 in
theorem mv2FnBody_19_eq_v2 : mv2FnBody_19 = v2FnBody_41 := by decide
theorem decode_mv2FnBody_19 : decodeBytecode mv2FnBody_19 = some fnOps_30 := by
  rw [mv2FnBody_19_eq_v2]; exact decode_v2FnBody_41
abbrev cert_mv2_fn19_SQZ_EF := @cert_v2_fn41_SQZ_EF

set_option maxRecDepth 40000 in
theorem mv2FnBody_24_eq_v2 : mv2FnBody_24 = v2FnBody_38 := by decide
theorem decode_mv2FnBody_24 : decodeBytecode mv2FnBody_24 = some fnOps_27 := by
  rw [mv2FnBody_24_eq_v2]; exact decode_v2FnBody_38
abbrev cert_mv2_fn24_MK_POW_ENTRY := @cert_v2_fn38_MK_POW_ENTRY

set_option maxRecDepth 40000 in
theorem mv2FnBody_25_eq_v2 : mv2FnBody_25 = v2FnBody_39 := by decide
theorem decode_mv2FnBody_25 : decodeBytecode mv2FnBody_25 = some v2FnOps_39 := by
  rw [mv2FnBody_25_eq_v2]; exact decode_v2FnBody_39
abbrev cert_mv2_fn25_MUL_MOD_P_STEP := @cert_v2_fn39_MUL_MOD_P_STEP

set_option maxRecDepth 40000 in
theorem mv2FnBody_29_eq_v2 : mv2FnBody_29 = v2FnBody_49 := by decide
theorem decode_mv2FnBody_29 : decodeBytecode mv2FnBody_29 = some v2FnOps_49 := by
  rw [mv2FnBody_29_eq_v2]; exact decode_v2FnBody_49
abbrev cert_mv2_fn29_SWAP_PK24_TO_17 := @cert_v2_fn49_SWAP_PK24_TO_17

set_option maxRecDepth 40000 in
theorem mv2FnBody_55_eq_v2 : mv2FnBody_55 = v2FnBody_89 := by decide
theorem decode_mv2FnBody_55 : decodeBytecode mv2FnBody_55 = some v2FnOps_89 := by
  rw [mv2FnBody_55_eq_v2]; exact decode_v2FnBody_89
abbrev cert_mv2_fn55_MUL2_MOD_P := @cert_v2_fn89_MUL2_MOD_P

set_option maxRecDepth 40000 in
theorem mv2FnBody_63_eq_v2 : mv2FnBody_63 = v2FnBody_32 := by decide
theorem decode_mv2FnBody_63 : decodeBytecode mv2FnBody_63 = some v2FnOps_32 := by
  rw [mv2FnBody_63_eq_v2]; exact decode_v2FnBody_32
abbrev cert_mv2_fn63_PK24_HEAD_LOOP := @cert_v2_fn32_PK24_HEAD_LOOP

set_option maxRecDepth 40000 in
theorem mv2FnBody_66_eq_v2 : mv2FnBody_66 = v2FnBody_40 := by decide
theorem decode_mv2FnBody_66 : decodeBytecode mv2FnBody_66 = some fnOps_28 := by
  rw [mv2FnBody_66_eq_v2]; exact decode_v2FnBody_40
abbrev cert_mv2_fn66_MULE_PK := @cert_v2_fn40_MULE_PK

set_option maxRecDepth 40000 in
theorem mv2FnBody_69_eq_v2 : mv2FnBody_69 = v2FnBody_98 := by decide
theorem decode_mv2FnBody_69 : decodeBytecode mv2FnBody_69 = some fnOps_73 := by
  rw [mv2FnBody_69_eq_v2]; exact decode_v2FnBody_98
abbrev cert_mv2_fn69_POW5 := @cert_v2_fn98_POW5

set_option maxRecDepth 40000 in
theorem mv2FnBody_70_eq_v2 : mv2FnBody_70 = v2FnBody_99 := by decide
theorem decode_mv2FnBody_70 : decodeBytecode mv2FnBody_70 = some v2FnOps_99 := by
  rw [mv2FnBody_70_eq_v2]; exact decode_v2FnBody_99
abbrev cert_mv2_fn70_MERKLE_PRUNED := @cert_v2_fn99_MERKLE_PRUNED

set_option maxRecDepth 40000 in
theorem mv2FnBody_71_eq_v2 : mv2FnBody_71 = v2FnBody_100 := by decide
theorem decode_mv2FnBody_71 : decodeBytecode mv2FnBody_71 = some fnOps_75 := by
  rw [mv2FnBody_71_eq_v2]; exact decode_v2FnBody_100
abbrev cert_mv2_fn71_MUL_COL17_CANON := @cert_v2_fn100_MUL_COL17_CANON
abbrev cert_mv2_fn71_MUL_COL17_CANON_packed := @cert_v2_fn100_MUL_COL17_CANON_packed

set_option maxRecDepth 40000 in
theorem mv2FnBody_76_eq_v2 : mv2FnBody_76 = v2FnBody_105 := by decide
theorem decode_mv2FnBody_76 : decodeBytecode mv2FnBody_76 = some v2FnOps_105 := by
  rw [mv2FnBody_76_eq_v2]; exact decode_v2FnBody_105
abbrev cert_mv2_fn76_SQZ_Q_VERIFY := @cert_v2_fn105_SQZ_Q_VERIFY

/-! ## Section 2: Decoded Opcode Arrays for the 19 Closed-Bisimulation Functions -/

def mv2FnOps_0 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opSmallInt 4, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_0 : decodeBytecode mv2FnBody_0 = some mv2FnOps_0 :=
  decode_of_list_eq mv2FnBody_0 mv2FnOps_0 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opFromAltStack, .opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .opSmallInt 9, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_1 : decodeBytecode mv2FnBody_1 = some mv2FnOps_1 :=
  decode_of_list_eq mv2FnBody_1 mv2FnOps_1 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_4 : Array Opcode := #[.opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .opSmallInt 14, .opInvoke, .opRot, .opSmallInt 14, .opInvoke, .opRot, .opSmallInt 14, .opInvoke, .opRot]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_4 : decodeBytecode mv2FnBody_4 = some mv2FnOps_4 :=
  decode_of_list_eq mv2FnBody_4 mv2FnOps_4 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_6 : Array Opcode := #[.opSmallInt 15, .opInvoke, .opSwap, .opSub, .opSmallInt 15, .opInvoke, .opMod, .opToAltStack, .opSmallInt 15, .opInvoke, .opSwap, .opSub, .opSmallInt 15, .opInvoke, .opMod, .opToAltStack, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opSwap, .opSub, .opSmallInt 15, .opInvoke, .opMod, .opFromAltStack, .opFromAltStack]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_6 : decodeBytecode mv2FnBody_6 = some mv2FnOps_6 :=
  decode_of_list_eq mv2FnBody_6 mv2FnOps_6 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_13 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opLShiftNum, .opAdd, .opDup, .opMul, .push (.direct 1) (ByteArray.mk #[0x55]), .opNum2Bin, .push (.direct 1) (ByteArray.mk #[0x33]), .opSplit, .opBin2Num, .opSmallInt 7, .opMul, .opSwap, .opBin2Num, .opAdd, .opSmallInt 9, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_13 : decodeBytecode mv2FnBody_13 = some mv2FnOps_13 :=
  decode_of_list_eq mv2FnBody_13 mv2FnOps_13 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_20 : Array Opcode := #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .push .op0 ByteArray.empty, .push .op0 ByteArray.empty, .opSmallInt 5, .opInvoke, .opSmallInt 1, .opInvoke, .opRot, .opSmallInt 1, .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opRot, .opRot, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 8, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_20 : decodeBytecode mv2FnBody_20 = some mv2FnOps_20 :=
  decode_of_list_eq mv2FnBody_20 mv2FnOps_20 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_26 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_26 : decodeBytecode mv2FnBody_26 = some mv2FnOps_26 :=
  decode_of_list_eq mv2FnBody_26 mv2FnOps_26 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_33 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x19]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_33 : decodeBytecode mv2FnBody_33 = some mv2FnOps_33 :=
  decode_of_list_eq mv2FnBody_33 mv2FnOps_33 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private def mv2FnOps_36_c0 : Array Opcode := #[.opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 1, .opInvoke, .opDup, .opAdd, .opSmallInt 3, .opRoll, .opSub, .opSmallInt 5, .opRoll, .opSub, .push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opDup, .opAdd, .opSmallInt 2, .opRoll, .opSub, .opSmallInt 3, .opRoll, .opSub]
private def mv2FnBytes_36_c0 : List UInt8 := [0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x51, 0x8a, 0x76, 0x93, 0x53, 0x7a, 0x94, 0x55, 0x7a, 0x94, 0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x76, 0x93, 0x52, 0x7a, 0x94, 0x53, 0x7a, 0x94]
private def mv2FnOps_36_c1 : Array Opcode := #[.push (.direct 9) (ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opDup, .opAdd, .opSwap, .opSub, .opSwap, .opSub, .push (.direct 9) (ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01]), .opAdd, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opFromAltStack, .opFromAltStack]
private def mv2FnBytes_36_c1 : List UInt8 := [0x09, 0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x76, 0x93, 0x7c, 0x94, 0x7c, 0x94, 0x09, 0x03, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01, 0x93, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6c, 0x6c]
def mv2FnOps_36 : Array Opcode := (mv2FnOps_36_c0 ++ mv2FnOps_36_c1)
set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_36 : decodeBytecode mv2FnBody_36 = some mv2FnOps_36 := by
  apply decode_of_chunks_eq mv2FnBody_36 mv2FnOps_36 [mv2FnBytes_36_c0, mv2FnBytes_36_c1] [mv2FnOps_36_c0, mv2FnOps_36_c1]
  · decide
  · simp only [mv2FnOps_36, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

def mv2FnOps_39 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opFromAltStack, .opFromAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x30]), .opInvoke, .opSmallInt 1, .opInvoke, .opFromAltStack, .opFromAltStack, .opSize, .opNot, .opUntil, .op2Drop]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_39 : decodeBytecode mv2FnBody_39 = some mv2FnOps_39 :=
  decode_of_list_eq mv2FnBody_39 mv2FnOps_39 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_45 : Array Opcode := #[.opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opSmallInt 5, .opRoll]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_45 : decodeBytecode mv2FnBody_45 = some mv2FnOps_45 :=
  decode_of_list_eq mv2FnBody_45 mv2FnOps_45 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

def mv2FnOps_48 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opToAltStack, .opSmallInt 4, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 4, .opInvoke, .push (.direct 1) (ByteArray.mk #[0x24]), .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_48 : decodeBytecode mv2FnBody_48 = some mv2FnOps_48 :=
  decode_of_list_eq mv2FnBody_48 mv2FnOps_48 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private def mv2FnOps_65_c0 : Array Opcode := #[.push .op0 ByteArray.empty, .opToAltStack, .opBegin, .opSmallInt 4, .opRoll, .push (.direct 1) (ByteArray.mk #[0x30]), .opSplit, .opSmallInt 5, .opRoll, .push (.direct 1) (ByteArray.mk #[0x00]), .opCat, .opSmallInt 2, .opPick, .opCat, .opSha256, .opSmallInt 7, .opPick, .opIf, .opSwap, .opSmallInt 8, .opSplit, .opRot, .opRot, .opSmallInt 8, .opPick, .push (.direct 1) (ByteArray.mk #[0x3a]), .opInvoke, .opEndIf, .push (.direct 1) (ByteArray.mk #[0x13]), .opInvoke, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2]
private def mv2FnBytes_65_c0 : List UInt8 := [0x00, 0x6b, 0x65, 0x54, 0x7a, 0x01, 0x30, 0x7f, 0x55, 0x7a, 0x01, 0x00, 0x7e, 0x52, 0x79, 0x7e, 0xa8, 0x57, 0x79, 0x63, 0x7c, 0x58, 0x7f, 0x7b, 0x7b, 0x58, 0x79, 0x01, 0x3a, 0x8a, 0x68, 0x01, 0x13, 0x8a, 0x52, 0x79, 0x52, 0x79, 0x52]
private def mv2FnOps_65_c1 : Array Opcode := #[.opPick, .opSmallInt 3, .opInvoke, .opFromAltStack, .opSwap, .opCat, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opRot, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .opSmallInt 7, .opInvoke, .opSmallInt 3, .opRoll, .opSmallInt 7, .opInvoke, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 10, .opRoll, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick]
private def mv2FnBytes_65_c1 : List UInt8 := [0x79, 0x53, 0x8a, 0x6c, 0x7c, 0x7e, 0x6b, 0x6b, 0x6b, 0x6b, 0x7b, 0x01, 0x18, 0x7f, 0x57, 0x8a, 0x53, 0x7a, 0x57, 0x8a, 0x5a, 0x7a, 0x5a, 0x7a, 0x5a, 0x7a, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x52, 0x79, 0x52, 0x79]
private def mv2FnOps_65_c2 : Array Opcode := #[.opSmallInt 2, .opPick, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opInvoke, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 8, .opPick, .opSmallInt 5, .opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opSmallInt 2, .opPick, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 11, .opRoll, .opSmallInt 1, .opInvoke, .opSmallInt 2]
private def mv2FnBytes_65_c2 : List UInt8 := [0x52, 0x79, 0x52, 0x8a, 0x55, 0x8a, 0x58, 0x79, 0x58, 0x79, 0x58, 0x79, 0x55, 0x8a, 0x6c, 0x6c, 0x6c, 0x52, 0x79, 0x52, 0x79, 0x52, 0x79, 0x6b, 0x6b, 0x6b, 0x5b, 0x7a, 0x5b, 0x7a, 0x5b, 0x7a, 0x51, 0x8a, 0x52]
private def mv2FnOps_65_c3 : Array Opcode := #[.opInvoke, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 1, .opInvoke, .opSmallInt 2, .opInvoke, .opSmallInt 5, .opRoll, .op1Sub, .opDup, .opNot, .opToAltStack, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opSmallInt 5, .opRoll, .opFromAltStack, .opUntil, .opSmallInt 6, .opRoll, .opDrop, .opSmallInt 5, .opRoll, .opDrop, .opFromAltStack]
private def mv2FnBytes_65_c3 : List UInt8 := [0x8a, 0x6c, 0x6c, 0x6c, 0x51, 0x8a, 0x52, 0x8a, 0x55, 0x7a, 0x8c, 0x76, 0x91, 0x6b, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x55, 0x7a, 0x6c, 0x66, 0x56, 0x7a, 0x75, 0x55, 0x7a, 0x75, 0x6c]
def mv2FnOps_65 : Array Opcode := ((mv2FnOps_65_c0 ++ mv2FnOps_65_c1) ++ (mv2FnOps_65_c2 ++ mv2FnOps_65_c3))
set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_65 : decodeBytecode mv2FnBody_65 = some mv2FnOps_65 := by
  apply decode_of_chunks_eq mv2FnBody_65 mv2FnOps_65 [mv2FnBytes_65_c0, mv2FnBytes_65_c1, mv2FnBytes_65_c2, mv2FnBytes_65_c3] [mv2FnOps_65_c0, mv2FnOps_65_c1, mv2FnOps_65_c2, mv2FnOps_65_c3]
  · decide
  · simp only [mv2FnOps_65, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

def mv2FnOps_68 : Array Opcode := #[.opToAltStack, .opBegin, .opSmallInt 1, .opSmallInt 9, .opNum2Bin, .opOver, .opSmallInt 3, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x18]), .opInvoke, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop, .opRot, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opDrop, .opFromAltStack, .opDrop]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_68 : decodeBytecode mv2FnBody_68 = some mv2FnOps_68 :=
  decode_of_list_eq mv2FnBody_68 mv2FnOps_68 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

private def mv2FnOps_72_c0 : Array Opcode := #[.opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x3c]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 12, .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick]
private def mv2FnBytes_72_c0 : List UInt8 := [0x6c, 0x01, 0x1c, 0x79, 0x01, 0x1c, 0x79, 0x01, 0x1c, 0x79, 0x53, 0x79, 0x01, 0x3c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x5c, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79]
private def mv2FnOps_72_c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x54]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x24]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12]
private def mv2FnBytes_72_c1 : List UInt8 := [0x01, 0x54, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x24, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5c]
private def mv2FnOps_72_c2 : Array Opcode := #[.opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12]
private def mv2FnBytes_72_c2 : List UInt8 := [0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5c]
private def mv2FnOps_72_c3 : Array Opcode := #[.opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x18]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x48])]
private def mv2FnBytes_72_c3 : List UInt8 := [0x8a, 0x6b, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x01, 0x11, 0x79, 0x53, 0x79, 0x01, 0x18, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x48]
private def mv2FnOps_72_c4 : Array Opcode := #[.opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
private def mv2FnBytes_72_c4 : List UInt8 := [0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
private def mv2FnOps_72_c5 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 10, .opPick, .opSmallInt 3, .opPick, .push (.direct 1) (ByteArray.mk #[0x30]), .opLShiftNum, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opSmallInt 5, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
private def mv2FnBytes_72_c5 : List UInt8 := [0x6c, 0x6c, 0x6c, 0x6c, 0x5a, 0x79, 0x5a, 0x79, 0x5a, 0x79, 0x53, 0x79, 0x01, 0x30, 0x8d, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x55, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
private def mv2FnOps_72_c6 : Array Opcode := #[.opFromAltStack, .opFromAltStack, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 5, .opPick, .opSmallInt 3, .opPick, .opSmallInt 6, .opRoll, .opSmallInt 6, .opRoll, .opSmallInt 12, .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .opFromAltStack]
private def mv2FnBytes_72_c6 : List UInt8 := [0x6c, 0x6c, 0x55, 0x79, 0x55, 0x79, 0x55, 0x79, 0x53, 0x79, 0x56, 0x7a, 0x56, 0x7a, 0x5c, 0x8a, 0x6b, 0x6d, 0x6d, 0x6c]
def mv2FnOps_72 : Array Opcode := ((mv2FnOps_72_c0 ++ (mv2FnOps_72_c1 ++ mv2FnOps_72_c2)) ++ ((mv2FnOps_72_c3 ++ mv2FnOps_72_c4) ++ (mv2FnOps_72_c5 ++ mv2FnOps_72_c6)))
set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_72 : decodeBytecode mv2FnBody_72 = some mv2FnOps_72 := by
  apply decode_of_chunks_eq mv2FnBody_72 mv2FnOps_72 [mv2FnBytes_72_c0, mv2FnBytes_72_c1, mv2FnBytes_72_c2, mv2FnBytes_72_c3, mv2FnBytes_72_c4, mv2FnBytes_72_c5, mv2FnBytes_72_c6] [mv2FnOps_72_c0, mv2FnOps_72_c1, mv2FnOps_72_c2, mv2FnOps_72_c3, mv2FnOps_72_c4, mv2FnOps_72_c5, mv2FnOps_72_c6]
  · decide
  · simp only [mv2FnOps_72, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private def mv2FnOps_73_c0 : Array Opcode := #[.opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack]
private def mv2FnBytes_73_c0 : List UInt8 := [0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x6b, 0x6b, 0x6b, 0x6b, 0x6b]
private def mv2FnOps_73_c1 : Array Opcode := #[.opSmallInt 15, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .opSmallInt 16, .opPick, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opSwap, .op2Dup, .push (.direct 1) (ByteArray.mk #[0x42]), .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opSplit, .opSmallInt 3, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 6, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20])]
private def mv2FnBytes_73_c1 : List UInt8 := [0x5f, 0x79, 0x95, 0x01, 0x11, 0x8a, 0x7c, 0x60, 0x79, 0x95, 0x01, 0x11, 0x8a, 0x7c, 0x6e, 0x01, 0x42, 0x8a, 0x6b, 0x6b, 0x6b, 0x02, 0x80, 0x00, 0x7f, 0x02, 0x80, 0x00, 0x7f, 0x02, 0x80, 0x00, 0x7f, 0x53, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x56, 0x7a, 0x01, 0x20]
private def mv2FnOps_73_c2 : Array Opcode := #[.opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 9, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opSmallInt 12, .opRoll, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x20]), .opSplit, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x27]), .push (.direct 1) (ByteArray.mk #[0x57]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x7e]), .push (.direct 2) (ByteArray.mk #[0x9f, 0x00]), .opSmallInt 15]
private def mv2FnBytes_73_c2 : List UInt8 := [0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x59, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x5c, 0x7a, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x01, 0x20, 0x7f, 0x6c, 0x6c, 0x6c, 0x01, 0x4e, 0x01, 0x27, 0x01, 0x57, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x7e, 0x02, 0x9f, 0x00, 0x5f]
private def mv2FnOps_73_c3 : Array Opcode := #[.opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .opSmallInt 6, .opSmallInt 3, .push (.direct 1) (ByteArray.mk #[0x33]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x36]), .push (.direct 1) (ByteArray.mk #[0x7b]), .push (.direct 2) (ByteArray.mk #[0xab, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x75]), .push (.direct 2) (ByteArray.mk #[0xa5, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x5a]), .push (.direct 1) (ByteArray.mk #[0x2d]), .push (.direct 1) (ByteArray.mk #[0x5d]), .opSmallInt 6, .opRoll, .opSmallInt 10]
private def mv2FnBytes_73_c3 : List UInt8 := [0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x56, 0x53, 0x01, 0x33, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x36, 0x01, 0x7b, 0x02, 0xab, 0x00, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x2a, 0x01, 0x75, 0x02, 0xa5, 0x00, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x5a, 0x01, 0x2d, 0x01, 0x5d, 0x56, 0x7a, 0x5a]
private def mv2FnOps_73_c4 : Array Opcode := #[.opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x51]), .push (.direct 2) (ByteArray.mk #[0x81, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 9, .push (.direct 1) (ByteArray.mk #[0x39]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .push (.direct 1) (ByteArray.mk #[0x4e]), .push (.direct 1) (ByteArray.mk #[0x7e]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .opSmallInt 12, .opSmallInt 6, .push (.direct 1) (ByteArray.mk #[0x36]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x54])]
private def mv2FnBytes_73_c4 : List UInt8 := [0x8a, 0x6b, 0x02, 0xa2, 0x00, 0x01, 0x51, 0x02, 0x81, 0x00, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x12, 0x59, 0x01, 0x39, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x02, 0x9c, 0x00, 0x01, 0x4e, 0x01, 0x7e, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x5c, 0x56, 0x01, 0x36, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x54]
private def mv2FnOps_73_c5 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2a]), .push (.direct 1) (ByteArray.mk #[0x5a]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .push (.direct 2) (ByteArray.mk #[0xa2, 0x00]), .push (.direct 1) (ByteArray.mk #[0x12]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0x9c, 0x00]), .opSmallInt 12, .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .push (.direct 1) (ByteArray.mk #[0x54]), .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x78]), .push (.direct 2) (ByteArray.mk #[0xa8, 0x00]), .opSmallInt 6]
private def mv2FnBytes_73_c5 : List UInt8 := [0x01, 0x2a, 0x01, 0x5a, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x02, 0x84, 0x00, 0x02, 0xa2, 0x00, 0x01, 0x12, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x78, 0x02, 0x9c, 0x00, 0x5c, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x02, 0xa8, 0x00, 0x01, 0x54, 0x02, 0x84, 0x00, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x30, 0x01, 0x78, 0x02, 0xa8, 0x00, 0x56]
private def mv2FnOps_73_c6 : Array Opcode := #[.opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x60]), .push (.direct 1) (ByteArray.mk #[0x30]), .push (.direct 1) (ByteArray.mk #[0x60]), .opSmallInt 6, .opRoll, .opSmallInt 10, .opInvoke, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x48]), .opInvoke, .opFromAltStack]
private def mv2FnBytes_73_c6 : List UInt8 := [0x7a, 0x5a, 0x8a, 0x6b, 0x01, 0x60, 0x01, 0x30, 0x01, 0x60, 0x56, 0x7a, 0x5a, 0x8a, 0x6b, 0x6d, 0x75, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x6c, 0x01, 0x48, 0x8a, 0x6c]
def mv2FnOps_73 : Array Opcode := ((mv2FnOps_73_c0 ++ (mv2FnOps_73_c1 ++ mv2FnOps_73_c2)) ++ ((mv2FnOps_73_c3 ++ mv2FnOps_73_c4) ++ (mv2FnOps_73_c5 ++ mv2FnOps_73_c6)))
set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_73 : decodeBytecode mv2FnBody_73 = some mv2FnOps_73 := by
  apply decode_of_chunks_eq mv2FnBody_73 mv2FnOps_73 [mv2FnBytes_73_c0, mv2FnBytes_73_c1, mv2FnBytes_73_c2, mv2FnBytes_73_c3, mv2FnBytes_73_c4, mv2FnBytes_73_c5, mv2FnBytes_73_c6] [mv2FnOps_73_c0, mv2FnOps_73_c1, mv2FnOps_73_c2, mv2FnOps_73_c3, mv2FnOps_73_c4, mv2FnOps_73_c5, mv2FnOps_73_c6]
  · decide
  · simp only [mv2FnOps_73, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private def mv2FnOps_74_c0 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .push (.direct 2) (ByteArray.mk #[0x00, 0x03]), .opSplit, .opToAltStack, .opToAltStack, .opToAltStack, .opToAltStack, .opSmallInt 4, .opToAltStack, .opBegin, .opFromAltStack, .opFromAltStack, .opSwap, .opToAltStack, .opBegin, .push (.direct 1) (ByteArray.mk #[0x60]), .opSplit, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opSwap, .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit, .push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke]
private def mv2FnBytes_74_c0 : List UInt8 := [0x02, 0x00, 0x03, 0x7f, 0x02, 0x00, 0x03, 0x7f, 0x02, 0x00, 0x03, 0x7f, 0x6b, 0x6b, 0x6b, 0x6b, 0x54, 0x6b, 0x65, 0x6c, 0x6c, 0x7c, 0x6b, 0x65, 0x01, 0x60, 0x7f, 0x6b, 0x01, 0x18, 0x7f, 0x01, 0x1d, 0x8a, 0x7c, 0x01, 0x18, 0x7f, 0x01, 0x1d, 0x8a, 0x7c, 0x01, 0x18, 0x7f, 0x01, 0x1d, 0x8a]
private def mv2FnOps_74_c1 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x1d]), .opInvoke, .opFromAltStack, .opSize, .opNot, .opUntil, .opDrop, .opFromAltStack, .op1Sub, .opDup, .opToAltStack, .opNot, .opUntil, .opFromAltStack, .opDrop]
private def mv2FnBytes_74_c1 : List UInt8 := [0x01, 0x1d, 0x8a, 0x6c, 0x82, 0x91, 0x66, 0x75, 0x6c, 0x8c, 0x76, 0x6b, 0x91, 0x66, 0x6c, 0x75]
def mv2FnOps_74 : Array Opcode := (mv2FnOps_74_c0 ++ mv2FnOps_74_c1)
set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_74 : decodeBytecode mv2FnBody_74 = some mv2FnOps_74 := by
  apply decode_of_chunks_eq mv2FnBody_74 mv2FnOps_74 [mv2FnBytes_74_c0, mv2FnBytes_74_c1] [mv2FnOps_74_c0, mv2FnOps_74_c1]
  · decide
  · simp only [mv2FnOps_74, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 := by dsimp at h1; omega
    rcases hc with rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

private def mv2FnOps_75_c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x21]), .opInvoke, .opDrop]
private def mv2FnBytes_75_c0 : List UInt8 := [0x76, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x01, 0x21, 0x8a, 0x75]
private def mv2FnOps_75_c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c1 : List UInt8 := [0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c2 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c2 : List UInt8 := [0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c3 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c3 : List UInt8 := [0x78, 0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c4 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c4 : List UInt8 := [0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c5 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c5 : List UInt8 := [0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c6 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c6 : List UInt8 := [0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c7 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke]
private def mv2FnBytes_75_c7 : List UInt8 := [0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x11, 0x8a]
private def mv2FnOps_75_c8 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 9, .opInvoke]
private def mv2FnBytes_75_c8 : List UInt8 := [0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x59, 0x8a]
private def mv2FnOps_75_c9 : Array Opcode := #[.opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x37]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def mv2FnBytes_75_c9 : List UInt8 := [0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x37, 0x8a, 0x01, 0x37, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
def mv2FnOps_75 : Array Opcode := (((mv2FnOps_75_c0 ++ mv2FnOps_75_c1) ++ (mv2FnOps_75_c2 ++ (mv2FnOps_75_c3 ++ mv2FnOps_75_c4))) ++ ((mv2FnOps_75_c5 ++ mv2FnOps_75_c6) ++ (mv2FnOps_75_c7 ++ (mv2FnOps_75_c8 ++ mv2FnOps_75_c9))))
set_option maxRecDepth 80000 in
theorem decode_mv2FnBody_75 : decodeBytecode mv2FnBody_75 = some mv2FnOps_75 := by
  apply decode_of_chunks_eq mv2FnBody_75 mv2FnOps_75 [mv2FnBytes_75_c0, mv2FnBytes_75_c1, mv2FnBytes_75_c2, mv2FnBytes_75_c3, mv2FnBytes_75_c4, mv2FnBytes_75_c5, mv2FnBytes_75_c6, mv2FnBytes_75_c7, mv2FnBytes_75_c8, mv2FnBytes_75_c9] [mv2FnOps_75_c0, mv2FnOps_75_c1, mv2FnOps_75_c2, mv2FnOps_75_c3, mv2FnOps_75_c4, mv2FnOps_75_c5, mv2FnOps_75_c6, mv2FnOps_75_c7, mv2FnOps_75_c8, mv2FnOps_75_c9]
  · decide
  · simp only [mv2FnOps_75, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
  · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)

def mv2FnOps_77 : Array Opcode := #[.opSmallInt 3, .opRoll, .op1Sub, .opSmallInt 4, .opRoll, .opBegin, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 4, .opPick, .opSmallInt 3, .opRoll, .opSmallInt 11, .opInvoke, .opSmallInt 5, .opRoll, .opAdd, .opSwap, .op1Sub, .opDup, .opNot, .opRot, .opSwap, .opUntil, .opNip, .opToAltStack, .op2Drop, .opDrop, .opFromAltStack, .opSmallInt 9, .opInvoke]
set_option maxRecDepth 20000 in
theorem decode_mv2FnBody_77 : decodeBytecode mv2FnBody_77 = some mv2FnOps_77 :=
  decode_of_list_eq mv2FnBody_77 mv2FnOps_77 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))

/-! ## Section 3: Closed 50-Function `OP_INVOKE` Remapping Bisimulation Table -/

def mv2BisimIdMap : List (ByteArray × ByteArray) := [
  (ByteArray.mk #[0x07], ByteArray.mk #[0x0e]),
  (ByteArray.mk #[0x16], ByteArray.mk #[0x0f]),
  (ByteArray.mk #[0x1c], ByteArray.mk #[0x15]),
  (ByteArray.mk #[0x21], ByteArray.mk #[0x17]),
  (ByteArray.mk #[0x42], ByteArray.mk #[0x22]),
  (ByteArray.mk #[0x4a], ByteArray.mk #[0x2c]),
  (ByteArray.mk #[0x11], ByteArray.mk #[0x3b]),
  (ByteArray.mk #[0x01], ByteArray.mk #[0x02]),
  (ByteArray.mk #[0x02], ByteArray.mk #[0x03]),
  (ByteArray.mk #[0x08], ByteArray.mk #[0x05]),
  (ByteArray.mk #[0x05], ByteArray.mk #[0x07]),
  (ByteArray.mk #[0x04], ByteArray.mk #[0x09]),
  (ByteArray.mk #[0x09], ByteArray.mk #[0x0a]),
  (ByteArray.mk #[0x13], ByteArray.mk #[0x0b]),
  (ByteArray.mk #[0x0a], ByteArray.mk #[0x0c]),
  (ByteArray.mk #[0x06], ByteArray.mk #[0x11]),
  (ByteArray.mk #[0x1f], ByteArray.mk #[0x12]),
  (ByteArray.mk #[0x29], ByteArray.mk #[0x13]),
  (ByteArray.mk #[0x26], ByteArray.mk #[0x18]),
  (ByteArray.mk #[0x27], ByteArray.mk #[0x19]),
  (ByteArray.mk #[0x31], ByteArray.mk #[0x1d]),
  (ByteArray.mk #[0x59], ByteArray.mk #[0x37]),
  (ByteArray.mk #[0x20], ByteArray.mk #[0x3f]),
  (ByteArray.mk #[0x28], ByteArray.mk #[0x42]),
  (ByteArray.mk #[0x62], ByteArray.mk #[0x45]),
  (ByteArray.mk #[0x63], ByteArray.mk #[0x46]),
  (ByteArray.mk #[0x64], ByteArray.mk #[0x47]),
  (ByteArray.mk #[0x69], ByteArray.mk #[0x4c]),
  (ByteArray.mk #[0x36], ByteArray.mk #[0x1e]),
  (ByteArray.mk #[0x5c], ByteArray.mk #[0x3a]),
  (ByteArray.mk #[0x60], ByteArray.mk #[0x43]),
  (ByteArray.mk #[0x10], ByteArray.empty),
  (ByteArray.empty, ByteArray.mk #[0x01]),
  (ByteArray.mk #[0x0c], ByteArray.mk #[0x04]),
  (ByteArray.mk #[0x18], ByteArray.mk #[0x06]),
  (ByteArray.mk #[0x1e], ByteArray.mk #[0x0d]),
  (ByteArray.mk #[0x45], ByteArray.mk #[0x14]),
  (ByteArray.mk #[0x2f], ByteArray.mk #[0x1a]),
  (ByteArray.mk #[0x41], ByteArray.mk #[0x21]),
  (ByteArray.mk #[0x6b], ByteArray.mk #[0x24]),
  (ByteArray.mk #[0x35], ByteArray.mk #[0x27]),
  (ByteArray.mk #[0x4c], ByteArray.mk #[0x2d]),
  (ByteArray.mk #[0x53], ByteArray.mk #[0x30]),
  (ByteArray.mk #[0x5f], ByteArray.mk #[0x41]),
  (ByteArray.mk #[0x61], ByteArray.mk #[0x44]),
  (ByteArray.mk #[0x65], ByteArray.mk #[0x48]),
  (ByteArray.mk #[0x66], ByteArray.mk #[0x49]),
  (ByteArray.mk #[0x67], ByteArray.mk #[0x4a]),
  (ByteArray.mk #[0x68], ByteArray.mk #[0x4b]),
  (ByteArray.mk #[0x0d], ByteArray.mk #[0x4d]),
]

inductive Mv2BisimRel : Array Opcode → Array Opcode → Prop where
  | p_14 : Mv2BisimRel v2FnOps_7 v2FnOps_7
  | p_15 : Mv2BisimRel fnOps_17 fnOps_17
  | p_21 : Mv2BisimRel v2FnOps_28 v2FnOps_28
  | p_23 : Mv2BisimRel fnOps_23 fnOps_23
  | p_34 : Mv2BisimRel fnOps_44 fnOps_44
  | p_44 : Mv2BisimRel v2FnOps_74 v2FnOps_74
  | p_59 : Mv2BisimRel fnOps_15 fnOps_15
  | p_2 : Mv2BisimRel fnOps_2 fnOps_2
  | p_3 : Mv2BisimRel v2FnOps_2 v2FnOps_2
  | p_5 : Mv2BisimRel fnOps_5 fnOps_5
  | p_7 : Mv2BisimRel v2FnOps_5 v2FnOps_5
  | p_9 : Mv2BisimRel v2FnOps_4 v2FnOps_4
  | p_10 : Mv2BisimRel v2FnOps_9 v2FnOps_9
  | p_11 : Mv2BisimRel fnOps_14 fnOps_14
  | p_12 : Mv2BisimRel v2FnOps_10 v2FnOps_10
  | p_17 : Mv2BisimRel fnOps_8 fnOps_8
  | p_18 : Mv2BisimRel fnOps_29 fnOps_29
  | p_19 : Mv2BisimRel fnOps_30 fnOps_30
  | p_24 : Mv2BisimRel fnOps_27 fnOps_27
  | p_25 : Mv2BisimRel v2FnOps_39 v2FnOps_39
  | p_29 : Mv2BisimRel v2FnOps_49 v2FnOps_49
  | p_55 : Mv2BisimRel v2FnOps_89 v2FnOps_89
  | p_63 : Mv2BisimRel v2FnOps_32 v2FnOps_32
  | p_66 : Mv2BisimRel fnOps_28 fnOps_28
  | p_69 : Mv2BisimRel fnOps_73 fnOps_73
  | p_70 : Mv2BisimRel v2FnOps_99 v2FnOps_99
  | p_71 : Mv2BisimRel fnOps_75 fnOps_75
  | p_76 : Mv2BisimRel v2FnOps_105 v2FnOps_105
  | p_30 : Mv2BisimRel v2FnOps_54 mv2FnOps_30
  | p_58 : Mv2BisimRel v2FnOps_92 mv2FnOps_58
  | p_67 : Mv2BisimRel v2FnOps_96 mv2FnOps_67
  | p_0 : Mv2BisimRel v2FnOps_16 mv2FnOps_0
  | p_1 : Mv2BisimRel fnOps_0 mv2FnOps_1
  | p_4 : Mv2BisimRel v2FnOps_12 mv2FnOps_4
  | p_6 : Mv2BisimRel v2FnOps_24 mv2FnOps_6
  | p_13 : Mv2BisimRel fnOps_22 mv2FnOps_13
  | p_20 : Mv2BisimRel v2FnOps_69 mv2FnOps_20
  | p_26 : Mv2BisimRel v2FnOps_47 mv2FnOps_26
  | p_33 : Mv2BisimRel v2FnOps_65 mv2FnOps_33
  | p_36 : Mv2BisimRel fnOps_81 mv2FnOps_36
  | p_39 : Mv2BisimRel v2FnOps_53 mv2FnOps_39
  | p_45 : Mv2BisimRel v2FnOps_76 mv2FnOps_45
  | p_48 : Mv2BisimRel v2FnOps_83 mv2FnOps_48
  | p_65 : Mv2BisimRel v2FnOps_95 mv2FnOps_65
  | p_68 : Mv2BisimRel v2FnOps_97 mv2FnOps_68
  | p_72 : Mv2BisimRel v2FnOps_101 mv2FnOps_72
  | p_73 : Mv2BisimRel v2FnOps_102 mv2FnOps_73
  | p_74 : Mv2BisimRel v2FnOps_103 mv2FnOps_74
  | p_75 : Mv2BisimRel v2FnOps_104 mv2FnOps_75
  | p_77 : Mv2BisimRel v2FnOps_13 mv2FnOps_77

private def v2Fn104_chk_c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opDrop]
private def v2Fn104_chk_b0 : List UInt8 := [0x76, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x75]
private def v2Fn104_chk_c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b1 : List UInt8 := [0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79, 0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c2 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b2 : List UInt8 := [0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c3 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b3 : List UInt8 := [0x78, 0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c4 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b4 : List UInt8 := [0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c5 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b5 : List UInt8 := [0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c6 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b6 : List UInt8 := [0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c7 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke]
private def v2Fn104_chk_b7 : List UInt8 := [0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a]
private def v2Fn104_chk_c8 : Array Opcode := #[.opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 4, .opInvoke]
private def v2Fn104_chk_b8 : List UInt8 := [0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x54, 0x8a]
private def v2Fn104_chk_c9 : Array Opcode := #[.opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def v2Fn104_chk_b9 : List UInt8 := [0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x59, 0x8a, 0x01, 0x59, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
private def v2Fn104_chk : Array Opcode := (((v2Fn104_chk_c0 ++ v2Fn104_chk_c1) ++ (v2Fn104_chk_c2 ++ (v2Fn104_chk_c3 ++ v2Fn104_chk_c4))) ++ ((v2Fn104_chk_c5 ++ v2Fn104_chk_c6) ++ (v2Fn104_chk_c7 ++ (v2Fn104_chk_c8 ++ v2Fn104_chk_c9))))
set_option maxRecDepth 80000 in
private theorem v2FnOps_104_eq_chk : v2FnOps_104 = v2Fn104_chk := by
  have hdec : decodeBytecode v2FnBody_104 = some v2Fn104_chk := by
    apply decode_of_chunks_eq v2FnBody_104 v2Fn104_chk [v2Fn104_chk_b0, v2Fn104_chk_b1, v2Fn104_chk_b2, v2Fn104_chk_b3, v2Fn104_chk_b4, v2Fn104_chk_b5, v2Fn104_chk_b6, v2Fn104_chk_b7, v2Fn104_chk_b8, v2Fn104_chk_b9] [v2Fn104_chk_c0, v2Fn104_chk_c1, v2Fn104_chk_c2, v2Fn104_chk_c3, v2Fn104_chk_c4, v2Fn104_chk_c5, v2Fn104_chk_c6, v2Fn104_chk_c7, v2Fn104_chk_c8, v2Fn104_chk_c9]
    · decide
    · simp only [v2Fn104_chk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact CashVM.WhirD13Cert.array_all_of_list_all (by decide)
  exact Option.some.inj (decode_v2FnBody_104.symm.trans hdec)

set_option maxRecDepth 80000 in
private theorem mv2Bisim_p75 : OpsRemapInv mv2BisimIdMap v2FnOps_104 mv2FnOps_75 := by
  rw [v2FnOps_104_eq_chk]
  apply opsRemapInv_mono (m1 := [(ByteArray.mk #[0x41], ByteArray.mk #[0x21]), (ByteArray.mk #[0x06], ByteArray.mk #[0x11]), (ByteArray.mk #[0x04], ByteArray.mk #[0x09]), (ByteArray.mk #[0x59], ByteArray.mk #[0x37])]) (by decide)
  apply opsRemapInv_of_chunks _ v2Fn104_chk mv2FnOps_75 [v2Fn104_chk_c0, v2Fn104_chk_c1, v2Fn104_chk_c2, v2Fn104_chk_c3, v2Fn104_chk_c4, v2Fn104_chk_c5, v2Fn104_chk_c6, v2Fn104_chk_c7, v2Fn104_chk_c8, v2Fn104_chk_c9] [mv2FnOps_75_c0, mv2FnOps_75_c1, mv2FnOps_75_c2, mv2FnOps_75_c3, mv2FnOps_75_c4, mv2FnOps_75_c5, mv2FnOps_75_c6, mv2FnOps_75_c7, mv2FnOps_75_c8, mv2FnOps_75_c9]
  · simp only [v2Fn104_chk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · simp only [mv2FnOps_75, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · rfl
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i h1 h2
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
private theorem mv2BisimRel_remap : ∀ o1 o2, Mv2BisimRel o1 o2 → OpsRemapInv mv2BisimIdMap o1 o2 := by
  intro o1 o2 h
  cases h with
  | p_14 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_7 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_15 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_17 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_21 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_28 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_23 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_23 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_34 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_44 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_44 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_74 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_59 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_15 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_2 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_2 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_3 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_2 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_5 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_5 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_7 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_5 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_9 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_4 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_10 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_9 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_11 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_14 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_12 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_10 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_17 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_8 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_18 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_29 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_19 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_30 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_24 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_27 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_25 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_39 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_29 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_49 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_55 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_89 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_63 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_32 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_66 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_28 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_69 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_73 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_70 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_99 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_71 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap fnOps_75 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_76 => exact opsRemapInv_of_safe_noInvoke mv2BisimIdMap v2FnOps_105 (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
  | p_30 => exact checkOpsRemapList_sound (by decide)
  | p_58 => exact checkOpsRemapList_sound (by decide)
  | p_67 => exact checkOpsRemapList_sound (by decide)
  | p_0 => exact checkOpsRemapList_sound (by decide)
  | p_1 => exact checkOpsRemapList_sound (by decide)
  | p_4 => exact checkOpsRemapList_sound (by decide)
  | p_6 => exact checkOpsRemapList_sound (by decide)
  | p_13 => exact checkOpsRemapList_sound (by decide)
  | p_20 => exact checkOpsRemapList_sound (by decide)
  | p_26 => exact checkOpsRemapList_sound (by decide)
  | p_33 => exact checkOpsRemapList_sound (by decide)
  | p_36 => exact checkOpsRemapList_sound (by decide)
  | p_39 => exact checkOpsRemapList_sound (by decide)
  | p_45 => exact checkOpsRemapList_sound (by decide)
  | p_48 => exact checkOpsRemapList_sound (by decide)
  | p_65 => exact checkOpsRemapList_sound (by decide)
  | p_68 => exact checkOpsRemapList_sound (by decide)
  | p_72 => exact checkOpsRemapList_sound (by decide)
  | p_73 => exact checkOpsRemapList_sound (by decide)
  | p_74 => exact checkOpsRemapList_sound (by decide)
  | p_75 => exact mv2Bisim_p75
  | p_77 => exact checkOpsRemapList_sound (by decide)

private theorem mv2BisimMap_ok {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV2Table fn) :
    ∀ id1 id2, (id1, id2) ∈ mv2BisimIdMap →
      ∃ b1 b2 o1 o2,
        fnLookup whirD13v2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        Mv2BisimRel o1 o2 := by
  intro id1 id2 hmem
  simp only [mv2BisimIdMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v2FnBody_7, mv2FnBody_14, v2FnOps_7, v2FnOps_7, rfl, decode_v2FnBody_7, mv2FnLookup_of_hasTable htbl mv2FnLookup_14, decode_mv2FnBody_14, .p_14⟩
  · exact ⟨v2FnBody_22, mv2FnBody_15, fnOps_17, fnOps_17, rfl, decode_v2FnBody_22, mv2FnLookup_of_hasTable htbl mv2FnLookup_15, decode_mv2FnBody_15, .p_15⟩
  · exact ⟨v2FnBody_28, mv2FnBody_21, v2FnOps_28, v2FnOps_28, rfl, decode_v2FnBody_28, mv2FnLookup_of_hasTable htbl mv2FnLookup_21, decode_mv2FnBody_21, .p_21⟩
  · exact ⟨v2FnBody_33, mv2FnBody_23, fnOps_23, fnOps_23, rfl, decode_v2FnBody_33, mv2FnLookup_of_hasTable htbl mv2FnLookup_23, decode_mv2FnBody_23, .p_23⟩
  · exact ⟨v2FnBody_66, mv2FnBody_34, fnOps_44, fnOps_44, rfl, decode_v2FnBody_66, mv2FnLookup_of_hasTable htbl mv2FnLookup_34, decode_mv2FnBody_34, .p_34⟩
  · exact ⟨v2FnBody_74, mv2FnBody_44, v2FnOps_74, v2FnOps_74, rfl, decode_v2FnBody_74, mv2FnLookup_of_hasTable htbl mv2FnLookup_44, decode_mv2FnBody_44, .p_44⟩
  · exact ⟨v2FnBody_17, mv2FnBody_59, fnOps_15, fnOps_15, rfl, decode_v2FnBody_17, mv2FnLookup_of_hasTable htbl mv2FnLookup_59, decode_mv2FnBody_59, .p_59⟩
  · exact ⟨v2FnBody_1, mv2FnBody_2, fnOps_2, fnOps_2, rfl, decode_v2FnBody_1, mv2FnLookup_of_hasTable htbl mv2FnLookup_2, decode_mv2FnBody_2, .p_2⟩
  · exact ⟨v2FnBody_2, mv2FnBody_3, v2FnOps_2, v2FnOps_2, rfl, decode_v2FnBody_2, mv2FnLookup_of_hasTable htbl mv2FnLookup_3, decode_mv2FnBody_3, .p_3⟩
  · exact ⟨v2FnBody_8, mv2FnBody_5, fnOps_5, fnOps_5, rfl, decode_v2FnBody_8, mv2FnLookup_of_hasTable htbl mv2FnLookup_5, decode_mv2FnBody_5, .p_5⟩
  · exact ⟨v2FnBody_5, mv2FnBody_7, v2FnOps_5, v2FnOps_5, rfl, decode_v2FnBody_5, mv2FnLookup_of_hasTable htbl mv2FnLookup_7, decode_mv2FnBody_7, .p_7⟩
  · exact ⟨v2FnBody_4, mv2FnBody_9, v2FnOps_4, v2FnOps_4, rfl, decode_v2FnBody_4, mv2FnLookup_of_hasTable htbl mv2FnLookup_9, decode_mv2FnBody_9, .p_9⟩
  · exact ⟨v2FnBody_9, mv2FnBody_10, v2FnOps_9, v2FnOps_9, rfl, decode_v2FnBody_9, mv2FnLookup_of_hasTable htbl mv2FnLookup_10, decode_mv2FnBody_10, .p_10⟩
  · exact ⟨v2FnBody_19, mv2FnBody_11, fnOps_14, fnOps_14, rfl, decode_v2FnBody_19, mv2FnLookup_of_hasTable htbl mv2FnLookup_11, decode_mv2FnBody_11, .p_11⟩
  · exact ⟨v2FnBody_10, mv2FnBody_12, v2FnOps_10, v2FnOps_10, rfl, decode_v2FnBody_10, mv2FnLookup_of_hasTable htbl mv2FnLookup_12, decode_mv2FnBody_12, .p_12⟩
  · exact ⟨v2FnBody_6, mv2FnBody_17, fnOps_8, fnOps_8, rfl, decode_v2FnBody_6, mv2FnLookup_of_hasTable htbl mv2FnLookup_17, decode_mv2FnBody_17, .p_17⟩
  · exact ⟨v2FnBody_31, mv2FnBody_18, fnOps_29, fnOps_29, rfl, decode_v2FnBody_31, mv2FnLookup_of_hasTable htbl mv2FnLookup_18, decode_mv2FnBody_18, .p_18⟩
  · exact ⟨v2FnBody_41, mv2FnBody_19, fnOps_30, fnOps_30, rfl, decode_v2FnBody_41, mv2FnLookup_of_hasTable htbl mv2FnLookup_19, decode_mv2FnBody_19, .p_19⟩
  · exact ⟨v2FnBody_38, mv2FnBody_24, fnOps_27, fnOps_27, rfl, decode_v2FnBody_38, mv2FnLookup_of_hasTable htbl mv2FnLookup_24, decode_mv2FnBody_24, .p_24⟩
  · exact ⟨v2FnBody_39, mv2FnBody_25, v2FnOps_39, v2FnOps_39, rfl, decode_v2FnBody_39, mv2FnLookup_of_hasTable htbl mv2FnLookup_25, decode_mv2FnBody_25, .p_25⟩
  · exact ⟨v2FnBody_49, mv2FnBody_29, v2FnOps_49, v2FnOps_49, rfl, decode_v2FnBody_49, mv2FnLookup_of_hasTable htbl mv2FnLookup_29, decode_mv2FnBody_29, .p_29⟩
  · exact ⟨v2FnBody_89, mv2FnBody_55, v2FnOps_89, v2FnOps_89, rfl, decode_v2FnBody_89, mv2FnLookup_of_hasTable htbl mv2FnLookup_55, decode_mv2FnBody_55, .p_55⟩
  · exact ⟨v2FnBody_32, mv2FnBody_63, v2FnOps_32, v2FnOps_32, rfl, decode_v2FnBody_32, mv2FnLookup_of_hasTable htbl mv2FnLookup_63, decode_mv2FnBody_63, .p_63⟩
  · exact ⟨v2FnBody_40, mv2FnBody_66, fnOps_28, fnOps_28, rfl, decode_v2FnBody_40, mv2FnLookup_of_hasTable htbl mv2FnLookup_66, decode_mv2FnBody_66, .p_66⟩
  · exact ⟨v2FnBody_98, mv2FnBody_69, fnOps_73, fnOps_73, rfl, decode_v2FnBody_98, mv2FnLookup_of_hasTable htbl mv2FnLookup_69, decode_mv2FnBody_69, .p_69⟩
  · exact ⟨v2FnBody_99, mv2FnBody_70, v2FnOps_99, v2FnOps_99, rfl, decode_v2FnBody_99, mv2FnLookup_of_hasTable htbl mv2FnLookup_70, decode_mv2FnBody_70, .p_70⟩
  · exact ⟨v2FnBody_100, mv2FnBody_71, fnOps_75, fnOps_75, rfl, decode_v2FnBody_100, mv2FnLookup_of_hasTable htbl mv2FnLookup_71, decode_mv2FnBody_71, .p_71⟩
  · exact ⟨v2FnBody_105, mv2FnBody_76, v2FnOps_105, v2FnOps_105, rfl, decode_v2FnBody_105, mv2FnLookup_of_hasTable htbl mv2FnLookup_76, decode_mv2FnBody_76, .p_76⟩
  · exact ⟨v2FnBody_54, mv2FnBody_30, v2FnOps_54, mv2FnOps_30, rfl, decode_v2FnBody_54, mv2FnLookup_of_hasTable htbl mv2FnLookup_30, decode_mv2FnBody_30, .p_30⟩
  · exact ⟨v2FnBody_92, mv2FnBody_58, v2FnOps_92, mv2FnOps_58, rfl, decode_v2FnBody_92, mv2FnLookup_of_hasTable htbl mv2FnLookup_58, decode_mv2FnBody_58, .p_58⟩
  · exact ⟨v2FnBody_96, mv2FnBody_67, v2FnOps_96, mv2FnOps_67, rfl, decode_v2FnBody_96, mv2FnLookup_of_hasTable htbl mv2FnLookup_67, decode_mv2FnBody_67, .p_67⟩
  · exact ⟨v2FnBody_16, mv2FnBody_0, v2FnOps_16, mv2FnOps_0, rfl, decode_v2FnBody_16, mv2FnLookup_of_hasTable htbl mv2FnLookup_0, decode_mv2FnBody_0, .p_0⟩
  · exact ⟨v2FnBody_0, mv2FnBody_1, fnOps_0, mv2FnOps_1, rfl, decode_v2FnBody_0, mv2FnLookup_of_hasTable htbl mv2FnLookup_1, decode_mv2FnBody_1, .p_1⟩
  · exact ⟨v2FnBody_12, mv2FnBody_4, v2FnOps_12, mv2FnOps_4, rfl, decode_v2FnBody_12, mv2FnLookup_of_hasTable htbl mv2FnLookup_4, decode_mv2FnBody_4, .p_4⟩
  · exact ⟨v2FnBody_24, mv2FnBody_6, v2FnOps_24, mv2FnOps_6, rfl, decode_v2FnBody_24, mv2FnLookup_of_hasTable htbl mv2FnLookup_6, decode_mv2FnBody_6, .p_6⟩
  · exact ⟨v2FnBody_30, mv2FnBody_13, fnOps_22, mv2FnOps_13, rfl, decode_v2FnBody_30, mv2FnLookup_of_hasTable htbl mv2FnLookup_13, decode_mv2FnBody_13, .p_13⟩
  · exact ⟨v2FnBody_69, mv2FnBody_20, v2FnOps_69, mv2FnOps_20, rfl, decode_v2FnBody_69, mv2FnLookup_of_hasTable htbl mv2FnLookup_20, decode_mv2FnBody_20, .p_20⟩
  · exact ⟨v2FnBody_47, mv2FnBody_26, v2FnOps_47, mv2FnOps_26, rfl, decode_v2FnBody_47, mv2FnLookup_of_hasTable htbl mv2FnLookup_26, decode_mv2FnBody_26, .p_26⟩
  · exact ⟨v2FnBody_65, mv2FnBody_33, v2FnOps_65, mv2FnOps_33, rfl, decode_v2FnBody_65, mv2FnLookup_of_hasTable htbl mv2FnLookup_33, decode_mv2FnBody_33, .p_33⟩
  · exact ⟨v2FnBody_107, mv2FnBody_36, fnOps_81, mv2FnOps_36, rfl, decode_v2FnBody_107, mv2FnLookup_of_hasTable htbl mv2FnLookup_36, decode_mv2FnBody_36, .p_36⟩
  · exact ⟨v2FnBody_53, mv2FnBody_39, v2FnOps_53, mv2FnOps_39, rfl, decode_v2FnBody_53, mv2FnLookup_of_hasTable htbl mv2FnLookup_39, decode_mv2FnBody_39, .p_39⟩
  · exact ⟨v2FnBody_76, mv2FnBody_45, v2FnOps_76, mv2FnOps_45, rfl, decode_v2FnBody_76, mv2FnLookup_of_hasTable htbl mv2FnLookup_45, decode_mv2FnBody_45, .p_45⟩
  · exact ⟨v2FnBody_83, mv2FnBody_48, v2FnOps_83, mv2FnOps_48, rfl, decode_v2FnBody_83, mv2FnLookup_of_hasTable htbl mv2FnLookup_48, decode_mv2FnBody_48, .p_48⟩
  · exact ⟨v2FnBody_95, mv2FnBody_65, v2FnOps_95, mv2FnOps_65, rfl, decode_v2FnBody_95, mv2FnLookup_of_hasTable htbl mv2FnLookup_65, decode_mv2FnBody_65, .p_65⟩
  · exact ⟨v2FnBody_97, mv2FnBody_68, v2FnOps_97, mv2FnOps_68, rfl, decode_v2FnBody_97, mv2FnLookup_of_hasTable htbl mv2FnLookup_68, decode_mv2FnBody_68, .p_68⟩
  · exact ⟨v2FnBody_101, mv2FnBody_72, v2FnOps_101, mv2FnOps_72, rfl, decode_v2FnBody_101, mv2FnLookup_of_hasTable htbl mv2FnLookup_72, decode_mv2FnBody_72, .p_72⟩
  · exact ⟨v2FnBody_102, mv2FnBody_73, v2FnOps_102, mv2FnOps_73, rfl, decode_v2FnBody_102, mv2FnLookup_of_hasTable htbl mv2FnLookup_73, decode_mv2FnBody_73, .p_73⟩
  · exact ⟨v2FnBody_103, mv2FnBody_74, v2FnOps_103, mv2FnOps_74, rfl, decode_v2FnBody_103, mv2FnLookup_of_hasTable htbl mv2FnLookup_74, decode_mv2FnBody_74, .p_74⟩
  · exact ⟨v2FnBody_104, mv2FnBody_75, v2FnOps_104, mv2FnOps_75, rfl, decode_v2FnBody_104, mv2FnLookup_of_hasTable htbl mv2FnLookup_75, decode_mv2FnBody_75, .p_75⟩
  · exact ⟨v2FnBody_13, mv2FnBody_77, v2FnOps_13, mv2FnOps_77, rfl, decode_v2FnBody_13, mv2FnLookup_of_hasTable htbl mv2FnLookup_77, decode_mv2FnBody_77, .p_77⟩

theorem transport_mv2_bisim {v2Ops mv2Ops : Array Opcode}
    (hRel : Mv2BisimRel v2Ops mv2Ops)
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    {sin altIn sout altOut : List ByteArray} {cost : Nat}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV2Table fn)
    (hV2 : ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := v2Ops, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := whirD13v2_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2Ops, ip := v2Ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := whirD13v2_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := mv2Ops, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2Ops, ip := mv2Ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro cs ctrl hact
  exact bisim_runsTo Mv2BisimRel mv2BisimIdMap whirD13v2_fnTable fn mv2BisimRel_remap
    (mv2BisimMap_ok htbl) hRel tx idx cfg hcfg cs ctrl hact sin altIn sout altOut cost (hV2 cs _ rfl)

/-! ## Section 4: 19 Certified Closed-Bisimulation `OP_DEFINE` Functions -/

theorem cert_mv2_fn0_GET_EF :
    FnSpec mv2FnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_0 hcfg htbl
    (cert_v2_fn16_GET_EF tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn1_MULE :
    FnSpec mv2FnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a b).c2 ::
               encodeScriptNum (EF3.mul a b).c1 ::
               encodeScriptNum (EF3.mul a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_1 hcfg htbl
    (cert_v2_fn0_MULE tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn4_UNPF_FAST :
    FnSpec mv2FnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 22 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_4 hcfg htbl
    (cert_v2_fn12_UNPF_FAST tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn6_ONE_M :
    FnSpec mv2FnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sub EF3.one a).c2 ::
               encodeScriptNum (EF3.sub EF3.one a).c1 ::
               encodeScriptNum (EF3.sub EF3.one a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_6 hcfg htbl
    (cert_v2_fn24_ONE_M tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn13_SQE :
    FnSpec mv2FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 39 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sq a).c2 ::
               encodeScriptNum (EF3.sq a).c1 ::
               encodeScriptNum (EF3.sq a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_13 hcfg htbl
    (cert_v2_fn30_SQE tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn20_COLW_STEP :
    FnSpec mv2FnOps_20 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 150 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (acc g z : EF3) (rest : List ByteArray),
        acc.canonical ∧ g.canonical ∧ z.canonical ∧
        let fac := EF3.addBase (EF3.mul z (EF3.sub g EF3.one)) 1
        let acc' := EF3.mul fac acc
        sin = encodeScriptNum z.c2 :: encodeScriptNum z.c1 :: encodeScriptNum z.c0 ::
              encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest ∧
        sout = encodeScriptNum g.c2 :: encodeScriptNum g.c1 :: encodeScriptNum g.c0 ::
               encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_20 hcfg htbl
    (cert_v2_fn69_COLW_STEP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn26_PACK17_HORNER_PART :
    FnSpec mv2FnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 9 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (c1 c2 : Int) (rest : List ByteArray),
        FitsNum c1 ∧ FitsNum c2 ∧ FitsNum (c2 * B136) ∧
        FitsNum (c1 + c2 * B136) ∧ FitsNum ((c1 + c2 * B136) * B136) ∧
        sin = encodeScriptNum c2 :: encodeScriptNum c1 :: rest ∧
        sout = encodeScriptNum ((c1 + c2 * B136) * B136) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_26 hcfg htbl
    (cert_v2_fn47_PACK17_HORNER_PART tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn33_MUL_MOD_P_5X :
    FnSpec mv2FnOps_33 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y : Int) (rest : List ByteArray),
        FpCanon x ∧ FpCanon y ∧
        let x1 := (x * y) % P
        let x2 := (x1 * y) % P
        let x3 := (x2 * y) % P
        let x4 := (x3 * y) % P
        let x5 := (x4 * y) % P
        sin = encodeScriptNum y :: encodeScriptNum x :: rest ∧
        sout = encodeScriptNum y :: encodeScriptNum x5 :: encodeScriptNum x4 ::
               encodeScriptNum x3 :: encodeScriptNum x2 :: encodeScriptNum x1 :: encodeScriptNum x :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_33 hcfg htbl
    (cert_v2_fn65_MUL_MOD_P_5X tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn36_EQ_STEP :
    FnSpec mv2FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 98 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.eqFactor a b).c2 ::
               encodeScriptNum (EF3.eqFactor a b).c1 ::
               encodeScriptNum (EF3.eqFactor a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_36 hcfg htbl
    (cert_v2_fn107_EQ_STEP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn39_EQ_FOLD_LOOP :
    FnSpec mv2FnOps_39 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (p0 : ByteArray × ByteArray) (ps : List (ByteArray × ByteArray)) (rest : List ByteArray),
        ps ≠ [] ∧ 24 * (ps.length + 1) ≤ 10000 ∧
        p0.1.size = 24 ∧ p0.2.size = 24 ∧
        (decodeEF3_24 p0.1).canonical ∧ (decodeEF3_24 p0.2).canonical ∧
        (∀ p ∈ ps, p.1.size = 24 ∧ p.2.size = 24 ∧ (decodeEF3_24 p.1).canonical ∧ (decodeEF3_24 p.2).canonical) ∧
        let res := eqFoldSpec (EF3.eqFactor (decodeEF3_24 p0.1) (decodeEF3_24 p0.2)) ps
        cost = 163 + 212 * ps.length ∧
        sin = concatBytes (p0.2 :: ps.map Prod.snd) :: concatBytes (p0.1 :: ps.map Prod.fst) :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_39 hcfg htbl
    (cert_v2_fn53_EQ_FOLD_LOOP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn45_SC_DEG2_WRAP :
    FnSpec mv2FnOps_45 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (thresh : Int) (ws : List ScDeg2RoundWitness) (st tailMsg : ByteArray)
        (claim : EF3) (rest : List ByteArray),
        1 ≤ ws.length ∧ ws.length ≤ 64 ∧ FitsNum thresh ∧
        st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := scDeg2Run thresh ws st claim ByteArray.empty
        ok ∧ cost = 24 + runCost ∧
        sin = encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum thresh ::
              encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (scDeg2Stream thresh ws ++ tailMsg) :: rest ∧
        sout = tailMsg :: chals' ::
               encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_45 hcfg htbl
    (cert_v2_fn76_SC_DEG2_WRAP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn48_SPLIT_PAIR_EQ_STEP :
    FnSpec mv2FnOps_48 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 157 ∧ fnOut = fn ∧
      ∃ (bs1 bs2 : ByteArray) (rest : List ByteArray),
        24 ≤ bs1.size ∧ 24 ≤ bs2.size ∧
        let a := decodeEF3_24 (bs2.extract 0 24)
        let b := decodeEF3_24 (bs1.extract 0 24)
        a.canonical ∧ b.canonical ∧
        sin = bs1 :: bs2 :: rest ∧
        sout = encodeScriptNum (EF3.eqFactor a b).c2 ::
               encodeScriptNum (EF3.eqFactor a b).c1 ::
               encodeScriptNum (EF3.eqFactor a b).c0 :: rest ∧
        altOut = bs2.extract 24 bs2.size :: bs1.extract 24 bs1.size :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_48 hcfg htbl
    (cert_v2_fn83_SPLIT_PAIR_EQ_STEP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, rfl, hbody⟩)

theorem cert_mv2_fn65_SC_DEG2 :
    FnSpec mv2FnOps_65 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (thresh : Int) (ws : List ScDeg2RoundWitness) (st tailMsg : ByteArray)
        (claim : EF3) (rest : List ByteArray),
        1 ≤ ws.length ∧ ws.length ≤ 64 ∧ FitsNum thresh ∧
        st.size ≤ 64 ∧ claim.canonical ∧
        let (ok, (st', claim', chals'), runCost) := scDeg2Run thresh ws st claim ByteArray.empty
        ok ∧ cost = 10 + runCost ∧
        sin = encodeScriptNum claim.c2 :: encodeScriptNum claim.c1 :: encodeScriptNum claim.c0 ::
              st :: (scDeg2Stream thresh ws ++ tailMsg) ::
              encodeScriptNum (Int.ofNat ws.length) :: encodeScriptNum thresh :: rest ∧
        sout = chals' :: encodeScriptNum claim'.c2 :: encodeScriptNum claim'.c1 :: encodeScriptNum claim'.c0 ::
               st' :: tailMsg :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_65 hcfg htbl
    (cert_v2_fn95_SC_DEG2 tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn68_MK_POW :
    FnSpec mv2FnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (step : Int) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 64 ∧ FpCanon step ∧
        cost = 5 + 245 * n ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest ∧
        sout = mkPowTablesSpec n step ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_68 hcfg htbl
    (cert_v2_fn97_MK_POW tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn72_T0_FOLD4 :
    FnSpec mv2FnOps_72 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 890 ∧ fnOut = fn ∧
      ∃ (a2 a3 a4 a5 : EF3) (ybi2 ybi3 ybi4 ybi5 : Int) (ws : List Int) (rest : List ByteArray),
        a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        FpCanon ybi2 ∧ FpCanon ybi3 ∧ FpCanon ybi4 ∧ FpCanon ybi5 ∧
        ws.length = 16 ∧ (∀ w ∈ ws, PackedBound (4 * PNat ^ 2) w) ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 :: rest
        alt = encodeScriptNum ybi2 :: encodeScriptNum ybi3 :: encodeScriptNum ybi4 :: encodeScriptNum ybi5 :: altOut ∧
        sin = ws.map encodeScriptNum ++ hoisted ∧
        sout = encodeScriptNum (t0Fold4Spec a2 a3 a4 a5 ybi2 ybi3 ybi4 ybi5 ws) :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_72 hcfg htbl
    (cert_v2_fn101_T0_FOLD4 tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, rfl, hbody⟩)

theorem cert_mv2_fn73_FOLD_T0_BASE_K6 :
    FnSpec mv2FnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 2765 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a0 a1 a2 a3 a4 a5 : EF3) (leaf : ByteArray) (ybi : Int) (rest : List ByteArray),
        a0.canonical ∧ a1.canonical ∧ a2.canonical ∧ a3.canonical ∧ a4.canonical ∧ a5.canonical ∧
        leaf.size = 512 ∧ (∀ j < 64, FpCanon (readU64LE leaf (8 * j))) ∧ FpCanon ybi ∧
        let hoisted := encodeScriptNum (colsk a5).2.2 :: encodeScriptNum (colsk a5).2.1 :: encodeScriptNum (colsk a5).1 ::
                       encodeScriptNum (colsk a4).2.2 :: encodeScriptNum (colsk a4).2.1 :: encodeScriptNum (colsk a4).1 ::
                       encodeScriptNum (colsk a3).2.2 :: encodeScriptNum (colsk a3).2.1 :: encodeScriptNum (colsk a3).1 ::
                       encodeScriptNum (colsk a2).2.2 :: encodeScriptNum (colsk a2).2.1 :: encodeScriptNum (colsk a2).1 ::
                       encodeScriptNum (pack17 a1) :: encodeScriptNum (pack17 a0) :: rest
        let (finalPk, u) := foldT0BaseK6Spec a0 a1 a2 a3 a4 a5 leaf ybi
        sin = encodeScriptNum ybi :: leaf :: hoisted ∧
        sout = encodeScriptNum u :: encodeScriptNum finalPk :: hoisted) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_73 hcfg htbl
    (cert_v2_fn102_FOLD_T0_BASE_K6 tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn74_PACK_FP :
    FnSpec mv2FnOps_74 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 2847 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (fp : ByteArray) (rest : List ByteArray),
        fp.size = 3072 ∧
        sin = fp :: rest ∧
        sout = (packFpSpec fp).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_74 hcfg htbl
    (cert_v2_fn103_PACK_FP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn75_FINAL_EVAL :
    FnSpec mv2FnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ cost = 1119 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (coeffs : List EF3) (u : Int) (rest : List ByteArray),
        coeffs.length = 128 ∧
        (∀ c ∈ coeffs, c.canonical) ∧
        FpCanon u ∧
        let (e, u127) := WhirD13V2Spec.finalEvalSpec coeffs u
        let coeffStk := coeffs.reverse.map (fun c => encodeScriptNum (pack17 c))
        sin = encodeScriptNum u :: coeffStk ++ rest ∧
        sout = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
               encodeScriptNum u127 :: coeffStk ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨hcost, haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_75 hcfg htbl
    (cert_v2_fn104_FINAL_EVAL tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, haltOut, rfl, hbody⟩)

theorem cert_mv2_fn77_ACCUM_COL17_LOOP :
    FnSpec mv2FnOps_77 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (c0 : Int) (cs : List Int) (rest : List ByteArray),
        a.canonical ∧ cs ≠ [] ∧ cs.length ≤ 1000 ∧
        HornerValid a c0 cs ∧
        let n := cs.length + 1
        let (r0, r1, r2) := colsk a
        let res := unpack17EF3 (hornerPack17 a c0 cs)
        cost = 32 + 47 * cs.length ∧
        sin = encodeScriptNum r2 :: encodeScriptNum r1 :: encodeScriptNum r0 ::
              encodeScriptNum (Int.ofNat n) :: encodeScriptNum c0 ::
              (cs.map encodeScriptNum ++ rest) ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre
  rcases hpre with ⟨hcfg, htbl, hrest⟩
  rcases hrest with ⟨haltOut, hfnOut, hbody⟩
  subst hfnOut
  exact transport_mv2_bisim .p_77 hcfg htbl
    (cert_v2_fn13_ACCUM_COL17_LOOP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, haltOut, rfl, hbody⟩)

end CashVM.MiniVmV2Cert
