import CashVM.MiniVmV3CertAirHelpers
import CashVM.MiniVmV2CertHelpers

/-!
# CashVM.MiniVmV3CertBisim

Certifies **19 additional `OP_DEFINE` functions** of shipped `minivm-v3/code/blob1.hex`
(**9 byte-exact** + **9 closed `OP_INVOKE`-bisimulation** from `MiniVmV2` + **1 direct 8-op**
`MULE_DUP3`), advancing separate-spec certification from `50 / 90` to **`69 / 90`** with
**ZERO `sorry`**, **ZERO `native_decide`**, and **ZERO custom axioms**:

- **9 byte-exact functions:**
  - `fn8`  (`id=0x1d`, `SLICE_24`) = `mv2_23` = `v2_33`
  - `fn33` (`id=0x27`, `SWAP_PK24_TO_17`) = `mv2_29` = `v2_49`
  - `fn45` (`id=0x4c`, `POW5`) = `mv2_69` = `v2_98`
  - `fn46` (`id=0x30`, `OBS`) = `mv2_34` = `v2_66`
  - `fn47` (`id=0x16`, `SQZ_EF`) = `mv2_19` = `v2_41`
  - `fn49` (`id=0x4d`, `MERKLE_PRUNED`) = `mv2_70` = `v2_99`
  - `fn51` (`id=0x0d`, `PAIRK`) = `mv2_12` = `v2_10`
  - `fn52` (`id=0x0c`, `QUAD_STEP`) = `mv2_10` = `v2_9`
  - `fn63` (`id=0x53`, `SQZ_Q_VERIFY`) = `mv2_76` = `v2_105`
- **9 closed `mv2 → mv3` `OP_INVOKE`-bisimulation functions:**
  - `fn1`  (`id=0x35`, `CHK_U64_LOOP`) ← `mv2_41`
  - `fn3`  (`id=0x29`, `SPLIT_ROLL6_OBS`) ← `mv2_30`
  - `fn7`  (`id=0x39`, `SC_DEG2_WRAP`) ← `mv2_45`
  - `fn9`  (`id=0x3a`, `SWAP_SPLIT24_OBS_SQZ`) ← `mv2_46`
  - `fn59` (`id=0x4f`, `T0_FOLD4`) ← `mv2_72`
  - `fn60` (`id=0x50`, `FOLD_T0_BASE_K6`) ← `mv2_73`
  - `fn61` (`id=0x51`, `PACK_FP`) ← `mv2_74`
  - `fn74` (`id=0x54`, `ACCUM_COL17_LOOP`) ← `mv2_77`
  - `fn79` (`id=0x48`, `SC_DEG2`) ← `mv2_65`
- **1 direct 8-op function:**
  - `fn12` (`id=0x23`, `MULE_DUP3`, calling `fn35` `MULE`)
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Bisim CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 1: 9 Byte-Exact `OP_DEFINE` Functions -/

private theorem ops_eq_of_body_eq' {b1 b2 : ByteArray} {o1 o2 : Array Opcode}
    (hb : b1 = b2) (hd1 : decodeBytecode b1 = some o1) (hd2 : decodeBytecode b2 = some o2) :
    o1 = o2 :=
  Option.some.inj (hd1.symm.trans (hb ▸ hd2))

set_option maxRecDepth 80000 in
theorem mv3_ops_33_eq : mv3FnOps_33 = v2FnOps_49  := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_33 decode_mv2FnBody_29
set_option maxRecDepth 80000 in
theorem mv3_ops_39_eq : mv3FnOps_39 = fnOps_5     := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_39 decode_mv2FnBody_5
set_option maxRecDepth 80000 in
theorem mv3_ops_45_eq : mv3FnOps_45 = fnOps_73    := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_45 decode_mv2FnBody_69
set_option maxRecDepth 80000 in
theorem mv3_ops_46_eq : mv3FnOps_46 = fnOps_44    := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_46 decode_mv2FnBody_34
set_option maxRecDepth 80000 in
theorem mv3_ops_47_eq : mv3FnOps_47 = fnOps_30    := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_47 decode_mv2FnBody_19
set_option maxRecDepth 200000 in
theorem mv3_ops_49_eq : mv3FnOps_49 = v2FnOps_99  := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_49 decode_mv2FnBody_70
set_option maxRecDepth 120000 in
theorem mv3_ops_51_eq : mv3FnOps_51 = v2FnOps_10  := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_51 decode_mv2FnBody_12
set_option maxRecDepth 120000 in
theorem mv3_ops_52_eq : mv3FnOps_52 = v2FnOps_9   := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_52 decode_mv2FnBody_10
set_option maxRecDepth 160000 in
theorem mv3_ops_63_eq : mv3FnOps_63 = v2FnOps_105 := ops_eq_of_body_eq' (by decide) decode_mv3FnBody_63 decode_mv2FnBody_76

abbrev cert_mv3_fn8_SLICE_24 := mv3_ops_8_eq.symm ▸ cert_mv2_fn23_SLICE_24
abbrev cert_mv3_fn33_SWAP_PK24_TO_17 := mv3_ops_33_eq.symm ▸ cert_mv2_fn29_SWAP_PK24_TO_17
abbrev cert_mv3_fn45_POW5 := mv3_ops_45_eq.symm ▸ cert_mv2_fn69_POW5
abbrev cert_mv3_fn46_OBS := mv3_ops_46_eq.symm ▸ cert_mv2_fn34_OBS
abbrev cert_mv3_fn47_SQZ_EF := mv3_ops_47_eq.symm ▸ cert_mv2_fn19_SQZ_EF
abbrev cert_mv3_fn49_MERKLE_PRUNED := mv3_ops_49_eq.symm ▸ cert_mv2_fn70_MERKLE_PRUNED
abbrev cert_mv3_fn51_PAIRK := mv3_ops_51_eq.symm ▸ cert_mv2_fn12_PAIRK
abbrev cert_mv3_fn52_QUAD_STEP := mv3_ops_52_eq.symm ▸ cert_mv2_fn10_QUAD_STEP
abbrev cert_mv3_fn63_SQZ_Q_VERIFY := mv3_ops_63_eq.symm ▸ cert_mv2_fn76_SQZ_Q_VERIFY

/-! ## Section 2: Closed 27-Function `mv2 → mv3` `OP_INVOKE` Bisimulation -/

def mv3ExtraBisimIdMap : List (ByteArray × ByteArray) := [
  (ByteArray.mk #[0x01], ByteArray.mk #[0x01]), -- mv2_1  -> mv3_35 (MULE)
  (ByteArray.mk #[0x02], ByteArray.mk #[0x02]), -- mv2_2  -> mv3_38 (ADDE)
  (ByteArray.mk #[0x03], ByteArray.mk #[0x04]), -- mv2_3  -> mv3_43 (PK_EF)
  (ByteArray.mk #[0x05], ByteArray.mk #[0x06]), -- mv2_5  -> mv3_39 (SUBE)
  (ByteArray.mk #[0x07], ByteArray.mk #[0x09]), -- mv2_7  -> mv3_42 (UNP_EF)
  (ByteArray.mk #[0x09], ByteArray.mk #[0x07]), -- mv2_9  -> mv3_58 (UNPK_SK)
  (ByteArray.mk #[0x0a], ByteArray.mk #[0x0c]), -- mv2_10 -> mv3_52 (QUAD_STEP)
  (ByteArray.mk #[0x0b], ByteArray.mk #[0x0a]), -- mv2_11 -> mv3_53 (MUL_COL17_PK)
  (ByteArray.mk #[0x0c], ByteArray.mk #[0x0d]), -- mv2_12 -> mv3_51 (PAIRK)
  (ByteArray.mk #[0x0e], ByteArray.mk #[0x10]), -- mv2_14 -> mv3_23 (UNP_U64_RAW)
  (ByteArray.mk #[0x0f], ByteArray.mk #[0x1b]), -- mv2_15 -> mv3_25 (P_CONST)
  (ByteArray.mk #[0x11], ByteArray.mk #[0x19]), -- mv2_17 -> mv3_54 (CANON17)
  (ByteArray.mk #[0x13], ByteArray.mk #[0x16]), -- mv2_19 -> mv3_47 (SQZ_EF)
  (ByteArray.mk #[0x1d], ByteArray.mk #[0x27]), -- mv2_29 -> mv3_33 (SWAP_PK24_TO_17)
  (ByteArray.mk #[0x1e], ByteArray.mk #[0x29]), -- mv2_30 -> mv3_3  (SPLIT_ROLL6_OBS)
  (ByteArray.mk #[0x22], ByteArray.mk #[0x30]), -- mv2_34 -> mv3_46 (OBS)
  (ByteArray.mk #[0x29], ByteArray.mk #[0x35]), -- mv2_41 -> mv3_1  (CHK_U64_LOOP)
  (ByteArray.mk #[0x2d], ByteArray.mk #[0x39]), -- mv2_45 -> mv3_7  (SC_DEG2_WRAP)
  (ByteArray.mk #[0x2e], ByteArray.mk #[0x3a]), -- mv2_46 -> mv3_9  (SWAP_SPLIT24_OBS_SQZ)
  (ByteArray.mk #[0x3a], ByteArray.mk #[0x44]), -- mv2_58 -> mv3_48 (CHK_POW)
  (ByteArray.mk #[0x41], ByteArray.mk #[0x48]), -- mv2_65 -> mv3_79 (SC_DEG2)
  (ByteArray.mk #[0x42], ByteArray.mk #[0x03]), -- mv2_66 -> mv3_36 (MULE_PK)
  (ByteArray.mk #[0x43], ByteArray.mk #[0x4a]), -- mv2_67 -> mv3_41 (UNP_F)
  (ByteArray.mk #[0x48], ByteArray.mk #[0x4f]), -- mv2_72 -> mv3_59 (T0_FOLD4)
  (ByteArray.mk #[0x49], ByteArray.mk #[0x50]), -- mv2_73 -> mv3_60 (FOLD_T0_BASE_K6)
  (ByteArray.mk #[0x4a], ByteArray.mk #[0x51]), -- mv2_74 -> mv3_61 (PACK_FP)
  (ByteArray.mk #[0x4d], ByteArray.mk #[0x54])  -- mv2_77 -> mv3_74 (ACCUM_COL17_LOOP)
]

inductive Mv3ExtraBisimRel : Array Opcode → Array Opcode → Prop where
  | p_35 : Mv3ExtraBisimRel mv2FnOps_1  mv3FnOps_35
  | p_38 : Mv3ExtraBisimRel fnOps_2     mv3FnOps_38
  | p_43 : Mv3ExtraBisimRel v2FnOps_2   mv3FnOps_43
  | p_39 : Mv3ExtraBisimRel fnOps_5     mv3FnOps_39
  | p_42 : Mv3ExtraBisimRel v2FnOps_5   mv3FnOps_42
  | p_58 : Mv3ExtraBisimRel v2FnOps_4   mv3FnOps_58
  | p_52 : Mv3ExtraBisimRel v2FnOps_9   mv3FnOps_52
  | p_53 : Mv3ExtraBisimRel fnOps_14    mv3FnOps_53
  | p_51 : Mv3ExtraBisimRel v2FnOps_10  mv3FnOps_51
  | p_23 : Mv3ExtraBisimRel v2FnOps_7   mv3FnOps_23
  | p_25 : Mv3ExtraBisimRel fnOps_17    mv3FnOps_25
  | p_54 : Mv3ExtraBisimRel fnOps_8     mv3FnOps_54
  | p_47 : Mv3ExtraBisimRel fnOps_30    mv3FnOps_47
  | p_33 : Mv3ExtraBisimRel v2FnOps_49  mv3FnOps_33
  | p_3  : Mv3ExtraBisimRel mv2FnOps_30 mv3FnOps_3
  | p_46 : Mv3ExtraBisimRel fnOps_44    mv3FnOps_46
  | p_1  : Mv3ExtraBisimRel mv2FnOps_41 mv3FnOps_1
  | p_7  : Mv3ExtraBisimRel mv2FnOps_45 mv3FnOps_7
  | p_9  : Mv3ExtraBisimRel mv2FnOps_46 mv3FnOps_9
  | p_48 : Mv3ExtraBisimRel mv2FnOps_58 mv3FnOps_48
  | p_79 : Mv3ExtraBisimRel mv2FnOps_65 mv3FnOps_79
  | p_36 : Mv3ExtraBisimRel fnOps_28    mv3FnOps_36
  | p_41 : Mv3ExtraBisimRel mv2FnOps_67 mv3FnOps_41
  | p_59 : Mv3ExtraBisimRel mv2FnOps_72 mv3FnOps_59
  | p_60 : Mv3ExtraBisimRel mv2FnOps_73 mv3FnOps_60
  | p_61 : Mv3ExtraBisimRel mv2FnOps_74 mv3FnOps_61
  | p_74 : Mv3ExtraBisimRel mv2FnOps_77 mv3FnOps_74

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2400000 in
private theorem mv3ExtraBisimRel_remap :
    ∀ (ops1 ops2 : Array Opcode), Mv3ExtraBisimRel ops1 ops2 → OpsRemapInv mv3ExtraBisimIdMap ops1 ops2 := by
  intro ops1 ops2 h
  cases h <;> exact checkOpsRemapList_sound (by decide)

private theorem mv3ExtraBisimMap_ok {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn) :
    ∀ id1 id2, (id1, id2) ∈ mv3ExtraBisimIdMap →
      ∃ b1 b2 o1 o2,
        fnLookup miniVmV2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        Mv3ExtraBisimRel o1 o2 := by
  intro k1 k2 hmem
  simp only [mv3ExtraBisimIdMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mv2FnBody_1,  mv3FnBody_35, mv2FnOps_1,  mv3FnOps_35, mv2FnLookup_1,  decode_mv2FnBody_1,  mv3FnLookup_of_hasTable htbl mv3FnLookup_35, decode_mv3FnBody_35, .p_35⟩
  · exact ⟨mv2FnBody_2,  mv3FnBody_38, fnOps_2,     mv3FnOps_38, mv2FnLookup_2,  decode_mv2FnBody_2,  mv3FnLookup_of_hasTable htbl mv3FnLookup_38, decode_mv3FnBody_38, .p_38⟩
  · exact ⟨mv2FnBody_3,  mv3FnBody_43, v2FnOps_2,   mv3FnOps_43, mv2FnLookup_3,  decode_mv2FnBody_3,  mv3FnLookup_of_hasTable htbl mv3FnLookup_43, decode_mv3FnBody_43, .p_43⟩
  · exact ⟨mv2FnBody_5,  mv3FnBody_39, fnOps_5,     mv3FnOps_39, mv2FnLookup_5,  decode_mv2FnBody_5,  mv3FnLookup_of_hasTable htbl mv3FnLookup_39, decode_mv3FnBody_39, .p_39⟩
  · exact ⟨mv2FnBody_7,  mv3FnBody_42, v2FnOps_5,   mv3FnOps_42, mv2FnLookup_7,  decode_mv2FnBody_7,  mv3FnLookup_of_hasTable htbl mv3FnLookup_42, decode_mv3FnBody_42, .p_42⟩
  · exact ⟨mv2FnBody_9,  mv3FnBody_58, v2FnOps_4,   mv3FnOps_58, mv2FnLookup_9,  decode_mv2FnBody_9,  mv3FnLookup_of_hasTable htbl mv3FnLookup_58, decode_mv3FnBody_58, .p_58⟩
  · exact ⟨mv2FnBody_10, mv3FnBody_52, v2FnOps_9,   mv3FnOps_52, mv2FnLookup_10, decode_mv2FnBody_10, mv3FnLookup_of_hasTable htbl mv3FnLookup_52, decode_mv3FnBody_52, .p_52⟩
  · exact ⟨mv2FnBody_11, mv3FnBody_53, fnOps_14,    mv3FnOps_53, mv2FnLookup_11, decode_mv2FnBody_11, mv3FnLookup_of_hasTable htbl mv3FnLookup_53, decode_mv3FnBody_53, .p_53⟩
  · exact ⟨mv2FnBody_12, mv3FnBody_51, v2FnOps_10,  mv3FnOps_51, mv2FnLookup_12, decode_mv2FnBody_12, mv3FnLookup_of_hasTable htbl mv3FnLookup_51, decode_mv3FnBody_51, .p_51⟩
  · exact ⟨mv2FnBody_14, mv3FnBody_23, v2FnOps_7,   mv3FnOps_23, mv2FnLookup_14, decode_mv2FnBody_14, mv3FnLookup_of_hasTable htbl mv3FnLookup_23, decode_mv3FnBody_23, .p_23⟩
  · exact ⟨mv2FnBody_15, mv3FnBody_25, fnOps_17,    mv3FnOps_25, mv2FnLookup_15, decode_mv2FnBody_15, mv3FnLookup_of_hasTable htbl mv3FnLookup_25, decode_mv3FnBody_25, .p_25⟩
  · exact ⟨mv2FnBody_17, mv3FnBody_54, fnOps_8,     mv3FnOps_54, mv2FnLookup_17, decode_mv2FnBody_17, mv3FnLookup_of_hasTable htbl mv3FnLookup_54, decode_mv3FnBody_54, .p_54⟩
  · exact ⟨mv2FnBody_19, mv3FnBody_47, fnOps_30,    mv3FnOps_47, mv2FnLookup_19, decode_mv2FnBody_19, mv3FnLookup_of_hasTable htbl mv3FnLookup_47, decode_mv3FnBody_47, .p_47⟩
  · exact ⟨mv2FnBody_29, mv3FnBody_33, v2FnOps_49,  mv3FnOps_33, mv2FnLookup_29, decode_mv2FnBody_29, mv3FnLookup_of_hasTable htbl mv3FnLookup_33, decode_mv3FnBody_33, .p_33⟩
  · exact ⟨mv2FnBody_30, mv3FnBody_3,  mv2FnOps_30, mv3FnOps_3,  mv2FnLookup_30, decode_mv2FnBody_30, mv3FnLookup_of_hasTable htbl mv3FnLookup_3,  decode_mv3FnBody_3,  .p_3⟩
  · exact ⟨mv2FnBody_34, mv3FnBody_46, fnOps_44,    mv3FnOps_46, mv2FnLookup_34, decode_mv2FnBody_34, mv3FnLookup_of_hasTable htbl mv3FnLookup_46, decode_mv3FnBody_46, .p_46⟩
  · exact ⟨mv2FnBody_41, mv3FnBody_1,  mv2FnOps_41, mv3FnOps_1,  mv2FnLookup_41, decode_mv2FnBody_41, mv3FnLookup_of_hasTable htbl mv3FnLookup_1,  decode_mv3FnBody_1,  .p_1⟩
  · exact ⟨mv2FnBody_45, mv3FnBody_7,  mv2FnOps_45, mv3FnOps_7,  mv2FnLookup_45, decode_mv2FnBody_45, mv3FnLookup_of_hasTable htbl mv3FnLookup_7,  decode_mv3FnBody_7,  .p_7⟩
  · exact ⟨mv2FnBody_46, mv3FnBody_9,  mv2FnOps_46, mv3FnOps_9,  mv2FnLookup_46, decode_mv2FnBody_46, mv3FnLookup_of_hasTable htbl mv3FnLookup_9,  decode_mv3FnBody_9,  .p_9⟩
  · exact ⟨mv2FnBody_58, mv3FnBody_48, mv2FnOps_58, mv3FnOps_48, mv2FnLookup_58, decode_mv2FnBody_58, mv3FnLookup_of_hasTable htbl mv3FnLookup_48, decode_mv3FnBody_48, .p_48⟩
  · exact ⟨mv2FnBody_65, mv3FnBody_79, mv2FnOps_65, mv3FnOps_79, mv2FnLookup_65, decode_mv2FnBody_65, mv3FnLookup_of_hasTable htbl mv3FnLookup_79, decode_mv3FnBody_79, .p_79⟩
  · exact ⟨mv2FnBody_66, mv3FnBody_36, fnOps_28,    mv3FnOps_36, mv2FnLookup_66, decode_mv2FnBody_66, mv3FnLookup_of_hasTable htbl mv3FnLookup_36, decode_mv3FnBody_36, .p_36⟩
  · exact ⟨mv2FnBody_67, mv3FnBody_41, mv2FnOps_67, mv3FnOps_41, mv2FnLookup_67, decode_mv2FnBody_67, mv3FnLookup_of_hasTable htbl mv3FnLookup_41, decode_mv3FnBody_41, .p_41⟩
  · exact ⟨mv2FnBody_72, mv3FnBody_59, mv2FnOps_72, mv3FnOps_59, mv2FnLookup_72, decode_mv2FnBody_72, mv3FnLookup_of_hasTable htbl mv3FnLookup_59, decode_mv3FnBody_59, .p_59⟩
  · exact ⟨mv2FnBody_73, mv3FnBody_60, mv2FnOps_73, mv3FnOps_60, mv2FnLookup_73, decode_mv2FnBody_73, mv3FnLookup_of_hasTable htbl mv3FnLookup_60, decode_mv3FnBody_60, .p_60⟩
  · exact ⟨mv2FnBody_74, mv3FnBody_61, mv2FnOps_74, mv3FnOps_61, mv2FnLookup_74, decode_mv2FnBody_74, mv3FnLookup_of_hasTable htbl mv3FnLookup_61, decode_mv3FnBody_61, .p_61⟩
  · exact ⟨mv2FnBody_77, mv3FnBody_74, mv2FnOps_77, mv3FnOps_74, mv2FnLookup_77, decode_mv2FnBody_77, mv3FnLookup_of_hasTable htbl mv3FnLookup_74, decode_mv3FnBody_74, .p_74⟩

theorem transport_mv3_extra_bisim {mv2Ops mv3Ops : Array Opcode}
    (hRel : Mv3ExtraBisimRel mv2Ops mv3Ops)
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    {sin altIn sout altOut : List ByteArray} {cost : Nat}
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fn)
    (hV2 : ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := mv2Ops, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := miniVmV2_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv2Ops, ip := mv2Ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := miniVmV2_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := mv3Ops, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3Ops, ip := mv3Ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro cs ctrl hact
  exact bisim_runsTo Mv3ExtraBisimRel mv3ExtraBisimIdMap miniVmV2_fnTable fn mv3ExtraBisimRel_remap
    (mv3ExtraBisimMap_ok htbl) hRel tx idx cfg hcfg cs ctrl hact sin altIn sout altOut cost (hV2 cs _ rfl)

/-! ## Section 3: 9 Bisim-Transported `FnSpec` Theorems -/

theorem cert_mv3_fn1_CHK_U64_LOOP :
    FnSpec mv3FnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (n : Nat) (rest : List ByteArray),
        1 ≤ n ∧ bs.size = 8 * n ∧ bs.size ≤ 10000 ∧
        (∀ i < n, FpCanon (Int.ofNat (decodeNatLE (bs.extract (8 * i) (8 * (i + 1))).data.toList))) ∧
        cost = 2 + 20 * n ∧
        sin = bs :: rest ∧
        sout = rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_1 hcfg htbl
    (cert_mv2_fn41_CHK_U64_LOOP tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, halt, rfl, hbody⟩)

theorem cert_mv3_fn3_SPLIT_ROLL6_OBS :
    FnSpec mv3FnOps_3 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 13 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (buf a0 a1 a2 a3 st : ByteArray) (rest : List ByteArray),
        n ≤ buf.size ∧ FitsNum (Int.ofNat n) ∧
        st.size + 1 + n ≤ 10000 ∧
        sin = encodeScriptNum (Int.ofNat n) :: buf :: a0 :: a1 :: a2 :: a3 :: st :: rest ∧
        sout = obsSpec st (buf.extract 0 n) :: buf.extract n buf.size :: buf.extract 0 n :: a0 :: a1 :: a2 :: a3 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_3 hcfg htbl
    (cert_mv2_fn30_SPLIT_ROLL6_OBS tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn7_SC_DEG2_WRAP :
    FnSpec mv3FnOps_7 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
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
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_7 hcfg htbl
    (cert_mv2_fn45_SC_DEG2_WRAP tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, halt, rfl, hbody⟩)

theorem cert_mv3_fn9_SWAP_SPLIT24_OBS_SQZ :
    FnSpec mv3FnOps_9 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ fnOut = fn ∧
      ∃ (st msg24 tail : ByteArray) (k : Nat) (rest : List ByteArray),
        st.size ≤ 64 ∧ msg24.size = 24 ∧ (msg24 ++ tail).size ≤ 10000 ∧
        let st1 := obsSpec st msg24
        SqzAcceptsAt k st1 ∧
        let (st2, r) := sqzEfIter k st1
        cost = 40 + 39 * (k + 1) ∧
        sin = st :: (msg24 ++ tail) :: rest ∧
        sout = st2 :: tail :: msg24 :: rest ∧
        altOut = encodeEF3_24 r :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_9 hcfg htbl
    (cert_mv2_fn46_SWAP_SPLIT24_OBS_SQZ tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, rfl, hbody⟩)

theorem cert_mv3_fn59_T0_FOLD4 :
    FnSpec mv3FnOps_59 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 890 ∧ fnOut = fn ∧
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
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_59 hcfg htbl
    (cert_mv2_fn72_T0_FOLD4 tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, rfl, hbody⟩)

theorem cert_mv3_fn60_FOLD_T0_BASE_K6 :
    FnSpec mv3FnOps_60 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 2765 ∧ altOut = alt ∧ fnOut = fn ∧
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
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_60 hcfg htbl
    (cert_mv2_fn73_FOLD_T0_BASE_K6 tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn61_PACK_FP :
    FnSpec mv3FnOps_61 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 2847 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (fp : ByteArray) (rest : List ByteArray),
        fp.size = 3072 ∧
        sin = fp :: rest ∧
        sout = (packFpSpec fp).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_61 hcfg htbl
    (cert_mv2_fn74_PACK_FP tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn74_ACCUM_COL17_LOOP :
    FnSpec mv3FnOps_74 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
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
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_74 hcfg htbl
    (cert_mv2_fn77_ACCUM_COL17_LOOP tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, halt, rfl, hbody⟩)

theorem cert_mv3_fn79_SC_DEG2 :
    FnSpec mv3FnOps_79 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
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
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_extra_bisim .p_79 hcfg htbl
    (cert_mv2_fn65_SC_DEG2 tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, halt, rfl, hbody⟩)

/-! ## Section 4: Direct 8-Op Certification of `fn12` (`id=0x23`, `MULE_DUP3`) -/

theorem cert_mv3_fn12_MULE_DUP3 :
    FnSpec mv3FnOps_12 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 54 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul b a).c2 ::
               encodeScriptNum (EF3.mul b a).c1 ::
               encodeScriptNum (EF3.mul b a).c0 ::
               encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  intro cs ctrl hact
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 46 + 0)))))))) (by decide)
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (n := 5) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (n := 5) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) (n := 5) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  have hlk := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, b, a,
      encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest,
      hb, ha, rfl, rfl⟩
  exact runsTo_refl _

end CashVM.MiniVmV3Cert
