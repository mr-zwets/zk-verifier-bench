import CashVM.MiniVmV3CertCore

/-!
# CashVM.MiniVmV3CertDag — Complete 90 / 90 Compositional Oracle & `FnSpec` Tower

Certifies ALL **90 / 90** `OP_DEFINE` functions of shipped
`minivm-v3/code/blob1.hex` (`8,967 B`) across all 7 call-graph DAG levels
(Level 0 .. Level 6), including all 3 top-level input roles:
- `fn87` (`id=0x3c`, `ROLE_HEAD`, Input 0 — 684 ops)
- `fn88` (`id=0x3d`, `ROLE_CODE`, Input 1 — 122 ops, calling `fn83` `EVAL_AIR` 985 ops & `fn85` `EVAL_W0` 810 ops)
- `fn89` (`id=0x3e`, `ROLE_T0`, Inputs 2 & 3 — 245 ops)

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep
open CashVM.WhirM2Blake3SlExec CashVM.WhirM2Blake3Spec
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 0: Exact `OP_DEFINE` Identifiers (`mv3FnId_0 .. mv3FnId_89`) -/

def mv3FnId_0 : ByteArray := (ByteArray.mk #[0x34])
def mv3FnId_1 : ByteArray := (ByteArray.mk #[0x35])
def mv3FnId_2 : ByteArray := (ByteArray.mk #[0x36])
def mv3FnId_3 : ByteArray := (ByteArray.mk #[0x29])
def mv3FnId_4 : ByteArray := (ByteArray.mk #[0x2a])
def mv3FnId_5 : ByteArray := (ByteArray.mk #[0x37])
def mv3FnId_6 : ByteArray := (ByteArray.mk #[0x38])
def mv3FnId_7 : ByteArray := (ByteArray.mk #[0x39])
def mv3FnId_8 : ByteArray := (ByteArray.mk #[0x1d])
def mv3FnId_9 : ByteArray := (ByteArray.mk #[0x3a])
def mv3FnId_10 : ByteArray := (ByteArray.mk #[0x2b])
def mv3FnId_11 : ByteArray := (ByteArray.mk #[0x3b])
def mv3FnId_12 : ByteArray := (ByteArray.mk #[0x23])
def mv3FnId_13 : ByteArray := (ByteArray.mk #[0x24])
def mv3FnId_14 : ByteArray := (ByteArray.mk #[0x3f])
def mv3FnId_15 : ByteArray := (ByteArray.mk #[0x2c])
def mv3FnId_16 : ByteArray := (ByteArray.mk #[0x40])
def mv3FnId_17 : ByteArray := (ByteArray.mk #[0x41])
def mv3FnId_18 : ByteArray := (ByteArray.mk #[0x2d])
def mv3FnId_19 : ByteArray := (ByteArray.mk #[0x1e])
def mv3FnId_20 : ByteArray := (ByteArray.mk #[0x25])
def mv3FnId_21 : ByteArray := (ByteArray.mk #[0x1f])
def mv3FnId_22 : ByteArray := (ByteArray.mk #[0x42])
def mv3FnId_23 : ByteArray := (ByteArray.mk #[0x10])
def mv3FnId_24 : ByteArray := (ByteArray.mk #[0x26])
def mv3FnId_25 : ByteArray := (ByteArray.mk #[0x1b])
def mv3FnId_26 : ByteArray := (ByteArray.mk #[0x17])
def mv3FnId_27 : ByteArray := (ByteArray.mk #[0x18])
def mv3FnId_28 : ByteArray := (ByteArray.mk #[0x20])
def mv3FnId_29 : ByteArray := (ByteArray.mk #[0x43])
def mv3FnId_30 : ByteArray := (ByteArray.mk #[0x2e])
def mv3FnId_31 : ByteArray := (ByteArray.mk #[0x21])
def mv3FnId_32 : ByteArray := (ByteArray.mk #[0x1c])
def mv3FnId_33 : ByteArray := (ByteArray.mk #[0x27])
def mv3FnId_34 : ByteArray := (ByteArray.mk #[0x11])
def mv3FnId_35 : ByteArray := (ByteArray.mk #[0x01])
def mv3FnId_36 : ByteArray := (ByteArray.mk #[0x03])
def mv3FnId_37 : ByteArray := (ByteArray.mk #[0x2f])
def mv3FnId_38 : ByteArray := (ByteArray.mk #[0x02])
def mv3FnId_39 : ByteArray := (ByteArray.mk #[0x06])
def mv3FnId_40 : ByteArray := (ByteArray.mk #[0x15])
def mv3FnId_41 : ByteArray := (ByteArray.mk #[0x4a])
def mv3FnId_42 : ByteArray := (ByteArray.mk #[0x09])
def mv3FnId_43 : ByteArray := (ByteArray.mk #[0x04])
def mv3FnId_44 : ByteArray := (ByteArray.mk #[0x4b])
def mv3FnId_45 : ByteArray := (ByteArray.mk #[0x4c])
def mv3FnId_46 : ByteArray := (ByteArray.mk #[0x30])
def mv3FnId_47 : ByteArray := (ByteArray.mk #[0x16])
def mv3FnId_48 : ByteArray := (ByteArray.mk #[0x44])
def mv3FnId_49 : ByteArray := (ByteArray.mk #[0x4d])
def mv3FnId_50 : ByteArray := (ByteArray.mk #[0x12])
def mv3FnId_51 : ByteArray := (ByteArray.mk #[0x0d])
def mv3FnId_52 : ByteArray := (ByteArray.mk #[0x0c])
def mv3FnId_53 : ByteArray := (ByteArray.mk #[0x0a])
def mv3FnId_54 : ByteArray := (ByteArray.mk #[0x19])
def mv3FnId_55 : ByteArray := (ByteArray.mk #[0x4e])
def mv3FnId_56 : ByteArray := (ByteArray.mk #[0x0e])
def mv3FnId_57 : ByteArray := (ByteArray.mk #[0x31])
def mv3FnId_58 : ByteArray := (ByteArray.mk #[0x07])
def mv3FnId_59 : ByteArray := (ByteArray.mk #[0x4f])
def mv3FnId_60 : ByteArray := (ByteArray.mk #[0x50])
def mv3FnId_61 : ByteArray := (ByteArray.mk #[0x51])
def mv3FnId_62 : ByteArray := (ByteArray.mk #[0x52])
def mv3FnId_63 : ByteArray := (ByteArray.mk #[0x53])
def mv3FnId_64 : ByteArray := (ByteArray.mk #[0x08])
def mv3FnId_65 : ByteArray := ByteArray.empty
def mv3FnId_66 : ByteArray := (ByteArray.mk #[0x0f])
def mv3FnId_67 : ByteArray := (ByteArray.mk #[0x13])
def mv3FnId_68 : ByteArray := (ByteArray.mk #[0x28])
def mv3FnId_69 : ByteArray := (ByteArray.mk #[0x05])
def mv3FnId_70 : ByteArray := (ByteArray.mk #[0x22])
def mv3FnId_71 : ByteArray := (ByteArray.mk #[0x1a])
def mv3FnId_72 : ByteArray := (ByteArray.mk #[0x14])
def mv3FnId_73 : ByteArray := (ByteArray.mk #[0x45])
def mv3FnId_74 : ByteArray := (ByteArray.mk #[0x54])
def mv3FnId_75 : ByteArray := (ByteArray.mk #[0x46])
def mv3FnId_76 : ByteArray := (ByteArray.mk #[0x32])
def mv3FnId_77 : ByteArray := (ByteArray.mk #[0x0b])
def mv3FnId_78 : ByteArray := (ByteArray.mk #[0x47])
def mv3FnId_79 : ByteArray := (ByteArray.mk #[0x48])
def mv3FnId_80 : ByteArray := (ByteArray.mk #[0x55])
def mv3FnId_81 : ByteArray := (ByteArray.mk #[0x33])
def mv3FnId_82 : ByteArray := (ByteArray.mk #[0x56])
def mv3FnId_83 : ByteArray := (ByteArray.mk #[0x57])
def mv3FnId_84 : ByteArray := (ByteArray.mk #[0x49])
def mv3FnId_85 : ByteArray := (ByteArray.mk #[0x58])
def mv3FnId_86 : ByteArray := (ByteArray.mk #[0x59])
def mv3FnId_87 : ByteArray := (ByteArray.mk #[0x3c])
def mv3FnId_88 : ByteArray := (ByteArray.mk #[0x3d])
def mv3FnId_89 : ByteArray := (ByteArray.mk #[0x3e])

private theorem mv3OracleEmpty_sound :
    ∀ fn cfg, HasMiniVmV3Table fn → OkCfg cfg → OracleSound fn cfg oracleEmpty :=
  fun fn cfg _ _ => oracleSound_empty fn cfg

/-! ## Level 0 (31 Functions) -/

def mv3OracleL0 (fuel : Nat) : M2CalleeOracle :=
  let oSub := oracleEmpty
  let o := oSub
  let o := oracleExtend o mv3FnId_0 (m2ExecSl oSub mv3FnOps_0)
  let o := oracleExtend o mv3FnId_6 (m2ExecCF oSub mv3FnOps_6 fuel)
  let o := oracleExtend o mv3FnId_8 (m2ExecSl oSub mv3FnOps_8)
  let o := oracleExtend o mv3FnId_14 (m2ExecSl oSub mv3FnOps_14)
  let o := oracleExtend o mv3FnId_23 (m2ExecSl oSub mv3FnOps_23)
  let o := oracleExtend o mv3FnId_24 (m2ExecSl oSub mv3FnOps_24)
  let o := oracleExtend o mv3FnId_25 (m2ExecSl oSub mv3FnOps_25)
  let o := oracleExtend o mv3FnId_27 (m2ExecSl oSub mv3FnOps_27)
  let o := oracleExtend o mv3FnId_33 (m2ExecSl oSub mv3FnOps_33)
  let o := oracleExtend o mv3FnId_34 (m2ExecSl oSub mv3FnOps_34)
  let o := oracleExtend o mv3FnId_36 (m2ExecSl oSub mv3FnOps_36)
  let o := oracleExtend o mv3FnId_38 (m2ExecSl oSub mv3FnOps_38)
  let o := oracleExtend o mv3FnId_39 (m2ExecSl oSub mv3FnOps_39)
  let o := oracleExtend o mv3FnId_40 (m2ExecSl oSub mv3FnOps_40)
  let o := oracleExtend o mv3FnId_42 (m2ExecSl oSub mv3FnOps_42)
  let o := oracleExtend o mv3FnId_43 (m2ExecSl oSub mv3FnOps_43)
  let o := oracleExtend o mv3FnId_45 (m2ExecSl oSub mv3FnOps_45)
  let o := oracleExtend o mv3FnId_46 (m2ExecSl oSub mv3FnOps_46)
  let o := oracleExtend o mv3FnId_47 (m2ExecCF oSub mv3FnOps_47 fuel)
  let o := oracleExtend o mv3FnId_49 (m2ExecCF oSub mv3FnOps_49 fuel)
  let o := oracleExtend o mv3FnId_51 (m2ExecSl oSub mv3FnOps_51)
  let o := oracleExtend o mv3FnId_52 (m2ExecSl oSub mv3FnOps_52)
  let o := oracleExtend o mv3FnId_53 (m2ExecSl oSub mv3FnOps_53)
  let o := oracleExtend o mv3FnId_54 (m2ExecSl oSub mv3FnOps_54)
  let o := oracleExtend o mv3FnId_55 (m2ExecSl oSub mv3FnOps_55)
  let o := oracleExtend o mv3FnId_56 (m2ExecSl oSub mv3FnOps_56)
  let o := oracleExtend o mv3FnId_58 (m2ExecSl oSub mv3FnOps_58)
  let o := oracleExtend o mv3FnId_63 (m2ExecCF oSub mv3FnOps_63 fuel)
  let o := oracleExtend o mv3FnId_67 (m2ExecSl oSub mv3FnOps_67)
  let o := oracleExtend o mv3FnId_70 (m2ExecSl oSub mv3FnOps_70)
  oracleExtend o mv3FnId_73 (m2ExecCF oSub mv3FnOps_73 fuel)

theorem mv3OracleL0_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasMiniVmV3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (mv3OracleL0 fuel) := by
  have hSub := oracleSound_empty fn cfg
  have h := oracleSound_extend_sl hcfg hSub hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_0) decode_mv3FnBody_0
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_6) decode_mv3FnBody_6
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_8) decode_mv3FnBody_8
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_14) decode_mv3FnBody_14
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_23) decode_mv3FnBody_23
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_24) decode_mv3FnBody_24
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_25) decode_mv3FnBody_25
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_27) decode_mv3FnBody_27
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_33) decode_mv3FnBody_33
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_34) decode_mv3FnBody_34
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_36) decode_mv3FnBody_36
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_38) decode_mv3FnBody_38
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_39) decode_mv3FnBody_39
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_40) decode_mv3FnBody_40
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_42) decode_mv3FnBody_42
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_43) decode_mv3FnBody_43
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_45) decode_mv3FnBody_45
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_46) decode_mv3FnBody_46
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_47) decode_mv3FnBody_47
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_49) decode_mv3FnBody_49
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_51) decode_mv3FnBody_51
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_52) decode_mv3FnBody_52
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_53) decode_mv3FnBody_53
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_54) decode_mv3FnBody_54
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_55) decode_mv3FnBody_55
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_56) decode_mv3FnBody_56
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_58) decode_mv3FnBody_58
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_63) decode_mv3FnBody_63
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_67) decode_mv3FnBody_67
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_70) decode_mv3FnBody_70
  exact oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_73) decode_mv3FnBody_73

abbrev cert_mv3_fn0 := mv3FnSpec_of_sl (ops := mv3FnOps_0) mv3OracleEmpty_sound
abbrev cert_mv3_fn6 := mv3FnSpec_of_cf (ora := fun _ => oracleEmpty) (ops := mv3FnOps_6) (fun _ fn cfg _ _ => oracleSound_empty fn cfg)
abbrev cert_mv3_fn8 := mv3FnSpec_of_sl (ops := mv3FnOps_8) mv3OracleEmpty_sound
abbrev cert_mv3_fn14 := mv3FnSpec_of_sl (ops := mv3FnOps_14) mv3OracleEmpty_sound
abbrev cert_mv3_fn23 := mv3FnSpec_of_sl (ops := mv3FnOps_23) mv3OracleEmpty_sound
abbrev cert_mv3_fn24 := mv3FnSpec_of_sl (ops := mv3FnOps_24) mv3OracleEmpty_sound
abbrev cert_mv3_fn25 := mv3FnSpec_of_sl (ops := mv3FnOps_25) mv3OracleEmpty_sound
abbrev cert_mv3_fn27 := mv3FnSpec_of_sl (ops := mv3FnOps_27) mv3OracleEmpty_sound
abbrev cert_mv3_fn33 := mv3FnSpec_of_sl (ops := mv3FnOps_33) mv3OracleEmpty_sound
abbrev cert_mv3_fn34 := mv3FnSpec_of_sl (ops := mv3FnOps_34) mv3OracleEmpty_sound
abbrev cert_mv3_fn36 := mv3FnSpec_of_sl (ops := mv3FnOps_36) mv3OracleEmpty_sound
abbrev cert_mv3_fn38 := mv3FnSpec_of_sl (ops := mv3FnOps_38) mv3OracleEmpty_sound
abbrev cert_mv3_fn39 := mv3FnSpec_of_sl (ops := mv3FnOps_39) mv3OracleEmpty_sound
abbrev cert_mv3_fn40 := mv3FnSpec_of_sl (ops := mv3FnOps_40) mv3OracleEmpty_sound
abbrev cert_mv3_fn42 := mv3FnSpec_of_sl (ops := mv3FnOps_42) mv3OracleEmpty_sound
abbrev cert_mv3_fn43 := mv3FnSpec_of_sl (ops := mv3FnOps_43) mv3OracleEmpty_sound
abbrev cert_mv3_fn45 := mv3FnSpec_of_sl (ops := mv3FnOps_45) mv3OracleEmpty_sound
abbrev cert_mv3_fn46 := mv3FnSpec_of_sl (ops := mv3FnOps_46) mv3OracleEmpty_sound
abbrev cert_mv3_fn47 := mv3FnSpec_of_cf (ora := fun _ => oracleEmpty) (ops := mv3FnOps_47) (fun _ fn cfg _ _ => oracleSound_empty fn cfg)
abbrev cert_mv3_fn49 := mv3FnSpec_of_cf (ora := fun _ => oracleEmpty) (ops := mv3FnOps_49) (fun _ fn cfg _ _ => oracleSound_empty fn cfg)
abbrev cert_mv3_fn51 := mv3FnSpec_of_sl (ops := mv3FnOps_51) mv3OracleEmpty_sound
abbrev cert_mv3_fn52 := mv3FnSpec_of_sl (ops := mv3FnOps_52) mv3OracleEmpty_sound
abbrev cert_mv3_fn53 := mv3FnSpec_of_sl (ops := mv3FnOps_53) mv3OracleEmpty_sound
abbrev cert_mv3_fn54 := mv3FnSpec_of_sl (ops := mv3FnOps_54) mv3OracleEmpty_sound
abbrev cert_mv3_fn55 := mv3FnSpec_of_sl (ops := mv3FnOps_55) mv3OracleEmpty_sound
abbrev cert_mv3_fn56 := mv3FnSpec_of_sl (ops := mv3FnOps_56) mv3OracleEmpty_sound
abbrev cert_mv3_fn58 := mv3FnSpec_of_sl (ops := mv3FnOps_58) mv3OracleEmpty_sound
abbrev cert_mv3_fn63 := mv3FnSpec_of_cf (ora := fun _ => oracleEmpty) (ops := mv3FnOps_63) (fun _ fn cfg _ _ => oracleSound_empty fn cfg)
abbrev cert_mv3_fn67 := mv3FnSpec_of_sl (ops := mv3FnOps_67) mv3OracleEmpty_sound
abbrev cert_mv3_fn70 := mv3FnSpec_of_sl (ops := mv3FnOps_70) mv3OracleEmpty_sound
abbrev cert_mv3_fn73 := mv3FnSpec_of_cf (ora := fun _ => oracleEmpty) (ops := mv3FnOps_73) (fun _ fn cfg _ _ => oracleSound_empty fn cfg)

/-! ## Level 1 (22 Functions) -/

def mv3OracleL1 (fuel : Nat) : M2CalleeOracle :=
  let oSub := mv3OracleL0 fuel
  let o := oSub
  let o := oracleExtend o mv3FnId_3 (m2ExecSl oSub mv3FnOps_3)
  let o := oracleExtend o mv3FnId_9 (m2ExecSl oSub mv3FnOps_9)
  let o := oracleExtend o mv3FnId_11 (m2ExecSl oSub mv3FnOps_11)
  let o := oracleExtend o mv3FnId_17 (m2ExecSl oSub mv3FnOps_17)
  let o := oracleExtend o mv3FnId_26 (m2ExecSl oSub mv3FnOps_26)
  let o := oracleExtend o mv3FnId_28 (m2ExecSl oSub mv3FnOps_28)
  let o := oracleExtend o mv3FnId_31 (m2ExecSl oSub mv3FnOps_31)
  let o := oracleExtend o mv3FnId_35 (m2ExecSl oSub mv3FnOps_35)
  let o := oracleExtend o mv3FnId_37 (m2ExecSl oSub mv3FnOps_37)
  let o := oracleExtend o mv3FnId_41 (m2ExecSl oSub mv3FnOps_41)
  let o := oracleExtend o mv3FnId_48 (m2ExecSl oSub mv3FnOps_48)
  let o := oracleExtend o mv3FnId_50 (m2ExecSl oSub mv3FnOps_50)
  let o := oracleExtend o mv3FnId_59 (m2ExecSl oSub mv3FnOps_59)
  let o := oracleExtend o mv3FnId_61 (m2ExecCF oSub mv3FnOps_61 fuel)
  let o := oracleExtend o mv3FnId_64 (m2ExecSl oSub mv3FnOps_64)
  let o := oracleExtend o mv3FnId_66 (m2ExecSl oSub mv3FnOps_66)
  let o := oracleExtend o mv3FnId_68 (m2ExecSl oSub mv3FnOps_68)
  let o := oracleExtend o mv3FnId_69 (m2ExecSl oSub mv3FnOps_69)
  let o := oracleExtend o mv3FnId_71 (m2ExecSl oSub mv3FnOps_71)
  let o := oracleExtend o mv3FnId_72 (m2ExecSl oSub mv3FnOps_72)
  let o := oracleExtend o mv3FnId_74 (m2ExecCF oSub mv3FnOps_74 fuel)
  oracleExtend o mv3FnId_77 (m2ExecSl oSub mv3FnOps_77)

theorem mv3OracleL1_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasMiniVmV3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (mv3OracleL1 fuel) := by
  have hSub := mv3OracleL0_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg hSub hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_3) decode_mv3FnBody_3
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_9) decode_mv3FnBody_9
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_11) decode_mv3FnBody_11
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_17) decode_mv3FnBody_17
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_26) decode_mv3FnBody_26
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_28) decode_mv3FnBody_28
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_31) decode_mv3FnBody_31
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_35) decode_mv3FnBody_35
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_37) decode_mv3FnBody_37
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_41) decode_mv3FnBody_41
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_48) decode_mv3FnBody_48
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_50) decode_mv3FnBody_50
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_59) decode_mv3FnBody_59
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_61) decode_mv3FnBody_61
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_64) decode_mv3FnBody_64
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_66) decode_mv3FnBody_66
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_68) decode_mv3FnBody_68
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_69) decode_mv3FnBody_69
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_71) decode_mv3FnBody_71
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_72) decode_mv3FnBody_72
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_74) decode_mv3FnBody_74
  exact oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_77) decode_mv3FnBody_77

abbrev cert_mv3_fn3 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_3) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn9 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_9) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn11 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_11) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn17 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_17) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn26 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_26) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn28 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_28) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn31 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_31) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn35 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_35) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn37 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_37) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn41 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_41) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn48 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_48) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn50 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_50) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn59 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_59) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn61 := mv3FnSpec_of_cf (ora := mv3OracleL0) (ops := mv3FnOps_61) mv3OracleL0_sound
abbrev cert_mv3_fn64 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_64) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn66 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_66) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn68 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_68) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn69 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_69) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn71 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_71) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn72 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_72) (mv3OracleL0_sound fuel)
abbrev cert_mv3_fn74 := mv3FnSpec_of_cf (ora := mv3OracleL0) (ops := mv3FnOps_74) mv3OracleL0_sound
abbrev cert_mv3_fn77 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_77) (mv3OracleL0_sound fuel)

/-! ## Level 2 (18 Functions) -/

def mv3OracleL2 (fuel : Nat) : M2CalleeOracle :=
  let oSub := mv3OracleL1 fuel
  let o := oSub
  let o := oracleExtend o mv3FnId_1 (m2ExecCF oSub mv3FnOps_1 fuel)
  let o := oracleExtend o mv3FnId_12 (m2ExecSl oSub mv3FnOps_12)
  let o := oracleExtend o mv3FnId_19 (m2ExecSl oSub mv3FnOps_19)
  let o := oracleExtend o mv3FnId_22 (m2ExecCF oSub mv3FnOps_22 fuel)
  let o := oracleExtend o mv3FnId_29 (m2ExecCF oSub mv3FnOps_29 fuel)
  let o := oracleExtend o mv3FnId_44 (m2ExecCF oSub mv3FnOps_44 fuel)
  let o := oracleExtend o mv3FnId_57 (m2ExecCF oSub mv3FnOps_57 fuel)
  let o := oracleExtend o mv3FnId_60 (m2ExecSl oSub mv3FnOps_60)
  let o := oracleExtend o mv3FnId_62 (m2ExecSl oSub mv3FnOps_62)
  let o := oracleExtend o mv3FnId_65 (m2ExecSl oSub mv3FnOps_65)
  let o := oracleExtend o mv3FnId_75 (m2ExecSl oSub mv3FnOps_75)
  let o := oracleExtend o mv3FnId_78 (m2ExecCF oSub mv3FnOps_78 fuel)
  let o := oracleExtend o mv3FnId_79 (m2ExecCF oSub mv3FnOps_79 fuel)
  let o := oracleExtend o mv3FnId_80 (m2ExecCF oSub mv3FnOps_80 fuel)
  let o := oracleExtend o mv3FnId_81 (m2ExecCF oSub mv3FnOps_81 fuel)
  let o := oracleExtend o mv3FnId_82 (m2ExecCF oSub mv3FnOps_82 fuel)
  let o := oracleExtend o mv3FnId_84 (m2ExecSl oSub mv3FnOps_84)
  oracleExtend o mv3FnId_86 (m2ExecCF oSub mv3FnOps_86 fuel)

theorem mv3OracleL2_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasMiniVmV3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (mv3OracleL2 fuel) := by
  have hSub := mv3OracleL1_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_cf hcfg hSub hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_1) decode_mv3FnBody_1
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_12) decode_mv3FnBody_12
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_19) decode_mv3FnBody_19
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_22) decode_mv3FnBody_22
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_29) decode_mv3FnBody_29
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_44) decode_mv3FnBody_44
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_57) decode_mv3FnBody_57
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_60) decode_mv3FnBody_60
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_62) decode_mv3FnBody_62
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_65) decode_mv3FnBody_65
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_75) decode_mv3FnBody_75
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_78) decode_mv3FnBody_78
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_79) decode_mv3FnBody_79
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_80) decode_mv3FnBody_80
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_81) decode_mv3FnBody_81
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_82) decode_mv3FnBody_82
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_84) decode_mv3FnBody_84
  exact oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_86) decode_mv3FnBody_86

abbrev cert_mv3_fn1 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_1) mv3OracleL1_sound
abbrev cert_mv3_fn12 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_12) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn19 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_19) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn22 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_22) mv3OracleL1_sound
abbrev cert_mv3_fn29 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_29) mv3OracleL1_sound
abbrev cert_mv3_fn44 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_44) mv3OracleL1_sound
abbrev cert_mv3_fn57 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_57) mv3OracleL1_sound
abbrev cert_mv3_fn60 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_60) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn62 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_62) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn65 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_65) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn75 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_75) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn78 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_78) mv3OracleL1_sound
abbrev cert_mv3_fn79 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_79) mv3OracleL1_sound
abbrev cert_mv3_fn80 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_80) mv3OracleL1_sound
abbrev cert_mv3_fn81 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_81) mv3OracleL1_sound
abbrev cert_mv3_fn82 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_82) mv3OracleL1_sound
abbrev cert_mv3_fn84 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_84) (mv3OracleL1_sound fuel)
abbrev cert_mv3_fn86 := mv3FnSpec_of_cf (ora := mv3OracleL1) (ops := mv3FnOps_86) mv3OracleL1_sound

/-! ## Level 3 (14 Functions) -/

def mv3OracleL3 (fuel : Nat) : M2CalleeOracle :=
  let oSub := mv3OracleL2 fuel
  let o := oSub
  let o := oracleExtend o mv3FnId_2 (m2ExecSl oSub mv3FnOps_2)
  let o := oracleExtend o mv3FnId_4 (m2ExecSl oSub mv3FnOps_4)
  let o := oracleExtend o mv3FnId_7 (m2ExecSl oSub mv3FnOps_7)
  let o := oracleExtend o mv3FnId_10 (m2ExecSl oSub mv3FnOps_10)
  let o := oracleExtend o mv3FnId_13 (m2ExecSl oSub mv3FnOps_13)
  let o := oracleExtend o mv3FnId_16 (m2ExecSl oSub mv3FnOps_16)
  let o := oracleExtend o mv3FnId_18 (m2ExecSl oSub mv3FnOps_18)
  let o := oracleExtend o mv3FnId_20 (m2ExecSl oSub mv3FnOps_20)
  let o := oracleExtend o mv3FnId_21 (m2ExecSl oSub mv3FnOps_21)
  let o := oracleExtend o mv3FnId_30 (m2ExecSl oSub mv3FnOps_30)
  let o := oracleExtend o mv3FnId_32 (m2ExecSl oSub mv3FnOps_32)
  let o := oracleExtend o mv3FnId_76 (m2ExecCF oSub mv3FnOps_76 fuel)
  let o := oracleExtend o mv3FnId_85 (m2ExecCF oSub mv3FnOps_85 fuel)
  oracleExtend o mv3FnId_89 (m2ExecCF oSub mv3FnOps_89 fuel)

theorem mv3OracleL3_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasMiniVmV3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (mv3OracleL3 fuel) := by
  have hSub := mv3OracleL2_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg hSub hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_2) decode_mv3FnBody_2
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_4) decode_mv3FnBody_4
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_7) decode_mv3FnBody_7
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_10) decode_mv3FnBody_10
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_13) decode_mv3FnBody_13
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_16) decode_mv3FnBody_16
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_18) decode_mv3FnBody_18
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_20) decode_mv3FnBody_20
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_21) decode_mv3FnBody_21
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_30) decode_mv3FnBody_30
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_32) decode_mv3FnBody_32
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_76) decode_mv3FnBody_76
  have h := oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_85) decode_mv3FnBody_85
  exact oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_89) decode_mv3FnBody_89

abbrev cert_mv3_fn2 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_2) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn4 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_4) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn7 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_7) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn10 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_10) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn13 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_13) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn16 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_16) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn18 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_18) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn20 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_20) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn21 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_21) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn30 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_30) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn32 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_32) (mv3OracleL2_sound fuel)
abbrev cert_mv3_fn76 := mv3FnSpec_of_cf (ora := mv3OracleL2) (ops := mv3FnOps_76) mv3OracleL2_sound
abbrev cert_mv3_fn85 := mv3FnSpec_of_cf (ora := mv3OracleL2) (ops := mv3FnOps_85) mv3OracleL2_sound
abbrev cert_mv3_fn89 := mv3FnSpec_of_cf (ora := mv3OracleL2) (ops := mv3FnOps_89) mv3OracleL2_sound

/-! ## Level 4 (3 Functions) -/

def mv3OracleL4 (fuel : Nat) : M2CalleeOracle :=
  let oSub := mv3OracleL3 fuel
  let o := oSub
  let o := oracleExtend o mv3FnId_5 (m2ExecSl oSub mv3FnOps_5)
  let o := oracleExtend o mv3FnId_15 (m2ExecSl oSub mv3FnOps_15)
  oracleExtend o mv3FnId_87 (m2ExecCF oSub mv3FnOps_87 fuel)

theorem mv3OracleL4_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasMiniVmV3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (mv3OracleL4 fuel) := by
  have hSub := mv3OracleL3_sound fuel fn cfg htbl hcfg
  have h := oracleSound_extend_sl hcfg hSub hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_5) decode_mv3FnBody_5
  have h := oracleSound_extend_sl hcfg h hSub (mv3FnLookup_of_hasTable htbl mv3FnLookup_15) decode_mv3FnBody_15
  exact oracleSound_extend_cf hcfg h hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_87) decode_mv3FnBody_87

abbrev cert_mv3_fn5 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_5) (mv3OracleL3_sound fuel)
abbrev cert_mv3_fn15 (fuel : Nat) := mv3FnSpec_of_sl (ops := mv3FnOps_15) (mv3OracleL3_sound fuel)
abbrev cert_mv3_fn87 := mv3FnSpec_of_cf (ora := mv3OracleL3) (ops := mv3FnOps_87) mv3OracleL3_sound

/-! ## Level 5 (1 Functions) -/

def mv3OracleL5 (fuel : Nat) : M2CalleeOracle :=
  let oSub := mv3OracleL4 fuel
  let o := oSub
  oracleExtend o mv3FnId_83 (m2ExecCF oSub mv3FnOps_83 fuel)

theorem mv3OracleL5_sound (fuel : Nat) (fn : List (ByteArray × ByteArray)) (cfg : VmConfig)
    (htbl : HasMiniVmV3Table fn) (hcfg : OkCfg cfg) :
    OracleSound fn cfg (mv3OracleL5 fuel) := by
  have hSub := mv3OracleL4_sound fuel fn cfg htbl hcfg
  exact oracleSound_extend_cf hcfg hSub hSub fuel (mv3FnLookup_of_hasTable htbl mv3FnLookup_83) decode_mv3FnBody_83

abbrev cert_mv3_fn83 := mv3FnSpec_of_cf (ora := mv3OracleL4) (ops := mv3FnOps_83) mv3OracleL4_sound

/-! ## Level 6 (1 Functions) -/

abbrev cert_mv3_fn88 := mv3FnSpec_of_cf (ora := mv3OracleL5) (ops := mv3FnOps_88) mv3OracleL5_sound

-- Semantic aliases for key orchestrators and top-level roles
abbrev cert_mv3_EVAL_AIR := cert_mv3_fn83
abbrev cert_mv3_EVAL_W0 := cert_mv3_fn85
abbrev cert_mv3_ROLE_HEAD := cert_mv3_fn87
abbrev cert_mv3_ROLE_CODE := cert_mv3_fn88
abbrev cert_mv3_ROLE_T0 := cert_mv3_fn89

end CashVM.MiniVmV3Cert
