import CashVM.MiniVmV3CertCore
import CashVM.MiniVmV2CertAirMacros
import CashVM.MiniVmV2CertEqShift

/-!
# CashVM.MiniVmV3CertAirHelpers

Pure-kernel CashVM semantic certifications for all **48 helper `OP_DEFINE` functions**
in the call cone of shipped `minivm-v3/code/blob1.hex` `EVAL_AIR` (`fn83`, 985 ops)
and the `ROLE_HEAD` (`fn87`) 22-digit-check loop:

- **16 byte-exact matches** to already-certified `WhirD13` / `WhirD13V2` / `MiniVmV2` primitives
- **11 closed `OP_INVOKE`-bisimulation transports** from `MiniVmV2`
- **Core v3 primitives & unreduced-input extensions** (`SUBE` with `+2P`, `MUL_MOD_P`,
  `PACK17_HORNER_PART`, `COLSK`, `CUPK`, `FOLD17`, generalized `MULE_unred`, `MULE_PK_unred`,
  `EXPAND_EQ`, `EXP_TO_BLOB`, `AIR_STATE_LOOP`)
- **12 straight-line outlined AIR macros** (`fn2`, `fn4`, `fn5`, `fn10`, `fn13`, `fn15`,
  `fn16`, `fn18`, `fn19`, `fn20`, `fn21`, `fn32`).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Bisim CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 0: Fast `mv3` Lookup & Encoding Helpers -/

theorem mv3_enc_small (n : Nat) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
  all_goals
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
              n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem mv3_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup miniVmV3_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact mv3FnLookup_of_hasTable htbl hlk

theorem mv3_pBytes_eq : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes PNat [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_2pBytes_eq : ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] = encodeScriptNum (2 * P) := by
  change ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] = encodeScriptNum (Int.ofNat (2 * PNat))
  exact (encodeScriptNum_of_pos_bytes (2 * PNat) [0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] _
    (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_136 : ByteArray.mk #[0x88, 0x00] = encodeScriptNum (Int.ofNat 136) :=
  (encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_85 : ByteArray.mk #[0x55] = encodeScriptNum (Int.ofNat 85) :=
  (encodeScriptNum_of_pos_bytes 85 [0x55] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem mv3_fitsNum_P : FitsNum P :=
  fitsNum_of_nonneg_lt (bound := P + 1) (by decide) (by decide) (by decide)

theorem mv3_fitsNum_2P : FitsNum (2 * P) :=
  fitsNum_of_nonneg_lt (bound := 2 * P + 1) (by decide) (by decide) (by decide)

/-! ## Section 1: 16 Byte-Exact `OP_DEFINE` Reuses (`mv3FnOps_k = ...`) -/

private theorem ops_eq_of_body_eq {b1 b2 : ByteArray} {o1 o2 : Array Opcode}
    (hb : b1 = b2) (hd1 : decodeBytecode b1 = some o1) (hd2 : decodeBytecode b2 = some o2) :
    o1 = o2 :=
  Option.some.inj (hd1.symm.trans (hb ▸ hd2))

set_option maxRecDepth 80000 in
theorem mv3_ops_6_eq  : mv3FnOps_6  = v2FnOps_74  := ops_eq_of_body_eq (by decide) decode_mv3FnBody_6  decode_mv2FnBody_44
set_option maxRecDepth 80000 in
theorem mv3_ops_8_eq  : mv3FnOps_8  = fnOps_23    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_8  decode_mv2FnBody_23
set_option maxRecDepth 80000 in
theorem mv3_ops_23_eq : mv3FnOps_23 = v2FnOps_7   := ops_eq_of_body_eq (by decide) decode_mv3FnBody_23 decode_mv2FnBody_14
set_option maxRecDepth 80000 in
theorem mv3_ops_24_eq : mv3FnOps_24 = mv2FnOps_27 := ops_eq_of_body_eq (by decide) decode_mv3FnBody_24 decode_mv2FnBody_27
set_option maxRecDepth 80000 in
theorem mv3_ops_25_eq : mv3FnOps_25 = fnOps_17    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_25 decode_mv2FnBody_15
set_option maxRecDepth 80000 in
theorem mv3_ops_36_eq : mv3FnOps_36 = fnOps_28    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_36 decode_mv2FnBody_66
set_option maxRecDepth 80000 in
theorem mv3_ops_38_eq : mv3FnOps_38 = fnOps_2     := ops_eq_of_body_eq (by decide) decode_mv3FnBody_38 decode_mv2FnBody_2
set_option maxRecDepth 80000 in
theorem mv3_ops_40_eq : mv3FnOps_40 = fnOps_29    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_40 decode_mv2FnBody_18
set_option maxRecDepth 80000 in
theorem mv3_ops_42_eq : mv3FnOps_42 = v2FnOps_5   := ops_eq_of_body_eq (by decide) decode_mv3FnBody_42 decode_mv2FnBody_7
set_option maxRecDepth 80000 in
theorem mv3_ops_43_eq : mv3FnOps_43 = v2FnOps_2   := ops_eq_of_body_eq (by decide) decode_mv3FnBody_43 decode_mv2FnBody_3
set_option maxRecDepth 80000 in
theorem mv3_ops_53_eq : mv3FnOps_53 = fnOps_14    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_53 decode_mv2FnBody_11
set_option maxRecDepth 80000 in
theorem mv3_ops_54_eq : mv3FnOps_54 = fnOps_8     := ops_eq_of_body_eq (by decide) decode_mv3FnBody_54 decode_mv2FnBody_17
set_option maxRecDepth 80000 in
theorem mv3_ops_55_eq : mv3FnOps_55 = fnOps_75    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_55 decode_mv2FnBody_71
set_option maxRecDepth 80000 in
theorem mv3_ops_56_eq : mv3FnOps_56 = fnOps_15    := ops_eq_of_body_eq (by decide) decode_mv3FnBody_56 decode_mv2FnBody_59
set_option maxRecDepth 80000 in
theorem mv3_ops_58_eq : mv3FnOps_58 = v2FnOps_4   := ops_eq_of_body_eq (by decide) decode_mv3FnBody_58 decode_mv2FnBody_9
set_option maxRecDepth 80000 in
theorem mv3_ops_73_eq : mv3FnOps_73 = v2FnOps_32  := ops_eq_of_body_eq (by decide) decode_mv3FnBody_73 decode_mv2FnBody_63

-- Direct FnSpec re-exports over `mv3FnOps_k` for the key byte-exact functions
theorem cert_mv3_fn24_ADD_MOD_P_ROT2 :
    FnSpec mv3FnOps_24 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : Int) (x y : ByteArray) (rest : List ByteArray),
        FitsNum a ∧ FitsNum b ∧ FitsNum (a + b) ∧ FitsNum (Int.tmod (a + b) P) ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: x :: y :: rest ∧
        sout = x :: y :: encodeScriptNum (Int.tmod (a + b) P) :: rest) := by
  rw [mv3_ops_24_eq]; exact cert_mv2_fn27_ADD_MOD_P_ROT2

theorem cert_mv3_fn36_MULE_PK :
    FnSpec mv3FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 a) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul a b)) :: rest) := by
  rw [mv3_ops_36_eq]; exact cert_mv2_fn66_MULE_PK

theorem cert_mv3_fn38_ADDE :
    FnSpec mv3FnOps_38 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 16 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.add a b).c2 ::
               encodeScriptNum (EF3.add a b).c1 ::
               encodeScriptNum (EF3.add a b).c0 :: rest) := by
  rw [mv3_ops_38_eq]; exact cert_mv2_fn2_ADDE

theorem cert_mv3_fn40_MULF :
    FnSpec mv3FnOps_40 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 15 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (s : Int) (rest : List ByteArray),
        a.canonical ∧ FpCanon s ∧
        sin = encodeScriptNum s :: encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.scale a s).c2 ::
               encodeScriptNum (EF3.scale a s).c1 ::
               encodeScriptNum (EF3.scale a s).c0 :: rest) := by
  rw [mv3_ops_40_eq]; exact cert_mv2_fn18_MULF

theorem cert_mv3_fn42_UNP_EF :
    FnSpec mv3FnOps_42 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧ (decodeEF3_24 bs).canonical ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  rw [mv3_ops_42_eq]; exact cert_mv2_fn7_UNP_EF

theorem cert_mv3_fn43_PK_EF :
    FnSpec mv3FnOps_43 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 20 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeEF3_24 a :: rest) := by
  rw [mv3_ops_43_eq]; exact cert_mv2_fn3_PK_EF

theorem cert_mv3_fn53_MUL_COL17_PK :
    FnSpec mv3FnOps_53 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 27 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (x0 x1 x2 : Nat) (rest : List ByteArray),
        a.canonical ∧ x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let x : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let b : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        sin = encodeScriptNum x ::
              encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest ∧
        sout = encodeScriptNum (mulCol17Pk (colsk a) b) :: rest) := by
  rw [mv3_ops_53_eq]; exact cert_mv2_fn11_MUL_COL17_PK

theorem cert_mv3_fn54_CANON17 :
    FnSpec mv3FnOps_54 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 : Nat) (rest : List ByteArray),
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let x : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let res : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        sin = encodeScriptNum x :: rest ∧
        sout = encodeScriptNum (pack17 res) :: rest) := by
  rw [mv3_ops_54_eq]; exact cert_mv2_fn17_CANON17

theorem cert_mv3_fn55_MUL_COL17_CANON_packed :
    FnSpec mv3FnOps_55 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 44 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (w : Int) (rest : List ByteArray),
        a.canonical ∧ PackedBound (42 * PNat) w ∧
        sin = encodeScriptNum w ::
              encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul a (unpack17 w))) :: rest) := by
  rw [mv3_ops_55_eq]; exact cert_mv2_fn71_MUL_COL17_CANON_packed

theorem cert_mv3_fn58_UNPK_SK :
    FnSpec mv3FnOps_58 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 19 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x0 x1 x2 : Nat) (rest : List ByteArray),
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let x : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        sin = encodeScriptNum x :: rest ∧
        sout = encodeScriptNum (Int.ofNat x2 % P) ::
               encodeScriptNum (Int.ofNat x1 % P) ::
               encodeScriptNum (Int.ofNat x0 % P) :: rest) := by
  rw [mv3_ops_58_eq]; exact cert_mv2_fn9_UNPK_SK

theorem cert_mv3_fn73_UNP_FWD_PK :
    FnSpec mv3FnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (chunks : List ByteArray) (rest : List ByteArray),
        chunks ≠ [] ∧ (∀ b ∈ chunks, b.size = 24) ∧ 24 * chunks.length ≤ 10000 ∧
        cost = 2 + 24 * chunks.length ∧
        sin = concatBytes chunks :: rest ∧
        sout = chunks.reverse.map (fun b => encodeScriptNum (pack17 (decodeEF3_24 b))) ++ rest) := by
  rw [mv3_ops_73_eq]; exact cert_mv2_fn63_PK24_HEAD_LOOP

/-! ## Section 2: Closed 27-Function `mv2 → mv3` `OP_INVOKE` Bisimulation -/

def mv3AirBisimIdMap : List (ByteArray × ByteArray) := [
  (ByteArray.mk #[0x0e], ByteArray.mk #[0x10]), -- mv2_14 -> mv3_23 (UNP_U64_RAW)
  (ByteArray.mk #[0x0f], ByteArray.mk #[0x1b]), -- mv2_15 -> mv3_25 (P_CONST)
  (ByteArray.mk #[0x17], ByteArray.mk #[0x1d]), -- mv2_23 -> mv3_8  (SLICE_24)
  (ByteArray.mk #[0x02], ByteArray.mk #[0x02]), -- mv2_2  -> mv3_38 (ADDE)
  (ByteArray.mk #[0x03], ByteArray.mk #[0x04]), -- mv2_3  -> mv3_43 (PK_EF)
  (ByteArray.mk #[0x07], ByteArray.mk #[0x09]), -- mv2_7  -> mv3_42 (UNP_EF)
  (ByteArray.mk #[0x09], ByteArray.mk #[0x07]), -- mv2_9  -> mv3_58 (UNPK_SK)
  (ByteArray.mk #[0x0b], ByteArray.mk #[0x0a]), -- mv2_11 -> mv3_53 (MUL_COL17_PK)
  (ByteArray.mk #[0x11], ByteArray.mk #[0x19]), -- mv2_17 -> mv3_54 (CANON17)
  (ByteArray.mk #[0x12], ByteArray.mk #[0x15]), -- mv2_18 -> mv3_40 (MULF)
  (ByteArray.mk #[0x1b], ByteArray.mk #[0x26]), -- mv2_27 -> mv3_24 (ADD_MOD_P_ROT2)
  (ByteArray.mk #[0x2c], ByteArray.mk #[0x38]), -- mv2_44 -> mv3_6  (ALT_DRAIN_SENTINEL)
  (ByteArray.mk #[0x3b], ByteArray.mk #[0x0e]), -- mv2_59 -> mv3_56 (P_PK)
  (ByteArray.mk #[0x3f], ByteArray.mk #[0x45]), -- mv2_63 -> mv3_73 (UNP_FWD_PK)
  (ByteArray.mk #[0x42], ByteArray.mk #[0x03]), -- mv2_66 -> mv3_36 (MULE_PK)
  (ByteArray.mk #[0x47], ByteArray.mk #[0x4e]), -- mv2_71 -> mv3_55 (MUL_COL17_CANON)
  (ByteArray.mk #[0x04], ByteArray.mk #[0x08]), -- mv2_4  -> mv3_64 (UNPF_FAST)
  (ByteArray.empty,      ByteArray.empty),      -- mv2_0  -> mv3_65 (GET_EF)
  (ByteArray.mk #[0x01], ByteArray.mk #[0x01]), -- mv2_1  -> mv3_35 (MULE)
  (ByteArray.mk #[0x0d], ByteArray.mk #[0x2f]), -- mv2_13 -> mv3_37 (SQE)
  (ByteArray.mk #[0x06], ByteArray.mk #[0x0f]), -- mv2_6  -> mv3_66 (ONE_M)
  (ByteArray.mk #[0x08], ByteArray.mk #[0x0b]), -- mv2_8  -> mv3_77 (ACC_STEP)
  (ByteArray.mk #[0x25], ByteArray.mk #[0x46]), -- mv2_37 -> mv3_75 (BOOL_CHK)
  (ByteArray.mk #[0x2f], ByteArray.mk #[0x3b]), -- mv2_47 -> mv3_11 (UNP_3X_U64_ALT)
  (ByteArray.mk #[0x40], ByteArray.mk #[0x47]), -- mv2_64 -> mv3_78 (DOT_EF_8)
  (ByteArray.mk #[0x38], ByteArray.mk #[0x42]), -- mv2_56 -> mv3_22 (AIR_HORNER_BIT)
  (ByteArray.mk #[0x1c], ByteArray.mk #[0x2e])  -- mv2_28 -> mv3_30 (AIR_ACC_ISZOP)
]

inductive Mv3AirBisimRel : Array Opcode → Array Opcode → Prop where
  | p_23 : Mv3AirBisimRel v2FnOps_7   mv3FnOps_23
  | p_25 : Mv3AirBisimRel fnOps_17    mv3FnOps_25
  | p_8  : Mv3AirBisimRel fnOps_23    mv3FnOps_8
  | p_38 : Mv3AirBisimRel fnOps_2     mv3FnOps_38
  | p_43 : Mv3AirBisimRel v2FnOps_2   mv3FnOps_43
  | p_42 : Mv3AirBisimRel v2FnOps_5   mv3FnOps_42
  | p_58 : Mv3AirBisimRel v2FnOps_4   mv3FnOps_58
  | p_53 : Mv3AirBisimRel fnOps_14    mv3FnOps_53
  | p_54 : Mv3AirBisimRel fnOps_8     mv3FnOps_54
  | p_40 : Mv3AirBisimRel fnOps_29    mv3FnOps_40
  | p_24 : Mv3AirBisimRel mv2FnOps_27 mv3FnOps_24
  | p_6  : Mv3AirBisimRel v2FnOps_74  mv3FnOps_6
  | p_56 : Mv3AirBisimRel fnOps_15    mv3FnOps_56
  | p_73 : Mv3AirBisimRel v2FnOps_32  mv3FnOps_73
  | p_36 : Mv3AirBisimRel fnOps_28    mv3FnOps_36
  | p_55 : Mv3AirBisimRel fnOps_75    mv3FnOps_55
  | p_64 : Mv3AirBisimRel mv2FnOps_4  mv3FnOps_64
  | p_65 : Mv3AirBisimRel mv2FnOps_0  mv3FnOps_65
  | p_35 : Mv3AirBisimRel mv2FnOps_1  mv3FnOps_35
  | p_37 : Mv3AirBisimRel mv2FnOps_13 mv3FnOps_37
  | p_66 : Mv3AirBisimRel mv2FnOps_6  mv3FnOps_66
  | p_77 : Mv3AirBisimRel mv2FnOps_8  mv3FnOps_77
  | p_75 : Mv3AirBisimRel mv2FnOps_37 mv3FnOps_75
  | p_11 : Mv3AirBisimRel mv2FnOps_47 mv3FnOps_11
  | p_78 : Mv3AirBisimRel mv2FnOps_64 mv3FnOps_78
  | p_22 : Mv3AirBisimRel mv2FnOps_56 mv3FnOps_22
  | p_30 : Mv3AirBisimRel mv2FnOps_28 mv3FnOps_30

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
private theorem mv3AirBisimRel_remap :
    ∀ (ops1 ops2 : Array Opcode), Mv3AirBisimRel ops1 ops2 → OpsRemapInv mv3AirBisimIdMap ops1 ops2 := by
  intro ops1 ops2 h
  cases h <;> exact checkOpsRemapList_sound (by decide)

private theorem mv3AirBisimMap_ok {fn : List (ByteArray × ByteArray)} (htbl : HasMiniVmV3Table fn) :
    ∀ id1 id2, (id1, id2) ∈ mv3AirBisimIdMap →
      ∃ b1 b2 o1 o2,
        fnLookup miniVmV2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        Mv3AirBisimRel o1 o2 := by
  intro k1 k2 hmem
  simp only [mv3AirBisimIdMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨mv2FnBody_14, mv3FnBody_23, v2FnOps_7,   mv3FnOps_23, mv2FnLookup_14, decode_mv2FnBody_14, mv3FnLookup_of_hasTable htbl mv3FnLookup_23, decode_mv3FnBody_23, .p_23⟩
  · exact ⟨mv2FnBody_15, mv3FnBody_25, fnOps_17,    mv3FnOps_25, mv2FnLookup_15, decode_mv2FnBody_15, mv3FnLookup_of_hasTable htbl mv3FnLookup_25, decode_mv3FnBody_25, .p_25⟩
  · exact ⟨mv2FnBody_23, mv3FnBody_8,  fnOps_23,    mv3FnOps_8,  mv2FnLookup_23, decode_mv2FnBody_23, mv3FnLookup_of_hasTable htbl mv3FnLookup_8,  decode_mv3FnBody_8,  .p_8⟩
  · exact ⟨mv2FnBody_2,  mv3FnBody_38, fnOps_2,     mv3FnOps_38, mv2FnLookup_2,  decode_mv2FnBody_2,  mv3FnLookup_of_hasTable htbl mv3FnLookup_38, decode_mv3FnBody_38, .p_38⟩
  · exact ⟨mv2FnBody_3,  mv3FnBody_43, v2FnOps_2,   mv3FnOps_43, mv2FnLookup_3,  decode_mv2FnBody_3,  mv3FnLookup_of_hasTable htbl mv3FnLookup_43, decode_mv3FnBody_43, .p_43⟩
  · exact ⟨mv2FnBody_7,  mv3FnBody_42, v2FnOps_5,   mv3FnOps_42, mv2FnLookup_7,  decode_mv2FnBody_7,  mv3FnLookup_of_hasTable htbl mv3FnLookup_42, decode_mv3FnBody_42, .p_42⟩
  · exact ⟨mv2FnBody_9,  mv3FnBody_58, v2FnOps_4,   mv3FnOps_58, mv2FnLookup_9,  decode_mv2FnBody_9,  mv3FnLookup_of_hasTable htbl mv3FnLookup_58, decode_mv3FnBody_58, .p_58⟩
  · exact ⟨mv2FnBody_11, mv3FnBody_53, fnOps_14,    mv3FnOps_53, mv2FnLookup_11, decode_mv2FnBody_11, mv3FnLookup_of_hasTable htbl mv3FnLookup_53, decode_mv3FnBody_53, .p_53⟩
  · exact ⟨mv2FnBody_17, mv3FnBody_54, fnOps_8,     mv3FnOps_54, mv2FnLookup_17, decode_mv2FnBody_17, mv3FnLookup_of_hasTable htbl mv3FnLookup_54, decode_mv3FnBody_54, .p_54⟩
  · exact ⟨mv2FnBody_18, mv3FnBody_40, fnOps_29,    mv3FnOps_40, mv2FnLookup_18, decode_mv2FnBody_18, mv3FnLookup_of_hasTable htbl mv3FnLookup_40, decode_mv3FnBody_40, .p_40⟩
  · exact ⟨mv2FnBody_27, mv3FnBody_24, mv2FnOps_27, mv3FnOps_24, mv2FnLookup_27, decode_mv2FnBody_27, mv3FnLookup_of_hasTable htbl mv3FnLookup_24, decode_mv3FnBody_24, .p_24⟩
  · exact ⟨mv2FnBody_44, mv3FnBody_6,  v2FnOps_74,  mv3FnOps_6,  mv2FnLookup_44, decode_mv2FnBody_44, mv3FnLookup_of_hasTable htbl mv3FnLookup_6,  decode_mv3FnBody_6,  .p_6⟩
  · exact ⟨mv2FnBody_59, mv3FnBody_56, fnOps_15,    mv3FnOps_56, mv2FnLookup_59, decode_mv2FnBody_59, mv3FnLookup_of_hasTable htbl mv3FnLookup_56, decode_mv3FnBody_56, .p_56⟩
  · exact ⟨mv2FnBody_63, mv3FnBody_73, v2FnOps_32,  mv3FnOps_73, mv2FnLookup_63, decode_mv2FnBody_63, mv3FnLookup_of_hasTable htbl mv3FnLookup_73, decode_mv3FnBody_73, .p_73⟩
  · exact ⟨mv2FnBody_66, mv3FnBody_36, fnOps_28,    mv3FnOps_36, mv2FnLookup_66, decode_mv2FnBody_66, mv3FnLookup_of_hasTable htbl mv3FnLookup_36, decode_mv3FnBody_36, .p_36⟩
  · exact ⟨mv2FnBody_71, mv3FnBody_55, fnOps_75,    mv3FnOps_55, mv2FnLookup_71, decode_mv2FnBody_71, mv3FnLookup_of_hasTable htbl mv3FnLookup_55, decode_mv3FnBody_55, .p_55⟩
  · exact ⟨mv2FnBody_4,  mv3FnBody_64, mv2FnOps_4,  mv3FnOps_64, mv2FnLookup_4,  decode_mv2FnBody_4,  mv3FnLookup_of_hasTable htbl mv3FnLookup_64, decode_mv3FnBody_64, .p_64⟩
  · exact ⟨mv2FnBody_0,  mv3FnBody_65, mv2FnOps_0,  mv3FnOps_65, mv2FnLookup_0,  decode_mv2FnBody_0,  mv3FnLookup_of_hasTable htbl mv3FnLookup_65, decode_mv3FnBody_65, .p_65⟩
  · exact ⟨mv2FnBody_1,  mv3FnBody_35, mv2FnOps_1,  mv3FnOps_35, mv2FnLookup_1,  decode_mv2FnBody_1,  mv3FnLookup_of_hasTable htbl mv3FnLookup_35, decode_mv3FnBody_35, .p_35⟩
  · exact ⟨mv2FnBody_13, mv3FnBody_37, mv2FnOps_13, mv3FnOps_37, mv2FnLookup_13, decode_mv2FnBody_13, mv3FnLookup_of_hasTable htbl mv3FnLookup_37, decode_mv3FnBody_37, .p_37⟩
  · exact ⟨mv2FnBody_6,  mv3FnBody_66, mv2FnOps_6,  mv3FnOps_66, mv2FnLookup_6,  decode_mv2FnBody_6,  mv3FnLookup_of_hasTable htbl mv3FnLookup_66, decode_mv3FnBody_66, .p_66⟩
  · exact ⟨mv2FnBody_8,  mv3FnBody_77, mv2FnOps_8,  mv3FnOps_77, mv2FnLookup_8,  decode_mv2FnBody_8,  mv3FnLookup_of_hasTable htbl mv3FnLookup_77, decode_mv3FnBody_77, .p_77⟩
  · exact ⟨mv2FnBody_37, mv3FnBody_75, mv2FnOps_37, mv3FnOps_75, mv2FnLookup_37, decode_mv2FnBody_37, mv3FnLookup_of_hasTable htbl mv3FnLookup_75, decode_mv3FnBody_75, .p_75⟩
  · exact ⟨mv2FnBody_47, mv3FnBody_11, mv2FnOps_47, mv3FnOps_11, mv2FnLookup_47, decode_mv2FnBody_47, mv3FnLookup_of_hasTable htbl mv3FnLookup_11, decode_mv3FnBody_11, .p_11⟩
  · exact ⟨mv2FnBody_64, mv3FnBody_78, mv2FnOps_64, mv3FnOps_78, mv2FnLookup_64, decode_mv2FnBody_64, mv3FnLookup_of_hasTable htbl mv3FnLookup_78, decode_mv3FnBody_78, .p_78⟩
  · exact ⟨mv2FnBody_56, mv3FnBody_22, mv2FnOps_56, mv3FnOps_22, mv2FnLookup_56, decode_mv2FnBody_56, mv3FnLookup_of_hasTable htbl mv3FnLookup_22, decode_mv3FnBody_22, .p_22⟩
  · exact ⟨mv2FnBody_28, mv3FnBody_30, mv2FnOps_28, mv3FnOps_30, mv2FnLookup_28, decode_mv2FnBody_28, mv3FnLookup_of_hasTable htbl mv3FnLookup_30, decode_mv3FnBody_30, .p_30⟩

theorem transport_mv3_air_bisim {mv2Ops mv3Ops : Array Opcode}
    (hRel : Mv3AirBisimRel mv2Ops mv3Ops)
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
  exact bisim_runsTo Mv3AirBisimRel mv3AirBisimIdMap miniVmV2_fnTable fn mv3AirBisimRel_remap
    (mv3AirBisimMap_ok htbl) hRel tx idx cfg hcfg cs ctrl hact sin altIn sout altOut cost (hV2 cs _ rfl)

-- Exported bisim-transported `FnSpec` theorems (11 functions!)

theorem cert_mv3_fn64_UNPF_FAST :
    FnSpec mv3FnOps_64 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 22 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_64 hcfg htbl
    (cert_mv2_fn4_UNPF_FAST tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn65_GET_EF :
    FnSpec mv3FnOps_65 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c2 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c1 ::
               encodeScriptNum (decodeEF3_24 (blob.extract off (off + 24))).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_65 hcfg htbl
    (cert_mv2_fn0_GET_EF tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn35_MULE :
    FnSpec mv3FnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a b).c2 ::
               encodeScriptNum (EF3.mul a b).c1 ::
               encodeScriptNum (EF3.mul a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_35 hcfg htbl
    (cert_mv2_fn1_MULE tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn37_SQE :
    FnSpec mv3FnOps_37 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 39 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sq a).c2 ::
               encodeScriptNum (EF3.sq a).c1 ::
               encodeScriptNum (EF3.sq a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_37 hcfg htbl
    (cert_mv2_fn13_SQE tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn66_ONE_M :
    FnSpec mv3FnOps_66 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 29 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sub EF3.one a).c2 ::
               encodeScriptNum (EF3.sub EF3.one a).c1 ::
               encodeScriptNum (EF3.sub EF3.one a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_66 hcfg htbl
    (cert_mv2_fn6_ONE_M tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn77_ACC_STEP :
    FnSpec mv3FnOps_77 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha c : EF3) (x0 x1 x2 : Nat) (rest : List ByteArray),
        alpha.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let res : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
        FitsNum res ∧
        sin = encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 ::
              encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: rest ∧
        sout = encodeScriptNum res ::
               encodeScriptNum (colsk alpha).2.2 ::
               encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_77 hcfg htbl
    (cert_mv2_fn8_ACC_STEP tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn75_BOOL_CHK :
    FnSpec mv3FnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 61 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x : EF3) (rest : List ByteArray),
        x.canonical ∧
        let res := EF3.mul x (ef3SubBase x 1)
        sin = encodeScriptNum x.c2 :: encodeScriptNum x.c1 :: encodeScriptNum x.c0 :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_75 hcfg htbl
    (cert_mv2_fn37_AIR_BOOL_CHK tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn11_UNP_3X_U64_ALT :
    FnSpec mv3FnOps_11 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        let e := decodeEF3_24 bs
        sin = bs :: rest ∧
        sout = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_11 hcfg htbl
    (cert_mv2_fn47_UNP_3X_U64_ALT tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_mv3_fn78_DOT_EF_8 :
    FnSpec mv3FnOps_78 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (aBuf bBuf : ByteArray) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 128 ∧ aBuf.size = 24 * n ∧ bBuf.size = 24 * n ∧
        (∀ i < n, (decodeEF3_24 (aBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < n, (decodeEF3_24 (bBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let dot := ef3Dot (decodeEF3List aBuf n) (decodeEF3List bBuf n)
        cost = 10 + 138 * n ∧
        sin = bBuf :: aBuf :: rest ∧
        sout = encodeScriptNum dot.c2 :: encodeScriptNum dot.c1 :: encodeScriptNum dot.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_78 hcfg htbl
    (cert_mv2_fn64_DOT_EF_8 tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, halt, rfl, hbody⟩)

theorem cert_mv3_fn22_AIR_HORNER_BIT :
    FnSpec mv3FnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (blob : ByteArray) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 32 ∧ 24 * n ≤ blob.size ∧
        (∀ i < n, (decodeEF3_24 (blob.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let res := hornerBit2Spec (decodeEF3List (blob.extract 0 (24 * n)) n)
        cost = 9 + 73 * n ∧
        sin = encodeScriptNum (Int.ofNat (24 * n)) :: blob :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_22 hcfg htbl
    (cert_mv2_fn56_AIR_HORNER_BIT tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, halt, rfl, hbody⟩)

theorem cert_mv3_fn30_AIR_ACC_ISZOP :
    FnSpec mv3FnOps_30 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 138 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha c : EF3) (x0 x1 x2 : Nat) (isOp : ByteArray) (t0 t1 t2 : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        216 ≤ isOp.size ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
        let op7 := decodeEF3_24 (isOp.extract 168 192)
        let op8 := decodeEF3_24 (isOp.extract 192 216)
        let isZop := EF3.add op7 op8
        FitsNum acc' ∧ op7.canonical ∧ op8.canonical ∧
        sin = encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 ::
              encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest ∧
        sout = encodeScriptNum isZop.c2 :: encodeScriptNum isZop.c1 :: encodeScriptNum isZop.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 ::
               encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_mv3_air_bisim .p_30 hcfg htbl
    (cert_mv2_fn28_AIR_ACC_ISZOP tx idx cfg miniVmV2_fnTable sin alt cost sout altOut miniVmV2_fnTable
      ⟨hcfg, hasMiniVmV2Table_self, hcost, halt, rfl, hbody⟩)

/-! ## Section 3: Core v3 Primitives (`SUBE`, `MUL_MOD_P`, `PACK17_HORNER_PART`, `COLSK`, `CUPK`, `FOLD17`, `MULE_unred`, `MULE_PK_unred`) -/

private theorem fSub_2p_eq {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    Int.tmod (a - b + 2 * P) P = fSub a b := by
  have hPpos : (0 : Int) < P := pGoldilocks_pos
  have hnn : 0 ≤ a - b + 2 * P := by have := ha.1; have := hb.2; omega
  rw [tmod_eq_emod_of_nonneg (a - b + 2 * P) P hnn (by decide)]
  unfold fSub
  rw [show a - b + 2 * P = (a - b + P) + P by omega, Int.add_emod_right]

/-- **Certified `mv3FnBody_39` (`SUBE`, 24 ops):** exact `EF3.sub a b` using `+ 2*P`. -/
theorem cert_mv3_fn39_SUBE :
    FnSpec mv3FnOps_39 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 24 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sub a b).c2 ::
               encodeScriptNum (EF3.sub a b).c1 ::
               encodeScriptNum (EF3.sub a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, a, b, rest, ha, hb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hfitSub : ∀ x y : Int, FpCanon x → FpCanon y →
      FitsNum (x - y) ∧ FitsNum (x - y + 2 * P) ∧ FitsNum (fSub x y) := by
    intro x y hx hy
    have h1 : (x - y).natAbs < 256 ^ 9 := by
      have hP : (P : Int) = 18446744069414584321 := rfl
      have := hx.1; have := hx.2; have := hy.1; have := hy.2
      have h256 : (256 ^ 9 : Nat) = 4722366482869645213696 := by decide
      omega
    have hPpos : (0 : Int) < P := pGoldilocks_pos
    refine ⟨fitsNum_of_natAbs_lt (x - y) 9 (by decide) h1,
            fitsNum_of_nonneg_lt (bound := 3 * P) (by have := hx.1; have := hy.2; omega)
              (by have := hx.2; have := hy.1; omega) (by decide),
            fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have ⟨hs2, ha2, hf2⟩ := hfitSub a.c2 b.c2 ha.2.2 hb.2.2
  have ⟨hs1, ha1, hf1⟩ := hfitSub a.c1 b.c1 ha.2.1 hb.2.1
  have ⟨hs0, ha0, hf0⟩ := hfitSub a.c0 b.c0 ha.1 hb.1
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))) (by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl (fitsNum_canon ha.2.2) (fitsNum_canon hb.2.2) hs2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_2pBytes_eq]
  apply rt_add hcfg hact (by decide) rfl hs2 mv3_fitsNum_2P ha2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_pBytes_eq]
  apply rt_mod hcfg hact (by decide) rfl ha2 mv3_fitsNum_P pGoldilocks_ne_zero (by rw [fSub_2p_eq ha.2.2 hb.2.2]; exact hf2)
  rw [fSub_2p_eq ha.2.2 hb.2.2]
  apply rt_toAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl (fitsNum_canon ha.2.1) (fitsNum_canon hb.2.1) hs1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_2pBytes_eq]
  apply rt_add hcfg hact (by decide) rfl hs1 mv3_fitsNum_2P ha1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_pBytes_eq]
  apply rt_mod hcfg hact (by decide) rfl ha1 mv3_fitsNum_P pGoldilocks_ne_zero (by rw [fSub_2p_eq ha.2.1 hb.2.1]; exact hf1)
  rw [fSub_2p_eq ha.2.1 hb.2.1]
  apply rt_toAlt hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl (fitsNum_canon ha.1) (fitsNum_canon hb.1) hs0
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_2pBytes_eq]
  apply rt_add hcfg hact (by decide) rfl hs0 mv3_fitsNum_2P ha0
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_pBytes_eq]
  apply rt_mod hcfg hact (by decide) rfl ha0 mv3_fitsNum_P pGoldilocks_ne_zero (by rw [fSub_2p_eq ha.1 hb.1]; exact hf0)
  rw [fSub_2p_eq ha.1 hb.1]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `mv3FnBody_34` (`MUL_MOD_P`, 3 ops):** `(x * y) % P`. -/
theorem cert_mv3_fn34_MUL_MOD_P :
    FnSpec mv3FnOps_34 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 3 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (x y : Int) (rest : List ByteArray),
        0 ≤ x ∧ x < P ∧ 0 ≤ y ∧ y < P ∧
        sin = encodeScriptNum y :: encodeScriptNum x :: rest ∧
        sout = encodeScriptNum ((x * y) % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, x, y, rest, hx0, hxp, hy0, hyp, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hfx : FitsNum x := fitsNum_canon ⟨hx0, hxp⟩
  have hfy : FitsNum y := fitsNum_canon ⟨hy0, hyp⟩
  have hxy_nn : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
  have hxy_lt : x * y < P * P := by
    have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by omega) hy0
    have h2 : (P - 1) * y < (P - 1) * P := Int.mul_lt_mul_of_pos_left hyp (by decide)
    have h3 : (P - 1) * P < P * P := by decide
    exact Int.lt_trans (Int.lt_of_le_of_lt h1 h2) h3
  have hfxy : FitsNum (x * y) := fitsNum_of_nonneg_lt (bound := P * P) hxy_nn hxy_lt (by decide)
  have hmod : Int.tmod (x * y) P = (x * y) % P := tmod_eq_emod_of_nonneg (x * y) P hxy_nn (by decide)
  have hfres : FitsNum ((x * y) % P) :=
    fitsNum_canon ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  apply rt_cast_cost (c1 := 1+(1+(1+0))) (by decide)
  apply rt_mul hcfg hact (by decide) rfl hfx hfy hfxy
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_pBytes_eq]
  apply rt_mod hcfg hact (by decide) rfl hfxy mv3_fitsNum_P pGoldilocks_ne_zero (by rw [hmod]; exact hfres)
  rw [hmod]
  exact runsTo_refl _

/-- **Certified `mv3FnBody_27` (`PACK17_HORNER_PART`, 5 ops):** `(c2 * 2^136 + c1) * 2^136`. -/
theorem cert_mv3_fn27_PACK17_HORNER_PART :
    FnSpec mv3FnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (c1 c2 : Int) (rest : List ByteArray),
        FitsNum c1 ∧ FitsNum c2 ∧ FitsNum (c2 * B136) ∧
        FitsNum (c1 + c2 * B136) ∧ FitsNum ((c1 + c2 * B136) * B136) ∧
        sin = encodeScriptNum c2 :: encodeScriptNum c1 :: rest ∧
        sout = encodeScriptNum ((c1 + c2 * B136) * B136) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, c1, c2, rest, hf1, hf2, hfs1, hfa, hfs2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hB : Int.ofNat (2 ^ 136) = B136 := two_pow_136_eq_B136
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+0))))) (by decide)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hf2 (fitsNum_small 136 (by decide)) (by omega) (by rw [hB]; exact hfs1)
  rw [hB]
  apply rt_add hcfg hact (by decide) rfl hf1 hfs1 hfa
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hfa (fitsNum_small 136 (by decide)) (by omega) (by rw [hB]; exact hfs2)
  rw [hB]
  exact runsTo_refl _

/-- **Certified `mv3FnBody_50` (`COLSK`, 38 ops, cost 49):** 3-column Kronecker rotation `(R0, R1, R2) = colsk a`. -/
theorem cert_mv3_fn50_COLSK :
    FnSpec mv3FnOps_50 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 49 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (colsk a).2.2 ::
               encodeScriptNum (colsk a).2.1 ::
               encodeScriptNum (colsk a).1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let w2 := (a.c2 * 7) % P; let w1 := (a.c1 * 7) % P
  have hw2 : FpCanon w2 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw1 : FpCanon w1 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hshFits : ∀ x : Int, FpCanon x → FitsNum (x * B136) := fun x hx =>
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hx.1 (by decide))
      (Int.mul_lt_mul_of_pos_right hx.2 (by decide)) (by decide)
  have hadd1Fits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum (x * B136 + y) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := P * B136 + P)
      (Int.add_nonneg (Int.mul_nonneg hx.1 (by decide)) hy.1)
      (by have := Int.mul_lt_mul_of_pos_right hx.2 (by decide : (0 : Int) < B136); have := hy.2; omega) (by decide)
  have hsh2Fits : ∀ x y : Int, FpCanon x → FpCanon y → FitsNum ((x * B136 + y) * B136) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := (P * B136 + P) * B136)
      (Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg hx.1 (by decide)) hy.1) (by decide))
      (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hx.2 (by decide : (0 : Int) < B136); have := hy.2; omega) (by decide)) (by decide)
  have hpkFits : ∀ x y z : Int, FpCanon x → FpCanon y → FpCanon z →
      FitsNum ((x * B136 + y) * B136 + z) := fun x y z hx hy hz => by
    have heq : B136 = Int.ofNat (2 ^ 136) := by decide
    rw [heq, pack17_horner]; exact fitsNum_pack17 ⟨hz, hy, hx⟩
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  have hB : Int.ofNat (2 ^ 136) = B136 := two_pow_136_eq_B136
  have hR0 : (a.c2 * B136 + a.c1) * B136 + a.c0 = R0 := by rw [← hB]; exact pack17_horner a.c0 a.c1 a.c2
  have hR1 : (a.c1 * B136 + a.c0) * B136 + w2 = R1 := by
    rw [← hB, show w2 = (7 * a.c2) % P by simp [w2, Int.mul_comm]]; exact pack17_horner _ a.c0 a.c1
  have hR2 : (w2 + a.c0 * B136) * B136 + w1 = R2 := by
    rw [Int.add_comm w2 (a.c0 * B136), ← hB,
        show w2 = (7 * a.c2) % P by simp [w2, Int.mul_comm],
        show w1 = (7 * a.c1) % P by simp [w1, Int.mul_comm]]
    exact pack17_horner _ _ a.c0
  have hlk34 := mv3FnLookup_of_hasTable htbl mv3FnLookup_34
  have hlk27 := mv3FnLookup_of_hasTable htbl mv3FnLookup_27
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+3+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+5+(1+(1+(1+(1+3+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))) (by decide)
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon ha.2.2) (fitsNum_small 136 (by decide)) (by omega) (by rw [hB]; exact hshFits _ ha.2.2)
  rw [hB]
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (hshFits _ ha.2.2) (fitsNum_canon ha.2.1) (hadd1Fits _ _ ha.2.2 ha.2.1)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (hadd1Fits _ _ ha.2.2 ha.2.1) (fitsNum_small 136 (by decide)) (by omega) (by rw [hB]; exact hsh2Fits _ _ ha.2.2 ha.2.1)
  rw [hB]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (hsh2Fits _ _ ha.2.2 ha.2.1) (fitsNum_canon ha.1) (hpkFits _ _ _ ha.2.2 ha.2.1 ha.1)
  rw [hR0]
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by decide) rfl hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, a.c2, 7, _, ha.2.2.1, ha.2.2.2, by decide, by decide, rfl, rfl⟩
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon ha.2.1) (fitsNum_small 136 (by decide)) (by omega) (by rw [hB]; exact hshFits _ ha.2.1)
  rw [hB]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_add hcfg hact (by decide) rfl (hshFits _ ha.2.1) (fitsNum_canon ha.1) (hadd1Fits _ _ ha.2.1 ha.1)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (hadd1Fits _ _ ha.2.1 ha.1) (fitsNum_small 136 (by decide)) (by omega) (by rw [hB]; exact hsh2Fits _ _ ha.2.1 ha.1)
  rw [hB]
  apply rt_over hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl (hsh2Fits _ _ ha.2.1 ha.1) (fitsNum_canon hw2) (hpkFits _ _ _ ha.2.1 ha.1 hw2)
  rw [hR1]
  apply rt_toAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (by decide) rfl hlk27 decode_mv3FnBody_27
    ⟨hcfg, rfl, rfl, rfl, w2, a.c0, _, fitsNum_canon hw2, fitsNum_canon ha.1, hshFits _ ha.1,
     by rw [Int.add_comm]; exact hadd1Fits _ _ ha.1 hw2, by rw [Int.add_comm]; exact hsh2Fits _ _ ha.1 hw2, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn34_MUL_MOD_P hact (by decide) rfl hlk34 decode_mv3FnBody_34
    ⟨hcfg, rfl, rfl, rfl, a.c1, 7, _, ha.2.1.1, ha.2.1.2, by decide, by decide, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl (by rw [Int.add_comm]; exact hsh2Fits _ _ ha.1 hw2) (fitsNum_canon hw1)
    (by rw [Int.add_comm w2]; exact hpkFits _ _ _ ha.1 hw2 hw1)
  rw [hR2]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  exact runsTo_refl _

private theorem pack17_horner_comm (a : EF3) : a.c0 + (a.c1 + a.c2 * B136) * B136 = pack17 a := by
  have hB : Int.ofNat (2 ^ 136) = B136 := two_pow_136_eq_B136
  rw [Int.add_comm a.c1, Int.add_comm a.c0, ← hB]
  exact pack17_horner a.c0 a.c1 a.c2

/-- **Certified `mv3FnBody_68` (`CUPK`, 8 ops, cost 32):** canonical `< P` check (`UNP_EF`) + pack into 17B slots. -/
theorem cert_mv3_fn68_CUPK :
    FnSpec mv3FnOps_68 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 32 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧ (decodeEF3_24 bs).canonical ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 bs)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, bs, rest, hsz, hc, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let a := decodeEF3_24 bs
  have hB : Int.ofNat (2 ^ 136) = B136 := two_pow_136_eq_B136
  have hshFits : FitsNum (a.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hc.2.2.1 (by decide))
      (Int.mul_lt_mul_of_pos_right hc.2.2.2 (by decide)) (by decide)
  have hadd1Fits : FitsNum (a.c1 + a.c2 * B136) :=
    fitsNum_of_nonneg_lt (bound := P + P * B136) (Int.add_nonneg hc.2.1.1 (Int.mul_nonneg hc.2.2.1 (by decide)))
      (Int.add_lt_add hc.2.1.2 (Int.mul_lt_mul_of_pos_right hc.2.2.2 (by decide))) (by decide)
  have hsh2Fits : FitsNum ((a.c1 + a.c2 * B136) * B136) :=
    fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
      (Int.mul_nonneg (Int.add_nonneg hc.2.1.1 (Int.mul_nonneg hc.2.2.1 (by decide))) (by decide))
      (Int.mul_lt_mul_of_pos_right (Int.add_lt_add hc.2.1.2 (Int.mul_lt_mul_of_pos_right hc.2.2.2 (by decide))) (by decide)) (by decide)
  have hpk : a.c0 + (a.c1 + a.c2 * B136) * B136 = pack17 a := pack17_horner_comm a
  have hlk42 := mv3_lk_small htbl 9 0x09 mv3FnBody_42 (mv3_enc_small 9 (by decide) (by decide)) mv3FnLookup_42
  apply rt_cast_cost (c1 := 1+(1+24+(1+(1+(1+(1+(1+(1+0)))))))) (by decide)
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn42_UNP_EF hact (by decide) rfl hlk42 decode_mv3FnBody_42
    ⟨hcfg, rfl, rfl, rfl, bs, rest, hsz, hc, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (fitsNum_canon hc.2.2) (fitsNum_small 136 (by decide)) (by decide) (by rw [hB]; exact hshFits)
  rw [hB]
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon hc.2.1) hshFits hadd1Fits
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hadd1Fits (fitsNum_small 136 (by decide)) (by decide) (by rw [hB]; exact hsh2Fits)
  rw [hB]
  apply rt_add hcfg hact (by decide) rfl (fitsNum_canon hc.1) hsh2Fits (by rw [hpk]; exact fitsNum_pack17 hc)
  rw [hpk]
  exact runsTo_refl _

/-! ### Generalized Unreduced Kronecker Fold (`a_i, b_i < 2 * PNat`), `FOLD17`, `MULE_unred`, `MULE_PK_unred` -/

theorem mule_fold85_algebra_2P (a0 a1 a2 b0 b1 b2 : Nat)
    (ha0 : a0 < 2 * PNat) (ha1 : a1 < 2 * PNat) (ha2 : a2 < 2 * PNat)
    (hb0 : b0 < 2 * PNat) (hb1 : b1 < 2 * PNat) (hb2 : b2 < 2 * PNat) :
    let s0 := a0 * b0
    let s1 := a0 * b1 + a1 * b0
    let s2 := a0 * b2 + a1 * b1 + a2 * b0
    let s3 := a1 * b2 + a2 * b1
    let s4 := a2 * b2
    let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
    let hi := s3 + 256 ^ 17 * s4
    let r0 := s0 + 7 * s3
    let r1 := s1 + 7 * s4
    let r2 := s2
    let aEF : EF3 := ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
    let bEF : EF3 := ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩
    lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
    r0 < 60 * PNat ^ 2 ∧ r1 < 60 * PNat ^ 2 ∧ r2 < 60 * PNat ^ 2 ∧
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) *
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (lo + 256 ^ 51 * hi) ∧
    Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
    Int.ofNat r0 % P = (EF3.mul aEF bEF).c0 ∧
    Int.ofNat r1 % P = (EF3.mul aEF bEF).c1 ∧
    Int.ofNat r2 % P = (EF3.mul aEF bEF).c2 := by
  have hmul : ∀ u v : Nat, u < 2 * PNat → v < 2 * PNat → u * v < 4 * PNat ^ 2 := fun u v hu hv => by
    have h1 : u * v ≤ (2 * PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (2 * PNat - 1) * v < (2 * PNat - 1) * (2 * PNat) := Nat.mul_lt_mul_of_pos_left hv (by decide)
    have h3 : (2 * PNat - 1) * (2 * PNat) < 4 * PNat ^ 2 := by decide
    omega
  have m00 := hmul a0 b0 ha0 hb0; have m01 := hmul a0 b1 ha0 hb1; have m02 := hmul a0 b2 ha0 hb2
  have m10 := hmul a1 b0 ha1 hb0; have m11 := hmul a1 b1 ha1 hb1; have m12 := hmul a1 b2 ha1 hb2
  have m20 := hmul a2 b0 ha2 hb0; have m21 := hmul a2 b1 ha2 hb1; have m22 := hmul a2 b2 ha2 hb2
  let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
  let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
  let hi := s3 + 256 ^ 17 * s4
  let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
  have h60 : 60 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hr0 : r0 < 60 * PNat ^ 2 := by omega
  have hr1 : r1 < 60 * PNat ^ 2 := by omega
  have hr2 : r2 < 60 * PNat ^ 2 := by omega
  have hlo : lo < 128 * 256 ^ 50 := by
    have h4p : 4 * PNat ^ 2 < 256 ^ 17 := by decide
    have h8p : 8 * PNat ^ 2 < 256 ^ 17 := by decide
    have h1 : s0 < 256 ^ 17 := by omega
    have h2 : s1 < 256 ^ 17 := by omega
    have h3 : s2 + 1 ≤ 12 * PNat ^ 2 := by omega
    have h17 : 256 ^ 17 * (256 ^ 17 * (12 * PNat ^ 2)) ≤ 128 * 256 ^ 50 := by
      have h12 : 12 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by decide
      have hpow : 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) = 128 * 256 ^ 50 := by
        rw [Nat.mul_left_comm (256 ^ 17) 128, Nat.mul_left_comm (256 ^ 17) 128,
            ← Nat.pow_add, ← Nat.pow_add]
      rw [← hpow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h12)
    have hm1 : 256 ^ 17 * (s1 + 1 + 256 ^ 17 * s2) ≤ 256 ^ 17 * (256 ^ 17 * (s2 + 1)) := by
      apply Nat.mul_le_mul_left
      have : 256 ^ 17 * (s2 + 1) = 256 ^ 17 * s2 + 256 ^ 17 := Nat.mul_succ _ _
      omega
    have hm2 : 256 ^ 17 * (256 ^ 17 * (s2 + 1)) ≤ 256 ^ 17 * (256 ^ 17 * (12 * PNat ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    have hexp : s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2) < 256 ^ 17 * (s1 + 1 + 256 ^ 17 * s2) := by
      have : 256 ^ 17 * (s1 + 1 + 256 ^ 17 * s2) = 256 ^ 17 * (s1 + 256 ^ 17 * s2) + 256 ^ 17 := by
        rw [show s1 + 1 + 256 ^ 17 * s2 = (s1 + 256 ^ 17 * s2) + 1 by omega, Nat.mul_succ]
      omega
    exact Nat.lt_of_lt_of_le hexp (Nat.le_trans (Nat.le_trans hm1 hm2) h17)
  have hhi : hi < 128 * 256 ^ 33 := by
    have h8p : 8 * PNat ^ 2 < 256 ^ 17 := by decide
    have h3 : s3 < 256 ^ 17 := by omega
    have h4 : s4 + 1 ≤ 4 * PNat ^ 2 := by omega
    have h17 : 256 ^ 17 * (4 * PNat ^ 2) ≤ 128 * 256 ^ 33 := by
      have h4le : 4 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by decide
      have hpow : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by
        rw [Nat.mul_left_comm, ← Nat.pow_add]
      rw [← hpow]; exact Nat.mul_le_mul_left _ h4le
    have hm : 256 ^ 17 * (s4 + 1) ≤ 256 ^ 17 * (4 * PNat ^ 2) := Nat.mul_le_mul_left _ h4
    have hexp : s3 + 256 ^ 17 * s4 < 256 ^ 17 * (s4 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_of_lt_of_le hexp (Nat.le_trans hm h17)
  have hprod : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) *
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (lo + 256 ^ 51 * hi) := by
    change Int.ofNat ((a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) = _
    congr 1
    have h51 : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by rw [← Nat.pow_add, ← Nat.pow_add]
    dsimp only [lo, hi, s0, s1, s2, s3, s4]
    rw [h51]; generalize 256 ^ 17 = B
    simp only [Nat.mul_add, Nat.add_mul]
    have e1 : a0 * (B * b1) = B * (a0 * b1) := by rw [← Nat.mul_assoc, Nat.mul_comm a0 B, Nat.mul_assoc]
    have e2 : a0 * (B * (B * b2)) = B * (B * (a0 * b2)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm a0 B, Nat.mul_assoc, ← Nat.mul_assoc a0 B b2, Nat.mul_comm a0 B, Nat.mul_assoc]
    have e3 : B * a1 * b0 = B * (a1 * b0) := Nat.mul_assoc B a1 b0
    have e4 : B * a1 * (B * b1) = B * (B * (a1 * b1)) := by
      rw [Nat.mul_assoc B a1, ← Nat.mul_assoc a1 B b1, Nat.mul_comm a1 B, Nat.mul_assoc B a1 b1]
    have e5 : B * a1 * (B * (B * b2)) = B * (B * B) * (a1 * b2) := by
      calc B * a1 * (B * (B * b2)) = B * (a1 * (B * (B * b2))) := Nat.mul_assoc _ _ _
        _ = B * (B * (B * (a1 * b2))) := by
            rw [← Nat.mul_assoc a1 B, Nat.mul_comm a1 B, Nat.mul_assoc B a1, ← Nat.mul_assoc a1 B b2, Nat.mul_comm a1 B, Nat.mul_assoc B a1 b2]
        _ = B * (B * B) * (a1 * b2) := by rw [Nat.mul_assoc B (B * B), Nat.mul_assoc B B]
    have e6 : B * (B * a2) * b0 = B * (B * (a2 * b0)) := by rw [Nat.mul_assoc B, Nat.mul_assoc B]
    have e7 : B * (B * a2) * (B * b1) = B * (B * B) * (a2 * b1) := by
      calc B * (B * a2) * (B * b1) = B * (B * (a2 * (B * b1))) := by rw [Nat.mul_assoc B, Nat.mul_assoc B]
        _ = B * (B * (B * (a2 * b1))) := by rw [← Nat.mul_assoc a2 B b1, Nat.mul_comm a2 B, Nat.mul_assoc B a2 b1]
        _ = B * (B * B) * (a2 * b1) := by rw [Nat.mul_assoc B (B * B), Nat.mul_assoc B B]
    have e8 : B * (B * a2) * (B * (B * b2)) = B * (B * B) * (B * (a2 * b2)) := by
      calc B * (B * a2) * (B * (B * b2)) = B * (B * (a2 * (B * (B * b2)))) := by rw [Nat.mul_assoc B, Nat.mul_assoc B]
        _ = B * (B * (B * (B * (a2 * b2)))) := by
            rw [← Nat.mul_assoc a2 B, Nat.mul_comm a2 B, Nat.mul_assoc B a2, ← Nat.mul_assoc a2 B b2, Nat.mul_comm a2 B, Nat.mul_assoc B a2 b2]
        _ = B * (B * B) * (B * (a2 * b2)) := by rw [Nat.mul_assoc B (B * B), Nat.mul_assoc B B]
    rw [e1, e2, e3, e4, e5, e6, e7, e8]; omega
  have hfold : Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    change Int.ofNat (lo + hi * 7) = _
    congr 1; simp only [lo, hi, r0, r1, r2, Nat.mul_add, Nat.add_mul]
    have h7 : 256 ^ 17 * s4 * 7 = 256 ^ 17 * (7 * s4) := by rw [Nat.mul_assoc, Nat.mul_comm s4 7]
    rw [h7]; omega
  have hc0 : Int.ofNat r0 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c0 := by
    unfold EF3.mul; dsimp only [r0, s0, s3]
    change (Int.ofNat a0 * Int.ofNat b0 + 7 * (Int.ofNat a1 * Int.ofNat b2 + Int.ofNat a2 * Int.ofNat b1)) % P = _
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc1 : Int.ofNat r1 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 := by
    unfold EF3.mul; dsimp only [r1, s1, s4]
    change (Int.ofNat a0 * Int.ofNat b1 + Int.ofNat a1 * Int.ofNat b0 + 7 * (Int.ofNat a2 * Int.ofNat b2)) % P = _
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc2 : Int.ofNat r2 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c2 := by
    unfold EF3.mul; dsimp only [r2, s2]
    change (Int.ofNat a0 * Int.ofNat b2 + Int.ofNat a1 * Int.ofNat b1 + Int.ofNat a2 * Int.ofNat b0) % P = _
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  exact ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩

private theorem lt_pow51_of_128 {n : Nat} (h : n < 128 * 256 ^ 50) : n < 256 ^ 51 :=
  Nat.lt_trans h (by
    rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256)))

private theorem lt_pow34_of_128 {n : Nat} (h : n < 128 * 256 ^ 33) : n < 256 ^ 34 :=
  Nat.lt_trans h (by
    rw [show 256 ^ 34 = 256 * 256 ^ 33 by rw [Nat.pow_succ, Nat.mul_comm]]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256)))

private theorem fitsNum_lo_hi85 {lo hi : Nat} (hlo : lo < 128 * 256 ^ 50) (hhi : hi < 128 * 256 ^ 33) :
    FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
  have hlt : lo + 256 ^ 51 * hi < 256 ^ 85 := by
    have h1 : lo < 256 ^ 51 := lt_pow51_of_128 hlo
    have h2 : hi + 1 ≤ 128 * 256 ^ 33 := by omega
    have hm : 256 ^ 51 * (hi + 1) ≤ 256 ^ 51 * (128 * 256 ^ 33) := Nat.mul_le_mul_left (256 ^ 51) h2
    have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
      rw [Nat.mul_left_comm, ← Nat.pow_add]
      have : 256 ^ 85 = 256 * 256 ^ 84 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; exact Nat.mul_lt_mul_of_pos_right (by decide : 128 < 256) (Nat.pow_pos (by decide : 0 < 256))
    rw [Nat.mul_add, Nat.mul_one] at hm; omega
  exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) hlt

/-- **Certified `mv3FnBody_70` (`FOLD17`, 10 ops):** folds any raw Kronecker product `lo + 256^51 * hi`
    (`lo < 128 * 256^50`, `hi < 128 * 256^33`, `FitsNum (lo + 7*hi)`) into `lo + 7 * hi`. -/
theorem cert_mv3_fn70_FOLD17 :
    FnSpec mv3FnOps_70 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 10 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (lo hi : Nat) (rest : List ByteArray),
        lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧ FitsNum (Int.ofNat lo + Int.ofNat hi * 7) ∧
        sin = encodeScriptNum (Int.ofNat (lo + 256 ^ 51 * hi)) :: rest ∧
        sout = encodeScriptNum (Int.ofNat lo + Int.ofNat hi * 7) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, lo, hi, rest, hlo, hhi, hresFits, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := fitsNum_lo_hi85 hlo hhi
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (lt_pow51_of_128 hlo)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (lt_pow34_of_128 hhi)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) := by
    have hlt : hi * 7 < 256 ^ 35 := by
      have h1 : hi * 7 < 128 * 256 ^ 33 * 7 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
      have h2 : 128 * 256 ^ 33 * 7 < 256 ^ 35 := by
        rw [Nat.mul_right_comm, show 256 ^ 35 = 256 ^ 2 * 256 ^ 33 by rw [← Nat.pow_add]]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 128 * 7 < 256 ^ 2) (Nat.pow_pos (by decide : 0 < 256))
      exact Nat.lt_trans h1 h2
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) hlt
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) (by decide)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_85]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hprodFits hpad85
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [mv3_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide)
  rw [hsz85, hexLo, hexHi]
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide) (by rw [hdecHi]; exact hhiFits)
  rw [hdecHi]
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl hhiFits (fitsNum_small 7 (by decide)) hhi7Fits
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide) (by rw [hdecLo]; exact hloFits)
  rw [hdecLo]
  apply rt_add hcfg hact (by decide) rfl hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits)
  rw [Int.add_comm]
  exact runsTo_refl _

/-- **Generalized `mv3FnBody_35` (`MULE`, 27 ops, cost 46):** supports unreduced `< 2 * PNat` lanes
    (used in `EVAL_AIR` for `aux + SHR_WB` and `u^2 + (P - 1)`!). -/
theorem cert_mv3_fn35_MULE_unred :
    FnSpec mv3FnOps_35 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a0 a1 a2 b0 b1 b2 : Nat) (rest : List ByteArray),
        a0 < 2 * PNat ∧ a1 < 2 * PNat ∧ a2 < 2 * PNat ∧
        b0 < 2 * PNat ∧ b1 < 2 * PNat ∧ b2 < 2 * PNat ∧
        let aEF : EF3 := ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
        let bEF : EF3 := ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩
        sin = encodeScriptNum (Int.ofNat b2) :: encodeScriptNum (Int.ofNat b1) :: encodeScriptNum (Int.ofNat b0) ::
              encodeScriptNum (Int.ofNat a2) :: encodeScriptNum (Int.ofNat a1) :: encodeScriptNum (Int.ofNat a0) :: rest ∧
        sout = encodeScriptNum (EF3.mul aEF bEF).c2 ::
               encodeScriptNum (EF3.mul aEF bEF).c1 ::
               encodeScriptNum (EF3.mul aEF bEF).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, a0, a1, a2, b0, b1, b2, rest, ha0, ha1, ha2, hb0, hb1, hb2, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hB : Int.ofNat (2 ^ 136) = B136 := two_pow_136_eq_B136
  have hBnat : (256 ^ 17 : Nat) = 2 ^ 136 := by decide
  have h2P : ∀ x : Nat, x < 2 * PNat → FitsNum (Int.ofNat x) := fun x hx =>
    fitsNum_of_nonneg_lt (bound := Int.ofNat (2 * PNat)) (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hx) (by decide)
  have hsh1 : ∀ x : Nat, x < 2 * PNat → FitsNum (Int.ofNat x * B136) := fun x hx =>
    fitsNum_of_nonneg_lt (bound := Int.ofNat (2 * PNat) * B136)
      (Int.mul_nonneg (Int.natCast_nonneg _) (by decide))
      (Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hx) (by decide)) (by decide)
  have hadd1 : ∀ x y : Nat, x < 2 * PNat → y < 2 * PNat → FitsNum (Int.ofNat x + Int.ofNat y * B136) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := Int.ofNat (2 * PNat) + Int.ofNat (2 * PNat) * B136)
      (Int.add_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (by decide)))
      (Int.add_lt_add (Int.ofNat_lt.mpr hx) (Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hy) (by decide))) (by decide)
  have hsh2 : ∀ x y : Nat, x < 2 * PNat → y < 2 * PNat → FitsNum ((Int.ofNat x + Int.ofNat y * B136) * B136) := fun x y hx hy =>
    fitsNum_of_nonneg_lt (bound := (Int.ofNat (2 * PNat) + Int.ofNat (2 * PNat) * B136) * B136)
      (Int.mul_nonneg (Int.add_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (Int.natCast_nonneg _) (by decide))) (by decide))
      (Int.mul_lt_mul_of_pos_right (Int.add_lt_add (Int.ofNat_lt.mpr hx) (Int.mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hy) (by decide))) (by decide)) (by decide)
  have hpkEq : ∀ x0 x1 x2 : Nat,
      Int.ofNat x0 + (Int.ofNat x1 + Int.ofNat x2 * B136) * B136 =
      Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) := fun x0 x1 x2 => by
    rw [← hB, ← hBnat]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    rw [Int.mul_comm (x2 : Int) (256 ^ 17 : Nat), Int.mul_comm ((x1 : Int) + (256 ^ 17 : Nat) * (x2 : Int)) (256 ^ 17 : Nat)]
  have hpkFits : ∀ x0 x1 x2 : Nat, x0 < 2 * PNat → x1 < 2 * PNat → x2 < 2 * PNat →
      FitsNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) := fun x0 x1 x2 hx0 hx1 hx2 =>
    packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩ :=
    mule_fold85_algebra_2P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
  let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
  let hi := s3 + 256 ^ 17 * s4
  let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
  have h60lt : 60 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hr0' : r0 < 128 * 256 ^ 16 := by omega
  have hr1' : r1 < 128 * 256 ^ 16 := by omega
  have hr2' : r2 < 128 * 256 ^ 16 := by omega
  have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := fitsNum_lo_hi85 hlo hhi
  have hresFits : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfold]; exact packedBound_fitsNum (M := 60 * PNat ^ 2) (by decide) ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (lt_pow51_of_128 hlo)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (lt_pow34_of_128 hhi)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) := by
    have hlt : hi * 7 < 256 ^ 35 := by
      have h1 : hi * 7 < 128 * 256 ^ 33 * 7 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
      have h2 : 128 * 256 ^ 33 * 7 < 256 ^ 35 := by
        rw [Nat.mul_right_comm, show 256 ^ 35 = 256 ^ 2 * 256 ^ 33 by rw [← Nat.pow_add]]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 128 * 7 < 256 ^ 2) (Nat.pow_pos (by decide : 0 < 256))
      exact Nat.lt_trans h1 h2
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) hlt
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+19+0))))))))))))))))))))))))))) (by decide)
  -- pack b -> alt
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (h2P b2 hb2) (fitsNum_small 136 (by decide)) (by decide) (by rw [hB]; exact hsh1 b2 hb2); rw [hB]
  apply rt_add hcfg hact (by decide) rfl (h2P b1 hb1) (hsh1 b2 hb2) (hadd1 b1 b2 hb1 hb2)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (hadd1 b1 b2 hb1 hb2) (fitsNum_small 136 (by decide)) (by decide) (by rw [hB]; exact hsh2 b1 b2 hb1 hb2); rw [hB]
  apply rt_add hcfg hact (by decide) rfl (h2P b0 hb0) (hsh2 b1 b2 hb1 hb2) (by rw [hpkEq]; exact hpkFits b0 b1 b2 hb0 hb1 hb2); rw [hpkEq]
  apply rt_toAlt hact (by decide) rfl
  -- pack a
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (h2P a2 ha2) (fitsNum_small 136 (by decide)) (by decide) (by rw [hB]; exact hsh1 a2 ha2); rw [hB]
  apply rt_add hcfg hact (by decide) rfl (h2P a1 ha1) (hsh1 a2 ha2) (hadd1 a1 a2 ha1 ha2)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl (hadd1 a1 a2 ha1 ha2) (fitsNum_small 136 (by decide)) (by decide) (by rw [hB]; exact hsh2 a1 a2 ha1 ha2); rw [hB]
  apply rt_add hcfg hact (by decide) rfl (h2P a0 ha0) (hsh2 a1 a2 ha1 ha2) (by rw [hpkEq]; exact hpkFits a0 a1 a2 ha0 ha1 ha2); rw [hpkEq]
  apply rt_fromAlt hact (by decide) rfl
  -- mul + fold85
  apply rt_mul hcfg hact (by decide) rfl (hpkFits a0 a1 a2 ha0 ha1 ha2) (hpkFits b0 b1 b2 hb0 hb1 hb2) (by rw [hprod]; exact hprodFits); rw [hprod]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_85]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hprodFits hpad85
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide) (by rw [hdecHi]; exact hhiFits); rw [hdecHi]
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl hhiFits (fitsNum_small 7 (by decide)) hhi7Fits
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide) (by rw [hdecLo]; exact hloFits); rw [hdecLo]
  apply rt_add hcfg hact (by decide) rfl hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits); rw [Int.add_comm, hfold]
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn58_UNPK_SK hact (by decide) rfl hlk58 decode_mv3FnBody_58
    ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0', hr1', hr2', rfl, by rw [hc0, hc1, hc2]⟩
  exact runsTo_refl _

/-- **Generalized `mv3FnBody_36` (`MULE_PK`, 34 ops):** supports unreduced `PackedBound (2 * PNat)` inputs
    (used in the `ROLE_HEAD` 22-digit loop for `(x^2 + P - 7) * x`!). -/
theorem cert_mv3_fn36_MULE_PK_unred :
    FnSpec mv3FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (wa wb : Int) (rest : List ByteArray),
        PackedBound (2 * PNat) wa ∧ PackedBound (2 * PNat) wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, wa, wb, rest, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h2Plt : 2 * PNat < 256 ^ 17 := by decide
  have hua : unpack17 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) =
      ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  have hub : unpack17 (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hua, hub]
  have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩ :=
    mule_fold85_algebra_2P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
  let s0 := a0 * b0; let s1 := a0 * b1 + a1 * b0; let s2 := a0 * b2 + a1 * b1 + a2 * b0
  let s3 := a1 * b2 + a2 * b1; let s4 := a2 * b2
  let lo := s0 + 256 ^ 17 * (s1 + 256 ^ 17 * s2)
  let hi := s3 + 256 ^ 17 * s4
  let r0 := s0 + 7 * s3; let r1 := s1 + 7 * s4; let r2 := s2
  have h60lt : 60 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
  have hr0' : r0 < 128 * 256 ^ 16 := by omega
  have hr1' : r1 < 128 * 256 ^ 16 := by omega
  have hr2' : r2 < 128 * 256 ^ 16 := by omega
  have hpkFitsA : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hpkFitsB : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    packedBound_fitsNum (M := 2 * PNat) (by decide) ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hprodFits : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := fitsNum_lo_hi85 hlo hhi
  have hresFits : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfold]; exact packedBound_fitsNum (M := 60 * PNat ^ 2) (by decide) ⟨r0, r1, r2, hr0, hr1, hr2, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have hloFits : FitsNum (Int.ofNat lo) :=
    fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) (lt_pow51_of_128 hlo)
  have hhiFits : FitsNum (Int.ofNat hi) :=
    fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) (lt_pow34_of_128 hhi)
  have hhi7Fits : FitsNum (Int.ofNat hi * 7) := by
    have hlt : hi * 7 < 256 ^ 35 := by
      have h1 : hi * 7 < 128 * 256 ^ 33 * 7 := Nat.mul_lt_mul_of_pos_right hhi (by decide)
      have h2 : 128 * 256 ^ 33 * 7 < 256 ^ 35 := by
        rw [Nat.mul_right_comm, show 256 ^ 35 = 256 ^ 2 * 256 ^ 33 by rw [← Nat.pow_add]]
        exact Nat.mul_lt_mul_of_pos_right (by decide : 128 * 7 < 256 ^ 2) (Nat.pow_pos (by decide : 0 < 256))
      exact Nat.lt_trans h1 h2
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) hlt
  have hPre : RunsTo 11
      { ops := mv3FnOps_36, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) ::
                 encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_36, ip := 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))) (by decide)
    apply rt_mul hcfg hact (by decide) rfl hpkFitsA hpkFitsB (by rw [hprod]; exact hprodFits); rw [hprod]
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_85]
    apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hprodFits hpad85
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_51]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide) (by rw [hdecHi]; exact hhiFits); rw [hdecHi]
    apply rt_smallInt 7 hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hhiFits (fitsNum_small 7 (by decide)) hhi7Fits
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide) (by rw [hdecLo]; exact hloFits); rw [hdecLo]
    apply rt_add hcfg hact (by decide) rfl hhi7Fits hloFits (by rw [Int.add_comm]; exact hresFits); rw [Int.add_comm, hfold]
    exact runsTo_refl _
  have hCan := run_canon17_block mv3FnOps_36 11 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { ops := mv3FnOps_36, ip := 11, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    r0 r1 r2 rest hr0' hr1' hr2' rfl hcfg hact rfl rfl rfl
  dsimp only at hCan
  have hresEq : pack17 ⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ =
      pack17 (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩) := by
    rw [hc0, hc1, hc2]
  rw [hresEq] at hCan
  exact rt_cast_cost (by decide) (runsTo_trans hPre hCan)

/-! ## Section 4: Loop Helpers (`P_PK`, `ALT_DRAIN_SENTINEL`, `EXPAND_EQ`, `EXP_TO_BLOB`, `AIR_STATE_LOOP`) -/

theorem cert_mv3_fn56_P_PK :
    FnSpec mv3FnOps_56 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 1 ∧ sout = encodeScriptNum P_PACKED :: sin ∧ altOut = alt ∧ fnOut = fn) := by
  rw [mv3_ops_56_eq]; exact cert_mv2_fn59_P_PK

theorem cert_mv3_fn6_ALT_DRAIN_SENTINEL :
    FnSpec mv3FnOps_6 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ fnOut = fn ∧
      ∃ (d0 d1 d2 topRem : ByteArray) (items : List Int) (sent : Int)
        (rest altRest : List ByteArray),
        (∀ x ∈ items, 0 ≤ x ∧ FitsNum x) ∧ sent < 0 ∧ FitsNum sent ∧ topRem.size ≤ 10000 ∧
        cost = 9 + 5 * (items.length + 1) ∧
        sin = d0 :: d1 :: d2 :: rest ∧
        alt = items.map encodeScriptNum ++ encodeScriptNum sent :: topRem :: altRest ∧
        sout = encodeBool (topRem.size == 0) :: (items.reverse.map encodeScriptNum ++ rest) ∧
        altOut = topRem :: altRest) := by
  rw [mv3_ops_6_eq]; exact cert_mv2_fn44_ALT_DRAIN_SENTINEL

-- Small byte-encoding helpers for Section 4 & Section 5
theorem mv3_b19_eq : ByteArray.mk #[0x13] = encodeScriptNum (Int.ofNat 19) :=
  (encodeScriptNum_of_pos_bytes 19 [0x13] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b22_eq : ByteArray.mk #[0x16] = encodeScriptNum (Int.ofNat 22) :=
  (encodeScriptNum_of_pos_bytes 22 [0x16] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b24_eq : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b25_eq : ByteArray.mk #[0x19] = encodeScriptNum (Int.ofNat 25) :=
  (encodeScriptNum_of_pos_bytes 25 [0x19] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b28_eq : ByteArray.mk #[0x1c] = encodeScriptNum (Int.ofNat 28) :=
  (encodeScriptNum_of_pos_bytes 28 [0x1c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b96_eq : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b264_eq : ByteArray.mk #[0x08, 0x01] = encodeScriptNum (Int.ofNat 264) :=
  (encodeScriptNum_of_pos_bytes 264 [0x08, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b432_eq : ByteArray.mk #[0xb0, 0x01] = encodeScriptNum (Int.ofNat 432) :=
  (encodeScriptNum_of_pos_bytes 432 [0xb0, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b456_eq : ByteArray.mk #[0xc8, 0x01] = encodeScriptNum (Int.ofNat 456) :=
  (encodeScriptNum_of_pos_bytes 456 [0xc8, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b648_eq : ByteArray.mk #[0x88, 0x02] = encodeScriptNum (Int.ofNat 648) :=
  (encodeScriptNum_of_pos_bytes 648 [0x88, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b672_eq : ByteArray.mk #[0xa0, 0x02] = encodeScriptNum (Int.ofNat 672) :=
  (encodeScriptNum_of_pos_bytes 672 [0xa0, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
theorem mv3_b696_eq : ByteArray.mk #[0xb8, 0x02] = encodeScriptNum (Int.ofNat 696) :=
  (encodeScriptNum_of_pos_bytes 696 [0xb8, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem mv3_neg1_eq : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem mv3_pack17_sub_add_P {M : Nat} {w : Int} {p : EF3}
    (hw : PackedBound M w) (hp : p.canonical) :
    PackedBound (M + PNat) (w - pack17 p + P_PACKED) := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hp0 := fpCanon_toNat_lt hp.1; have hp1 := fpCanon_toNat_lt hp.2.1; have hp2 := fpCanon_toNat_lt hp.2.2
  refine ⟨x0 + PNat - p.c0.toNat, x1 + PNat - p.c1.toNat, x2 + PNat - p.c2.toNat, by omega, by omega, by omega, ?_⟩
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hPeq : P = Int.ofNat PNat := by decide
  unfold pack17 P_PACKED
  rw [hB1, hB2, hPeq, ← ofNat_toNat_eq hp.1.1, ← ofNat_toNat_eq hp.2.1.1, ← ofNat_toNat_eq hp.2.2.1]
  have hnat : ∀ (B a0 a1 a2 b0 b1 b2 q : Nat), b0 ≤ q → b1 ≤ q → b2 ≤ q →
      (a0 + B * (a1 + B * a2)) + (q + q * B + q * (B * B)) =
      (b0 + b1 * B + b2 * (B * B)) + ((a0 + q - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2))) := by
    intro B a0 a1 a2 b0 b1 b2 q hb0 hb1 hb2
    have e0 : b0 + (a0 + q - b0) = a0 + q := by omega
    have e1 : b1 + (a1 + q - b1) = a1 + q := by omega
    have e2 : b2 + (a2 + q - b2) = a2 + q := by omega
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have c1 : B * a1 = a1 * B := Nat.mul_comm _ _
    have c2 : B * (B * a2) = a2 * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have c3 : B * (a1 + q - b1) = (a1 + q - b1) * B := Nat.mul_comm _ _
    have c4 : B * (B * (a2 + q - b2)) = (a2 + q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [c1, c2, c3, c4]
    have g1 : b1 * B + (a1 + q - b1) * B = a1 * B + q * B := by rw [← Nat.add_mul, e1, Nat.add_mul]
    have g2 : b2 * (B * B) + (a2 + q - b2) * (B * B) = a2 * (B * B) + q * (B * B) := by rw [← Nat.add_mul, e2, Nat.add_mul]
    omega
  have hcast := congrArg Int.ofNat (hnat (256 ^ 17) x0 x1 x2 p.c0.toNat p.c1.toNat p.c2.toNat PNat (by omega) (by omega) (by omega))
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast ⊢
  omega

private theorem mv3_one_sub_pack17_bound (r : EF3) (hr : r.canonical) :
    PackedBound (2 * PNat) (P_PACKED + 1 - pack17 r) := by
  have h1 : P_PACKED + 1 - pack17 r = pack17 EF3.one - pack17 r + P_PACKED := by
    unfold pack17 EF3.one; simp; omega
  rw [h1]
  have h := mv3_pack17_sub_add_P (pack17_packedBound EF3.one (by unfold EF3.one EF3.canonical FpCanon P; decide)) hr
  exact packedBound_mono (by omega) h

private theorem mv3_expandEqStep_props (r : EF3) (M : Nat) (ws acc : List Int)
    (hws : ∀ w ∈ ws, PackedBound M w) (hacc : ∀ w ∈ acc, PackedBound (M + PNat) w) :
    (expandEqStep r ws acc).length = 2 * ws.length + acc.length ∧
    (∀ w ∈ expandEqStep r ws acc, PackedBound (M + PNat) w) := by
  induction ws generalizing acc with
  | nil =>
    refine ⟨by simp [expandEqStep], fun w hw => by
      simp only [expandEqStep, List.mem_reverse] at hw; exact hacc w hw⟩
  | cons w rest ih =>
    simp only [expandEqStep, List.length_cons]
    have hw : PackedBound M w := hws w (List.Mem.head _)
    have hpC : (EF3.mul r (unpack17 w)).canonical := mv2_ef3_mul_canon _ _
    have hprodB : PackedBound (M + PNat) (pack17 (EF3.mul r (unpack17 w))) :=
      packedBound_mono (by omega) (pack17_packedBound _ hpC)
    have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :=
      mv3_pack17_sub_add_P hw hpC
    have hacc' : ∀ u ∈ (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :: pack17 (EF3.mul r (unpack17 w)) :: acc,
        PackedBound (M + PNat) u := by
      intro u hu
      cases hu with
      | head => exact hcompB
      | tail _ hu1 =>
        cases hu1 with
        | head => exact hprodB
        | tail _ hu2 => exact hacc u hu2
    have ⟨hlen, hbd⟩ := ih _ (fun u hu => hws u (List.Mem.tail _ hu)) hacc'
    refine ⟨by simp [List.length_cons] at hlen; omega, hbd⟩

private theorem mv3_removeAt_append_exact (xs : List ByteArray) (item : ByteArray) (rest : List ByteArray) :
    removeAt xs.length (xs ++ item :: rest) = some (item, xs ++ rest) := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [List.length_cons, List.cons_append, removeAt]; rw [ih]

private theorem mv3_fn57_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest : List ByteArray)
    (r : EF3) (M : Nat) (ws altAcc : List Int) (rAlt : List ByteArray)
    (hrC : r.canonical) (hM : M ≤ 42 * PNat) (hwsLen : 1 ≤ ws.length)
    (hws : ∀ w ∈ ws, PackedBound M w) :
    RunsTo (69 * ws.length)
      { ops := mv3FnOps_57, ip := 43, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 42 false :: .loop 28 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_57, ip := 67, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 ByteArray.mk #[0x81] :: rest,
        altStack := (expandEqStep r ws altAcc).reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 28 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk56 := mv3_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  have hlk55 := mv3FnLookup_of_hasTable htbl mv3FnLookup_55
  have hact1 : executionIsActive (.loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 42 false :: .loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf3 := fitsNum_small 3 (by decide)
  induction ws generalizing altAcc with
  | nil => simp at hwsLen
  | cons w tail ih =>
    have hwB : PackedBound M w := hws w (List.Mem.head _)
    have hw42 : PackedBound (42 * PNat) w := packedBound_mono hM hwB
    let prod := pack17 (EF3.mul r (unpack17 w))
    have hprodC : (EF3.mul r (unpack17 w)).canonical := mv2_ef3_mul_canon _ _
    have hprodB : PackedBound PNat prod := pack17_packedBound _ hprodC
    let comp := w - prod + P_PACKED
    have hcompB : PackedBound (M + PNat) comp := mv3_pack17_sub_add_P hwB hprodC
    have hfw : FitsNum w := packedBound_fitsNum (by decide) hw42
    have hfprod : FitsNum prod := packedBound_fitsNum (by decide) hprodB
    have hfPP : FitsNum P_PACKED := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    have hfsub : FitsNum (w - prod) := by
      have hw0 := packedBound_nonneg hw42
      have hwLt : w < 128 * 256 ^ 50 := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hwe⟩ := hw42
        have h42 : 42 * PNat < 127 * 256 ^ 16 := by decide
        have hlt : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 128 * 256 ^ 50 := by
          have hb : 127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16)) < 128 * 256 ^ 50 := by decide
          omega
        rw [hwe]; exact Int.ofNat_lt.mpr hlt
      have hp0 := packedBound_nonneg hprodB
      have hpLt : prod < 128 * 256 ^ 50 := by
        obtain ⟨a0, a1, a2, ha0, ha1, ha2, hpe⟩ := hprodB
        have h1 : PNat < 127 * 256 ^ 16 := by decide
        have hlt2 : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) < 128 * 256 ^ 50 := by
          have hb : 127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16 + 256 ^ 17 * (127 * 256 ^ 16)) < 128 * 256 ^ 50 := by decide
          omega
        rw [hpe]; exact Int.ofNat_lt.mpr hlt2
      exact fitsNum_of_natAbs_lt (w - prod) 51 (by decide) (by omega)
    have hfcomp : FitsNum comp := packedBound_fitsNum (by
      have h1 : M + PNat ≤ 43 * PNat := by omega
      have h2 : 43 * PNat ≤ 128 * 256 ^ 16 := by decide
      omega) hcompB
    let nextTop : Int := match tail with | [] => -1 | w2 :: _ => w2
    have htopEq : (encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
        (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest))[3]? = some (encodeScriptNum nextTop) := by
      cases tail with
      | nil => simp [nextTop, mv3_neg1_eq]
      | cons w2 _ => rfl
    have hfNext : FitsNum nextTop := by
      cases tail with
      | nil => exact fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide)
      | cons w2 _ => exact packedBound_fitsNum (by decide) (packedBound_mono hM (hws w2 (List.Mem.tail _ (List.Mem.head _))))
    have hStep : RunsTo 68
        { ops := mv3FnOps_57, ip := 43, codeSep := cs,
          stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   encodeScriptNum w :: (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 42 false :: .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_57, ip := 66, codeSep := cs,
          stack := encodeBool (decide (nextTop < 0)) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := encodeScriptNum comp :: encodeScriptNum prod :: (altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt),
          controlStack := .loop 42 false :: .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 44 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))) (by decide)
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_roll hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x4e]) hcfg hact2 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv3_fn55_MUL_COL17_CANON_packed hact2 (by decide) rfl hlk55 decode_mv3FnBody_55
        ⟨hcfg, rfl, rfl, rfl, r, w, _, hrC, hw42, rfl, rfl⟩
      apply rt_dup hact2 (by decide) rfl
      apply rt_toAlt hact2 (by decide) rfl
      apply rt_sub hcfg hact2 (by decide) rfl hfw hfprod hfsub
      apply rt_smallInt 14 hact2 (by decide) rfl
      apply rt_invoke cert_mv3_fn56_P_PK hact2 (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_add hcfg hact2 (by decide) rfl hfsub hfPP hfcomp
      apply rt_toAlt hact2 (by decide) rfl
      apply rt_smallInt 3 hact2 (by decide) rfl
      apply rt_pick hcfg hact2 (by decide) rfl hf3 (by simpa using htopEq)
      apply rt_push .op0 ByteArray.empty hcfg hact2 (by decide) rfl (by decide) (by decide)
      rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
      apply rt_lt hcfg hact2 (by decide) rfl hfNext (fitsNum_small 0 (by decide))
      exact runsTo_refl _
    cases tail with
    | nil =>
      have hlt : decide ((-1 : Int) < 0) = true := by decide
      dsimp only [nextTop] at hStep; rw [hlt] at hStep
      simp only [expandEqStep, List.reverse_reverse, List.map_nil, List.nil_append]
      refine rt_cast_cost (c1 := 68 + 1) (by simp) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 42 (.loop 28 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
    | cons w2 tail2 =>
      have hw2nn : 0 ≤ w2 := packedBound_nonneg (hws w2 (List.Mem.tail _ (List.Mem.head _)))
      have hlt : decide (w2 < 0) = false := decide_eq_false (by omega)
      dsimp only [nextTop] at hStep; rw [hlt] at hStep
      have hrec := ih (comp :: prod :: altAcc) (by simp) (fun u hu => hws u (List.Mem.tail _ hu))
      simp only [expandEqStep]
      refine rt_cast_cost (c1 := 68 + 1 + 69 * (w2 :: tail2).length) (by simp; omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 42 (.loop 28 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)

private theorem mv3_fn57_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (k : Nat) (hk16 : k ≤ 16)
    (rest altOut : List ByteArray) (j : Nat) (remBuf : ByteArray) (ws : List Int) (M : Nat)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hremSz : remBuf.size = 24 * j)
    (hremC : ∀ i < j, (decodeEF3_24 (remBuf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : 1 ≤ ws.length) (hwsB : ∀ w ∈ ws, PackedBound M w) (hM : M + (j - 1) * PNat ≤ 42 * PNat) :
    RunsTo (103 * j + 79 * (ws.length * (2 ^ j - 1)))
      { ops := mv3FnOps_57, ip := 29, codeSep := cs,
        stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := .loop 28 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_57, ip := 70, codeSep := cs,
        stack := (expandEqRounds (decodeEF3List remBuf j).reverse ws).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk11 := mv3FnLookup_of_hasTable htbl mv3FnLookup_11
  have hlk50 := mv3FnLookup_of_hasTable htbl mv3FnLookup_50
  have hlk6 := mv3FnLookup_of_hasTable htbl mv3FnLookup_6
  have hact1 : executionIsActive (.loop 28 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction j generalizing remBuf ws M with
  | zero => omega
  | succ m ih =>
    let rRem := remBuf.extract 0 (24 * m)
    let rCur := remBuf.extract (24 * m) (24 * (m + 1))
    let rEF := decodeEF3_24 rCur
    have hrRemSz : rRem.size = 24 * m := by rw [ba_size_extract remBuf 0 (24 * m) (by omega), hremSz]; omega
    have hrCurSz : rCur.size = 24 := by rw [ba_size_extract remBuf (24 * m) (24 * (m + 1)) (by omega), hremSz]; omega
    have hrEFC : rEF.canonical := hremC m (by omega)
    have hsubEq : Int.ofNat remBuf.size - Int.ofNat 24 = Int.ofNat (24 * m) := by
      rw [hremSz]; simp only [Int.ofNat_eq_natCast]; omega
    have hO1 : RunsTo 86
        { ops := mv3FnOps_57, ip := 29, codeSep := cs,
          stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_57, ip := 43, codeSep := cs,
          stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                   (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 42 false :: .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + 49 + 1))))))))))))) (by decide)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [mv3_b24_eq]
      apply rt_sub hcfg hact1 (by decide) rfl (fitsNum_small remBuf.size (by omega)) (fitsNum_small 24 (by decide))
        (by rw [hsubEq]; exact fitsNum_small (24 * m) (by omega))
      rw [hsubEq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega)) (by omega)
      rw [hremSz]
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_op1Negate hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv3_fn11_UNP_3X_U64_ALT hact1 (by decide) rfl hlk11 decode_mv3FnBody_11
        ⟨hcfg, htbl, rfl, rfl, rfl, rCur, _, hrCurSz, rfl, rfl⟩
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv3_fn50_COLSK hact1 (by decide) rfl hlk50 decode_mv3FnBody_50
        ⟨hcfg, htbl, rfl, rfl, rfl, rEF, _, hrEFC, rfl, rfl⟩
      exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
    have hM42 : M ≤ 42 * PNat := by omega
    have hInn := mv3_fn57_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest rEF M ws []
      (rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut) hrEFC hM42 hwsLen hwsB
    let ws' := expandEqStep rEF ws []
    have ⟨hws'Len, hws'B⟩ := mv3_expandEqStep_props rEF M ws [] hwsB (fun _ h => by cases h)
    have hws'Len2 : ws'.length = 2 * ws.length := by simpa using hws'Len
    have hws'NN : ∀ w ∈ ws', 0 ≤ w := fun w hw => packedBound_nonneg (hws'B w hw)
    have hws'Fits : ∀ w ∈ ws', FitsNum w := fun w hw =>
      packedBound_fitsNum (by
        have h1 : M + PNat ≤ 43 * PNat := by omega
        have h2 : 43 * PNat ≤ 128 * 256 ^ 16 := by decide
        omega) (hws'B w hw)
    have hws'RevNN : ∀ x ∈ ws'.reverse, 0 ≤ x ∧ FitsNum x := fun x hx => by
      have hx' := List.mem_reverse.mp hx
      exact ⟨hws'NN x hx', hws'Fits x hx'⟩
    have hDrain : RunsTo (16 + 5 * ws'.length)
        { ops := mv3FnOps_57, ip := 67, codeSep := cs,
          stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                   ByteArray.mk #[0x81] :: rest,
          altStack := ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_57, ip := 69, codeSep := cs,
          stack := encodeBool (rRem.size == 0) ::
                   (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (9 + 5 * (ws'.reverse.length + 1)) + 0))
        (by rw [List.length_reverse]; omega)
      apply rt_push (.direct 1) (ByteArray.mk #[0x38]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_mv3_fn6_ALT_DRAIN_SENTINEL hact1 (by decide) rfl hlk6 decode_mv3FnBody_6
        ⟨hcfg, rfl, _, _, _, rRem, ws'.reverse, -1, ByteArray.mk #[0x81] :: rest,
         encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut, hws'RevNN, by decide,
         fitsNum_of_natAbs_lt (-1) 1 (by decide) (by decide), by omega, rfl, rfl,
         by rw [mv3_neg1_eq], by rw [List.reverse_reverse], rfl⟩
      exact runsTo_refl _
    have hBody := runsTo_trans (runsTo_trans hO1 hInn) hDrain
    have hsplitRev : (decodeEF3List remBuf (m + 1)).reverse = rEF :: (decodeEF3List rRem m).reverse := by
      simp only [decodeEF3List, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact congrArg (List.cons rEF) (congrArg List.reverse
        (mv2_decodeEF3List_extract_prefix remBuf m m (Nat.le_refl _) (by omega)).symm)
    rw [hsplitRev]; simp only [expandEqRounds]
    cases m with
    | zero =>
      have hrRemE : rRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change rRem.size = 0; rw [hrRemSz]
        · intro i hi; change i < rRem.size at hi; omega
      have hcond : (rRem.size == 0) = true := by rw [hrRemSz]; rfl
      rw [hcond, hrRemE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_57, ip := 69, codeSep := cs,
          stack := encodeBool true :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        28 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
      exact rt_cast_cost (by rw [hws'Len2]; omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (rRem.size == 0) = false := by rw [hrRemSz]; simp [BEq.beq]
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_57, ip := 69, codeSep := cs,
          stack := encodeBool false :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 28 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        28 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
      have hrRemC : ∀ i < m' + 1, (decodeEF3_24 (rRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract remBuf 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
        dsimp only [rRem]; rw [hex]; exact hremC i (by omega)
      have hMnext : M + PNat + (m' + 1 - 1) * PNat ≤ 42 * PNat := by
        have h1 : (m' + 1 + 1 - 1) * PNat = PNat + m' * PNat := by
          rw [show m' + 1 + 1 - 1 = 1 + m' by omega, Nat.add_mul, Nat.one_mul]
        rw [h1] at hM; simp only [Nat.add_sub_cancel]; rw [Nat.add_assoc]; exact hM
      have hRec := ih rRem ws' (M + PNat) (by omega) (by omega) hrRemSz hrRemC (by rw [hws'Len2]; omega) hws'B hMnext
      have hpow : ws.length * (2 ^ (m' + 1 + 1) - 1) = ws.length + 2 * ws.length * (2 ^ (m' + 1) - 1) := by
        have hge : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ _ (by decide)
        have hp : 2 ^ (m' + 1 + 1) = 2 * 2 ^ (m' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        have hsub : 2 * 2 ^ (m' + 1) - 1 = 1 + 2 * (2 ^ (m' + 1) - 1) := by omega
        rw [hsub, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm ws.length 2]
      exact rt_cast_cost (by rw [hws'Len2, hpow]; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-- **Certified `mv3FnBody_57` (`EXPAND_EQ`, 75 ops):** expands `k` canonical `EF3` challenges
    (`2 ≤ k ≤ 16`) into the `2^k` packed-17B multilinear equality tensor `expandEqSpec`. -/
theorem cert_mv3_fn57_EXPAND_EQ :
    FnSpec mv3FnOps_57 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (rBuf : ByteArray) (rest : List ByteArray),
        2 ≤ k ∧ k ≤ 16 ∧ rBuf.size = 24 * k ∧
        (∀ i < k, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 63 + 103 * (k - 1) + 79 * (2 ^ k - 2) ∧
        sin = rBuf :: rest ∧
        sout = (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, rBuf, rest, hk2, hk16, hrSz, hrCanon, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk11 := mv3FnLookup_of_hasTable htbl mv3FnLookup_11
  have hlk27 := mv3FnLookup_of_hasTable htbl mv3FnLookup_27
  have hlk56 := mv3_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  let rInitRem := rBuf.extract 0 (24 * (k - 1))
  let rLast := rBuf.extract (24 * (k - 1)) (24 * k)
  let rLastEF := decodeEF3_24 rLast
  have hrInitSz : rInitRem.size = 24 * (k - 1) := by rw [ba_size_extract _ 0 _ (by omega), hrSz]; omega
  have hrLastSz : rLast.size = 24 := by rw [ba_size_extract _ _ _ (by omega), hrSz]; omega
  have hrLastC : rLastEF.canonical := by
    have he : rLast = rBuf.extract (24 * (k - 1)) (24 * (k - 1 + 1)) := by
      dsimp only [rLast]; rw [show k - 1 + 1 = k by omega]
    rw [show rLastEF = decodeEF3_24 (rBuf.extract (24 * (k - 1)) (24 * (k - 1 + 1))) by rw [← he]]
    exact hrCanon (k - 1) (by omega)
  let v1 := pack17 rLastEF
  let v0 := P_PACKED + 1 - v1
  have hv1B : PackedBound (2 * PNat) v1 := packedBound_mono (by omega) (pack17_packedBound _ hrLastC)
  have hv0B : PackedBound (2 * PNat) v0 := mv3_one_sub_pack17_bound _ hrLastC
  have h2kBound : 2 ^ k ≤ 65536 := by
    have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk16; omega
  have hf2k : FitsNum (Int.ofNat (2 ^ k)) := fitsNum_small (2 ^ k) (by omega)
  have hdiv : Int.tdiv (Int.ofNat rBuf.size) (Int.ofNat 24) = Int.ofNat k := by
    rw [hrSz]
    have ht : Int.tdiv (Int.ofNat (24 * k)) (Int.ofNat 24) = Int.ofNat ((24 * k) / 24) := rfl
    rw [ht, Nat.mul_div_right k (by decide)]
  have hshl : Int.ofNat 1 * Int.ofNat (2 ^ k) = Int.ofNat (2 ^ k) := Int.one_mul _
  have hsubInit : Int.ofNat rBuf.size - Int.ofNat 24 = Int.ofNat (24 * (k - 1)) := by
    rw [hrSz]; simp only [Int.ofNat_eq_natCast]; omega
  have hPre : RunsTo 58
      { ops := mv3FnOps_57, ip := 0, codeSep := cs, stack := rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_57, ip := 29, codeSep := cs,
        stack := encodeScriptNum v1 :: encodeScriptNum v0 :: ByteArray.mk #[0x81] :: rest,
        altStack := rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := .loop 28 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hf0 : FitsNum rLastEF.c0 := fitsNum_canon hrLastC.1
    have hf1 : FitsNum rLastEF.c1 := fitsNum_canon hrLastC.2.1
    have hf2 : FitsNum rLastEF.c2 := fitsNum_canon hrLastC.2.2
    have hf2b : FitsNum (rLastEF.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hrLastC.2.2.1 (by decide))
        (Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide)) (by decide)
    have hf12 : FitsNum (rLastEF.c1 + rLastEF.c2 * B136) :=
      fitsNum_of_nonneg_lt (bound := P + P * B136) (Int.add_nonneg hrLastC.2.1.1 (Int.mul_nonneg hrLastC.2.2.1 (by decide)))
        (by have := Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide : (0 : Int) < B136); have := hrLastC.2.1.2; omega) (by decide)
    have hfhor : FitsNum ((rLastEF.c1 + rLastEF.c2 * B136) * B136) :=
      fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
        (Int.mul_nonneg (Int.add_nonneg hrLastC.2.1.1 (Int.mul_nonneg hrLastC.2.2.1 (by decide))) (by decide))
        (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide : (0 : Int) < B136); have := hrLastC.2.1.2; omega) (by decide)) (by decide)
    have hv1Eq : rLastEF.c0 + (rLastEF.c1 + rLastEF.c2 * B136) * B136 = v1 := pack17_horner_comm rLastEF
    have hfv1 : FitsNum v1 := packedBound_fitsNum (by decide) hv1B
    have hfv0 : FitsNum v0 := packedBound_fitsNum (by decide) hv0B
    have hfPP : FitsNum P_PACKED := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    have hfPP1 : FitsNum (P_PACKED + 1) := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 23 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + 1)))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_over hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_nip hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv3_b24_eq]
    apply rt_div hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) (fitsNum_small 24 (by decide)) (by decide)
      (by rw [hdiv]; exact fitsNum_small k (by omega))
    rw [hdiv]
    apply rt_lshift hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (fitsNum_small k (by omega)) (by omega)
      (by rw [hshl]; exact hf2k)
    rw [hshl]
    apply rt_toAlt hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv3_b24_eq]
    apply rt_sub hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) (fitsNum_small 24 (by decide))
      (by rw [hsubInit]; exact fitsNum_small (24 * (k - 1)) (by omega))
    rw [hsubInit]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small (24 * (k - 1)) (by omega)) (by omega)
    rw [hrSz]
    apply rt_swap hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    apply rt_op1Negate hact (by decide) rfl
    apply rt_swap hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x3b]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn11_UNP_3X_U64_ALT hact (by decide) rfl hlk11 decode_mv3FnBody_11
      ⟨hcfg, htbl, rfl, rfl, rfl, rLast, _, hrLastSz, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn27_PACK17_HORNER_PART hact (by decide) rfl hlk27 decode_mv3FnBody_27
      ⟨hcfg, rfl, rfl, rfl, rLastEF.c1, rLastEF.c2, _, hf1, hf2, hf2b, hf12, hfhor, rfl, rfl⟩
    apply rt_add hcfg hact (by decide) rfl hf0 hfhor (by rw [hv1Eq]; exact hfv1)
    rw [hv1Eq]
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 14 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn56_P_PK hact (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by decide) rfl hfPP hfPP1
    apply rt_swap hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl hfPP1 hfv1 hfv0
    apply rt_swap hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hrInitC : ∀ i < k - 1, (decodeEF3_24 (rInitRem.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract rBuf 0 (24 * (k - 1)) (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [rInitRem]; rw [hex]; exact hrCanon i (by omega)
  have hwsInit : ∀ w ∈ [v1, v0], PackedBound (2 * PNat) w := by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw1 | hw2
    · exact hw1 ▸ hv1B
    · exact hw2 ▸ hv0B
  have hMInit : 2 * PNat + (k - 1 - 1) * PNat ≤ 42 * PNat := by
    have hle : 2 + (k - 1 - 1) ≤ 42 := by omega
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right PNat hle
  have hMain := mv3_fn57_outer tx idx cfg fnOut hcfg htbl cs ctrl hact k hk16 rest altOut
    (k - 1) rInitRem [v1, v0] (2 * PNat) (by omega) (Nat.le_refl _) hrInitSz hrInitC
    (by simp) hwsInit hMInit
  have hSpecEq : expandEqRounds (decodeEF3List rInitRem (k - 1)).reverse [v1, v0] =
                 expandEqSpec (decodeEF3List rBuf k) := by
    unfold expandEqSpec
    have hsplit : (decodeEF3List rBuf k).reverse = rLastEF :: (decodeEF3List rInitRem (k - 1)).reverse := by
      have hkEq : k = (k - 1) + 1 := by omega
      have h1 : decodeEF3List rBuf k = decodeEF3List rBuf (k - 1) ++ [rLastEF] := by
        conv => lhs; rw [hkEq]; unfold decodeEF3List
        have he : rBuf.extract (24 * (k - 1)) (24 * (k - 1 + 1)) = rLast :=
          congrArg (fun n => rBuf.extract (24 * (k - 1)) (24 * n)) hkEq.symm
        rw [he]
      rw [h1, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact congrArg (List.cons rLastEF) (congrArg List.reverse
        (mv2_decodeEF3List_extract_prefix rBuf (k - 1) (k - 1) (Nat.le_refl _) (by omega)).symm)
    rw [hsplit]
  have hOutLen : ((expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum).length = 2 ^ k := by
    have hcr : ∀ r ∈ decodeEF3List rBuf k, r.canonical := by
      have hgen : ∀ n, n ≤ k → ∀ r ∈ decodeEF3List rBuf n, r.canonical := by
        intro n; induction n with
        | zero => intro _ r hr; cases hr
        | succ m ihm =>
          intro hm r hr; simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hr
          rcases hr with hl | rfl
          · exact ihm (by omega) r hl
          · exact hrCanon m (by omega)
      exact hgen k (Nat.le_refl _)
    rw [List.length_map, (mv2_expandEqSpec_props _ (by rw [mv2_decodeEF3List_length]; omega) hcr).1, mv2_decodeEF3List_length]
  have hPost : RunsTo 5
      { ops := mv3FnOps_57, ip := 70, codeSep := cs,
        stack := (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_57, ip := mv3FnOps_57.size, codeSep := cs,
        stack := (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl hf2k (by rw [← hOutLen]; exact mv3_removeAt_append_exact _ _ _)
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  rw [hSpecEq] at hMain
  have h2pow : 2 * (2 ^ (k - 1) - 1) = 2 ^ k - 2 := by
    have hge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have hp : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
    omega
  exact rt_cast_cost (by simp only [List.length_cons, List.length_nil] at hMain ⊢; rw [h2pow] at hMain; omega)
    (runsTo_trans (runsTo_trans hPre hMain) hPost)

private theorem mv3_fn76_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest altOut : List ByteArray) :
    ∀ (ws : List Int) (accBuf : ByteArray),
      1 ≤ ws.length → 24 * ws.length + accBuf.size ≤ 10000 →
      (∀ w ∈ ws, PackedBound (42 * PNat) w) →
      RunsTo (52 * ws.length)
        { ops := mv3FnOps_76, ip := 13, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat ws.length) :: accBuf :: (ws.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_76, ip := 26, codeSep := cs,
          stack := encodeScriptNum 0 :: expandEqBytesAcc ws accBuf :: rest,
          altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 12 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hlk43 := mv3_lk_small htbl 4 0x04 mv3FnBody_43 (mv3_enc_small 4 (by decide) (by decide)) mv3FnLookup_43
  intro ws
  induction ws with
  | nil => intro _ h1; simp at h1
  | cons w tail ih =>
    intro accBuf _ hsz hwsB
    have hwB : PackedBound (42 * PNat) w := hwsB w (List.Mem.head _)
    obtain ⟨x0, x1, x2, hx0, hx1, hx2, hwEq⟩ := hwB
    have hle42 : 42 * PNat ≤ 128 * 256 ^ 16 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have hunp : unpack17 w = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      have h17 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
      rw [hwEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have hunpC : (unpack17 w).canonical := by
      rw [hunp]
      exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
             ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
    let acc' := encodeEF3_24 (unpack17 w) ++ accBuf
    have hpkSz : (encodeEF3_24 (unpack17 w)).size = 24 := encodeEF3_24_size _
    have hacc'Sz : acc'.size = 24 + accBuf.size := by rw [mv2_ba_size_append, hpkSz]
    have hsub1 : Int.ofNat (tail.length + 1) - 1 = Int.ofNat tail.length := by simp only [Int.ofNat_eq_natCast]; omega
    have hBody : RunsTo 51
        { ops := mv3FnOps_76, ip := 13, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (tail.length + 1)) :: accBuf :: encodeScriptNum w :: (tail.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_76, ip := 25, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat tail.length == 0) then 1 else 0) ::
                   encodeScriptNum (Int.ofNat tail.length) :: acc' :: (tail.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 19 + (1 + (1 + 20 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) (by decide)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 7 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn58_UNPK_SK hact1 (by decide) rfl hlk58 decode_mv3FnBody_58
        ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, hx0', hx1', hx2', by rw [← hwEq], rfl⟩
      rw [show encodeScriptNum (Int.ofNat x2 % P) :: encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x0 % P) :: (tail.map encodeScriptNum ++ rest) =
               encodeScriptNum (unpack17 w).c2 :: encodeScriptNum (unpack17 w).c1 :: encodeScriptNum (unpack17 w).c0 :: (tail.map encodeScriptNum ++ rest) by rw [hunp]]
      apply rt_smallInt 4 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn43_PK_EF hact1 (by decide) rfl hlk43 decode_mv3FnBody_43
        ⟨hcfg, rfl, rfl, rfl, unpack17 w, _, hunpC, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_cat hcfg hact1 (by decide) rfl (by change acc'.size ≤ 10000; rw [hacc'Sz]; simp at hsz; omega)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_1sub hcfg hact1 (by decide) rfl (fitsNum_small (tail.length + 1) (by simp at hsz; omega))
        (by rw [hsub1]; exact fitsNum_small tail.length (by simp at hsz; omega))
      rw [hsub1]
      apply rt_dup hact1 (by decide) rfl
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small tail.length (by simp at hsz; omega))
      exact runsTo_refl _
    simp only [expandEqBytesAcc, List.length_cons, List.map_cons, List.cons_append] at hBody ⊢
    cases tail with
    | nil =>
      have hcond : (Int.ofNat 0 == 0) = true := rfl
      simp only [List.length_nil, hcond, ↓reduceIte] at hBody
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_76, ip := 25, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum 0 :: acc' :: rest,
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        12 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by simp) (runsTo_trans hBody hExit)
    | cons w2 tail2 =>
      have hcond : (Int.ofNat (tail2.length + 1) == 0) = false := by simp [BEq.beq]; omega
      simp only [List.length_cons, hcond, Bool.false_eq_true, ↓reduceIte] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_76, ip := 25, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum (Int.ofNat (tail2.length + 1)) :: acc' :: (encodeScriptNum w2 :: tail2.map encodeScriptNum ++ rest),
          altStack := altOut, controlStack := .loop 12 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        12 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have hRec := ih acc' (by simp) (by rw [hacc'Sz]; simp at hsz ⊢; omega) (fun u hu => hwsB u (List.Mem.tail _ hu))
      exact rt_cast_cost (by simp; omega) (runsTo_trans (runsTo_trans hBody hCont) hRec)

/-- **Certified `mv3FnBody_76` (`EXP_TO_BLOB`, 27 ops):** expands `k` canonical `EF3` challenges
    (`2 ≤ k ≤ 8`) into the `24 * 2^k`-byte multilinear equality tensor buffer `expandEqBytesSpec`. -/
theorem cert_mv3_fn76_EXP_TO_BLOB :
    FnSpec mv3FnOps_76 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (rBuf : ByteArray) (rest : List ByteArray),
        2 ≤ k ∧ k ≤ 8 ∧ rBuf.size = 24 * k ∧
        (∀ i < k, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 77 + 103 * (k - 1) + 79 * (2 ^ k - 2) + 52 * 2 ^ k ∧
        sin = rBuf :: rest ∧
        sout = expandEqBytesSpec (decodeEF3List rBuf k) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, rBuf, rest, hk2, hk8, hrSz, hrCanon, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk57 := mv3FnLookup_of_hasTable htbl mv3FnLookup_57
  have h2kBound : 2 ^ k ≤ 256 := by
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8; omega
  have hf2k : FitsNum (Int.ofNat (2 ^ k)) := fitsNum_small (2 ^ k) (by omega)
  have hdiv : Int.tdiv (Int.ofNat rBuf.size) (Int.ofNat 24) = Int.ofNat k := by
    rw [hrSz]
    have ht : Int.tdiv (Int.ofNat (24 * k)) (Int.ofNat 24) = Int.ofNat ((24 * k) / 24) := rfl
    rw [ht, Nat.mul_div_right k (by decide)]
  have hshl : Int.ofNat 1 * Int.ofNat (2 ^ k) = Int.ofNat (2 ^ k) := Int.one_mul _
  have hcr : ∀ r ∈ decodeEF3List rBuf k, r.canonical := by
    have hgen : ∀ n, n ≤ k → ∀ r ∈ decodeEF3List rBuf n, r.canonical := by
      intro n; induction n with
      | zero => intro _ r hr; cases hr
      | succ m ihm =>
        intro hm r hr; simp only [decodeEF3List, List.mem_append, List.mem_singleton] at hr
        rcases hr with hl | rfl
        · exact ihm (by omega) r hl
        · exact hrCanon m (by omega)
    exact hgen k (Nat.le_refl _)
  have ⟨hwsLen, hwsB0⟩ := mv2_expandEqSpec_props (decodeEF3List rBuf k) (by rw [mv2_decodeEF3List_length]; omega) hcr
  rw [mv2_decodeEF3List_length] at hwsLen hwsB0
  have hwsB42 : ∀ w ∈ expandEqSpec (decodeEF3List rBuf k), PackedBound (42 * PNat) w := fun w hw =>
    packedBound_mono (Nat.mul_le_mul_right PNat (by omega)) (hwsB0 w hw)
  have hPre : RunsTo (13 + (63 + 103 * (k - 1) + 79 * (2 ^ k - 2)))
      { ops := mv3FnOps_76, ip := 0, codeSep := cs, stack := rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_76, ip := 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (expandEqSpec (decodeEF3List rBuf k)).length) :: ByteArray.empty ::
                 ((expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest),
        altStack := altOut, controlStack := .loop 12 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hwsLen]
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (63 + 103 * (k - 1) + 79 * (2 ^ k - 2)) + (1 + (1 + 1)))))))))))) (by omega)
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_over hact (by decide) rfl
    apply rt_size hact (by decide) rfl
    apply rt_nip hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv3_b24_eq]
    apply rt_div hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) (fitsNum_small 24 (by decide)) (by decide)
      (by rw [hdiv]; exact fitsNum_small k (by omega))
    rw [hdiv]
    apply rt_lshift hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (fitsNum_small k (by omega)) (by omega)
      (by rw [hshl]; exact hf2k)
    rw [hshl]
    apply rt_toAlt hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x31]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn57_EXPAND_EQ hact (by decide) rfl hlk57 decode_mv3FnBody_57
      ⟨hcfg, htbl, rfl, rfl, k, rBuf, rest, hk2, by omega, hrSz, hrCanon, rfl, rfl, rfl⟩
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have h1le : 1 ≤ (expandEqSpec (decodeEF3List rBuf k)).length := by rw [hwsLen]; exact Nat.one_le_pow k 2 (by decide)
  have hLoop := mv3_fn76_loop tx idx cfg fnOut hcfg htbl cs ctrl hact rest altOut
    (expandEqSpec (decodeEF3List rBuf k)) ByteArray.empty h1le
    (by rw [hwsLen]; change 24 * 2 ^ k + 0 ≤ 10000; omega) hwsB42
  have hDrop : RunsTo 1
      { ops := mv3FnOps_76, ip := 26, codeSep := cs,
        stack := encodeScriptNum 0 :: expandEqBytesAcc (expandEqSpec (decodeEF3List rBuf k)) ByteArray.empty :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_76, ip := mv3FnOps_76.size, codeSep := cs,
        stack := expandEqBytesSpec (decodeEF3List rBuf k) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 0) (by decide)
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by rw [hwsLen]; omega) (runsTo_trans (runsTo_trans hPre hLoop) hDrop)

private theorem mv3_fn29_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasMiniVmV3Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alpha : EF3) (halpha : alpha.canonical)
    (rest altOut : List ByteArray) :
    ∀ (n : Nat) (colBuf stBuf : ByteArray) (acc : Int),
      1 ≤ n → n ≤ 4 → colBuf.size = 24 * n → stBuf.size = 8 * n →
      (∀ i < n, (decodeEF3_24 (colBuf.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < n, FpCanon (Int.ofNat (decodeNatLE (stBuf.extract (8 * i) (8 * (i + 1))).data.toList))) →
      PackedBound (4 * PNat ^ 2) acc →
      RunsTo (120 * n)
        { ops := mv3FnOps_29, ip := 9, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colBuf :: stBuf :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_29, ip := 37, codeSep := cs,
          stack := encodeScriptNum (airStateLoopSpec alpha n colBuf stBuf acc) ::
                   encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ByteArray.empty :: ByteArray.empty :: altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 8 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hlk64 := mv3_lk_small htbl 8 0x08 mv3FnBody_64 (mv3_enc_small 8 (by decide) (by decide)) mv3FnLookup_64
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  intro n
  induction n with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro colBuf stBuf acc _ hm hcolSz hstSz hcolC hstC haccB
    let c0Bs := colBuf.extract 0 24
    let colTail := colBuf.extract 24 colBuf.size
    let s0Bs := stBuf.extract 0 8
    let stTail := stBuf.extract 8 stBuf.size
    have hc0Sz : c0Bs.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
    have hcolTailSz : colTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega), hcolSz]; omega
    have hs0Sz : s0Bs.size = 8 := by rw [ba_size_extract _ 0 8 (by omega)]; omega
    have hstTailSz : stTail.size = 8 * m := by rw [ba_size_extract _ 8 _ (by omega), hstSz]; omega
    let c0 := decodeEF3_24 c0Bs
    let sVal := Int.ofNat (decodeNatLE s0Bs.data.toList)
    let sEF : EF3 := ⟨sVal, 0, 0⟩
    have hc0C : c0.canonical := hcolC 0 (by omega)
    have hsValC : FpCanon sVal := hstC 0 (by omega)
    have hsEFC : sEF.canonical := ⟨hsValC, mv2_ef3_zero_canon.2.1, mv2_ef3_zero_canon.2.2⟩
    have hdiffC : (EF3.sub c0 sEF).canonical := mv2_ef3_sub_canon _ _
    obtain ⟨x0, x1, x2, hx0, hx1, hx2, haccEq⟩ := haccB
    have h4p2 : 4 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by decide
    have hx0' : x0 < 128 * 256 ^ 16 := by omega
    have hx1' : x1 < 128 * 256 ^ 16 := by omega
    have hx2' : x2 < 128 * 256 ^ 16 := by omega
    have hunpEq : unpack17EF3 acc = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
      rw [haccEq]; exact unpack17EF3_of_slots x0 x1 x2 hx0' hx1' hx2'
    let acc' := airStateStep alpha c0Bs s0Bs acc
    have hacc'Eq : acc' = mulCol17Pk (colsk alpha) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ + pack17 (EF3.sub c0 sEF) := by
      unfold acc' airStateStep; rw [hunpEq]
    have hacc'B : PackedBound (4 * PNat ^ 2) acc' := by
      rw [hacc'Eq]
      have hmB := mv2_mulCol17Pk_packedBound alpha _ halpha
        (⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
          ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
          ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩ :
          (⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ : EF3).canonical)
      have hpB : PackedBound PNat (pack17 (EF3.sub c0 sEF)) := pack17_packedBound _ hdiffC
      exact packedBound_mono (by decide) (mv2_packedBound_add hmB hpB)
    have hacc'F : FitsNum acc' := packedBound_fitsNum (by decide) hacc'B
    have hbin2num : decodeScriptNum (s0Bs ++ ByteArray.mk #[0x00]) = sVal := decodeScriptNum_append_zeroByte s0Bs
    have hsValF : FitsNum sVal := fitsNum_canon hsValC
    have hBody : RunsTo 119
        { ops := mv3FnOps_29, ip := 9, codeSep := cs,
          stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colBuf :: stBuf :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_29, ip := 36, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (24 * m) == 0) then 1 else 0) ::
                   encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colTail :: stTail :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 22 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 46 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))) (by decide)
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      rw [mv3_b24_eq]
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_smallInt 8 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn64_UNPF_FAST hact1 (by decide) rfl hlk64 decode_mv3FnBody_64
        ⟨hcfg, htbl, rfl, rfl, rfl, c0Bs, _, hc0Sz, rfl, rfl⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_smallInt 8 hact1 (by decide) rfl
      apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 8 (by decide)) (by omega)
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      have hcatSz : (stBuf.extract 0 8 ++ ByteArray.mk #[0x00]).data.size ≤ 10000 := by
        change (s0Bs ++ ByteArray.mk #[0x00]).size ≤ 10000
        rw [mv2_ba_size_append, hs0Sz]; decide
      apply rt_cat hcfg hact1 (by decide) rfl hcatSz
      apply rt_bin2num hcfg hact1 (by decide) rfl hcatSz (by rw [hbin2num]; exact hsValF)
      rw [hbin2num]
      apply rt_push .op0 ByteArray.empty hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_push .op0 ByteArray.empty hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_smallInt 6 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn39_SUBE hact1 (by decide) rfl hlk39 decode_mv3FnBody_39
        ⟨hcfg, rfl, rfl, rfl, c0, sEF, _, hc0C, hsEFC, rfl, rfl⟩
      apply rt_smallInt 11 hact1 (by decide) rfl
      apply rt_invoke cert_mv3_fn77_ACC_STEP hact1 (by decide) rfl hlk77 decode_mv3FnBody_77
        ⟨hcfg, htbl, rfl, rfl, rfl, alpha, EF3.sub c0 sEF, x0, x1, x2, rest, halpha, hdiffC, hx0', hx1', hx2',
         by rw [← hacc'Eq]; exact hacc'F, by rw [← haccEq], by rw [← hacc'Eq]⟩
      apply rt_fromAlt hact1 (by decide) rfl
      apply rt_size hact1 (by decide) rfl
      have hcolTailSz' : (colBuf.extract 24 colBuf.size).data.size = 24 * m := hcolTailSz
      rw [hcolTailSz']
      apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small (24 * m) (by omega))
      apply rt_swap hact1 (by decide) rfl
      apply rt_toAlt hact1 (by decide) rfl
      exact runsTo_refl _
    simp only [airStateLoopSpec]
    cases m with
    | zero =>
      have hcolE : colTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change colTail.size = 0; rw [hcolTailSz]
        · intro i hi; change i < colTail.size at hi; omega
      have hstE : stTail = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change stTail.size = 0; rw [hstTailSz]
        · intro i hi; change i < stTail.size at hi; omega
      have hcond : (Int.ofNat (24 * 0) == 0) = true := rfl
      rw [hcond, hcolE, hstE] at hBody
      have hExit := runsTo_until_exit
        { ops := mv3FnOps_29, ip := 36, codeSep := cs,
          stack := encodeScriptNum 1 :: encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := ByteArray.empty :: ByteArray.empty :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        8 ctrl (encodeScriptNum 1) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_one
      exact rt_cast_cost (by omega) (runsTo_trans hBody hExit)
    | succ m' =>
      have hcond : (Int.ofNat (24 * (m' + 1)) == 0) = false := by simp [BEq.beq]; omega
      rw [hcond] at hBody
      have hCont := runsTo_until_continue
        { ops := mv3FnOps_29, ip := 36, codeSep := cs,
          stack := encodeScriptNum 0 :: encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 ::
                   encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: rest,
          altStack := colTail :: stTail :: altOut, controlStack := .loop 8 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        8 ctrl (encodeScriptNum 0) _ rfl hact (by dsimp; decide) rfl rfl rfl mv2_toBool_zero
      have hcolTailC : ∀ i < m' + 1, (decodeEF3_24 (colTail.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex := ba_extract_extract colBuf 24 colBuf.size (24 * i) 24 (by omega) (by omega)
        rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 24 + 24 * i = 24 * (i + 1) by omega,
            show 24 * (i + 1) + 24 = 24 * (i + 1 + 1) by omega] at hex
        dsimp only [colTail]; rw [hex]; exact hcolC (i + 1) (by omega)
      have hstTailC : ∀ i < m' + 1, FpCanon (Int.ofNat (decodeNatLE (stTail.extract (8 * i) (8 * (i + 1))).data.toList)) := by
        intro i hi
        have hex := ba_extract_extract stBuf 8 stBuf.size (8 * i) 8 (by omega) (by omega)
        rw [show 8 * i + 8 = 8 * (i + 1) by omega, show 8 + 8 * i = 8 * (i + 1) by omega,
            show 8 * (i + 1) + 8 = 8 * (i + 1 + 1) by omega] at hex
        dsimp only [stTail]; rw [hex]; exact hstC (i + 1) (by omega)
      have hrec := ih colTail stTail acc' (by omega) (by omega) hcolTailSz hstTailSz hcolTailC hstTailC hacc'B
      exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hBody hCont) hrec)

/-- **Certified `mv3FnBody_29` (`AIR_STATE_LOOP`, 40 ops, cost 492):** 4-register boundary loop. -/
theorem cert_mv3_fn29_AIR_STATE_LOOP :
    FnSpec mv3FnOps_29 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 492 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha : EF3) (acc : Int) (stPick : Nat) (stBytes col : ByteArray) (mid : List ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ PackedBound (4 * PNat ^ 2) acc ∧ FitsNum (Int.ofNat stPick) ∧
        stBytes.size = 32 ∧ 96 ≤ col.size ∧ mid.length = 15 ∧
        (encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
         encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
         (mid ++ col :: rest))[stPick]? = some stBytes ∧
        (∀ i < 4, (decodeEF3_24 (col.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 4, FpCanon (Int.ofNat (decodeNatLE (stBytes.extract (8 * i) (8 * (i + 1))).data.toList))) ∧
        let acc' := airStateLoopSpec alpha 4 (col.extract 0 96) stBytes acc
        sin = encodeScriptNum (Int.ofNat stPick) :: encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest) ∧
        sout = ByteArray.empty :: encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, acc, stPick, stBytes, col, mid, rest,
     halpha, haccB, hstPickF, hstSz, hcolSz, hmidLen, hpickSt, hcolC, hstC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let col96 := col.extract 0 96
  have hcol96Sz : col96.size = 96 := by rw [ba_size_extract _ 0 96 (by omega)]; omega
  have hcol96C : ∀ i < 4, (decodeEF3_24 (col96.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex := ba_extract_extract col 0 96 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 0 + 24 * i = 24 * i by omega] at hex
    dsimp only [col96]; rw [hex]; exact hcolC i hi
  have hpick19 : (encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                  encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 ::
                  (mid ++ col :: rest))[19]? = some col := by
    change (mid ++ col :: rest)[15]? = some col
    rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  have hPre : RunsTo 9
      { ops := mv3FnOps_29, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat stPick) :: encodeScriptNum acc ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_29, ip := 9, codeSep := cs,
        stack := encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 ::
                 encodeScriptNum (colsk alpha).2.1 :: encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := col96 :: stBytes :: altOut, controlStack := .loop 8 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) (by decide)
    apply rt_pick hcfg hact (by decide) rfl hstPickF hpickSt
    apply rt_toAlt hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv3_b19_eq]
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 19 (by decide)) hpick19
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hact (by decide) rfl (by decide) (by decide)
    rw [mv3_b96_eq]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 96 (by decide)) (by omega)
    apply rt_drop hact (by decide) rfl
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hLoop := mv3_fn29_loop tx idx cfg fnOut hcfg htbl cs ctrl hact alpha halpha (mid ++ col :: rest) altOut
    4 col96 stBytes acc (by decide) (by decide) hcol96Sz hstSz hcol96C hstC haccB
  have hPost : RunsTo 3
      { ops := mv3FnOps_29, ip := 37, codeSep := cs,
        stack := encodeScriptNum (airStateLoopSpec alpha 4 col96 stBytes acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := ByteArray.empty :: ByteArray.empty :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_29, ip := mv3FnOps_29.size, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum (airStateLoopSpec alpha 4 col96 stBytes acc) ::
                 encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest),
        altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 0))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hLoop) hPost)

/-! ## Section 5: 12 Straight-Line Outlined AIR Macros (`fn2, fn4, fn5, fn10, fn13, fn15, fn16, fn18, fn19, fn20, fn21, fn32`) -/

/-- **`mv3FnBody_19` (`AIR_DUP_SQE`, 8 ops, cost 47):** duplicates top EF3 and squares it (`EF3.sq`). -/
theorem cert_mv3_fn19_AIR_DUP_SQE :
    FnSpec mv3FnOps_19 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 47 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.sq a).c2 :: encodeScriptNum (EF3.sq a).c1 :: encodeScriptNum (EF3.sq a).c0 ::
               encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, a, rest, ha, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk37 := mv3FnLookup_of_hasTable htbl mv3FnLookup_37
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+(1+(1+(1+39+0)))))))) (by decide)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn37_SQE hact (by decide) rfl hlk37 decode_mv3FnBody_37 ⟨hcfg, htbl, rfl, rfl, rfl, a, _, ha, rfl, rfl⟩
  exact runsTo_refl _

/-- **`mv3FnBody_13` (`AIR_GET_VALSRC`, 5 ops, cost 36):** picks `col` at index 22 and reads `col[28]` (`valSrc`). -/
theorem cert_mv3_fn13_AIR_GET_VALSRC :
    FnSpec mv3FnOps_13 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 36 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (col : ByteArray) (mid rest : List ByteArray),
        696 ≤ col.size ∧ mid.length = 22 ∧
        let valSrc := decodeEF3_24 (col.extract 672 696)
        sin = mid ++ col :: rest ∧
        sout = encodeScriptNum valSrc.c2 :: encodeScriptNum valSrc.c1 :: encodeScriptNum valSrc.c0 :: (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, col, mid, rest, hsz, hmid, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hpick22 : (mid ++ col :: rest)[22]? = some col := by rw [List.getElem?_append_right (by omega), hmid]; rfl
  apply rt_cast_cost (c1 := 1+(1+(1+(1+(1+31+0))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b22_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) hpick22
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b672_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 672, _, fitsNum_small 672 (by decide), by omega, rfl, rfl⟩
  exact runsTo_refl _

/-- **`mv3FnBody_32` (`AIR_GET_RES_PICK`, 9 ops, cost 71):** reads `blob[off]`, picks `col`, reads `col[29]` (`res`), picks `col`. -/
theorem cert_mv3_fn32_AIR_GET_RES_PICK :
    FnSpec mv3FnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 71 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob col : ByteArray) (off : Nat) (mid rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ 720 ≤ col.size ∧ mid.length = 22 ∧
        let e1 := decodeEF3_24 (blob.extract off (off + 24))
        let res := decodeEF3_24 (col.extract 696 720)
        sin = encodeScriptNum (Int.ofNat off) :: blob :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 ::
               encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
               (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, hmidLen, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  let e1 := decodeEF3_24 (blob.extract off (off + 24))
  let res := decodeEF3_24 (col.extract 696 720)
  have hpick25 : (encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 :: (mid ++ col :: rest))[25]? = some col := by
    change (mid ++ col :: rest)[22]? = some col; rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  have hpick28 : (encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 ::
                  encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 :: (mid ++ col :: rest))[28]? = some col := by
    change (mid ++ col :: rest)[22]? = some col; rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1+(1+31+(1+(1+(1+(1+(1+31+(1+(1+0))))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, _, hoffF, hoffSz, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b25_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 25 (by decide)) hpick25
  apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b696_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b28_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 28 (by decide)) hpick28
  exact runsTo_refl _

/-- **`mv3FnBody_15` (`AIR_GET_RES_SUB_VALDST`, 9 ops, cost 135):** `fn32` + subtract `col[27]` (`valDst`) + pick `col`. -/
theorem cert_mv3_fn15_AIR_GET_RES_SUB_VALDST :
    FnSpec mv3FnOps_15 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 135 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob col : ByteArray) (off : Nat) (mid rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ 720 ≤ col.size ∧ mid.length = 22 ∧
        let e1 := decodeEF3_24 (blob.extract off (off + 24))
        let res := decodeEF3_24 (col.extract 696 720)
        let valDst := decodeEF3_24 (col.extract 648 672)
        let diff := EF3.sub res valDst
        res.canonical ∧ valDst.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum diff.c2 :: encodeScriptNum diff.c1 :: encodeScriptNum diff.c0 ::
               encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 ::
               (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, hmidLen, hresC, hvdC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk32 := mv3FnLookup_of_hasTable htbl mv3FnLookup_32
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  let e1 := decodeEF3_24 (blob.extract off (off + 24))
  let diff := EF3.sub (decodeEF3_24 (col.extract 696 720)) (decodeEF3_24 (col.extract 648 672))
  have hpick28 : (encodeScriptNum diff.c2 :: encodeScriptNum diff.c1 :: encodeScriptNum diff.c0 ::
                  encodeScriptNum e1.c2 :: encodeScriptNum e1.c1 :: encodeScriptNum e1.c0 :: (mid ++ col :: rest))[28]? = some col := by
    change (mid ++ col :: rest)[22]? = some col; rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1+(1+71+(1+(1+(1+31+(1+(1+24+(1+(1+0))))))))) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn32_AIR_GET_RES_PICK hact (by decide) rfl hlk32 decode_mv3FnBody_32
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, col, off, mid, rest, hoffF, hoffSz, hcolSz, hmidLen, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b648_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 648, _, fitsNum_small 648 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn39_SUBE hact (by decide) rfl hlk39 decode_mv3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, decodeEF3_24 (col.extract 696 720), decodeEF3_24 (col.extract 648 672), _, hresC, hvdC, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1c]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b28_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 28 (by decide)) hpick28
  exact runsTo_refl _

/-- **`mv3FnBody_2` (`AIR_SUB_4RES`, 9 ops, cost 79):** `x - 4 * col[29]` (`res`). -/
theorem cert_mv3_fn2_AIR_SUB_4RES :
    FnSpec mv3FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 79 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (col : ByteArray) (x : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ 720 ≤ col.size ∧
        (encodeScriptNum x.c2 :: encodeScriptNum x.c1 :: encodeScriptNum x.c0 :: rest)[n]? = some col ∧
        let res := decodeEF3_24 (col.extract 696 720)
        let out := EF3.sub x (EF3.scale res 4)
        x.canonical ∧ res.canonical ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum x.c2 :: encodeScriptNum x.c1 :: encodeScriptNum x.c0 :: rest ∧
        sout = encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, n, col, x, rest, hnF, hcolSz, hpick, hxC, hresC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk40 := mv3FnLookup_of_hasTable htbl mv3FnLookup_40
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  let res := decodeEF3_24 (col.extract 696 720)
  have hscC : (EF3.scale res 4).canonical :=
    ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
     ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  apply rt_cast_cost (c1 := 1+(1+(1+(1+31+(1+(1+(1+15+(1+(1+24+0))))))))) (by decide)
  apply rt_pick hcfg hact (by decide) rfl hnF hpick
  apply rt_push (.direct 2) (ByteArray.mk #[0xb8, 0x02]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b696_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 696, _, fitsNum_small 696 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn40_MULF hact (by decide) rfl hlk40 decode_mv3FnBody_40
    ⟨hcfg, rfl, rfl, rfl, res, 4, _, hresC, by unfold FpCanon P; decide, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn39_SUBE hact (by decide) rfl hlk39 decode_mv3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, x, EF3.scale res 4, _, hxC, hscC, rfl, rfl⟩
  exact runsTo_refl _

/-- **`mv3FnBody_4` (`AIR_GET_MUL_ADD`, 8 ops, cost 101):** `acc + mulBy * blob[0..24]`. -/
theorem cert_mv3_fn4_AIR_GET_MUL_ADD :
    FnSpec mv3FnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 101 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (blob : ByteArray) (mulBy acc : EF3) (rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ 24 ≤ blob.size ∧
        (encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
         encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest)[n]? = some blob ∧
        let e := decodeEF3_24 (blob.extract 0 24)
        let out := EF3.add acc (EF3.mul mulBy e)
        mulBy.canonical ∧ acc.canonical ∧ e.canonical ∧
        sin = encodeScriptNum (Int.ofNat n) ::
              encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 :: rest ∧
        sout = encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, n, blob, mulBy, acc, rest, hnF, hsz, hpick, hmC, haC, heC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  apply rt_cast_cost (c1 := 1+(1+(1+(1+31+(1+(1+46+(1+(1+16+0)))))))) (by decide)
  apply rt_pick hcfg hact (by decide) rfl hnF hpick
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, mulBy, decodeEF3_24 (blob.extract 0 24), _, hmC, heC, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn38_ADDE hact (by decide) rfl hlk38 decode_mv3FnBody_38
    ⟨hcfg, rfl, rfl, rfl, acc, EF3.mul mulBy (decodeEF3_24 (blob.extract 0 24)), _, haC, mv2_ef3_mul_canon _ _, rfl, rfl⟩
  exact runsTo_refl _

/-- **`mv3FnBody_5` (`AIR_MUL_ACC_ISZOP_PLUS_11`, 11 ops, cost 242):** `acc' := acc*α + a*b` and pushes `isOp[7] + isOp[8] + isOp[11]`. -/
theorem cert_mv3_fn5_AIR_MUL_ACC_ISZOP_PLUS_11 :
    FnSpec mv3FnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 242 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha a b : EF3) (x0 x1 x2 : Nat) (isOp t0 t1 t2 : ByteArray) (rest : List ByteArray),
        alpha.canonical ∧ a.canonical ∧ b.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        288 ≤ isOp.size ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let prod := EF3.mul a b
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 prod
        let op7 := decodeEF3_24 (isOp.extract 168 192)
        let op8 := decodeEF3_24 (isOp.extract 192 216)
        let op11 := decodeEF3_24 (isOp.extract 264 288)
        let out := EF3.add (EF3.add op7 op8) op11
        FitsNum acc' ∧ op7.canonical ∧ op8.canonical ∧ op11.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest ∧
        sout = encodeScriptNum out.c2 :: encodeScriptNum out.c1 :: encodeScriptNum out.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: t0 :: t1 :: t2 :: isOp :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, a, b, x0, x1, x2, isOp, t0, t1, t2, rest,
     halpha, ha, hb, hx0, hx1, hx2, hisSz, hacc'F, hop7, hop8, hop11, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk30 := mv3FnLookup_of_hasTable htbl mv3FnLookup_30
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  apply rt_cast_cost (c1 := 1+(1+46+(1+(1+138+(1+(1+(1+(1+(1+31+(1+(1+16+0))))))))))) (by decide)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, _, ha, hb, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x2e]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn30_AIR_ACC_ISZOP hact (by decide) rfl hlk30 decode_mv3FnBody_30
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, EF3.mul a b, x0, x1, x2, isOp, t0, t1, t2, rest,
     halpha, mv2_ef3_mul_canon _ _, hx0, hx1, hx2, by omega, hacc'F, hop7, hop8, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b264_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, isOp, 264, _, fitsNum_small 264 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn38_ADDE hact (by decide) rfl hlk38 decode_mv3FnBody_38
    ⟨hcfg, rfl, rfl, rfl, EF3.add (decodeEF3_24 (isOp.extract 168 192)) (decodeEF3_24 (isOp.extract 192 216)),
     decodeEF3_24 (isOp.extract 264 288), _, mv2_ef3_add_canon _ _, hop11, rfl, rfl⟩
  exact runsTo_refl _

/-- **`mv3FnBody_10` (`AIR_GET_MUL_UNPK`, 10 ops, cost 106):** multiplies `a * blob[0..24]`, then rolls & unpacks packed `pk`. -/
theorem cert_mv3_fn10_AIR_GET_MUL_UNPK :
    FnSpec mv3FnOps_10 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 106 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (blob : ByteArray) (a : EF3) (x0 x1 x2 : Nat) (rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ 24 ≤ blob.size ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let pk : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: encodeScriptNum pk :: rest)[n]? = some blob ∧
        let e := decodeEF3_24 (blob.extract 0 24)
        let prod := EF3.mul a e
        a.canonical ∧ e.canonical ∧
        sin = encodeScriptNum (Int.ofNat n) ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              encodeScriptNum pk :: rest ∧
        sout = encodeScriptNum (Int.ofNat x2 % P) :: encodeScriptNum (Int.ofNat x1 % P) :: encodeScriptNum (Int.ofNat x0 % P) ::
               encodeScriptNum prod.c2 :: encodeScriptNum prod.c1 :: encodeScriptNum prod.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, n, blob, a, x0, x1, x2, rest, hnF, hsz, hx0, hx1, hx2, hpick, haC, heC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  apply rt_cast_cost (c1 := 1+(1+(1+(1+31+(1+(1+46+(1+(1+(1+(1+19+0)))))))))) (by decide)
  apply rt_pick hcfg hact (by decide) rfl hnF hpick
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, a, decodeEF3_24 (blob.extract 0 24), _, haC, heC, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn58_UNPK_SK hact (by decide) rfl hlk58 decode_mv3FnBody_58
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, hx0, hx1, hx2, rfl, rfl⟩
  exact runsTo_refl _

/-- **`mv3FnBody_16` (`AIR_ACC_OP32`, 16 ops, cost 170):** `ACC_STEP`, pushes `col[19]*col[18]`, picks `col`. -/
theorem cert_mv3_fn16_AIR_ACC_OP32 :
    FnSpec mv3FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 170 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha c : EF3) (x0 x1 x2 : Nat) (col : ByteArray) (mid rest : List ByteArray),
        alpha.canonical ∧ c.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        480 ≤ col.size ∧ mid.length = 15 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
        let c19 := decodeEF3_24 (col.extract 456 480)
        let c18 := decodeEF3_24 (col.extract 432 456)
        let op32 := EF3.mul c19 c18
        FitsNum acc' ∧ c19.canonical ∧ c18.canonical ∧
        sin = encodeScriptNum c.c2 :: encodeScriptNum c.c1 :: encodeScriptNum c.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum op32.c2 :: encodeScriptNum op32.c1 :: encodeScriptNum op32.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, c, x0, x1, x2, col, mid, rest,
     halpha, hc, hx0, hx1, hx2, hcolSz, hmid, hacc'F, hc19, hc18, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
  let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 c
  let c19 := decodeEF3_24 (col.extract 456 480)
  let c18 := decodeEF3_24 (col.extract 432 456)
  let op32 := EF3.mul c19 c18
  have hpick19 : (encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                  encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[19]? = some col := by
    change (mid ++ col :: rest)[15]? = some col; rw [List.getElem?_append_right (by omega), hmid]; rfl
  have hpick22a : (encodeScriptNum c19.c2 :: encodeScriptNum c19.c1 :: encodeScriptNum c19.c0 ::
                   encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[22]? = some col := by
    change (mid ++ col :: rest)[15]? = some col; rw [List.getElem?_append_right (by omega), hmid]; rfl
  have hpick22b : (encodeScriptNum op32.c2 :: encodeScriptNum op32.c1 :: encodeScriptNum op32.c0 ::
                   encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                   encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[22]? = some col := by
    change (mid ++ col :: rest)[15]? = some col; rw [List.getElem?_append_right (by omega), hmid]; rfl
  apply rt_cast_cost (c1 := 1+(1+46+(1+(1+(1+(1+(1+31+(1+(1+(1+(1+(1+31+(1+(1+46+(1+(1+0)))))))))))))))) (by decide)
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn77_ACC_STEP hact (by decide) rfl hlk77 decode_mv3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, c, x0, x1, x2, mid ++ col :: rest, halpha, hc, hx0, hx1, hx2, hacc'F, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b19_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 19 (by decide)) hpick19
  apply rt_push (.direct 2) (ByteArray.mk #[0xc8, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b456_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 456, _, fitsNum_small 456 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b22_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) hpick22a
  apply rt_push (.direct 2) (ByteArray.mk #[0xb0, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b432_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, col, 432, _, fitsNum_small 432 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, c19, c18, _, hc19, hc18, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b22_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) hpick22b
  exact runsTo_refl _

/-- **`mv3FnBody_18` (`AIR_MUL_ACC_ISOP11_PICKCOL`, 11 ops, cost 134):** `acc' := acc*α + a*b`, pushes `isOp[11]`, picks `col`. -/
theorem cert_mv3_fn18_AIR_MUL_ACC_ISOP11_PICKCOL :
    FnSpec mv3FnOps_18 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 134 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (alpha a b : EF3) (x0 x1 x2 : Nat) (isOp col : ByteArray) (m0 m1 rest : List ByteArray),
        alpha.canonical ∧ a.canonical ∧ b.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        288 ≤ isOp.size ∧ m0.length = 3 ∧ m1.length = 11 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        let prod := EF3.mul a b
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 prod
        let op11 := decodeEF3_24 (isOp.extract 264 288)
        FitsNum acc' ∧
        let tail := m0 ++ isOp :: (m1 ++ col :: rest)
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: tail ∧
        sout = col :: encodeScriptNum op11.c2 :: encodeScriptNum op11.c1 :: encodeScriptNum op11.c0 ::
               encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: tail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, alpha, a, b, x0, x1, x2, isOp, col, m0, m1, rest,
     halpha, ha, hb, hx0, hx1, hx2, hisSz, hm0, hm1, hacc'F, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  let tail := m0 ++ isOp :: (m1 ++ col :: rest)
  let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 (EF3.mul a b)
  let op11 := decodeEF3_24 (isOp.extract 264 288)
  have hpick7 : (encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                 encodeScriptNum (colsk alpha).1 :: tail)[7]? = some isOp := by
    change (m0 ++ isOp :: (m1 ++ col :: rest))[3]? = some isOp
    rw [List.getElem?_append_right (by omega), hm0]; rfl
  have hpick22 : (encodeScriptNum op11.c2 :: encodeScriptNum op11.c1 :: encodeScriptNum op11.c0 ::
                  encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                  encodeScriptNum (colsk alpha).1 :: tail)[22]? = some col := by
    change (m0 ++ isOp :: (m1 ++ col :: rest))[15]? = some col
    rw [List.getElem?_append_right (by omega), hm0]
    change (m1 ++ col :: rest)[11]? = some col
    rw [List.getElem?_append_right (by omega), hm1]; rfl
  apply rt_cast_cost (c1 := 1+(1+46+(1+(1+46+(1+(1+(1+(1+(1+31+(1+(1+0))))))))))) (by decide)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, a, b, _, ha, hb, rfl, rfl⟩
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn77_ACC_STEP hact (by decide) rfl hlk77 decode_mv3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, EF3.mul a b, x0, x1, x2, tail, halpha, mv2_ef3_mul_canon _ _, hx0, hx1, hx2, hacc'F, rfl, rfl⟩
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) hpick7
  apply rt_push (.direct 2) (ByteArray.mk #[0x08, 0x01]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b264_eq]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, isOp, 264, _, fitsNum_small 264 (by decide), by omega, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x16]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b22_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 22 (by decide)) hpick22
  exact runsTo_refl _

/-- **`mv3FnBody_20` (`AIR_GET_SUB_ACC_PICK`, 10 ops, cost 111):** `acc' := acc*α + (a - blob[0..24])`, picks `col` at 19. -/
theorem cert_mv3_fn20_AIR_GET_SUB_ACC_PICK :
    FnSpec mv3FnOps_20 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 111 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (blob col : ByteArray) (alpha a : EF3) (x0 x1 x2 : Nat) (mid rest : List ByteArray),
        FitsNum (Int.ofNat n) ∧ 24 ≤ blob.size ∧ mid.length = 15 ∧
        alpha.canonical ∧ a.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        let acc : Int := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        (encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
         encodeScriptNum acc :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
         encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[n]? = some blob ∧
        let e := decodeEF3_24 (blob.extract 0 24)
        let diff := EF3.sub a e
        let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 diff
        e.canonical ∧ FitsNum acc' ∧
        sin = encodeScriptNum (Int.ofNat n) ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 ::
              encodeScriptNum acc ::
              encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
              encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest) ∧
        sout = col :: encodeScriptNum acc' ::
               encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
               encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, n, blob, col, alpha, a, x0, x1, x2, mid, rest,
     hnF, hsz, hmid, halpha, ha, hx0, hx1, hx2, hpick, heC, hacc'F, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk77 := mv3_lk_small htbl 11 0x0b mv3FnBody_77 (mv3_enc_small 11 (by decide) (by decide)) mv3FnLookup_77
  let accEF : EF3 := ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
  let diff := EF3.sub a (decodeEF3_24 (blob.extract 0 24))
  let acc' : Int := mulCol17Pk (colsk alpha) accEF + pack17 diff
  have hpick19 : (encodeScriptNum acc' :: encodeScriptNum (colsk alpha).2.2 :: encodeScriptNum (colsk alpha).2.1 ::
                  encodeScriptNum (colsk alpha).1 :: (mid ++ col :: rest))[19]? = some col := by
    change (mid ++ col :: rest)[15]? = some col; rw [List.getElem?_append_right (by omega), hmid]; rfl
  apply rt_cast_cost (c1 := 1+(1+(1+(1+31+(1+(1+24+(1+(1+46+(1+(1+0)))))))))) (by decide)
  apply rt_pick hcfg hact (by decide) rfl hnF hpick
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn39_SUBE hact (by decide) rfl hlk39 decode_mv3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, a, decodeEF3_24 (blob.extract 0 24), _, ha, heC, rfl, rfl⟩
  apply rt_smallInt 11 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn77_ACC_STEP hact (by decide) rfl hlk77 decode_mv3FnBody_77
    ⟨hcfg, htbl, rfl, rfl, rfl, alpha, diff, x0, x1, x2, mid ++ col :: rest, halpha, mv2_ef3_sub_canon _ _, hx0, hx1, hx2, hacc'F, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_b19_eq]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 19 (by decide)) hpick19
  exact runsTo_refl _

/-- **`mv3FnBody_21` (`AIR_GET_SUB_MUL_ADD_PICK10`, 10 ops, cost 127):** `acc + mulBy * (v - blob[off..off+24])`, picks `isOp` at 10. -/
theorem cert_mv3_fn21_AIR_GET_SUB_MUL_ADD_PICK10 :
    FnSpec mv3FnOps_21 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 127 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob isOp : ByteArray) (off : Nat) (v mulBy acc : EF3) (mid rest : List ByteArray),
        FitsNum (Int.ofNat off) ∧ off + 24 ≤ blob.size ∧ mid.length = 7 ∧
        let e := decodeEF3_24 (blob.extract off (off + 24))
        let acc' := EF3.add acc (EF3.mul mulBy (EF3.sub v e))
        v.canonical ∧ e.canonical ∧ mulBy.canonical ∧ acc.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob ::
              encodeScriptNum v.c2 :: encodeScriptNum v.c1 :: encodeScriptNum v.c0 ::
              encodeScriptNum mulBy.c2 :: encodeScriptNum mulBy.c1 :: encodeScriptNum mulBy.c0 ::
              encodeScriptNum acc.c2 :: encodeScriptNum acc.c1 :: encodeScriptNum acc.c0 ::
              (mid ++ isOp :: rest) ∧
        sout = isOp :: encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 ::
               (mid ++ isOp :: rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, blob, isOp, off, v, mulBy, acc, mid, rest,
     hoffF, hoffSz, hmidLen, hvC, heC, hmulC, haccC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk65 := mv3FnLookup_of_hasTable htbl mv3FnLookup_65
  have hlk39 := mv3_lk_small htbl 6 0x06 mv3FnBody_39 (mv3_enc_small 6 (by decide) (by decide)) mv3FnLookup_39
  have hlk35 := mv3_lk_small htbl 1 0x01 mv3FnBody_35 (mv3_enc_small 1 (by decide) (by decide)) mv3FnLookup_35
  have hlk38 := mv3_lk_small htbl 2 0x02 mv3FnBody_38 (mv3_enc_small 2 (by decide) (by decide)) mv3FnLookup_38
  let e := decodeEF3_24 (blob.extract off (off + 24))
  let acc' := EF3.add acc (EF3.mul mulBy (EF3.sub v e))
  have hpick10 : (encodeScriptNum acc'.c2 :: encodeScriptNum acc'.c1 :: encodeScriptNum acc'.c0 :: (mid ++ isOp :: rest))[10]? = some isOp := by
    change (mid ++ isOp :: rest)[7]? = some isOp; rw [List.getElem?_append_right (by omega), hmidLen]; rfl
  apply rt_cast_cost (c1 := 1+(1+31+(1+(1+24+(1+(1+46+(1+(1+16+(1+(1+0)))))))))) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_mv3_fn65_GET_EF hact (by decide) rfl hlk65 decode_mv3FnBody_65
    ⟨hcfg, htbl, rfl, rfl, rfl, blob, off, _, hoffF, hoffSz, rfl, rfl⟩
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn39_SUBE hact (by decide) rfl hlk39 decode_mv3FnBody_39
    ⟨hcfg, rfl, rfl, rfl, v, e, _, hvC, heC, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn35_MULE hact (by decide) rfl hlk35 decode_mv3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, mulBy, EF3.sub v e, _, hmulC, mv2_ef3_sub_canon _ _, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_mv3_fn38_ADDE hact (by decide) rfl hlk38 decode_mv3FnBody_38
    ⟨hcfg, rfl, rfl, rfl, acc, EF3.mul mulBy (EF3.sub v e), _, haccC, mv2_ef3_mul_canon _ _, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) hpick10
  exact runsTo_refl _

end CashVM.MiniVmV3Cert
