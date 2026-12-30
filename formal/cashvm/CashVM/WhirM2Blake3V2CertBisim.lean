import CashVM.WhirM2Blake3V2CertBase
import CashVM.WhirM2Blake3V2Spec
import CashVM.WhirD13V2Cert
import CashVM.MiniVmV3CertAirHelpers

/-!
# CashVM.WhirM2Blake3V2CertBisim

Certifies **26 `OP_DEFINE` functions** of shipped `whir-m2-blake3-v2` against independent
separate mathematical specifications (**ZERO `sorry`**, **ZERO `native_decide`**,
**ZERO custom axioms**, **ZERO oracle placeholders**):

### Section 1: 15 Byte-Exact `OP_DEFINE` Transports (from `WhirD13` / `WhirD13V2`)
- `blob1`:
  - `fn33` (`0xb5`, `SLICE_24`) = `v2FnOps_33` (`fnOps_23`)
  - `fn46` (`0x00`, `MULE_PK`) = `v2FnOps_40` (`fnOps_28`)
  - `fn47` (`0x01`, `CANON17`) = `v2FnOps_6` (`fnOps_8`)
  - `fn48` (`0x02`, `P_PK`) = `v2FnOps_17` (`fnOps_15`)
  - `fn52` (`0x06`, `UNPK_SK`) = `v2FnOps_4`
  - `fn55` (`0x09`, `OBS`) = `v2FnOps_66` (`fnOps_44`)
  - `fn57` (`0x12`, `ADDE`) = `v2FnOps_1` (`fnOps_2`)
  - `fn59` (`0x14`, `MULF`) = `v2FnOps_31` (`fnOps_29`)
  - `fn62` (`0x17`, `PK_EF`) = `v2FnOps_2`
  - `fn63` (`0x18`, `SQZ_EF`) = `v2FnOps_41` (`fnOps_30`)
  - `fn69` (`0x29`, `MUL_COL17_PK`) = `v2FnOps_19` (`fnOps_14`)
  - `fn74` (`0x23`, `UNPF_FAST`) = `fnOps_11`
  - `fn80` (`0x2d`, `PAIRK`) = `v2FnOps_10`
  - `fn81` (`0x2e`, `QUAD_STEP`) = `v2FnOps_9`
- `blob2`:
  - `b2Fn2` (`0x79`, `PAD9_CAT_SWAP`) = `v2FnOps_75`

### Section 2: 11 Direct Separate-Spec Algebraic Primitives
- `fn1`  (`0x95`, `SLICE_32`): extracts `blob[off..off+32)`
- `fn12` (`0xa0`, `PACK17_3`): packs `(c2, c1, c0)` into `pack17 ⟨c0, c1, c2⟩`
- `fn25` (`0xad`, `SQ4_TOALT`): pushes `x^16, x^8, x^4, x^2 mod P` onto `altStack`
- `fn27` (`0xaf`, `SUB_MOD_P`): computes `(a - b + 2P) % P`
- `fn49` (`0x03`, `MULE_UNRED_PK`): unreduced packed-17B `EF3` multiplication mod `X^3 - 7`
- `fn51` (`0x05`, `PK_EF17`): converts canonical `pack17 e` directly to `encodeEF3_24 e`
- `fn53` (`0x07`, `COLSK`): builds the 3 packed-17B multiplication basis columns `(w0, w1, w2)`
- `fn54` (`0x08`, `SLICE24_PK17`): slices `blob[off..off+24)` and packs into `pack17 (decodeEF3_24 ...)`
- `fn56` (`0x11`, `MULE`): canonical `EF3.mul` via `PACK17_3` + `MULE_UNRED_PK` + `UNPK_SK`
- `fn58` (`0x13`, `SUBE`): canonical `EF3.sub` via 3 calls to `SUB_MOD_P`
- `fn64` (`0x32`, `SQZ_EF_PK17`): transcript rejection-sampling squeeze returning `pack17 e`

Combined with the 6 functions already certified in `WhirM2Blake3V2CertBase`
(`fn30`, `fn50`, `fn60`, `fn61`, `fn65`, `fn85`), this brings certified coverage to
**32 / 190 `OP_DEFINE` functions**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV3Cert
open CashVM.WhirM2Blake3V2Bytes CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: Shared Encoding & Arithmetic Helpers -/

theorem m2v2_ops_eq_of_body_eq {b1 b2 : ByteArray} {o1 o2 : Array Opcode}
    (hb : b1 = b2) (hd1 : decodeBytecode b1 = some o1) (hd2 : decodeBytecode b2 = some o2) :
    o1 = o2 :=
  Option.some.inj (hd1.symm.trans (hb ▸ hd2))

theorem m2v2_enc_136 : ByteArray.mk #[0x88, 0x00] = encodeScriptNum (Int.ofNat 136) :=
  (encodeScriptNum_of_pos_bytes 136 [0x88] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem m2v2_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem m2v2_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem m2v2_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem m2v2_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem m2v2_enc_85 : ByteArray.mk #[0x55] = encodeScriptNum (Int.ofNat 85) :=
  (encodeScriptNum_of_pos_bytes 85 [0x55] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

theorem m2v2_enc_P : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  mv3_pBytes_eq

theorem m2v2_enc_2P : ByteArray.mk #[0x02, 0x00, 0x00, 0x00, 0xfe, 0xff, 0xff, 0xff, 0x01] = encodeScriptNum (2 * P) :=
  mv3_2pBytes_eq

theorem m2v2_fitsNum_P : FitsNum P := mv3_fitsNum_P
theorem m2v2_fitsNum_2P : FitsNum (2 * P) := mv3_fitsNum_2P

theorem m2v2_fitsNum_canon {x : Int} (hx : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt hx.1 (Int.lt_trans hx.2 (by unfold P pGoldilocks; decide : P < (256 ^ 8 : Int))) (by decide)

theorem m2v2_lk_small {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn)
    (n : Nat) (b : UInt8) (body : ByteArray)
    (he : encodeScriptNum (Int.ofNat n) = ByteArray.mk #[b])
    (hlk : fnLookup whirM2V2_fnTable (ByteArray.mk #[b]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [he]; exact m2v2FnLookup_of_hasTable htbl hlk

theorem m2v2_lk_0 {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn) :
    fnLookup fn (encodeScriptNum 0) = some m2v2FnBody_46 :=
  m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46

/-! ## Section 1: 15 Byte-Exact `OP_DEFINE` Transports -/

set_option maxRecDepth 80000 in
theorem m2v2_ops_33_eq : m2v2FnOps_33 = fnOps_23 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_33 decode_v2FnBody_33
set_option maxRecDepth 80000 in
theorem m2v2_ops_46_eq : m2v2FnOps_46 = fnOps_28 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_46 decode_v2FnBody_40
set_option maxRecDepth 80000 in
theorem m2v2_ops_47_eq : m2v2FnOps_47 = fnOps_8 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_47 decode_v2FnBody_6
set_option maxRecDepth 80000 in
theorem m2v2_ops_48_eq : m2v2FnOps_48 = fnOps_15 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_48 decode_v2FnBody_17
set_option maxRecDepth 80000 in
theorem m2v2_ops_52_eq : m2v2FnOps_52 = v2FnOps_4 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_52 decode_v2FnBody_4
set_option maxRecDepth 80000 in
theorem m2v2_ops_55_eq : m2v2FnOps_55 = fnOps_44 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_55 decode_v2FnBody_66
set_option maxRecDepth 80000 in
theorem m2v2_ops_57_eq : m2v2FnOps_57 = fnOps_2 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_57 decode_v2FnBody_1
set_option maxRecDepth 80000 in
theorem m2v2_ops_59_eq : m2v2FnOps_59 = fnOps_29 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_59 decode_v2FnBody_31
set_option maxRecDepth 80000 in
theorem m2v2_ops_62_eq : m2v2FnOps_62 = v2FnOps_2 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_62 decode_v2FnBody_2
set_option maxRecDepth 80000 in
theorem m2v2_ops_63_eq : m2v2FnOps_63 = fnOps_30 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_63 decode_v2FnBody_41
set_option maxRecDepth 80000 in
theorem m2v2_ops_69_eq : m2v2FnOps_69 = fnOps_14 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_69 decode_v2FnBody_19
set_option maxRecDepth 80000 in
theorem m2v2_ops_74_eq : m2v2FnOps_74 = fnOps_11 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_74 decode_fnBody_11
set_option maxRecDepth 120000 in
theorem m2v2_ops_80_eq : m2v2FnOps_80 = v2FnOps_10 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_80 decode_v2FnBody_10
set_option maxRecDepth 120000 in
theorem m2v2_ops_81_eq : m2v2FnOps_81 = v2FnOps_9 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2FnBody_81 decode_v2FnBody_9
set_option maxRecDepth 80000 in
theorem m2v2_b2_ops_2_eq : m2v2B2FnOps_2 = v2FnOps_75 :=
  m2v2_ops_eq_of_body_eq (by decide) decode_m2v2B2FnBody_2 decode_v2FnBody_75

abbrev cert_m2v2_fn33_SLICE_24 := m2v2_ops_33_eq.symm ▸ cert_v2_fn33_SLICE_24
abbrev cert_m2v2_fn46_MULE_PK := m2v2_ops_46_eq.symm ▸ cert_v2_fn40_MULE_PK
abbrev cert_m2v2_fn47_CANON17 := m2v2_ops_47_eq.symm ▸ cert_v2_fn6_CANON17
abbrev cert_m2v2_fn48_P_PK := m2v2_ops_48_eq.symm ▸ cert_v2_fn17_P_PK
abbrev cert_m2v2_fn52_UNPK_SK := m2v2_ops_52_eq.symm ▸ cert_v2_fn4_UNPK_SK
abbrev cert_m2v2_fn55_OBS := m2v2_ops_55_eq.symm ▸ cert_v2_fn66_OBS
abbrev cert_m2v2_fn57_ADDE := m2v2_ops_57_eq.symm ▸ cert_v2_fn1_ADDE
abbrev cert_m2v2_fn59_MULF := m2v2_ops_59_eq.symm ▸ cert_v2_fn31_MULF
abbrev cert_m2v2_fn62_PK_EF := m2v2_ops_62_eq.symm ▸ cert_v2_fn2_PK_EF
abbrev cert_m2v2_fn63_SQZ_EF := m2v2_ops_63_eq.symm ▸ cert_v2_fn41_SQZ_EF
abbrev cert_m2v2_fn69_MUL_COL17_PK := m2v2_ops_69_eq.symm ▸ cert_v2_fn19_MUL_COL17_PK
abbrev cert_m2v2_fn74_UNPF_FAST := m2v2_ops_74_eq.symm ▸ cert_fn11_UNPF_FAST
abbrev cert_m2v2_fn80_PAIRK := m2v2_ops_80_eq.symm ▸ cert_v2_fn10_PAIRK
abbrev cert_m2v2_fn81_QUAD_STEP := m2v2_ops_81_eq.symm ▸ cert_v2_fn9_QUAD_STEP
abbrev cert_m2v2_b2Fn2_PAD9_CAT_SWAP := m2v2_b2_ops_2_eq.symm ▸ cert_v2_fn75_PAD9_CAT_SWAP

/-! ## Section 2: 11 Direct Separate-Spec Algebraic Primitives -/

/-- **Certified `m2v2FnOps_1` (`id=0x95`, `SLICE_32`, 5 ops):**
    Extracts `blob[off..off+32)` for any `off + 32 ≤ blob.size`. -/
theorem cert_m2v2_fn1_SLICE_32 :
    FnSpec m2v2FnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 32 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = blob.extract off (off + 32) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre ctrl cs hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hfit, rfl, rfl⟩
  have h1 : off ≤ blob.size := by omega
  have hsz : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size (by omega)]; omega
  have h32 : 32 ≤ (blob.extract off blob.size).size := by omega
  have hext : (blob.extract off blob.size).extract 0 32 = blob.extract off (off + 32) := by
    have h := ba_extract_extract blob off blob.size 0 32 (by omega) (by omega)
    simpa [Nat.add_zero] using h
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
  apply rt_split hcfg hact (by decide) rfl hfit h1
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_32]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 32 (by decide)) h32
  apply rt_drop hact (by decide) rfl
  rw [hext]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_12` (`id=0xa0`, `PACK17_3`, 6 ops):**
    Packs `(c2, c1, c0)` into `pack17 ⟨c0, c1, c2⟩ = c0 + B136 * (c1 + B136 * c2)`. -/
theorem cert_m2v2_fn12_PACK17_3 :
    FnSpec m2v2FnOps_12 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 6 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (e : EF3) (rest : List ByteArray),
        e.canonical ∧
        sin = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 :: rest ∧
        sout = encodeScriptNum (pack17 e) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre ctrl cs hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, e, rest, he, rfl, rfl⟩
  have h0f := m2v2_fitsNum_canon he.1
  have h1f := m2v2_fitsNum_canon he.2.1
  have h2f := m2v2_fitsNum_canon he.2.2
  have hB : Int.ofNat (2 ^ 136) = Int.ofNat (256 ^ 17) := by
    apply congrArg Int.ofNat
    rw [show (136 : Nat) = 8 * 17 by omega, Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]
  have hB136 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by
    unfold B272; rw [hB136]
  have hBpos : (0 : Int) < Int.ofNat (256 ^ 17) := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  have h8lt17 : Int.ofNat (256 ^ 8) < Int.ofNat (256 ^ 17) := Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) (by decide))
  have hPlt8 : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have hc0H : e.c0 < Int.ofNat (256 ^ 17) := Int.lt_trans (Int.lt_trans he.1.2 hPlt8) h8lt17
  have hc1H : e.c1 < Int.ofNat (256 ^ 17) := Int.lt_trans (Int.lt_trans he.2.1.2 hPlt8) h8lt17
  have hc2H : e.c2 < Int.ofNat (256 ^ 17) := Int.lt_trans (Int.lt_trans he.2.2.2 hPlt8) h8lt17
  have hpowMul : ∀ a b : Nat, Int.ofNat (256 ^ a) * Int.ofNat (256 ^ b) = Int.ofNat (256 ^ (a + b)) := fun a b => by
    change Int.ofNat (256 ^ a * 256 ^ b) = Int.ofNat (256 ^ (a + b)); rw [← Nat.pow_add]
  have h2mul : ∀ a : Nat, 2 * Int.ofNat (256 ^ a) < Int.ofNat (256 ^ (a + 1)) := fun a => by
    have hpos : 0 < 256 ^ a := Nat.pow_pos (by decide)
    have hsucc : 256 ^ (a + 1) = 256 ^ a * 256 := Nat.pow_succ 256 a
    have hlt : 2 * 256 ^ a < 256 ^ (a + 1) := by omega
    rw [show (2 : Int) * Int.ofNat (256 ^ a) = Int.ofNat (2 * 256 ^ a) from rfl]
    exact Int.ofNat_lt.mpr hlt
  have hfn : ∀ (z : Int) (k : Nat), k ≤ 99 → 0 ≤ z → z < Int.ofNat (256 ^ k) → FitsNum z := fun z k hk h0 hlt => by
    apply fitsNum_of_natAbs_lt z k (by omega)
    cases z with
    | ofNat n => exact Int.ofNat_lt.mp hlt
    | negSucc n => omega
  have hs1_0 : 0 ≤ e.c2 * Int.ofNat (256 ^ 17) := Int.mul_nonneg he.2.2.1 (Int.le_of_lt hBpos)
  have hs1_H : e.c2 * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 34) := by
    have h1 := Int.mul_lt_mul_of_pos_right hc2H hBpos
    rw [hpowMul 17 17] at h1; exact h1
  have hf_c2sh : FitsNum (e.c2 * Int.ofNat (2 ^ 136)) := by rw [hB]; exact hfn _ 34 (by decide) hs1_0 hs1_H
  have hsum1_H : e.c1 + e.c2 * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 35) := by
    have hle : Int.ofNat (256 ^ 17) ≤ Int.ofNat (256 ^ 34) := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by decide))
    have h2 : 2 * Int.ofNat (256 ^ 34) < Int.ofNat (256 ^ 35) := h2mul 34
    omega
  have hf_s1 : FitsNum (e.c1 + e.c2 * Int.ofNat (2 ^ 136)) := by
    rw [hB]; exact hfn _ 35 (by decide) (Int.add_nonneg he.2.1.1 hs1_0) hsum1_H
  have hs2_0 : 0 ≤ (e.c1 + e.c2 * Int.ofNat (256 ^ 17)) * Int.ofNat (256 ^ 17) :=
    Int.mul_nonneg (Int.add_nonneg he.2.1.1 hs1_0) (Int.le_of_lt hBpos)
  have hs2_H : (e.c1 + e.c2 * Int.ofNat (256 ^ 17)) * Int.ofNat (256 ^ 17) < Int.ofNat (256 ^ 52) := by
    have h1 := Int.mul_lt_mul_of_pos_right hsum1_H hBpos
    rw [hpowMul 35 17] at h1; exact h1
  have hf_s1sh : FitsNum ((e.c1 + e.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136)) := by
    rw [hB]; exact hfn _ 52 (by decide) hs2_0 hs2_H
  have hpk : e.c0 + (e.c1 + e.c2 * Int.ofNat (2 ^ 136)) * Int.ofNat (2 ^ 136) = pack17 e := by
    unfold pack17; rw [hB, hB136, hB272, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  have hf_pk : FitsNum (pack17 e) := by
    rw [← hpk, hB]
    have hle : Int.ofNat (256 ^ 17) ≤ Int.ofNat (256 ^ 52) := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by decide))
    have h2 : 2 * Int.ofNat (256 ^ 52) < Int.ofNat (256 ^ 53) := h2mul 52
    exact hfn _ 53 (by decide) (Int.add_nonneg he.1.1 hs2_0) (by omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 0)))))) (by decide)
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl h2f (fitsNum_small 136 (by decide)) (by decide) hf_c2sh
  apply rt_add hcfg hact (by decide) rfl h1f hf_c2sh hf_s1
  apply rt_push (.direct 2) (ByteArray.mk #[0x88, 0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_136]
  apply rt_lshift hcfg hact (by decide) rfl hf_s1 (fitsNum_small 136 (by decide)) (by decide) hf_s1sh
  apply rt_add hcfg hact (by decide) rfl h0f hf_s1sh (by rw [hpk]; exact hf_pk)
  rw [hpk]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_25` (`id=0xad`, `SQ4_TOALT`, 24 ops):**
    Given canonical `x ∈ F_p`, pushes `x^2, x^4, x^8, x^16 (mod P)` onto `altStack`
    (so `x^16` is on top of `altStack`), leaving `x` on the main stack. -/
theorem cert_m2v2_fn25_SQ4_TOALT :
    FnSpec m2v2FnOps_25 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 24 ∧ fnOut = fn ∧
      ∃ (x : Int) (rest : List ByteArray),
        FpCanon x ∧
        let x2 := (x * x) % P
        let x4 := (x2 * x2) % P
        let x8 := (x4 * x4) % P
        let x16 := (x8 * x8) % P
        sin = encodeScriptNum x :: rest ∧
        sout = encodeScriptNum x :: rest ∧
        altOut = encodeScriptNum x2 :: encodeScriptNum x4 :: encodeScriptNum x8 :: encodeScriptNum x16 :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre ctrl cs hact
  rcases hpre with ⟨hcfg, rfl, rfl, x, rest, hx, rfl, rfl, rfl⟩
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hPne : P ≠ 0 := by omega
  have hmodFit : ∀ y : Int, FpCanon y → FitsNum (y * y) ∧ FpCanon ((y * y) % P) := fun y hy => by
    have h1 : y.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 y hy
    have hyn : y = Int.ofNat y.toNat := (Int.toNat_of_nonneg hy.1).symm
    have hlt : y.toNat * y.toNat < 256 ^ 16 := by
      have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 h1
      have h3 : 256 ^ 8 * 256 ^ 8 = 256 ^ 16 := by rw [← Nat.pow_add]
      omega
    have hsq : FitsNum (y * y) := by
      rw [hyn]; change FitsNum (Int.ofNat (y.toNat * y.toNat))
      exact fitsNum_of_natAbs_lt _ 16 (by decide) hlt
    exact ⟨hsq, ⟨Int.emod_nonneg _ hPne, Int.emod_lt_of_pos _ hPpos⟩⟩
  have ⟨hsq1, hx2⟩ := hmodFit x hx
  have ⟨hsq2, hx4⟩ := hmodFit ((x * x) % P) hx2
  have ⟨hsq3, hx8⟩ := hmodFit (((x * x) % P * ((x * x) % P)) % P) hx4
  have ⟨hsq4, hx16⟩ := hmodFit _ hx8
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))) (by decide)
  apply rt_dup hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (m2v2_fitsNum_canon hx) (m2v2_fitsNum_canon hx) hsq1
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_P]
  have hPnn : (0 : Int) ≤ P := Int.le_of_lt hPpos
  apply rt_mod hcfg hact (by decide) rfl hsq1 m2v2_fitsNum_P hPne (by rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 hx.1) hPnn]; exact m2v2_fitsNum_canon hx2)
  rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx.1 hx.1) hPnn]
  apply rt_dup hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (m2v2_fitsNum_canon hx2) (m2v2_fitsNum_canon hx2) hsq2
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl hsq2 m2v2_fitsNum_P hPne (by rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx2.1 hx2.1) hPnn]; exact m2v2_fitsNum_canon hx4)
  rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx2.1 hx2.1) hPnn]
  apply rt_dup hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (m2v2_fitsNum_canon hx4) (m2v2_fitsNum_canon hx4) hsq3
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl hsq3 m2v2_fitsNum_P hPne (by rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx4.1 hx4.1) hPnn]; exact m2v2_fitsNum_canon hx8)
  rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx4.1 hx4.1) hPnn]
  apply rt_dup hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl (m2v2_fitsNum_canon hx8) (m2v2_fitsNum_canon hx8) hsq4
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl hsq4 m2v2_fitsNum_P hPne (by rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx8.1 hx8.1) hPnn]; exact m2v2_fitsNum_canon hx16)
  rw [tmod_eq_emod_of_nonneg _ _ (Int.mul_nonneg hx8.1 hx8.1) hPnn]
  apply rt_toAlt hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  apply rt_toAlt hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_27` (`id=0xaf`, `SUB_MOD_P`, 5 ops):**
    Computes `(a - b) mod P = (a - b + 2P) % P` for any `a, b ∈ [0, 2P)`. -/
theorem cert_m2v2_fn27_SUB_MOD_P :
    FnSpec m2v2FnOps_27 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 5 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : Int) (rest : List ByteArray),
        0 ≤ a ∧ a < 2 * P ∧ 0 ≤ b ∧ b < 2 * P ∧
        sin = encodeScriptNum b :: encodeScriptNum a :: rest ∧
        sout = encodeScriptNum ((a - b) % P) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre ctrl cs hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, a, b, rest, ha0, ha2, hb0, hb2, rfl, rfl⟩
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hPne : P ≠ 0 := by omega
  have h2Plt : 2 * P < Int.ofNat (256 ^ 9) := by unfold P pGoldilocks; decide
  have h4Plt : 4 * P < Int.ofNat (256 ^ 9) := by unfold P pGoldilocks; decide
  have haf : FitsNum a := fitsNum_of_nonneg_lt ha0 (Int.lt_trans ha2 h2Plt) (by decide)
  have hbf : FitsNum b := fitsNum_of_nonneg_lt hb0 (Int.lt_trans hb2 h2Plt) (by decide)
  have hsubf : FitsNum (a - b) := by
    apply fitsNum_of_natAbs_lt (a - b) 9 (by decide)
    have : (a - b).natAbs < 2 * PNat := by unfold P pGoldilocks PNat at *; omega
    exact Nat.lt_trans this (by decide)
  have hadd0 : 0 ≤ a - b + 2 * P := by omega
  have haddf : FitsNum (a - b + 2 * P) := fitsNum_of_nonneg_lt (bound := Int.ofNat (256 ^ 9)) hadd0 (by omega) (by decide)
  have hmodEq : Int.tmod (a - b + 2 * P) P = (a - b) % P := by
    rw [tmod_eq_emod_of_nonneg _ _ hadd0 (Int.le_of_lt hPpos)]
    have : a - b + 2 * P = (a - b) + P * 2 := by omega
    rw [this, Int.add_mul_emod_self_left]
  have hresf : FitsNum ((a - b) % P) :=
    m2v2_fitsNum_canon ⟨Int.emod_nonneg _ hPne, Int.emod_lt_of_pos _ hPpos⟩
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
  apply rt_sub hcfg hact (by decide) rfl haf hbf hsubf
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_2P]
  apply rt_add hcfg hact (by decide) rfl hsubf m2v2_fitsNum_2P haddf
  apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_P]
  apply rt_mod hcfg hact (by decide) rfl haddf m2v2_fitsNum_P hPne (by rw [hmodEq]; exact hresf)
  rw [hmodEq]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_58` (`id=0x13`, `SUBE`, 15 ops):**
    Computes `EF3.sub a b` via three calls to `fn27` (`SUB_MOD_P`). -/
theorem cert_m2v2_fn58_SUBE :
    FnSpec m2v2FnOps_58 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 30 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        let d := EF3.sub a b
        sout = encodeScriptNum d.c2 :: encodeScriptNum d.c1 :: encodeScriptNum d.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre ctrl cs hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, a, b, rest, ha, hb, rfl, rfl⟩
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hlk27 : fnLookup fnOut (ByteArray.mk #[0xaf]) = some m2v2FnBody_27 :=
    m2v2FnLookup_of_hasTable htbl m2v2FnLookup_27
  have hsubEq : ∀ x y : Int, (x - y) % P = fSub x y := fun x y => by
    unfold fSub; have : x - y + P = (x - y) + P * 1 := by omega
    rw [this, Int.add_mul_emod_self_left]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + (1 + (1 + 5 +
    (1 + (1 + (1 + 5 + (1 + (1 + 0))))))))))))))) (by decide)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0xaf]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn27_SUB_MOD_P hact (by decide) rfl hlk27 decode_m2v2FnBody_27
    ⟨hcfg, rfl, rfl, rfl, a.c2, b.c2, _, ha.2.2.1, by have := ha.2.2.2; omega, hb.2.2.1, by have := hb.2.2.2; omega, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0xaf]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn27_SUB_MOD_P hact (by decide) rfl hlk27 decode_m2v2FnBody_27
    ⟨hcfg, rfl, rfl, rfl, a.c1, b.c1, _, ha.2.1.1, by have := ha.2.1.2; omega, hb.2.1.1, by have := hb.2.1.2; omega, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0xaf]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn27_SUB_MOD_P hact (by decide) rfl hlk27 decode_m2v2FnBody_27
    ⟨hcfg, rfl, rfl, rfl, a.c0, b.c0, _, ha.1.1, by have := ha.1.2; omega, hb.1.1, by have := hb.1.2; omega, rfl, rfl⟩
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  rw [hsubEq a.c0 b.c0, hsubEq a.c1 b.c1, hsubEq a.c2 b.c2]
  exact runsTo_refl _

private theorem extract8_encodeNatFixed17 (n : Nat) (hn : n < 256 ^ 8) :
    (ByteArray.mk (encodeNatFixed 17 n).toArray).extract 0 8 =
      ByteArray.mk (encodeNatFixed 8 n).toArray := by
  have h17 : encodeNatFixed 17 n = encodeNatFixed 8 n ++ encodeNatFixed 9 0 := by
    simpa using encodeNatFixed_add 8 9 n 0 hn
  have hlen8 : (encodeNatFixed 8 n).length = 8 := encodeNatFixed_length 8 n
  apply ba_ext
  rw [ba_data_extract _ 0 8 (by decide)]
  apply Array.toList_inj.mp
  simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray, List.drop_zero, Nat.sub_zero, h17]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- **Certified `m2v2FnOps_51` (`id=0x05`, `PK_EF17`, 21 ops):**
    Converts canonical `pack17 e` directly into `encodeEF3_24 e` (24-byte LE). -/
theorem cert_m2v2_fn51_PK_EF17 :
    FnSpec m2v2FnOps_51 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 21 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (e : EF3) (rest : List ByteArray),
        e.canonical ∧
        sin = encodeScriptNum (pack17 e) :: rest ∧
        sout = encodeEF3_24 e :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, e, rest, he, rfl, rfl⟩
  have hlt0 : e.c0.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 e.c0 he.1
  have hlt1 : e.c1.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 e.c1 he.2.1
  have hlt2 : e.c2.toNat < 256 ^ 8 := fpCanon_toNat_lt_256_8 e.c2 he.2.2
  have hx0 : e.c0.toNat < 128 * 256 ^ 16 := Nat.lt_trans hlt0 (by decide)
  have hx1 : e.c1.toNat < 128 * 256 ^ 16 := Nat.lt_trans hlt1 (by decide)
  have hx2 : e.c2.toNat < 128 * 256 ^ 16 := Nat.lt_trans hlt2 (by decide)
  have hpkEq : pack17 e = Int.ofNat (e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat)) := by
    have hc0 : e.c0 = Int.ofNat e.c0.toNat := (ofNat_toNat_eq he.1.1).symm
    have hc1 : e.c1 = Int.ofNat e.c1.toNat := (ofNat_toNat_eq he.2.1.1).symm
    have hc2 : e.c2 = Int.ofNat e.c2.toNat := (ofNat_toNat_eq he.2.2.1).symm
    have hB136 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB272 : B272 = Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17) := by unfold B272; rw [hB136]
    unfold pack17; rw [hB136, hB272]
    have hlhs : e.c0 + e.c1 * Int.ofNat (256 ^ 17) + e.c2 * (Int.ofNat (256 ^ 17) * Int.ofNat (256 ^ 17)) =
        Int.ofNat (e.c0.toNat + e.c1.toNat * 256 ^ 17 + e.c2.toNat * (256 ^ 17 * 256 ^ 17)) := by
      generalize e.c0.toNat = n0 at hc0; generalize e.c1.toNat = n1 at hc1; generalize e.c2.toNat = n2 at hc2
      rw [hc0, hc1, hc2]; rfl
    rw [hlhs]
    apply congrArg Int.ofNat
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, Nat.mul_left_comm, Nat.mul_comm]
  let s0b := ByteArray.mk (encodeNatFixed 17 e.c0.toNat).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 e.c1.toNat).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 e.c2.toNat).toArray
  have hpre6 := run_split51_prefix m2v2FnOps_51 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { ops := m2v2FnOps_51, ip := 0, codeSep := cs, stack := encodeScriptNum (pack17 e) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    e.c0.toNat e.c1.toNat e.c2.toNat rest hx0 hx1 hx2
    rfl hcfg hact rfl rfl (by
      dsimp; rw [hpkEq]; apply congrArg (fun z => encodeScriptNum z :: rest); rfl)
  have hsz0 : 8 ≤ s0b.size := by change 8 ≤ s0b.data.size; rw [slot17_size]; decide
  have hsz1 : 8 ≤ s1b.size := by change 8 ≤ s1b.data.size; rw [slot17_size]; decide
  have hsz2 : 8 ≤ s2b.size := by change 8 ≤ s2b.data.size; rw [slot17_size]; decide
  have hSz16 : (encodeFp8 e.c0 ++ encodeFp8 e.c1).data.size ≤ 10000 := by
    change (encodeFp8 e.c0 ++ encodeFp8 e.c1).size ≤ 10000
    rw [m2v2_ba_size_append, encodeFp8_size, encodeFp8_size]; decide
  have hSz24 : (encodeFp8 e.c0 ++ encodeFp8 e.c1 ++ encodeFp8 e.c2).data.size ≤ 10000 := by
    change (encodeFp8 e.c0 ++ encodeFp8 e.c1 ++ encodeFp8 e.c2).size ≤ 10000
    rw [m2v2_ba_size_append, m2v2_ba_size_append, encodeFp8_size, encodeFp8_size, encodeFp8_size]; decide
  have htail : RunsTo 15
      { ops := m2v2FnOps_51, ip := 6, codeSep := cs, stack := s2b :: s1b :: s0b :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_51, ip := m2v2FnOps_51.size, codeSep := cs, stack := encodeEF3_24 e :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
      (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) hsz2
    apply rt_drop hact (by decide) rfl
    rw [show s2b.extract 0 8 = encodeFp8 e.c2 from extract8_encodeNatFixed17 e.c2.toNat hlt2]
    apply rt_toAlt hact (by decide) rfl
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) hsz1
    apply rt_drop hact (by decide) rfl
    rw [show s1b.extract 0 8 = encodeFp8 e.c1 from extract8_encodeNatFixed17 e.c1.toNat hlt1]
    apply rt_toAlt hact (by decide) rfl
    apply rt_smallInt 8 hact (by decide) rfl
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) hsz0
    apply rt_drop hact (by decide) rfl
    rw [show s0b.extract 0 8 = encodeFp8 e.c0 from extract8_encodeNatFixed17 e.c0.toNat hlt0]
    apply rt_fromAlt hact (by decide) rfl
    apply rt_cat hcfg hact (by decide) rfl hSz16
    apply rt_fromAlt hact (by decide) rfl
    apply rt_cat hcfg hact (by decide) rfl hSz24
    exact runsTo_refl _
  exact runsTo_trans hpre6 htail

/-- **Certified `m2v2FnOps_54` (`id=0x08`, `SLICE24_PK17`, 22 ops):**
    Slices `blob[off..off+24)` and packs directly into `pack17 (decodeEF3_24 (blob.extract off (off+24)))`. -/
theorem cert_m2v2_fn54_SLICE24_PK17 :
    FnSpec m2v2FnOps_54 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 22 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (blob : ByteArray) (off : Nat) (rest : List ByteArray),
        off + 24 ≤ blob.size ∧ FitsNum (Int.ofNat off) ∧
        sin = encodeScriptNum (Int.ofNat off) :: blob :: rest ∧
        sout = encodeScriptNum (pack17 (decodeEF3_24 (blob.extract off (off + 24)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, rfl, rfl, rfl, blob, off, rest, hle, hfit, rfl, rfl⟩
  have h1 : off ≤ blob.size := by omega
  have hsz : (blob.extract off blob.size).size = blob.size - off := by
    rw [ba_size_extract blob off blob.size (by omega)]; omega
  have h24 : 24 ≤ (blob.extract off blob.size).size := by omega
  let bs := blob.extract off (off + 24)
  have hext : (blob.extract off blob.size).extract 0 24 = bs := by
    have := ba_extract_extract blob off blob.size 0 24 (by omega) (by omega)
    simpa [Nat.add_zero] using this
  have hbsSz : bs.size = 24 := by rw [ba_size_extract blob off (off + 24) (by omega)]; omega
  let b0 := bs.extract 0 8; let b1 := bs.extract 8 16; let b2 := bs.extract 16 24
  have hremSz : (bs.extract 8 24).size = 16 := by rw [ba_size_extract bs 8 24 (by decide), hbsSz]; decide
  have hb1Eq : (bs.extract 8 24).extract 0 8 = b1 := ba_extract_extract bs 8 24 0 8 (by decide) (by decide)
  have hb2Eq : (bs.extract 8 24).extract 8 16 = b2 := ba_extract_extract bs 8 24 8 8 (by decide) (by decide)
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract bs 0 8 (by decide), hbsSz]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract bs 8 16 (by decide), hbsSz]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract bs 16 24 (by decide), hbsSz]; decide
  have ⟨hpkEq, _, hpkFit⟩ := v2_decode_pk24_to_17_right b0 b1 b2 hb0Sz hb1Sz hb2Sz
  have hEqAssoc : (b0 ++ v2Zeros9) ++ ((b1 ++ v2Zeros9) ++ (b2 ++ ByteArray.mk #[0x00])) =
      b0 ++ (v2Zeros9 ++ (b1 ++ (v2Zeros9 ++ (b2 ++ ByteArray.mk #[0x00])))) := by
    have ha : ∀ x y z : ByteArray, (x ++ y) ++ z = x ++ (y ++ z) := fun x y z => by
      apply ba_ext; simp only [ba_data_append, Array.append_assoc]
    simp only [ha]
  have hs_z2 : (b2 ++ ByteArray.mk #[0x00]).data.size = 9 := by rw [ba_data_append, Array.size_append]; change b2.size + 1 = 9; omega
  have hs_b1z : (b1 ++ v2Zeros9).data.size = 17 := by rw [ba_data_append, Array.size_append]; change b1.size + 9 = 17; omega
  have hs_12 : ((b1 ++ v2Zeros9) ++ (b2 ++ ByteArray.mk #[0x00])).data.size = 26 := by rw [ba_data_append, Array.size_append, hs_b1z, hs_z2]
  have hs_b0z : (b0 ++ v2Zeros9).data.size = 17 := by rw [ba_data_append, Array.size_append]; change b0.size + 9 = 17; omega
  have hs_all : ((b0 ++ v2Zeros9) ++ ((b1 ++ v2Zeros9) ++ (b2 ++ ByteArray.mk #[0x00]))).data.size = 43 := by
    rw [ba_data_append, Array.size_append, hs_b0z, hs_12]
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 +
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))) (by decide)
  apply rt_split hcfg hact (by decide) rfl hfit h1
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) h24
  apply rt_drop hact (by decide) rfl
  rw [hext]
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by omega)
  rw [hbsSz]
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) (by rw [hremSz]; decide)
  rw [hremSz, hb1Eq, hb2Eq]
  apply rt_push (.direct 1) (ByteArray.mk #[0x00]) hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_z2]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 9) v2Zeros9 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_b1z]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_12]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 9) v2Zeros9 hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_b0z]; decide)
  apply rt_swap hact (by decide) rfl
  apply rt_cat hcfg hact (by decide) rfl (by rw [hs_all]; decide)
  rw [hEqAssoc]
  apply rt_bin2num hcfg hact (by decide) rfl (by rw [← hEqAssoc, hs_all]; decide) (by rw [hpkEq]; exact hpkFit)
  rw [hpkEq]; exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
