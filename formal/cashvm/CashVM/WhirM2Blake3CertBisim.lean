import CashVM.WhirM2Blake3CertBase
import CashVM.MiniVmV2Bisim
import CashVM.WhirD13V2Cert

/-!
# CashVM.WhirM2Blake3CertBisim

Provides fast O(1) `fnLookup` theorems for all 132 `OP_DEFINE` entries of
`whir-m2-blake3/code/blob1.hex`, and certifies **36 `OP_DEFINE` functions**
(**24 byte-exact** + **12 closed `OP_INVOKE`-bisimulation**, including `UNP_EF` `iff`,
`CHK_POW` `iff`, `MERKLE_PRUNED`, `FINAL_EVAL` (807 ops), and `SC_DEG2` (138 ops))
— advancing direct certification to **37 / 132** with **ZERO `sorry`**,
**ZERO `native_decide`**, and **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bisim
open CashVM.WhirM2Blake3Bytes CashVM.WhirM2Blake3Decode

/-! ## Section 0: Fast `fnLookup` Lemmas for `OP_DEFINE` Entries `0..124` -/

private theorem m2_fnLookup_cons_ne {k1 k2 v : ByteArray} {tl : List (ByteArray × ByteArray)}
    (h : (k1 == k2) = false) : fnLookup ((k1, v) :: tl) k2 = fnLookup tl k2 := by simp [fnLookup, h]

private theorem fnLookup_nth_of_key {tbl : List (ByteArray × ByteArray)} {i : Nat} {k v : ByteArray}
    (hi : i < tbl.length)
    (hkv : tbl[i]'hi = (k, v))
    (hprev : ((tbl.take i).map Prod.fst).all (fun x => !(x == k)) = true) :
    fnLookup tbl k = some v := by
  induction tbl generalizing i with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hkv; rw [hkv]; simp [fnLookup]
    | succ j =>
      simp only [List.take_succ_cons, List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hprev
      rw [m2_fnLookup_cons_ne hprev.1]
      exact ih (by simpa using hi) (by simpa using hkv) hprev.2

private def m2TblKeys : List ByteArray := [
  ByteArray.mk #[0x43],
  ByteArray.mk #[0x42],
  ByteArray.mk #[0x41],
  ByteArray.mk #[0x3f],
  ByteArray.mk #[0x3e],
  ByteArray.mk #[0x3d],
  ByteArray.mk #[0x3c],
  ByteArray.mk #[0x84],
  ByteArray.mk #[0x83],
  ByteArray.mk #[0x82],
  ByteArray.mk #[0x40],
  ByteArray.mk #[0x7f],
  ByteArray.mk #[0x3b],
  ByteArray.mk #[0x7e],
  ByteArray.mk #[0x73],
  ByteArray.mk #[0x72],
  ByteArray.mk #[0x30],
  ByteArray.mk #[0x2c],
  ByteArray.mk #[0x28],
  ByteArray.mk #[0x71],
  ByteArray.mk #[0x3a],
  ByteArray.mk #[0x18],
  ByteArray.mk #[0x2f],
  ByteArray.mk #[0x2e],
  ByteArray.mk #[0x2d],
  ByteArray.mk #[0x33],
  ByteArray.mk #[0x24],
  ByteArray.mk #[0x0f],
  ByteArray.mk #[0x7d],
  ByteArray.mk #[0x7c],
  ByteArray.mk #[0x7b],
  ByteArray.mk #[0x7a],
  ByteArray.mk #[0x79],
  ByteArray.mk #[0x78],
  ByteArray.mk #[0x77],
  ByteArray.mk #[0x06],
  ByteArray.mk #[0x76],
  ByteArray.mk #[0x16],
  ByteArray.mk #[0x75],
  ByteArray.mk #[0x2a],
  ByteArray.mk #[0x15],
  ByteArray.mk #[0x14],
  ByteArray.empty,
  ByteArray.mk #[0x1b],
  ByteArray.mk #[0x74],
  ByteArray.mk #[0x51],
  ByteArray.mk #[0x0a],
  ByteArray.mk #[0x0e],
  ByteArray.mk #[0x70],
  ByteArray.mk #[0x6f],
  ByteArray.mk #[0x05],
  ByteArray.mk #[0x01],
  ByteArray.mk #[0x86],
  ByteArray.mk #[0x6e],
  ByteArray.mk #[0x50],
  ByteArray.mk #[0x07],
  ByteArray.mk #[0x85],
  ByteArray.mk #[0x39],
  ByteArray.mk #[0x03],
  ByteArray.mk #[0x09],
  ByteArray.mk #[0x23],
  ByteArray.mk #[0x38],
  ByteArray.mk #[0x13],
  ByteArray.mk #[0x4f],
  ByteArray.mk #[0x0b],
  ByteArray.mk #[0x37],
  ByteArray.mk #[0x1a],
  ByteArray.mk #[0x4e],
  ByteArray.mk #[0x04],
  ByteArray.mk #[0x6d],
  ByteArray.mk #[0x22],
  ByteArray.mk #[0x0d],
  ByteArray.mk #[0x02],
  ByteArray.mk #[0x08],
  ByteArray.mk #[0x17],
  ByteArray.mk #[0x12],
  ByteArray.mk #[0x36],
  ByteArray.mk #[0x21],
  ByteArray.mk #[0x6c],
  ByteArray.mk #[0x6b],
  ByteArray.mk #[0x6a],
  ByteArray.mk #[0x69],
  ByteArray.mk #[0x68],
  ByteArray.mk #[0x11],
  ByteArray.mk #[0x4d],
  ByteArray.mk #[0x4c],
  ByteArray.mk #[0x0c],
  ByteArray.mk #[0x10],
  ByteArray.mk #[0x35],
  ByteArray.mk #[0x4b],
  ByteArray.mk #[0x67],
  ByteArray.mk #[0x66],
  ByteArray.mk #[0x20],
  ByteArray.mk #[0x65],
  ByteArray.mk #[0x1f],
  ByteArray.mk #[0x1e],
  ByteArray.mk #[0x1d],
  ByteArray.mk #[0x4a],
  ByteArray.mk #[0x64],
  ByteArray.mk #[0x34],
  ByteArray.mk #[0x1c],
  ByteArray.mk #[0x49],
  ByteArray.mk #[0x48],
  ByteArray.mk #[0x47],
  ByteArray.mk #[0x62],
  ByteArray.mk #[0x19],
  ByteArray.mk #[0x61],
  ByteArray.mk #[0x60],
  ByteArray.mk #[0x5f],
  ByteArray.mk #[0x5e],
  ByteArray.mk #[0x32],
  ByteArray.mk #[0x5d],
  ByteArray.mk #[0x5c],
  ByteArray.mk #[0x46],
  ByteArray.mk #[0x45],
  ByteArray.mk #[0x5b],
  ByteArray.mk #[0x5a],
  ByteArray.mk #[0x59],
  ByteArray.mk #[0x58],
  ByteArray.mk #[0x57],
  ByteArray.mk #[0x56],
  ByteArray.mk #[0x44],
  ByteArray.mk #[0x55],
  ByteArray.mk #[0x31],
  ByteArray.mk #[0x2b],
  ByteArray.mk #[0x29],
  ByteArray.mk #[0x27],
  ByteArray.mk #[0x54],
  ByteArray.mk #[0x26],
  ByteArray.mk #[0x25],
  ByteArray.mk #[0x53],
  ByteArray.mk #[0x52]
]
private theorem m2Tbl_len : whirM2Blake3_fnTable.length = 132 := rfl
private theorem m2Tbl_map_fst : whirM2Blake3_fnTable.map Prod.fst = m2TblKeys := rfl
private theorem fnLookup_m2_at {i : Nat} {k v : ByteArray}
    (hi : i < 132)
    (hkv : whirM2Blake3_fnTable[i]'(by rw [m2Tbl_len]; exact hi) = (k, v))
    (hprev : (m2TblKeys.take i).all (fun x => !(x == k)) = true) :
    fnLookup whirM2Blake3_fnTable k = some v := by
  apply fnLookup_nth_of_key (by rw [m2Tbl_len]; exact hi) hkv
  rw [List.map_take, m2Tbl_map_fst]; exact hprev

theorem m2FnLookup_0 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x52]) = some m2FnBody_0 :=
  fnLookup_m2_at (i := 131) (by omega) rfl (by decide)
theorem m2FnLookup_1 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x53]) = some m2FnBody_1 :=
  fnLookup_m2_at (i := 130) (by omega) rfl (by decide)
theorem m2FnLookup_2 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x25]) = some m2FnBody_2 :=
  fnLookup_m2_at (i := 129) (by omega) rfl (by decide)
theorem m2FnLookup_3 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x26]) = some m2FnBody_3 :=
  fnLookup_m2_at (i := 128) (by omega) rfl (by decide)
theorem m2FnLookup_4 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x54]) = some m2FnBody_4 :=
  fnLookup_m2_at (i := 127) (by omega) rfl (by decide)
theorem m2FnLookup_5 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x27]) = some m2FnBody_5 :=
  fnLookup_m2_at (i := 126) (by omega) rfl (by decide)
theorem m2FnLookup_6 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x29]) = some m2FnBody_6 :=
  fnLookup_m2_at (i := 125) (by omega) rfl (by decide)
theorem m2FnLookup_7 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x2b]) = some m2FnBody_7 :=
  fnLookup_m2_at (i := 124) (by omega) rfl (by decide)
theorem m2FnLookup_8 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x31]) = some m2FnBody_8 :=
  fnLookup_m2_at (i := 123) (by omega) rfl (by decide)
theorem m2FnLookup_9 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x55]) = some m2FnBody_9 :=
  fnLookup_m2_at (i := 122) (by omega) rfl (by decide)
theorem m2FnLookup_10 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x44]) = some m2FnBody_10 :=
  fnLookup_m2_at (i := 121) (by omega) rfl (by decide)
theorem m2FnLookup_11 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x56]) = some m2FnBody_11 :=
  fnLookup_m2_at (i := 120) (by omega) rfl (by decide)
theorem m2FnLookup_12 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x57]) = some m2FnBody_12 :=
  fnLookup_m2_at (i := 119) (by omega) rfl (by decide)
theorem m2FnLookup_13 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x58]) = some m2FnBody_13 :=
  fnLookup_m2_at (i := 118) (by omega) rfl (by decide)
theorem m2FnLookup_14 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x59]) = some m2FnBody_14 :=
  fnLookup_m2_at (i := 117) (by omega) rfl (by decide)
theorem m2FnLookup_15 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x5a]) = some m2FnBody_15 :=
  fnLookup_m2_at (i := 116) (by omega) rfl (by decide)
theorem m2FnLookup_16 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x5b]) = some m2FnBody_16 :=
  fnLookup_m2_at (i := 115) (by omega) rfl (by decide)
theorem m2FnLookup_17 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x45]) = some m2FnBody_17 :=
  fnLookup_m2_at (i := 114) (by omega) rfl (by decide)
theorem m2FnLookup_18 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x46]) = some m2FnBody_18 :=
  fnLookup_m2_at (i := 113) (by omega) rfl (by decide)
theorem m2FnLookup_19 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x5c]) = some m2FnBody_19 :=
  fnLookup_m2_at (i := 112) (by omega) rfl (by decide)
theorem m2FnLookup_20 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x5d]) = some m2FnBody_20 :=
  fnLookup_m2_at (i := 111) (by omega) rfl (by decide)
theorem m2FnLookup_21 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x32]) = some m2FnBody_21 :=
  fnLookup_m2_at (i := 110) (by omega) rfl (by decide)
theorem m2FnLookup_22 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x5e]) = some m2FnBody_22 :=
  fnLookup_m2_at (i := 109) (by omega) rfl (by decide)
theorem m2FnLookup_23 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x5f]) = some m2FnBody_23 :=
  fnLookup_m2_at (i := 108) (by omega) rfl (by decide)
theorem m2FnLookup_24 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x60]) = some m2FnBody_24 :=
  fnLookup_m2_at (i := 107) (by omega) rfl (by decide)
theorem m2FnLookup_25 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x61]) = some m2FnBody_25 :=
  fnLookup_m2_at (i := 106) (by omega) rfl (by decide)
theorem m2FnLookup_26 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x19]) = some m2FnBody_26 :=
  fnLookup_m2_at (i := 105) (by omega) rfl (by decide)
theorem m2FnLookup_27 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x62]) = some m2FnBody_27 :=
  fnLookup_m2_at (i := 104) (by omega) rfl (by decide)
theorem m2FnLookup_28 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x47]) = some m2FnBody_28 :=
  fnLookup_m2_at (i := 103) (by omega) rfl (by decide)
theorem m2FnLookup_29 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x48]) = some m2FnBody_29 :=
  fnLookup_m2_at (i := 102) (by omega) rfl (by decide)
theorem m2FnLookup_30 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x49]) = some m2FnBody_30 :=
  fnLookup_m2_at (i := 101) (by omega) rfl (by decide)
theorem m2FnLookup_31 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x1c]) = some m2FnBody_31 :=
  fnLookup_m2_at (i := 100) (by omega) rfl (by decide)
theorem m2FnLookup_32 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x34]) = some m2FnBody_32 :=
  fnLookup_m2_at (i := 99) (by omega) rfl (by decide)
theorem m2FnLookup_33 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x64]) = some m2FnBody_33 :=
  fnLookup_m2_at (i := 98) (by omega) rfl (by decide)
theorem m2FnLookup_34 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x4a]) = some m2FnBody_34 :=
  fnLookup_m2_at (i := 97) (by omega) rfl (by decide)
theorem m2FnLookup_35 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x1d]) = some m2FnBody_35 :=
  fnLookup_m2_at (i := 96) (by omega) rfl (by decide)
theorem m2FnLookup_36 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x1e]) = some m2FnBody_36 :=
  fnLookup_m2_at (i := 95) (by omega) rfl (by decide)
theorem m2FnLookup_37 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x1f]) = some m2FnBody_37 :=
  fnLookup_m2_at (i := 94) (by omega) rfl (by decide)
theorem m2FnLookup_38 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x65]) = some m2FnBody_38 :=
  fnLookup_m2_at (i := 93) (by omega) rfl (by decide)
theorem m2FnLookup_39 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x20]) = some m2FnBody_39 :=
  fnLookup_m2_at (i := 92) (by omega) rfl (by decide)
theorem m2FnLookup_40 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x66]) = some m2FnBody_40 :=
  fnLookup_m2_at (i := 91) (by omega) rfl (by decide)
theorem m2FnLookup_41 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x67]) = some m2FnBody_41 :=
  fnLookup_m2_at (i := 90) (by omega) rfl (by decide)
theorem m2FnLookup_42 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x4b]) = some m2FnBody_42 :=
  fnLookup_m2_at (i := 89) (by omega) rfl (by decide)
theorem m2FnLookup_43 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x35]) = some m2FnBody_43 :=
  fnLookup_m2_at (i := 88) (by omega) rfl (by decide)
theorem m2FnLookup_44 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x10]) = some m2FnBody_44 :=
  fnLookup_m2_at (i := 87) (by omega) rfl (by decide)
theorem m2FnLookup_45 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x0c]) = some m2FnBody_45 :=
  fnLookup_m2_at (i := 86) (by omega) rfl (by decide)
theorem m2FnLookup_46 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x4c]) = some m2FnBody_46 :=
  fnLookup_m2_at (i := 85) (by omega) rfl (by decide)
theorem m2FnLookup_47 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x4d]) = some m2FnBody_47 :=
  fnLookup_m2_at (i := 84) (by omega) rfl (by decide)
theorem m2FnLookup_48 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x11]) = some m2FnBody_48 :=
  fnLookup_m2_at (i := 83) (by omega) rfl (by decide)
theorem m2FnLookup_49 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x68]) = some m2FnBody_49 :=
  fnLookup_m2_at (i := 82) (by omega) rfl (by decide)
theorem m2FnLookup_50 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x69]) = some m2FnBody_50 :=
  fnLookup_m2_at (i := 81) (by omega) rfl (by decide)
theorem m2FnLookup_51 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x6a]) = some m2FnBody_51 :=
  fnLookup_m2_at (i := 80) (by omega) rfl (by decide)
theorem m2FnLookup_52 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x6b]) = some m2FnBody_52 :=
  fnLookup_m2_at (i := 79) (by omega) rfl (by decide)
theorem m2FnLookup_53 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x6c]) = some m2FnBody_53 :=
  fnLookup_m2_at (i := 78) (by omega) rfl (by decide)
theorem m2FnLookup_54 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x21]) = some m2FnBody_54 :=
  fnLookup_m2_at (i := 77) (by omega) rfl (by decide)
theorem m2FnLookup_55 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x36]) = some m2FnBody_55 :=
  fnLookup_m2_at (i := 76) (by omega) rfl (by decide)
theorem m2FnLookup_56 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x12]) = some m2FnBody_56 :=
  fnLookup_m2_at (i := 75) (by omega) rfl (by decide)
theorem m2FnLookup_57 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x17]) = some m2FnBody_57 :=
  fnLookup_m2_at (i := 74) (by omega) rfl (by decide)
theorem m2FnLookup_58 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x08]) = some m2FnBody_58 :=
  fnLookup_m2_at (i := 73) (by omega) rfl (by decide)
theorem m2FnLookup_59 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x02]) = some m2FnBody_59 :=
  fnLookup_m2_at (i := 72) (by omega) rfl (by decide)
theorem m2FnLookup_60 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x0d]) = some m2FnBody_60 :=
  fnLookup_m2_at (i := 71) (by omega) rfl (by decide)
theorem m2FnLookup_61 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x22]) = some m2FnBody_61 :=
  fnLookup_m2_at (i := 70) (by omega) rfl (by decide)
theorem m2FnLookup_62 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x6d]) = some m2FnBody_62 :=
  fnLookup_m2_at (i := 69) (by omega) rfl (by decide)
theorem m2FnLookup_63 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x04]) = some m2FnBody_63 :=
  fnLookup_m2_at (i := 68) (by omega) rfl (by decide)
theorem m2FnLookup_64 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x4e]) = some m2FnBody_64 :=
  fnLookup_m2_at (i := 67) (by omega) rfl (by decide)
theorem m2FnLookup_65 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x1a]) = some m2FnBody_65 :=
  fnLookup_m2_at (i := 66) (by omega) rfl (by decide)
theorem m2FnLookup_66 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x37]) = some m2FnBody_66 :=
  fnLookup_m2_at (i := 65) (by omega) rfl (by decide)
theorem m2FnLookup_67 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x0b]) = some m2FnBody_67 :=
  fnLookup_m2_at (i := 64) (by omega) rfl (by decide)
theorem m2FnLookup_68 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x4f]) = some m2FnBody_68 :=
  fnLookup_m2_at (i := 63) (by omega) rfl (by decide)
theorem m2FnLookup_69 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x13]) = some m2FnBody_69 :=
  fnLookup_m2_at (i := 62) (by omega) rfl (by decide)
theorem m2FnLookup_70 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x38]) = some m2FnBody_70 :=
  fnLookup_m2_at (i := 61) (by omega) rfl (by decide)
theorem m2FnLookup_71 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x23]) = some m2FnBody_71 :=
  fnLookup_m2_at (i := 60) (by omega) rfl (by decide)
theorem m2FnLookup_72 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x09]) = some m2FnBody_72 :=
  fnLookup_m2_at (i := 59) (by omega) rfl (by decide)
theorem m2FnLookup_73 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x03]) = some m2FnBody_73 :=
  fnLookup_m2_at (i := 58) (by omega) rfl (by decide)
theorem m2FnLookup_74 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x39]) = some m2FnBody_74 :=
  fnLookup_m2_at (i := 57) (by omega) rfl (by decide)
theorem m2FnLookup_75 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x85]) = some m2FnBody_75 :=
  fnLookup_m2_at (i := 56) (by omega) rfl (by decide)
theorem m2FnLookup_76 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x07]) = some m2FnBody_76 :=
  fnLookup_m2_at (i := 55) (by omega) rfl (by decide)
theorem m2FnLookup_77 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x50]) = some m2FnBody_77 :=
  fnLookup_m2_at (i := 54) (by omega) rfl (by decide)
theorem m2FnLookup_78 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x6e]) = some m2FnBody_78 :=
  fnLookup_m2_at (i := 53) (by omega) rfl (by decide)
theorem m2FnLookup_79 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x86]) = some m2FnBody_79 :=
  fnLookup_m2_at (i := 52) (by omega) rfl (by decide)
theorem m2FnLookup_80 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x01]) = some m2FnBody_80 :=
  fnLookup_m2_at (i := 51) (by omega) rfl (by decide)
theorem m2FnLookup_81 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x05]) = some m2FnBody_81 :=
  fnLookup_m2_at (i := 50) (by omega) rfl (by decide)
theorem m2FnLookup_82 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x6f]) = some m2FnBody_82 :=
  fnLookup_m2_at (i := 49) (by omega) rfl (by decide)
theorem m2FnLookup_83 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x70]) = some m2FnBody_83 :=
  fnLookup_m2_at (i := 48) (by omega) rfl (by decide)
theorem m2FnLookup_84 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x0e]) = some m2FnBody_84 :=
  fnLookup_m2_at (i := 47) (by omega) rfl (by decide)
theorem m2FnLookup_85 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x0a]) = some m2FnBody_85 :=
  fnLookup_m2_at (i := 46) (by omega) rfl (by decide)
theorem m2FnLookup_86 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x51]) = some m2FnBody_86 :=
  fnLookup_m2_at (i := 45) (by omega) rfl (by decide)
theorem m2FnLookup_87 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x74]) = some m2FnBody_87 :=
  fnLookup_m2_at (i := 44) (by omega) rfl (by decide)
theorem m2FnLookup_88 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x1b]) = some m2FnBody_88 :=
  fnLookup_m2_at (i := 43) (by omega) rfl (by decide)
theorem m2FnLookup_89 : fnLookup whirM2Blake3_fnTable (ByteArray.empty) = some m2FnBody_89 :=
  fnLookup_m2_at (i := 42) (by omega) rfl (by decide)
theorem m2FnLookup_90 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x14]) = some m2FnBody_90 :=
  fnLookup_m2_at (i := 41) (by omega) rfl (by decide)
theorem m2FnLookup_91 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x15]) = some m2FnBody_91 :=
  fnLookup_m2_at (i := 40) (by omega) rfl (by decide)
theorem m2FnLookup_92 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x2a]) = some m2FnBody_92 :=
  fnLookup_m2_at (i := 39) (by omega) rfl (by decide)
theorem m2FnLookup_93 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x75]) = some m2FnBody_93 :=
  fnLookup_m2_at (i := 38) (by omega) rfl (by decide)
theorem m2FnLookup_94 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x16]) = some m2FnBody_94 :=
  fnLookup_m2_at (i := 37) (by omega) rfl (by decide)
theorem m2FnLookup_95 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x76]) = some m2FnBody_95 :=
  fnLookup_m2_at (i := 36) (by omega) rfl (by decide)
theorem m2FnLookup_96 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x06]) = some m2FnBody_96 :=
  fnLookup_m2_at (i := 35) (by omega) rfl (by decide)
theorem m2FnLookup_97 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x77]) = some m2FnBody_97 :=
  fnLookup_m2_at (i := 34) (by omega) rfl (by decide)
theorem m2FnLookup_98 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x78]) = some m2FnBody_98 :=
  fnLookup_m2_at (i := 33) (by omega) rfl (by decide)
theorem m2FnLookup_99 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x79]) = some m2FnBody_99 :=
  fnLookup_m2_at (i := 32) (by omega) rfl (by decide)
theorem m2FnLookup_100 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x7a]) = some m2FnBody_100 :=
  fnLookup_m2_at (i := 31) (by omega) rfl (by decide)
theorem m2FnLookup_101 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x7b]) = some m2FnBody_101 :=
  fnLookup_m2_at (i := 30) (by omega) rfl (by decide)
theorem m2FnLookup_102 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x7c]) = some m2FnBody_102 :=
  fnLookup_m2_at (i := 29) (by omega) rfl (by decide)
theorem m2FnLookup_103 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x7d]) = some m2FnBody_103 :=
  fnLookup_m2_at (i := 28) (by omega) rfl (by decide)
theorem m2FnLookup_104 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x0f]) = some m2FnBody_104 :=
  fnLookup_m2_at (i := 27) (by omega) rfl (by decide)
theorem m2FnLookup_105 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x24]) = some m2FnBody_105 :=
  fnLookup_m2_at (i := 26) (by omega) rfl (by decide)
theorem m2FnLookup_106 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x33]) = some m2FnBody_106 :=
  fnLookup_m2_at (i := 25) (by omega) rfl (by decide)
theorem m2FnLookup_107 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x2d]) = some m2FnBody_107 :=
  fnLookup_m2_at (i := 24) (by omega) rfl (by decide)
theorem m2FnLookup_108 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x2e]) = some m2FnBody_108 :=
  fnLookup_m2_at (i := 23) (by omega) rfl (by decide)
theorem m2FnLookup_109 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x2f]) = some m2FnBody_109 :=
  fnLookup_m2_at (i := 22) (by omega) rfl (by decide)
theorem m2FnLookup_110 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x18]) = some m2FnBody_110 :=
  fnLookup_m2_at (i := 21) (by omega) rfl (by decide)
theorem m2FnLookup_111 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x3a]) = some m2FnBody_111 :=
  fnLookup_m2_at (i := 20) (by omega) rfl (by decide)
theorem m2FnLookup_112 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x71]) = some m2FnBody_112 :=
  fnLookup_m2_at (i := 19) (by omega) rfl (by decide)
theorem m2FnLookup_113 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x28]) = some m2FnBody_113 :=
  fnLookup_m2_at (i := 18) (by omega) rfl (by decide)
theorem m2FnLookup_114 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x2c]) = some m2FnBody_114 :=
  fnLookup_m2_at (i := 17) (by omega) rfl (by decide)
theorem m2FnLookup_115 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x30]) = some m2FnBody_115 :=
  fnLookup_m2_at (i := 16) (by omega) rfl (by decide)
theorem m2FnLookup_116 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x72]) = some m2FnBody_116 :=
  fnLookup_m2_at (i := 15) (by omega) rfl (by decide)
theorem m2FnLookup_117 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x73]) = some m2FnBody_117 :=
  fnLookup_m2_at (i := 14) (by omega) rfl (by decide)
theorem m2FnLookup_118 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x7e]) = some m2FnBody_118 :=
  fnLookup_m2_at (i := 13) (by omega) rfl (by decide)
theorem m2FnLookup_119 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x3b]) = some m2FnBody_119 :=
  fnLookup_m2_at (i := 12) (by omega) rfl (by decide)
theorem m2FnLookup_120 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x7f]) = some m2FnBody_120 :=
  fnLookup_m2_at (i := 11) (by omega) rfl (by decide)
theorem m2FnLookup_121 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x40]) = some m2FnBody_121 :=
  fnLookup_m2_at (i := 10) (by omega) rfl (by decide)
theorem m2FnLookup_122 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x82]) = some m2FnBody_122 :=
  fnLookup_m2_at (i := 9) (by omega) rfl (by decide)
theorem m2FnLookup_123 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x83]) = some m2FnBody_123 :=
  fnLookup_m2_at (i := 8) (by omega) rfl (by decide)
theorem m2FnLookup_124 : fnLookup whirM2Blake3_fnTable (ByteArray.mk #[0x84]) = some m2FnBody_124 :=
  fnLookup_m2_at (i := 7) (by omega) rfl (by decide)

/-! ## Section 1: 24 Byte-Exact `OP_DEFINE` Functions (Zero-Cost Direct Reuse) -/

set_option maxRecDepth 80000 in
theorem m2FnBody_15_eq_v2 : m2FnBody_15 = v2FnBody_74 := by decide
theorem m2FnOps_15_eq_v2 : m2FnOps_15 = v2FnOps_74 :=
  Option.some.inj (decode_m2FnBody_15.symm.trans (by rw [m2FnBody_15_eq_v2]; exact decode_v2FnBody_74))
abbrev cert_m2_fn15_ALT_DRAIN_SENTINEL := @cert_v2_fn74_ALT_DRAIN_SENTINEL
set_option maxRecDepth 80000 in
theorem m2FnBody_16_eq_v2 : m2FnBody_16 = v2FnBody_75 := by decide
theorem m2FnOps_16_eq_v2 : m2FnOps_16 = v2FnOps_75 :=
  Option.some.inj (decode_m2FnBody_16.symm.trans (by rw [m2FnBody_16_eq_v2]; exact decode_v2FnBody_75))
abbrev cert_m2_fn16_PAD9_CAT_SWAP := @cert_v2_fn75_PAD9_CAT_SWAP
set_option maxRecDepth 80000 in
theorem m2FnBody_40_eq_v2 : m2FnBody_40 = v2FnBody_89 := by decide
theorem m2FnOps_40_eq_v2 : m2FnOps_40 = v2FnOps_89 :=
  Option.some.inj (decode_m2FnBody_40.symm.trans (by rw [m2FnBody_40_eq_v2]; exact decode_v2FnBody_89))
abbrev cert_m2_fn40_MUL2_MOD_P := @cert_v2_fn89_MUL2_MOD_P
set_option maxRecDepth 80000 in
theorem m2FnBody_58_eq_v2 : m2FnBody_58 = v2FnBody_7 := by decide
theorem m2FnOps_58_eq_v2 : m2FnOps_58 = v2FnOps_7 :=
  Option.some.inj (decode_m2FnBody_58.symm.trans (by rw [m2FnBody_58_eq_v2]; exact decode_v2FnBody_7))
abbrev cert_m2_fn58_UNP_U64_RAW := @cert_v2_fn7_UNP_U64_RAW
set_option maxRecDepth 80000 in
theorem m2FnBody_61_eq_v2 : m2FnBody_61 = v2FnBody_38 := by decide
theorem m2FnOps_61_eq_v2 : m2FnOps_61 = fnOps_27 :=
  Option.some.inj (decode_m2FnBody_61.symm.trans (by rw [m2FnBody_61_eq_v2]; exact decode_v2FnBody_38))
abbrev cert_m2_fn61_MK_POW_ENTRY := @cert_v2_fn38_MK_POW_ENTRY
set_option maxRecDepth 80000 in
theorem m2FnBody_63_eq_v2 : m2FnBody_63 = v2FnBody_33 := by decide
theorem m2FnOps_63_eq_v2 : m2FnOps_63 = fnOps_23 :=
  Option.some.inj (decode_m2FnBody_63.symm.trans (by rw [m2FnBody_63_eq_v2]; exact decode_v2FnBody_33))
abbrev cert_m2_fn63_SLICE_24 := @cert_v2_fn33_SLICE_24
set_option maxRecDepth 80000 in
theorem m2FnBody_66_eq_v2 : m2FnBody_66 = v2FnBody_49 := by decide
theorem m2FnOps_66_eq_v2 : m2FnOps_66 = v2FnOps_49 :=
  Option.some.inj (decode_m2FnBody_66.symm.trans (by rw [m2FnBody_66_eq_v2]; exact decode_v2FnBody_49))
abbrev cert_m2_fn66_SWAP_PK24_TO_17 := @cert_v2_fn49_SWAP_PK24_TO_17
set_option maxRecDepth 80000 in
theorem m2FnBody_71_eq_v2 : m2FnBody_71 = v2FnBody_39 := by decide
theorem m2FnOps_71_eq_v2 : m2FnOps_71 = v2FnOps_39 :=
  Option.some.inj (decode_m2FnBody_71.symm.trans (by rw [m2FnBody_71_eq_v2]; exact decode_v2FnBody_39))
abbrev cert_m2_fn71_MUL_MOD_P_STEP := @cert_v2_fn39_MUL_MOD_P_STEP
set_option maxRecDepth 80000 in
theorem m2FnBody_74_eq_v2 : m2FnBody_74 = v2FnBody_40 := by decide
theorem m2FnOps_74_eq_v2 : m2FnOps_74 = fnOps_28 :=
  Option.some.inj (decode_m2FnBody_74.symm.trans (by rw [m2FnBody_74_eq_v2]; exact decode_v2FnBody_40))
abbrev cert_m2_fn74_MULE_PK := @cert_v2_fn40_MULE_PK
set_option maxRecDepth 80000 in
theorem m2FnBody_76_eq_v2 : m2FnBody_76 = v2FnBody_1 := by decide
theorem m2FnOps_76_eq_v2 : m2FnOps_76 = fnOps_2 :=
  Option.some.inj (decode_m2FnBody_76.symm.trans (by rw [m2FnBody_76_eq_v2]; exact decode_v2FnBody_1))
abbrev cert_m2_fn76_ADDE := @cert_v2_fn1_ADDE
set_option maxRecDepth 80000 in
theorem m2FnBody_77_eq_v2 : m2FnBody_77 = v2FnBody_8 := by decide
theorem m2FnOps_77_eq_v2 : m2FnOps_77 = fnOps_5 :=
  Option.some.inj (decode_m2FnBody_77.symm.trans (by rw [m2FnBody_77_eq_v2]; exact decode_v2FnBody_8))
abbrev cert_m2_fn77_SUBE := @cert_v2_fn8_SUBE
set_option maxRecDepth 80000 in
theorem m2FnBody_78_eq_v2 : m2FnBody_78 = v2FnBody_31 := by decide
theorem m2FnOps_78_eq_v2 : m2FnOps_78 = fnOps_29 :=
  Option.some.inj (decode_m2FnBody_78.symm.trans (by rw [m2FnBody_78_eq_v2]; exact decode_v2FnBody_31))
abbrev cert_m2_fn78_MULF := @cert_v2_fn31_MULF
set_option maxRecDepth 80000 in
theorem m2FnBody_80_eq_v2 : m2FnBody_80 = v2FnBody_5 := by decide
theorem m2FnOps_80_eq_v2 : m2FnOps_80 = v2FnOps_5 :=
  Option.some.inj (decode_m2FnBody_80.symm.trans (by rw [m2FnBody_80_eq_v2]; exact decode_v2FnBody_5))
abbrev cert_m2_fn80_UNP_EF := @cert_v2_fn5_UNP_EF
abbrev cert_m2_fn80_UNP_EF_iff := @cert_v2_fn5_UNP_EF_iff
set_option maxRecDepth 80000 in
theorem m2FnBody_81_eq_v2 : m2FnBody_81 = v2FnBody_2 := by decide
theorem m2FnOps_81_eq_v2 : m2FnOps_81 = v2FnOps_2 :=
  Option.some.inj (decode_m2FnBody_81.symm.trans (by rw [m2FnBody_81_eq_v2]; exact decode_v2FnBody_2))
abbrev cert_m2_fn81_PK_EF := @cert_v2_fn2_PK_EF
set_option maxRecDepth 80000 in
theorem m2FnBody_84_eq_v2 : m2FnBody_84 = v2FnBody_66 := by decide
theorem m2FnOps_84_eq_v2 : m2FnOps_84 = fnOps_44 :=
  Option.some.inj (decode_m2FnBody_84.symm.trans (by rw [m2FnBody_84_eq_v2]; exact decode_v2FnBody_66))
abbrev cert_m2_fn84_OBS := @cert_v2_fn66_OBS
set_option maxRecDepth 80000 in
theorem m2FnBody_85_eq_v2 : m2FnBody_85 = v2FnBody_41 := by decide
theorem m2FnOps_85_eq_v2 : m2FnOps_85 = fnOps_30 :=
  Option.some.inj (decode_m2FnBody_85.symm.trans (by rw [m2FnBody_85_eq_v2]; exact decode_v2FnBody_41))
abbrev cert_m2_fn85_SQZ_EF := @cert_v2_fn41_SQZ_EF
set_option maxRecDepth 80000 in
theorem m2FnBody_87_eq_v2 : m2FnBody_87 = v2FnBody_99 := by decide
theorem m2FnOps_87_eq_v2 : m2FnOps_87 = v2FnOps_99 :=
  Option.some.inj (decode_m2FnBody_87.symm.trans (by rw [m2FnBody_87_eq_v2]; exact decode_v2FnBody_99))
abbrev cert_m2_fn87_MERKLE_PRUNED := @cert_v2_fn99_MERKLE_PRUNED
set_option maxRecDepth 80000 in
theorem m2FnBody_89_eq_v2 : m2FnBody_89 = v2FnBody_10 := by decide
theorem m2FnOps_89_eq_v2 : m2FnOps_89 = v2FnOps_10 :=
  Option.some.inj (decode_m2FnBody_89.symm.trans (by rw [m2FnBody_89_eq_v2]; exact decode_v2FnBody_10))
abbrev cert_m2_fn89_PAIRK := @cert_v2_fn10_PAIRK
set_option maxRecDepth 80000 in
theorem m2FnBody_90_eq_v2 : m2FnBody_90 = v2FnBody_9 := by decide
theorem m2FnOps_90_eq_v2 : m2FnOps_90 = v2FnOps_9 :=
  Option.some.inj (decode_m2FnBody_90.symm.trans (by rw [m2FnBody_90_eq_v2]; exact decode_v2FnBody_9))
abbrev cert_m2_fn90_QUAD_STEP := @cert_v2_fn9_QUAD_STEP
set_option maxRecDepth 80000 in
theorem m2FnBody_91_eq_v2 : m2FnBody_91 = v2FnBody_19 := by decide
theorem m2FnOps_91_eq_v2 : m2FnOps_91 = fnOps_14 :=
  Option.some.inj (decode_m2FnBody_91.symm.trans (by rw [m2FnBody_91_eq_v2]; exact decode_v2FnBody_19))
abbrev cert_m2_fn91_MUL_COL17_PK := @cert_v2_fn19_MUL_COL17_PK
set_option maxRecDepth 80000 in
theorem m2FnBody_92_eq_v2 : m2FnBody_92 = v2FnBody_6 := by decide
theorem m2FnOps_92_eq_v2 : m2FnOps_92 = fnOps_8 :=
  Option.some.inj (decode_m2FnBody_92.symm.trans (by rw [m2FnBody_92_eq_v2]; exact decode_v2FnBody_6))
abbrev cert_m2_fn92_CANON17 := @cert_v2_fn6_CANON17
set_option maxRecDepth 80000 in
theorem m2FnBody_93_eq_v2 : m2FnBody_93 = v2FnBody_100 := by decide
theorem m2FnOps_93_eq_v2 : m2FnOps_93 = fnOps_75 :=
  Option.some.inj (decode_m2FnBody_93.symm.trans (by rw [m2FnBody_93_eq_v2]; exact decode_v2FnBody_100))
abbrev cert_m2_fn93_MUL_COL17_CANON := @cert_v2_fn100_MUL_COL17_CANON
abbrev cert_m2_fn93_MUL_COL17_CANON_packed := @cert_v2_fn100_MUL_COL17_CANON_packed
set_option maxRecDepth 80000 in
theorem m2FnBody_94_eq_v2 : m2FnBody_94 = v2FnBody_17 := by decide
theorem m2FnOps_94_eq_v2 : m2FnOps_94 = fnOps_15 :=
  Option.some.inj (decode_m2FnBody_94.symm.trans (by rw [m2FnBody_94_eq_v2]; exact decode_v2FnBody_17))
abbrev cert_m2_fn94_P_PK := @cert_v2_fn17_P_PK
set_option maxRecDepth 80000 in
theorem m2FnBody_96_eq_v2 : m2FnBody_96 = v2FnBody_4 := by decide
theorem m2FnOps_96_eq_v2 : m2FnOps_96 = v2FnOps_4 :=
  Option.some.inj (decode_m2FnBody_96.symm.trans (by rw [m2FnBody_96_eq_v2]; exact decode_v2FnBody_4))
abbrev cert_m2_fn96_UNPK_SK := @cert_v2_fn4_UNPK_SK

/-! ## Section 2: Closed `OP_INVOKE`-Remapping Bisimulation Engine (12 Additional Functions) -/

def m2BisimIdMap : List (ByteArray × ByteArray) := [
  (ByteArray.mk #[0x4a], ByteArray.mk #[0x5a]),
  (ByteArray.mk #[0x4b], ByteArray.mk #[0x5b]),
  (ByteArray.mk #[0x59], ByteArray.mk #[0x66]),
  (ByteArray.mk #[0x07], ByteArray.mk #[0x08]),
  (ByteArray.mk #[0x26], ByteArray.mk #[0x22]),
  (ByteArray.mk #[0x21], ByteArray.mk #[0x04]),
  (ByteArray.mk #[0x31], ByteArray.mk #[0x37]),
  (ByteArray.mk #[0x27], ByteArray.mk #[0x23]),
  (ByteArray.mk #[0x28], ByteArray.mk #[0x39]),
  (ByteArray.mk #[0x01], ByteArray.mk #[0x07]),
  (ByteArray.mk #[0x08], ByteArray.mk #[0x50]),
  (ByteArray.mk #[0x1f], ByteArray.mk #[0x6e]),
  (ByteArray.mk #[0x05], ByteArray.mk #[0x01]),
  (ByteArray.mk #[0x02], ByteArray.mk #[0x05]),
  (ByteArray.mk #[0x42], ByteArray.mk #[0x0e]),
  (ByteArray.mk #[0x29], ByteArray.mk #[0x0a]),
  (ByteArray.mk #[0x63], ByteArray.mk #[0x74]),
  (ByteArray.mk #[0x0a], ByteArray.empty),
  (ByteArray.mk #[0x09], ByteArray.mk #[0x14]),
  (ByteArray.mk #[0x13], ByteArray.mk #[0x15]),
  (ByteArray.mk #[0x06], ByteArray.mk #[0x2a]),
  (ByteArray.mk #[0x64], ByteArray.mk #[0x75]),
  (ByteArray.mk #[0x11], ByteArray.mk #[0x16]),
  (ByteArray.mk #[0x04], ByteArray.mk #[0x06]),
  (ByteArray.mk #[0x41], ByteArray.mk #[0x4c]),
  (ByteArray.mk #[0x1d], ByteArray.mk #[0x36]),
  (ByteArray.empty, ByteArray.mk #[0x03]),
  (ByteArray.mk #[0x1e], ByteArray.mk #[0x85]),
  (ByteArray.mk #[0x61], ByteArray.mk #[0x6f]),
  (ByteArray.mk #[0x5c], ByteArray.mk #[0x51]),
  (ByteArray.mk #[0x67], ByteArray.mk #[0x7b]),
  (ByteArray.mk #[0x68], ByteArray.mk #[0x7c]),
  (ByteArray.mk #[0x0c], ByteArray.mk #[0x0f]),
  (ByteArray.mk #[0x0d], ByteArray.mk #[0x71]),
  (ByteArray.mk #[0x5f], ByteArray.mk #[0x73])
]

inductive M2BisimRel : Array Opcode → Array Opcode → Prop where
  | p_15 : M2BisimRel v2FnOps_74 v2FnOps_74
  | p_16 : M2BisimRel v2FnOps_75 v2FnOps_75
  | p_40 : M2BisimRel v2FnOps_89 v2FnOps_89
  | p_58 : M2BisimRel v2FnOps_7 v2FnOps_7
  | p_61 : M2BisimRel fnOps_27 fnOps_27
  | p_63 : M2BisimRel fnOps_23 fnOps_23
  | p_66 : M2BisimRel v2FnOps_49 v2FnOps_49
  | p_71 : M2BisimRel v2FnOps_39 v2FnOps_39
  | p_74 : M2BisimRel fnOps_28 fnOps_28
  | p_76 : M2BisimRel fnOps_2 fnOps_2
  | p_77 : M2BisimRel fnOps_5 fnOps_5
  | p_78 : M2BisimRel fnOps_29 fnOps_29
  | p_80 : M2BisimRel v2FnOps_5 v2FnOps_5
  | p_81 : M2BisimRel v2FnOps_2 v2FnOps_2
  | p_84 : M2BisimRel fnOps_44 fnOps_44
  | p_85 : M2BisimRel fnOps_30 fnOps_30
  | p_87 : M2BisimRel v2FnOps_99 v2FnOps_99
  | p_89 : M2BisimRel v2FnOps_10 v2FnOps_10
  | p_90 : M2BisimRel v2FnOps_9 v2FnOps_9
  | p_91 : M2BisimRel fnOps_14 fnOps_14
  | p_92 : M2BisimRel fnOps_8 fnOps_8
  | p_93 : M2BisimRel fnOps_75 fnOps_75
  | p_94 : M2BisimRel fnOps_15 fnOps_15
  | p_96 : M2BisimRel v2FnOps_4 v2FnOps_4
  | p_46 : M2BisimRel v2FnOps_65 m2FnOps_46
  | p_55 : M2BisimRel v2FnOps_29 m2FnOps_55
  | p_73 : M2BisimRel fnOps_0 m2FnOps_73
  | p_75 : M2BisimRel fnOps_22 m2FnOps_75
  | p_82 : M2BisimRel v2FnOps_97 m2FnOps_82
  | p_86 : M2BisimRel v2FnOps_92 m2FnOps_86
  | p_101 : M2BisimRel v2FnOps_103 m2FnOps_101
  | p_102 : M2BisimRel v2FnOps_104 m2FnOps_102
  | p_104 : M2BisimRel v2FnOps_12 m2FnOps_104
  | p_112 : M2BisimRel v2FnOps_13 m2FnOps_112
  | p_117 : M2BisimRel v2FnOps_95 m2FnOps_117

private def v2Fn104_m2c0 : Array Opcode := #[.opDup, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x41]), .opInvoke, .opDrop, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .push (.direct 2) (ByteArray.mk #[0x82, 0x00]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x83, 0x00]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x84, 0x00]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x85, 0x00]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x86, 0x00]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd]
private def v2Fn104_m2b0 : List UInt8 := [0x76, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x01, 0x41, 0x8a, 0x75, 0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93]
private def m2Fn102_m2b0 : List UInt8 := [0x76, 0x01, 0x4c, 0x8a, 0x01, 0x4c, 0x8a, 0x01, 0x4c, 0x8a, 0x75, 0x02, 0x80, 0x00, 0x79, 0x02, 0x82, 0x00, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x02, 0x83, 0x00, 0x79, 0x60, 0x79, 0x95, 0x93, 0x02, 0x84, 0x00, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x02, 0x85, 0x00, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x02, 0x86, 0x00, 0x79, 0x5d, 0x79, 0x95, 0x93]
private def v2Fn104_m2c1 : Array Opcode := #[.push (.direct 2) (ByteArray.mk #[0x87, 0x00]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x88, 0x00]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x89, 0x00]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8a, 0x00]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8b, 0x00]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8c, 0x00]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8d, 0x00]), .opPick, .opSmallInt 6, .opPick]
private def v2Fn104_m2b1 : List UInt8 := [0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79]
private def m2Fn102_m2b1 : List UInt8 := [0x02, 0x87, 0x00, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x02, 0x88, 0x00, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x02, 0x89, 0x00, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x02, 0x8a, 0x00, 0x79, 0x59, 0x79, 0x95, 0x93, 0x02, 0x8b, 0x00, 0x79, 0x58, 0x79, 0x95, 0x93, 0x02, 0x8c, 0x00, 0x79, 0x57, 0x79, 0x95, 0x93, 0x02, 0x8d, 0x00, 0x79, 0x56, 0x79]
private def v2Fn104_m2c2 : Array Opcode := #[.opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8e, 0x00]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x8f, 0x00]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x90, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x71]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x72]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x73]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x74])]
private def v2Fn104_m2b2 : List UInt8 := [0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74]
private def m2Fn102_m2b2 : List UInt8 := [0x95, 0x93, 0x02, 0x8e, 0x00, 0x79, 0x55, 0x79, 0x95, 0x93, 0x02, 0x8f, 0x00, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x90, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x71, 0x79, 0x93, 0x01, 0x72, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x73, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x74]
private def v2Fn104_m2c3 : Array Opcode := #[.opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x75]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x76]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x77]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x78]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x79]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7a]), .opPick, .opSmallInt 9, .opPick, .opMul]
private def v2Fn104_m2b3 : List UInt8 := [0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95]
private def m2Fn102_m2b3 : List UInt8 := [0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x75, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x76, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x77, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x78, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x79, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x7a, 0x79, 0x59, 0x79, 0x95]
private def v2Fn104_m2c4 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x7b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x7f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 2) (ByteArray.mk #[0x80, 0x00]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver]
private def v2Fn104_m2b4 : List UInt8 := [0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x78]
private def m2Fn102_m2b4 : List UInt8 := [0x93, 0x01, 0x7b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x7c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x7d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x7e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x7f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x02, 0x80, 0x00, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78]
private def v2Fn104_m2c5 : Array Opcode := #[.opMul, .push (.direct 1) (ByteArray.mk #[0x61]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x62]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x63]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x64]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x65]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x66]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x67]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd]
private def v2Fn104_m2b5 : List UInt8 := [0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93]
private def m2Fn102_m2b5 : List UInt8 := [0x95, 0x01, 0x61, 0x79, 0x93, 0x01, 0x62, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x63, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x64, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x65, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x66, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x67, 0x79, 0x5c, 0x79, 0x95, 0x93]
private def v2Fn104_m2c6 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x68]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x69]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6e]), .opPick, .opSmallInt 5, .opPick]
private def v2Fn104_m2b6 : List UInt8 := [0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79]
private def m2Fn102_m2b6 : List UInt8 := [0x01, 0x68, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x69, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x6a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x6b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x6c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x6d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x6e, 0x79, 0x55, 0x79]
private def v2Fn104_m2c7 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x6f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x70]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x51]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x52]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x53]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x54]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x55])]
private def v2Fn104_m2b7 : List UInt8 := [0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55]
private def m2Fn102_m2b7 : List UInt8 := [0x95, 0x93, 0x01, 0x6f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x70, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x51, 0x79, 0x93, 0x01, 0x52, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x53, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x54, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x55]
private def v2Fn104_m2c8 : Array Opcode := #[.opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x56]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x57]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x58]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x59]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5b]), .opPick, .opSmallInt 8, .opPick, .opMul]
private def v2Fn104_m2b8 : List UInt8 := [0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95]
private def m2Fn102_m2b8 : List UInt8 := [0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x56, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x57, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x58, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x59, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x5a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x5b, 0x79, 0x58, 0x79, 0x95]
private def v2Fn104_m2c9 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x5c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x5f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x60]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x41]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x42]), .opPick]
private def v2Fn104_m2b9 : List UInt8 := [0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79]
private def m2Fn102_m2b9 : List UInt8 := [0x93, 0x01, 0x5c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x5d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x5e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x5f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x60, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x41, 0x79, 0x93, 0x01, 0x42, 0x79]
private def v2Fn104_m2c10 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x43]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x44]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x45]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x46]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x47]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x48]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd]
private def v2Fn104_m2b10 : List UInt8 := [0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93]
private def m2Fn102_m2b10 : List UInt8 := [0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x43, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x44, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x45, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x46, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x47, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x48, 0x79, 0x5b, 0x79, 0x95, 0x93]
private def v2Fn104_m2c11 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x49]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x4f]), .opPick, .opSmallInt 4, .opPick]
private def v2Fn104_m2b11 : List UInt8 := [0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79]
private def m2Fn102_m2b11 : List UInt8 := [0x01, 0x49, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x4a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x4b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x4c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x4d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x4e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x4f, 0x79, 0x54, 0x79]
private def v2Fn104_m2c12 : Array Opcode := #[.opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x50]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x31]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x32]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x33]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x34]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x35]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x36])]
private def v2Fn104_m2b12 : List UInt8 := [0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36]
private def m2Fn102_m2b12 : List UInt8 := [0x95, 0x93, 0x01, 0x50, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x31, 0x79, 0x93, 0x01, 0x32, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x33, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x34, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x35, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x36]
private def v2Fn104_m2c13 : Array Opcode := #[.opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x37]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x38]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x39]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3c]), .opPick, .opSmallInt 7, .opPick, .opMul]
private def v2Fn104_m2b13 : List UInt8 := [0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95]
private def m2Fn102_m2b13 : List UInt8 := [0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x37, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x38, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x39, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x3a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x3b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x3c, 0x79, 0x57, 0x79, 0x95]
private def v2Fn104_m2c14 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x3d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x3f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x40]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x21]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x22]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x23]), .opPick]
private def v2Fn104_m2b14 : List UInt8 := [0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79]
private def m2Fn102_m2b14 : List UInt8 := [0x93, 0x01, 0x3d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x3e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x3f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x40, 0x79, 0x53, 0x79, 0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x21, 0x79, 0x93, 0x01, 0x22, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x23, 0x79]
private def v2Fn104_m2c15 : Array Opcode := #[.opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x24]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x25]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x26]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x27]), .opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x28]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x29]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd]
private def v2Fn104_m2b15 : List UInt8 := [0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93]
private def m2Fn102_m2b15 : List UInt8 := [0x60, 0x79, 0x95, 0x93, 0x01, 0x24, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x25, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x26, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x27, 0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x28, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x29, 0x79, 0x5a, 0x79, 0x95, 0x93]
private def v2Fn104_m2c16 : Array Opcode := #[.push (.direct 1) (ByteArray.mk #[0x2a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2d]), .opPick, .opSmallInt 6, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x2f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x30]), .opPick, .opSmallInt 3, .opPick]
private def v2Fn104_m2b16 : List UInt8 := [0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79]
private def m2Fn102_m2b16 : List UInt8 := [0x01, 0x2a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x2b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x2c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x2d, 0x79, 0x56, 0x79, 0x95, 0x93, 0x01, 0x2e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x2f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x30, 0x79, 0x53, 0x79]
private def v2Fn104_m2c17 : Array Opcode := #[.opMul, .opAdd, .opSmallInt 6, .opInvoke, .opOver, .opMul, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opAdd, .push (.direct 1) (ByteArray.mk #[0x12]), .opPick, .push (.direct 1) (ByteArray.mk #[0x11]), .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x13]), .opPick, .opSmallInt 16, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x14]), .opPick, .opSmallInt 15, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x15]), .opPick, .opSmallInt 14, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x16]), .opPick, .opSmallInt 13, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x17])]
private def v2Fn104_m2b17 : List UInt8 := [0x95, 0x93, 0x56, 0x8a, 0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17]
private def m2Fn102_m2b17 : List UInt8 := [0x95, 0x93, 0x01, 0x2a, 0x8a, 0x78, 0x95, 0x01, 0x11, 0x79, 0x93, 0x01, 0x12, 0x79, 0x01, 0x11, 0x79, 0x95, 0x93, 0x01, 0x13, 0x79, 0x60, 0x79, 0x95, 0x93, 0x01, 0x14, 0x79, 0x5f, 0x79, 0x95, 0x93, 0x01, 0x15, 0x79, 0x5e, 0x79, 0x95, 0x93, 0x01, 0x16, 0x79, 0x5d, 0x79, 0x95, 0x93, 0x01, 0x17]
private def v2Fn104_m2c18 : Array Opcode := #[.opPick, .opSmallInt 12, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x18]), .opPick, .opSmallInt 11, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x19]), .opPick, .opSmallInt 10, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1a]), .opPick, .opSmallInt 9, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1b]), .opPick, .opSmallInt 8, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1c]), .opPick, .opSmallInt 7, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1d]), .opPick, .opSmallInt 6, .opPick, .opMul]
private def v2Fn104_m2b18 : List UInt8 := [0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95]
private def m2Fn102_m2b18 : List UInt8 := [0x79, 0x5c, 0x79, 0x95, 0x93, 0x01, 0x18, 0x79, 0x5b, 0x79, 0x95, 0x93, 0x01, 0x19, 0x79, 0x5a, 0x79, 0x95, 0x93, 0x01, 0x1a, 0x79, 0x59, 0x79, 0x95, 0x93, 0x01, 0x1b, 0x79, 0x58, 0x79, 0x95, 0x93, 0x01, 0x1c, 0x79, 0x57, 0x79, 0x95, 0x93, 0x01, 0x1d, 0x79, 0x56, 0x79, 0x95]
private def v2Fn104_m2c19 : Array Opcode := #[.opAdd, .push (.direct 1) (ByteArray.mk #[0x1e]), .opPick, .opSmallInt 5, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x1f]), .opPick, .opSmallInt 4, .opPick, .opMul, .opAdd, .push (.direct 1) (ByteArray.mk #[0x20]), .opPick, .opSmallInt 3, .opPick, .opMul, .opAdd, .opSmallInt 4, .opInvoke, .opToAltStack, .opToAltStack, .opToAltStack, .opDup, .opDup, .opMul, .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]), .opMod, .opDup, .opDup, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .push (.direct 1) (ByteArray.mk #[0x59]), .opInvoke, .opToAltStack, .op2Drop, .op2Drop, .op2Drop, .op2Drop]
private def v2Fn104_m2b19 : List UInt8 := [0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x54, 0x8a, 0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x59, 0x8a, 0x01, 0x59, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d]
private def m2Fn102_m2b19 : List UInt8 := [0x93, 0x01, 0x1e, 0x79, 0x55, 0x79, 0x95, 0x93, 0x01, 0x1f, 0x79, 0x54, 0x79, 0x95, 0x93, 0x01, 0x20, 0x79, 0x53, 0x79, 0x95, 0x93, 0x56, 0x8a, 0x6b, 0x6b, 0x6b, 0x76, 0x76, 0x95, 0x09, 0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00, 0x97, 0x76, 0x76, 0x01, 0x66, 0x8a, 0x01, 0x66, 0x8a, 0x6b, 0x6d, 0x6d, 0x6d, 0x6d]
private def v2Fn104_m2c20 : Array Opcode := #[.op2Drop, .op2Drop, .op2Drop, .opFromAltStack, .opFromAltStack, .opFromAltStack, .opFromAltStack]
private def v2Fn104_m2b20 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
private def m2Fn102_m2b20 : List UInt8 := [0x6d, 0x6d, 0x6d, 0x6c, 0x6c, 0x6c, 0x6c]
private def v2Fn104_m2chk : Array Opcode := ((((v2Fn104_m2c0 ++ v2Fn104_m2c1) ++ (v2Fn104_m2c2 ++ (v2Fn104_m2c3 ++ v2Fn104_m2c4))) ++ ((v2Fn104_m2c5 ++ v2Fn104_m2c6) ++ (v2Fn104_m2c7 ++ (v2Fn104_m2c8 ++ v2Fn104_m2c9)))) ++ (((v2Fn104_m2c10 ++ v2Fn104_m2c11) ++ (v2Fn104_m2c12 ++ (v2Fn104_m2c13 ++ v2Fn104_m2c14))) ++ ((v2Fn104_m2c15 ++ (v2Fn104_m2c16 ++ v2Fn104_m2c17)) ++ (v2Fn104_m2c18 ++ (v2Fn104_m2c19 ++ v2Fn104_m2c20)))))
private def m2Fn102_m2chk : Array Opcode := ((((m2Fn_102__c0 ++ m2Fn_102__c1) ++ (m2Fn_102__c2 ++ (m2Fn_102__c3 ++ m2Fn_102__c4))) ++ ((m2Fn_102__c5 ++ m2Fn_102__c6) ++ (m2Fn_102__c7 ++ (m2Fn_102__c8 ++ m2Fn_102__c9)))) ++ (((m2Fn_102__c10 ++ m2Fn_102__c11) ++ (m2Fn_102__c12 ++ (m2Fn_102__c13 ++ m2Fn_102__c14))) ++ ((m2Fn_102__c15 ++ (m2Fn_102__c16 ++ m2Fn_102__c17)) ++ (m2Fn_102__c18 ++ (m2Fn_102__c19 ++ m2Fn_102__c20)))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem v2FnOps_104_eq_m2chk : v2FnOps_104 = v2Fn104_m2chk := by
  have hdec : decodeBytecode v2FnBody_104 = some v2Fn104_m2chk := by
    apply decode_of_chunks_eq v2FnBody_104 v2Fn104_m2chk [v2Fn104_m2b0, v2Fn104_m2b1, v2Fn104_m2b2, v2Fn104_m2b3, v2Fn104_m2b4, v2Fn104_m2b5, v2Fn104_m2b6, v2Fn104_m2b7, v2Fn104_m2b8, v2Fn104_m2b9, v2Fn104_m2b10, v2Fn104_m2b11, v2Fn104_m2b12, v2Fn104_m2b13, v2Fn104_m2b14, v2Fn104_m2b15, v2Fn104_m2b16, v2Fn104_m2b17, v2Fn104_m2b18, v2Fn104_m2b19, v2Fn104_m2b20] [v2Fn104_m2c0, v2Fn104_m2c1, v2Fn104_m2c2, v2Fn104_m2c3, v2Fn104_m2c4, v2Fn104_m2c5, v2Fn104_m2c6, v2Fn104_m2c7, v2Fn104_m2c8, v2Fn104_m2c9, v2Fn104_m2c10, v2Fn104_m2c11, v2Fn104_m2c12, v2Fn104_m2c13, v2Fn104_m2c14, v2Fn104_m2c15, v2Fn104_m2c16, v2Fn104_m2c17, v2Fn104_m2c18, v2Fn104_m2c19, v2Fn104_m2c20]
    · decide
    · simp only [v2Fn104_m2chk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_v2FnBody_104.symm.trans hdec)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem m2FnOps_102_eq_m2chk : m2FnOps_102 = m2Fn102_m2chk := by
  have hdec : decodeBytecode m2FnBody_102 = some m2Fn102_m2chk := by
    apply decode_of_chunks_eq m2FnBody_102 m2Fn102_m2chk [m2Fn102_m2b0, m2Fn102_m2b1, m2Fn102_m2b2, m2Fn102_m2b3, m2Fn102_m2b4, m2Fn102_m2b5, m2Fn102_m2b6, m2Fn102_m2b7, m2Fn102_m2b8, m2Fn102_m2b9, m2Fn102_m2b10, m2Fn102_m2b11, m2Fn102_m2b12, m2Fn102_m2b13, m2Fn102_m2b14, m2Fn102_m2b15, m2Fn102_m2b16, m2Fn102_m2b17, m2Fn102_m2b18, m2Fn102_m2b19, m2Fn102_m2b20] [m2Fn_102__c0, m2Fn_102__c1, m2Fn_102__c2, m2Fn_102__c3, m2Fn_102__c4, m2Fn_102__c5, m2Fn_102__c6, m2Fn_102__c7, m2Fn_102__c8, m2Fn_102__c9, m2Fn_102__c10, m2Fn_102__c11, m2Fn_102__c12, m2Fn_102__c13, m2Fn_102__c14, m2Fn_102__c15, m2Fn_102__c16, m2Fn_102__c17, m2Fn_102__c18, m2Fn_102__c19, m2Fn_102__c20]
    · decide
    · simp only [m2Fn102_m2chk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
    · refine ⟨rfl, fun i h1 h2 => ?_⟩
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by dsimp at h1; omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)
    · intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Option.some.inj (decode_m2FnBody_102.symm.trans hdec)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem m2Bisim_p102 : OpsRemapInv m2BisimIdMap v2FnOps_104 m2FnOps_102 := by
  rw [v2FnOps_104_eq_m2chk, m2FnOps_102_eq_m2chk]
  apply opsRemapInv_mono (m1 := [(ByteArray.mk #[0x41], ByteArray.mk #[0x4c]), (ByteArray.mk #[0x06], ByteArray.mk #[0x2a]), (ByteArray.mk #[0x04], ByteArray.mk #[0x06]), (ByteArray.mk #[0x59], ByteArray.mk #[0x66])]) (by decide)
  apply opsRemapInv_of_chunks _ v2Fn104_m2chk m2Fn102_m2chk [v2Fn104_m2c0, v2Fn104_m2c1, v2Fn104_m2c2, v2Fn104_m2c3, v2Fn104_m2c4, v2Fn104_m2c5, v2Fn104_m2c6, v2Fn104_m2c7, v2Fn104_m2c8, v2Fn104_m2c9, v2Fn104_m2c10, v2Fn104_m2c11, v2Fn104_m2c12, v2Fn104_m2c13, v2Fn104_m2c14, v2Fn104_m2c15, v2Fn104_m2c16, v2Fn104_m2c17, v2Fn104_m2c18, v2Fn104_m2c19, v2Fn104_m2c20] [m2Fn_102__c0, m2Fn_102__c1, m2Fn_102__c2, m2Fn_102__c3, m2Fn_102__c4, m2Fn_102__c5, m2Fn_102__c6, m2Fn_102__c7, m2Fn_102__c8, m2Fn_102__c9, m2Fn_102__c10, m2Fn_102__c11, m2Fn_102__c12, m2Fn_102__c13, m2Fn_102__c14, m2Fn_102__c15, m2Fn_102__c16, m2Fn_102__c17, m2Fn_102__c18, m2Fn_102__c19, m2Fn_102__c20]
  · simp only [v2Fn104_m2chk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · simp only [m2Fn102_m2chk, Array.toList_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  · rfl
  · intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro i h1 h2
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by dsimp at h1; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]; decide)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 1200000 in
private theorem m2BisimRel_remap : ∀ o1 o2, M2BisimRel o1 o2 → OpsRemapInv m2BisimIdMap o1 o2 := by
  intro o1 o2 h
  cases h with
  | p_15 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_74 (by decide)
  | p_16 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_75 (by decide)
  | p_40 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_89 (by decide)
  | p_58 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_7 (by decide)
  | p_61 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_27 (by decide)
  | p_63 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_23 (by decide)
  | p_66 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_49 (by decide)
  | p_71 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_39 (by decide)
  | p_74 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_28 (by decide)
  | p_76 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_2 (by decide)
  | p_77 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_5 (by decide)
  | p_78 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_29 (by decide)
  | p_80 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_5 (by decide)
  | p_81 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_2 (by decide)
  | p_84 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_44 (by decide)
  | p_85 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_30 (by decide)
  | p_87 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_99 (by decide)
  | p_89 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_10 (by decide)
  | p_90 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_9 (by decide)
  | p_91 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_14 (by decide)
  | p_92 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_8 (by decide)
  | p_93 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_75 (by decide)
  | p_94 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap fnOps_15 (by decide)
  | p_96 => exact opsRemapInv_of_safe_noInvoke m2BisimIdMap v2FnOps_4 (by decide)
  | p_46 => exact checkOpsRemapList_sound (by decide)
  | p_55 => exact checkOpsRemapList_sound (by decide)
  | p_73 => exact checkOpsRemapList_sound (by decide)
  | p_75 => exact checkOpsRemapList_sound (by decide)
  | p_82 => exact checkOpsRemapList_sound (by decide)
  | p_86 => exact checkOpsRemapList_sound (by decide)
  | p_101 => exact checkOpsRemapList_sound (by decide)
  | p_102 => exact m2Bisim_p102
  | p_104 => exact checkOpsRemapList_sound (by decide)
  | p_112 => exact checkOpsRemapList_sound (by decide)
  | p_117 => exact checkOpsRemapList_sound (by decide)

set_option maxRecDepth 80000 in
private theorem m2BisimMap_ok {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2Blake3Table fn) :
    ∀ id1 id2, (id1, id2) ∈ m2BisimIdMap →
      ∃ b1 b2 o1 o2,
        fnLookup whirD13v2_fnTable id1 = some b1 ∧ decodeBytecode b1 = some o1 ∧
        fnLookup fn id2 = some b2 ∧ decodeBytecode b2 = some o2 ∧
        M2BisimRel o1 o2 := by
  intro id1 id2 hmem
  simp only [m2BisimIdMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨v2FnBody_74, m2FnBody_15, v2FnOps_74, v2FnOps_74, rfl, decode_v2FnBody_74, m2FnLookup_of_hasTable htbl m2FnLookup_15, by rw [← m2FnOps_15_eq_v2]; exact decode_m2FnBody_15, .p_15⟩
  · exact ⟨v2FnBody_75, m2FnBody_16, v2FnOps_75, v2FnOps_75, rfl, decode_v2FnBody_75, m2FnLookup_of_hasTable htbl m2FnLookup_16, by rw [← m2FnOps_16_eq_v2]; exact decode_m2FnBody_16, .p_16⟩
  · exact ⟨v2FnBody_89, m2FnBody_40, v2FnOps_89, v2FnOps_89, rfl, decode_v2FnBody_89, m2FnLookup_of_hasTable htbl m2FnLookup_40, by rw [← m2FnOps_40_eq_v2]; exact decode_m2FnBody_40, .p_40⟩
  · exact ⟨v2FnBody_7, m2FnBody_58, v2FnOps_7, v2FnOps_7, rfl, decode_v2FnBody_7, m2FnLookup_of_hasTable htbl m2FnLookup_58, by rw [← m2FnOps_58_eq_v2]; exact decode_m2FnBody_58, .p_58⟩
  · exact ⟨v2FnBody_38, m2FnBody_61, fnOps_27, fnOps_27, rfl, decode_v2FnBody_38, m2FnLookup_of_hasTable htbl m2FnLookup_61, by rw [← m2FnOps_61_eq_v2]; exact decode_m2FnBody_61, .p_61⟩
  · exact ⟨v2FnBody_33, m2FnBody_63, fnOps_23, fnOps_23, rfl, decode_v2FnBody_33, m2FnLookup_of_hasTable htbl m2FnLookup_63, by rw [← m2FnOps_63_eq_v2]; exact decode_m2FnBody_63, .p_63⟩
  · exact ⟨v2FnBody_49, m2FnBody_66, v2FnOps_49, v2FnOps_49, rfl, decode_v2FnBody_49, m2FnLookup_of_hasTable htbl m2FnLookup_66, by rw [← m2FnOps_66_eq_v2]; exact decode_m2FnBody_66, .p_66⟩
  · exact ⟨v2FnBody_39, m2FnBody_71, v2FnOps_39, v2FnOps_39, rfl, decode_v2FnBody_39, m2FnLookup_of_hasTable htbl m2FnLookup_71, by rw [← m2FnOps_71_eq_v2]; exact decode_m2FnBody_71, .p_71⟩
  · exact ⟨v2FnBody_40, m2FnBody_74, fnOps_28, fnOps_28, rfl, decode_v2FnBody_40, m2FnLookup_of_hasTable htbl m2FnLookup_74, by rw [← m2FnOps_74_eq_v2]; exact decode_m2FnBody_74, .p_74⟩
  · exact ⟨v2FnBody_1, m2FnBody_76, fnOps_2, fnOps_2, rfl, decode_v2FnBody_1, m2FnLookup_of_hasTable htbl m2FnLookup_76, by rw [← m2FnOps_76_eq_v2]; exact decode_m2FnBody_76, .p_76⟩
  · exact ⟨v2FnBody_8, m2FnBody_77, fnOps_5, fnOps_5, rfl, decode_v2FnBody_8, m2FnLookup_of_hasTable htbl m2FnLookup_77, by rw [← m2FnOps_77_eq_v2]; exact decode_m2FnBody_77, .p_77⟩
  · exact ⟨v2FnBody_31, m2FnBody_78, fnOps_29, fnOps_29, rfl, decode_v2FnBody_31, m2FnLookup_of_hasTable htbl m2FnLookup_78, by rw [← m2FnOps_78_eq_v2]; exact decode_m2FnBody_78, .p_78⟩
  · exact ⟨v2FnBody_5, m2FnBody_80, v2FnOps_5, v2FnOps_5, rfl, decode_v2FnBody_5, m2FnLookup_of_hasTable htbl m2FnLookup_80, by rw [← m2FnOps_80_eq_v2]; exact decode_m2FnBody_80, .p_80⟩
  · exact ⟨v2FnBody_2, m2FnBody_81, v2FnOps_2, v2FnOps_2, rfl, decode_v2FnBody_2, m2FnLookup_of_hasTable htbl m2FnLookup_81, by rw [← m2FnOps_81_eq_v2]; exact decode_m2FnBody_81, .p_81⟩
  · exact ⟨v2FnBody_66, m2FnBody_84, fnOps_44, fnOps_44, rfl, decode_v2FnBody_66, m2FnLookup_of_hasTable htbl m2FnLookup_84, by rw [← m2FnOps_84_eq_v2]; exact decode_m2FnBody_84, .p_84⟩
  · exact ⟨v2FnBody_41, m2FnBody_85, fnOps_30, fnOps_30, rfl, decode_v2FnBody_41, m2FnLookup_of_hasTable htbl m2FnLookup_85, by rw [← m2FnOps_85_eq_v2]; exact decode_m2FnBody_85, .p_85⟩
  · exact ⟨v2FnBody_99, m2FnBody_87, v2FnOps_99, v2FnOps_99, rfl, decode_v2FnBody_99, m2FnLookup_of_hasTable htbl m2FnLookup_87, by rw [← m2FnOps_87_eq_v2]; exact decode_m2FnBody_87, .p_87⟩
  · exact ⟨v2FnBody_10, m2FnBody_89, v2FnOps_10, v2FnOps_10, rfl, decode_v2FnBody_10, m2FnLookup_of_hasTable htbl m2FnLookup_89, by rw [← m2FnOps_89_eq_v2]; exact decode_m2FnBody_89, .p_89⟩
  · exact ⟨v2FnBody_9, m2FnBody_90, v2FnOps_9, v2FnOps_9, rfl, decode_v2FnBody_9, m2FnLookup_of_hasTable htbl m2FnLookup_90, by rw [← m2FnOps_90_eq_v2]; exact decode_m2FnBody_90, .p_90⟩
  · exact ⟨v2FnBody_19, m2FnBody_91, fnOps_14, fnOps_14, rfl, decode_v2FnBody_19, m2FnLookup_of_hasTable htbl m2FnLookup_91, by rw [← m2FnOps_91_eq_v2]; exact decode_m2FnBody_91, .p_91⟩
  · exact ⟨v2FnBody_6, m2FnBody_92, fnOps_8, fnOps_8, rfl, decode_v2FnBody_6, m2FnLookup_of_hasTable htbl m2FnLookup_92, by rw [← m2FnOps_92_eq_v2]; exact decode_m2FnBody_92, .p_92⟩
  · exact ⟨v2FnBody_100, m2FnBody_93, fnOps_75, fnOps_75, rfl, decode_v2FnBody_100, m2FnLookup_of_hasTable htbl m2FnLookup_93, by rw [← m2FnOps_93_eq_v2]; exact decode_m2FnBody_93, .p_93⟩
  · exact ⟨v2FnBody_17, m2FnBody_94, fnOps_15, fnOps_15, rfl, decode_v2FnBody_17, m2FnLookup_of_hasTable htbl m2FnLookup_94, by rw [← m2FnOps_94_eq_v2]; exact decode_m2FnBody_94, .p_94⟩
  · exact ⟨v2FnBody_4, m2FnBody_96, v2FnOps_4, v2FnOps_4, rfl, decode_v2FnBody_4, m2FnLookup_of_hasTable htbl m2FnLookup_96, by rw [← m2FnOps_96_eq_v2]; exact decode_m2FnBody_96, .p_96⟩
  · exact ⟨v2FnBody_65, m2FnBody_46, v2FnOps_65, m2FnOps_46, rfl, decode_v2FnBody_65, m2FnLookup_of_hasTable htbl m2FnLookup_46, decode_m2FnBody_46, .p_46⟩
  · exact ⟨v2FnBody_29, m2FnBody_55, v2FnOps_29, m2FnOps_55, rfl, decode_v2FnBody_29, m2FnLookup_of_hasTable htbl m2FnLookup_55, decode_m2FnBody_55, .p_55⟩
  · exact ⟨v2FnBody_0, m2FnBody_73, fnOps_0, m2FnOps_73, rfl, decode_v2FnBody_0, m2FnLookup_of_hasTable htbl m2FnLookup_73, decode_m2FnBody_73, .p_73⟩
  · exact ⟨v2FnBody_30, m2FnBody_75, fnOps_22, m2FnOps_75, rfl, decode_v2FnBody_30, m2FnLookup_of_hasTable htbl m2FnLookup_75, decode_m2FnBody_75, .p_75⟩
  · exact ⟨v2FnBody_97, m2FnBody_82, v2FnOps_97, m2FnOps_82, rfl, decode_v2FnBody_97, m2FnLookup_of_hasTable htbl m2FnLookup_82, decode_m2FnBody_82, .p_82⟩
  · exact ⟨v2FnBody_92, m2FnBody_86, v2FnOps_92, m2FnOps_86, rfl, decode_v2FnBody_92, m2FnLookup_of_hasTable htbl m2FnLookup_86, decode_m2FnBody_86, .p_86⟩
  · exact ⟨v2FnBody_103, m2FnBody_101, v2FnOps_103, m2FnOps_101, rfl, decode_v2FnBody_103, m2FnLookup_of_hasTable htbl m2FnLookup_101, decode_m2FnBody_101, .p_101⟩
  · exact ⟨v2FnBody_104, m2FnBody_102, v2FnOps_104, m2FnOps_102, rfl, decode_v2FnBody_104, m2FnLookup_of_hasTable htbl m2FnLookup_102, decode_m2FnBody_102, .p_102⟩
  · exact ⟨v2FnBody_12, m2FnBody_104, v2FnOps_12, m2FnOps_104, rfl, decode_v2FnBody_12, m2FnLookup_of_hasTable htbl m2FnLookup_104, decode_m2FnBody_104, .p_104⟩
  · exact ⟨v2FnBody_13, m2FnBody_112, v2FnOps_13, m2FnOps_112, rfl, decode_v2FnBody_13, m2FnLookup_of_hasTable htbl m2FnLookup_112, decode_m2FnBody_112, .p_112⟩
  · exact ⟨v2FnBody_95, m2FnBody_117, v2FnOps_95, m2FnOps_117, rfl, decode_v2FnBody_95, m2FnLookup_of_hasTable htbl m2FnLookup_117, decode_m2FnBody_117, .p_117⟩

theorem transport_m2_bisim {v2Ops m2Ops : Array Opcode}
    (hRel : M2BisimRel v2Ops m2Ops)
    {tx : Tx} {idx : Nat} {cfg : VmConfig} {fn : List (ByteArray × ByteArray)}
    {sin altIn sout altOut : List ByteArray} {cost : Nat}
    (hcfg : OkCfg cfg) (htbl : HasWhirM2Blake3Table fn)
    (hV2 : ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := v2Ops, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := whirD13v2_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2Ops, ip := v2Ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := whirD13v2_fnTable, tx := tx, inputIndex := idx, cfg := cfg, error := none }) :
    ∀ cs ctrl, executionIsActive ctrl = true →
      RunsTo cost
        { ops := m2Ops, ip := 0, codeSep := cs, stack := sin, altStack := altIn,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2Ops, ip := m2Ops.size, codeSep := cs, stack := sout, altStack := altOut,
          controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro cs ctrl hact
  exact bisim_runsTo M2BisimRel m2BisimIdMap whirD13v2_fnTable fn m2BisimRel_remap
    (m2BisimMap_ok htbl) hRel tx idx cfg hcfg cs ctrl hact sin altIn sout altOut cost (hV2 cs _ rfl)

/-! ## Section 3: 12 Transported `OP_DEFINE` Theorems + Bidirectional `CHK_POW` `iff` -/

theorem cert_m2_fn46_MUL_MOD_P_5X :
    FnSpec m2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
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
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_46 hcfg htbl
    (cert_v2_fn65_MUL_MOD_P_5X tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn55_COL17_ACCUM_DUP3 :
    FnSpec m2FnOps_55 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 40 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (a : EF3) (x0 x1 x2 : Nat) (acc : Int) (rem : List ByteArray),
        FitsNum (Int.ofNat k) ∧ a.canonical ∧
        x0 < 128 * 256 ^ 16 ∧ x1 < 128 * 256 ^ 16 ∧ x2 < 128 * 256 ^ 16 ∧
        FitsNum acc ∧
        let b := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
        let prod := mulCol17Pk (colsk a) ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩
        FitsNum (prod + acc) ∧
        ∃ (r0 r1 r2 : ByteArray) (tail : List ByteArray),
          removeAt k (encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rem) =
            some (encodeScriptNum b, encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: r2 :: r1 :: r0 :: encodeScriptNum acc :: tail) ∧
          sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rem ∧
          sout = encodeScriptNum 3 :: r2 :: r1 :: r0 :: encodeScriptNum (prod + acc) :: r2 :: r1 :: r0 :: tail) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_55 hcfg htbl
    (cert_v2_fn29_COL17_ACCUM_DUP3 tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn73_MULE :
    FnSpec m2FnOps_73 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 46 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a b : EF3) (rest : List ByteArray),
        a.canonical ∧ b.canonical ∧
        sin = encodeScriptNum b.c2 :: encodeScriptNum b.c1 :: encodeScriptNum b.c0 ::
              encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a b).c2 :: encodeScriptNum (EF3.mul a b).c1 :: encodeScriptNum (EF3.mul a b).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_73 hcfg htbl
    (cert_v2_fn0_MULE tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn75_SQE :
    FnSpec m2FnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 39 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (rest : List ByteArray),
        a.canonical ∧
        sin = encodeScriptNum a.c2 :: encodeScriptNum a.c1 :: encodeScriptNum a.c0 :: rest ∧
        sout = encodeScriptNum (EF3.mul a a).c2 :: encodeScriptNum (EF3.mul a a).c1 :: encodeScriptNum (EF3.mul a a).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_75 hcfg htbl
    (cert_v2_fn30_SQE tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn82_MK_POW :
    FnSpec m2FnOps_82 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (step : Int) (rest : List ByteArray),
        1 ≤ n ∧ n ≤ 64 ∧ FpCanon step ∧
        cost = 5 + 245 * n ∧
        sin = encodeScriptNum (Int.ofNat n) :: encodeScriptNum step :: rest ∧
        sout = mkPowTablesSpec n step ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_82 hcfg htbl
    (cert_v2_fn97_MK_POW tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, halt, rfl, hbody⟩)

theorem cert_m2_fn86_CHK_POW :
    FnSpec m2FnOps_86 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 18 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (nonce state : ByteArray) (bound : Int) (rest : List ByteArray),
        state.size ≤ 64 ∧ nonce.size ≤ 64 ∧ FitsNum bound ∧
        chkPowValid state nonce bound ∧
        sin = encodeScriptNum bound :: nonce :: state :: rest ∧
        sout = chkPowNext state nonce :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_86 hcfg htbl
    (cert_v2_fn92_CHK_POW tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn101_PACK_FP :
    FnSpec m2FnOps_101 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 2847 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (fp : ByteArray) (rest : List ByteArray),
        fp.size = 3072 ∧
        sin = fp :: rest ∧
        sout = (packFpSpec fp).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_101 hcfg htbl
    (cert_v2_fn103_PACK_FP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn102_FINAL_EVAL :
    FnSpec m2FnOps_102 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 1119 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (coeffs : List EF3) (u : Int) (rest : List ByteArray),
        coeffs.length = 128 ∧
        (∀ c ∈ coeffs, c.canonical) ∧
        FpCanon u ∧
        let (e, u127) := WhirD13V2Spec.finalEvalSpec coeffs u
        let coeffStk := coeffs.reverse.map (fun c => encodeScriptNum (pack17 c))
        sin = encodeScriptNum u :: coeffStk ++ rest ∧
        sout = encodeScriptNum e.c2 :: encodeScriptNum e.c1 :: encodeScriptNum e.c0 ::
               encodeScriptNum u127 :: coeffStk ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_102 hcfg htbl
    (cert_v2_fn104_FINAL_EVAL tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn104_UNPF_FAST :
    FnSpec m2FnOps_104 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ cost = 22 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (bs : ByteArray) (rest : List ByteArray),
        bs.size = 24 ∧
        sin = bs :: rest ∧
        sout = encodeScriptNum (decodeEF3_24 bs).c2 ::
               encodeScriptNum (decodeEF3_24 bs).c1 ::
               encodeScriptNum (decodeEF3_24 bs).c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, htbl, hcost, halt, hfn, hbody⟩
  subst hfn
  exact transport_m2_bisim .p_104 hcfg htbl
    (cert_v2_fn12_UNPF_FAST tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, hcost, halt, rfl, hbody⟩)

theorem cert_m2_fn112_ACCUM_COL17_LOOP :
    FnSpec m2FnOps_112 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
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
  exact transport_m2_bisim .p_112 hcfg htbl
    (cert_v2_fn13_ACCUM_COL17_LOOP tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, halt, rfl, hbody⟩)

theorem cert_m2_fn117_SC_DEG2 :
    FnSpec m2FnOps_117 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2Blake3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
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
  exact transport_m2_bisim .p_117 hcfg htbl
    (cert_v2_fn95_SC_DEG2 tx idx cfg whirD13v2_fnTable sin alt cost sout altOut whirD13v2_fnTable ⟨hcfg, hasWhirD13V2Table_self, halt, rfl, hbody⟩)

/-- **Bidirectional `iff` certification of shipped `m2FnBody_86` (`CHK_POW`, 16 B):** -/
theorem cert_m2_fn86_CHK_POW_iff
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2Blake3Table fn)
    (nonce state : ByteArray) (hstSz : state.size ≤ 64) (hnoSz : nonce.size ≤ 64)
    (bound : Int) (hbdFit : FitsNum bound) (rest : List ByteArray) (fuel : Nat) (hfuel : fuel ≥ 18) :
    let h := chkPowNext state nonce
    let st0 : VmState := {
      ops := m2FnOps_86, ip := 0, codeSep := 0,
      stack := encodeScriptNum bound :: nonce :: state :: rest,
      altStack := [], controlStack := [], fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    let fin := runLoop fuel st0
    (fin.error = none ∧ fin.stack = h :: rest) ↔ chkPowValid state nonce bound := by
  intro h st0 fin
  have hhSz : h.size = 32 := sha256_size _
  have h1Sz : (state ++ ByteArray.mk #[0x03]).data.size ≤ 65 := by
    rw [ba_data_append, Array.size_append]; change state.size + 1 ≤ 65; omega
  have h2Sz : ((state ++ ByteArray.mk #[0x03]) ++ nonce).data.size ≤ 129 := by
    rw [ba_data_append, Array.size_append]; change (state ++ ByteArray.mk #[0x03]).data.size + nonce.size ≤ 129; omega
  have h4Sz : (h.extract 0 4).size = 4 := by rw [ba_size_extract h 0 4 (by decide), hhSz]; decide
  have hvalEq : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) = decodeScriptNum (h.extract 0 4 ++ ByteArray.mk #[0x00]) :=
    (decodeScriptNum_append_zeroByte (h.extract 0 4)).symm
  have hvalLt : decodeNatLE (h.extract 0 4).data.toList < 256 ^ 4 := by
    have := decodeNatLE_lt_256_pow (h.extract 0 4).data.toList
    have hl : (h.extract 0 4).data.toList.length = 4 := h4Sz
    rw [hl] at this; exact this
  have hvalFit : FitsNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) := fitsNum_small _ (by omega)
  have hact : executionIsActive ([] : List ControlEntry) = true := rfl
  have s0 := step1_rot st0 (encodeScriptNum bound) nonce state rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s1 := step1_smallInt { st0 with stack := state :: encodeScriptNum bound :: nonce :: rest, ip := 1 } 3 rfl hact (by dsimp [st0]; decide) rfl
  have h3bytes : encodeScriptNum (Int.ofNat 3) = ByteArray.mk #[0x03] :=
    encodeScriptNum_of_pos_bytes 3 [0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h3bytes] at s1
  have s2 := step1_cat { st0 with stack := ByteArray.mk #[0x03] :: state :: encodeScriptNum bound :: nonce :: rest, ip := 2 }
    state (ByteArray.mk #[0x03]) (encodeScriptNum bound :: nonce :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s3 := step1_rot { st0 with stack := (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: nonce :: rest, ip := 3 }
    (state ++ ByteArray.mk #[0x03]) (encodeScriptNum bound) nonce rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s4 := step1_cat { st0 with stack := nonce :: (state ++ ByteArray.mk #[0x03]) :: encodeScriptNum bound :: rest, ip := 4 }
    (state ++ ByteArray.mk #[0x03]) nonce (encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl rfl (by omega)
  have s5 := step1_sha256 { st0 with stack := ((state ++ ByteArray.mk #[0x03]) ++ nonce) :: encodeScriptNum bound :: rest, ip := 5 }
    ((state ++ ByteArray.mk #[0x03]) ++ nonce) (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s6 := step1_dup { st0 with stack := h :: encodeScriptNum bound :: rest, ip := 6 }
    h (encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s7 := step1_smallInt { st0 with stack := h :: h :: encodeScriptNum bound :: rest, ip := 7 } 4 rfl hact (by dsimp [st0]; decide) rfl
  have s8 := step1_split { st0 with stack := encodeScriptNum 4 :: h :: h :: encodeScriptNum bound :: rest, ip := 8 }
    4 h (h :: encodeScriptNum bound :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl (fitsNum_small 4 (by decide)) rfl (by rw [hhSz]; decide)
  have s9 := step1_drop { st0 with stack := h.extract 4 h.size :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 9 }
    _ (h.extract 0 4 :: h :: encodeScriptNum bound :: rest) rfl hact (by dsimp [st0]; decide) rfl rfl
  have s10 := step1_smallInt { st0 with stack := h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 10 } 8 rfl hact (by dsimp [st0]; decide) rfl
  have h8bytes : encodeScriptNum (Int.ofNat 8) = ByteArray.mk #[0x08] :=
    encodeScriptNum_of_pos_bytes 8 [0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h8bytes] at s10
  have s11 := invoke_spec_fn cert_m2_fn58_UNP_U64_RAW
    { st0 with stack := ByteArray.mk #[0x08] :: h.extract 0 4 :: h :: encodeScriptNum bound :: rest, ip := 11 }
    (ByteArray.mk #[0x08]) m2FnBody_58 (h.extract 0 4 :: h :: encodeScriptNum bound :: rest)
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest) [] fn 3
    rfl hact (by dsimp [st0]; decide) rfl rfl
    (m2FnLookup_of_hasTable htbl m2FnLookup_58) (by rw [← m2FnOps_58_eq_v2]; exact decode_m2FnBody_58)
    ⟨hcfg, rfl, rfl, rfl, h.extract 0 4, h :: encodeScriptNum bound :: rest, by omega, rfl, rfl⟩
  have s12 := step1_rot { st0 with stack := encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: encodeScriptNum bound :: rest, ip := 12 }
    (encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList))) h (encodeScriptNum bound) rest rfl hact (by dsimp [st0]; decide) rfl rfl
  have s13 := step1_lt { st0 with stack := encodeScriptNum bound :: encodeScriptNum (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) :: h :: rest, ip := 13 }
    (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList)) bound (h :: rest) rfl hcfg hact (by dsimp [st0]; decide) rfl hvalFit hbdFit rfl
  have hPre : RunsTo 17 st0
      { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } :=
    runsTo_trans
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s0 s1) s2) s3) s4) s5) s6)
      (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans s7 s8) s9) s10) s11) s12) s13)
  have hfin14 : fin = runLoop (fuel - 17)
      { st0 with stack := encodeBool (decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound)) :: h :: rest, ip := 14 } := by
    have hp := hPre (fuel - 17)
    rw [show 17 + (fuel - 17) = fuel by omega] at hp; exact hp
  constructor
  · intro ⟨hok, _⟩
    rw [hfin14] at hok
    by_cases hlt : Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound
    · unfold chkPowValid; rw [← hvalEq]; exact hlt
    · have hbf : decide (Int.ofNat (decodeNatLE (h.extract 0 4).data.toList) < bound) = false := decide_eq_false hlt
      rw [hbf] at hok
      obtain ⟨f', _, hstep⟩ := runLoop_step_of_ok hok rfl (by decide : 14 < m2FnOps_86.size)
      rw [hstep] at hok
      have hfail : stepOne { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .opVerify =
          fail { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .failedVerify := by
        unfold stepOne stepActive
        have htb : toBool (encodeBool false) = false := rfl
        simp [st0, hact, htb]
      change (runLoop f' (stepOne _ .opVerify)).error = none at hok
      have hre : runLoop f' (fail { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .failedVerify) =
          fail { st0 with stack := encodeBool false :: h :: rest, ip := 14 } .failedVerify := by
        cases f' <;> simp [runLoop, fail]
      rw [hfail, hre] at hok
      simp [fail] at hok
  · intro hpow
    have hfull := cert_m2_fn86_CHK_POW tx idx cfg fn (encodeScriptNum bound :: nonce :: state :: rest) [] 18
      (h :: rest) [] fn
      ⟨hcfg, htbl, rfl, rfl, rfl, nonce, state, bound, rest, hstSz, hnoSz, hbdFit, hpow, rfl, rfl⟩
      0 [] rfl (fuel - 18)
    rw [show 18 + (fuel - 18) = fuel by omega] at hfull
    have hfinEq : fin = runLoop (fuel - 18) { st0 with stack := h :: rest, ip := 15 } := hfull
    rw [hfinEq, runLoop_halt_end _ _ rfl rfl (by dsimp [st0]; decide)]
    exact ⟨rfl, rfl⟩

end CashVM.WhirM2Blake3Cert
