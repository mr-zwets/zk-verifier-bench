import CashVM.WhirM2Blake3V2CertSumcheck

/-!
# CashVM.WhirM2Blake3V2CertBlob4

100% separate-specification CashVM certification of **all 3 / 3 functions in `blob4.hex`**
(`3,344 / 3,344 B`, final degree-255 univariate polynomial evaluation):

1. `cert_m2v2_b4Fn0_UNPACK_FP64` (`id = 0x24`, 325 ops, 1 loop of 4, exact cost `1255`):
   unpacks `1536 B` (`64 × 24 B`) into 64 `pack17`-encoded `EF3` elements on the stack.
2. `cert_m2v2_b4Fn1_UNPACK_FP256` (`id = 0x25`, 20 ops, exact cost `5036`):
   unpacks `6144 B` (`256 × 24 B`) into all 256 `pack17`-encoded `EF3` coefficients.
3. `cert_m2v2_b4Fn2_EVAL_FINAL_POLY_256` (`id = 0x26`, 1,771 ops, 32×8 BSGS, exact cost `1957`):
   evaluates `val = m2v2EvalFinalPoly256Spec coeffs.reverse u` and computes `u^255 mod P`,
   preserving the 256 packed coefficients on the stack.

**ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `SlExec`**, **ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: Blob4 Function Table Lookups & O(log n) Chunk Accessors -/

theorem m2v2B4FnLookup_of_hasBlob4Table {tbl : List (ByteArray × ByteArray)}
    (htbl : HasWhirM2V2Blob4Table tbl) {k v : ByteArray}
    (h : fnLookup whirM2V2_blob4_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  rw [List.append_assoc]
  exact fnLookup_append_some h

theorem m2v2FnLookup_of_hasBlob4Table {tbl : List (ByteArray × ByteArray)}
    (htbl : HasWhirM2V2Blob4Table tbl) {k v : ByteArray}
    (hne26 : (ByteArray.mk #[0x26] == k) = false)
    (hne25 : (ByteArray.mk #[0x25] == k) = false)
    (hne24 : (ByteArray.mk #[0x24] == k) = false)
    (hne82 : (ByteArray.mk #[0x82] == k) = false)
    (h : fnLookup whirM2V2_fnTable k = some v) :
    fnLookup tbl k = some v := by
  obtain ⟨tail, rfl⟩ := htbl
  change fnLookup ((ByteArray.mk #[0x26], m2v2B4FnBody_2) ::
                   (ByteArray.mk #[0x25], m2v2B4FnBody_1) ::
                   (ByteArray.mk #[0x24], m2v2B4FnBody_0) ::
                   (ByteArray.mk #[0x82], whirM2V2_blob4) :: (whirM2V2_fnTable ++ tail)) k = some v
  simp only [fnLookup, hne26, hne25, hne24, hne82]
  exact fnLookup_append_some h

/-- Kernel-decidable encoding witness for `Option Opcode` equality (since `Opcode` has no `DecidableEq`). -/
private def b4OptOpEnc : Option Opcode → Option (List UInt8)
  | none => none
  | some op => if CashVM.WhirD13Bytes.validOpEncoding op then some (encodeOpcode op).data.toList else none

private theorem b4_op_eq_of_encode {a b : Opcode}
    (ha : CashVM.WhirD13Bytes.validOpEncoding a = true) (hb : CashVM.WhirD13Bytes.validOpEncoding b = true)
    (h : (encodeOpcode a).data.toList = (encodeOpcode b).data.toList) : a = b := by
  have h1 : decodeBytecode (encodeOpcode a) = some #[a] :=
    CashVM.WhirD13Cert.decode_of_list_eq (encodeOpcode a) #[a] (by simp) (by simp [ha])
  have h2 : decodeBytecode (encodeOpcode b) = some #[b] :=
    CashVM.WhirD13Cert.decode_of_list_eq (encodeOpcode b) #[b] (by simp) (by simp [hb])
  have hba : encodeOpcode a = encodeOpcode b := by
    apply ba_ext; exact Array.toList_inj.mp h
  rw [hba] at h1
  have hArr : (#[a] : Array Opcode) = #[b] := Option.some.inj (h1.symm.trans h2)
  exact (List.cons.inj (congrArg Array.toList hArr)).1

private theorem b4_optOp_eq_of_enc {a b : Option Opcode}
    (h1 : (b4OptOpEnc a).isSome = true) (h2 : b4OptOpEnc a = b4OptOpEnc b) : a = b := by
  cases a with
  | none => simp [b4OptOpEnc] at h1
  | some oa =>
    cases b with
    | none =>
      dsimp only [b4OptOpEnc] at h1 h2
      split at h1 <;> simp_all
    | some ob =>
      dsimp only [b4OptOpEnc] at h1 h2
      split at h1
      · rename_i hva
        rw [ite_eq_left hva] at h2
        split at h2
        · rename_i hvb; exact congrArg some (b4_op_eq_of_encode hva hvb (Option.some.inj h2))
        · simp at h2
      · simp at h1

private def b4Fn0Get? (i : Nat) : Option Opcode :=
  match i / 40 with
  | 0 => m2v2B4Fn_0__c0[i % 40]?
  | 1 => m2v2B4Fn_0__c1[i % 40]?
  | 2 => m2v2B4Fn_0__c2[i % 40]?
  | 3 => m2v2B4Fn_0__c3[i % 40]?
  | 4 => m2v2B4Fn_0__c4[i % 40]?
  | 5 => m2v2B4Fn_0__c5[i % 40]?
  | 6 => m2v2B4Fn_0__c6[i % 40]?
  | 7 => m2v2B4Fn_0__c7[i % 40]?
  | 8 => m2v2B4Fn_0__c8[i % 40]?
  | _ => none

private theorem b4Fn0_get_eq (i : Nat) (hi : i < 325) :
    some (m2v2B4FnOps_0[i]'(by rw [m2v2B4FnOps_0_size]; omega)) = b4Fn0Get? i := by
  by_cases h_320 : i < 320
  · simp only [m2v2B4FnOps_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_t2_0]; omega)]
    by_cases h_160 : i < 160
    · simp only [m2v2B4Fn_0__t2_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_t1_0]; omega)]
      by_cases h_80 : i < 80
      · simp only [m2v2B4Fn_0__t1_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_t0_0]; omega)]
        by_cases h_40 : i < 40
        · simp only [m2v2B4Fn_0__t0_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_c0]; omega)]
          have hq : i / 40 = 0 := by omega
          have hr : i % 40 = i := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i < m2v2B4Fn_0__c0.size by rw [m2v2B4Fn_0__sz_c0]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_0__t0_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_c0]; omega)]; simp only [m2v2B4Fn_0__sz_c0]
          have hq : i / 40 = 1 := by omega
          have hr : i % 40 = i - 40 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 40 < m2v2B4Fn_0__c1.size by rw [m2v2B4Fn_0__sz_c1]; omega), Nat.sub_sub, Nat.sub_zero]
      · simp only [m2v2B4Fn_0__t1_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_t0_0]; omega)]; simp only [m2v2B4Fn_0__sz_t0_0]
        by_cases h_120 : i < 120
        · simp only [m2v2B4Fn_0__t0_1]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_c2]; omega)]
          have hq : i / 40 = 2 := by omega
          have hr : i % 40 = i - 80 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 80 < m2v2B4Fn_0__c2.size by rw [m2v2B4Fn_0__sz_c2]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_0__t0_1]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_c2]; omega)]; simp only [m2v2B4Fn_0__sz_c2]
          have hq : i / 40 = 3 := by omega
          have hr : i % 40 = i - 120 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 120 < m2v2B4Fn_0__c3.size by rw [m2v2B4Fn_0__sz_c3]; omega), Nat.sub_sub, Nat.sub_zero]
    · simp only [m2v2B4Fn_0__t2_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_t1_0]; omega)]; simp only [m2v2B4Fn_0__sz_t1_0]
      by_cases h_240 : i < 240
      · simp only [m2v2B4Fn_0__t1_1]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_t0_2]; omega)]
        by_cases h_200 : i < 200
        · simp only [m2v2B4Fn_0__t0_2]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_c4]; omega)]
          have hq : i / 40 = 4 := by omega
          have hr : i % 40 = i - 160 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 160 < m2v2B4Fn_0__c4.size by rw [m2v2B4Fn_0__sz_c4]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_0__t0_2]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_c4]; omega)]; simp only [m2v2B4Fn_0__sz_c4]
          have hq : i / 40 = 5 := by omega
          have hr : i % 40 = i - 200 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 200 < m2v2B4Fn_0__c5.size by rw [m2v2B4Fn_0__sz_c5]; omega), Nat.sub_sub, Nat.sub_zero]
      · simp only [m2v2B4Fn_0__t1_1]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_t0_2]; omega)]; simp only [m2v2B4Fn_0__sz_t0_2]
        by_cases h_280 : i < 280
        · simp only [m2v2B4Fn_0__t0_3]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_0__sz_c6]; omega)]
          have hq : i / 40 = 6 := by omega
          have hr : i % 40 = i - 240 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 240 < m2v2B4Fn_0__c6.size by rw [m2v2B4Fn_0__sz_c6]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_0__t0_3]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_c6]; omega)]; simp only [m2v2B4Fn_0__sz_c6]
          have hq : i / 40 = 7 := by omega
          have hr : i % 40 = i - 280 := by omega
          simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 280 < m2v2B4Fn_0__c7.size by rw [m2v2B4Fn_0__sz_c7]; omega), Nat.sub_sub, Nat.sub_zero]
  · simp only [m2v2B4FnOps_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_0__sz_t2_0]; omega)]; simp only [m2v2B4Fn_0__sz_t2_0]
    have hq : i / 40 = 8 := by omega
    have hr : i % 40 = i - 320 := by omega
    simp only [b4Fn0Get?, hq, hr, Array.getElem?_eq_getElem (show i - 320 < m2v2B4Fn_0__c8.size by rw [m2v2B4Fn_0__sz_c8]; omega), Nat.sub_sub, Nat.sub_zero]

private theorem b4Fn0_op_of_get {i : Nat} {op : Opcode} (hi : i < 325) (h : b4Fn0Get? i = some op) :
    m2v2B4FnOps_0[i]'(by rw [m2v2B4FnOps_0_size]; omega) = op :=
  Option.some.inj (by rw [b4Fn0_get_eq i hi, h])

private def b4Fn2Get? (i : Nat) : Option Opcode :=
  match i / 40 with
  | 0 => m2v2B4Fn_2__c0[i % 40]?
  | 1 => m2v2B4Fn_2__c1[i % 40]?
  | 2 => m2v2B4Fn_2__c2[i % 40]?
  | 3 => m2v2B4Fn_2__c3[i % 40]?
  | 4 => m2v2B4Fn_2__c4[i % 40]?
  | 5 => m2v2B4Fn_2__c5[i % 40]?
  | 6 => m2v2B4Fn_2__c6[i % 40]?
  | 7 => m2v2B4Fn_2__c7[i % 40]?
  | 8 => m2v2B4Fn_2__c8[i % 40]?
  | 9 => m2v2B4Fn_2__c9[i % 40]?
  | 10 => m2v2B4Fn_2__c10[i % 40]?
  | 11 => m2v2B4Fn_2__c11[i % 40]?
  | 12 => m2v2B4Fn_2__c12[i % 40]?
  | 13 => m2v2B4Fn_2__c13[i % 40]?
  | 14 => m2v2B4Fn_2__c14[i % 40]?
  | 15 => m2v2B4Fn_2__c15[i % 40]?
  | 16 => m2v2B4Fn_2__c16[i % 40]?
  | 17 => m2v2B4Fn_2__c17[i % 40]?
  | 18 => m2v2B4Fn_2__c18[i % 40]?
  | 19 => m2v2B4Fn_2__c19[i % 40]?
  | 20 => m2v2B4Fn_2__c20[i % 40]?
  | 21 => m2v2B4Fn_2__c21[i % 40]?
  | 22 => m2v2B4Fn_2__c22[i % 40]?
  | 23 => m2v2B4Fn_2__c23[i % 40]?
  | 24 => m2v2B4Fn_2__c24[i % 40]?
  | 25 => m2v2B4Fn_2__c25[i % 40]?
  | 26 => m2v2B4Fn_2__c26[i % 40]?
  | 27 => m2v2B4Fn_2__c27[i % 40]?
  | 28 => m2v2B4Fn_2__c28[i % 40]?
  | 29 => m2v2B4Fn_2__c29[i % 40]?
  | 30 => m2v2B4Fn_2__c30[i % 40]?
  | 31 => m2v2B4Fn_2__c31[i % 40]?
  | 32 => m2v2B4Fn_2__c32[i % 40]?
  | 33 => m2v2B4Fn_2__c33[i % 40]?
  | 34 => m2v2B4Fn_2__c34[i % 40]?
  | 35 => m2v2B4Fn_2__c35[i % 40]?
  | 36 => m2v2B4Fn_2__c36[i % 40]?
  | 37 => m2v2B4Fn_2__c37[i % 40]?
  | 38 => m2v2B4Fn_2__c38[i % 40]?
  | 39 => m2v2B4Fn_2__c39[i % 40]?
  | 40 => m2v2B4Fn_2__c40[i % 40]?
  | 41 => m2v2B4Fn_2__c41[i % 40]?
  | 42 => m2v2B4Fn_2__c42[i % 40]?
  | 43 => m2v2B4Fn_2__c43[i % 40]?
  | 44 => m2v2B4Fn_2__c44[i % 40]?
  | _ => none

private theorem b4Fn2_get_eq (i : Nat) (hi : i < 1771) :
    some (m2v2B4FnOps_2[i]'(by rw [m2v2B4FnOps_2_size]; omega)) = b4Fn2Get? i := by
  by_cases h_1280 : i < 1280
  · simp only [m2v2B4FnOps_2]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t4_0]; omega)]
    by_cases h_640 : i < 640
    · simp only [m2v2B4Fn_2__t4_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t3_0]; omega)]
      by_cases h_320 : i < 320
      · simp only [m2v2B4Fn_2__t3_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t2_0]; omega)]
        by_cases h_160 : i < 160
        · simp only [m2v2B4Fn_2__t2_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t1_0]; omega)]
          by_cases h_80 : i < 80
          · simp only [m2v2B4Fn_2__t1_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_0]; omega)]
            by_cases h_40 : i < 40
            · simp only [m2v2B4Fn_2__t0_0]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c0]; omega)]
              have hq : i / 40 = 0 := by omega
              have hr : i % 40 = i := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i < m2v2B4Fn_2__c0.size by rw [m2v2B4Fn_2__sz_c0]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c0]; omega)]; simp only [m2v2B4Fn_2__sz_c0]
              have hq : i / 40 = 1 := by omega
              have hr : i % 40 = i - 40 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 40 < m2v2B4Fn_2__c1.size by rw [m2v2B4Fn_2__sz_c1]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_0]; omega)]; simp only [m2v2B4Fn_2__sz_t0_0]
            by_cases h_120 : i < 120
            · simp only [m2v2B4Fn_2__t0_1]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c2]; omega)]
              have hq : i / 40 = 2 := by omega
              have hr : i % 40 = i - 80 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 80 < m2v2B4Fn_2__c2.size by rw [m2v2B4Fn_2__sz_c2]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_1]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c2]; omega)]; simp only [m2v2B4Fn_2__sz_c2]
              have hq : i / 40 = 3 := by omega
              have hr : i % 40 = i - 120 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 120 < m2v2B4Fn_2__c3.size by rw [m2v2B4Fn_2__sz_c3]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t2_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t1_0]; omega)]; simp only [m2v2B4Fn_2__sz_t1_0]
          by_cases h_240 : i < 240
          · simp only [m2v2B4Fn_2__t1_1]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_2]; omega)]
            by_cases h_200 : i < 200
            · simp only [m2v2B4Fn_2__t0_2]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c4]; omega)]
              have hq : i / 40 = 4 := by omega
              have hr : i % 40 = i - 160 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 160 < m2v2B4Fn_2__c4.size by rw [m2v2B4Fn_2__sz_c4]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_2]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c4]; omega)]; simp only [m2v2B4Fn_2__sz_c4]
              have hq : i / 40 = 5 := by omega
              have hr : i % 40 = i - 200 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 200 < m2v2B4Fn_2__c5.size by rw [m2v2B4Fn_2__sz_c5]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_1]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_2]; omega)]; simp only [m2v2B4Fn_2__sz_t0_2]
            by_cases h_280 : i < 280
            · simp only [m2v2B4Fn_2__t0_3]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c6]; omega)]
              have hq : i / 40 = 6 := by omega
              have hr : i % 40 = i - 240 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 240 < m2v2B4Fn_2__c6.size by rw [m2v2B4Fn_2__sz_c6]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_3]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c6]; omega)]; simp only [m2v2B4Fn_2__sz_c6]
              have hq : i / 40 = 7 := by omega
              have hr : i % 40 = i - 280 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 280 < m2v2B4Fn_2__c7.size by rw [m2v2B4Fn_2__sz_c7]; omega), Nat.sub_sub, Nat.sub_zero]
      · simp only [m2v2B4Fn_2__t3_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t2_0]; omega)]; simp only [m2v2B4Fn_2__sz_t2_0]
        by_cases h_480 : i < 480
        · simp only [m2v2B4Fn_2__t2_1]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t1_2]; omega)]
          by_cases h_400 : i < 400
          · simp only [m2v2B4Fn_2__t1_2]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_4]; omega)]
            by_cases h_360 : i < 360
            · simp only [m2v2B4Fn_2__t0_4]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c8]; omega)]
              have hq : i / 40 = 8 := by omega
              have hr : i % 40 = i - 320 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 320 < m2v2B4Fn_2__c8.size by rw [m2v2B4Fn_2__sz_c8]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_4]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c8]; omega)]; simp only [m2v2B4Fn_2__sz_c8]
              have hq : i / 40 = 9 := by omega
              have hr : i % 40 = i - 360 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 360 < m2v2B4Fn_2__c9.size by rw [m2v2B4Fn_2__sz_c9]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_2]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_4]; omega)]; simp only [m2v2B4Fn_2__sz_t0_4]
            by_cases h_440 : i < 440
            · simp only [m2v2B4Fn_2__t0_5]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c10]; omega)]
              have hq : i / 40 = 10 := by omega
              have hr : i % 40 = i - 400 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 400 < m2v2B4Fn_2__c10.size by rw [m2v2B4Fn_2__sz_c10]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_5]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c10]; omega)]; simp only [m2v2B4Fn_2__sz_c10]
              have hq : i / 40 = 11 := by omega
              have hr : i % 40 = i - 440 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 440 < m2v2B4Fn_2__c11.size by rw [m2v2B4Fn_2__sz_c11]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t2_1]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t1_2]; omega)]; simp only [m2v2B4Fn_2__sz_t1_2]
          by_cases h_560 : i < 560
          · simp only [m2v2B4Fn_2__t1_3]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_6]; omega)]
            by_cases h_520 : i < 520
            · simp only [m2v2B4Fn_2__t0_6]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c12]; omega)]
              have hq : i / 40 = 12 := by omega
              have hr : i % 40 = i - 480 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 480 < m2v2B4Fn_2__c12.size by rw [m2v2B4Fn_2__sz_c12]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_6]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c12]; omega)]; simp only [m2v2B4Fn_2__sz_c12]
              have hq : i / 40 = 13 := by omega
              have hr : i % 40 = i - 520 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 520 < m2v2B4Fn_2__c13.size by rw [m2v2B4Fn_2__sz_c13]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_3]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_6]; omega)]; simp only [m2v2B4Fn_2__sz_t0_6]
            by_cases h_600 : i < 600
            · simp only [m2v2B4Fn_2__t0_7]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c14]; omega)]
              have hq : i / 40 = 14 := by omega
              have hr : i % 40 = i - 560 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 560 < m2v2B4Fn_2__c14.size by rw [m2v2B4Fn_2__sz_c14]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_7]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c14]; omega)]; simp only [m2v2B4Fn_2__sz_c14]
              have hq : i / 40 = 15 := by omega
              have hr : i % 40 = i - 600 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 600 < m2v2B4Fn_2__c15.size by rw [m2v2B4Fn_2__sz_c15]; omega), Nat.sub_sub, Nat.sub_zero]
    · simp only [m2v2B4Fn_2__t4_0]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t3_0]; omega)]; simp only [m2v2B4Fn_2__sz_t3_0]
      by_cases h_960 : i < 960
      · simp only [m2v2B4Fn_2__t3_1]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t2_2]; omega)]
        by_cases h_800 : i < 800
        · simp only [m2v2B4Fn_2__t2_2]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t1_4]; omega)]
          by_cases h_720 : i < 720
          · simp only [m2v2B4Fn_2__t1_4]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_8]; omega)]
            by_cases h_680 : i < 680
            · simp only [m2v2B4Fn_2__t0_8]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c16]; omega)]
              have hq : i / 40 = 16 := by omega
              have hr : i % 40 = i - 640 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 640 < m2v2B4Fn_2__c16.size by rw [m2v2B4Fn_2__sz_c16]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_8]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c16]; omega)]; simp only [m2v2B4Fn_2__sz_c16]
              have hq : i / 40 = 17 := by omega
              have hr : i % 40 = i - 680 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 680 < m2v2B4Fn_2__c17.size by rw [m2v2B4Fn_2__sz_c17]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_4]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_8]; omega)]; simp only [m2v2B4Fn_2__sz_t0_8]
            by_cases h_760 : i < 760
            · simp only [m2v2B4Fn_2__t0_9]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c18]; omega)]
              have hq : i / 40 = 18 := by omega
              have hr : i % 40 = i - 720 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 720 < m2v2B4Fn_2__c18.size by rw [m2v2B4Fn_2__sz_c18]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_9]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c18]; omega)]; simp only [m2v2B4Fn_2__sz_c18]
              have hq : i / 40 = 19 := by omega
              have hr : i % 40 = i - 760 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 760 < m2v2B4Fn_2__c19.size by rw [m2v2B4Fn_2__sz_c19]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t2_2]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t1_4]; omega)]; simp only [m2v2B4Fn_2__sz_t1_4]
          by_cases h_880 : i < 880
          · simp only [m2v2B4Fn_2__t1_5]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_10]; omega)]
            by_cases h_840 : i < 840
            · simp only [m2v2B4Fn_2__t0_10]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c20]; omega)]
              have hq : i / 40 = 20 := by omega
              have hr : i % 40 = i - 800 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 800 < m2v2B4Fn_2__c20.size by rw [m2v2B4Fn_2__sz_c20]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_10]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c20]; omega)]; simp only [m2v2B4Fn_2__sz_c20]
              have hq : i / 40 = 21 := by omega
              have hr : i % 40 = i - 840 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 840 < m2v2B4Fn_2__c21.size by rw [m2v2B4Fn_2__sz_c21]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_5]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_10]; omega)]; simp only [m2v2B4Fn_2__sz_t0_10]
            by_cases h_920 : i < 920
            · simp only [m2v2B4Fn_2__t0_11]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c22]; omega)]
              have hq : i / 40 = 22 := by omega
              have hr : i % 40 = i - 880 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 880 < m2v2B4Fn_2__c22.size by rw [m2v2B4Fn_2__sz_c22]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_11]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c22]; omega)]; simp only [m2v2B4Fn_2__sz_c22]
              have hq : i / 40 = 23 := by omega
              have hr : i % 40 = i - 920 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 920 < m2v2B4Fn_2__c23.size by rw [m2v2B4Fn_2__sz_c23]; omega), Nat.sub_sub, Nat.sub_zero]
      · simp only [m2v2B4Fn_2__t3_1]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t2_2]; omega)]; simp only [m2v2B4Fn_2__sz_t2_2]
        by_cases h_1120 : i < 1120
        · simp only [m2v2B4Fn_2__t2_3]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t1_6]; omega)]
          by_cases h_1040 : i < 1040
          · simp only [m2v2B4Fn_2__t1_6]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_12]; omega)]
            by_cases h_1000 : i < 1000
            · simp only [m2v2B4Fn_2__t0_12]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c24]; omega)]
              have hq : i / 40 = 24 := by omega
              have hr : i % 40 = i - 960 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 960 < m2v2B4Fn_2__c24.size by rw [m2v2B4Fn_2__sz_c24]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_12]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c24]; omega)]; simp only [m2v2B4Fn_2__sz_c24]
              have hq : i / 40 = 25 := by omega
              have hr : i % 40 = i - 1000 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1000 < m2v2B4Fn_2__c25.size by rw [m2v2B4Fn_2__sz_c25]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_6]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_12]; omega)]; simp only [m2v2B4Fn_2__sz_t0_12]
            by_cases h_1080 : i < 1080
            · simp only [m2v2B4Fn_2__t0_13]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c26]; omega)]
              have hq : i / 40 = 26 := by omega
              have hr : i % 40 = i - 1040 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1040 < m2v2B4Fn_2__c26.size by rw [m2v2B4Fn_2__sz_c26]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_13]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c26]; omega)]; simp only [m2v2B4Fn_2__sz_c26]
              have hq : i / 40 = 27 := by omega
              have hr : i % 40 = i - 1080 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1080 < m2v2B4Fn_2__c27.size by rw [m2v2B4Fn_2__sz_c27]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t2_3]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t1_6]; omega)]; simp only [m2v2B4Fn_2__sz_t1_6]
          by_cases h_1200 : i < 1200
          · simp only [m2v2B4Fn_2__t1_7]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_14]; omega)]
            by_cases h_1160 : i < 1160
            · simp only [m2v2B4Fn_2__t0_14]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c28]; omega)]
              have hq : i / 40 = 28 := by omega
              have hr : i % 40 = i - 1120 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1120 < m2v2B4Fn_2__c28.size by rw [m2v2B4Fn_2__sz_c28]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_14]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c28]; omega)]; simp only [m2v2B4Fn_2__sz_c28]
              have hq : i / 40 = 29 := by omega
              have hr : i % 40 = i - 1160 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1160 < m2v2B4Fn_2__c29.size by rw [m2v2B4Fn_2__sz_c29]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t1_7]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_14]; omega)]; simp only [m2v2B4Fn_2__sz_t0_14]
            by_cases h_1240 : i < 1240
            · simp only [m2v2B4Fn_2__t0_15]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c30]; omega)]
              have hq : i / 40 = 30 := by omega
              have hr : i % 40 = i - 1200 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1200 < m2v2B4Fn_2__c30.size by rw [m2v2B4Fn_2__sz_c30]; omega), Nat.sub_sub, Nat.sub_zero]
            · simp only [m2v2B4Fn_2__t0_15]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c30]; omega)]; simp only [m2v2B4Fn_2__sz_c30]
              have hq : i / 40 = 31 := by omega
              have hr : i % 40 = i - 1240 := by omega
              simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1240 < m2v2B4Fn_2__c31.size by rw [m2v2B4Fn_2__sz_c31]; omega), Nat.sub_sub, Nat.sub_zero]
  · simp only [m2v2B4FnOps_2]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t4_0]; omega)]; simp only [m2v2B4Fn_2__sz_t4_0]
    by_cases h_1600 : i < 1600
    · simp only [m2v2B4Fn_2__t3_2]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t2_4]; omega)]
      by_cases h_1440 : i < 1440
      · simp only [m2v2B4Fn_2__t2_4]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t1_8]; omega)]
        by_cases h_1360 : i < 1360
        · simp only [m2v2B4Fn_2__t1_8]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_16]; omega)]
          by_cases h_1320 : i < 1320
          · simp only [m2v2B4Fn_2__t0_16]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c32]; omega)]
            have hq : i / 40 = 32 := by omega
            have hr : i % 40 = i - 1280 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1280 < m2v2B4Fn_2__c32.size by rw [m2v2B4Fn_2__sz_c32]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t0_16]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c32]; omega)]; simp only [m2v2B4Fn_2__sz_c32]
            have hq : i / 40 = 33 := by omega
            have hr : i % 40 = i - 1320 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1320 < m2v2B4Fn_2__c33.size by rw [m2v2B4Fn_2__sz_c33]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t1_8]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_16]; omega)]; simp only [m2v2B4Fn_2__sz_t0_16]
          by_cases h_1400 : i < 1400
          · simp only [m2v2B4Fn_2__t0_17]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c34]; omega)]
            have hq : i / 40 = 34 := by omega
            have hr : i % 40 = i - 1360 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1360 < m2v2B4Fn_2__c34.size by rw [m2v2B4Fn_2__sz_c34]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t0_17]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c34]; omega)]; simp only [m2v2B4Fn_2__sz_c34]
            have hq : i / 40 = 35 := by omega
            have hr : i % 40 = i - 1400 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1400 < m2v2B4Fn_2__c35.size by rw [m2v2B4Fn_2__sz_c35]; omega), Nat.sub_sub, Nat.sub_zero]
      · simp only [m2v2B4Fn_2__t2_4]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t1_8]; omega)]; simp only [m2v2B4Fn_2__sz_t1_8]
        by_cases h_1520 : i < 1520
        · simp only [m2v2B4Fn_2__t1_9]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_18]; omega)]
          by_cases h_1480 : i < 1480
          · simp only [m2v2B4Fn_2__t0_18]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c36]; omega)]
            have hq : i / 40 = 36 := by omega
            have hr : i % 40 = i - 1440 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1440 < m2v2B4Fn_2__c36.size by rw [m2v2B4Fn_2__sz_c36]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t0_18]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c36]; omega)]; simp only [m2v2B4Fn_2__sz_c36]
            have hq : i / 40 = 37 := by omega
            have hr : i % 40 = i - 1480 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1480 < m2v2B4Fn_2__c37.size by rw [m2v2B4Fn_2__sz_c37]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t1_9]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_18]; omega)]; simp only [m2v2B4Fn_2__sz_t0_18]
          by_cases h_1560 : i < 1560
          · simp only [m2v2B4Fn_2__t0_19]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c38]; omega)]
            have hq : i / 40 = 38 := by omega
            have hr : i % 40 = i - 1520 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1520 < m2v2B4Fn_2__c38.size by rw [m2v2B4Fn_2__sz_c38]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t0_19]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c38]; omega)]; simp only [m2v2B4Fn_2__sz_c38]
            have hq : i / 40 = 39 := by omega
            have hr : i % 40 = i - 1560 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1560 < m2v2B4Fn_2__c39.size by rw [m2v2B4Fn_2__sz_c39]; omega), Nat.sub_sub, Nat.sub_zero]
    · simp only [m2v2B4Fn_2__t3_2]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t2_4]; omega)]; simp only [m2v2B4Fn_2__sz_t2_4]
      by_cases h_1760 : i < 1760
      · simp only [m2v2B4Fn_2__t2_5]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t1_10]; omega)]
        by_cases h_1680 : i < 1680
        · simp only [m2v2B4Fn_2__t1_10]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_t0_20]; omega)]
          by_cases h_1640 : i < 1640
          · simp only [m2v2B4Fn_2__t0_20]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c40]; omega)]
            have hq : i / 40 = 40 := by omega
            have hr : i % 40 = i - 1600 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1600 < m2v2B4Fn_2__c40.size by rw [m2v2B4Fn_2__sz_c40]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t0_20]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c40]; omega)]; simp only [m2v2B4Fn_2__sz_c40]
            have hq : i / 40 = 41 := by omega
            have hr : i % 40 = i - 1640 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1640 < m2v2B4Fn_2__c41.size by rw [m2v2B4Fn_2__sz_c41]; omega), Nat.sub_sub, Nat.sub_zero]
        · simp only [m2v2B4Fn_2__t1_10]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t0_20]; omega)]; simp only [m2v2B4Fn_2__sz_t0_20]
          by_cases h_1720 : i < 1720
          · simp only [m2v2B4Fn_2__t0_21]; rw [Array.getElem_append_left (by rw [m2v2B4Fn_2__sz_c42]; omega)]
            have hq : i / 40 = 42 := by omega
            have hr : i % 40 = i - 1680 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1680 < m2v2B4Fn_2__c42.size by rw [m2v2B4Fn_2__sz_c42]; omega), Nat.sub_sub, Nat.sub_zero]
          · simp only [m2v2B4Fn_2__t0_21]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_c42]; omega)]; simp only [m2v2B4Fn_2__sz_c42]
            have hq : i / 40 = 43 := by omega
            have hr : i % 40 = i - 1720 := by omega
            simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1720 < m2v2B4Fn_2__c43.size by rw [m2v2B4Fn_2__sz_c43]; omega), Nat.sub_sub, Nat.sub_zero]
      · simp only [m2v2B4Fn_2__t2_5]; rw [Array.getElem_append_right (by rw [m2v2B4Fn_2__sz_t1_10]; omega)]; simp only [m2v2B4Fn_2__sz_t1_10]
        have hq : i / 40 = 44 := by omega
        have hr : i % 40 = i - 1760 := by omega
        simp only [b4Fn2Get?, hq, hr, Array.getElem?_eq_getElem (show i - 1760 < m2v2B4Fn_2__c44.size by rw [m2v2B4Fn_2__sz_c44]; omega), Nat.sub_sub, Nat.sub_zero]

private theorem b4Fn2_op_of_get {i : Nat} {op : Opcode} (hi : i < 1771) (h : b4Fn2Get? i = some op) :
    m2v2B4FnOps_2[i]'(by rw [m2v2B4FnOps_2_size]; omega) = op :=
  Option.some.inj (by rw [b4Fn2_get_eq i hi, h])


/-! ## Section 2: Byte-Level 24B → `pack17` Equivalence & `b4Fn0` (`UNPACK_FP64`) -/

private def b4Zero9 : ByteArray := ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 0, 0]
private def b4Zero1 : ByteArray := ByteArray.mk #[0]

private theorem b4_ba_size_append (a b : ByteArray) : (a ++ b).size = a.size + b.size := by
  change (a ++ b).data.size = a.data.size + b.data.size
  rw [ba_data_append, Array.size_append]

private theorem b4_ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ba_ext; simp only [ba_data_append, Array.append_assoc]

private theorem b4_decodeNatLE_append (xs ys : List UInt8) :
    decodeNatLE (xs ++ ys) = decodeNatLE xs + 256 ^ xs.length * decodeNatLE ys := by
  induction xs with
  | nil => simp [decodeNatLE]
  | cons x tl ih =>
    simp only [List.cons_append, decodeNatLE, List.length_cons, Nat.pow_succ, ih, Nat.mul_add]
    rw [Nat.mul_comm (256 ^ tl.length) 256, Nat.mul_assoc 256]; omega

private theorem b4_decodeNatLE_lt (xs : List UInt8) : decodeNatLE xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
    simp only [decodeNatLE, List.length_cons, Nat.pow_succ]
    have hx := UInt8.toNat_lt x
    omega

private theorem b4_pack24_bytes_eq (s0 s1 s2 : ByteArray)
    (h0 : s0.size = 8) (h1 : s1.size = 8) (h2 : s2.size = 8) :
    let full := s0 ++ (b4Zero9 ++ (s1 ++ (b4Zero9 ++ (s2 ++ b4Zero1))))
    full.size = 43 ∧
    decodeScriptNum full = pack17 ⟨decodeScriptNum (s0 ++ b4Zero1),
                                   decodeScriptNum (s1 ++ b4Zero1),
                                   decodeScriptNum (s2 ++ b4Zero1)⟩ ∧
    FitsNum (decodeScriptNum full) := by
  intro full
  have hsz : full.size = 43 := by
    dsimp only [full]; simp only [b4_ba_size_append, h0, h1, h2]; rfl
  have hfullEq : full = (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2) ++ zeroByte := by
    dsimp only [full, b4Zero1, zeroByte]; simp only [b4_ba_append_assoc]
  have hdecFull : decodeScriptNum full = Int.ofNat (decodeNatLE (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2).data.toList) := by
    rw [hfullEq]; exact decodeScriptNum_append_zero _
  have htoList : (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2).data.toList =
      s0.data.toList ++ b4Zero9.data.toList ++ s1.data.toList ++ b4Zero9.data.toList ++ s2.data.toList := by
    simp only [ba_data_append, Array.toList_append]
  have hl0 : s0.data.toList.length = 8 := h0
  have hl1 : s1.data.toList.length = 8 := h1
  have hl2 : s2.data.toList.length = 8 := h2
  have hlz : b4Zero9.data.toList.length = 9 := rfl
  have hdz : decodeNatLE b4Zero9.data.toList = 0 := rfl
  have hnat : decodeNatLE (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2).data.toList =
      decodeNatLE s0.data.toList +
      256 ^ 17 * decodeNatLE s1.data.toList +
      256 ^ 34 * decodeNatLE s2.data.toList := by
    rw [htoList]
    simp only [b4_decodeNatLE_append, List.length_append, hl0, hl1, hlz, hdz, Nat.mul_zero, Nat.add_zero]
  have hc0 : decodeScriptNum (s0 ++ b4Zero1) = Int.ofNat (decodeNatLE s0.data.toList) :=
    decodeScriptNum_append_zero s0
  have hc1 : decodeScriptNum (s1 ++ b4Zero1) = Int.ofNat (decodeNatLE s1.data.toList) :=
    decodeScriptNum_append_zero s1
  have hc2 : decodeScriptNum (s2 ++ b4Zero1) = Int.ofNat (decodeNatLE s2.data.toList) :=
    decodeScriptNum_append_zero s2
  have hval : decodeScriptNum full = pack17 ⟨decodeScriptNum (s0 ++ b4Zero1),
      decodeScriptNum (s1 ++ b4Zero1), decodeScriptNum (s2 ++ b4Zero1)⟩ := by
    rw [hdecFull, hnat, hc0, hc1, hc2]
    unfold pack17
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by unfold B136; decide
    have hB2 : B272 = Int.ofNat (256 ^ 34) := by unfold B272; decide
    rw [hB1, hB2]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.mul_comm]
  have hlt : decodeNatLE (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2).data.toList < 256 ^ 42 := by
    have h := b4_decodeNatLE_lt (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2).data.toList
    have hlen : (s0 ++ b4Zero9 ++ s1 ++ b4Zero9 ++ s2).data.toList.length = 42 := by
      rw [htoList]; simp only [List.length_append, hl0, hl1, hl2, hlz]
    rwa [hlen] at h
  have hfit : FitsNum (decodeScriptNum full) := by
    rw [hdecFull]
    exact fitsNum_of_natAbs_lt _ 42 (by decide) hlt
  exact ⟨hsz, hval, hfit⟩

private def b4Pack24Ops : Array Opcode := #[
  .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit,
  .push (.direct 1) b4Zero1, .opCat,
  .push (.direct 9) b4Zero9, .opSwap, .opCat, .opCat,
  .push (.direct 9) b4Zero9, .opSwap, .opCat, .opCat,
  .opBin2Num]

private def b4Pack96Ops : Array Opcode := #[
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
  .push (.direct 1) (ByteArray.mk #[0x18]), .opSplit,
  .opToAltStack, .opToAltStack, .opToAltStack]
  ++ b4Pack24Ops ++ #[.opFromAltStack]
  ++ b4Pack24Ops ++ #[.opFromAltStack]
  ++ b4Pack24Ops ++ #[.opFromAltStack]
  ++ b4Pack24Ops

private theorem b4Fn0_pack24_limbs (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ip : Nat) (hip : ip + 15 ≤ 325)
    (hOps : ∀ k (hk : k < 15), b4Fn0Get? (ip + k) = some (b4Pack24Ops[k]'(by simp [b4Pack24Ops]; omega)))
    (s0 s1 s2 : ByteArray) (rest alt : List ByteArray)
    (h0 : s0.size = 8) (h1 : s1.size = 8) (h2 : s2.size = 8) :
    RunsTo 11
      { ops := m2v2B4FnOps_0, ip := ip + 4, codeSep := cs, stack := s2 :: s1 :: s0 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 15, codeSep := cs,
        stack := encodeScriptNum (pack17 ⟨decodeScriptNum (s0 ++ b4Zero1),
                   decodeScriptNum (s1 ++ b4Zero1), decodeScriptNum (s2 ++ b4Zero1)⟩) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hop : ∀ k (hk : k < 15),
      m2v2B4FnOps_0[ip + k]'(by rw [m2v2B4FnOps_0_size]; omega) = b4Pack24Ops[k]'(by simp [b4Pack24Ops]; omega) :=
    fun k hk => b4Fn0_op_of_get (by omega) (hOps k hk)
  have ⟨hszFull, hvalFull, hfitFull⟩ := b4_pack24_bytes_eq s0 s1 s2 h0 h1 h2
  have hsz1 : (s2 ++ b4Zero1).data.size = 9 := by change (s2 ++ b4Zero1).size = 9; rw [b4_ba_size_append, h2]; rfl
  have hsz2 : (b4Zero9 ++ (s2 ++ b4Zero1)).data.size = 18 := by
    change (b4Zero9 ++ (s2 ++ b4Zero1)).size = 18; rw [b4_ba_size_append, b4_ba_size_append, h2]; rfl
  have hsz3 : (s1 ++ (b4Zero9 ++ (s2 ++ b4Zero1))).data.size = 26 := by
    change (s1 ++ (b4Zero9 ++ (s2 ++ b4Zero1))).size = 26; simp only [b4_ba_size_append, h1, h2]; rfl
  have hsz4 : (b4Zero9 ++ (s1 ++ (b4Zero9 ++ (s2 ++ b4Zero1)))).data.size = 35 := by
    change (b4Zero9 ++ (s1 ++ (b4Zero9 ++ (s2 ++ b4Zero1)))).size = 35; simp only [b4_ba_size_append, h1, h2]; rfl
  have hsz5 : (s0 ++ (b4Zero9 ++ (s1 ++ (b4Zero9 ++ (s2 ++ b4Zero1))))).data.size = 43 := hszFull
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) = 11)
  apply rt_push (.direct 1) b4Zero1 hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (hop 4 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 5 (by decide)) (by rw [hsz1]; decide)
  apply rt_push (.direct 9) b4Zero9 hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 6 (by decide)) (by decide) (by decide)
  apply rt_swap hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 7 (by decide))
  apply rt_cat hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 8 (by decide)) (by rw [hsz2]; decide)
  apply rt_cat hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 9 (by decide)) (by rw [hsz3]; decide)
  apply rt_push (.direct 9) b4Zero9 hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 10 (by decide)) (by decide) (by decide)
  apply rt_swap hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 11 (by decide))
  apply rt_cat hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 12 (by decide)) (by rw [hsz4]; decide)
  apply rt_cat hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 13 (by decide)) (by rw [hsz5]; decide)
  apply rt_bin2num hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 14 (by decide)) (by rw [hsz5]; decide) hfitFull
  rw [hvalFull, show ip + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ip + 15 by omega]
  exact runsTo_refl _

private theorem b4Fn0_pack24 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ip : Nat) (hip : ip + 15 ≤ 325)
    (hOps : ∀ k (hk : k < 15), b4Fn0Get? (ip + k) = some (b4Pack24Ops[k]'(by simp [b4Pack24Ops]; omega)))
    (bs : ByteArray) (rest alt : List ByteArray) (hbs : bs.size = 24) :
    RunsTo 15
      { ops := m2v2B4FnOps_0, ip := ip, codeSep := cs, stack := bs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 15, codeSep := cs,
        stack := encodeScriptNum (pack17 (decodeEF3_24 bs)) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hop : ∀ k (hk : k < 15),
      m2v2B4FnOps_0[ip + k]'(by rw [m2v2B4FnOps_0_size]; omega) = b4Pack24Ops[k]'(by simp [b4Pack24Ops]; omega) :=
    fun k hk => b4Fn0_op_of_get (by omega) (hOps k hk)
  have h8le24 : 8 ≤ bs.size := by omega
  have hrem1 : (bs.extract 8 bs.size).size = 16 := by rw [ba_size_extract _ 8 _ (by omega)]; omega
  have h8le16 : 8 ≤ (bs.extract 8 bs.size).size := by omega
  have hseg1 : (bs.extract 8 bs.size).extract 0 8 = bs.extract 8 16 := by
    have h := ba_extract_extract bs 8 bs.size 0 8 (by omega) (by omega); simpa using h
  have hseg2 : (bs.extract 8 bs.size).extract 8 (bs.extract 8 bs.size).size = bs.extract 16 24 := by
    rw [hrem1]; have h := ba_extract_extract bs 8 bs.size 8 8 (by omega) (by omega); simpa [hbs] using h
  have hsz0 : (bs.extract 0 8).size = 8 := by rw [ba_size_extract _ 0 8 (by omega)]; omega
  have hsz1 : (bs.extract 8 16).size = 8 := by rw [ba_size_extract _ 8 16 (by omega)]; omega
  have hsz2 : (bs.extract 16 24).size = 8 := by rw [ba_size_extract _ 16 24 (by omega)]; omega
  have hPre4 : RunsTo 4
      { ops := m2v2B4FnOps_0, ip := ip, codeSep := cs, stack := bs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 4, codeSep := cs,
        stack := bs.extract 16 24 :: bs.extract 8 16 :: bs.extract 0 8 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+0))) = 4)
    apply rt_smallInt 8 hact (by rw [m2v2B4FnOps_0_size]; omega) (by exact hop 0 (by decide))
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by exact hop 1 (by decide)) (fitsNum_small 8 (by decide)) h8le24
    apply rt_smallInt 8 hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 2 (by decide))
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 3 (by decide)) (fitsNum_small 8 (by decide)) h8le16
    rw [hseg1, hseg2, show ip + 1 + 1 + 1 + 1 = ip + 4 by omega]
    exact runsTo_refl _
  have hTail := b4Fn0_pack24_limbs tx idx cfg hcfg fn cs ctrl hact ip hip hOps
    (bs.extract 0 8) (bs.extract 8 16) (bs.extract 16 24) rest alt hsz0 hsz1 hsz2
  have hEF3 : (⟨decodeScriptNum (bs.extract 0 8 ++ b4Zero1),
                decodeScriptNum (bs.extract 8 16 ++ b4Zero1),
                decodeScriptNum (bs.extract 16 24 ++ b4Zero1)⟩ : EF3) = decodeEF3_24 bs := by
    unfold decodeEF3_24 b4Zero1; rfl
  rw [hEF3] at hTail
  exact rt_cast_cost (by decide) (runsTo_trans hPre4 hTail)

private theorem b4_extract_split4 (buf : ByteArray) (s : Nat) (hsz : buf.size = 4 * s) :
    buf.extract 0 s = buf.extract 0 s ∧
    (buf.extract s buf.size).extract 0 s = buf.extract s (2 * s) ∧
    ((buf.extract s buf.size).extract s (buf.extract s buf.size).size).extract 0 s = buf.extract (2 * s) (3 * s) ∧
    ((buf.extract s buf.size).extract s (buf.extract s buf.size).size).extract s
      ((buf.extract s buf.size).extract s (buf.extract s buf.size).size).size = buf.extract (3 * s) (4 * s) := by
  have hr1 : (buf.extract s buf.size).size = 3 * s := by rw [ba_size_extract _ s _ (by omega)]; omega
  have hr2 : (buf.extract s buf.size).extract s (buf.extract s buf.size).size = buf.extract (2 * s) (4 * s) := by
    rw [hr1]; have h := ba_extract_extract buf s buf.size s (2 * s) (by omega) (by omega)
    rw [show s + 2 * s = 3 * s by omega, show s + s = 2 * s by omega,
        show 2 * s + 2 * s = 4 * s by omega] at h
    simpa [hsz] using h
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have h := ba_extract_extract buf s buf.size 0 s (by omega) (by omega)
    rw [Nat.zero_add, show s + 0 = s by omega, show s + s = 2 * s by omega] at h; exact h
  · rw [hr2]; have h := ba_extract_extract buf (2 * s) (4 * s) 0 s (by omega) (by omega)
    rw [Nat.zero_add, show 2 * s + 0 = 2 * s by omega, show 2 * s + s = 3 * s by omega] at h; exact h
  · rw [hr2]; have hsz2 : (buf.extract (2 * s) (4 * s)).size = 2 * s := by rw [ba_size_extract _ _ _ (by omega)]; omega
    rw [hsz2]; have h := ba_extract_extract buf (2 * s) (4 * s) s s (by omega) (by omega)
    rw [show s + s = 2 * s by omega, show 2 * s + s = 3 * s by omega, show 3 * s + s = 4 * s by omega] at h; exact h

private theorem b4Pack96_sub_eq :
    (∀ j : Fin 15, b4Pack96Ops[9 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega) =
      b4Pack24Ops[j.1]'(by simp [b4Pack24Ops])) ∧
    (∀ j : Fin 15, b4Pack96Ops[25 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega) =
      b4Pack24Ops[j.1]'(by simp [b4Pack24Ops])) ∧
    (∀ j : Fin 15, b4Pack96Ops[41 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega) =
      b4Pack24Ops[j.1]'(by simp [b4Pack24Ops])) ∧
    (∀ j : Fin 15, b4Pack96Ops[57 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega) =
      b4Pack24Ops[j.1]'(by simp [b4Pack24Ops])) := by
  have h9 : ∀ j : Fin 15,
      (b4OptOpEnc (some (b4Pack96Ops[9 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega)))).isSome = true ∧
      b4OptOpEnc (some (b4Pack96Ops[9 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega))) =
      b4OptOpEnc (some (b4Pack24Ops[j.1]'(by simp [b4Pack24Ops]))) := by decide
  have h25 : ∀ j : Fin 15,
      (b4OptOpEnc (some (b4Pack96Ops[25 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega)))).isSome = true ∧
      b4OptOpEnc (some (b4Pack96Ops[25 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega))) =
      b4OptOpEnc (some (b4Pack24Ops[j.1]'(by simp [b4Pack24Ops]))) := by decide
  have h41 : ∀ j : Fin 15,
      (b4OptOpEnc (some (b4Pack96Ops[41 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega)))).isSome = true ∧
      b4OptOpEnc (some (b4Pack96Ops[41 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega))) =
      b4OptOpEnc (some (b4Pack24Ops[j.1]'(by simp [b4Pack24Ops]))) := by decide
  have h57 : ∀ j : Fin 15,
      (b4OptOpEnc (some (b4Pack96Ops[57 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega)))).isSome = true ∧
      b4OptOpEnc (some (b4Pack96Ops[57 + j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega))) =
      b4OptOpEnc (some (b4Pack24Ops[j.1]'(by simp [b4Pack24Ops]))) := by decide
  exact ⟨fun j => Option.some.inj (b4_optOp_eq_of_enc (h9 j).1 (h9 j).2),
         fun j => Option.some.inj (b4_optOp_eq_of_enc (h25 j).1 (h25 j).2),
         fun j => Option.some.inj (b4_optOp_eq_of_enc (h41 j).1 (h41 j).2),
         fun j => Option.some.inj (b4_optOp_eq_of_enc (h57 j).1 (h57 j).2)⟩

private theorem b4Fn0_pack96 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (ip : Nat) (hip : ip + 72 ≤ 325)
    (hOps : ∀ k (hk : k < 72), b4Fn0Get? (ip + k) = some (b4Pack96Ops[k]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega)))
    (bs : ByteArray) (rest alt : List ByteArray) (hbs : bs.size = 96) :
    RunsTo 72
      { ops := m2v2B4FnOps_0, ip := ip, codeSep := cs, stack := bs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 72, codeSep := cs,
        stack := encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 72 96))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 48 72))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hop : ∀ k (hk : k < 72),
      m2v2B4FnOps_0[ip + k]'(by rw [m2v2B4FnOps_0_size]; omega) = b4Pack96Ops[k]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega) :=
    fun k hk => b4Fn0_op_of_get (by omega) (hOps k hk)
  have hsub : ∀ base : Nat, base = 9 ∨ base = 25 ∨ base = 41 ∨ base = 57 →
      ∀ k (hk : k < 15), b4Fn0Get? (ip + base + k) = some (b4Pack24Ops[k]'(by simp [b4Pack24Ops]; omega)) := by
    intro base hbase k hk
    have h1 := hOps (base + k) (by omega)
    rw [show ip + base + k = ip + (base + k) by omega, h1]
    congr 1
    rcases hbase with rfl | rfl | rfl | rfl
    · exact b4Pack96_sub_eq.1 ⟨k, hk⟩
    · exact b4Pack96_sub_eq.2.1 ⟨k, hk⟩
    · exact b4Pack96_sub_eq.2.2.1 ⟨k, hk⟩
    · exact b4Pack96_sub_eq.2.2.2 ⟨k, hk⟩
  have ⟨_, hs1, hs2, hs3⟩ := b4_extract_split4 bs 24 hbs
  have hr1 : (bs.extract 24 bs.size).size = 72 := by rw [ba_size_extract _ 24 _ (by omega)]; omega
  have hr2 : ((bs.extract 24 bs.size).extract 24 (bs.extract 24 bs.size).size).size = 48 := by
    rw [ba_size_extract _ 24 _ (by omega), hr1]; decide
  have hPre9 : RunsTo 9
      { ops := m2v2B4FnOps_0, ip := ip, codeSep := cs, stack := bs :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 9, codeSep := cs, stack := bs.extract 0 24 :: rest,
        altStack := bs.extract 24 48 :: bs.extract 48 72 :: bs.extract 72 96 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))) = 9)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by exact hop 0 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by exact hop 1 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 2 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 3 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 4 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 5 (by decide)) (fitsNum_small 24 (by decide)) (by omega)
    rw [hs1, hs2, hs3]
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 6 (by decide))
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 7 (by decide))
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (by simp only [Nat.add_assoc]; exact hop 8 (by decide))
    rw [show ip + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = ip + 9 by omega]
    exact runsTo_refl _
  have hP0 := b4Fn0_pack24 tx idx cfg hcfg fn cs ctrl hact (ip + 9) (by omega) (hsub 9 (Or.inl rfl))
    (bs.extract 0 24) rest (bs.extract 24 48 :: bs.extract 48 72 :: bs.extract 72 96 :: alt)
    (by rw [ba_size_extract _ 0 24 (by omega)]; omega)
  have hF0 : RunsTo 1
      { ops := m2v2B4FnOps_0, ip := ip + 24, codeSep := cs,
        stack := encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := bs.extract 24 48 :: bs.extract 48 72 :: bs.extract 72 96 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 25, codeSep := cs,
        stack := bs.extract 24 48 :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := bs.extract 48 72 :: bs.extract 72 96 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (hop 24 (by decide))
    rw [show ip + 24 + 1 = ip + 25 by omega]; exact runsTo_refl _
  have hP1 := b4Fn0_pack24 tx idx cfg hcfg fn cs ctrl hact (ip + 25) (by omega) (hsub 25 (Or.inr (Or.inl rfl)))
    (bs.extract 24 48) (encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest)
    (bs.extract 48 72 :: bs.extract 72 96 :: alt) (by rw [ba_size_extract _ 24 48 (by omega)]; omega)
  have hF1 : RunsTo 1
      { ops := m2v2B4FnOps_0, ip := ip + 40, codeSep := cs,
        stack := encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := bs.extract 48 72 :: bs.extract 72 96 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 41, codeSep := cs,
        stack := bs.extract 48 72 :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := bs.extract 72 96 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (hop 40 (by decide))
    rw [show ip + 40 + 1 = ip + 41 by omega]; exact runsTo_refl _
  have hP2 := b4Fn0_pack24 tx idx cfg hcfg fn cs ctrl hact (ip + 41) (by omega) (hsub 41 (Or.inr (Or.inr (Or.inl rfl))))
    (bs.extract 48 72) (encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
      encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest)
    (bs.extract 72 96 :: alt) (by rw [ba_size_extract _ 48 72 (by omega)]; omega)
  have hF2 : RunsTo 1
      { ops := m2v2B4FnOps_0, ip := ip + 56, codeSep := cs,
        stack := encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 48 72))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := bs.extract 72 96 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := ip + 57, codeSep := cs,
        stack := bs.extract 72 96 :: encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 48 72))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
                 encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest,
        altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (hop 56 (by decide))
    rw [show ip + 56 + 1 = ip + 57 by omega]; exact runsTo_refl _
  have hP3 := b4Fn0_pack24 tx idx cfg hcfg fn cs ctrl hact (ip + 57) (by omega) (hsub 57 (Or.inr (Or.inr (Or.inr rfl))))
    (bs.extract 72 96) (encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 48 72))) ::
      encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))) ::
      encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24))) :: rest)
    alt (by rw [ba_size_extract _ 72 96 (by omega)]; omega)
  rw [show ip + 9 + 15 = ip + 24 by omega] at hP0
  rw [show ip + 25 + 15 = ip + 40 by omega] at hP1
  rw [show ip + 41 + 15 = ip + 56 by omega] at hP2
  rw [show ip + 57 + 15 = ip + 72 by omega] at hP3
  exact rt_cast_cost (by decide)
    (runsTo_trans hPre9 (runsTo_trans hP0 (runsTo_trans hF0 (runsTo_trans hP1
      (runsTo_trans hF1 (runsTo_trans hP2 (runsTo_trans hF2 hP3)))))))

private theorem b4Fn0_pack96_match (base : Nat) (hbase : base = 26 ∨ base = 99 ∨ base = 172 ∨ base = 245) :
    ∀ k (hk : k < 72), b4Fn0Get? (base + k) = some (b4Pack96Ops[k]'(by simp [b4Pack96Ops, b4Pack24Ops]; omega)) := by
  intro k hk
  rcases hbase with rfl | rfl | rfl | rfl
  · have h : ∀ j : Fin 72, (b4OptOpEnc (b4Fn0Get? (26 + j.1))).isSome = true ∧
        b4OptOpEnc (b4Fn0Get? (26 + j.1)) = b4OptOpEnc (some (b4Pack96Ops[j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]))) := by decide
    exact b4_optOp_eq_of_enc (h ⟨k, hk⟩).1 (h ⟨k, hk⟩).2
  · have h : ∀ j : Fin 72, (b4OptOpEnc (b4Fn0Get? (99 + j.1))).isSome = true ∧
        b4OptOpEnc (b4Fn0Get? (99 + j.1)) = b4OptOpEnc (some (b4Pack96Ops[j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]))) := by decide
    exact b4_optOp_eq_of_enc (h ⟨k, hk⟩).1 (h ⟨k, hk⟩).2
  · have h : ∀ j : Fin 72, (b4OptOpEnc (b4Fn0Get? (172 + j.1))).isSome = true ∧
        b4OptOpEnc (b4Fn0Get? (172 + j.1)) = b4OptOpEnc (some (b4Pack96Ops[j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]))) := by decide
    exact b4_optOp_eq_of_enc (h ⟨k, hk⟩).1 (h ⟨k, hk⟩).2
  · have h : ∀ j : Fin 72, (b4OptOpEnc (b4Fn0Get? (245 + j.1))).isSome = true ∧
        b4OptOpEnc (b4Fn0Get? (245 + j.1)) = b4OptOpEnc (some (b4Pack96Ops[j.1]'(by simp [b4Pack96Ops, b4Pack24Ops]))) := by decide
    exact b4_optOp_eq_of_enc (h ⟨k, hk⟩).1 (h ⟨k, hk⟩).2

/-- Packed stack representation of `n` 24B `EF3` elements in `buf` starting at byte offset `off`,
    top-of-stack = last element (`off + 24*(n-1)`). -/
def b4PackedSlice (buf : ByteArray) (off n : Nat) : List ByteArray :=
  (m2v2DecodeEF3Slice buf off n).reverse.map (fun e => encodeScriptNum (pack17 e))

private theorem b4PackedSlice_append (buf : ByteArray) (off a b : Nat) :
    b4PackedSlice buf (off + 24 * a) b ++ b4PackedSlice buf off a = b4PackedSlice buf off (a + b) := by
  unfold b4PackedSlice m2v2DecodeEF3Slice
  rw [← List.map_append, ← List.reverse_append]
  apply congrArg (List.map (fun e => encodeScriptNum (pack17 e)))
  apply congrArg List.reverse
  rw [List.range_add, List.map_append, List.map_map]
  apply congrArg (List.map _ (List.range a) ++ ·)
  apply List.map_congr_left; intro i _
  simp only [Function.comp, Nat.mul_add, Nat.add_assoc]

private theorem b4PackedSlice_extract (buf : ByteArray) (off m : Nat) (_h1 : off + 24 * m ≤ buf.size) :
    b4PackedSlice (buf.extract off (off + 24 * m)) 0 m = b4PackedSlice buf off m := by
  unfold b4PackedSlice m2v2DecodeEF3Slice
  apply congrArg (List.map (fun e => encodeScriptNum (pack17 e)))
  apply congrArg List.reverse
  apply List.map_congr_left; intro i hi
  simp only [List.mem_range] at hi
  have h := ba_extract_extract buf off (off + 24 * m) (24 * i) 24 (by omega) (by omega)
  rw [show 24 * i + 24 = 24 * (i + 1) by omega,
      show off + 24 * i + 24 = off + 24 * (i + 1) by omega] at h
  rw [Nat.zero_add, Nat.zero_add, h]

private theorem b4PackedSlice_4 (bs : ByteArray) :
    [encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 72 96))),
     encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 48 72))),
     encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 24 48))),
     encodeScriptNum (pack17 (decodeEF3_24 (bs.extract 0 24)))] = b4PackedSlice bs 0 4 := by
  unfold b4PackedSlice m2v2DecodeEF3Slice
  rw [show List.range 4 = [0, 1, 2, 3] by decide]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
             List.nil_append, List.cons_append]

private theorem b4_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum (Int.ofNat 96) :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) rfl (by omega) rfl).symm

private theorem b4_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) rfl (by omega) rfl).symm

private theorem b4_enc_1536 : ByteArray.mk #[0x00, 0x06] = encodeScriptNum (Int.ofNat 1536) :=
  (encodeScriptNum_of_pos_bytes 1536 [0x00, 0x06] (ByteArray.mk #[0x00, 0x06]) (by decide) (by decide) (by simp [decodeNatLE]) (by omega) rfl).symm

private theorem b4_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] (ByteArray.mk #[0x00, 0x0c]) (by decide) (by decide) (by simp [decodeNatLE]) (by omega) rfl).symm

private theorem b4_encodeNotInt_nat (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

private theorem b4Fn0_iter (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (n : Nat) (hn1 : 1 ≤ n) (hn4 : n ≤ 4)
    (blk : ByteArray) (hblk : blk.size = 384) (rest altRest : List ByteArray) :
    RunsTo 309
      { ops := m2v2B4FnOps_0, ip := 13, codeSep := cs, stack := rest,
        altStack := encodeScriptNum (Int.ofNat n) :: blk :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 322, codeSep := cs,
        stack := encodeBool ((n - 1) == 0) :: (b4PackedSlice blk 0 16 ++ rest),
        altStack := encodeScriptNum (Int.ofNat (n - 1)) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 12 false :: ctrl) = true := by simp [executionIsActive, hact]
  have ⟨_, hs1, hs2, hs3⟩ := b4_extract_split4 blk 96 hblk
  have hr1 : (blk.extract 96 blk.size).size = 288 := by rw [ba_size_extract _ 96 _ (by omega)]; omega
  have hr2 : ((blk.extract 96 blk.size).extract 96 (blk.extract 96 blk.size).size).size = 192 := by
    rw [ba_size_extract _ 96 _ (by omega), hr1]; decide
  have hPre13 : RunsTo 13
      { ops := m2v2B4FnOps_0, ip := 13, codeSep := cs, stack := rest,
        altStack := encodeScriptNum (Int.ofNat n) :: blk :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 26, codeSep := cs, stack := blk.extract 0 96 :: rest,
        altStack := blk.extract 96 192 :: blk.extract 192 288 :: blk.extract 288 384 ::
                    encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) = 13)
    apply rt_fromAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_fromAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_swap hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (by decide) (by decide); rw [b4_enc_96]
    apply rt_split hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (fitsNum_small 96 (by decide)) (by omega)
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (by decide) (by decide); rw [b4_enc_96]
    apply rt_split hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (fitsNum_small 96 (by decide)) (by omega)
    apply rt_push (.direct 1) (ByteArray.mk #[0x60]) hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (by decide) (by decide); rw [b4_enc_96]
    apply rt_split hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (fitsNum_small 96 (by decide)) (by omega)
    rw [hs1, hs2, hs3]
    apply rt_toAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hQ0 := b4Fn0_pack96 tx idx cfg hcfg fn cs (.loop 12 false :: ctrl) hactL 26 (by omega)
    (b4Fn0_pack96_match 26 (Or.inl rfl)) (blk.extract 0 96) rest
    (blk.extract 96 192 :: blk.extract 192 288 :: blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest)
    (by rw [ba_size_extract _ 0 96 (by omega)]; omega)
  have hQ0' : b4PackedSlice (blk.extract 0 96) 0 4 = b4PackedSlice blk 0 4 := b4PackedSlice_extract blk 0 4 (by omega)
  have hQ1' : b4PackedSlice (blk.extract 96 192) 0 4 = b4PackedSlice blk 96 4 := b4PackedSlice_extract blk 96 4 (by omega)
  have hQ2' : b4PackedSlice (blk.extract 192 288) 0 4 = b4PackedSlice blk 192 4 := b4PackedSlice_extract blk 192 4 (by omega)
  have hQ3' : b4PackedSlice (blk.extract 288 384) 0 4 = b4PackedSlice blk 288 4 := b4PackedSlice_extract blk 288 4 (by omega)
  have hStk0 : encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 0 96).extract 72 96))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 0 96).extract 48 72))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 0 96).extract 24 48))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 0 96).extract 0 24))) :: rest =
      b4PackedSlice blk 0 4 ++ rest := by
    rw [← hQ0', ← b4PackedSlice_4]; rfl
  rw [hStk0] at hQ0
  have hF0 : RunsTo 1
      { ops := m2v2B4FnOps_0, ip := 98, codeSep := cs, stack := b4PackedSlice blk 0 4 ++ rest,
        altStack := blk.extract 96 192 :: blk.extract 192 288 :: blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 99, codeSep := cs, stack := blk.extract 96 192 :: (b4PackedSlice blk 0 4 ++ rest),
        altStack := blk.extract 192 288 :: blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_fromAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hQ1 := b4Fn0_pack96 tx idx cfg hcfg fn cs (.loop 12 false :: ctrl) hactL 99 (by omega)
    (b4Fn0_pack96_match 99 (Or.inr (Or.inl rfl))) (blk.extract 96 192) (b4PackedSlice blk 0 4 ++ rest)
    (blk.extract 192 288 :: blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest)
    (by rw [ba_size_extract _ 96 192 (by omega)]; omega)
  have hStk1 : encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 96 192).extract 72 96))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 96 192).extract 48 72))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 96 192).extract 24 48))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 96 192).extract 0 24))) :: (b4PackedSlice blk 0 4 ++ rest) =
      b4PackedSlice blk 0 8 ++ rest := by
    have h48 := b4PackedSlice_append blk 0 4 4
    change b4PackedSlice blk 96 4 ++ b4PackedSlice blk 0 4 = b4PackedSlice blk 0 8 at h48
    rw [← h48, List.append_assoc, ← hQ1', ← b4PackedSlice_4]; rfl
  rw [hStk1] at hQ1
  have hF1 : RunsTo 1
      { ops := m2v2B4FnOps_0, ip := 171, codeSep := cs, stack := b4PackedSlice blk 0 8 ++ rest,
        altStack := blk.extract 192 288 :: blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 172, codeSep := cs, stack := blk.extract 192 288 :: (b4PackedSlice blk 0 8 ++ rest),
        altStack := blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_fromAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hQ2 := b4Fn0_pack96 tx idx cfg hcfg fn cs (.loop 12 false :: ctrl) hactL 172 (by omega)
    (b4Fn0_pack96_match 172 (Or.inr (Or.inr (Or.inl rfl)))) (blk.extract 192 288) (b4PackedSlice blk 0 8 ++ rest)
    (blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest)
    (by rw [ba_size_extract _ 192 288 (by omega)]; omega)
  have hStk2 : encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 192 288).extract 72 96))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 192 288).extract 48 72))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 192 288).extract 24 48))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 192 288).extract 0 24))) :: (b4PackedSlice blk 0 8 ++ rest) =
      b4PackedSlice blk 0 12 ++ rest := by
    have h84 := b4PackedSlice_append blk 0 8 4
    change b4PackedSlice blk 192 4 ++ b4PackedSlice blk 0 8 = b4PackedSlice blk 0 12 at h84
    rw [← h84, List.append_assoc, ← hQ2', ← b4PackedSlice_4]; rfl
  rw [hStk2] at hQ2
  have hF2 : RunsTo 1
      { ops := m2v2B4FnOps_0, ip := 244, codeSep := cs, stack := b4PackedSlice blk 0 12 ++ rest,
        altStack := blk.extract 288 384 :: encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 245, codeSep := cs, stack := blk.extract 288 384 :: (b4PackedSlice blk 0 12 ++ rest),
        altStack := encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_fromAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hQ3 := b4Fn0_pack96 tx idx cfg hcfg fn cs (.loop 12 false :: ctrl) hactL 245 (by omega)
    (b4Fn0_pack96_match 245 (Or.inr (Or.inr (Or.inr rfl)))) (blk.extract 288 384) (b4PackedSlice blk 0 12 ++ rest)
    (encodeScriptNum (Int.ofNat n) :: altRest)
    (by rw [ba_size_extract _ 288 384 (by omega)]; omega)
  have hStk3 : encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 288 384).extract 72 96))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 288 384).extract 48 72))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 288 384).extract 24 48))) ::
      encodeScriptNum (pack17 (decodeEF3_24 ((blk.extract 288 384).extract 0 24))) :: (b4PackedSlice blk 0 12 ++ rest) =
      b4PackedSlice blk 0 16 ++ rest := by
    have h124 := b4PackedSlice_append blk 0 12 4
    change b4PackedSlice blk 288 4 ++ b4PackedSlice blk 0 12 = b4PackedSlice blk 0 16 at h124
    rw [← h124, List.append_assoc, ← hQ3', ← b4PackedSlice_4]; rfl
  rw [hStk3] at hQ3
  have hTail5 : RunsTo 5
      { ops := m2v2B4FnOps_0, ip := 317, codeSep := cs, stack := b4PackedSlice blk 0 16 ++ rest,
        altStack := encodeScriptNum (Int.ofNat n) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 322, codeSep := cs,
        stack := encodeBool ((n - 1) == 0) :: (b4PackedSlice blk 0 16 ++ rest),
        altStack := encodeScriptNum (Int.ofNat (n - 1)) :: altRest,
        controlStack := .loop 12 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hsub1 : Int.ofNat n - 1 = Int.ofNat (n - 1) := by simp only [Int.ofNat_eq_natCast]; omega
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+0)))) = 5)
    apply rt_fromAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_1sub hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
      (fitsNum_small n (by omega)) (by rw [hsub1]; exact fitsNum_small (n - 1) (by omega))
    rw [hsub1]
    apply rt_dup hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_not hcfg hactL (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
      (fitsNum_small (n - 1) (by omega))
    rw [b4_encodeNotInt_nat]
    exact runsTo_refl _
  exact rt_cast_cost (by decide)
    (runsTo_trans hPre13 (runsTo_trans hQ0 (runsTo_trans hF0 (runsTo_trans hQ1
      (runsTo_trans hF1 (runsTo_trans hQ2 (runsTo_trans hF2 (runsTo_trans hQ3 hTail5))))))))

/-- **100% Separate-Spec Certification of `blob4` `fn0` (`UNPACK_FP64`, `id = 0x24`, 325 ops, cost `1255`):**
    unpacks 1,536 bytes (64 × 24B `EF3`) into 64 `pack17`-encoded script numbers on the stack. -/
theorem cert_m2v2_b4Fn0_UNPACK_FP64 :
    FnSpec m2v2B4FnOps_0 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 1255 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf : ByteArray) (rest : List ByteArray),
        buf.size = 1536 ∧
        sin = buf :: rest ∧
        sout = b4PackedSlice buf 0 64 ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, buf, rest, hbuf, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rw [m2v2B4FnOps_0_size]
  have ⟨_, hs1, hs2, hs3⟩ := b4_extract_split4 buf 384 hbuf
  have hr1 : (buf.extract 384 buf.size).size = 1152 := by rw [ba_size_extract _ 384 _ (by omega)]; omega
  have hr2 : ((buf.extract 384 buf.size).extract 384 (buf.extract 384 buf.size).size).size = 768 := by
    rw [ba_size_extract _ 384 _ (by omega), hr1]; decide
  have hPre13 : RunsTo 13
      { ops := m2v2B4FnOps_0, ip := 0, codeSep := cs, stack := buf :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 13, codeSep := cs, stack := rest,
        altStack := encodeScriptNum (Int.ofNat 4) :: buf.extract 0 384 :: buf.extract 384 768 ::
                    buf.extract 768 1152 :: buf.extract 1152 1536 :: altOut,
        controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))) = 13)
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (by decide) (by decide); rw [b4_enc_384]
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (fitsNum_small 384 (by decide)) (by omega)
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (by decide) (by decide); rw [b4_enc_384]
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (fitsNum_small 384 (by decide)) (by omega)
    apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (by decide) (by decide); rw [b4_enc_384]
    apply rt_split hcfg hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl) (fitsNum_small 384 (by decide)) (by omega)
    rw [hs1, hs2, hs3]
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_smallInt 4 hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    exact runsTo_begin _ rfl hact (by dsimp only; rw [m2v2B4FnOps_0_size]; omega)
      (by dsimp only; exact b4Fn0_op_of_get (by decide) rfl)
  have hB0 := b4Fn0_iter tx idx cfg hcfg fnOut cs ctrl hact 4 (by decide) (by decide)
    (buf.extract 0 384) (by rw [ba_size_extract _ 0 384 (by omega)]; omega) rest
    (buf.extract 384 768 :: buf.extract 768 1152 :: buf.extract 1152 1536 :: altOut)
  rw [b4PackedSlice_extract buf 0 16 (by omega)] at hB0
  have hU0 := runsTo_until_continue
    { ops := m2v2B4FnOps_0, ip := 322, codeSep := cs,
      stack := encodeBool false :: (b4PackedSlice buf 0 16 ++ rest),
      altStack := encodeScriptNum (Int.ofNat 3) :: buf.extract 384 768 :: buf.extract 768 1152 :: buf.extract 1152 1536 :: altOut,
      controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    12 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2B4FnOps_0_size]; omega)
    (by dsimp only; exact b4Fn0_op_of_get (by decide) rfl) rfl rfl (by decide)
  have hB1 := b4Fn0_iter tx idx cfg hcfg fnOut cs ctrl hact 3 (by decide) (by decide)
    (buf.extract 384 768) (by rw [ba_size_extract _ 384 768 (by omega)]; omega) (b4PackedSlice buf 0 16 ++ rest)
    (buf.extract 768 1152 :: buf.extract 1152 1536 :: altOut)
  rw [b4PackedSlice_extract buf 384 16 (by omega), ← List.append_assoc,
      show b4PackedSlice buf 384 16 ++ b4PackedSlice buf 0 16 = b4PackedSlice buf 0 32 from b4PackedSlice_append buf 0 16 16] at hB1
  have hU1 := runsTo_until_continue
    { ops := m2v2B4FnOps_0, ip := 322, codeSep := cs,
      stack := encodeBool false :: (b4PackedSlice buf 0 32 ++ rest),
      altStack := encodeScriptNum (Int.ofNat 2) :: buf.extract 768 1152 :: buf.extract 1152 1536 :: altOut,
      controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    12 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2B4FnOps_0_size]; omega)
    (by dsimp only; exact b4Fn0_op_of_get (by decide) rfl) rfl rfl (by decide)
  have hB2 := b4Fn0_iter tx idx cfg hcfg fnOut cs ctrl hact 2 (by decide) (by decide)
    (buf.extract 768 1152) (by rw [ba_size_extract _ 768 1152 (by omega)]; omega) (b4PackedSlice buf 0 32 ++ rest)
    (buf.extract 1152 1536 :: altOut)
  rw [b4PackedSlice_extract buf 768 16 (by omega), ← List.append_assoc,
      show b4PackedSlice buf 768 16 ++ b4PackedSlice buf 0 32 = b4PackedSlice buf 0 48 from b4PackedSlice_append buf 0 32 16] at hB2
  have hU2 := runsTo_until_continue
    { ops := m2v2B4FnOps_0, ip := 322, codeSep := cs,
      stack := encodeBool false :: (b4PackedSlice buf 0 48 ++ rest),
      altStack := encodeScriptNum (Int.ofNat 1) :: buf.extract 1152 1536 :: altOut,
      controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    12 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [m2v2B4FnOps_0_size]; omega)
    (by dsimp only; exact b4Fn0_op_of_get (by decide) rfl) rfl rfl (by decide)
  have hB3 := b4Fn0_iter tx idx cfg hcfg fnOut cs ctrl hact 1 (by decide) (by decide)
    (buf.extract 1152 1536) (by rw [ba_size_extract _ 1152 1536 (by omega)]; omega) (b4PackedSlice buf 0 48 ++ rest)
    altOut
  rw [b4PackedSlice_extract buf 1152 16 (by omega), ← List.append_assoc,
      show b4PackedSlice buf 1152 16 ++ b4PackedSlice buf 0 48 = b4PackedSlice buf 0 64 from b4PackedSlice_append buf 0 48 16] at hB3
  have hU3 := runsTo_until_exit
    { ops := m2v2B4FnOps_0, ip := 322, codeSep := cs,
      stack := encodeBool true :: (b4PackedSlice buf 0 64 ++ rest),
      altStack := encodeScriptNum (Int.ofNat 0) :: altOut,
      controlStack := .loop 12 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    12 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [m2v2B4FnOps_0_size]; omega)
    (by dsimp only; exact b4Fn0_op_of_get (by decide) rfl) rfl rfl (by decide)
  have hPost2 : RunsTo 2
      { ops := m2v2B4FnOps_0, ip := 323, codeSep := cs, stack := b4PackedSlice buf 0 64 ++ rest,
        altStack := encodeScriptNum (Int.ofNat 0) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_0, ip := 325, codeSep := cs, stack := b4PackedSlice buf 0 64 ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    apply rt_drop hact (by rw [m2v2B4FnOps_0_size]; omega) (b4Fn0_op_of_get (by decide) rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide)
    (runsTo_trans hPre13 (runsTo_trans hB0 (runsTo_trans hU0 (runsTo_trans hB1
      (runsTo_trans hU1 (runsTo_trans hB2 (runsTo_trans hU2 (runsTo_trans hB3 (runsTo_trans hU3 hPost2)))))))))

/-! ## Section 3: `b4Fn1` (`UNPACK_FP256`, `id = 0x25`, 20 ops, cost `5040`) -/

/-- **100% Separate-Spec Certification of `blob4` `fn1` (`UNPACK_FP256`, `id = 0x25`, 20 ops, cost `5040`):**
    unpacks 6,144 bytes (256 × 24B `EF3`) into 256 `pack17`-encoded script numbers on the stack. -/
theorem cert_m2v2_b4Fn1_UNPACK_FP256 :
    FnSpec m2v2B4FnOps_1 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob4Table fn ∧ cost = 5040 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf : ByteArray) (rest : List ByteArray),
        buf.size = 6144 ∧
        sin = buf :: rest ∧
        sout = b4PackedSlice buf 0 256 ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, buf, rest, hbuf, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk24 := m2v2B4FnLookup_of_hasBlob4Table htbl m2v2B4FnLookup_0
  have hloSz : (buf.extract 0 3072).size = 3072 := by rw [ba_size_extract _ 0 3072 (by omega)]; omega
  have hhiSz : (buf.extract 3072 buf.size).size = 3072 := by rw [ba_size_extract _ 3072 _ (by omega)]; omega
  have hq0 : (buf.extract 0 3072).extract 0 1536 = buf.extract 0 1536 := by
    have h := ba_extract_extract buf 0 3072 0 1536 (by omega) (by omega); simpa using h
  have hq1 : (buf.extract 0 3072).extract 1536 (buf.extract 0 3072).size = buf.extract 1536 3072 := by
    rw [hloSz]; have h := ba_extract_extract buf 0 3072 1536 1536 (by omega) (by omega); simpa using h
  have hq2 : (buf.extract 3072 buf.size).extract 0 1536 = buf.extract 3072 4608 := by
    have h := ba_extract_extract buf 3072 buf.size 0 1536 (by omega) (by omega); simpa using h
  have hq3 : (buf.extract 3072 buf.size).extract 1536 (buf.extract 3072 buf.size).size = buf.extract 4608 6144 := by
    rw [hhiSz]; have h := ba_extract_extract buf 3072 buf.size 1536 1536 (by omega) (by omega); simpa [hbuf] using h
  rw [m2v2B4FnOps_1_size]
  apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+1255+(1+(1+(1+1255+(1+(1+(1+(1+(1+(1+1255+(1+(1+(1+1255+0))))))))))))))))))) = 5040)
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b4_enc_3072]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 3072 (by decide)) (by omega)
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b4_enc_1536]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1536 (by decide)) (by omega)
  rw [hq0, hq1]
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b4Fn0_UNPACK_FP64 hact (by decide) rfl hlk24 decode_m2v2B4FnBody_0
    ⟨hcfg, rfl, rfl, rfl, buf.extract 0 1536, rest, by rw [ba_size_extract _ 0 1536 (by omega)]; omega, rfl, rfl⟩
  rw [b4PackedSlice_extract buf 0 64 (by omega)]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b4Fn0_UNPACK_FP64 hact (by decide) rfl hlk24 decode_m2v2B4FnBody_0
    ⟨hcfg, rfl, rfl, rfl, buf.extract 1536 3072, b4PackedSlice buf 0 64 ++ rest, by rw [ba_size_extract _ 1536 3072 (by omega)]; omega, rfl, rfl⟩
  rw [b4PackedSlice_extract buf 1536 64 (by omega), ← List.append_assoc,
      show b4PackedSlice buf 1536 64 ++ b4PackedSlice buf 0 64 = b4PackedSlice buf 0 128 from b4PackedSlice_append buf 0 64 64]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [b4_enc_1536]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 1536 (by decide)) (by omega)
  rw [hq2, hq3]
  apply rt_toAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b4Fn0_UNPACK_FP64 hact (by decide) rfl hlk24 decode_m2v2B4FnBody_0
    ⟨hcfg, rfl, rfl, rfl, buf.extract 3072 4608, b4PackedSlice buf 0 128 ++ rest, by rw [ba_size_extract _ 3072 4608 (by omega)]; omega, rfl, rfl⟩
  rw [b4PackedSlice_extract buf 3072 64 (by omega), ← List.append_assoc,
      show b4PackedSlice buf 3072 64 ++ b4PackedSlice buf 0 128 = b4PackedSlice buf 0 192 from b4PackedSlice_append buf 0 128 64]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_b4Fn0_UNPACK_FP64 hact (by decide) rfl hlk24 decode_m2v2B4FnBody_0
    ⟨hcfg, rfl, rfl, rfl, buf.extract 4608 6144, b4PackedSlice buf 0 192 ++ rest, by rw [ba_size_extract _ 4608 6144 (by omega)]; omega, rfl, rfl⟩
  rw [b4PackedSlice_extract buf 4608 64 (by omega), ← List.append_assoc,
      show b4PackedSlice buf 4608 64 ++ b4PackedSlice buf 0 192 = b4PackedSlice buf 0 256 from b4PackedSlice_append buf 0 192 64]
  exact runsTo_refl _

/-! ## Section 4: `b4Fn2` (`EVAL_FINAL_POLY_256`, `id = 0x26`, 1,771 ops, 32×8 BSGS) -/

/-- Exact canonical power `u^e mod P` by simple structural recursion on `e`. -/
def b4Pow (u : Int) : Nat → Int
  | 0 => 1
  | e + 1 => (b4Pow u e * u) % P

private theorem b4Pow_canon (u : Int) (e : Nat) : FpCanon (b4Pow u e) := by
  cases e with
  | zero => unfold b4Pow FpCanon; exact ⟨by decide, by decide⟩
  | succ m => exact ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩

private theorem b4Pow_one (u : Int) (hu : FpCanon u) : b4Pow u 1 = u := by
  simp only [b4Pow, Int.one_mul]; exact Int.emod_eq_of_lt hu.1 hu.2

private theorem b4Pow_add (u : Int) (a b : Nat) :
    (b4Pow u a * b4Pow u b) % P = b4Pow u (a + b) := by
  induction b with
  | zero =>
    simp only [b4Pow, Nat.add_zero, Int.mul_one]
    have hc := b4Pow_canon u a
    exact Int.emod_eq_of_lt hc.1 hc.2
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [b4Pow]
    rw [Int.mul_emod (b4Pow u a), Int.emod_emod, ← Int.mul_emod, ← Int.mul_assoc,
        Int.mul_emod (b4Pow u a * b4Pow u m), ih, Int.mul_emod (b4Pow u (a + m)), Int.emod_emod, ← Int.mul_emod]
    rfl

private theorem b4_tmod_eq_emod (x : Int) (hx : 0 ≤ x) : Int.tmod x P = x % P :=
  Int.tmod_eq_emod_of_nonneg hx

private theorem b4Pow_fits (u : Int) (e : Nat) : FitsNum (b4Pow u e) := by
  have hc := b4Pow_canon u e
  have h0 : 0 ≤ b4Pow u e := hc.1
  have h1 : b4Pow u e < P := hc.2
  have hP9 : P < Int.ofNat (256 ^ 9) := by decide
  have habs : Int.ofNat (b4Pow u e).natAbs = b4Pow u e := Int.natAbs_of_nonneg h0
  have hlt : Int.ofNat (b4Pow u e).natAbs < Int.ofNat (256 ^ 9) := by
    rw [habs]; exact Int.lt_trans h1 hP9
  exact fitsNum_of_natAbs_lt _ 9 (by decide) (Int.ofNat_lt.mp hlt)

private theorem b4_mul_fp_fits (a b : Int) (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a * b) := by
  have ha0 : 0 ≤ a := ha.1; have ha1 : a < P := ha.2
  have hb0 : 0 ≤ b := hb.1; have hb1 : b < P := hb.2
  have h1 : 0 ≤ a * b := Int.mul_nonneg ha0 hb0
  have hP8 : P < Int.ofNat (256 ^ 8) := by decide
  have ha' : a < Int.ofNat (256 ^ 8) := Int.lt_trans ha1 hP8
  have hb' : b < Int.ofNat (256 ^ 8) := Int.lt_trans hb1 hP8
  have hm := Int.mul_lt_mul_of_pos_right ha' (show (0 : Int) < Int.ofNat (256 ^ 8) by decide)
  have hm2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hb') ha0
  have hsq : Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 8) = Int.ofNat (256 ^ 16) := by decide
  have habs : Int.ofNat (a * b).natAbs = a * b := Int.natAbs_of_nonneg h1
  have hlt : Int.ofNat (a * b).natAbs < Int.ofNat (256 ^ 16) := by
    rw [habs, ← hsq]; exact Int.lt_of_le_of_lt hm2 hm
  exact fitsNum_of_natAbs_lt _ 16 (by decide) (Int.ofNat_lt.mp hlt)

/-- Stack of baby powers `[u^n, u^(n-1), ..., u^1]` (length `n`). -/
private def b4PowStack (u : Int) : Nat → List ByteArray
  | 0 => []
  | n + 1 => encodeScriptNum (b4Pow u (n + 1)) :: b4PowStack u n

private theorem b4PowStack_length (u : Int) (n : Nat) : (b4PowStack u n).length = n := by
  induction n with | zero => rfl | succ m ih => simp [b4PowStack, ih]

private theorem b4PowStack_getElem (u : Int) : ∀ (n i : Nat) (hi : i < n),
    (b4PowStack u n)[i]'(by rw [b4PowStack_length]; exact hi) = encodeScriptNum (b4Pow u (n - i)) := by
  intro n; induction n with
  | zero => intro _ hi; omega
  | succ m ih =>
    intro i hi; cases i with
    | zero => simp [b4PowStack]
    | succ j =>
      simp only [b4PowStack, List.getElem_cons_succ, Nat.succ_sub_succ_eq_sub]
      exact ih j (by omega)

private def b4PowStepOps : Array Opcode := #[
  .opOver, .opOver, .opMul,
  .push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]),
  .opMod, .opSwap]

private theorem b4Fn2_pow_ops_match :
    ∀ k : Fin 31, ∀ r : Fin 6, b4Fn2Get? (1 + 6 * k.1 + r.1) = some (b4PowStepOps[r.1]'(by simp [b4PowStepOps])) := by
  have h : ∀ k : Fin 31, ∀ r : Fin 6,
      (b4OptOpEnc (b4Fn2Get? (1 + 6 * k.1 + r.1))).isSome = true ∧
      b4OptOpEnc (b4Fn2Get? (1 + 6 * k.1 + r.1)) =
        b4OptOpEnc (some (b4PowStepOps[r.1]'(by simp [b4PowStepOps]))) := by decide
  exact fun k r => b4_optOp_eq_of_enc (h k r).1 (h k r).2

private theorem b4Fn2_pow_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (u : Int) (hu : FpCanon u) (rStk alt : List ByteArray) :
    ∀ k (_hk : k ≤ 31),
      RunsTo (6 * k)
        { ops := m2v2B4FnOps_2, ip := 1, codeSep := cs,
          stack := encodeScriptNum u :: encodeScriptNum u :: rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2B4FnOps_2, ip := 1 + 6 * k, codeSep := cs,
          stack := encodeScriptNum u :: b4PowStack u (k + 1) ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro k; induction k with
  | zero =>
    intro _; simp only [Nat.mul_zero, Nat.add_zero, b4PowStack, List.cons_append, List.nil_append, b4Pow_one u hu]
    exact runsTo_refl _
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep : RunsTo 6
        { ops := m2v2B4FnOps_2, ip := 1 + 6 * m, codeSep := cs,
          stack := encodeScriptNum u :: b4PowStack u (m + 1) ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2B4FnOps_2, ip := 1 + 6 * (m + 1), codeSep := cs,
          stack := encodeScriptNum u :: b4PowStack u (m + 2) ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hop : ∀ r (hr : r < 6),
          m2v2B4FnOps_2[1 + 6 * m + r]'(by rw [m2v2B4FnOps_2_size]; omega) =
          b4PowStepOps[r]'(by simp [b4PowStepOps]; omega) := fun r hr =>
        b4Fn2_op_of_get (by omega) (b4Fn2_pow_ops_match ⟨m, by omega⟩ ⟨r, hr⟩)
      have htm : Int.tmod (b4Pow u (m + 1) * u) P = b4Pow u (m + 2) :=
        b4_tmod_eq_emod _ (Int.mul_nonneg (b4Pow_canon u (m + 1)).1 hu.1)
      simp only [b4PowStack, List.cons_append]
      apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+0))))) = 6)
      apply rt_over hact (by rw [m2v2B4FnOps_2_size]; omega) (by exact hop 0 (by decide))
      apply rt_over hact (by rw [m2v2B4FnOps_2_size]; omega) (by simp only [Nat.add_assoc]; exact hop 1 (by decide))
      apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (by simp only [Nat.add_assoc]; exact hop 2 (by decide))
        (b4Pow_fits u (m + 1)) (by rw [← b4Pow_one u hu]; exact b4Pow_fits u 1)
        (b4_mul_fp_fits _ _ (b4Pow_canon u (m + 1)) hu)
      apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
        (by simp only [Nat.add_assoc]; exact hop 3 (by decide)) (by decide) (by decide); rw [m2v2_enc_P]
      apply rt_mod hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (by simp only [Nat.add_assoc]; exact hop 4 (by decide))
        (b4_mul_fp_fits _ _ (b4Pow_canon u (m + 1)) hu) m2v2_fitsNum_P (by decide)
        (by rw [htm]; exact b4Pow_fits u (m + 2))
      rw [htm]
      apply rt_swap hact (by rw [m2v2B4FnOps_2_size]; omega) (by simp only [Nat.add_assoc]; exact hop 5 (by decide))
      rw [show 1 + 6 * m + 1 + 1 + 1 + 1 + 1 + 1 = 1 + 6 * (m + 1) by omega]
      exact runsTo_refl _
    exact rt_cast_cost (by omega) (runsTo_trans hprev hstep)

private theorem b4Fn2_phaseA (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (u : Int) (hu : FpCanon u) (rStk alt : List ByteArray) :
    RunsTo 188
      { ops := m2v2B4FnOps_2, ip := 0, codeSep := cs, stack := encodeScriptNum u :: rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 188, codeSep := cs, stack := b4PowStack u 32 ++ rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have h0 : RunsTo 1
      { ops := m2v2B4FnOps_2, ip := 0, codeSep := cs, stack := encodeScriptNum u :: rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1, codeSep := cs, stack := encodeScriptNum u :: encodeScriptNum u :: rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_dup hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hL := b4Fn2_pow_loop tx idx cfg hcfg fn cs ctrl hact u hu rStk alt 31 (Nat.le_refl 31)
  have hD : RunsTo 1
      { ops := m2v2B4FnOps_2, ip := 187, codeSep := cs, stack := encodeScriptNum u :: b4PowStack u 32 ++ rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 188, codeSep := cs, stack := b4PowStack u 32 ++ rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_drop hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans h0 hL) hD)

/-- Canonical CashVM opcode that pushes `encodeScriptNum (Int.ofNat n)` for `1 ≤ n ≤ 300`. -/
private def b4PushNatOp (n : Nat) : Opcode :=
  if n ≤ 16 then .opSmallInt n
  else if n ≤ 127 then .push (.direct 1) (ByteArray.mk #[UInt8.ofNat n])
  else .push (.direct 2) (ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)])

private def b4Mag2 (n : Nat) : List UInt8 :=
  if n < 256 then [UInt8.ofNat n] else [UInt8.ofNat (n - 256), UInt8.ofNat 1]

private theorem b4_pushNat_enc_1 (n : Nat) (h1 : 17 ≤ n) (h2 : n ≤ 127) :
    ByteArray.mk #[UInt8.ofNat n] = encodeScriptNum (Int.ofNat n) ∧
    isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) = true := by
  have hall : ∀ k : Fin 128, 17 ≤ k.1 →
      ([UInt8.ofNat k.1] : List UInt8).getLast? ≠ some 0x00 ∧
      decodeNatLE [UInt8.ofNat k.1] = k.1 ∧
      ByteArray.mk (attachSign false [UInt8.ofNat k.1]).toArray = ByteArray.mk #[UInt8.ofNat k.1] ∧
      isMinimalPush (.direct 1) (ByteArray.mk #[UInt8.ofNat k.1]) = true := by decide
  have ⟨hl, hd, ho, hm⟩ := hall ⟨n, by omega⟩ h1
  exact ⟨(encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
    (by simp) hl hd (by omega) ho).symm, hm⟩

private theorem b4_pushNat_enc_2 (n : Nat) (h1 : 128 ≤ n) (h2 : n ≤ 300) :
    ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)] = encodeScriptNum (Int.ofNat n) ∧
    isMinimalPush (.direct 2) (ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)]) = true := by
  have hmin : isMinimalPush (.direct 2) (ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)]) = true := by
    unfold isMinimalPush; rfl
  refine ⟨?_, hmin⟩
  by_cases hlt : n < 256
  · have hdiv : n / 256 = 0 := by omega
    have hmod : n % 256 = n := by omega
    have hlast : ([UInt8.ofNat n] : List UInt8).getLast? ≠ some 0x00 := by
      simp only [List.getLast?_singleton, Option.some.injEq, ne_eq]
      intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
    have hdec : decodeNatLE [UInt8.ofNat n] = n := by
      simp [decodeNatLE, UInt8.toNat_ofNat, hmod]
    have hge : (UInt8.ofNat n).toNat ≥ 128 := by
      simp [UInt8.toNat_ofNat, hmod]; exact h1
    have hout : ByteArray.mk (attachSign false [UInt8.ofNat n]).toArray =
        ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)] := by
      unfold attachSign
      simp only [List.getLast?_singleton, hge, ↓reduceIte, List.append_cons, List.append_nil,
                 List.singleton_append, hmod, hdiv]
      rfl
    exact (encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] _ (by simp) hlast hdec (by omega) hout).symm
  · have hdiv : n / 256 = 1 := by omega
    have hmod : n % 256 = n - 256 := by omega
    have hlast : ([UInt8.ofNat (n - 256), (0x01 : UInt8)] : List UInt8).getLast? ≠ some 0x00 := by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq, ne_eq]
      decide
    have hdec : decodeNatLE [UInt8.ofNat (n - 256), (0x01 : UInt8)] = n := by
      have hto : (UInt8.ofNat (n - 256)).toNat = n - 256 := by
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 256 < 256)]
      unfold decodeNatLE; unfold decodeNatLE; unfold decodeNatLE
      rw [hto]; change (n - 256) + 256 * (1 + 256 * 0) = n; omega
    have hout : ByteArray.mk (attachSign false [UInt8.ofNat (n - 256), (0x01 : UInt8)]).toArray =
        ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)] := by
      unfold attachSign; simp only [List.getLast?_cons_cons, List.getLast?_singleton, hmod, hdiv]
      rfl
    exact (encodeScriptNum_of_pos_bytes n [UInt8.ofNat (n - 256), 0x01] _ (by simp) hlast hdec (by omega) hout).symm

private theorem rt_b4_pushNat {ops ip cs n r alt ctrl fn tx idx cfg c stEnd}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 300)
    (hip : ip < ops.size) (hop : ops[ip]'hip = b4PushNatOp n)
    (hnext : RunsTo c { ops, ip := ip + 1, codeSep := cs,
                        stack := encodeScriptNum (Int.ofNat n) :: r,
                        altStack := alt, controlStack := ctrl, fnTable := fn,
                        tx, inputIndex := idx, cfg, error := none } stEnd) :
    RunsTo (1 + c) { ops, ip, codeSep := cs, stack := r,
                     altStack := alt, controlStack := ctrl, fnTable := fn,
                     tx, inputIndex := idx, cfg, error := none } stEnd := by
  unfold b4PushNatOp at hop
  split at hop
  · exact rt_smallInt n hact hip hop hnext
  · split at hop
    · have ⟨henc, hmin⟩ := b4_pushNat_enc_1 n (by omega) (by omega)
      refine rt_push (.direct 1) (ByteArray.mk #[UInt8.ofNat n]) hcfg hact hip hop hmin (by simp) ?_
      rw [henc]; exact hnext
    · have ⟨henc, hmin⟩ := b4_pushNat_enc_2 n (by omega) hn2
      refine rt_push (.direct 2) (ByteArray.mk #[UInt8.ofNat (n % 256), UInt8.ofNat (n / 256)])
        hcfg hact hip hop hmin (by simp) ?_
      rw [henc]; exact hnext

private theorem b4_packedBound_mul_fp {M : Nat} {x u : Int}
    (hx : PackedBound M x) (hu : FpCanon u) :
    PackedBound (M * PNat) (x * u) := by
  rcases hx with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hu0 : 0 ≤ u := hu.1; have hu1 : u < P := hu.2
  have huEq : u = Int.ofNat u.toNat := (Int.toNat_of_nonneg hu0).symm
  have huLt : u.toNat < PNat := by
    have hPEq : P = Int.ofNat PNat := rfl
    rw [huEq, hPEq] at hu1; exact Int.ofNat_lt.mp hu1
  have hnat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) * u.toNat =
      a0 * u.toNat + B * (a1 * u.toNat + B * (a2 * u.toNat)) := fun B => by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]
  have hmul : ∀ a : Nat, a < M → a * u.toNat < M * PNat := fun a ha => by
    have hPpos : 0 < PNat := by unfold PNat; decide
    have h1 : a * u.toNat ≤ a * PNat := Nat.mul_le_mul_left a (Nat.le_of_lt huLt)
    have h2 : (a + 1) * PNat ≤ M * PNat := Nat.mul_le_mul_right PNat ha
    rw [Nat.succ_mul] at h2
    omega
  refine ⟨a0 * u.toNat, a1 * u.toNat, a2 * u.toNat, hmul a0 ha0, hmul a1 ha1, hmul a2 ha2, ?_⟩
  rw [huEq]; simpa only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat (hnat (256 ^ 17))

private theorem b4_unpack17_mul_fp {M : Nat} {x u : Int}
    (hx : PackedBound M x) (hu : FpCanon u) (hM : M * PNat < 256 ^ 17) :
    unpack17 (x * u) = EF3.scale (unpack17 x) u := by
  rcases hx with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  have hu0 : 0 ≤ u := hu.1; have hu1 : u < P := hu.2
  have hPpos : 0 < PNat := by unfold PNat; decide
  have hMlt : M < 256 ^ 17 := by
    have : M * 1 ≤ M * PNat := Nat.mul_le_mul_left M hPpos
    omega
  have ha0' : a0 < 256 ^ 17 := Nat.lt_trans ha0 hMlt
  have ha1' : a1 < 256 ^ 17 := Nat.lt_trans ha1 hMlt
  have ha2' : a2 < 256 ^ 17 := Nat.lt_trans ha2 hMlt
  have huEq : u = Int.ofNat u.toNat := (Int.toNat_of_nonneg hu0).symm
  have huLt : u.toNat < PNat := by
    have hPEq : P = Int.ofNat PNat := rfl
    rw [huEq, hPEq] at hu1; exact Int.ofNat_lt.mp hu1
  have hnat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) * u.toNat =
      a0 * u.toNat + B * (a1 * u.toNat + B * (a2 * u.toNat)) := fun B => by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]
  have hmulEq : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * u =
      Int.ofNat (a0 * u.toNat + 256 ^ 17 * (a1 * u.toNat + 256 ^ 17 * (a2 * u.toNat))) := by
    rw [huEq]; simpa only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat (hnat (256 ^ 17))
  have hb0 : a0 * u.toNat < 256 ^ 17 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha0) (Nat.le_of_lt huLt)) hM
  have hb1 : a1 * u.toNat < 256 ^ 17 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha1) (Nat.le_of_lt huLt)) hM
  have hb2 : a2 * u.toNat < 256 ^ 17 := Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha2) (Nat.le_of_lt huLt)) hM
  rw [hmulEq, unpack17_of_packed hb0 hb1 hb2, unpack17_of_packed ha0' ha1' ha2']
  unfold EF3.scale fMul; rw [huEq]
  simp only [EF3.mk.injEq, Int.ofNat_eq_natCast, Int.natCast_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Int.mul_emod, Int.emod_emod, Int.toNat_natCast]

private theorem b4_packedBound_add {M1 M2 : Nat} {x y : Int}
    (hx : PackedBound M1 x) (hy : PackedBound M2 y) :
    PackedBound (M1 + M2) (x + y) := by
  rcases hx with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hy with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  refine ⟨a0 + b0, a1 + b1, a2 + b2, by omega, by omega, by omega, ?_⟩
  have hnat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) + (b0 + B * (b1 + B * b2)) =
      (a0 + b0) + B * ((a1 + b1) + B * (a2 + b2)) := fun B => by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))

private theorem b4_unpack17_add {M1 M2 : Nat} {x y : Int}
    (hx : PackedBound M1 x) (hy : PackedBound M2 y) (hM : M1 + M2 < 256 ^ 17) :
    unpack17 (x + y) = EF3.add (unpack17 x) (unpack17 y) := by
  rcases hx with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hy with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have hnat : ∀ B : Nat, (a0 + B * (a1 + B * a2)) + (b0 + B * (b1 + B * b2)) =
      (a0 + b0) + B * ((a1 + b1) + B * (a2 + b2)) := fun B => by
    simp only [Nat.mul_add, Nat.add_mul]; omega
  have hsum : Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
      Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat ((a0 + b0) + 256 ^ 17 * ((a1 + b1) + 256 ^ 17 * (a2 + b2))) := by
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))
  rw [hsum, unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.ofNat_eq_natCast, Int.natCast_add]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Int.add_emod, Int.emod_emod]

private theorem b4_unpack17_pack17 {e : EF3} (he : e.canonical) : unpack17 (pack17 e) = e := by
  rcases pack17_packedBound e he with ⟨a0, a1, a2, ha0, ha1, ha2, hEq⟩
  have hP17 : PNat < 256 ^ 17 := by unfold PNat; decide
  have h00 : 0 ≤ e.c0 := he.1.1; have h01 : e.c0 < P := he.1.2
  have h10 : 0 ≤ e.c1 := he.2.1.1; have h11 : e.c1 < P := he.2.1.2
  have h20 : 0 ≤ e.c2 := he.2.2.1; have h21 : e.c2 < P := he.2.2.2
  have h1 : Int.ofNat a0 = e.c0 ∧ Int.ofNat a1 = e.c1 ∧ Int.ofNat a2 = e.c2 := by
    have hc0 : e.c0 = Int.ofNat e.c0.toNat := (Int.toNat_of_nonneg h00).symm
    have hc1 : e.c1 = Int.ofNat e.c1.toNat := (Int.toNat_of_nonneg h10).symm
    have hc2 : e.c2 = Int.ofNat e.c2.toNat := (Int.toNat_of_nonneg h20).symm
    have he0 : e.c0.toNat < 256 ^ 17 := Nat.lt_trans (fpCanon_toNat_lt he.1) hP17
    have he1 : e.c1.toNat < 256 ^ 17 := Nat.lt_trans (fpCanon_toNat_lt he.2.1) hP17
    have he2 : e.c2.toNat < 256 ^ 17 := Nat.lt_trans (fpCanon_toNat_lt he.2.2) hP17
    have hpk : pack17 e = Int.ofNat (e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat)) := by
      unfold pack17; rw [hc0, hc1, hc2]
      have hB1 : B136 = Int.ofNat (256 ^ 17) := by unfold B136; decide
      have hB2 : B272 = Int.ofNat (256 ^ 34) := by unfold B272; decide
      rw [hB1, hB2]
      have hnat : e.c0.toNat + e.c1.toNat * 256 ^ 17 + e.c2.toNat * 256 ^ 34 =
          e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat) := by
        have hsq : 256 ^ 34 = 256 ^ 17 * 256 ^ 17 := by decide
        rw [hsq]; simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_assoc]; omega
      simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.toNat_natCast] using congrArg Int.ofNat hnat
    have heqNat : a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2) =
        e.c0.toNat + 256 ^ 17 * (e.c1.toNat + 256 ^ 17 * e.c2.toNat) :=
      Int.ofNat.inj (hEq.symm.trans hpk)
    have hdiv : ∀ (x y q1 q2 B : Nat), 0 < B → x < B → y < B → x + B * q1 = y + B * q2 → x = y ∧ q1 = q2 :=
      fun x y q1 q2 B hB hx hy h => by
        have h1 : (x + B * q1) % B = (y + B * q2) % B := congrArg (· % B) h
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
        have h2 : B * q1 = B * q2 := by omega
        exact ⟨h1, Nat.eq_of_mul_eq_mul_left hB h2⟩
    have hBpos : 0 < 256 ^ 17 := by decide
    have ⟨r0, rq1⟩ := hdiv a0 e.c0.toNat _ _ (256 ^ 17) hBpos (by omega) he0 heqNat
    have ⟨r1, r2⟩ := hdiv a1 e.c1.toNat a2 e.c2.toNat (256 ^ 17) hBpos (by omega) he1 rq1
    rw [hc0, hc1, hc2, r0, r1, r2]; exact ⟨rfl, rfl, rfl⟩
  rw [hEq, unpack17_of_packed (Nat.lt_trans ha0 hP17) (Nat.lt_trans ha1 hP17) (Nat.lt_trans ha2 hP17), h1.1, h1.2.1, h1.2.2]
  cases e with | mk c0 c1 c2 =>
  simp only [EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt h00 h01, Int.emod_eq_of_lt h10 h11, Int.emod_eq_of_lt h20 h21⟩

/-- Starting IP of the 31 MACs inside giant group `g ∈ 0..7` of `b4Fn2`. -/
private def b4GroupMacStart (g : Nat) : Nat :=
  if g = 0 then 190 else 190 + 193 * g

private def b4MacStepOp (g j r : Nat) : Opcode :=
  let baseC := 256 - 32 * g
  match r with
  | 0 => b4PushNatOp (baseC + 2 + j)
  | 1 => .opPick
  | 2 => b4PushNatOp (33 - j)
  | 3 => .opPick
  | 4 => .opMul
  | _ => .opAdd

set_option maxHeartbeats 600000 in
private theorem b4Fn2_mac_ops_match :
    ∀ g : Fin 8, ∀ j : Fin 31, ∀ r : Fin 6,
      b4Fn2Get? (b4GroupMacStart g.1 + 6 * j.1 + r.1) = some (b4MacStepOp g.1 j.1 r.1) := by
  have h : ∀ g : Fin 8, ∀ j : Fin 31, ∀ r : Fin 6,
      (b4OptOpEnc (b4Fn2Get? (b4GroupMacStart g.1 + 6 * j.1 + r.1))).isSome = true ∧
      b4OptOpEnc (b4Fn2Get? (b4GroupMacStart g.1 + 6 * j.1 + r.1)) =
        b4OptOpEnc (some (b4MacStepOp g.1 j.1 r.1)) := by decide
  exact fun g j r => b4_optOp_eq_of_enc (h g j r).1 (h g j r).2

private theorem b4Fn2_hdr0_ops_match :
    b4Fn2Get? 188 = some (b4PushNatOp 256) ∧ b4Fn2Get? 189 = some .opPick := ⟨rfl, rfl⟩

private theorem b4Fn2_hdrG_ops_match :
    ∀ g : Fin 7,
      b4Fn2Get? (185 + 193 * (g.1 + 1)) = some .opOver ∧
      b4Fn2Get? (185 + 193 * (g.1 + 1) + 1) = some .opMul ∧
      b4Fn2Get? (185 + 193 * (g.1 + 1) + 2) = some (b4PushNatOp (256 - 32 * (g.1 + 1) + 1)) ∧
      b4Fn2Get? (185 + 193 * (g.1 + 1) + 3) = some .opPick ∧
      b4Fn2Get? (185 + 193 * (g.1 + 1) + 4) = some .opAdd := by
  have h : ∀ g : Fin 7,
      ((b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1)))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1))) = b4OptOpEnc (some .opOver)) ∧
      ((b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 1))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 1)) = b4OptOpEnc (some .opMul)) ∧
      ((b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 2))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 2)) = b4OptOpEnc (some (b4PushNatOp (256 - 32 * (g.1 + 1) + 1)))) ∧
      ((b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 3))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 3)) = b4OptOpEnc (some .opPick)) ∧
      ((b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 4))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (185 + 193 * (g.1 + 1) + 4)) = b4OptOpEnc (some .opAdd)) := by decide
  intro g
  exact ⟨b4_optOp_eq_of_enc (h g).1.1 (h g).1.2,
         b4_optOp_eq_of_enc (h g).2.1.1 (h g).2.1.2,
         b4_optOp_eq_of_enc (h g).2.2.1.1 (h g).2.2.1.2,
         b4_optOp_eq_of_enc (h g).2.2.2.1.1 (h g).2.2.2.1.2,
         b4_optOp_eq_of_enc (h g).2.2.2.2.1 (h g).2.2.2.2.2⟩

private theorem b4Fn2_endG_ops_match :
    (∀ g : Fin 7,
      b4Fn2Get? (b4GroupMacStart g.1 + 186) = some (.opSmallInt 1) ∧
      b4Fn2Get? (b4GroupMacStart g.1 + 187) = some .opInvoke) ∧
    b4Fn2Get? 1727 = some (.opSmallInt 6) ∧
    b4Fn2Get? 1728 = some .opInvoke := by
  have h : ∀ g : Fin 7,
      ((b4OptOpEnc (b4Fn2Get? (b4GroupMacStart g.1 + 186))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (b4GroupMacStart g.1 + 186)) = b4OptOpEnc (some (.opSmallInt 1))) ∧
      ((b4OptOpEnc (b4Fn2Get? (b4GroupMacStart g.1 + 187))).isSome = true ∧
       b4OptOpEnc (b4Fn2Get? (b4GroupMacStart g.1 + 187)) = b4OptOpEnc (some .opInvoke)) := by decide
  exact ⟨fun g => ⟨b4_optOp_eq_of_enc (h g).1.1 (h g).1.2, b4_optOp_eq_of_enc (h g).2.1 (h g).2.2⟩, rfl, rfl⟩

/-- Packed coefficient stack `[pk(c_255), pk(c_254), ..., pk(c_0)]`. -/
def b4CoeffStack (coeffs : List EF3) : List ByteArray :=
  coeffs.reverse.map (fun e => encodeScriptNum (pack17 e))

private theorem b4CoeffStack_length (coeffs : List EF3) : (b4CoeffStack coeffs).length = coeffs.length := by
  simp [b4CoeffStack]

private theorem b4CoeffStack_getElem (coeffs : List EF3) (h256 : coeffs.length = 256) (k : Nat) (hk : k < 256) :
    (b4CoeffStack coeffs)[k]'(by rw [b4CoeffStack_length, h256]; exact hk) =
    encodeScriptNum (pack17 (coeffs.getD (255 - k) EF3.zero)) := by
  unfold b4CoeffStack
  rw [List.getElem_map, List.getElem_reverse]
  congr 2
  have hidx : coeffs.length - 1 - k < coeffs.length := by omega
  have h1 : coeffs.getD (255 - k) EF3.zero = coeffs[coeffs.length - 1 - k]'hidx := by
    rw [List.getD_eq_getElem?_getD, show 255 - k = coeffs.length - 1 - k by omega,
        List.getElem?_eq_getElem hidx, Option.getD_some]
  exact h1.symm

/-- Pure 32-term block accumulator for giant group `g` (terms `0 .. len-1`, `len ≤ 31`). -/
private def b4GroupAcc (coeffs : List EF3) (u : Int) (g : Nat) : Nat → Int → Int
  | 0, acc => acc
  | j + 1, acc =>
    b4GroupAcc coeffs u g j acc +
      pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero) * b4Pow u (j + 1)

private theorem b4GroupAcc_props (coeffs : List EF3)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (u : Int)
    (g : Nat) (hg : g < 8) :
    ∀ (k : Nat) (_hk : k ≤ 31) (acc0 : Int) (M0 : Nat),
      PackedBound M0 acc0 → M0 + 31 * (PNat * PNat) < 128 * 256 ^ 16 →
      PackedBound (M0 + k * (PNat * PNat)) (b4GroupAcc coeffs u g k acc0) ∧
      unpack17 (b4GroupAcc coeffs u g k acc0) =
        (List.range k).foldl (fun a j =>
          EF3.add a (EF3.scale (coeffs.getD (32 * g + 30 - j) EF3.zero) (b4Pow u (j + 1)))) (unpack17 acc0) := by
  intro k; induction k with
  | zero =>
    intro _ acc0 M0 hpb _
    simp only [b4GroupAcc, Nat.zero_mul, Nat.add_zero, List.range_zero, List.foldl_nil]
    exact ⟨hpb, trivial⟩
  | succ j ih =>
    intro hj acc0 M0 hpb hM0
    have ⟨hpbJ, hunpJ⟩ := ih (by omega) acc0 M0 hpb hM0
    have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hcJ := hCan (32 * g + 30 - j) (by omega)
    have htermPB : PackedBound (PNat * PNat) (pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero) * b4Pow u (j + 1)) :=
      b4_packedBound_mul_fp (pack17_packedBound _ hcJ) (b4Pow_canon u (j + 1))
    have hsm : (j + 1) * (PNat * PNat) = j * (PNat * PNat) + PNat * PNat := Nat.succ_mul j (PNat * PNat)
    have hPB' : PackedBound (M0 + (j + 1) * (PNat * PNat)) (b4GroupAcc coeffs u g (j + 1) acc0) := by
      simp only [b4GroupAcc, hsm, ← Nat.add_assoc]
      exact b4_packedBound_add hpbJ htermPB
    have hUnpTerm : unpack17 (pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero) * b4Pow u (j + 1)) =
        EF3.scale (coeffs.getD (32 * g + 30 - j) EF3.zero) (b4Pow u (j + 1)) := by
      rw [b4_unpack17_mul_fp (pack17_packedBound _ hcJ) (b4Pow_canon u (j + 1)) (by unfold PNat; decide),
          b4_unpack17_pack17 hcJ]
    have hUnp' : unpack17 (b4GroupAcc coeffs u g (j + 1) acc0) =
        EF3.add (unpack17 (b4GroupAcc coeffs u g j acc0))
          (EF3.scale (coeffs.getD (32 * g + 30 - j) EF3.zero) (b4Pow u (j + 1))) := by
      simp only [b4GroupAcc]
      have hle31 : j * (PNat * PNat) + PNat * PNat ≤ 31 * (PNat * PNat) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (PNat * PNat) hj
      rw [b4_unpack17_add hpbJ htermPB (by omega), hUnpTerm]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hUnp', hunpJ]
    exact ⟨hPB', rfl⟩

private theorem b4Fn2_group_macs (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (coeffs : List EF3) (h256 : coeffs.length = 256)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (u : Int)
    (g : Nat) (hg : g < 8) (acc0 : Int) (M0 : Nat) (hpb0 : PackedBound M0 acc0)
    (hM0 : M0 + 31 * (PNat * PNat) < 128 * 256 ^ 16) (rest alt : List ByteArray) :
    ∀ k (_hk : k ≤ 31),
      RunsTo (6 * k)
        { ops := m2v2B4FnOps_2, ip := b4GroupMacStart g, codeSep := cs,
          stack := encodeScriptNum acc0 :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2B4FnOps_2, ip := b4GroupMacStart g + 6 * k, codeSep := cs,
          stack := encodeScriptNum (b4GroupAcc coeffs u g k acc0) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro k; induction k with
  | zero => intro _; simp only [Nat.mul_zero, Nat.add_zero, b4GroupAcc]; exact runsTo_refl _
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have ⟨hpbJ, _⟩ := b4GroupAcc_props coeffs hCan u g hg j (by omega) acc0 M0 hpb0 hM0
    have hcJ := hCan (32 * g + 30 - j) (by omega)
    have htermPB := b4_packedBound_mul_fp (pack17_packedBound _ hcJ) (b4Pow_canon u (j + 1))
    have hpbNext := b4_packedBound_add hpbJ htermPB
    have hle31 : j * (PNat * PNat) + PNat * PNat ≤ 31 * (PNat * PNat) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (PNat * PNat) hj
    have hlt128J : M0 + j * (PNat * PNat) ≤ 128 * 256 ^ 16 := by omega
    have hlt128Next : M0 + j * (PNat * PNat) + PNat * PNat ≤ 128 * 256 ^ 16 := by omega
    have hlt128T : PNat * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
    have hfitAcc : FitsNum (b4GroupAcc coeffs u g j acc0) := packedBound_fitsNum hlt128J hpbJ
    have hfitC : FitsNum (pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero)) :=
      packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ hcJ)
    have hfitU : FitsNum (b4Pow u (j + 1)) := b4Pow_fits u (j + 1)
    have hfitTerm : FitsNum (pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero) * b4Pow u (j + 1)) :=
      packedBound_fitsNum hlt128T htermPB
    have hfitNext : FitsNum (b4GroupAcc coeffs u g j acc0 + pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero) * b4Pow u (j + 1)) :=
      packedBound_fitsNum hlt128Next hpbNext
    have hipB : b4GroupMacStart g + 6 * j + 6 ≤ 1771 := by
      unfold b4GroupMacStart; split <;> omega
    have hop : ∀ r (hr : r < 6),
        m2v2B4FnOps_2[b4GroupMacStart g + 6 * j + r]'(by rw [m2v2B4FnOps_2_size]; omega) =
        b4MacStepOp g j r := fun r hr =>
      b4Fn2_op_of_get (by omega) (b4Fn2_mac_ops_match ⟨g, hg⟩ ⟨j, by omega⟩ ⟨r, hr⟩)
    let baseStk := b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest
    have hpickC : (encodeScriptNum (b4GroupAcc coeffs u g j acc0) :: baseStk)[256 - 32 * g + 2 + j]? =
        some (encodeScriptNum (pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero))) := by
      have hidx : 256 - 32 * g + 2 + j = (256 - 32 * g + 1 + j) + 1 := by omega
      rw [hidx, List.getElem?_cons_succ]
      dsimp only [baseStk]
      rw [List.append_assoc, List.getElem?_append_right (by rw [b4PowStack_length]; omega)]
      rw [b4PowStack_length, List.getElem?_append_left (by rw [b4CoeffStack_length, h256]; omega)]
      rw [List.getElem?_eq_getElem (by rw [b4CoeffStack_length, h256]; omega),
          b4CoeffStack_getElem coeffs h256 _ (by omega),
          show 255 - (256 - 32 * g + 1 + j - 32) = 32 * g + 30 - j by omega]
    have hpickU : (encodeScriptNum (pack17 (coeffs.getD (32 * g + 30 - j) EF3.zero)) ::
        encodeScriptNum (b4GroupAcc coeffs u g j acc0) :: baseStk)[33 - j]? =
        some (encodeScriptNum (b4Pow u (j + 1))) := by
      have hidx : 33 - j = (31 - j) + 1 + 1 := by omega
      rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_succ]
      dsimp only [baseStk]
      rw [List.append_assoc, List.getElem?_append_left (by rw [b4PowStack_length]; omega)]
      rw [List.getElem?_eq_getElem (by rw [b4PowStack_length]; omega),
          b4PowStack_getElem u 32 (31 - j) (by omega)]
      congr 3; omega
    have hstep : RunsTo 6
        { ops := m2v2B4FnOps_2, ip := b4GroupMacStart g + 6 * j, codeSep := cs,
          stack := encodeScriptNum (b4GroupAcc coeffs u g j acc0) :: baseStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2B4FnOps_2, ip := b4GroupMacStart g + 6 * (j + 1), codeSep := cs,
          stack := encodeScriptNum (b4GroupAcc coeffs u g (j + 1) acc0) :: baseStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+0))))) = 6)
      apply rt_b4_pushNat hcfg hact (n := 256 - 32 * g + 2 + j) (by omega) (by omega)
        (by rw [m2v2B4FnOps_2_size]; omega) (by simpa [b4MacStepOp] using hop 0 (by decide))
      apply rt_pick hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
        (by simpa only [Nat.add_assoc, b4MacStepOp] using hop 1 (by decide))
        (fitsNum_small (256 - 32 * g + 2 + j) (by omega)) hpickC
      apply rt_b4_pushNat hcfg hact (n := 33 - j) (by omega) (by omega)
        (by rw [m2v2B4FnOps_2_size]; omega) (by simpa only [Nat.add_assoc, b4MacStepOp] using hop 2 (by decide))
      apply rt_pick hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
        (by simpa only [Nat.add_assoc, b4MacStepOp] using hop 3 (by decide))
        (fitsNum_small (33 - j) (by omega)) hpickU
      apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
        (by simpa only [Nat.add_assoc, b4MacStepOp] using hop 4 (by decide)) hfitC hfitU hfitTerm
      apply rt_add hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
        (by simpa only [Nat.add_assoc, b4MacStepOp] using hop 5 (by decide)) hfitAcc hfitTerm hfitNext
      rw [show b4GroupMacStart g + 6 * j + 1 + 1 + 1 + 1 + 1 + 1 = b4GroupMacStart g + 6 * (j + 1) by omega]
      exact runsTo_refl _
    exact rt_cast_cost (by omega) (runsTo_trans hprev hstep)

/-- Pure mathematical evaluation of giant block `g ∈ 0..7` (`32` terms):
    `∑_{j=0}^{31} coeffs[32*g + 31 - j] * u^j`. -/
private def b4BlockVal (coeffs : List EF3) (u : Int) (g : Nat) : EF3 :=
  (List.range 31).foldl (fun a j =>
    EF3.add a (EF3.scale (coeffs.getD (32 * g + 30 - j) EF3.zero) (b4Pow u (j + 1))))
    (coeffs.getD (32 * g + 31) EF3.zero)

/-- Pure Horner combination of the first `k` giant blocks (`k = 1 .. 8`). -/
private def b4HornerBlocks (coeffs : List EF3) (u : Int) : Nat → EF3
  | 0 => EF3.zero
  | g + 1 =>
    if g = 0 then b4BlockVal coeffs u 0
    else
      (List.range 31).foldl (fun a j =>
        EF3.add a (EF3.scale (coeffs.getD (32 * g + 30 - j) EF3.zero) (b4Pow u (j + 1))))
        (EF3.add (EF3.scale (b4HornerBlocks coeffs u g) (b4Pow u 32)) (coeffs.getD (32 * g + 31) EF3.zero))

private theorem b4_ef3_canon_add (a b : EF3) : (EF3.add a b).canonical := by
  unfold EF3.add fAdd EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem b4_ef3_canon_scale (a : EF3) (s : Int) : (EF3.scale a s).canonical := by
  unfold EF3.scale fMul EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

private theorem b4HornerBlocks_canon (coeffs : List EF3) (u : Int) (g : Nat) (hg : 1 ≤ g) :
    (b4HornerBlocks coeffs u g).canonical := by
  cases g with
  | zero => omega
  | succ m =>
    have hfold : ∀ (n : Nat) (a0 : EF3) (f : Nat → EF3),
        1 ≤ n → ((List.range n).foldl (fun a j => EF3.add a (f j)) a0).canonical := by
      intro n a0 f hn; cases n with
      | zero => omega
      | succ n' => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact b4_ef3_canon_add _ _
    unfold b4HornerBlocks; split
    · exact hfold 31 _ _ (by decide)
    · exact hfold 31 _ _ (by decide)

private theorem b4Fn2_group0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob4Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (coeffs : List EF3) (h256 : coeffs.length = 256)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (u : Int)
    (rest alt : List ByteArray) :
    RunsTo 213
      { ops := m2v2B4FnOps_2, ip := 188, codeSep := cs,
        stack := b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 378, codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u 1)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk1 : fnLookup fn (encodeScriptNum 1) = some m2v2FnBody_47 := by
    rw [show (1 : Int) = Int.ofNat 1 from rfl,
        encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl]
    exact m2v2FnLookup_of_hasBlob4Table htbl (by decide) (by decide) (by decide) (by decide) m2v2FnLookup_47
  have hpick31 : (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest)[256]? =
      some (encodeScriptNum (pack17 (coeffs.getD 31 EF3.zero))) := by
    rw [List.append_assoc, List.getElem?_append_right (by rw [b4PowStack_length]; decide), b4PowStack_length,
        List.getElem?_append_left (by rw [b4CoeffStack_length, h256]; decide),
        List.getElem?_eq_getElem (by rw [b4CoeffStack_length, h256]; decide),
        b4CoeffStack_getElem coeffs h256 224 (by decide)]
  have hPre2 : RunsTo 2
      { ops := m2v2B4FnOps_2, ip := 188, codeSep := cs,
        stack := b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 190, codeSep := cs,
        stack := encodeScriptNum (pack17 (coeffs.getD 31 EF3.zero)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1 + (1 + 0) = 2)
    apply rt_b4_pushNat hcfg hact (n := 256) (by decide) (by decide)
      (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) b4Fn2_hdr0_ops_match.1)
    apply rt_pick hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by decide) b4Fn2_hdr0_ops_match.2) (fitsNum_small 256 (by decide)) hpick31
    exact runsTo_refl _
  have hc31 := hCan 31 (by decide)
  have hpb0 := pack17_packedBound _ hc31
  have hM0 : PNat + 31 * (PNat * PNat) < 128 * 256 ^ 16 := by unfold PNat; decide
  have hMacs := b4Fn2_group_macs tx idx cfg hcfg fn cs ctrl hact coeffs h256 hCan u 0 (by decide)
    (pack17 (coeffs.getD 31 EF3.zero)) PNat hpb0 hM0 rest alt 31 (Nat.le_refl 31)
  have ⟨hpbF, hunpF⟩ := b4GroupAcc_props coeffs hCan u 0 (by decide) 31 (Nat.le_refl 31)
    (pack17 (coeffs.getD 31 EF3.zero)) PNat hpb0 hM0
  rw [b4_unpack17_pack17 hc31] at hunpF
  rcases hpbF with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunpX : unpack17 (b4GroupAcc coeffs u 0 31 (pack17 (coeffs.getD 31 EF3.zero))) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hxEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hEqH : b4HornerBlocks coeffs u 1 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [← hunpX, hunpF]; rfl
  have hCanon : RunsTo 25
      { ops := m2v2B4FnOps_2, ip := 376, codeSep := cs,
        stack := encodeScriptNum (b4GroupAcc coeffs u 0 31 (pack17 (coeffs.getD 31 EF3.zero))) ::
                 (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 378, codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u 1)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hxEq, hEqH]
    apply rt_cast_cost (by decide : 1 + (1 + 23 + 0) = 25)
    apply rt_smallInt 1 hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by decide) (show b4Fn2Get? 376 = some (.opSmallInt 1) from (b4Fn2_endG_ops_match.1 ⟨0, by decide⟩).1))
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by decide) (show b4Fn2Get? 377 = some .opInvoke from (b4Fn2_endG_ops_match.1 ⟨0, by decide⟩).2))
      hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, Nat.lt_trans hx0 hM0, Nat.lt_trans hx1 hM0, Nat.lt_trans hx2 hM0, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre2 hMacs) hCanon)

private theorem b4Fn2_group_step (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob4Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (coeffs : List EF3) (h256 : coeffs.length = 256)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (u : Int)
    (g : Nat) (hg1 : 1 ≤ g) (hg6 : g ≤ 6) (rest alt : List ByteArray) :
    RunsTo 216
      { ops := m2v2B4FnOps_2, ip := 185 + 193 * g, codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u g)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 185 + 193 * (g + 1), codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u (g + 1))) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk1 : fnLookup fn (encodeScriptNum 1) = some m2v2FnBody_47 := by
    rw [show (1 : Int) = Int.ofNat 1 from rfl,
        encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl]
    exact m2v2FnLookup_of_hasBlob4Table htbl (by decide) (by decide) (by decide) (by decide) m2v2FnLookup_47
  have hprevC := b4HornerBlocks_canon coeffs u g hg1
  have hcTop := hCan (32 * g + 31) (by omega)
  have hpbPrev := pack17_packedBound _ hprevC
  have hpbMul := b4_packedBound_mul_fp hpbPrev (b4Pow_canon u 32)
  have hpbTop := pack17_packedBound _ hcTop
  have hpbInit := b4_packedBound_add hpbMul hpbTop
  let acc0 := pack17 (b4HornerBlocks coeffs u g) * b4Pow u 32 + pack17 (coeffs.getD (32 * g + 31) EF3.zero)
  have hM0 : (PNat * PNat + PNat) + 31 * (PNat * PNat) < 128 * 256 ^ 16 := by unfold PNat; decide
  have hfitPrev := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hpbPrev
  have hfitU32 := b4Pow_fits u 32
  have hfitMul := packedBound_fitsNum (M := PNat * PNat) (by unfold PNat; decide) hpbMul
  have hfitTop := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hpbTop
  have hfitInit := packedBound_fitsNum (M := PNat * PNat + PNat) (by unfold PNat; decide) hpbInit
  have hhdr := b4Fn2_hdrG_ops_match ⟨g - 1, by omega⟩
  have hgEq : g - 1 + 1 = g := by omega
  rw [hgEq] at hhdr
  have hpickTop : (encodeScriptNum (pack17 (b4HornerBlocks coeffs u g) * b4Pow u 32) ::
      (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest))[256 - 32 * g + 1]? =
      some (encodeScriptNum (pack17 (coeffs.getD (32 * g + 31) EF3.zero))) := by
    rw [show 256 - 32 * g + 1 = (256 - 32 * g) + 1 by omega, List.getElem?_cons_succ,
        List.append_assoc, List.getElem?_append_right (by rw [b4PowStack_length]; omega), b4PowStack_length,
        List.getElem?_append_left (by rw [b4CoeffStack_length, h256]; omega),
        List.getElem?_eq_getElem (by rw [b4CoeffStack_length, h256]; omega),
        b4CoeffStack_getElem coeffs h256 _ (by omega),
        show 255 - (256 - 32 * g - 32) = 32 * g + 31 by omega]
  have hPre5 : RunsTo 5
      { ops := m2v2B4FnOps_2, ip := 185 + 193 * g, codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u g)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := b4GroupMacStart g, codeSep := cs,
        stack := encodeScriptNum acc0 :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+0)))) = 5)
    have hstkHead : b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest =
        encodeScriptNum (b4Pow u 32) :: (b4PowStack u 31 ++ b4CoeffStack coeffs ++ rest) := rfl
    rw [hstkHead]
    apply rt_over hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by omega) hhdr.1)
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by omega) hhdr.2.1) hfitPrev hfitU32 hfitMul
    rw [← hstkHead]
    apply rt_b4_pushNat hcfg hact (n := 256 - 32 * g + 1) (by omega) (by omega)
      (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by omega) hhdr.2.2.1)
    apply rt_pick hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by omega) hhdr.2.2.2.1) (fitsNum_small (256 - 32 * g + 1) (by omega)) hpickTop
    apply rt_add hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by omega) hhdr.2.2.2.2) hfitMul hfitTop hfitInit
    rw [show 185 + 193 * g + 1 + 1 + 1 + 1 + 1 = b4GroupMacStart g by unfold b4GroupMacStart; split <;> omega]
    exact runsTo_refl _
  have hMacs := b4Fn2_group_macs tx idx cfg hcfg fn cs ctrl hact coeffs h256 hCan u g (by omega)
    acc0 (PNat * PNat + PNat) hpbInit hM0 rest alt 31 (Nat.le_refl 31)
  have ⟨hpbF, hunpF⟩ := b4GroupAcc_props coeffs hCan u g (by omega) 31 (Nat.le_refl 31)
    acc0 (PNat * PNat + PNat) hpbInit hM0
  have hunpInit : unpack17 acc0 =
      EF3.add (EF3.scale (b4HornerBlocks coeffs u g) (b4Pow u 32)) (coeffs.getD (32 * g + 31) EF3.zero) := by
    dsimp only [acc0]
    rw [b4_unpack17_add hpbMul hpbTop (by unfold PNat; decide),
        b4_unpack17_mul_fp hpbPrev (b4Pow_canon u 32) (by unfold PNat; decide),
        b4_unpack17_pack17 hprevC, b4_unpack17_pack17 hcTop]
  rw [hunpInit] at hunpF
  rcases hpbF with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunpX : unpack17 (b4GroupAcc coeffs u g 31 acc0) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hxEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hend := b4Fn2_endG_ops_match.1 ⟨g, by omega⟩
  have hEqH : b4HornerBlocks coeffs u (g + 1) = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [← hunpX, hunpF]
    conv => lhs; unfold b4HornerBlocks
    rw [ite_eq_right (by omega)]
  have hCanon : RunsTo 25
      { ops := m2v2B4FnOps_2, ip := b4GroupMacStart g + 186, codeSep := cs,
        stack := encodeScriptNum (b4GroupAcc coeffs u g 31 acc0) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 185 + 193 * (g + 1), codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u (g + 1))) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hxEq, hEqH]
    apply rt_cast_cost (by decide : 1 + (1 + 23 + 0) = 25)
    apply rt_smallInt 1 hact (by rw [m2v2B4FnOps_2_size]; unfold b4GroupMacStart; split <;> omega)
      (b4Fn2_op_of_get (by unfold b4GroupMacStart; split <;> omega) hend.1)
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by rw [m2v2B4FnOps_2_size]; unfold b4GroupMacStart; split <;> omega)
      (b4Fn2_op_of_get (by unfold b4GroupMacStart; split <;> omega) (by rw [show b4GroupMacStart g + 186 + 1 = b4GroupMacStart g + 187 by omega]; exact hend.2))
      hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, Nat.lt_trans hx0 hM0, Nat.lt_trans hx1 hM0, Nat.lt_trans hx2 hM0, rfl, rfl⟩
    rw [show b4GroupMacStart g + 186 + 1 + 1 = 185 + 193 * (g + 1) by unfold b4GroupMacStart; split <;> omega]
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre5 hMacs) hCanon)

private theorem b4Fn2_group7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Blob4Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (coeffs : List EF3) (h256 : coeffs.length = 256)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (u : Int)
    (rest alt : List ByteArray) :
    RunsTo 212
      { ops := m2v2B4FnOps_2, ip := 1536, codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u 7)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1729, codeSep := cs,
        stack := encodeScriptNum (b4HornerBlocks coeffs u 8).c2 ::
                 encodeScriptNum (b4HornerBlocks coeffs u 8).c1 ::
                 encodeScriptNum (b4HornerBlocks coeffs u 8).c0 ::
                 (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk6 : fnLookup fn (encodeScriptNum 6) = some m2v2FnBody_52 := by
    rw [show (6 : Int) = Int.ofNat 6 from rfl,
        encodeScriptNum_of_pos_bytes 6 [0x06] (ByteArray.mk #[0x06]) (by decide) (by decide) rfl (by omega) rfl]
    exact m2v2FnLookup_of_hasBlob4Table htbl (by decide) (by decide) (by decide) (by decide) m2v2FnLookup_52
  have hprevC := b4HornerBlocks_canon coeffs u 7 (by decide)
  have hcTop := hCan 255 (by decide)
  have hpbPrev := pack17_packedBound _ hprevC
  have hpbMul := b4_packedBound_mul_fp hpbPrev (b4Pow_canon u 32)
  have hpbTop := pack17_packedBound _ hcTop
  have hpbInit := b4_packedBound_add hpbMul hpbTop
  let acc0 := pack17 (b4HornerBlocks coeffs u 7) * b4Pow u 32 + pack17 (coeffs.getD 255 EF3.zero)
  have hM0 : (PNat * PNat + PNat) + 31 * (PNat * PNat) < 128 * 256 ^ 16 := by unfold PNat; decide
  have hfitPrev := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hpbPrev
  have hfitU32 := b4Pow_fits u 32
  have hfitMul := packedBound_fitsNum (M := PNat * PNat) (by unfold PNat; decide) hpbMul
  have hfitTop := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hpbTop
  have hfitInit := packedBound_fitsNum (M := PNat * PNat + PNat) (by unfold PNat; decide) hpbInit
  have hhdr := b4Fn2_hdrG_ops_match ⟨6, by decide⟩
  have hpickTop : (encodeScriptNum (pack17 (b4HornerBlocks coeffs u 7) * b4Pow u 32) ::
      (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest))[33]? =
      some (encodeScriptNum (pack17 (coeffs.getD 255 EF3.zero))) := by
    rw [List.getElem?_cons_succ, List.append_assoc,
        List.getElem?_append_right (by rw [b4PowStack_length]; decide), b4PowStack_length,
        List.getElem?_append_left (by rw [b4CoeffStack_length, h256]; decide),
        List.getElem?_eq_getElem (by rw [b4CoeffStack_length, h256]; decide),
        b4CoeffStack_getElem coeffs h256 0 (by decide)]
  have hPre5 : RunsTo 5
      { ops := m2v2B4FnOps_2, ip := 1536, codeSep := cs,
        stack := encodeScriptNum (pack17 (b4HornerBlocks coeffs u 7)) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1541, codeSep := cs,
        stack := encodeScriptNum acc0 :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+0)))) = 5)
    have hstkHead : b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest =
        encodeScriptNum (b4Pow u 32) :: (b4PowStack u 31 ++ b4CoeffStack coeffs ++ rest) := rfl
    rw [hstkHead]
    apply rt_over hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) hhdr.1)
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) hhdr.2.1) hfitPrev hfitU32 hfitMul
    rw [← hstkHead]
    apply rt_b4_pushNat hcfg hact (n := 33) (by decide) (by decide)
      (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) hhdr.2.2.1)
    apply rt_pick hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by decide) hhdr.2.2.2.1) (fitsNum_small 33 (by decide)) hpickTop
    apply rt_add hcfg hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by decide) hhdr.2.2.2.2) hfitMul hfitTop hfitInit
    exact runsTo_refl _
  have hMacs := b4Fn2_group_macs tx idx cfg hcfg fn cs ctrl hact coeffs h256 hCan u 7 (by decide)
    acc0 (PNat * PNat + PNat) hpbInit hM0 rest alt 31 (Nat.le_refl 31)
  have hms7 : b4GroupMacStart 7 = 1541 := rfl
  rw [hms7] at hMacs
  have ⟨hpbF, hunpF⟩ := b4GroupAcc_props coeffs hCan u 7 (by decide) 31 (Nat.le_refl 31)
    acc0 (PNat * PNat + PNat) hpbInit hM0
  have hunpInit : unpack17 acc0 =
      EF3.add (EF3.scale (b4HornerBlocks coeffs u 7) (b4Pow u 32)) (coeffs.getD 255 EF3.zero) := by
    dsimp only [acc0]
    rw [b4_unpack17_add hpbMul hpbTop (by unfold PNat; decide),
        b4_unpack17_mul_fp hpbPrev (b4Pow_canon u 32) (by unfold PNat; decide),
        b4_unpack17_pack17 hprevC, b4_unpack17_pack17 hcTop]
  rw [hunpInit] at hunpF
  rcases hpbF with ⟨x0, x1, x2, hx0, hx1, hx2, hxEq⟩
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hunpX : unpack17 (b4GroupAcc coeffs u 7 31 acc0) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [hxEq]; exact unpack17_of_packed (by omega) (by omega) (by omega)
  have hEqH : b4HornerBlocks coeffs u 8 = ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    rw [← hunpX, hunpF]
    conv => lhs; unfold b4HornerBlocks
    rw [ite_eq_right (by decide)]
  have hUnpk : RunsTo 21
      { ops := m2v2B4FnOps_2, ip := 1727, codeSep := cs,
        stack := encodeScriptNum (b4GroupAcc coeffs u 7 31 acc0) :: (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1729, codeSep := cs,
        stack := encodeScriptNum (b4HornerBlocks coeffs u 8).c2 ::
                 encodeScriptNum (b4HornerBlocks coeffs u 8).c1 ::
                 encodeScriptNum (b4HornerBlocks coeffs u 8).c0 ::
                 (b4PowStack u 32 ++ b4CoeffStack coeffs ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [hxEq, hEqH]
    apply rt_cast_cost (by decide : 1 + (1 + 19 + 0) = 21)
    apply rt_smallInt 6 hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) b4Fn2_endG_ops_match.2.1)
    apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by rw [m2v2B4FnOps_2_size]; omega)
      (b4Fn2_op_of_get (by decide) b4Fn2_endG_ops_match.2.2) hlk6 decode_m2v2FnBody_52
      ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, _, Nat.lt_trans hx0 hM0, Nat.lt_trans hx1 hM0, Nat.lt_trans hx2 hM0, rfl, rfl⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre5 hMacs) hUnpk)

private theorem b4Fn2_2drop_match : ∀ j : Fin 15, b4Fn2Get? (1752 + j.1) = some .op2Drop := by
  have h : ∀ j : Fin 15, (b4OptOpEnc (b4Fn2Get? (1752 + j.1))).isSome = true ∧
      b4OptOpEnc (b4Fn2Get? (1752 + j.1)) = b4OptOpEnc (some .op2Drop) := by decide
  exact fun j => b4_optOp_eq_of_enc (h j).1 (h j).2

private theorem b4Fn2_2drop_op (m : Nat) (hm : m < 15) :
    m2v2B4FnOps_2[1752 + m]'(by rw [m2v2B4FnOps_2_size]; omega) = .op2Drop :=
  b4Fn2_op_of_get (by omega) (b4Fn2_2drop_match ⟨m, hm⟩)

private theorem b4Fn2_drop15 (tx : Tx) (idx : Nat) (cfg : VmConfig)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (u : Int) (rStk alt : List ByteArray) :
    ∀ k (_hk : k ≤ 15),
      RunsTo k
        { ops := m2v2B4FnOps_2, ip := 1752, codeSep := cs, stack := b4PowStack u 30 ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2B4FnOps_2, ip := 1752 + k, codeSep := cs, stack := b4PowStack u (30 - 2 * k) ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro k; induction k with
  | zero => intro _; exact runsTo_refl _
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hstep : RunsTo 1
        { ops := m2v2B4FnOps_2, ip := 1752 + m, codeSep := cs, stack := b4PowStack u (30 - 2 * m) ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2B4FnOps_2, ip := 1752 + (m + 1), codeSep := cs, stack := b4PowStack u (30 - 2 * (m + 1)) ++ rStk,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have h2 : 30 - 2 * m = (30 - 2 * (m + 1)) + 2 := by omega
      have hstk : b4PowStack u (30 - 2 * m) ++ rStk =
          encodeScriptNum (b4Pow u (30 - 2 * (m + 1) + 2)) ::
          encodeScriptNum (b4Pow u (30 - 2 * (m + 1) + 1)) ::
          (b4PowStack u (30 - 2 * (m + 1)) ++ rStk) := by
        rw [h2]; rfl
      rw [hstk]
      apply rt_cast_cost (by decide : 1 + 0 = 1)
      apply rt_2drop hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_2drop_op m (by omega))
      rw [show 1752 + m + 1 = 1752 + (m + 1) by omega]
      exact runsTo_refl _
    exact rt_cast_cost (by omega) (runsTo_trans hprev hstep)

private theorem b4Fn2_phaseC (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (val : EF3) (u : Int) (rStk alt : List ByteArray) :
    RunsTo 42
      { ops := m2v2B4FnOps_2, ip := 1729, codeSep := cs,
        stack := encodeScriptNum val.c2 :: encodeScriptNum val.c1 :: encodeScriptNum val.c0 ::
                 (b4PowStack u 32 ++ rStk),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1771, codeSep := cs,
        stack := encodeScriptNum val.c2 :: encodeScriptNum val.c1 :: encodeScriptNum val.c0 ::
                 encodeScriptNum (b4Pow u 255) :: rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have htm64 : Int.tmod (b4Pow u 32 * b4Pow u 32) P = b4Pow u 64 := by
    rw [b4_tmod_eq_emod _ (Int.mul_nonneg (b4Pow_canon u 32).1 (b4Pow_canon u 32).1), b4Pow_add]
  have htm128 : Int.tmod (b4Pow u 64 * b4Pow u 64) P = b4Pow u 128 := by
    rw [b4_tmod_eq_emod _ (Int.mul_nonneg (b4Pow_canon u 64).1 (b4Pow_canon u 64).1), b4Pow_add]
  have htm192 : Int.tmod (b4Pow u 64 * b4Pow u 128) P = b4Pow u 192 := by
    rw [b4_tmod_eq_emod _ (Int.mul_nonneg (b4Pow_canon u 64).1 (b4Pow_canon u 128).1), b4Pow_add]
  have htm224 : Int.tmod (b4Pow u 32 * b4Pow u 192) P = b4Pow u 224 := by
    rw [b4_tmod_eq_emod _ (Int.mul_nonneg (b4Pow_canon u 32).1 (b4Pow_canon u 192).1), b4Pow_add]
  have htm255 : Int.tmod (b4Pow u 31 * b4Pow u 224) P = b4Pow u 255 := by
    rw [b4_tmod_eq_emod _ (Int.mul_nonneg (b4Pow_canon u 31).1 (b4Pow_canon u 224).1), b4Pow_add]
  have h23 : RunsTo 23
      { ops := m2v2B4FnOps_2, ip := 1729, codeSep := cs,
        stack := encodeScriptNum val.c2 :: encodeScriptNum val.c1 :: encodeScriptNum val.c0 ::
                 encodeScriptNum (b4Pow u 32) :: encodeScriptNum (b4Pow u 31) :: (b4PowStack u 30 ++ rStk),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1752, codeSep := cs,
        stack := b4PowStack u 30 ++ rStk,
        altStack := encodeScriptNum (b4Pow u 255) :: encodeScriptNum val.c0 :: encodeScriptNum val.c1 :: encodeScriptNum val.c2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))) = 23)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_toAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_dup hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_dup hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4Pow_fits u 32) (b4Pow_fits u 32) (b4_mul_fp_fits _ _ (b4Pow_canon u 32) (b4Pow_canon u 32))
    apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl) (by decide) (by decide); rw [m2v2_enc_P]
    apply rt_mod hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4_mul_fp_fits _ _ (b4Pow_canon u 32) (b4Pow_canon u 32)) m2v2_fitsNum_P (by decide)
      (by rw [htm64]; exact b4Pow_fits u 64)
    rw [htm64]
    apply rt_dup hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_dup hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4Pow_fits u 64) (b4Pow_fits u 64) (b4_mul_fp_fits _ _ (b4Pow_canon u 64) (b4Pow_canon u 64))
    apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl) (by decide) (by decide); rw [m2v2_enc_P]
    apply rt_mod hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4_mul_fp_fits _ _ (b4Pow_canon u 64) (b4Pow_canon u 64)) m2v2_fitsNum_P (by decide)
      (by rw [htm128]; exact b4Pow_fits u 128)
    rw [htm128]
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4Pow_fits u 64) (b4Pow_fits u 128) (b4_mul_fp_fits _ _ (b4Pow_canon u 64) (b4Pow_canon u 128))
    apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl) (by decide) (by decide); rw [m2v2_enc_P]
    apply rt_mod hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4_mul_fp_fits _ _ (b4Pow_canon u 64) (b4Pow_canon u 128)) m2v2_fitsNum_P (by decide)
      (by rw [htm192]; exact b4Pow_fits u 192)
    rw [htm192]
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4Pow_fits u 32) (b4Pow_fits u 192) (b4_mul_fp_fits _ _ (b4Pow_canon u 32) (b4Pow_canon u 192))
    apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl) (by decide) (by decide); rw [m2v2_enc_P]
    apply rt_mod hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4_mul_fp_fits _ _ (b4Pow_canon u 32) (b4Pow_canon u 192)) m2v2_fitsNum_P (by decide)
      (by rw [htm224]; exact b4Pow_fits u 224)
    rw [htm224]
    apply rt_mul hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4Pow_fits u 31) (b4Pow_fits u 224) (b4_mul_fp_fits _ _ (b4Pow_canon u 31) (b4Pow_canon u 224))
    apply rt_push (.direct 9) _ hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl) (by decide) (by decide); rw [m2v2_enc_P]
    apply rt_mod hcfg hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
      (b4_mul_fp_fits _ _ (b4Pow_canon u 31) (b4Pow_canon u 224)) m2v2_fitsNum_P (by decide)
      (by rw [htm255]; exact b4Pow_fits u 255)
    rw [htm255]
    apply rt_toAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    exact runsTo_refl _
  have hD := b4Fn2_drop15 tx idx cfg fn cs ctrl hact u rStk
    (encodeScriptNum (b4Pow u 255) :: encodeScriptNum val.c0 :: encodeScriptNum val.c1 :: encodeScriptNum val.c2 :: alt)
    15 (Nat.le_refl 15)
  rw [show 30 - 2 * 15 = 0 from rfl, show 1752 + 15 = 1767 from rfl] at hD
  dsimp only [b4PowStack, List.nil_append] at hD
  have hF4 : RunsTo 4
      { ops := m2v2B4FnOps_2, ip := 1767, codeSep := cs, stack := rStk,
        altStack := encodeScriptNum (b4Pow u 255) :: encodeScriptNum val.c0 :: encodeScriptNum val.c1 :: encodeScriptNum val.c2 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2B4FnOps_2, ip := 1771, codeSep := cs,
        stack := encodeScriptNum val.c2 :: encodeScriptNum val.c1 :: encodeScriptNum val.c0 ::
                 encodeScriptNum (b4Pow u 255) :: rStk,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+0))) = 4)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    apply rt_fromAlt hact (by rw [m2v2B4FnOps_2_size]; omega) (b4Fn2_op_of_get (by decide) rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans h23 hD) hF4)

/-! ### Algebraic Bridge: 32×8 BSGS Horner = `m2v2EvalFinalPoly256Spec coeffs.reverse u` -/

private theorem b4_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  cases a; cases b; cases c; unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  have hL : ∀ x y : Int, (x % P + y) % P = (x + y) % P := fun x y => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have hR : ∀ x y : Int, (x + y % P) % P = (x + y) % P := fun x y => by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  refine ⟨?_, ?_, ?_⟩ <;> (rw [hL, hR, Int.add_assoc])

private theorem b4_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  cases a; cases b; unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm]

private theorem b4_ef3_add_zero_left (a : EF3) (ha : a.canonical) : EF3.add EF3.zero a = a := by
  cases a; unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

private theorem b4_ef3_scale_one (a : EF3) (ha : a.canonical) : EF3.scale a 1 = a := by
  cases a; unfold EF3.scale fMul; simp only [Int.mul_one, EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

private theorem b4_ef3_scale_add (a b : EF3) (s : Int) :
    EF3.scale (EF3.add a b) s = EF3.add (EF3.scale a s) (EF3.scale b s) := by
  cases a; cases b; unfold EF3.scale EF3.add fAdd fMul; simp only [EF3.mk.injEq]
  have h1 : ∀ x y : Int, (x + y) % P * s % P = (x * s % P + y * s % P) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.add_mul, Int.add_emod]
  exact ⟨h1 _ _, h1 _ _, h1 _ _⟩

private theorem b4_ef3_scale_scale (a : EF3) (s1 s2 : Int) :
    EF3.scale (EF3.scale a s1) s2 = EF3.scale a ((s1 * s2) % P) := by
  cases a; unfold EF3.scale fMul; simp only [EF3.mk.injEq]
  have h1 : ∀ x : Int, x * s1 % P * s2 % P = x * (s1 * s2 % P) % P := fun x => by
    calc
      x * s1 % P * s2 % P = (x * s1 * s2) % P := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = (x * (s1 * s2)) % P := by rw [Int.mul_assoc]
      _ = x * (s1 * s2 % P) % P := by rw [Int.mul_emod x (s1 * s2 % P), Int.emod_emod, ← Int.mul_emod]
  exact ⟨h1 _, h1 _, h1 _⟩

private def b4EvalPrefix (coeffs : List EF3) (u : Int) (len : Nat) : EF3 :=
  (List.range len).foldl (fun acc k =>
    EF3.add acc (EF3.scale (coeffs.getD (len - 1 - k) EF3.zero) (b4Pow u k))) EF3.zero

private theorem b4EvalPrefix_shift (coeffs : List EF3) (u : Int) (len : Nat) (s : Nat) :
    EF3.scale (b4EvalPrefix coeffs u len) (b4Pow u s) =
      (List.range len).foldl (fun acc k =>
        EF3.add acc (EF3.scale (coeffs.getD (len - 1 - k) EF3.zero) (b4Pow u (k + s)))) EF3.zero := by
  have hgen : ∀ (m : Nat) (a0 : EF3) (f : Nat → EF3),
      EF3.scale ((List.range m).foldl (fun acc k => EF3.add acc (EF3.scale (f k) (b4Pow u k))) a0) (b4Pow u s) =
      (List.range m).foldl (fun acc k => EF3.add acc (EF3.scale (f k) (b4Pow u (k + s)))) (EF3.scale a0 (b4Pow u s)) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m' ih =>
      intro a0 f
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [b4_ef3_scale_add, ih, b4_ef3_scale_scale, b4Pow_add]
  have h0 : EF3.scale EF3.zero (b4Pow u s) = EF3.zero := by
    unfold EF3.scale EF3.zero fMul; simp only [Int.zero_mul, Int.zero_emod]
  unfold b4EvalPrefix; rw [hgen, h0]

private theorem b4BlockVal_eq_sum (coeffs : List EF3) (u : Int) (g : Nat)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (hg : g < 8) (a0 : EF3) :
    (List.range 31).foldl (fun a j =>
      EF3.add a (EF3.scale (coeffs.getD (32 * g + 30 - j) EF3.zero) (b4Pow u (j + 1))))
      (EF3.add a0 (coeffs.getD (32 * g + 31) EF3.zero)) =
    (List.range 32).foldl (fun a j =>
      EF3.add a (EF3.scale (coeffs.getD (32 * g + 31 - j) EF3.zero) (b4Pow u j))) a0 := by
  have h32 : List.range 32 = 0 :: (List.range 31).map (· + 1) := by decide
  rw [h32, List.foldl_cons, List.foldl_map]
  simp only [Nat.sub_zero, b4Pow, b4_ef3_scale_one _ (hCan (32 * g + 31) (by omega))]
  congr 1; funext a j
  rw [show 32 * g + 31 - (j + 1) = 32 * g + 30 - j by omega]

private theorem b4HornerBlocks_eq_prefix (coeffs : List EF3) (u : Int)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) :
    ∀ k (_hk1 : 1 ≤ k) (_hk8 : k ≤ 8),
      b4HornerBlocks coeffs u k = b4EvalPrefix coeffs u (32 * k) := by
  intro k; induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hm8
    cases m with
    | zero =>
      unfold b4HornerBlocks b4BlockVal b4EvalPrefix
      simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.mul_one]
      have h0 := b4BlockVal_eq_sum coeffs u 0 hCan (by decide) EF3.zero
      rw [b4_ef3_add_zero_left _ (hCan 31 (by decide))] at h0
      simpa only [Nat.mul_zero, Nat.zero_add] using h0
    | succ m' =>
      let g := m' + 1
      have hprev : b4HornerBlocks coeffs u g = b4EvalPrefix coeffs u (32 * g) := ih (by omega) (by omega)
      have hsc := b4EvalPrefix_shift coeffs u (32 * g) 32
      change (if g = 0 then _ else _) = b4EvalPrefix coeffs u (32 * (g + 1))
      rw [ite_eq_right (by omega), hprev]
      have hblock := b4BlockVal_eq_sum coeffs u g hCan (by omega)
        (EF3.scale (b4EvalPrefix coeffs u (32 * g)) (b4Pow u 32))
      rw [hblock, hsc]
      have hfoldAdd : ∀ (l : List Nat) (f : Nat → EF3) (a b : EF3),
          l.foldl (fun acc k => EF3.add acc (f k)) (EF3.add a b) =
          EF3.add a (l.foldl (fun acc k => EF3.add acc (f k)) b) := by
        intro l; induction l with
        | nil => intros; rfl
        | cons x xs ihx =>
          intro f a b; simp only [List.foldl_cons, b4_ef3_add_assoc, ihx]
      have hfoldSwap : ∀ (l1 l2 : List Nat) (f1 f2 : Nat → EF3),
          l2.foldl (fun acc k => EF3.add acc (f2 k)) (l1.foldl (fun acc k => EF3.add acc (f1 k)) EF3.zero) =
          l1.foldl (fun acc k => EF3.add acc (f1 k)) (l2.foldl (fun acc k => EF3.add acc (f2 k)) EF3.zero) := by
        intro l1 l2 f1 f2
        have h1 : ∀ (l : List Nat) (f : Nat → EF3) (x : EF3), x.canonical →
            l.foldl (fun acc k => EF3.add acc (f k)) x =
            EF3.add x (l.foldl (fun acc k => EF3.add acc (f k)) EF3.zero) := by
          intro l f x hx
          have := hfoldAdd l f x EF3.zero
          have hx0 : EF3.add x EF3.zero = x := by
            rw [b4_ef3_add_comm, b4_ef3_add_zero_left x hx]
          rwa [hx0] at this
        have hzC : EF3.zero.canonical :=
          ⟨⟨by decide, pGoldilocks_pos⟩, ⟨by decide, pGoldilocks_pos⟩, ⟨by decide, pGoldilocks_pos⟩⟩
        have hfoldC : ∀ (l : List Nat) (f : Nat → EF3) (a0 : EF3),
            a0.canonical → (l.foldl (fun acc k => EF3.add acc (f k)) a0).canonical := by
          intro l f; induction l with
          | nil => exact fun _ h => h
          | cons _ _ ih => exact fun _ _ => ih _ (b4_ef3_canon_add _ _)
        rw [h1 l2 f2 _ (hfoldC l1 f1 EF3.zero hzC), h1 l1 f1 _ (hfoldC l2 f2 EF3.zero hzC), b4_ef3_add_comm]
      have hsw := hfoldSwap (List.range (32 * g)) (List.range 32)
        (fun k => (coeffs.getD (32 * g - 1 - k) EF3.zero).scale (b4Pow u (k + 32)))
        (fun j => (coeffs.getD (32 * g + 31 - j) EF3.zero).scale (b4Pow u j))
      rw [hsw]
      unfold b4EvalPrefix
      rw [show 32 * (g + 1) = 32 + 32 * g by omega, List.range_add, List.foldl_append, List.foldl_map]
      have hf1 : (fun a j => EF3.add a ((coeffs.getD (32 + 32 * g - 1 - j) EF3.zero).scale (b4Pow u j))) =
          (fun a j => EF3.add a ((coeffs.getD (32 * g + 31 - j) EF3.zero).scale (b4Pow u j))) := by
        funext a j; rw [show 32 + 32 * g - 1 - j = 32 * g + 31 - j by omega]
      have hf2 : (fun a k => EF3.add a ((coeffs.getD (32 + 32 * g - 1 - (32 + k)) EF3.zero).scale (b4Pow u (32 + k)))) =
          (fun a k => EF3.add a ((coeffs.getD (32 * g - 1 - k) EF3.zero).scale (b4Pow u (k + 32)))) := by
        funext a k; rw [show 32 + 32 * g - 1 - (32 + k) = 32 * g - 1 - k by omega, Nat.add_comm 32 k]
      rw [hf1, hf2]

theorem b4Fn2_bsgs_eq_spec (coeffs : List EF3) (h256 : coeffs.length = 256)
    (hCan : ∀ i < 256, (coeffs.getD i EF3.zero).canonical) (u : Int) (hu : FpCanon u) :
    b4HornerBlocks coeffs u 8 = m2v2EvalFinalPoly256Spec coeffs.reverse u := by
  rw [b4HornerBlocks_eq_prefix coeffs u hCan 8 (by decide) (by decide)]
  unfold b4EvalPrefix m2v2EvalFinalPoly256Spec
  have hfpU : fpMod u = u := by
    unfold fpMod
    rw [Int.emod_eq_of_lt hu.1 hu.2, Int.add_emod_right, Int.emod_eq_of_lt hu.1 hu.2]
  have hrev : ∀ k < 256, coeffs.reverse.getD k EF3.zero = coeffs.getD (255 - k) EF3.zero := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp [h256]; omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some, List.getElem_reverse]
    congr 1; omega
  have hgen : ∀ n (hn : n ≤ 256),
      (List.range n).foldl (fun (acc : EF3 × Int) i =>
        (EF3.add acc.1 (EF3.scale (coeffs.reverse.getD i EF3.zero) acc.2), (acc.2 * fpMod u) % P)) (EF3.zero, 1) =
      ((List.range n).foldl (fun acc k =>
        EF3.add acc (EF3.scale (coeffs.getD (255 - k) EF3.zero) (b4Pow u k))) EF3.zero, b4Pow u n) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), hfpU, hrev m (by omega)]
      rfl
  have h256eq : 32 * 8 = 256 := rfl
  have hsub : ∀ k : Nat, 32 * 8 - 1 - k = 255 - k := fun k => by omega
  have hmain := (congrArg Prod.fst (hgen 256 (Nat.le_refl 256))).symm
  rw [h256eq]
  simpa only [show 256 - 1 = 255 from rfl] using hmain

/-- **100% Separate-Spec Certification of `blob4` `fn2` (`EVAL_FINAL_POLY_256`, `id = 0x26`, 1,771 ops, cost `1951`):**
    evaluates the degree-255 univariate polynomial `m2v2EvalFinalPoly256Spec coeffs.reverse u` via
    32×8 BSGS, computes `u^255 mod P`, and preserves all 256 packed coefficients on the stack. -/
theorem cert_m2v2_b4Fn2_EVAL_FINAL_POLY_256 :
    FnSpec m2v2B4FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob4Table fn ∧ cost = 1951 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (coeffs : List EF3) (u : Int) (rest : List ByteArray),
        coeffs.length = 256 ∧
        (∀ i < 256, (coeffs.getD i EF3.zero).canonical) ∧
        FpCanon u ∧
        sin = encodeScriptNum u :: (b4CoeffStack coeffs ++ rest) ∧
        let val := m2v2EvalFinalPoly256Spec coeffs.reverse u
        sout = encodeScriptNum val.c2 :: encodeScriptNum val.c1 :: encodeScriptNum val.c0 ::
               encodeScriptNum (b4Pow u 255) :: (b4CoeffStack coeffs ++ rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, coeffs, u, rest, h256, hCan, hu, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rw [m2v2B4FnOps_2_size]
  have hA := b4Fn2_phaseA tx idx cfg hcfg fnOut cs ctrl hact u hu (b4CoeffStack coeffs ++ rest) altOut
  rw [← List.append_assoc] at hA
  have hG0 := b4Fn2_group0 tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u rest altOut
  have hG1 := b4Fn2_group_step tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u 1 (by decide) (by decide) rest altOut
  have hG2 := b4Fn2_group_step tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u 2 (by decide) (by decide) rest altOut
  have hG3 := b4Fn2_group_step tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u 3 (by decide) (by decide) rest altOut
  have hG4 := b4Fn2_group_step tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u 4 (by decide) (by decide) rest altOut
  have hG5 := b4Fn2_group_step tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u 5 (by decide) (by decide) rest altOut
  have hG6 := b4Fn2_group_step tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u 6 (by decide) (by decide) rest altOut
  have hG7 := b4Fn2_group7 tx idx cfg hcfg fnOut htbl cs ctrl hact coeffs h256 hCan u rest altOut
  have hC := b4Fn2_phaseC tx idx cfg hcfg fnOut cs ctrl hact (b4HornerBlocks coeffs u 8) u (b4CoeffStack coeffs ++ rest) altOut
  rw [← List.append_assoc] at hC
  have hAll := runsTo_trans hA (runsTo_trans hG0 (runsTo_trans hG1 (runsTo_trans hG2
    (runsTo_trans hG3 (runsTo_trans hG4 (runsTo_trans hG5 (runsTo_trans hG6 (runsTo_trans hG7 hC))))))))
  rw [b4Fn2_bsgs_eq_spec coeffs h256 hCan u hu] at hAll
  exact rt_cast_cost (by decide) hAll

end CashVM.WhirM2Blake3V2Cert
