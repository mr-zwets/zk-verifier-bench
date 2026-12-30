/-
  Plonky3D28CertQuery.lean
  ========================
  100% pure-kernel Hoare certification of `fn[2]` (`id=0x4b`, `VERIFY_SINGLE_QUERY`,
  712 B, 500 ops, 6 loops, 0 ifs) in shipped `d28-p2-1tx-cap5/code/blob1.hex`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

import CashVM.Plonky3D28CertFriDeepC
import CashVM.Plonky3D28CertTranscript

namespace CashVM.Plonky3D28Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Local Helpers & Encoded Constants -/

private theorem p3_fn2_lt (ip : Nat) (h : ip < 500) : ip < p3FnOps_2.size := by
  rw [p3FnOps_2_size]; exact h

private theorem p3q_get_eq {ops : Array Opcode} {i j : Nat} (heq : i = j)
    (hi : i < ops.size) (hj : j < ops.size) (op : Opcode) (h : ops[j]'hj = op) : ops[i]'hi = op := by
  subst heq; exact h

private theorem p3q_fits_nat (n : Nat) (h : n < 256 ^ 16) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 16 (by decide) h

private theorem p3q_fits_of_bounds {x : Int} (hlo : -(256 ^ 17 : Int) < x) (hhi : x < (256 ^ 17 : Int)) :
    FitsNum x := fitsNum_of_natAbs_lt x 17 (by decide) (by omega)

private theorem p3q_canon_fits {x : Int} (h : FpCanon x) : FitsNum x :=
  fitsNum_of_nonneg_lt h.1 h.2 (by unfold P pGoldilocks; decide)

private theorem p3q_fpMul_canon {a b : Int} : FpCanon (fpMul a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3q_fpSub_canon {a b : Int} : FpCanon (fpSub a b) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3q_modP_canon {x : Int} : FpCanon (x % P) :=
  ⟨Int.emod_nonneg _ (by unfold P pGoldilocks; decide),
   Int.emod_lt_of_pos _ (by unfold P pGoldilocks; decide)⟩

private theorem p3q_mul_canon_fits {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum (a * b) ∧ 0 ≤ a * b := by
  have hPpos : (0 : Int) < P := by unfold P pGoldilocks; decide
  have hlt : a * b < P * P :=
    Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (by have := hb.2; omega) ha.1)
      (Int.mul_lt_mul_of_pos_right ha.2 hPpos)
  exact ⟨fitsNum_of_nonneg_lt (Int.mul_nonneg ha.1 hb.1) hlt (by unfold P pGoldilocks; decide),
         Int.mul_nonneg ha.1 hb.1⟩

private theorem p3q_ef3_fits {a : P3EF3} (ha : a.canonical) :
    FitsNum a.c0 ∧ FitsNum a.c1 ∧ FitsNum a.c2 :=
  ⟨p3q_canon_fits ha.1, p3q_canon_fits ha.2.1, p3q_canon_fits ha.2.2⟩

private theorem p3q_get_mid {α : Type} (pre tbl post : List α) (k : Nat) (v : α)
    (h : tbl[k]? = some v) : (pre ++ tbl ++ post)[pre.length + k]? = some v := by
  rw [List.append_assoc]
  induction pre with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, List.nil_append]
    rw [List.getElem?_append_left (by
      cases hlt : Nat.decLt k tbl.length with
      | isTrue ht => exact ht
      | isFalse hf =>
        have hnone : tbl[k]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hf)
        rw [hnone] at h; cases h)]
    exact h
  | cons a t ih => simpa [Nat.succ_add] using ih

private theorem p3q_rem_last (pre : List ByteArray) (x : ByteArray) :
    removeAt pre.length (pre ++ [x]) = some (x, pre) := by
  induction pre with
  | nil => rfl
  | cons a t ih => simp only [List.length_cons, List.cons_append, removeAt, ih]

private theorem p3q_rem_app (l1 l2 : List ByteArray) (k : Nat) (x : ByteArray) (l2' : List ByteArray)
    (h : removeAt k l2 = some (x, l2')) : removeAt (l1.length + k) (l1 ++ l2) = some (x, l1 ++ l2') := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simp only [List.length_cons, List.cons_append, Nat.succ_add, removeAt, ih]

private theorem p3q_not_succ_toBool (n : Nat) :
    toBool (encodeScriptNum (if (Int.ofNat (n + 1) == 0) = true then 1 else 0)) = false := by
  have h : (Int.ofNat (n + 1) == 0) = false := beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [h]; exact toBool_zero_false

private theorem p3q_rshift4_nat (n : Nat) :
    Int.fdiv (Int.ofNat n) (Int.ofNat (2 ^ 4)) = Int.ofNat (n / 16) := by
  rw [Int.fdiv_eq_ediv]; simp only [Int.ofNat_eq_natCast]; omega

private theorem p3q_tmod16_nat (n : Nat) :
    Int.tmod (Int.ofNat n) (Int.ofNat 16) = Int.ofNat (n % 16) := by
  rfl

private theorem p3q_sub_nat {a b : Nat} (h : b ≤ a) :
    (Int.ofNat a - Int.ofNat b : Int) = Int.ofNat (a - b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3q_add_nat (a b : Nat) :
    (Int.ofNat a + Int.ofNat b : Int) = Int.ofNat (a + b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3q_mul_nat (a b : Nat) :
    (Int.ofNat a * Int.ofNat b : Int) = Int.ofNat (a * b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3q_enc_4 : encodeScriptNum (Int.ofNat 4) = p3FnId_97 :=
  encodeScriptNum_of_pos_bytes 4 [0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3q_enc_11 : encodeScriptNum (Int.ofNat 11) = p3FnId_69 :=
  encodeScriptNum_of_pos_bytes 11 [0x0b] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3q_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_18 : ByteArray.mk #[0x12] = encodeScriptNum (Int.ofNat 18) :=
  (encodeScriptNum_of_pos_bytes 18 [0x12] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_26 : ByteArray.mk #[0x1a] = encodeScriptNum (Int.ofNat 26) :=
  (encodeScriptNum_of_pos_bytes 26 [0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_29 : ByteArray.mk #[0x1d] = encodeScriptNum (Int.ofNat 29) :=
  (encodeScriptNum_of_pos_bytes 29 [0x1d] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_31 : ByteArray.mk #[0x1f] = encodeScriptNum (Int.ofNat 31) :=
  (encodeScriptNum_of_pos_bytes 31 [0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_40 : ByteArray.mk #[0x28] = encodeScriptNum (Int.ofNat 40) :=
  (encodeScriptNum_of_pos_bytes 40 [0x28] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_52 : ByteArray.mk #[0x34] = encodeScriptNum (Int.ofNat 52) :=
  (encodeScriptNum_of_pos_bytes 52 [0x34] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_64 : ByteArray.mk #[0x40] = encodeScriptNum (Int.ofNat 64) :=
  (encodeScriptNum_of_pos_bytes 64 [0x40] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_68 : ByteArray.mk #[0x44] = encodeScriptNum (Int.ofNat 68) :=
  (encodeScriptNum_of_pos_bytes 68 [0x44] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_69 : ByteArray.mk #[0x45] = encodeScriptNum (Int.ofNat 69) :=
  (encodeScriptNum_of_pos_bytes 69 [0x45] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_74 : ByteArray.mk #[0x4a] = encodeScriptNum (Int.ofNat 74) :=
  (encodeScriptNum_of_pos_bytes 74 [0x4a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_75 : ByteArray.mk #[0x4b] = encodeScriptNum (Int.ofNat 75) :=
  (encodeScriptNum_of_pos_bytes 75 [0x4b] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_78 : ByteArray.mk #[0x4e] = encodeScriptNum (Int.ofNat 78) :=
  (encodeScriptNum_of_pos_bytes 78 [0x4e] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_85 : ByteArray.mk #[0x55] = encodeScriptNum (Int.ofNat 85) :=
  (encodeScriptNum_of_pos_bytes 85 [0x55] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_101 : ByteArray.mk #[0x65] = encodeScriptNum (Int.ofNat 101) :=
  (encodeScriptNum_of_pos_bytes 101 [0x65] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_108 : ByteArray.mk #[0x6c] = encodeScriptNum (Int.ofNat 108) :=
  (encodeScriptNum_of_pos_bytes 108 [0x6c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_117 : ByteArray.mk #[0x75] = encodeScriptNum (Int.ofNat 117) :=
  (encodeScriptNum_of_pos_bytes 117 [0x75] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_132 : ByteArray.mk #[0x84, 0x00] = encodeScriptNum (Int.ofNat 132) :=
  (encodeScriptNum_of_pos_bytes 132 [0x84] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_160 : ByteArray.mk #[0xa0, 0x00] = encodeScriptNum (Int.ofNat 160) :=
  (encodeScriptNum_of_pos_bytes 160 [0xa0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_176 : ByteArray.mk #[0xb0, 0x00] = encodeScriptNum (Int.ofNat 176) :=
  (encodeScriptNum_of_pos_bytes 176 [0xb0] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_204 : ByteArray.mk #[0xcc, 0x00] = encodeScriptNum (Int.ofNat 204) :=
  (encodeScriptNum_of_pos_bytes 204 [0xcc] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_225 : ByteArray.mk #[0xe1, 0x00] = encodeScriptNum (Int.ofNat 225) :=
  (encodeScriptNum_of_pos_bytes 225 [0xe1] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_233 : ByteArray.mk #[0xe9, 0x00] = encodeScriptNum (Int.ofNat 233) :=
  (encodeScriptNum_of_pos_bytes 233 [0xe9] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_238 : ByteArray.mk #[0xee, 0x00] = encodeScriptNum (Int.ofNat 238) :=
  (encodeScriptNum_of_pos_bytes 238 [0xee] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_241 : ByteArray.mk #[0xf1, 0x00] = encodeScriptNum (Int.ofNat 241) :=
  (encodeScriptNum_of_pos_bytes 241 [0xf1] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_245 : ByteArray.mk #[0xf5, 0x00] = encodeScriptNum (Int.ofNat 245) :=
  (encodeScriptNum_of_pos_bytes 245 [0xf5] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_249 : ByteArray.mk #[0xf9, 0x00] = encodeScriptNum (Int.ofNat 249) :=
  (encodeScriptNum_of_pos_bytes 249 [0xf9] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_256 : ByteArray.mk #[0x00, 0x01] = encodeScriptNum (Int.ofNat 256) :=
  (encodeScriptNum_of_pos_bytes 256 [0x00, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_260 : ByteArray.mk #[0x04, 0x01] = encodeScriptNum (Int.ofNat 260) :=
  (encodeScriptNum_of_pos_bytes 260 [0x04, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_360 : ByteArray.mk #[0x68, 0x01] = encodeScriptNum (Int.ofNat 360) :=
  (encodeScriptNum_of_pos_bytes 360 [0x68, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_376 : ByteArray.mk #[0x78, 0x01] = encodeScriptNum (Int.ofNat 376) :=
  (encodeScriptNum_of_pos_bytes 376 [0x78, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_512 : ByteArray.mk #[0x00, 0x02] = encodeScriptNum (Int.ofNat 512) :=
  (encodeScriptNum_of_pos_bytes 512 [0x00, 0x02] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_1024 : ByteArray.mk #[0x00, 0x04] = encodeScriptNum (Int.ofNat 1024) :=
  (encodeScriptNum_of_pos_bytes 1024 [0x00, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_1136 : ByteArray.mk #[0x70, 0x04] = encodeScriptNum (Int.ofNat 1136) :=
  (encodeScriptNum_of_pos_bytes 1136 [0x70, 0x04] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_2048 : ByteArray.mk #[0x00, 0x08] = encodeScriptNum (Int.ofNat 2048) :=
  (encodeScriptNum_of_pos_bytes 2048 [0x00, 0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum (Int.ofNat 3072) :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_3312 : ByteArray.mk #[0xf0, 0x0c] = encodeScriptNum (Int.ofNat 3312) :=
  (encodeScriptNum_of_pos_bytes 3312 [0xf0, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_524288 : ByteArray.mk #[0x00, 0x00, 0x08] = encodeScriptNum (Int.ofNat 524288) :=
  (encodeScriptNum_of_pos_bytes 524288 [0x00, 0x00, 0x08] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3q_enc_P : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
  (encodeScriptNum_of_pos_bytes 18446744069414584321 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-! ## Pure Mathematical Loop Specifications for `fn[2]` -/

/-- Unpack `n` 64-byte blocks by taking 48B (6 u64s) and skipping 16B padding (`ip=116..128`). -/
def p3Fn2Unpack64Aux (n : Nat) (bs : ByteArray) (acc : List ByteArray) : List ByteArray :=
  match n with
  | 0 => acc
  | k + 1 =>
    p3Fn2Unpack64Aux k ((bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size) (p3UnpackU64Push (bs.extract 0 48) 6 acc)

/-- Unpack `n` 64-byte blocks by taking 48B (6 u64s) and skipping 16B padding (`ip=116..128`). -/
abbrev p3Fn2Unpack64 (bs : ByteArray) (n : Nat) (acc : List ByteArray) : List ByteArray :=
  p3Fn2Unpack64Aux n bs acc

private theorem p3Fn2Unpack64_succ (bs : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Fn2Unpack64 bs (k + 1) acc =
      p3Fn2Unpack64 ((bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size) k
        (p3UnpackU64Push (bs.extract 0 48) 6 acc) := rfl

/-- Unpack `n` 18-byte limbs via `bin2num % P` (`ip=204..214`). -/
def p3Fn2Unpack18 : ByteArray → Nat → List ByteArray → List ByteArray
  | _, 0, acc => acc
  | bs, k + 1, acc =>
    p3Fn2Unpack18 (bs.extract 18 bs.size) k (encodeScriptNum (decodeScriptNum (bs.extract 0 18) % P) :: acc)

private theorem p3Fn2Unpack18_succ (bs : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Fn2Unpack18 bs (k + 1) acc =
      p3Fn2Unpack18 (bs.extract 18 bs.size) k (encodeScriptNum (decodeScriptNum (bs.extract 0 18) % P) :: acc) := by
  conv => lhs; unfold p3Fn2Unpack18

def p3Fn2Unpack18Nonneg : Nat → ByteArray → Prop
  | 0, _ => True
  | k + 1, bs => 0 ≤ decodeScriptNum (bs.extract 0 18) ∧ p3Fn2Unpack18Nonneg k (bs.extract 18 bs.size)

/-- Drop `step` bytes `n` times via repeated `extract`. -/
def p3Fn2Drop (step : Nat) : Nat → ByteArray → ByteArray
  | 0, bs => bs
  | k + 1, bs => p3Fn2Drop step k (bs.extract step bs.size)

private theorem p3Fn2Drop_size (step n : Nat) (bs : ByteArray) (h : step * n ≤ bs.size) :
    (p3Fn2Drop step n bs).size = bs.size - step * n := by
  induction n generalizing bs with
  | zero => change bs.size = bs.size - step * 0; omega
  | succ k ih =>
    change (p3Fn2Drop step k (bs.extract step bs.size)).size = bs.size - step * (k + 1)
    have hstep : step ≤ bs.size := by
      have : step * 1 ≤ step * (k + 1) := Nat.mul_le_mul_left step (Nat.succ_pos k)
      omega
    have h1 : (bs.extract step bs.size).size = bs.size - step := by
      rw [ba_size_extract _ _ _ (by omega)]; omega
    have h2 : step * k ≤ (bs.extract step bs.size).size := by
      rw [h1]; have : step * k + step = step * (k + 1) := by rw [Nat.mul_succ]
      omega
    rw [ih (bs.extract step bs.size) h2, h1]
    have : step * k + step = step * (k + 1) := by rw [Nat.mul_succ]
    omega

/-- Build `n` consecutive powers via `fn[60]` (`ip=396..404`). -/
def p3Fn2PowChain : Nat → Int → Int → List ByteArray → List ByteArray
  | 0, _, _, acc => acc
  | k + 1, a, b, acc => p3Fn2PowChain k (fpMul a b) b (encodeScriptNum a :: acc)

/-- Top power produced after `n` iterations of `fn[60]` (`ip=396..404`). -/
def p3Fn2PowTop : Nat → Int → Int → Int
  | 0, a, _ => a
  | k + 1, a, b => p3Fn2PowTop k (fpMul a b) b

private theorem p3Fn2PowTop_canon (n : Nat) (a b : Int) (ha : FpCanon a) :
    FpCanon (p3Fn2PowTop n a b) := by
  induction n generalizing a with
  | zero => exact ha
  | succ k ih => exact ih (fpMul a b) p3q_fpMul_canon

private theorem p3Fn2Unpack18_6 (bs : ByteArray) (acc : List ByteArray) :
    p3Fn2Unpack18 bs 6 acc =
      encodeScriptNum (decodeScriptNum ((p3Fn2Drop 18 5 bs).extract 0 18) % P) ::
      encodeScriptNum (decodeScriptNum ((p3Fn2Drop 18 4 bs).extract 0 18) % P) ::
      encodeScriptNum (decodeScriptNum ((p3Fn2Drop 18 3 bs).extract 0 18) % P) ::
      encodeScriptNum (decodeScriptNum ((p3Fn2Drop 18 2 bs).extract 0 18) % P) ::
      encodeScriptNum (decodeScriptNum ((p3Fn2Drop 18 1 bs).extract 0 18) % P) ::
      encodeScriptNum (decodeScriptNum ((p3Fn2Drop 18 0 bs).extract 0 18) % P) :: acc := rfl

private theorem p3Pack26Push_16 (bs : ByteArray) (acc : List ByteArray) :
    p3Pack26Push bs 16 acc =
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 15 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 14 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 13 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 12 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 11 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 10 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 9 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 8 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 7 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 6 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 5 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 4 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 3 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 2 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 1 bs).extract 0 24)) ::
      encodeScriptNum (p3Pack26Block ((p3Fn2Drop 24 0 bs).extract 0 24)) :: acc := rfl

/-- Split `17 * (n + 1)` bytes into `n + 1` 17-byte chunks (`ip=427..433`). -/
def p3Fn2Split17 : ByteArray → Nat → List ByteArray → List ByteArray
  | bs, 0, acc => bs :: acc
  | bs, k + 1, acc => p3Fn2Split17 (bs.extract 17 bs.size) k (bs.extract 0 17 :: acc)

private theorem p3Fn2Split17_succ (bs : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Fn2Split17 bs (k + 1) acc = p3Fn2Split17 (bs.extract 17 bs.size) k (bs.extract 0 17 :: acc) := by
  conv => lhs; unfold p3Fn2Split17

private theorem p3Fn2Split17_11 (bs : ByteArray) (acc : List ByteArray) :
    p3Fn2Split17 bs 11 acc =
      p3Fn2Drop 17 11 bs ::
      (p3Fn2Drop 17 10 bs).extract 0 17 :: (p3Fn2Drop 17 9 bs).extract 0 17 ::
      (p3Fn2Drop 17 8 bs).extract 0 17 :: (p3Fn2Drop 17 7 bs).extract 0 17 ::
      (p3Fn2Drop 17 6 bs).extract 0 17 :: (p3Fn2Drop 17 5 bs).extract 0 17 ::
      (p3Fn2Drop 17 4 bs).extract 0 17 :: (p3Fn2Drop 17 3 bs).extract 0 17 ::
      (p3Fn2Drop 17 2 bs).extract 0 17 :: (p3Fn2Drop 17 1 bs).extract 0 17 ::
      (p3Fn2Drop 17 0 bs).extract 0 17 :: acc := rfl

/-- Exact relational trace of the 74-iteration dot-product loop (`ip=141..155`). -/
inductive P3Fn2DotRun (tbl : List ByteArray) :
    Nat → Int → List ByteArray → Int → Prop where
  | nil {acc} : P3Fn2DotRun tbl 0 acc [] acc
  | cons {n acc xVal apVal accEnd} {xs : List ByteArray} :
      tbl[213 - n]? = some (encodeScriptNum apVal) →
      FitsNum acc → FitsNum xVal → FitsNum apVal →
      FitsNum (xVal * apVal) → FitsNum (xVal * apVal + acc) →
      P3Fn2DotRun tbl n (xVal * apVal + acc) xs accEnd →
      P3Fn2DotRun tbl (n + 1) acc (xs ++ [encodeScriptNum xVal]) accEnd

/-- Exact relational trace of the 31-iteration final-poly dot-product loop (`ip=411..423`). -/
inductive P3Fn2FinalDotRun (tbl : List ByteArray) :
    Nat → Int → List ByteArray → Int → Prop where
  | nil {acc} : P3Fn2FinalDotRun tbl 0 acc [] acc
  | cons {n acc pVal f1Val accEnd} {ps : List ByteArray} :
      tbl[30 - n]? = some (encodeScriptNum f1Val) →
      FitsNum acc → FitsNum pVal → FitsNum f1Val →
      FitsNum (pVal * f1Val) → FitsNum (pVal * f1Val + acc) →
      P3Fn2FinalDotRun tbl n (pVal * f1Val + acc) ps accEnd →
      P3Fn2FinalDotRun tbl (n + 1) acc (encodeScriptNum pVal :: ps) accEnd

private theorem p3q_unpackU64_len (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    (p3UnpackU64Push bs n r).length = n + r.length := by
  induction n generalizing bs r with
  | zero => change r.length = 0 + r.length; omega
  | succ k ih => change (p3UnpackU64Push _ k (_ :: r)).length = (k + 1) + r.length; rw [ih]; simp only [List.length_cons]; omega

private theorem p3q_unpackU64_split (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    p3UnpackU64Push bs n r = p3UnpackU64Push bs n [] ++ r := by
  have hgen : ∀ m x r1 r2, p3UnpackU64Push x m (r1 ++ r2) = p3UnpackU64Push x m r1 ++ r2 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro x r1 r2
      exact ih (x.extract 8 x.size) (encodeScriptNum (decodeScriptNum (x.extract 0 8 ++ zeroByte)) :: r1) r2
  exact hgen n bs [] r

private theorem p3q_unpack64_len (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    (p3Fn2Unpack64 bs n r).length = 6 * n + r.length := by
  induction n generalizing bs r with
  | zero => dsimp only [p3Fn2Unpack64, p3Fn2Unpack64Aux]; omega
  | succ k ih =>
    rw [p3Fn2Unpack64_succ, ih, p3q_unpackU64_len]; omega

private theorem p3q_unpack64_split (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    p3Fn2Unpack64 bs n r = p3Fn2Unpack64 bs n [] ++ r := by
  have hgen : ∀ m x r1 r2, p3Fn2Unpack64 x m (r1 ++ r2) = p3Fn2Unpack64 x m r1 ++ r2 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro x r1 r2
      rw [p3Fn2Unpack64_succ, p3Fn2Unpack64_succ, p3q_unpackU64_split, p3q_unpackU64_split 6 _ r1, ← List.append_assoc]
      exact ih _ _ r2
  exact hgen n bs [] r

private theorem p3q_powChain_split (n : Nat) (a b : Int) (r : List ByteArray) :
    p3Fn2PowChain n a b r = p3Fn2PowChain n a b [] ++ r := by
  have hgen : ∀ m a0 r1 r2, p3Fn2PowChain m a0 b (r1 ++ r2) = p3Fn2PowChain m a0 b r1 ++ r2 := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ k ih => intro a0 r1 r2; exact ih (fpMul a0 b) (encodeScriptNum a0 :: r1) r2
  exact hgen n a [] r

private theorem p3q_powChain_len (n : Nat) (a b : Int) (r : List ByteArray) :
    (p3Fn2PowChain n a b r).length = n + r.length := by
  induction n generalizing a r with
  | zero => change r.length = 0 + r.length; omega
  | succ k ih => change (p3Fn2PowChain k _ b (_ :: r)).length = (k + 1) + r.length; rw [ih]; simp only [List.length_cons]; omega

private theorem p3q_pack26_len (n : Nat) (bs : ByteArray) (r : List ByteArray) :
    (p3Pack26Push bs n r).length = n + r.length := by
  induction n generalizing bs r with
  | zero => change r.length = 0 + r.length; omega
  | succ k ih => change (p3Pack26Push _ k (_ :: r)).length = (k + 1) + r.length; rw [ih]; simp only [List.length_cons]; omega

private theorem p3q_dot_len {tbl n acc xs accEnd} (h : P3Fn2DotRun tbl n acc xs accEnd) :
    xs.length = n := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => simp [ih]

private theorem p3q_finalDot_len {tbl n acc ps accEnd} (h : P3Fn2FinalDotRun tbl n acc ps accEnd) :
    ps.length = n := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ih => simp [ih]

/-! ## The 6 Loop Lemmas for `fn[2]` -/

private theorem p3_fn2_loop1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (bs : ByteArray) (acc : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (hbs : bs.size = 64 * n) :
    RunsTo (74 * n)
      { ops := p3FnOps_2, ip := 117, codeSep := cs,
        stack := bs :: acc, altStack := alt, controlStack := .loop 116 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 129, codeSep := cs,
        stack := ByteArray.empty :: p3Fn2Unpack64 bs n acc, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 116 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing bs acc with
  | zero => omega
  | succ k ih =>
    have h48 : (bs.extract 0 48).size = 8 * 6 := by rw [ba_size_extract _ _ _ (by decide)]; omega
    have hrem : (bs.extract 48 bs.size).size = 64 * k + 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hnext : ((bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size).size = 64 * k := by
      rw [ba_size_extract _ _ _ (by omega)]; omega
    have hstep : RunsTo 73
        { ops := p3FnOps_2, ip := 117, codeSep := cs,
          stack := bs :: acc, altStack := alt, controlStack := .loop 116 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_2, ip := 128, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (64 * k) == 0) = true then 1 else 0) ::
                   (bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size ::
                   p3UnpackU64Push (bs.extract 0 48) 6 acc,
          altStack := alt, controlStack := .loop 116 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + ((1 + (2 + 10 * 6)) + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 73)
      apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 37 (by decide)) (by decide) (by decide)
      rw [p3q_enc_48]
      apply rt_split hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 38 (by decide)) (fitsNum_small 48 (by decide)) (by change 48 ≤ bs.size; omega)
      apply rt_toAlt hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 39 (by decide))
      apply rt_smallInt 11 hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 0 (by decide))
      rw [p3q_enc_11]
      apply rt_invoke cert_p3_fn69 hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 1 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
        ⟨hcfg, rfl, rfl, 6, bs.extract 0 48, acc, by decide, by decide, h48, rfl, rfl, rfl⟩
      apply rt_fromAlt hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 2 (by decide))
      apply rt_smallInt 16 hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 3 (by decide))
      apply rt_split hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 4 (by decide)) (fitsNum_small 16 (by decide)) (by change 16 ≤ (bs.extract 48 bs.size).size; omega)
      apply rt_nip hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 5 (by decide))
      apply rt_size hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 6 (by decide))
      rw [show ((bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size).data.size = 64 * k from hnext]
      apply rt_not hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 7 (by decide)) (p3q_fits_nat (64 * k) (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      have hempty : (bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size = ByteArray.empty :=
        p3_ba_eq_empty_of_size_zero hnext
      rw [hempty] at hstep
      apply rt_cast_cost (by omega : 73 + 1 = 74 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_2, ip := 128, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   ByteArray.empty :: p3UnpackU64Push (bs.extract 0 48) 6 acc,
          altStack := alt, controlStack := .loop 116 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        116 ctrl _ _ rfl hact (p3_fn2_lt 128 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c3 8 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have htb : toBool (encodeScriptNum (if (Int.ofNat (64 * (k' + 1)) == 0) = true then 1 else 0)) = false := by
        rw [show 64 * (k' + 1) = (64 * k' + 63) + 1 from by omega]; exact p3q_not_succ_toBool _
      apply rt_cast_cost (by omega : 73 + (1 + 74 * (k' + 1)) = 74 * (k' + 1 + 1))
      have hih := ih ((bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size)
        (p3UnpackU64Push (bs.extract 0 48) 6 acc) (by omega) (by omega) hnext
      rw [p3Fn2Unpack64_succ]
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_2, ip := 128, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (64 * (k' + 1)) == 0) = true then 1 else 0) ::
                     (bs.extract 48 bs.size).extract 16 (bs.extract 48 bs.size).size ::
                     p3UnpackU64Push (bs.extract 0 48) 6 acc,
            altStack := alt, controlStack := .loop 116 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          116 ctrl _ _ rfl hact (p3_fn2_lt 128 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c3 8 (by decide))) rfl rfl htb)
        hih)

private theorem p3_fn2_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (tbl post : List ByteArray) (inv : ByteArray) (mid8 : List ByteArray) (hmid8 : mid8.length = 8)
    (n : Nat) (acc : Int) (xs : List ByteArray) (accEnd : Int)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 74)
    (hrun : P3Fn2DotRun tbl n acc xs accEnd) :
    RunsTo (14 * n)
      { ops := p3FnOps_2, ip := 142, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum acc :: inv :: xs ++ mid8 ++ tbl ++ post,
        altStack := alt, controlStack := .loop 141 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 156, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum accEnd :: inv :: mid8 ++ tbl ++ post,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 141 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction hrun with
  | nil => omega
  | @cons k acc xVal apVal accEnd xs htap hfAcc hfX hfAp hfMul hfAdd hrest ih =>
    have hxsLen : xs.length = k := p3q_dot_len hrest
    have hrem : removeAt (k + 3) (encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv ::
          (xs ++ [encodeScriptNum xVal]) ++ mid8 ++ tbl ++ post) =
        some (encodeScriptNum xVal, encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv ::
          xs ++ mid8 ++ tbl ++ post) := by
      have h := p3q_rem_app (encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv :: xs)
        (encodeScriptNum xVal :: (mid8 ++ tbl ++ post)) 0 (encodeScriptNum xVal) (mid8 ++ tbl ++ post) rfl
      rw [show (encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv :: xs).length + 0 = k + 3 from by simp only [List.length_cons, hxsLen]] at h
      simpa [List.append_assoc] using h
    have hpick : (encodeScriptNum xVal :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv ::
          xs ++ mid8 ++ tbl ++ post)[225]? = some (encodeScriptNum apVal) := by
      have h := p3q_get_mid (encodeScriptNum xVal :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv :: xs ++ mid8)
        tbl post (213 - k) (encodeScriptNum apVal) htap
      rw [show (encodeScriptNum xVal :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv :: xs ++ mid8).length + (213 - k) = 225 from by
        simp only [List.length_cons, List.length_append, hxsLen, hmid8]; omega] at h
      simpa [List.append_assoc] using h
    have hstep : RunsTo 13
        { ops := p3FnOps_2, ip := 142, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv ::
                   (xs ++ [encodeScriptNum xVal]) ++ mid8 ++ tbl ++ post,
          altStack := alt, controlStack := .loop 141 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_2, ip := 155, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: encodeScriptNum (xVal * apVal + acc) :: inv ::
                   xs ++ mid8 ++ tbl ++ post,
          altStack := alt, controlStack := .loop 141 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) = 13)
      apply rt_dup hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 22 (by decide))
      apply rt_smallInt 2 hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 23 (by decide))
      apply rt_add hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 24 (by decide)) (p3q_fits_nat (k + 1) (by omega)) (fitsNum_small 2 (by decide)) (by rw [p3q_add_nat]; exact p3q_fits_nat (k + 1 + 2) (by omega))
      rw [p3q_add_nat]
      apply rt_roll hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 25 (by decide)) (p3q_fits_nat (k + 1 + 2) (by omega)) (item := encodeScriptNum xVal) (r' := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: inv :: xs ++ mid8 ++ tbl ++ post) hrem
      apply rt_push (.direct 2) (ByteArray.mk #[0xe1, 0x00]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 26 (by decide)) (by decide) (by decide)
      rw [p3q_enc_225]
      apply rt_pick hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 27 (by decide)) (fitsNum_small 225 (by decide)) (item := encodeScriptNum apVal) hpick
      apply rt_mul hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 28 (by decide)) hfX hfAp hfMul
      apply rt_rot hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 29 (by decide))
      apply rt_add hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 30 (by decide)) hfMul hfAcc hfAdd
      apply rt_swap hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 31 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 32 (by decide)) (p3q_fits_nat (k + 1) (by omega)) (by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3q_fits_nat k (by omega))
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 33 (by decide))
      apply rt_not hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 34 (by decide)) (p3q_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      cases hrest
      apply rt_cast_cost (by omega : 13 + 1 = 14 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_2, ip := 155, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: encodeScriptNum (xVal * apVal + acc) :: inv :: mid8 ++ tbl ++ post,
          altStack := alt, controlStack := .loop 141 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        141 ctrl _ _ rfl hact (p3_fn2_lt 155 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c3 35 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 13 + (1 + 14 * (k' + 1)) = 14 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_2, ip := 155, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: encodeScriptNum (xVal * apVal + acc) :: inv ::
                     xs ++ mid8 ++ tbl ++ post,
            altStack := alt, controlStack := .loop 141 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          141 ctrl _ _ rfl hact (p3_fn2_lt 155 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c3 35 (by decide))) rfl rfl (p3q_not_succ_toBool k'))
        (ih (by omega) (by omega)))

private theorem p3_fn2_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (bs : ByteArray) (acc : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (hbs : bs.size = 18 * n) (hnn : p3Fn2Unpack18Nonneg n bs) :
    RunsTo (10 * n)
      { ops := p3FnOps_2, ip := 205, codeSep := cs,
        stack := bs :: acc, altStack := alt, controlStack := .loop 204 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 215, codeSep := cs,
        stack := ByteArray.empty :: p3Fn2Unpack18 bs n acc, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 204 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing bs acc with
  | zero => omega
  | succ k ih =>
    rcases hnn with ⟨hnn0, hnnRest⟩
    have h18sz : (bs.extract 0 18).data.size = 18 := by
      change (bs.extract 0 18).size = 18; rw [ba_size_extract _ _ _ (by decide)]; omega
    have hrem : (bs.extract 18 bs.size).size = 18 * k := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hfitD : FitsNum (decodeScriptNum (bs.extract 0 18)) :=
      p3_fits_decode_le100 (bs.extract 0 18) (by omega)
    have hstep : RunsTo 9
        { ops := p3FnOps_2, ip := 205, codeSep := cs,
          stack := bs :: acc, altStack := alt, controlStack := .loop 204 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_2, ip := 214, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (18 * k) == 0) = true then 1 else 0) ::
                   bs.extract 18 bs.size :: encodeScriptNum (decodeScriptNum (bs.extract 0 18) % P) :: acc,
          altStack := alt, controlStack := .loop 204 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))) = 9)
      apply rt_push (.direct 1) (ByteArray.mk #[0x12]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 5 (by decide)) (by decide) (by decide)
      rw [p3q_enc_18]
      apply rt_split hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 6 (by decide)) (fitsNum_small 18 (by decide)) (by change 18 ≤ bs.size; omega)
      apply rt_swap hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 7 (by decide))
      apply rt_bin2num hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 8 (by decide)) (by omega) hfitD
      apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 9 (by decide)) (by decide) (by decide)
      rw [p3q_enc_P]
      apply rt_modP hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 10 (by decide)) hfitD hnn0
      apply rt_swap hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 11 (by decide))
      apply rt_size hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 12 (by decide))
      rw [show (bs.extract 18 bs.size).data.size = 18 * k from hrem]
      apply rt_not hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 13 (by decide)) (p3q_fits_nat (18 * k) (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      have hempty : bs.extract 18 bs.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hrem
      rw [hempty] at hstep
      apply rt_cast_cost (by omega : 9 + 1 = 10 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_2, ip := 214, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   ByteArray.empty :: encodeScriptNum (decodeScriptNum (bs.extract 0 18) % P) :: acc,
          altStack := alt, controlStack := .loop 204 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        204 ctrl _ _ rfl hact (p3_fn2_lt 214 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c5 14 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have htb : toBool (encodeScriptNum (if (Int.ofNat (18 * (k' + 1)) == 0) = true then 1 else 0)) = false := by
        rw [show 18 * (k' + 1) = (18 * k' + 17) + 1 from by omega]; exact p3q_not_succ_toBool _
      apply rt_cast_cost (by omega : 9 + (1 + 10 * (k' + 1)) = 10 * (k' + 1 + 1))
      have hih := ih (bs.extract 18 bs.size) (encodeScriptNum (decodeScriptNum (bs.extract 0 18) % P) :: acc)
        (by omega) (by omega) hrem hnnRest
      rw [p3Fn2Unpack18_succ]
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_2, ip := 214, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (18 * (k' + 1)) == 0) = true then 1 else 0) ::
                     bs.extract 18 bs.size :: encodeScriptNum (decodeScriptNum (bs.extract 0 18) % P) :: acc,
            altStack := alt, controlStack := .loop 204 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          204 ctrl _ _ rfl hact (p3_fn2_lt 214 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c5 14 (by decide))) rfl rfl htb)
        hih)

private theorem p3_fn2_loop4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (a b : Int) (acc : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (ha : FpCanon a) (hb : FpCanon b) :
    RunsTo (13 * n)
      { ops := p3FnOps_2, ip := 397, codeSep := cs,
        stack := encodeScriptNum b :: encodeScriptNum a :: acc,
        altStack := encodeScriptNum (Int.ofNat n) :: alt,
        controlStack := .loop 396 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 405, codeSep := cs,
        stack := encodeScriptNum b :: encodeScriptNum (p3Fn2PowTop n a b) :: p3Fn2PowChain n a b acc,
        altStack := encodeScriptNum 0 :: alt,
        controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 396 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing a acc with
  | zero => omega
  | succ k ih =>
    have hab := p3q_mul_canon_fits ha hb
    have hstep : RunsTo 12
        { ops := p3FnOps_2, ip := 397, codeSep := cs,
          stack := encodeScriptNum b :: encodeScriptNum a :: acc,
          altStack := encodeScriptNum (Int.ofNat (k + 1)) :: alt,
          controlStack := .loop 396 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_2, ip := 404, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum b :: encodeScriptNum (fpMul a b) :: encodeScriptNum a :: acc,
          altStack := encodeScriptNum (Int.ofNat k) :: alt,
          controlStack := .loop 396 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 5) + (1 + (1 + (1 + (1 + (1 + 0)))))) = 12)
      apply rt_push (.direct 1) p3FnId_60 hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 37 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn60 hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 38 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_60) decode_p3FnBody_60
        ⟨hcfg, rfl, rfl, rfl, a, b, acc, p3q_canon_fits ha, p3q_canon_fits hb, hab.1, hab.2, rfl, rfl⟩
      apply rt_fromAlt hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 39 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 0 (by decide)) (p3q_fits_nat (k + 1) (by omega)) (by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3q_fits_nat k (by omega))
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 1 (by decide))
      apply rt_toAlt hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 2 (by decide))
      apply rt_not hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 3 (by decide)) (p3q_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 12 + 1 = 13 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_2, ip := 404, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum b :: encodeScriptNum (fpMul a b) :: encodeScriptNum a :: acc,
          altStack := encodeScriptNum 0 :: alt, controlStack := .loop 396 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        396 ctrl _ _ rfl hact (p3_fn2_lt 404 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 4 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 12 + (1 + 13 * (k' + 1)) = 13 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_2, ip := 404, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum b :: encodeScriptNum (fpMul a b) :: encodeScriptNum a :: acc,
            altStack := encodeScriptNum (Int.ofNat (k' + 1)) :: alt, controlStack := .loop 396 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          396 ctrl _ _ rfl hact (p3_fn2_lt 404 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 4 (by decide))) rfl rfl (p3q_not_succ_toBool k'))
        (ih (fpMul a b) (encodeScriptNum a :: acc) (by omega) (by omega) p3q_fpMul_canon))

private theorem p3_fn2_loop5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (tbl post mid7 : List ByteArray) (hmid7 : mid7.length = 7)
    (n : Nat) (acc : Int) (ps : List ByteArray) (accEnd : Int)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 31)
    (hrun : P3Fn2FinalDotRun tbl n acc ps accEnd) :
    RunsTo (12 * n)
      { ops := p3FnOps_2, ip := 412, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: encodeScriptNum acc :: ps ++ mid7 ++ tbl ++ post,
        altStack := alt, controlStack := .loop 411 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 424, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum accEnd :: mid7 ++ tbl ++ post,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 411 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction hrun with
  | nil => omega
  | @cons k acc pVal f1Val accEnd ps htf1 hfAcc hfP hfF1 hfMul hfAdd hrest ih =>
    have hpsLen : ps.length = k := p3q_finalDot_len hrest
    have hpick : (encodeScriptNum pVal :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc ::
          ps ++ mid7 ++ tbl ++ post)[40]? = some (encodeScriptNum f1Val) := by
      have h := p3q_get_mid (encodeScriptNum pVal :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: ps ++ mid7)
        tbl post (30 - k) (encodeScriptNum f1Val) htf1
      rw [show (encodeScriptNum pVal :: encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc :: ps ++ mid7).length + (30 - k) = 40 from by
        simp only [List.length_cons, List.length_append, hpsLen, hmid7]; omega] at h
      simpa [List.append_assoc] using h
    have hstep : RunsTo 11
        { ops := p3FnOps_2, ip := 412, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: encodeScriptNum acc ::
                   (encodeScriptNum pVal :: ps) ++ mid7 ++ tbl ++ post,
          altStack := alt, controlStack := .loop 411 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_2, ip := 423, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: encodeScriptNum (pVal * f1Val + acc) ::
                   ps ++ mid7 ++ tbl ++ post,
          altStack := alt, controlStack := .loop 411 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))) = 11)
      apply rt_smallInt 2 hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 12 (by decide))
      apply rt_roll hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 13 (by decide)) (fitsNum_small 2 (by decide)) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x28]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 14 (by decide)) (by decide) (by decide)
      rw [p3q_enc_40]
      apply rt_pick hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 15 (by decide)) (fitsNum_small 40 (by decide)) (item := encodeScriptNum f1Val) hpick
      apply rt_mul hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 16 (by decide)) hfP hfF1 hfMul
      apply rt_rot hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 17 (by decide))
      apply rt_add hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 18 (by decide)) hfMul hfAcc hfAdd
      apply rt_swap hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 19 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 20 (by decide)) (p3q_fits_nat (k + 1) (by omega)) (by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3q_fits_nat k (by omega))
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 21 (by decide))
      apply rt_not hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 22 (by decide)) (p3q_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      cases hrest
      apply rt_cast_cost (by omega : 11 + 1 = 12 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_2, ip := 423, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: encodeScriptNum (pVal * f1Val + acc) :: mid7 ++ tbl ++ post,
          altStack := alt, controlStack := .loop 411 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        411 ctrl _ _ rfl hact (p3_fn2_lt 423 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 23 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 11 + (1 + 12 * (k' + 1)) = 12 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_2, ip := 423, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: encodeScriptNum (pVal * f1Val + acc) ::
                     ps ++ mid7 ++ tbl ++ post,
            altStack := alt, controlStack := .loop 411 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          411 ctrl _ _ rfl hact (p3_fn2_lt 423 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 23 (by decide))) rfl rfl (p3q_not_succ_toBool k'))
        (ih (by omega) (by omega)))

private theorem p3_fn2_loop6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (bs : ByteArray) (acc : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 32) (hbs : bs.size = 17 * (n + 1)) :
    RunsTo (6 * n)
      { ops := p3FnOps_2, ip := 428, codeSep := cs,
        stack := bs :: acc, altStack := alt, controlStack := .loop 427 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 434, codeSep := cs,
        stack := p3Fn2Split17 bs n acc, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 427 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing bs acc with
  | zero => omega
  | succ k ih =>
    have hrem : (bs.extract 17 bs.size).size = 17 * (k + 1) := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hstep : RunsTo 5
        { ops := p3FnOps_2, ip := 428, codeSep := cs,
          stack := bs :: acc, altStack := alt, controlStack := .loop 427 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_2, ip := 433, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat (17 * (k + 1)) = Int.ofNat 17)) ::
                   bs.extract 17 bs.size :: bs.extract 0 17 :: acc,
          altStack := alt, controlStack := .loop 427 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 28 (by decide)) (by decide) (by decide)
      rw [p3q_enc_17]
      apply rt_split hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 29 (by decide)) (fitsNum_small 17 (by decide)) (by change 17 ≤ bs.size; omega)
      apply rt_size hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 30 (by decide))
      rw [show (bs.extract 17 bs.size).data.size = 17 * (k + 1) from hrem]
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 31 (by decide)) (by decide) (by decide)
      rw [p3q_enc_17]
      apply rt_numEq hcfg hact1 (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 32 (by decide)) (p3q_fits_nat (17 * (k + 1)) (by omega)) (fitsNum_small 17 (by decide))
      exact runsTo_refl _
    cases k with
    | zero =>
      have htb : toBool (encodeBool (decide (Int.ofNat (17 * 1) = Int.ofNat 17))) = true := by decide
      apply rt_cast_cost (by omega : 5 + 1 = 6 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_2, ip := 433, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat (17 * 1) = Int.ofNat 17)) ::
                   bs.extract 17 bs.size :: bs.extract 0 17 :: acc,
          altStack := alt, controlStack := .loop 427 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        427 ctrl _ _ rfl hact (p3_fn2_lt 433 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 33 (by decide))) rfl rfl htb)
    | succ k' =>
      have hdecF : decide (Int.ofNat (17 * (k' + 1 + 1)) = Int.ofNat 17) = false :=
        decide_eq_false (by intro h; have := Int.ofNat.inj h; omega)
      have htb : toBool (encodeBool (decide (Int.ofNat (17 * (k' + 1 + 1)) = Int.ofNat 17))) = false := by
        rw [hdecF]; decide
      apply rt_cast_cost (by omega : 5 + (1 + 6 * (k' + 1)) = 6 * (k' + 1 + 1))
      have hih := ih (bs.extract 17 bs.size) (bs.extract 0 17 :: acc) (by omega) (by omega) hrem
      rw [p3Fn2Split17_succ]
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_2, ip := 433, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat (17 * (k' + 1 + 1)) = Int.ofNat 17)) ::
                     bs.extract 17 bs.size :: bs.extract 0 17 :: acc,
            altStack := alt, controlStack := .loop 427 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          427 ctrl _ _ rfl hact (p3_fn2_lt 433 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 33 (by decide))) rfl rfl htb)
        hih)

/-! ## Straight-Line Segment Lemmas for `fn[2]` (`seg0 .. seg10`) -/

private theorem p3_fn2_seg0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (q endQ qIdx : Nat) (t5 t4 t3 t2 t1 : Int)
    (tbl qBlobs : List ByteArray) (qBlob : ByteArray)
    (htblLen : tbl.length = 256) (hqLt : q < 17)
    (hqIdxLt : qIdx < 2 ^ 24) (hqbMax : qBlobs.length < 256 ^ 8) (hqbSz : qBlob.size = 3312)
    (htq : tbl[254 - q]? = some (encodeScriptNum (Int.ofNat qIdx)))
    (ht5 : tbl[127 - (qIdx / 16) % 16]? = some (encodeScriptNum t5))
    (ht4 : tbl[111 - (qIdx / 256) % 16]? = some (encodeScriptNum t4))
    (ht3 : tbl[95 - (qIdx / 4096) % 16]? = some (encodeScriptNum t3))
    (ht2 : tbl[79 - (qIdx / 65536) % 16]? = some (encodeScriptNum t2))
    (ht1 : tbl[63 - qIdx / 1048576]? = some (encodeScriptNum t1))
    (hct5 : FpCanon t5) (hct4 : FpCanon t4) (hct3 : FpCanon t3) (hct2 : FpCanon t2) (hct1 : FpCanon t1) :
    let gHi := fpMul (fpMul (fpMul (fpMul t5 t4) t3) t2) t1
    RunsTo 90
      { ops := p3FnOps_2, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) ::
                 tbl ++ (qBlobs ++ [qBlob]),
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 51, codeSep := cs,
        stack := encodeScriptNum gHi :: qBlob.extract 0 1136 :: encodeScriptNum (Int.ofNat qIdx) ::
                 encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := qBlob.extract 1136 qBlob.size :: alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let p1 := fpMul t5 t4
  let p2 := fpMul p1 t3
  let p3 := fpMul p2 t2
  let gHi := fpMul p3 t1
  have hp1c : FpCanon p1 := p3q_fpMul_canon
  have hp2c : FpCanon p2 := p3q_fpMul_canon
  have hp3c : FpCanon p3 := p3q_fpMul_canon
  have hm4 := p3q_mul_canon_fits hct4 hct5
  have hm3 := p3q_mul_canon_fits hct3 hp1c
  have hm2 := p3q_mul_canon_fits hct2 hp2c
  have hm1 := p3q_mul_canon_fits hp3c hct1
  have hm4' : fpMul t4 t5 = p1 := by unfold p1 fpMul; rw [Int.mul_comm]
  have hm3' : fpMul t3 p1 = p2 := by unfold p2 fpMul; rw [Int.mul_comm]
  have hm2' : fpMul t2 p2 = p3 := by unfold p3 fpMul; rw [Int.mul_comm]
  have hpkQ : (encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ (qBlobs ++ [qBlob]))[256 - q]? =
      some (encodeScriptNum (Int.ofNat qIdx)) := by
    have h := p3q_get_mid [encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl (qBlobs ++ [qBlob]) (254 - q) _ htq
    rw [show ([encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (254 - q) = 256 - q from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hremQb : removeAt (2 + tbl.length + qBlobs.length + 1)
      (encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ (qBlobs ++ [qBlob])) =
      some (qBlob, encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs) := by
    have h := p3q_rem_last (encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs) qBlob
    rw [show (encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs).length = 2 + tbl.length + qBlobs.length + 1 from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hdepEq : (encodeScriptNum (Int.ofNat qIdx) :: (encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ (qBlobs ++ [qBlob]))).length = 2 + tbl.length + qBlobs.length + 1 + 1 := by
    simp; omega
  have hpk5 : (encodeScriptNum (Int.ofNat (qIdx / 16)) :: qBlob.extract 0 1136 :: encodeScriptNum (Int.ofNat qIdx) ::
        encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)[132 - (qIdx / 16) % 16]? =
      some (encodeScriptNum t5) := by
    have h := p3q_get_mid [encodeScriptNum (Int.ofNat (qIdx / 16)), qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs (127 - (qIdx / 16) % 16) _ ht5
    rw [show ([encodeScriptNum (Int.ofNat (qIdx / 16)), qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (127 - (qIdx / 16) % 16) = 132 - (qIdx / 16) % 16 from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hpk4 : (encodeScriptNum (Int.ofNat (qIdx / 256)) :: encodeScriptNum t5 :: qBlob.extract 0 1136 :: encodeScriptNum (Int.ofNat qIdx) ::
        encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)[117 - (qIdx / 256) % 16]? =
      some (encodeScriptNum t4) := by
    have h := p3q_get_mid [encodeScriptNum (Int.ofNat (qIdx / 256)), encodeScriptNum t5, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs (111 - (qIdx / 256) % 16) _ ht4
    rw [show ([encodeScriptNum (Int.ofNat (qIdx / 256)), encodeScriptNum t5, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (111 - (qIdx / 256) % 16) = 117 - (qIdx / 256) % 16 from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hpk3 : (encodeScriptNum (Int.ofNat (qIdx / 4096)) :: encodeScriptNum p1 :: qBlob.extract 0 1136 :: encodeScriptNum (Int.ofNat qIdx) ::
        encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)[101 - (qIdx / 4096) % 16]? =
      some (encodeScriptNum t3) := by
    have h := p3q_get_mid [encodeScriptNum (Int.ofNat (qIdx / 4096)), encodeScriptNum p1, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs (95 - (qIdx / 4096) % 16) _ ht3
    rw [show ([encodeScriptNum (Int.ofNat (qIdx / 4096)), encodeScriptNum p1, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (95 - (qIdx / 4096) % 16) = 101 - (qIdx / 4096) % 16 from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hpk2 : (encodeScriptNum (Int.ofNat (qIdx / 65536)) :: encodeScriptNum p2 :: qBlob.extract 0 1136 :: encodeScriptNum (Int.ofNat qIdx) ::
        encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)[85 - (qIdx / 65536) % 16]? =
      some (encodeScriptNum t2) := by
    have h := p3q_get_mid [encodeScriptNum (Int.ofNat (qIdx / 65536)), encodeScriptNum p2, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs (79 - (qIdx / 65536) % 16) _ ht2
    rw [show ([encodeScriptNum (Int.ofNat (qIdx / 65536)), encodeScriptNum p2, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (79 - (qIdx / 65536) % 16) = 85 - (qIdx / 65536) % 16 from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hpk1 : (encodeScriptNum p3 :: qBlob.extract 0 1136 :: encodeScriptNum (Int.ofNat qIdx) ::
        encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)[68 - qIdx / 1048576]? =
      some (encodeScriptNum t1) := by
    have h := p3q_get_mid [encodeScriptNum p3, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs (63 - qIdx / 1048576) _ ht1
    rw [show ([encodeScriptNum p3, qBlob.extract 0 1136, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (63 - qIdx / 1048576) = 68 - qIdx / 1048576 from by simp; omega] at h
    simpa [List.append_assoc] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 12) + (1 + (1 + (1 + (1 + (1 + ((1 + 12) + (1 + (1 + (1 + (1 + (1 + ((1 + 12) + (1 + (1 + (1 + (1 + (1 + ((1 + 3) + 0)))))))))))))))))))))))))))))))))))))))))))))))))) = 90)
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 0 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 1 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 2 (by decide))
  apply rt_sub hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 3 (by decide)) (fitsNum_small 256 (by decide)) (p3q_fits_nat q (by omega)) (by rw [p3q_sub_nat (by omega)]; exact p3q_fits_nat (256 - q) (by omega))
  rw [p3q_sub_nat (by omega)]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 4 (by decide)) (p3q_fits_nat (256 - q) (by omega)) (item := encodeScriptNum (Int.ofNat qIdx)) hpkQ
  apply rt_depth hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 5 (by decide))
  rw [hdepEq]
  apply rt_1sub hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 6 (by decide)) (p3q_fits_nat _ (by omega)) (by rw [show (Int.ofNat (2 + tbl.length + qBlobs.length + 1 + 1) - 1 : Int) = Int.ofNat (2 + tbl.length + qBlobs.length + 1) from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3q_fits_nat _ (by omega))
  rw [show (Int.ofNat (2 + tbl.length + qBlobs.length + 1 + 1) - 1 : Int) = Int.ofNat (2 + tbl.length + qBlobs.length + 1) from by simp only [Int.ofNat_eq_natCast]; omega]
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 7 (by decide)) (p3q_fits_nat _ (by omega)) (item := qBlob) (r' := encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs) hremQb
  apply rt_size hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 8 (by decide))
  rw [show qBlob.data.size = 3312 from hqbSz]
  apply rt_push (.direct 2) (ByteArray.mk #[0xf0, 0x0c]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 9 (by decide)) (by decide) (by decide)
  rw [p3q_enc_3312]
  apply rt_numEqVerify hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 10 (by decide)) (fitsNum_small 3312 (by decide)) (fitsNum_small 3312 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x70, 0x04]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 11 (by decide)) (by decide) (by decide)
  rw [p3q_enc_1136]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 12 (by decide)) (fitsNum_small 1136 (by decide)) (by change 1136 ≤ qBlob.size; omega)
  apply rt_toAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 13 (by decide))
  apply rt_over hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 14 (by decide))
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 15 (by decide))
  apply rt_rshift hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 16 (by decide)) (p3q_fits_nat qIdx (by omega)) (fitsNum_small 4 (by decide)) (Int.natCast_nonneg _) (by rw [p3q_rshift4_nat]; exact p3q_fits_nat (qIdx / 16) (by omega))
  rw [p3q_rshift4_nat]
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 17 (by decide))
  apply rt_smallInt 16 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 18 (by decide))
  apply rt_mod hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 19 (by decide)) (p3q_fits_nat (qIdx / 16) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [p3q_tmod16_nat]; exact p3q_fits_nat ((qIdx / 16) % 16) (by omega))
  rw [p3q_tmod16_nat]
  apply rt_push (.direct 2) (ByteArray.mk #[0x84, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 20 (by decide)) (by decide) (by decide)
  rw [p3q_enc_132]
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 21 (by decide))
  apply rt_sub hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 22 (by decide)) (fitsNum_small 132 (by decide)) (p3q_fits_nat _ (by omega)) (by rw [p3q_sub_nat (by omega)]; exact p3q_fits_nat _ (by omega))
  rw [p3q_sub_nat (by omega)]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 23 (by decide)) (p3q_fits_nat _ (by omega)) (item := encodeScriptNum t5) hpk5
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 24 (by decide))
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 25 (by decide))
  apply rt_rshift hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 26 (by decide)) (p3q_fits_nat (qIdx / 16) (by omega)) (fitsNum_small 4 (by decide)) (Int.natCast_nonneg _) (by rw [p3q_rshift4_nat]; exact p3q_fits_nat (qIdx / 16 / 16) (by omega))
  rw [p3q_rshift4_nat, show qIdx / 16 / 16 = qIdx / 256 from by omega]
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 27 (by decide))
  apply rt_smallInt 16 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 28 (by decide))
  apply rt_mod hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 29 (by decide)) (p3q_fits_nat (qIdx / 256) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [p3q_tmod16_nat]; exact p3q_fits_nat _ (by omega))
  rw [p3q_tmod16_nat]
  apply rt_push (.direct 1) (ByteArray.mk #[0x75]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 30 (by decide)) (by decide) (by decide)
  rw [p3q_enc_117]
  apply rt_push (.direct 1) p3FnId_86 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 31 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn86 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 32 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_86) decode_p3FnBody_86
    ⟨hcfg, htbl, rfl, rfl, rfl, 117, (qIdx / 256) % 16, qIdx / 256, t5, t4, _, by omega, by decide, by omega, hpk4,
     p3q_canon_fits hct5, p3q_canon_fits hct4, hm4.1, hm4.2, rfl, rfl⟩
  rw [hm4', show qIdx / 256 / 16 = qIdx / 4096 from by omega]
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 33 (by decide))
  apply rt_smallInt 16 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 34 (by decide))
  apply rt_mod hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 35 (by decide)) (p3q_fits_nat (qIdx / 4096) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [p3q_tmod16_nat]; exact p3q_fits_nat _ (by omega))
  rw [p3q_tmod16_nat]
  apply rt_push (.direct 1) (ByteArray.mk #[0x65]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 36 (by decide)) (by decide) (by decide)
  rw [p3q_enc_101]
  apply rt_push (.direct 1) p3FnId_86 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 37 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn86 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 38 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_86) decode_p3FnBody_86
    ⟨hcfg, htbl, rfl, rfl, rfl, 101, (qIdx / 4096) % 16, qIdx / 4096, p1, t3, _, by omega, by decide, by omega, hpk3,
     p3q_canon_fits hp1c, p3q_canon_fits hct3, hm3.1, hm3.2, rfl, rfl⟩
  rw [hm3', show qIdx / 4096 / 16 = qIdx / 65536 from by omega]
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c0 39 (by decide))
  apply rt_smallInt 16 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 0 (by decide))
  apply rt_mod hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 1 (by decide)) (p3q_fits_nat (qIdx / 65536) (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [p3q_tmod16_nat]; exact p3q_fits_nat _ (by omega))
  rw [p3q_tmod16_nat]
  apply rt_push (.direct 1) (ByteArray.mk #[0x55]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 2 (by decide)) (by decide) (by decide)
  rw [p3q_enc_85]
  apply rt_push (.direct 1) p3FnId_86 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 3 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn86 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 4 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_86) decode_p3FnBody_86
    ⟨hcfg, htbl, rfl, rfl, rfl, 85, (qIdx / 65536) % 16, qIdx / 65536, p2, t2, _, by omega, by decide, by omega, hpk2,
     p3q_canon_fits hp2c, p3q_canon_fits hct2, hm2.1, hm2.2, rfl, rfl⟩
  rw [hm2', show qIdx / 65536 / 16 = qIdx / 1048576 from by omega]
  apply rt_push (.direct 1) (ByteArray.mk #[0x44]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 5 (by decide)) (by decide) (by decide)
  rw [p3q_enc_68]
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 6 (by decide))
  apply rt_sub hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 7 (by decide)) (fitsNum_small 68 (by decide)) (p3q_fits_nat _ (by omega)) (by rw [p3q_sub_nat (by omega)]; exact p3q_fits_nat _ (by omega))
  rw [p3q_sub_nat (by omega)]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 8 (by decide)) (p3q_fits_nat _ (by omega)) (item := encodeScriptNum t1) hpk1
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 9 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 10 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, p3, t1, _, p3q_canon_fits hp3c, p3q_canon_fits hct1, hm1.1, hm1.2, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn2_seg1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (q endQ qIdx : Nat) (gHi t0 : Int) (qPre qIdx4 : ByteArray)
    (tbl qBlobs : List ByteArray)
    (hqIdxLt : qIdx < 2 ^ 24) (hqPreSz : qPre.size = 1136)
    (ht0 : tbl[47 - qIdx % 16]? = some (encodeScriptNum t0))
    (hgHi : FpCanon gHi) (hct0 : FpCanon t0)
    (hpad4 : padScriptNum (encodeScriptNum (Int.ofNat qIdx)) 4 = some qIdx4 ∧ qIdx4.size = 4) :
    let gFull := fpMul gHi t0
    let xSh := (gFull * 7) % P
    let s1 := qPre.extract 64 qPre.size
    let s2 := s1.extract 176 s1.size
    let s3 := s2.extract 512 s2.size
    let b64 := qPre.extract 0 64
    let b176 := s1.extract 0 176
    let b512 := s2.extract 0 512
    let fri376 := s3.extract 0 376
    let inv8 := s3.extract 376 s3.size
    let leaf100 := ((qIdx4 ++ Sha256.sha256 b64) ++ Sha256.sha256 b176) ++ Sha256.sha256 b512
    RunsTo 333
      { ops := p3FnOps_2, ip := 51, codeSep := cs,
        stack := encodeScriptNum gHi :: qPre :: encodeScriptNum (Int.ofNat qIdx) ::
                 encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 117, codeSep := cs,
        stack := b512 :: p3UnpackU64Push (b176.extract 0 160) 20 (p3UnpackU64Push (b64.extract 0 48) 6
                   [leaf100, inv8, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
                    encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]) ++
                 tbl ++ qBlobs,
        altStack := alt, controlStack := .loop 116 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let gFull := fpMul gHi t0
  let xSh := (gFull * 7) % P
  let s1 := qPre.extract 64 qPre.size
  let s2 := s1.extract 176 s1.size
  let s3 := s2.extract 512 s2.size
  let b64 := qPre.extract 0 64
  let b176 := s1.extract 0 176
  let b512 := s2.extract 0 512
  let fri376 := s3.extract 0 376
  let inv8 := s3.extract 376 s3.size
  let leaf100 := ((qIdx4 ++ Sha256.sha256 b64) ++ Sha256.sha256 b176) ++ Sha256.sha256 b512
  have hs1 : s1.size = 1072 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs2 : s2.size = 896 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs3 : s3.size = 384 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hb64 : b64.size = 64 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hb176 : b176.size = 176 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hb512 : b512.size = 512 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hb48 : (b64.extract 0 48).size = 8 * 6 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hb160 : (b176.extract 0 160).size = 8 * 20 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hgFc : FpCanon gFull := p3q_fpMul_canon
  have hm0 := p3q_mul_canon_fits hgHi hct0
  have h7c : FpCanon 7 := ⟨by decide, by unfold P pGoldilocks; decide⟩
  have hm7 := p3q_mul_canon_fits hgFc h7c
  have hpk0 : (encodeScriptNum gHi :: qPre :: encodeScriptNum (Int.ofNat qIdx) ::
        encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)[52 - qIdx % 16]? =
      some (encodeScriptNum t0) := by
    have h := p3q_get_mid [encodeScriptNum gHi, qPre, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs (47 - qIdx % 16) _ ht0
    rw [show ([encodeScriptNum gHi, qPre, encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] : List ByteArray).length + (47 - qIdx % 16) = 52 - qIdx % 16 from by simp; omega] at h
    simpa [List.append_assoc] using h
  have hsh0 : (Sha256.sha256 b64).size = 32 := sha256_size _
  have hsh1 : (Sha256.sha256 b176).size = 32 := sha256_size _
  have hsh2 : (Sha256.sha256 b512).size = 32 := sha256_size _
  have hcat1 : (qIdx4 ++ Sha256.sha256 b64).data.size ≤ 10000 := by
    rw [ba_data_append, Array.size_append]; change qIdx4.size + (Sha256.sha256 b64).size ≤ 10000; omega
  have hcat2 : ((qIdx4 ++ Sha256.sha256 b64) ++ Sha256.sha256 b176).data.size ≤ 10000 := by
    rw [ba_data_append, Array.size_append, ba_data_append, Array.size_append]
    change qIdx4.size + (Sha256.sha256 b64).size + (Sha256.sha256 b176).size ≤ 10000; omega
  have hcat3 : leaf100.data.size ≤ 10000 := by
    unfold leaf100
    rw [ba_data_append, Array.size_append, ba_data_append, Array.size_append, ba_data_append, Array.size_append]
    change qIdx4.size + (Sha256.sha256 b64).size + (Sha256.sha256 b176).size + (Sha256.sha256 b512).size ≤ 10000; omega
  have hu6s : ∀ r, p3UnpackU64Push (b64.extract 0 48) 6 r = p3UnpackU64Push (b64.extract 0 48) 6 [] ++ r := p3q_unpackU64_split 6 _
  have hu20s : ∀ r, p3UnpackU64Push (b176.extract 0 160) 20 r = p3UnpackU64Push (b176.extract 0 160) 20 [] ++ r := p3q_unpackU64_split 20 _
  have hu6Len : (p3UnpackU64Push (b64.extract 0 48) 6 []).length = 6 := p3q_unpackU64_len 6 _ []
  have hu20Len : (p3UnpackU64Push (b176.extract 0 160) 20 []).length = 20 := p3q_unpackU64_len 20 _ []
  generalize p3UnpackU64Push (b64.extract 0 48) 6 [] = u6 at hu6s hu6Len ⊢
  generalize p3UnpackU64Push (b176.extract 0 160) 20 [] = u20 at hu20s hu20Len ⊢
  have hrm10 : removeAt 10 (u6 ++ (leaf100 :: inv8 :: fri376 :: b512 :: b176 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs))) =
      some (b176, u6 ++ (leaf100 :: inv8 :: fri376 :: b512 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs))) := by
    have h := p3q_rem_app u6 (leaf100 :: inv8 :: fri376 :: b512 :: b176 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs)) 4 b176 _ rfl
    rw [show u6.length + 4 = 10 from by omega] at h
    exact h
  have hrm29 : removeAt 29 ((u20 ++ u6) ++ (leaf100 :: inv8 :: fri376 :: b512 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs))) =
      some (b512, (u20 ++ u6) ++ (leaf100 :: inv8 :: fri376 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs))) := by
    have h := p3q_rem_app (u20 ++ u6) (leaf100 :: inv8 :: fri376 :: b512 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs)) 3 b512 _ rfl
    rw [show (u20 ++ u6).length + 3 = 29 from by simp only [List.length_append, hu20Len, hu6Len]] at h
    exact h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (2 + 10 * 6)) + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (2 + 10 * 20)) + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 333)
  apply rt_smallInt 2 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 11 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 12 (by decide)) (fitsNum_small 2 (by decide)) (item := encodeScriptNum (Int.ofNat qIdx)) rfl
  apply rt_smallInt 16 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 13 (by decide))
  apply rt_mod hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 14 (by decide)) (p3q_fits_nat qIdx (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [p3q_tmod16_nat]; exact p3q_fits_nat _ (by omega))
  rw [p3q_tmod16_nat]
  apply rt_push (.direct 1) (ByteArray.mk #[0x34]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 15 (by decide)) (by decide) (by decide)
  rw [p3q_enc_52]
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 16 (by decide))
  apply rt_sub hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 17 (by decide)) (fitsNum_small 52 (by decide)) (p3q_fits_nat _ (by omega)) (by rw [p3q_sub_nat (by omega)]; exact p3q_fits_nat _ (by omega))
  rw [p3q_sub_nat (by omega)]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 18 (by decide)) (p3q_fits_nat _ (by omega)) (item := encodeScriptNum t0) hpk0
  apply rt_over hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 19 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 20 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, gHi, t0, _, p3q_canon_fits hgHi, p3q_canon_fits hct0, hm0.1, hm0.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 23 (by decide))
  apply rt_smallInt 7 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 24 (by decide))
  apply rt_mul hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 25 (by decide)) (p3q_canon_fits hgFc) (fitsNum_small 7 (by decide)) hm7.1
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 26 (by decide)) (by decide) (by decide)
  rw [p3q_enc_P]
  apply rt_modP hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 27 (by decide)) hm7.1 hm7.2
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 28 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 29 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x40]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 30 (by decide)) (by decide) (by decide)
  rw [p3q_enc_64]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 31 (by decide)) (fitsNum_small 64 (by decide)) (by change 64 ≤ qPre.size; omega)
  apply rt_push (.direct 2) (ByteArray.mk #[0xb0, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 32 (by decide)) (by decide) (by decide)
  rw [p3q_enc_176]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 33 (by decide)) (fitsNum_small 176 (by decide)) (by change 176 ≤ s1.size; omega)
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x02]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 34 (by decide)) (by decide) (by decide)
  rw [p3q_enc_512]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 35 (by decide)) (fitsNum_small 512 (by decide)) (by change 512 ≤ s2.size; omega)
  apply rt_push (.direct 2) (ByteArray.mk #[0x78, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 36 (by decide)) (by decide) (by decide)
  rw [p3q_enc_376]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 37 (by decide)) (fitsNum_small 376 (by decide)) (by change 376 ≤ s3.size; omega)
  apply rt_smallInt 8 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 38 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c1 39 (by decide)) (fitsNum_small 8 (by decide)) (item := encodeScriptNum (Int.ofNat qIdx)) rfl
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 0 (by decide))
  apply rt_num2bin hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 1 (by decide)) (fitsNum_small 4 (by decide)) (by decide) (p3q_fits_nat qIdx (by omega)) hpad4.1
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 2 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 3 (by decide)) (fitsNum_small 5 (by decide)) (item := b64) rfl
  apply rt_sha256 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 4 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 5 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 6 (by decide))
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 7 (by decide)) hcat1
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 8 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 9 (by decide)) (fitsNum_small 4 (by decide)) (item := b176) rfl
  apply rt_sha256 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 10 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 11 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 12 (by decide))
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 13 (by decide)) hcat2
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 14 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 15 (by decide)) (fitsNum_small 3 (by decide)) (item := b512) rfl
  apply rt_sha256 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 16 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 17 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 18 (by decide))
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 19 (by decide)) hcat3
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 20 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 21 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 22 (by decide)) (by decide) (by decide)
  rw [p3q_enc_48]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 23 (by decide)) (fitsNum_small 48 (by decide)) (by change 48 ≤ b64.size; omega)
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 24 (by decide))
  apply rt_smallInt 11 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 25 (by decide))
  rw [p3q_enc_11]
  apply rt_invoke cert_p3_fn69 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 26 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
    ⟨hcfg, rfl, rfl, 6, b64.extract 0 48, _, by decide, by decide, hb48, rfl, rfl, rfl⟩
  rw [hu6s]
  apply rt_smallInt 10 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 27 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 28 (by decide)) (fitsNum_small 10 (by decide)) (item := b176) (r' := u6 ++ (leaf100 :: inv8 :: fri376 :: b512 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs))) hrm10
  apply rt_push (.direct 2) (ByteArray.mk #[0xa0, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 29 (by decide)) (by decide) (by decide)
  rw [p3q_enc_160]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 30 (by decide)) (fitsNum_small 160 (by decide)) (by change 160 ≤ b176.size; omega)
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 31 (by decide))
  apply rt_smallInt 11 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 32 (by decide))
  rw [p3q_enc_11]
  apply rt_invoke cert_p3_fn69 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
    ⟨hcfg, rfl, rfl, 20, b176.extract 0 160, _, by decide, by decide, hb160, rfl, rfl, rfl⟩
  rw [hu20s, ← List.append_assoc]
  apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 34 (by decide)) (by decide) (by decide)
  rw [p3q_enc_29]
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c2 35 (by decide)) (fitsNum_small 29 (by decide)) (item := b512) (r' := (u20 ++ u6) ++ (leaf100 :: inv8 :: fri376 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: ((encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl) ++ qBlobs))) hrm29
  rw [hu20s, hu6s]
  simp only [List.append_assoc, List.cons_append]
  exact runsTo_begin
    { ops := p3FnOps_2, ip := 116, codeSep := cs,
      stack := b512 :: (u20 ++ (u6 ++ (leaf100 :: inv8 :: fri376 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi :: encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qBlobs)))),
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn2_lt 116 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c2 36 (by decide)))

private theorem p3_fn2_seg2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (xs : List ByteArray) (inv8 leaf100 : ByteArray) (rest : List ByteArray)
    (hxsLen : xs.length = 74) (hinvSz : inv8.size = 8)
    (hinvLtP : decodeScriptNum (inv8 ++ zeroByte) < P) :
    RunsTo 15
      { ops := p3FnOps_2, ip := 129, codeSep := cs,
        stack := ByteArray.empty :: xs ++ leaf100 :: inv8 :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 142, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 74) :: encodeScriptNum 0 ::
                 encodeScriptNum (decodeScriptNum (inv8 ++ zeroByte)) :: xs ++ leaf100 :: rest,
        altStack := alt, controlStack := .loop 141 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hrm75 : removeAt 75 (xs ++ leaf100 :: inv8 :: rest) = some (inv8, xs ++ leaf100 :: rest) := by
    rw [show (75 : Nat) = xs.length + 1 from by omega]
    exact p3q_rem_app xs (leaf100 :: inv8 :: rest) 1 inv8 (leaf100 :: rest) rfl
  have hcatSz : (inv8 ++ zeroByte).data.size = 9 := by
    rw [ba_data_append, Array.size_append]; change inv8.size + 1 = 9; omega
  have hfitInv : FitsNum (decodeScriptNum (inv8 ++ zeroByte)) :=
    p3_fits_decode_le100 (inv8 ++ zeroByte) (by omega)
  have hltTrue : decide (decodeScriptNum (inv8 ++ zeroByte) < P) = true := decide_eq_true hinvLtP
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 2) + (1 + (1 + (1 + (1 + (1 + 0)))))))))))) = 15)
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 9 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x4b]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 10 (by decide)) (by decide) (by decide)
  rw [p3q_enc_75]
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 11 (by decide)) (fitsNum_small 75 (by decide)) (item := inv8) (r' := xs ++ leaf100 :: rest) hrm75
  apply rt_push (.direct 1) zeroByte hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 12 (by decide)) (by decide) (by decide)
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 13 (by decide)) (by omega)
  apply rt_bin2num hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 14 (by decide)) (by omega) hfitInv
  apply rt_push (.direct 1) p3FnId_78 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 15 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn78 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 16 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_78) decode_p3FnBody_78
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum (decodeScriptNum (inv8 ++ zeroByte)), xs ++ leaf100 :: rest, rfl, rfl⟩
  apply rt_lt hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 17 (by decide)) hfitInv (p3q_fits_of_bounds (by unfold P pGoldilocks; decide) (by unfold P pGoldilocks; decide))
  rw [hltTrue]
  apply rt_verify hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 18 (by decide)) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 19 (by decide)) (by decide) (by decide)
  apply rt_push (.direct 1) (ByteArray.mk #[0x4a]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 20 (by decide)) (by decide) (by decide)
  rw [p3q_enc_74]
  exact runsTo_begin
    { ops := p3FnOps_2, ip := 141, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat 74) :: encodeScriptNum 0 ::
               encodeScriptNum (decodeScriptNum (inv8 ++ zeroByte)) :: xs ++ leaf100 :: rest,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn2_lt 141 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c3 21 (by decide)))

private theorem p3q_fn33_fits {w z x y : Int}
    (hw : FpCanon w) (hz : FpCanon z) (hx : FpCanon x) (hy : FpCanon y) :
    let t := ((w - z + P) * w + x) % P
    FitsNum (w - z) ∧ FitsNum (w - z + P) ∧
    FitsNum ((w - z + P) * w) ∧ FitsNum ((w - z + P) * w + x) ∧
    0 ≤ (w - z + P) * w + x ∧
    FitsNum (t * w) ∧ 0 ≤ t * w ∧
    FitsNum (y - fpMul t w) ∧ FitsNum (y - fpMul t w + P) ∧ 0 ≤ y - fpMul t w + P := by
  have hP : P = 18446744069414584321 := rfl
  have hB : (256 ^ 17 : Int) = 87112285931760246646623899502532662132736 := by decide
  have hw0 := hw.1; have hw1 := hw.2; have hz0 := hz.1; have hz1 := hz.2
  have hx0 := hx.1; have hx1 := hx.2; have hy0 := hy.1; have hy1 := hy.2
  have hmul : (w - z + P) * w ≤ (2 * P) * P :=
    Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hmul2 : (2 * P) * P = 2 * 18446744069414584321 * 18446744069414584321 := by rw [hP]
  have hmul0 : 0 ≤ (w - z + P) * w := Int.mul_nonneg (by omega) (by omega)
  have ht : FpCanon (((w - z + P) * w + x) % P) := p3q_modP_canon
  have htw := p3q_mul_canon_fits ht hw
  have hfpm : FpCanon (fpMul (((w - z + P) * w + x) % P) w) := p3q_fpMul_canon
  refine ⟨p3q_fits_of_bounds (by omega) (by omega),
          p3q_fits_of_bounds (by omega) (by omega),
          p3q_fits_of_bounds (by omega) (by omega),
          p3q_fits_of_bounds (by omega) (by omega),
          by omega, htw.1, htw.2,
          p3q_fits_of_bounds (by have := hfpm.1; have := hfpm.2; omega) (by have := hfpm.1; have := hfpm.2; omega),
          p3q_fits_of_bounds (by have := hfpm.1; have := hfpm.2; omega) (by have := hfpm.1; have := hfpm.2; omega),
          by have := hfpm.1; have := hfpm.2; omega⟩

private theorem p3q_fn22_canon (c b a u : P3EF3) (w v0 : Int) :
    (p3Fn22Val c b a u w v0).canonical := by
  unfold p3Fn22Val
  exact p3ef3_mul_canon _ _

private theorem p3q_fn68_pre {a b c d : Int}
    (ha : FpCanon a) (hb : FpCanon b) (hc : FpCanon c) (hd : FpCanon d) :
    FitsNum (a * b) ∧ FitsNum (c * d) ∧ FitsNum (a * b + c * d) ∧ 0 ≤ a * b + c * d := by
  have hab := p3q_mul_canon_fits ha hb
  have hcd := p3q_mul_canon_fits hc hd
  have hP : P = 18446744069414584321 := rfl
  have hB : (256 ^ 17 : Int) = 87112285931760246646623899502532662132736 := by decide
  have hPP : P * P = 18446744069414584321 * 18446744069414584321 := by rw [hP]
  have h1 : a * b ≤ P * P := Int.mul_le_mul (by have := ha.2; omega) (by have := hb.2; omega) hb.1 (by omega)
  have h2 : c * d ≤ P * P := Int.mul_le_mul (by have := hc.2; omega) (by have := hd.2; omega) hd.1 (by omega)
  exact ⟨hab.1, hcd.1, p3q_fits_of_bounds (by omega) (by omega), by omega⟩

private theorem p3q_fn37_pre {m c v : Int}
    (hm : FpCanon m) (hcn : 0 ≤ c) (hcb : c < 256 ^ 18)
    (hvn : 0 ≤ v) (hvb : v < 256 ^ 18) :
    FitsNum (c * m) ∧ FitsNum (c * m + v) ∧ 0 ≤ c * m + v := by
  have hP : P = 18446744069414584321 := rfl
  have hcm0 : 0 ≤ c * m := Int.mul_nonneg hcn hm.1
  have hcm1 : c * m ≤ 256 ^ 18 * P :=
    Int.mul_le_mul (by omega) (by have := hm.2; omega) hm.1 (by decide)
  have hlim : (256 ^ 18 : Int) * P + 256 ^ 18 < 256 ^ 30 := by rw [hP]; decide
  exact ⟨fitsNum_of_natAbs_lt (c * m) 30 (by decide) (by omega),
         fitsNum_of_natAbs_lt (c * m + v) 30 (by decide) (by omega),
         by omega⟩

private theorem p3q_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => decide
  | cons b t ih =>
    unfold decodeNatLE; simp only [List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    omega

private theorem p3q_splitSign_len (l : List UInt8) : (splitSign l).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simp only [splitSign, List.length_cons]; exact congrArg Nat.succ ih

private theorem p3q_dec17_lt {b : ByteArray} (hb : b.size = 17) :
    decodeScriptNum b < 256 ^ 18 := by
  have h1 : (decodeScriptNum b).natAbs < 256 ^ b.data.toList.length := by
    unfold decodeScriptNum decodeScriptNumBytes
    have hlt : decodeNatLE (splitSign b.data.toList).2 < 256 ^ b.data.toList.length := by
      rw [← p3q_splitSign_len]; exact p3q_decodeNatLE_lt _
    cases h : (splitSign b.data.toList).1 <;> simpa [h] using hlt
  have hlen : b.data.toList.length = 17 := by simpa using hb
  rw [hlen] at h1
  have hpow : (256 ^ 17 : Nat) < 256 ^ 18 := by decide
  omega

private theorem p3_fn2_seg3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (acc1 inv xSh gFull gHi z1 x1 y1 z2 x2' y2 : Int)
    (acc108 leaf100 fri376 : ByteArray) (qIdx q endQ : Nat) (tbl qBlobs : List ByteArray)
    (ht237 : tbl[237]? = some (encodeScriptNum z1))
    (ht236 : tbl[236]? = some (encodeScriptNum x1))
    (ht235 : tbl[235]? = some (encodeScriptNum y1))
    (ht228 : tbl[228]? = some (encodeScriptNum z2))
    (ht227 : tbl[227]? = some (encodeScriptNum x2'))
    (ht226 : tbl[226]? = some (encodeScriptNum y2))
    (hInv : FpCanon inv) (hxSh : FpCanon xSh) (hgHi : FpCanon gHi)
    (hz1 : FpCanon z1) (hx1 : FpCanon x1) (hy1 : FpCanon y1)
    (hz2 : FpCanon z2) (hx2' : FpCanon x2') (hy2 : FpCanon y2)
    (hacc1Fit : FitsNum acc1) (hacc1Pad : padScriptNum (encodeScriptNum acc1) 108 = some acc108)
    (hInvChk : (fpMul inv (fpMul (fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh))
                                 (fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh))) * gHi) % P = 1) :
    let x2 := fpMul xSh xSh
    let d1 := fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh)
    let d2 := fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh)
    let invGhi := fpMul inv (fpMul d1 d2)
    RunsTo 116
      { ops := p3FnOps_2, ip := 156, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum acc1 :: encodeScriptNum inv :: leaf100 :: fri376 ::
                 encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 205, codeSep := cs,
        stack := acc108 :: encodeScriptNum invGhi :: encodeScriptNum d2 :: encodeScriptNum d1 ::
                 encodeScriptNum x2 :: encodeScriptNum inv :: leaf100 :: fri376 ::
                 encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := alt, controlStack := .loop 204 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let x2 := fpMul xSh xSh
  let d1 := fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh)
  let d2 := fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh)
  let d12 := fpMul d1 d2
  let invGhi := fpMul inv d12
  have hd1C : FpCanon d1 := p3q_fpSub_canon
  have hd2C : FpCanon d2 := p3q_fpSub_canon
  have hd12C : FpCanon d12 := p3q_fpMul_canon
  have hinvGhiC : FpCanon invGhi := p3q_fpMul_canon
  have hxx := p3q_mul_canon_fits hxSh hxSh
  have hd12f := p3q_mul_canon_fits hd1C hd2C
  have hinvf := p3q_mul_canon_fits hInv hd12C
  have higf := p3q_mul_canon_fits hinvGhiC hgHi
  have h33a := p3q_fn33_fits hxSh hz1 hx1 hy1
  have h33b := p3q_fn33_fits hxSh hz2 hx2' hy2
  have hp237 : ([encodeScriptNum xSh, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[249]? =
      some (encodeScriptNum z1) := by
    have h := p3q_get_mid [encodeScriptNum xSh, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 237 _ ht237
    simpa [List.append_assoc] using h
  have hp236 : ([encodeScriptNum z1, encodeScriptNum xSh, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[249]? =
      some (encodeScriptNum x1) := by
    have h := p3q_get_mid [encodeScriptNum z1, encodeScriptNum xSh, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 236 _ ht236
    simpa [List.append_assoc] using h
  have hp235 : ([encodeScriptNum x1, encodeScriptNum z1, encodeScriptNum xSh, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[249]? =
      some (encodeScriptNum y1) := by
    have h := p3q_get_mid [encodeScriptNum x1, encodeScriptNum z1, encodeScriptNum xSh, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 235 _ ht235
    simpa [List.append_assoc] using h
  have hp228 : ([encodeScriptNum xSh, encodeScriptNum d1, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[241]? =
      some (encodeScriptNum z2) := by
    have h := p3q_get_mid [encodeScriptNum xSh, encodeScriptNum d1, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 228 _ ht228
    simpa [List.append_assoc] using h
  have hp227 : ([encodeScriptNum z2, encodeScriptNum xSh, encodeScriptNum d1, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[241]? =
      some (encodeScriptNum x2') := by
    have h := p3q_get_mid [encodeScriptNum z2, encodeScriptNum xSh, encodeScriptNum d1, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 227 _ ht227
    simpa [List.append_assoc] using h
  have hp226 : ([encodeScriptNum x2', encodeScriptNum z2, encodeScriptNum xSh, encodeScriptNum d1, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[241]? =
      some (encodeScriptNum y2) := by
    have h := p3q_get_mid [encodeScriptNum x2', encodeScriptNum z2, encodeScriptNum xSh, encodeScriptNum d1, encodeScriptNum x2, encodeScriptNum acc1, encodeScriptNum inv,
      leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
      encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 226 _ ht226
    simpa [List.append_assoc] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 29) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 29) + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))))))))))))))))))))))) = 116)
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 36 (by decide))
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 37 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 38 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c3 39 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 0 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_push .op0 p3FnId_74 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 2 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, xSh, xSh, _, p3q_canon_fits hxSh, p3q_canon_fits hxSh, hxx.1, hxx.2, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 3 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 4 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf9, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 5 (by decide)) (by decide) (by decide)
  rw [p3q_enc_249]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 6 (by decide)) (fitsNum_small 249 (by decide)) (item := encodeScriptNum z1) hp237
  apply rt_push (.direct 2) (ByteArray.mk #[0xf9, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 7 (by decide)) (by decide) (by decide)
  rw [p3q_enc_249]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 8 (by decide)) (fitsNum_small 249 (by decide)) (item := encodeScriptNum x1) hp236
  apply rt_push (.direct 2) (ByteArray.mk #[0xf9, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 9 (by decide)) (by decide) (by decide)
  rw [p3q_enc_249]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 10 (by decide)) (fitsNum_small 249 (by decide)) (item := encodeScriptNum y1) hp235
  apply rt_push (.direct 1) p3FnId_33 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 11 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn33 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 12 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_33) decode_p3FnBody_33
    ⟨hcfg, htbl, rfl, rfl, rfl, xSh, z1, x1, y1, _, p3q_canon_fits hxSh, p3q_canon_fits hz1, p3q_canon_fits hx1, p3q_canon_fits hy1,
     h33a.1, h33a.2.1, h33a.2.2.1, h33a.2.2.2.1, h33a.2.2.2.2.1, h33a.2.2.2.2.2.1, h33a.2.2.2.2.2.2.1,
     h33a.2.2.2.2.2.2.2.1, h33a.2.2.2.2.2.2.2.2.1, h33a.2.2.2.2.2.2.2.2.2, rfl, rfl⟩
  apply rt_smallInt 6 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 13 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 14 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf1, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 15 (by decide)) (by decide) (by decide)
  rw [p3q_enc_241]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 16 (by decide)) (fitsNum_small 241 (by decide)) (item := encodeScriptNum z2) hp228
  apply rt_push (.direct 2) (ByteArray.mk #[0xf1, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 17 (by decide)) (by decide) (by decide)
  rw [p3q_enc_241]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 18 (by decide)) (fitsNum_small 241 (by decide)) (item := encodeScriptNum x2') hp227
  apply rt_push (.direct 2) (ByteArray.mk #[0xf1, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 19 (by decide)) (by decide) (by decide)
  rw [p3q_enc_241]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 20 (by decide)) (fitsNum_small 241 (by decide)) (item := encodeScriptNum y2) hp226
  apply rt_push (.direct 1) p3FnId_33 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn33 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_33) decode_p3FnBody_33
    ⟨hcfg, htbl, rfl, rfl, rfl, xSh, z2, x2', y2, _, p3q_canon_fits hxSh, p3q_canon_fits hz2, p3q_canon_fits hx2', p3q_canon_fits hy2,
     h33b.1, h33b.2.1, h33b.2.2.1, h33b.2.2.2.1, h33b.2.2.2.2.1, h33b.2.2.2.2.2.1, h33b.2.2.2.2.2.2.1,
     h33b.2.2.2.2.2.2.2.1, h33b.2.2.2.2.2.2.2.2.1, h33b.2.2.2.2.2.2.2.2.2, rfl, rfl⟩
  apply rt_over hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 23 (by decide))
  apply rt_over hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 24 (by decide))
  apply rt_push .op0 p3FnId_74 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 25 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 26 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, d1, d2, _, p3q_canon_fits hd1C, p3q_canon_fits hd2C, hd12f.1, hd12f.2, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 27 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 28 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 29 (by decide))
  apply rt_push .op0 p3FnId_74 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 30 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 31 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, inv, d12, _, p3q_canon_fits hInv, p3q_canon_fits hd12C, hinvf.1, hinvf.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 32 (by decide))
  apply rt_smallInt 11 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 33 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 34 (by decide)) (fitsNum_small 11 (by decide)) rfl
  apply rt_mul hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 35 (by decide)) (p3q_canon_fits hinvGhiC) (p3q_canon_fits hgHi) higf.1
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 36 (by decide)) (by decide) (by decide)
  rw [p3q_enc_P]
  apply rt_modP hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 37 (by decide)) higf.1 higf.2
  apply rt_smallInt 1 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 38 (by decide))
  apply rt_numEqVerify hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c4 39 (by decide)) (p3q_canon_fits p3q_modP_canon) (fitsNum_small 1 (by decide)) hInvChk
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 0 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 1 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x6c]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 2 (by decide)) (by decide) (by decide)
  rw [p3q_enc_108]
  apply rt_num2bin hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 3 (by decide)) (fitsNum_small 108 (by decide)) (by decide) hacc1Fit hacc1Pad
  exact runsTo_begin
    { ops := p3FnOps_2, ip := 204, codeSep := cs,
      stack := acc108 :: encodeScriptNum invGhi :: encodeScriptNum d2 :: encodeScriptNum d1 ::
               encodeScriptNum x2 :: encodeScriptNum inv :: leaf100 :: fri376 ::
               encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
               encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
               encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn2_lt 204 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c5 4 (by decide)))

private theorem p3_fn2_seg4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (l0 l1 l2 l3 l4 l5 invGhi d2 d1 x2 inv xSh gFull gHi : Int)
    (leaf100 fri376 : ByteArray) (qIdx q endQ : Nat) (tbl qBlobs : List ByteArray)
    (u1 b1 c1 : P3EF3)
    (ht219 : tbl[219]? = some (encodeScriptNum u1.c0)) (ht218 : tbl[218]? = some (encodeScriptNum u1.c1)) (ht217 : tbl[217]? = some (encodeScriptNum u1.c2))
    (ht234 : tbl[234]? = some (encodeScriptNum b1.c0)) (ht233 : tbl[233]? = some (encodeScriptNum b1.c1)) (ht232 : tbl[232]? = some (encodeScriptNum b1.c2))
    (ht231 : tbl[231]? = some (encodeScriptNum c1.c0)) (ht230 : tbl[230]? = some (encodeScriptNum c1.c1)) (ht229 : tbl[229]? = some (encodeScriptNum c1.c2))
    (hl0 : FpCanon l0) (hl1 : FpCanon l1) (hl2 : FpCanon l2)
    (hd2 : FpCanon d2) (hd1 : FpCanon d1) (hx2 : FpCanon x2)
    (hInv : FpCanon inv) (hxSh : FpCanon xSh) (hgHi : FpCanon gHi)
    (hu1 : u1.canonical) (hb1 : b1.canonical) (hc1 : c1.canonical) :
    let ig := fpMul inv gHi
    let invD1 := fpMul ig d2
    let invD2 := fpMul ig d1
    let q1 := p3Fn22Val c1 b1 ⟨l0, l1, l2⟩ u1 x2 xSh
    RunsTo 193
      { ops := p3FnOps_2, ip := 215, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum l5 :: encodeScriptNum l4 :: encodeScriptNum l3 ::
                 encodeScriptNum l2 :: encodeScriptNum l1 :: encodeScriptNum l0 ::
                 encodeScriptNum invGhi :: encodeScriptNum d2 :: encodeScriptNum d1 ::
                 encodeScriptNum x2 :: encodeScriptNum inv :: leaf100 :: fri376 ::
                 encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 262, codeSep := cs,
        stack := pushP3EF3 q1 (encodeScriptNum invD2 :: encodeScriptNum invD1 ::
                 encodeScriptNum l5 :: encodeScriptNum l4 :: encodeScriptNum l3 ::
                 encodeScriptNum invGhi :: encodeScriptNum x2 :: leaf100 :: fri376 ::
                 encodeScriptNum xSh :: encodeScriptNum gFull ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let ig := fpMul inv gHi
  let invD1 := fpMul ig d2
  let invD2 := fpMul ig d1
  have higC : FpCanon ig := p3q_fpMul_canon
  have higf := p3q_mul_canon_fits hInv hgHi
  have hd1f := p3q_mul_canon_fits higC hd2
  have hd2f := p3q_mul_canon_fits higC hd1
  let base17 : List ByteArray :=
    [encodeScriptNum invD2, encodeScriptNum invD1, encodeScriptNum l5, encodeScriptNum l4, encodeScriptNum l3,
     encodeScriptNum l2, encodeScriptNum l1, encodeScriptNum l0, encodeScriptNum invGhi, encodeScriptNum x2,
     leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  let base22 : List ByteArray :=
    [encodeScriptNum l2, encodeScriptNum l1, encodeScriptNum l0,
     encodeScriptNum u1.c2, encodeScriptNum u1.c1, encodeScriptNum u1.c0,
     encodeScriptNum x2, encodeScriptNum xSh, encodeScriptNum invD2, encodeScriptNum invD1,
     encodeScriptNum l5, encodeScriptNum l4, encodeScriptNum l3, encodeScriptNum invGhi, encodeScriptNum x2,
     leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  have hp219 : (encodeScriptNum x2 :: encodeScriptNum xSh :: base17 ++ tbl ++ qBlobs)[238]? = some (encodeScriptNum u1.c0) := by
    have h := p3q_get_mid (encodeScriptNum x2 :: encodeScriptNum xSh :: base17) tbl qBlobs 219 _ ht219; simpa [List.append_assoc, base17] using h
  have hp218 : (encodeScriptNum u1.c0 :: encodeScriptNum x2 :: encodeScriptNum xSh :: base17 ++ tbl ++ qBlobs)[238]? = some (encodeScriptNum u1.c1) := by
    have h := p3q_get_mid (encodeScriptNum u1.c0 :: encodeScriptNum x2 :: encodeScriptNum xSh :: base17) tbl qBlobs 218 _ ht218; simpa [List.append_assoc, base17] using h
  have hp217 : (encodeScriptNum u1.c1 :: encodeScriptNum u1.c0 :: encodeScriptNum x2 :: encodeScriptNum xSh :: base17 ++ tbl ++ qBlobs)[238]? = some (encodeScriptNum u1.c2) := by
    have h := p3q_get_mid (encodeScriptNum u1.c1 :: encodeScriptNum u1.c0 :: encodeScriptNum x2 :: encodeScriptNum xSh :: base17) tbl qBlobs 217 _ ht217; simpa [List.append_assoc, base17] using h
  have hp234 : (base22 ++ tbl ++ qBlobs)[256]? = some (encodeScriptNum b1.c0) := by
    have h := p3q_get_mid base22 tbl qBlobs 234 _ ht234; simpa [List.append_assoc, base22] using h
  have hp233 : (encodeScriptNum b1.c0 :: base22 ++ tbl ++ qBlobs)[256]? = some (encodeScriptNum b1.c1) := by
    have h := p3q_get_mid (encodeScriptNum b1.c0 :: base22) tbl qBlobs 233 _ ht233; simpa [List.append_assoc, base22] using h
  have hp232 : (encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22 ++ tbl ++ qBlobs)[256]? = some (encodeScriptNum b1.c2) := by
    have h := p3q_get_mid (encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22) tbl qBlobs 232 _ ht232; simpa [List.append_assoc, base22] using h
  have hp231 : (encodeScriptNum b1.c2 :: encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22 ++ tbl ++ qBlobs)[256]? = some (encodeScriptNum c1.c0) := by
    have h := p3q_get_mid (encodeScriptNum b1.c2 :: encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22) tbl qBlobs 231 _ ht231; simpa [List.append_assoc, base22] using h
  have hp230 : (encodeScriptNum c1.c0 :: encodeScriptNum b1.c2 :: encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22 ++ tbl ++ qBlobs)[256]? = some (encodeScriptNum c1.c1) := by
    have h := p3q_get_mid (encodeScriptNum c1.c0 :: encodeScriptNum b1.c2 :: encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22) tbl qBlobs 230 _ ht230; simpa [List.append_assoc, base22] using h
  have hp229 : (encodeScriptNum c1.c1 :: encodeScriptNum c1.c0 :: encodeScriptNum b1.c2 :: encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22 ++ tbl ++ qBlobs)[256]? = some (encodeScriptNum c1.c2) := by
    have h := p3q_get_mid (encodeScriptNum c1.c1 :: encodeScriptNum c1.c0 :: encodeScriptNum b1.c2 :: encodeScriptNum b1.c1 :: encodeScriptNum b1.c0 :: base22) tbl qBlobs 229 _ ht229; simpa [List.append_assoc, base22] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + ((1 + 3) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 137) + 0)))))))))))))))))))))))))))))))))))))))))))))) = 193)
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 15 (by decide))
  apply rt_smallInt 10 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 16 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 17 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 15 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 18 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 19 (by decide)) (fitsNum_small 15 (by decide)) rfl
  apply rt_push .op0 p3FnId_74 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 20 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 21 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, inv, gHi, _, p3q_canon_fits hInv, p3q_canon_fits hgHi, higf.1, higf.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 22 (by decide))
  apply rt_smallInt 9 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 23 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 24 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_push .op0 p3FnId_74 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 25 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 26 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, ig, d2, _, p3q_canon_fits higC, p3q_canon_fits hd2, hd1f.1, hd1f.2, rfl, rfl⟩
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 27 (by decide))
  apply rt_smallInt 9 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 28 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 29 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_push .op0 p3FnId_74 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 30 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn74 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 31 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_74) decode_p3FnBody_74
    ⟨hcfg, rfl, rfl, rfl, ig, d1, _, p3q_canon_fits higC, p3q_canon_fits hd1, hd2f.1, hd2f.2, rfl, rfl⟩
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 32 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 33 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 10 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 34 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 35 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xee, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 36 (by decide)) (by decide) (by decide)
  rw [p3q_enc_238]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 37 (by decide)) (fitsNum_small 238 (by decide)) (item := encodeScriptNum u1.c0) hp219
  apply rt_push (.direct 2) (ByteArray.mk #[0xee, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 38 (by decide)) (by decide) (by decide)
  rw [p3q_enc_238]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c5 39 (by decide)) (fitsNum_small 238 (by decide)) (item := encodeScriptNum u1.c1) hp218
  apply rt_push (.direct 2) (ByteArray.mk #[0xee, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 0 (by decide)) (by decide) (by decide)
  rw [p3q_enc_238]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 1 (by decide)) (fitsNum_small 238 (by decide)) (item := encodeScriptNum u1.c2) hp217
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 2 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 3 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 4 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 5 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 6 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 7 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 8 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 9 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum b1.c0) hp234
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 10 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 11 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum b1.c1) hp233
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 12 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 13 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum b1.c2) hp232
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 14 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 15 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum c1.c0) hp231
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 16 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 17 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum c1.c1) hp230
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 18 (by decide)) (by decide) (by decide)
  rw [p3q_enc_256]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 19 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum c1.c2) hp229
  apply rt_push (.direct 1) p3FnId_22 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 20 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn22 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 21 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_22) decode_p3FnBody_22
    ⟨hcfg, htbl, rfl, rfl, rfl, c1, b1, ⟨l0, l1, l2⟩, u1, x2, xSh, _, hc1, hb1, ⟨hl0, hl1, hl2⟩, hu1, hx2, hxSh, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn2_seg5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (q1 u2 b2 c2 : P3EF3)
    (invD2 invD1 l5 l4 l3 invGhi x2 xSh gFull : Int)
    (leaf100 fri376 e0 e1 e2 : ByteArray) (qIdx q endQ : Nat) (tbl qBlobs : List ByteArray)
    (ht216 : tbl[216]? = some (encodeScriptNum u2.c0)) (ht215 : tbl[215]? = some (encodeScriptNum u2.c1)) (ht214 : tbl[214]? = some (encodeScriptNum u2.c2))
    (ht225 : tbl[225]? = some (encodeScriptNum b2.c0)) (ht224 : tbl[224]? = some (encodeScriptNum b2.c1)) (ht223 : tbl[223]? = some (encodeScriptNum b2.c2))
    (ht222 : tbl[222]? = some (encodeScriptNum c2.c0)) (ht221 : tbl[221]? = some (encodeScriptNum c2.c1)) (ht220 : tbl[220]? = some (encodeScriptNum c2.c2))
    (hq1 : q1.canonical) (hu2 : u2.canonical) (hb2 : b2.canonical) (hc2 : c2.canonical)
    (hinvD2 : FpCanon invD2) (hinvD1 : FpCanon invD1)
    (hl3 : FpCanon l3) (hl4 : FpCanon l4) (hl5 : FpCanon l5)
    (hx2 : FpCanon x2) (hxSh : FpCanon xSh)
    (he0 : padScriptNum (encodeScriptNum ((q1.c0 * invD1 + (p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh).c0 * invD2) % P)) 9 = some e0 ∧ e0.size = 9)
    (he1 : padScriptNum (encodeScriptNum ((q1.c1 * invD1 + (p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh).c1 * invD2) % P)) 9 = some e1 ∧ e1.size = 9)
    (he2 : padScriptNum (encodeScriptNum ((q1.c2 * invD1 + (p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh).c2 * invD2) % P)) 9 = some e2 ∧ e2.size = 9) :
    let q2 := p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh
    let comb : P3EF3 := ⟨(q1.c0 * invD1 + q2.c0 * invD2) % P, (q1.c1 * invD1 + q2.c1 * invD2) % P, (q1.c2 * invD1 + q2.c2 * invD2) % P⟩
    RunsTo 245
      { ops := p3FnOps_2, ip := 262, codeSep := cs,
        stack := pushP3EF3 q1 (encodeScriptNum invD2 :: encodeScriptNum invD1 ::
                 encodeScriptNum l5 :: encodeScriptNum l4 :: encodeScriptNum l3 ::
                 encodeScriptNum invGhi :: encodeScriptNum x2 :: leaf100 :: fri376 ::
                 encodeScriptNum xSh :: encodeScriptNum gFull ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 329, codeSep := cs,
        stack := p3Encode24 comb :: pushP3EF3 comb (encodeScriptNum invGhi :: leaf100 :: fri376 ::
                 encodeScriptNum gFull :: encodeScriptNum (Int.ofNat qIdx) ::
                 encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let q2 := p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh
  have hq2 : q2.canonical := p3q_fn22_canon c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh
  let comb : P3EF3 := ⟨(q1.c0 * invD1 + q2.c0 * invD2) % P, (q1.c1 * invD1 + q2.c1 * invD2) % P, (q1.c2 * invD1 + q2.c2 * invD2) % P⟩
  have hc0p := p3q_fn68_pre hq1.1 hinvD1 hq2.1 hinvD2
  have hc1p := p3q_fn68_pre hq1.2.1 hinvD1 hq2.2.1 hinvD2
  have hc2p := p3q_fn68_pre hq1.2.2 hinvD1 hq2.2.2 hinvD2
  let base17 : List ByteArray :=
    [encodeScriptNum x2, encodeScriptNum xSh, encodeScriptNum q1.c2, encodeScriptNum q1.c1, encodeScriptNum q1.c0,
     encodeScriptNum invD2, encodeScriptNum invD1, encodeScriptNum l5, encodeScriptNum l4, encodeScriptNum l3,
     encodeScriptNum invGhi, leaf100, fri376, encodeScriptNum gFull,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  let base20 : List ByteArray :=
    [encodeScriptNum l5, encodeScriptNum l4, encodeScriptNum l3,
     encodeScriptNum u2.c2, encodeScriptNum u2.c1, encodeScriptNum u2.c0,
     encodeScriptNum x2, encodeScriptNum xSh, encodeScriptNum q1.c2, encodeScriptNum q1.c1, encodeScriptNum q1.c0,
     encodeScriptNum invD2, encodeScriptNum invD1, encodeScriptNum invGhi, leaf100, fri376, encodeScriptNum gFull,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  have hp216 : (base17 ++ tbl ++ qBlobs)[233]? = some (encodeScriptNum u2.c0) := by
    have h := p3q_get_mid base17 tbl qBlobs 216 _ ht216; simpa [List.append_assoc, base17] using h
  have hp215 : (encodeScriptNum u2.c0 :: base17 ++ tbl ++ qBlobs)[233]? = some (encodeScriptNum u2.c1) := by
    have h := p3q_get_mid (encodeScriptNum u2.c0 :: base17) tbl qBlobs 215 _ ht215; simpa [List.append_assoc, base17] using h
  have hp214 : (encodeScriptNum u2.c1 :: encodeScriptNum u2.c0 :: base17 ++ tbl ++ qBlobs)[233]? = some (encodeScriptNum u2.c2) := by
    have h := p3q_get_mid (encodeScriptNum u2.c1 :: encodeScriptNum u2.c0 :: base17) tbl qBlobs 214 _ ht214; simpa [List.append_assoc, base17] using h
  have hp225 : (base20 ++ tbl ++ qBlobs)[245]? = some (encodeScriptNum b2.c0) := by
    have h := p3q_get_mid base20 tbl qBlobs 225 _ ht225; simpa [List.append_assoc, base20] using h
  have hp224 : (encodeScriptNum b2.c0 :: base20 ++ tbl ++ qBlobs)[245]? = some (encodeScriptNum b2.c1) := by
    have h := p3q_get_mid (encodeScriptNum b2.c0 :: base20) tbl qBlobs 224 _ ht224; simpa [List.append_assoc, base20] using h
  have hp223 : (encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20 ++ tbl ++ qBlobs)[245]? = some (encodeScriptNum b2.c2) := by
    have h := p3q_get_mid (encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20) tbl qBlobs 223 _ ht223; simpa [List.append_assoc, base20] using h
  have hp222 : (encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20 ++ tbl ++ qBlobs)[245]? = some (encodeScriptNum c2.c0) := by
    have h := p3q_get_mid (encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20) tbl qBlobs 222 _ ht222; simpa [List.append_assoc, base20] using h
  have hp221 : (encodeScriptNum c2.c0 :: encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20 ++ tbl ++ qBlobs)[245]? = some (encodeScriptNum c2.c1) := by
    have h := p3q_get_mid (encodeScriptNum c2.c0 :: encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20) tbl qBlobs 221 _ ht221; simpa [List.append_assoc, base20] using h
  have hp220 : (encodeScriptNum c2.c1 :: encodeScriptNum c2.c0 :: encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20 ++ tbl ++ qBlobs)[245]? = some (encodeScriptNum c2.c2) := by
    have h := p3q_get_mid (encodeScriptNum c2.c1 :: encodeScriptNum c2.c0 :: encodeScriptNum b2.c2 :: encodeScriptNum b2.c1 :: encodeScriptNum b2.c0 :: base20) tbl qBlobs 220 _ ht220; simpa [List.append_assoc, base20] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 137) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 4) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 4) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 4) + (1 + ((1 + 6) + (1 + ((1 + 23) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 245)
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 22 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 23 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 10 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 24 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 25 (by decide)) (fitsNum_small 10 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xe9, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 26 (by decide)) (by decide) (by decide)
  rw [p3q_enc_233]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 27 (by decide)) (fitsNum_small 233 (by decide)) (item := encodeScriptNum u2.c0) hp216
  apply rt_push (.direct 2) (ByteArray.mk #[0xe9, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 28 (by decide)) (by decide) (by decide)
  rw [p3q_enc_233]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 29 (by decide)) (fitsNum_small 233 (by decide)) (item := encodeScriptNum u2.c1) hp215
  apply rt_push (.direct 2) (ByteArray.mk #[0xe9, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 30 (by decide)) (by decide) (by decide)
  rw [p3q_enc_233]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 31 (by decide)) (fitsNum_small 233 (by decide)) (item := encodeScriptNum u2.c2) hp214
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 32 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 33 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 34 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 35 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_smallInt 12 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 36 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 37 (by decide)) (fitsNum_small 12 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0xf5, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 38 (by decide)) (by decide) (by decide)
  rw [p3q_enc_245]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c6 39 (by decide)) (fitsNum_small 245 (by decide)) (item := encodeScriptNum b2.c0) hp225
  apply rt_push (.direct 2) (ByteArray.mk #[0xf5, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 0 (by decide)) (by decide) (by decide)
  rw [p3q_enc_245]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 1 (by decide)) (fitsNum_small 245 (by decide)) (item := encodeScriptNum b2.c1) hp224
  apply rt_push (.direct 2) (ByteArray.mk #[0xf5, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 2 (by decide)) (by decide) (by decide)
  rw [p3q_enc_245]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 3 (by decide)) (fitsNum_small 245 (by decide)) (item := encodeScriptNum b2.c2) hp223
  apply rt_push (.direct 2) (ByteArray.mk #[0xf5, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 4 (by decide)) (by decide) (by decide)
  rw [p3q_enc_245]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 5 (by decide)) (fitsNum_small 245 (by decide)) (item := encodeScriptNum c2.c0) hp222
  apply rt_push (.direct 2) (ByteArray.mk #[0xf5, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 6 (by decide)) (by decide) (by decide)
  rw [p3q_enc_245]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 7 (by decide)) (fitsNum_small 245 (by decide)) (item := encodeScriptNum c2.c1) hp221
  apply rt_push (.direct 2) (ByteArray.mk #[0xf5, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 8 (by decide)) (by decide) (by decide)
  rw [p3q_enc_245]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 9 (by decide)) (fitsNum_small 245 (by decide)) (item := encodeScriptNum c2.c2) hp220
  apply rt_push (.direct 1) p3FnId_22 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 10 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn22 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 11 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_22) decode_p3FnBody_22
    ⟨hcfg, htbl, rfl, rfl, rfl, c2, b2, ⟨l3, l4, l5⟩, u2, x2, xSh, _, hc2, hb2, ⟨hl3, hl4, hl5⟩, hu2, hx2, hxSh, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 12 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 13 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_smallInt 7 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 14 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 15 (by decide)) (fitsNum_small 7 (by decide)) rfl
  apply rt_mul hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 16 (by decide)) (p3q_canon_fits hq1.1) (p3q_canon_fits hinvD1) hc0p.1
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 17 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 18 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 6 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 19 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 20 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_68 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 21 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn68 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_68) decode_p3FnBody_68
    ⟨hcfg, rfl, rfl, rfl, q1.c0 * invD1, q2.c0, invD2, _, hc0p.1, p3q_canon_fits hq2.1, p3q_canon_fits hinvD2, hc0p.2.1, hc0p.2.2.1, hc0p.2.2.2, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 23 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 24 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_smallInt 6 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 25 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 26 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_mul hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 27 (by decide)) (p3q_canon_fits hq1.2.1) (p3q_canon_fits hinvD1) hc1p.1
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 28 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 29 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 30 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 31 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_68 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 32 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn68 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 33 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_68) decode_p3FnBody_68
    ⟨hcfg, rfl, rfl, rfl, q1.c1 * invD1, q2.c1, invD2, _, hc1p.1, p3q_canon_fits hq2.2.1, p3q_canon_fits hinvD2, hc1p.2.1, hc1p.2.2.1, hc1p.2.2.2, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 34 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 35 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 36 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 37 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_mul hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 38 (by decide)) (p3q_canon_fits hq1.2.2) (p3q_canon_fits hinvD1) hc2p.1
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c7 39 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 0 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 1 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 2 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_68 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 3 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn68 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 4 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_68) decode_p3FnBody_68
    ⟨hcfg, rfl, rfl, rfl, q1.c2 * invD1, q2.c2, invD2, _, hc2p.1, p3q_canon_fits hq2.2.2, p3q_canon_fits hinvD2, hc2p.2.1, hc2p.2.2.1, hc2p.2.2.2, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 5 (by decide))
  rw [p3q_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 6 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
    ⟨hcfg, rfl, rfl, rfl, encodeScriptNum comb.c2, encodeScriptNum comb.c1, encodeScriptNum comb.c0, _, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_36 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn36 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 8 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_36) decode_p3FnBody_36
    ⟨hcfg, rfl, rfl, rfl, comb, e0, e1, e2, _,
     p3q_canon_fits p3q_modP_canon, p3q_canon_fits p3q_modP_canon, p3q_canon_fits p3q_modP_canon,
     he0.1, he0.2, he1.1, he1.2, he2.1, he2.2, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn2_seg6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (enc24 leaf100 fri376 : ByteArray) (comb r0 r1 r2 r3 : P3EF3)
    (invGhi gFull : Int) (qIdx q endQ : Nat) (tbl qBlobs : List ByteArray)
    (t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 : Nat)
    (t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 : Nat)
    (t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 : Nat)
    (t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 : Nat)
    (fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 : Nat)
    (henc24 : enc24.size = 24) (hleaf100 : leaf100.size = 100) (hfri376 : fri376.size = 376)
    (hqIdxLt : qIdx < 2 ^ 32) (hinvGhiC : FpCanon invGhi)
    (ht139 : tbl[139]? = some (encodeScriptNum r0.c0)) (ht138 : tbl[138]? = some (encodeScriptNum r0.c1)) (ht137 : tbl[137]? = some (encodeScriptNum r0.c2))
    (ht136 : tbl[136]? = some (encodeScriptNum r1.c0)) (ht135 : tbl[135]? = some (encodeScriptNum r1.c1)) (ht134 : tbl[134]? = some (encodeScriptNum r1.c2))
    (ht133 : tbl[133]? = some (encodeScriptNum r2.c0)) (ht132 : tbl[132]? = some (encodeScriptNum r2.c1)) (ht131 : tbl[131]? = some (encodeScriptNum r2.c2))
    (ht130 : tbl[130]? = some (encodeScriptNum r3.c0)) (ht129 : tbl[129]? = some (encodeScriptNum r3.c1)) (ht128 : tbl[128]? = some (encodeScriptNum r3.c2))
    (hbf :
      let fri360 := fri376.extract 0 360
      let pos := (qIdx % 16) * 24
      let full384 := (fri360.extract 0 pos ++ enc24) ++ fri360.extract pos fri360.size
      let y := fun j => p3Pack26Block ((p3Fn2Drop 24 j full384).extract 0 24)
      P3Bf4Valid (y 12) (y 13) (y 14) (y 15) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 invGhi)
        t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 ∧
      P3Bf4Valid (y 8) (y 9) (y 10) (y 11) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 invGhi)
        t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 ∧
      P3Bf4Valid (y 4) (y 5) (y 6) (y 7) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 invGhi)
        t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 ∧
      P3Bf4Valid (y 0) (y 1) (y 2) (y 3) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 invGhi)
        t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 ∧
      let f3 := p3Bf4Val (y 12) (y 13) (y 14) (y 15) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 invGhi)
        t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
      let f2 := p3Bf4Val (y 8) (y 9) (y 10) (y 11) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 invGhi)
        t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
      let f1 := p3Bf4Val (y 4) (y 5) (y 6) (y 7) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 invGhi)
        t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
      let f0 := p3Bf4Val (y 0) (y 1) (y 2) (y 3) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 invGhi)
        t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
      P3Bf4Valid f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2 (fpMul (fpMul invGhi invGhi) (fpMul invGhi invGhi))
        fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2) :
    let fri360 := fri376.extract 0 360
    let fri16 := fri376.extract 360 fri376.size
    let pos := (qIdx % 16) * 24
    let full384 := (fri360.extract 0 pos ++ enc24) ++ fri360.extract pos fri360.size
    let leaf132 := leaf100 ++ Sha256.sha256 (full384 ++ fri16)
    let y := fun j => p3Pack26Block ((p3Fn2Drop 24 j full384).extract 0 24)
    let f3 := p3Bf4Val (y 12) (y 13) (y 14) (y 15) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 invGhi)
      t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
    let f2 := p3Bf4Val (y 8) (y 9) (y 10) (y 11) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 invGhi)
      t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
    let f1 := p3Bf4Val (y 4) (y 5) (y 6) (y 7) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 invGhi)
      t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
    let f0 := p3Bf4Val (y 0) (y 1) (y 2) (y 3) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 invGhi)
      t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
    let bfOut := p3Bf4Val f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
      (fpMul (fpMul invGhi invGhi) (fpMul invGhi invGhi)) fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2
    RunsTo 1733
      { ops := p3FnOps_2, ip := 329, codeSep := cs,
        stack := enc24 :: pushP3EF3 comb (encodeScriptNum invGhi :: leaf100 :: fri376 ::
                 encodeScriptNum gFull :: encodeScriptNum (Int.ofNat qIdx) ::
                 encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 376, codeSep := cs,
        stack := encodeScriptNum bfOut :: leaf132 :: encodeScriptNum invGhi :: encodeScriptNum gFull ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only at hbf ⊢
  let fri360 := fri376.extract 0 360
  let fri16 := fri376.extract 360 fri376.size
  let pos := (qIdx % 16) * 24
  let full384 := (fri360.extract 0 pos ++ enc24) ++ fri360.extract pos fri360.size
  let leaf132 := leaf100 ++ Sha256.sha256 (full384 ++ fri16)
  have hfri360 : fri360.size = 360 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hfri16 : fri16.size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hposLe : pos ≤ 360 := by have : qIdx % 16 < 16 := Nat.mod_lt _ (by decide); omega
  have hloSz : (fri360.extract 0 pos).size = pos := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hhiSz : (fri360.extract pos fri360.size).size = 360 - pos := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hloCatSz : (fri360.extract 0 pos ++ enc24).size = pos + 24 := by
    change (fri360.extract 0 pos ++ enc24).data.size = pos + 24
    rw [ba_data_append, Array.size_append]; change (fri360.extract 0 pos).size + enc24.size = pos + 24; omega
  have hfullSz : full384.size = 384 := by
    change full384.data.size = 384
    rw [ba_data_append, Array.size_append]; change (fri360.extract 0 pos ++ enc24).size + (fri360.extract pos fri360.size).size = 384; omega
  have hshaSz : (Sha256.sha256 (full384 ++ fri16)).size = 32 := sha256_size _
  let y := fun j => p3Pack26Block ((p3Fn2Drop 24 j full384).extract 0 24)
  let base22 : List ByteArray :=
    [encodeScriptNum (y 15), encodeScriptNum (y 14), encodeScriptNum (y 13), encodeScriptNum (y 12),
     encodeScriptNum (y 11), encodeScriptNum (y 10), encodeScriptNum (y 9), encodeScriptNum (y 8),
     encodeScriptNum (y 7), encodeScriptNum (y 6), encodeScriptNum (y 5), encodeScriptNum (y 4),
     encodeScriptNum (y 3), encodeScriptNum (y 2), encodeScriptNum (y 1), encodeScriptNum (y 0),
     leaf132, encodeScriptNum invGhi, encodeScriptNum gFull,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  let b26 : List ByteArray := encodeScriptNum r1.c0 :: encodeScriptNum r0.c2 :: encodeScriptNum r0.c1 :: encodeScriptNum r0.c0 :: base22
  let b30 : List ByteArray := encodeScriptNum r2.c1 :: encodeScriptNum r2.c0 :: encodeScriptNum r1.c2 :: encodeScriptNum r1.c1 :: b26
  have h52a_1 : (base22 ++ tbl ++ qBlobs)[161]? = some (encodeScriptNum r0.c0) := by have h := p3q_get_mid base22 tbl qBlobs 139 _ ht139; simpa [List.append_assoc, base22] using h
  have h52a_2 : (base22 ++ tbl ++ qBlobs)[160]? = some (encodeScriptNum r0.c1) := by have h := p3q_get_mid base22 tbl qBlobs 138 _ ht138; simpa [List.append_assoc, base22] using h
  have h52a_3 : (base22 ++ tbl ++ qBlobs)[159]? = some (encodeScriptNum r0.c2) := by have h := p3q_get_mid base22 tbl qBlobs 137 _ ht137; simpa [List.append_assoc, base22] using h
  have h52a_4 : (base22 ++ tbl ++ qBlobs)[158]? = some (encodeScriptNum r1.c0) := by have h := p3q_get_mid base22 tbl qBlobs 136 _ ht136; simpa [List.append_assoc, base22] using h
  have h52b_1 : (b26 ++ tbl ++ qBlobs)[161]? = some (encodeScriptNum r1.c1) := by have h := p3q_get_mid b26 tbl qBlobs 135 _ ht135; simpa [List.append_assoc, b26, base22] using h
  have h52b_2 : (b26 ++ tbl ++ qBlobs)[160]? = some (encodeScriptNum r1.c2) := by have h := p3q_get_mid b26 tbl qBlobs 134 _ ht134; simpa [List.append_assoc, b26, base22] using h
  have h52b_3 : (b26 ++ tbl ++ qBlobs)[159]? = some (encodeScriptNum r2.c0) := by have h := p3q_get_mid b26 tbl qBlobs 133 _ ht133; simpa [List.append_assoc, b26, base22] using h
  have h52b_4 : (b26 ++ tbl ++ qBlobs)[158]? = some (encodeScriptNum r2.c1) := by have h := p3q_get_mid b26 tbl qBlobs 132 _ ht132; simpa [List.append_assoc, b26, base22] using h
  have h52c_1 : (b30 ++ tbl ++ qBlobs)[161]? = some (encodeScriptNum r2.c2) := by have h := p3q_get_mid b30 tbl qBlobs 131 _ ht131; simpa [List.append_assoc, b30, b26, base22] using h
  have h52c_2 : (b30 ++ tbl ++ qBlobs)[160]? = some (encodeScriptNum r3.c0) := by have h := p3q_get_mid b30 tbl qBlobs 130 _ ht130; simpa [List.append_assoc, b30, b26, base22] using h
  have h52c_3 : (b30 ++ tbl ++ qBlobs)[159]? = some (encodeScriptNum r3.c1) := by have h := p3q_get_mid b30 tbl qBlobs 129 _ ht129; simpa [List.append_assoc, b30, b26, base22] using h
  have h52c_4 : (b30 ++ tbl ++ qBlobs)[158]? = some (encodeScriptNum r3.c2) := by have h := p3q_get_mid b30 tbl qBlobs 128 _ ht128; simpa [List.append_assoc, b30, b26, base22] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + (2 + 26 * 16)) + (1 + ((1 + 8) + (1 + ((1 + 8) + (1 + ((1 + 8) + (1 + (1 + (1 + ((1 + 1244) + 0)))))))))))))))))))))))))))))))))))))))))))))) = 1733)
  apply rt_smallInt 6 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 9 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 10 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 2) (ByteArray.mk #[0x68, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 11 (by decide)) (by decide) (by decide)
  rw [p3q_enc_360]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 12 (by decide)) (fitsNum_small 360 (by decide)) (by change 360 ≤ fri376.size; omega)
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 13 (by decide))
  apply rt_smallInt 9 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 14 (by decide))
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 15 (by decide)) (fitsNum_small 9 (by decide)) rfl
  apply rt_smallInt 16 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 16 (by decide))
  apply rt_mod hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 17 (by decide)) (p3q_fits_nat qIdx (by omega)) (fitsNum_small 16 (by decide)) (by decide) (by rw [p3q_tmod16_nat]; exact p3q_fits_nat (qIdx % 16) (by omega))
  rw [p3q_tmod16_nat]
  apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 18 (by decide)) (by decide) (by decide)
  rw [p3q_enc_24]
  apply rt_mul hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 19 (by decide)) (p3q_fits_nat (qIdx % 16) (by omega)) (fitsNum_small 24 (by decide)) (by rw [p3q_mul_nat]; exact p3q_fits_nat pos (by omega))
  rw [p3q_mul_nat]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 20 (by decide)) (p3q_fits_nat pos (by omega)) (by change pos ≤ fri360.size; omega)
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 21 (by decide))
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 22 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 23 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 24 (by decide)) (by rw [ba_data_append, Array.size_append]; change (fri360.extract 0 pos).size + enc24.size ≤ 10000; omega)
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 25 (by decide))
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 26 (by decide)) (by rw [ba_data_append, Array.size_append]; change (fri360.extract 0 pos ++ enc24).size + (fri360.extract pos fri360.size).size ≤ 10000; omega)
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 27 (by decide))
  apply rt_rot hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 28 (by decide))
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 29 (by decide)) (by rw [ba_data_append, Array.size_append]; change full384.size + fri16.size ≤ 10000; omega)
  apply rt_sha256 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 30 (by decide))
  apply rt_smallInt 6 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 31 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 32 (by decide)) (fitsNum_small 6 (by decide)) rfl
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 33 (by decide))
  apply rt_cat hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 34 (by decide)) (by rw [ba_data_append, Array.size_append]; change leaf100.size + (Sha256.sha256 (full384 ++ fri16)).size ≤ 10000; omega)
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 35 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 36 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 37 (by decide))
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 38 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c8 39 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 0 (by decide))
  apply rt_rot hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 1 (by decide))
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 2 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 3 (by decide))
  apply rt_push (.direct 1) p3FnId_29 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 4 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn29 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 5 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_29) decode_p3FnBody_29
    ⟨hcfg, rfl, rfl, 16, full384, _, by decide, by decide, hfullSz, rfl, rfl, rfl⟩
  rw [p3Pack26Push_16]
  apply rt_push (.direct 1) p3FnId_52 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn52 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_52) decode_p3FnBody_52
    ⟨hcfg, rfl, rfl, rfl, _, encodeScriptNum r0.c0, encodeScriptNum r0.c1, encodeScriptNum r0.c2, encodeScriptNum r1.c0,
     h52a_1, h52a_2, h52a_3, h52a_4, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_52 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn52 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 9 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_52) decode_p3FnBody_52
    ⟨hcfg, rfl, rfl, rfl, _, encodeScriptNum r1.c1, encodeScriptNum r1.c2, encodeScriptNum r2.c0, encodeScriptNum r2.c1,
     h52b_1, h52b_2, h52b_3, h52b_4, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_52 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 10 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn52 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 11 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_52) decode_p3FnBody_52
    ⟨hcfg, rfl, rfl, rfl, _, encodeScriptNum r2.c2, encodeScriptNum r3.c0, encodeScriptNum r3.c1, encodeScriptNum r3.c2,
     h52c_1, h52c_2, h52c_3, h52c_4, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x1d]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 12 (by decide)) (by decide) (by decide)
  rw [p3q_enc_29]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 13 (by decide)) (fitsNum_small 29 (by decide)) rfl
  apply rt_push (.direct 1) p3FnId_8 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 14 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn8 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 15 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_8) decode_p3FnBody_8
    ⟨hcfg, htbl, rfl, rfl, rfl, invGhi, r3, r2, r1, r0,
     y 0, y 1, y 2, y 3, y 4, y 5, y 6, y 7, y 8, y 9, y 10, y 11, y 12, y 13, y 14, y 15,
     t0a0, t0a1, t0a2, t0b0, t0b1, t0b2, t0c0, t0c1, t0c2,
     t1a0, t1a1, t1a2, t1b0, t1b1, t1b2, t1c0, t1c1, t1c2,
     t2a0, t2a1, t2a2, t2b0, t2b1, t2b2, t2c0, t2c1, t2c2,
     t3a0, t3a1, t3a2, t3b0, t3b1, t3b2, t3c0, t3c1, t3c2,
     fa0, fa1, fa2, fb0, fb1, fb2, fc0, fc1, fc2, _,
     hinvGhiC, hbf.1, hbf.2.1, hbf.2.2.1, hbf.2.2.2.1, hbf.2.2.2.2, rfl, rfl⟩
  exact runsTo_refl _

private theorem p3_fn2_seg7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (bfOut invGhi gFull : Int) (bf78 leaf132 : ByteArray) (rest : List ByteArray)
    (hbfFit : FitsNum bfOut) (hbfPad : padScriptNum (encodeScriptNum bfOut) 78 = some bf78) (hbfSz : bf78.size = 78)
    (hbf0nn : 0 ≤ decodeScriptNum (bf78.extract 0 26))
    (hbf1nn : 0 ≤ decodeScriptNum ((bf78.extract 26 bf78.size).extract 0 26))
    (hbf2nn : 0 ≤ decodeScriptNum ((bf78.extract 26 bf78.size).extract 26 (bf78.extract 26 bf78.size).size))
    (hinvGhiC : FpCanon invGhi) (hgFullC : FpCanon gFull) :
    let bf0 := bf78.extract 0 26
    let bf1 := (bf78.extract 26 bf78.size).extract 0 26
    let bf2 := (bf78.extract 26 bf78.size).extract 26 (bf78.extract 26 bf78.size).size
    let sc0 := fpMul (decodeScriptNum bf0 % P) p3Inv16
    let sc1 := fpMul (decodeScriptNum bf1 % P) p3Inv16
    let sc2 := fpMul (decodeScriptNum bf2 % P) p3Inv16
    let p16 := p3Pow16 gFull
    RunsTo 114
      { ops := p3FnOps_2, ip := 376, codeSep := cs,
        stack := encodeScriptNum bfOut :: leaf132 :: encodeScriptNum invGhi :: encodeScriptNum gFull :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 397, codeSep := cs,
        stack := encodeScriptNum p16 :: encodeScriptNum p16 ::
                 encodeScriptNum sc2 :: encodeScriptNum sc1 :: encodeScriptNum sc0 :: leaf132 :: rest,
        altStack := encodeScriptNum (Int.ofNat 31) :: alt, controlStack := .loop 396 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let bf0 := bf78.extract 0 26
  let bfRem := bf78.extract 26 bf78.size
  let bf1 := bfRem.extract 0 26
  let bf2 := bfRem.extract 26 bfRem.size
  have hremSz : bfRem.size = 52 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hbf0Sz : bf0.data.size = 26 := by change bf0.size = 26; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hbf1Sz : bf1.data.size = 26 := by change bf1.size = 26; rw [ba_size_extract _ _ _ (by decide)]; omega
  have hbf2Sz : bf2.data.size = 26 := by change bf2.size = 26; rw [ba_size_extract _ _ _ (by omega)]; omega
  have higSq := p3q_mul_canon_fits hinvGhiC hinvGhiC
  have hgfSq := p3q_mul_canon_fits hgFullC hgFullC
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 11) + (1 + ((1 + 11) + (1 + ((1 + 11) + (1 + ((1 + 30) + (1 + (1 + ((1 + 30) + (1 + (1 + (1 + (1 + 0)))))))))))))))))))) = 114)
  apply rt_push (.direct 1) (ByteArray.mk #[0x4e]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 16 (by decide)) (by decide) (by decide)
  rw [p3q_enc_78]
  apply rt_num2bin hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 17 (by decide)) (fitsNum_small 78 (by decide)) (by decide) hbfFit hbfPad
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 18 (by decide)) (by decide) (by decide)
  rw [p3q_enc_26]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 19 (by decide)) (fitsNum_small 26 (by decide)) (by change 26 ≤ bf78.size; omega)
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 20 (by decide)) (by decide) (by decide)
  rw [p3q_enc_26]
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 21 (by decide)) (fitsNum_small 26 (by decide)) (by change 26 ≤ bfRem.size; omega)
  apply rt_push (.direct 1) p3FnId_35 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 22 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn35 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 23 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_35) decode_p3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, bf2, bf1, bf0, _, by omega, p3_fits_decode_le100 bf0 (by omega), hbf0nn, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_35 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 24 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn35 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 25 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_35) decode_p3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, _, bf2, bf1, _, by omega, p3_fits_decode_le100 bf1 (by omega), hbf1nn, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_35 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 26 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn35 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 27 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_35) decode_p3FnBody_35
    ⟨hcfg, htbl, rfl, rfl, rfl, _, _, bf2, _, by omega, p3_fits_decode_le100 bf2 (by omega), hbf2nn, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_46 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 28 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn46 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 29 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_46) decode_p3FnBody_46
    ⟨hcfg, htbl, rfl, rfl, rfl, invGhi, _, _, _, leaf132, _, p3q_canon_fits hinvGhiC, higSq.1, higSq.2, rfl, rfl⟩
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 30 (by decide))
  apply rt_push (.direct 1) p3FnId_46 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 31 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn46 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 32 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_46) decode_p3FnBody_46
    ⟨hcfg, htbl, rfl, rfl, rfl, gFull, _, _, _, leaf132, _, p3q_canon_fits hgFullC, hgfSq.1, hgfSq.2, rfl, rfl⟩
  apply rt_dup hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 33 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 34 (by decide)) (by decide) (by decide)
  rw [p3q_enc_31]
  apply rt_toAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c9 35 (by decide))
  exact runsTo_begin
    { ops := p3FnOps_2, ip := 396, codeSep := cs,
      stack := encodeScriptNum (p3Pow16 gFull) :: encodeScriptNum (p3Pow16 gFull) ::
               encodeScriptNum (fpMul (decodeScriptNum bf2 % P) p3Inv16) ::
               encodeScriptNum (fpMul (decodeScriptNum bf1 % P) p3Inv16) ::
               encodeScriptNum (fpMul (decodeScriptNum bf0 % P) p3Inv16) :: leaf132 :: rest,
      altStack := encodeScriptNum (Int.ofNat 31) :: alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn2_lt 396 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c9 36 (by decide)))

private theorem p3_fn2_seg8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (p16 p16_32 f1b31 : Int) (ps31 mid7 tbl post : List ByteArray)
    (hps31 : ps31.length = 31) (hmid7 : mid7.length = 7)
    (ht31 : tbl[31]? = some (encodeScriptNum f1b31)) :
    RunsTo 7
      { ops := p3FnOps_2, ip := 405, codeSep := cs,
        stack := encodeScriptNum p16 :: encodeScriptNum p16_32 :: ps31 ++ mid7 ++ tbl ++ post,
        altStack := encodeScriptNum 0 :: alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 412, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 31) :: encodeScriptNum f1b31 :: ps31 ++ mid7 ++ tbl ++ post,
        altStack := encodeScriptNum p16_32 :: alt, controlStack := .loop 411 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hp69 : (ps31 ++ mid7 ++ tbl ++ post)[69]? = some (encodeScriptNum f1b31) := by
    have h := p3q_get_mid (ps31 ++ mid7) tbl post 31 (encodeScriptNum f1b31) ht31
    rw [show (ps31 ++ mid7).length + 31 = 69 from by simp only [List.length_append, hps31, hmid7]] at h
    simpa [List.append_assoc] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = 7)
  apply rt_fromAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 5 (by decide))
  apply rt_2drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 6 (by decide))
  apply rt_toAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 7 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x45]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 8 (by decide)) (by decide) (by decide)
  rw [p3q_enc_69]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 9 (by decide)) (fitsNum_small 69 (by decide)) (item := encodeScriptNum f1b31) hp69
  apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 10 (by decide)) (by decide) (by decide)
  rw [p3q_enc_31]
  exact runsTo_begin
    { ops := p3FnOps_2, ip := 411, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat 31) :: encodeScriptNum f1b31 :: ps31 ++ mid7 ++ tbl ++ post,
      altStack := encodeScriptNum p16_32 :: alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn2_lt 411 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 11 (by decide)))

private theorem p3_fn2_seg9 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (accFinal : Int) (accFinal204 : ByteArray) (rest : List ByteArray)
    (hfit : FitsNum accFinal) (hpad : padScriptNum (encodeScriptNum accFinal) 204 = some accFinal204) :
    RunsTo 4
      { ops := p3FnOps_2, ip := 424, codeSep := cs,
        stack := encodeScriptNum 0 :: encodeScriptNum accFinal :: rest,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 428, codeSep := cs,
        stack := accFinal204 :: rest,
        altStack := alt, controlStack := .loop 427 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 24 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0xcc, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 25 (by decide)) (by decide) (by decide)
  rw [p3q_enc_204]
  apply rt_num2bin hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 26 (by decide)) (fitsNum_small 204 (by decide)) (by decide) hfit hpad
  exact runsTo_begin
    { ops := p3FnOps_2, ip := 427, codeSep := cs,
      stack := accFinal204 :: rest, altStack := alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn2_lt 427 (by decide)) (p3q_get_eq rfl _ _ _ (p3Fn2_op_c10 27 (by decide)))

private theorem p3_fn2_seg10 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ByteArray)
    (p16_32 sc0 sc1 sc2 : Int)
    (leaf132 proofs2176 caps : ByteArray) (qIdx mIdx q endQ : Nat) (tbl qBlobs : List ByteArray)
    (hc0 : c0.size = 17) (hc1 : c1.size = 17) (hc2 : c2.size = 17) (hc3 : c3.size = 17)
    (hc4 : c4.size = 17) (hc5 : c5.size = 17) (hc6 : c6.size = 17) (hc7 : c7.size = 17)
    (hc8 : c8.size = 17) (hc9 : c9.size = 17) (hc10 : c10.size = 17) (hc11 : c11.size = 17)
    (hn0 : 0 ≤ decodeScriptNum c0) (hn1 : 0 ≤ decodeScriptNum c1) (hn2 : 0 ≤ decodeScriptNum c2)
    (hn3 : 0 ≤ decodeScriptNum c3) (hn4 : 0 ≤ decodeScriptNum c4) (hn5 : 0 ≤ decodeScriptNum c5)
    (hn6 : 0 ≤ decodeScriptNum c6) (hn7 : 0 ≤ decodeScriptNum c7) (hn8 : 0 ≤ decodeScriptNum c8)
    (hn9 : 0 ≤ decodeScriptNum c9) (hn10 : 0 ≤ decodeScriptNum c10) (hn11 : 0 ≤ decodeScriptNum c11)
    (hp16C : FpCanon p16_32) (hsc0C : FpCanon sc0) (hsc1C : FpCanon sc1) (hsc2C : FpCanon sc2)
    (hleaf132 : leaf132.size = 132) (hproofs2176 : proofs2176.size = 2176)
    (ht255 : tbl[255]? = some caps)
    (hmIdxEq : decodeScriptNum (leaf132.extract 0 4) = Int.ofNat mIdx) (hmIdxLt : mIdx < 256 ^ 8)
    (heq0 : (((((decodeScriptNum c9 * p16_32 + decodeScriptNum c6) % P) * p16_32 + decodeScriptNum c3) % P) * p16_32 + decodeScriptNum c0) % P = sc0)
    (heq1 : (((((decodeScriptNum c10 * p16_32 + decodeScriptNum c7) % P) * p16_32 + decodeScriptNum c4) % P) * p16_32 + decodeScriptNum c1) % P = sc1)
    (heq2 : (((((decodeScriptNum c11 * p16_32 + decodeScriptNum c8) % P) * p16_32 + decodeScriptNum c5) % P) * p16_32 + decodeScriptNum c2) % P = sc2)
    (hm0 :
      let l0 := leaf132.extract 4 leaf132.size
      let fin := p3MerkleClimbPairs 9 (mIdx + 8388608) (l0.extract 0 32) (proofs2176.extract 0 576)
      32 ≤ fin.1 ∧ 2048 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
      fin.2.1 = (caps.extract (2048 + (fin.1 - 32) * 32) caps.size).extract 0 32)
    (hm1 :
      let l1 := (leaf132.extract 4 leaf132.size).extract 32 (leaf132.extract 4 leaf132.size).size
      let p1 := proofs2176.extract 576 proofs2176.size
      let fin := p3MerkleClimbPairs 9 (mIdx + 8388608) (l1.extract 0 32) (p1.extract 0 576)
      32 ≤ fin.1 ∧ 0 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
      fin.2.1 = (caps.extract (0 + (fin.1 - 32) * 32) caps.size).extract 0 32)
    (hm2 :
      let l1 := (leaf132.extract 4 leaf132.size).extract 32 (leaf132.extract 4 leaf132.size).size
      let l2 := l1.extract 32 l1.size
      let p1 := proofs2176.extract 576 proofs2176.size
      let p2 := p1.extract 576 p1.size
      let fin := p3MerkleClimbPairs 9 (mIdx + 8388608) (l2.extract 0 32) (p2.extract 0 576)
      32 ≤ fin.1 ∧ 1024 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
      fin.2.1 = (caps.extract (1024 + (fin.1 - 32) * 32) caps.size).extract 0 32)
    (hm3 :
      let l1 := (leaf132.extract 4 leaf132.size).extract 32 (leaf132.extract 4 leaf132.size).size
      let l2 := l1.extract 32 l1.size
      let l3 := l2.extract 32 l2.size
      let p1 := proofs2176.extract 576 proofs2176.size
      let p2 := p1.extract 576 p1.size
      let p3 := p2.extract 576 p2.size
      let fin := p3MerkleClimbPairs 7 (mIdx / 2 ^ 4 + 524288) (l3.extract 0 32) (p3.extract 0 448)
      32 ≤ fin.1 ∧ 3072 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
      fin.2.1 = (caps.extract (3072 + (fin.1 - 32) * 32) caps.size).extract 0 32) :
    RunsTo 1976
      { ops := p3FnOps_2, ip := 434, codeSep := cs,
        stack := c11 :: c10 :: c9 :: c8 :: c7 :: c6 :: c5 :: c4 :: c3 :: c2 :: c1 :: c0 ::
                 encodeScriptNum sc2 :: encodeScriptNum sc1 :: encodeScriptNum sc0 :: leaf132 ::
                 encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) ::
                 encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := encodeScriptNum p16_32 :: proofs2176 :: alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_2, ip := 500, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hf0 := p3_fits_decode_le100 c0 (by change c0.size ≤ 100; omega)
  have hf1 := p3_fits_decode_le100 c1 (by change c1.size ≤ 100; omega)
  have hf2 := p3_fits_decode_le100 c2 (by change c2.size ≤ 100; omega)
  have hf3 := p3_fits_decode_le100 c3 (by change c3.size ≤ 100; omega)
  have hf4 := p3_fits_decode_le100 c4 (by change c4.size ≤ 100; omega)
  have hf5 := p3_fits_decode_le100 c5 (by change c5.size ≤ 100; omega)
  have hf6 := p3_fits_decode_le100 c6 (by change c6.size ≤ 100; omega)
  have hf7 := p3_fits_decode_le100 c7 (by change c7.size ≤ 100; omega)
  have hf8 := p3_fits_decode_le100 c8 (by change c8.size ≤ 100; omega)
  have hf9 := p3_fits_decode_le100 c9 (by change c9.size ≤ 100; omega)
  have hf10 := p3_fits_decode_le100 c10 (by change c10.size ≤ 100; omega)
  have hf11 := p3_fits_decode_le100 c11 (by change c11.size ≤ 100; omega)
  have h1_0 := p3q_fn37_pre hp16C hn9 (p3q_dec17_lt hc9) hn6 (p3q_dec17_lt hc6)
  have h1_1 := p3q_fn37_pre hp16C hn10 (p3q_dec17_lt hc10) hn7 (p3q_dec17_lt hc7)
  have h1_2 := p3q_fn37_pre hp16C hn11 (p3q_dec17_lt hc11) hn8 (p3q_dec17_lt hc8)
  let e0_1 := (decodeScriptNum c9 * p16_32 + decodeScriptNum c6) % P
  let e1_1 := (decodeScriptNum c10 * p16_32 + decodeScriptNum c7) % P
  let e2_1 := (decodeScriptNum c11 * p16_32 + decodeScriptNum c8) % P
  have hP18 : P < (256 ^ 18 : Int) := by unfold P pGoldilocks; decide
  have he01C : FpCanon e0_1 := p3q_modP_canon
  have he11C : FpCanon e1_1 := p3q_modP_canon
  have he21C : FpCanon e2_1 := p3q_modP_canon
  have h2_0 := p3q_fn37_pre hp16C he01C.1 (by have := he01C.2; omega) hn3 (p3q_dec17_lt hc3)
  have h2_1 := p3q_fn37_pre hp16C he11C.1 (by have := he11C.2; omega) hn4 (p3q_dec17_lt hc4)
  have h2_2 := p3q_fn37_pre hp16C he21C.1 (by have := he21C.2; omega) hn5 (p3q_dec17_lt hc5)
  let e0_2 := (e0_1 * p16_32 + decodeScriptNum c3) % P
  let e1_2 := (e1_1 * p16_32 + decodeScriptNum c4) % P
  let e2_2 := (e2_1 * p16_32 + decodeScriptNum c5) % P
  have he02C : FpCanon e0_2 := p3q_modP_canon
  have he12C : FpCanon e1_2 := p3q_modP_canon
  have he22C : FpCanon e2_2 := p3q_modP_canon
  have h3_0 := p3q_fn37_pre hp16C he02C.1 (by have := he02C.2; omega) hn0 (p3q_dec17_lt hc0)
  have h3_1 := p3q_fn37_pre hp16C he12C.1 (by have := he12C.2; omega) hn1 (p3q_dec17_lt hc1)
  have h3_2 := p3q_fn37_pre hp16C he22C.1 (by have := he22C.2; omega) hn2 (p3q_dec17_lt hc2)
  let e0_3 := (e0_2 * p16_32 + decodeScriptNum c0) % P
  let e1_3 := (e1_2 * p16_32 + decodeScriptNum c1) % P
  let e2_3 := (e2_2 * p16_32 + decodeScriptNum c2) % P
  have he03C : FpCanon e0_3 := p3q_modP_canon
  have he13C : FpCanon e1_3 := p3q_modP_canon
  have he23C : FpCanon e2_3 := p3q_modP_canon
  have hmod0 : e0_3 % P = sc0 := by rw [Int.emod_emod]; exact heq0
  have hmod1 : e1_3 % P = sc1 := by rw [Int.emod_emod]; exact heq1
  have hmod2 : e2_3 % P = sc2 := by rw [Int.emod_emod]; exact heq2
  have hl4Sz : (leaf132.extract 0 4).data.size = 4 := by change (leaf132.extract 0 4).size = 4; rw [ba_size_extract _ _ _ (by decide)]; omega
  let l0 := leaf132.extract 4 leaf132.size
  let l1 := l0.extract 32 l0.size
  let l2 := l1.extract 32 l1.size
  let l3 := l2.extract 32 l2.size
  let p1 := proofs2176.extract 576 proofs2176.size
  let p2 := p1.extract 576 p1.size
  let p3 := p2.extract 576 p2.size
  have hl0Sz : l0.size = 128 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hl1Sz : l1.size = 96 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hl2Sz : l2.size = 64 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hl3Sz : l3.size = 32 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hp1Sz : p1.size = 1600 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hp2Sz : p2.size = 1024 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hp3Sz : p3.size = 448 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hl4Empty : l3.extract 32 l3.size = ByteArray.empty :=
    p3_ba_eq_empty_of_size_zero (by change (l3.extract 32 l3.size).size = 0; rw [ba_size_extract _ _ _ (by omega), hl3Sz]; omega)
  have hp4Empty : p3.extract 448 p3.size = ByteArray.empty :=
    p3_ba_eq_empty_of_size_zero (by change (p3.extract 448 p3.size).size = 0; rw [ba_size_extract _ _ _ (by omega), hp3Sz]; omega)
  have hpickCap : ∀ (a b : ByteArray),
      ([a, b, encodeScriptNum (Int.ofNat mIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] ++ tbl ++ qBlobs)[260]? = some caps := by
    intro a b
    have h := p3q_get_mid [a, b, encodeScriptNum (Int.ofNat mIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)] tbl qBlobs 255 caps ht255
    simpa [List.append_assoc] using h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 47) + (1 + ((1 + 47) + (1 + ((1 + 47) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 467) + (1 + (1 + ((1 + 467) + (1 + (1 + ((1 + 467) + (1 + (1 + (1 + (1 + (1 + ((1 + (92 + 92 * 3)) + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 1976)
  apply rt_smallInt 2 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 34 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 35 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_bin2num hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 36 (by decide)) (by change c9.size ≤ 10000; omega) hf9
  apply rt_smallInt 2 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 37 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 38 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_bin2num hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c10 39 (by decide)) (by change c10.size ≤ 10000; omega) hf10
  apply rt_smallInt 2 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 0 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 1 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_bin2num hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 2 (by decide)) (by change c11.size ≤ 10000; omega) hf11
  apply rt_fromAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 3 (by decide))
  apply rt_push (.direct 1) p3FnId_37 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 4 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn37 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 5 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_37) decode_p3FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, p16_32, decodeScriptNum c9, decodeScriptNum c10, decodeScriptNum c11, c6, c7, c8, _,
     by change c6.size ≤ 10000; omega, by change c7.size ≤ 10000; omega, by change c8.size ≤ 10000; omega,
     p3q_canon_fits hp16C, hf9, hf10, hf11, hf6, hf7, hf8,
     h1_0.1, h1_0.2.1, h1_0.2.2, h1_1.1, h1_1.2.1, h1_1.2.2, h1_2.1, h1_2.2.1, h1_2.2.2, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_37 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 6 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn37 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_37) decode_p3FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, p16_32, e0_1, e1_1, e2_1, c3, c4, c5, _,
     by change c3.size ≤ 10000; omega, by change c4.size ≤ 10000; omega, by change c5.size ≤ 10000; omega,
     p3q_canon_fits hp16C, p3q_canon_fits he01C, p3q_canon_fits he11C, p3q_canon_fits he21C, hf3, hf4, hf5,
     h2_0.1, h2_0.2.1, h2_0.2.2, h2_1.1, h2_1.2.1, h2_1.2.2, h2_2.1, h2_2.2.1, h2_2.2.2, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_37 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn37 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 9 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_37) decode_p3FnBody_37
    ⟨hcfg, htbl, rfl, rfl, rfl, p16_32, e0_2, e1_2, e2_2, c0, c1, c2, _,
     by change c0.size ≤ 10000; omega, by change c1.size ≤ 10000; omega, by change c2.size ≤ 10000; omega,
     p3q_canon_fits hp16C, p3q_canon_fits he02C, p3q_canon_fits he12C, p3q_canon_fits he22C, hf0, hf1, hf2,
     h3_0.1, h3_0.2.1, h3_0.2.2, h3_1.1, h3_1.2.1, h3_1.2.2, h3_2.1, h3_2.2.1, h3_2.2.2, rfl, rfl⟩
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 10 (by decide))
  apply rt_rot hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 11 (by decide))
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 12 (by decide)) (by decide) (by decide)
  rw [p3q_enc_P]
  apply rt_modP hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 13 (by decide)) (p3q_canon_fits he03C) he03C.1
  apply rt_smallInt 5 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 14 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 15 (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_numEqVerify hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 16 (by decide)) (p3q_canon_fits p3q_modP_canon) (p3q_canon_fits hsc0C) hmod0
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 17 (by decide))
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 18 (by decide)) (by decide) (by decide)
  rw [p3q_enc_P]
  apply rt_modP hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 19 (by decide)) (p3q_canon_fits he13C) he13C.1
  apply rt_smallInt 3 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 20 (by decide))
  apply rt_roll hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 21 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_numEqVerify hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 22 (by decide)) (p3q_canon_fits p3q_modP_canon) (p3q_canon_fits hsc1C) hmod1
  apply rt_push (.direct 9) (ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 23 (by decide)) (by decide) (by decide)
  rw [p3q_enc_P]
  apply rt_modP hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 24 (by decide)) (p3q_canon_fits he23C) he23C.1
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 25 (by decide))
  apply rt_numEqVerify hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 26 (by decide)) (p3q_canon_fits p3q_modP_canon) (p3q_canon_fits hsc2C) hmod2
  apply rt_nip hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 27 (by decide))
  apply rt_toAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 28 (by decide))
  apply rt_fromAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 29 (by decide))
  apply rt_fromAlt hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 30 (by decide))
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 31 (by decide))
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 32 (by decide))
  apply rt_split hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 33 (by decide)) (fitsNum_small 4 (by decide)) (by change 4 ≤ leaf132.size; omega)
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 34 (by decide))
  apply rt_bin2num hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 35 (by decide)) (by omega) (p3_fits_decode_le100 _ (by omega))
  rw [hmIdxEq]
  apply rt_swap hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 36 (by decide))
  apply rt_rot hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 37 (by decide))
  apply rt_push (.direct 2) (ByteArray.mk #[0x04, 0x01]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 38 (by decide)) (by decide) (by decide)
  rw [p3q_enc_260]
  apply rt_pick hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c11 39 (by decide)) (fitsNum_small 260 (by decide)) (item := caps) (hpickCap proofs2176 l0)
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x08]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 0 (by decide)) (by decide) (by decide)
  rw [p3q_enc_2048]
  apply rt_push (.direct 1) p3FnId_61 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 1 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn61 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 2 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_61) decode_p3FnBody_61
    ⟨hcfg, htbl, rfl, rfl, rfl, 2048, mIdx, caps, proofs2176, l0, caps, _, by decide, hmIdxLt, by omega, by omega,
     hm0.1, hm0.2.1, hm0.2.2, hpickCap p1 l1, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 3 (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_push (.direct 1) p3FnId_61 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 4 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn61 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 5 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_61) decode_p3FnBody_61
    ⟨hcfg, htbl, rfl, rfl, rfl, 0, mIdx, caps, p1, l1, caps, _, by decide, hmIdxLt, by omega, by omega,
     hm1.1, hm1.2.1, hm1.2.2, hpickCap p2 l2, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x04]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 6 (by decide)) (by decide) (by decide)
  rw [p3q_enc_1024]
  apply rt_push (.direct 1) p3FnId_61 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 7 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn61 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 8 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_61) decode_p3FnBody_61
    ⟨hcfg, htbl, rfl, rfl, rfl, 1024, mIdx, caps, p2, l2, caps, _, by decide, hmIdxLt, by omega, by omega,
     hm2.1, hm2.2.1, hm2.2.2, hpickCap p3 l3, rfl, rfl⟩
  apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x0c]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 9 (by decide)) (by decide) (by decide)
  rw [p3q_enc_3072]
  apply rt_smallInt 4 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 10 (by decide))
  apply rt_push (.direct 3) (ByteArray.mk #[0x00, 0x00, 0x08]) hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 11 (by decide)) (by decide) (by decide)
  rw [p3q_enc_524288]
  apply rt_smallInt 7 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 12 (by decide))
  apply rt_push (.direct 1) p3FnId_15 hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 13 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn15 hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 14 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_15) decode_p3FnBody_15
    ⟨hcfg, htbl, rfl, rfl, 3, 524288, 4, 3072, mIdx, caps, p3, l3, _, rfl, by decide, by decide, by decide, by decide, by decide, hmIdxLt,
     by omega, by omega, hm3.1, hm3.2.1, hm3.2.2, rfl, rfl⟩
  rw [hp4Empty, hl4Empty]
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 15 (by decide)) (by decide) (by decide)
  apply rt_eqVerify hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 16 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 17 (by decide)) (by decide) (by decide)
  apply rt_eqVerify hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 18 (by decide)) rfl
  apply rt_drop hact (p3_fn2_lt _ (by decide)) (p3Fn2_op_c12 19 (by decide))
  exact runsTo_refl _

/-! ## Master Single-Query Predicate & Certified `fn[2]` (`id=0x4b`, 500 ops) -/

/-- Phase 1 of `fn[2]`: twiddle lookup, leaf-100 hashing, 74-element DEEP dot product, and Montgomery batch-inverse check. -/
def P3QueryPhase1Valid (tbl : List ByteArray) (q qIdx : Nat) (qBlob qIdx4 acc108 : ByteArray)
    (tw5 tw4 tw3 tw2 tw1 tw0 acc1 z1 x1 y1 z2 x2' y2 : Int) : Prop :=
  let gHi := fpMul (fpMul (fpMul (fpMul tw5 tw4) tw3) tw2) tw1
  let gFull := fpMul gHi tw0
  let xSh := (gFull * 7) % P
  let main1136 := qBlob.extract 0 1136
  let b64 := main1136.extract 0 64
  let rA := main1136.extract 64 main1136.size
  let b176 := rA.extract 0 176
  let rB := rA.extract 176 rA.size
  let b512 := rB.extract 0 512
  let rC := rB.extract 512 rB.size
  let inv8 := rC.extract 376 rC.size
  let xs74 := p3Fn2Unpack64 b512 8 [] ++ p3UnpackU64Push (b176.extract 0 160) 20 [] ++ p3UnpackU64Push (b64.extract 0 48) 6 []
  let inv := decodeScriptNum (inv8 ++ zeroByte)
  let d1 := fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh)
  let d2 := fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh)
  let invGhi := fpMul inv (fpMul d1 d2)
  qIdx < 2 ^ 24 ∧
  tbl[254 - q]? = some (encodeScriptNum (Int.ofNat qIdx)) ∧
  tbl[127 - (qIdx / 16) % 16]? = some (encodeScriptNum tw5) ∧
  tbl[111 - (qIdx / 256) % 16]? = some (encodeScriptNum tw4) ∧
  tbl[95 - (qIdx / 4096) % 16]? = some (encodeScriptNum tw3) ∧
  tbl[79 - (qIdx / 65536) % 16]? = some (encodeScriptNum tw2) ∧
  tbl[63 - qIdx / 1048576]? = some (encodeScriptNum tw1) ∧
  tbl[47 - qIdx % 16]? = some (encodeScriptNum tw0) ∧
  FpCanon tw5 ∧ FpCanon tw4 ∧ FpCanon tw3 ∧ FpCanon tw2 ∧ FpCanon tw1 ∧ FpCanon tw0 ∧
  padScriptNum (encodeScriptNum (Int.ofNat qIdx)) 4 = some qIdx4 ∧ qIdx4.size = 4 ∧
  0 ≤ inv ∧ inv < P ∧
  P3Fn2DotRun tbl 74 0 xs74 acc1 ∧
  FitsNum acc1 ∧ padScriptNum (encodeScriptNum acc1) 108 = some acc108 ∧ acc108.size = 108 ∧
  p3Fn2Unpack18Nonneg 6 acc108 ∧
  tbl[237]? = some (encodeScriptNum z1) ∧ tbl[236]? = some (encodeScriptNum x1) ∧ tbl[235]? = some (encodeScriptNum y1) ∧
  tbl[228]? = some (encodeScriptNum z2) ∧ tbl[227]? = some (encodeScriptNum x2') ∧ tbl[226]? = some (encodeScriptNum y2) ∧
  FpCanon z1 ∧ FpCanon x1 ∧ FpCanon y1 ∧ FpCanon z2 ∧ FpCanon x2' ∧ FpCanon y2 ∧
  (invGhi * gHi) % P = 1

/-- Phase 2 of `fn[2]`: DEEP quotient combination, 24B encoding, FRI leaf-132 splice, and 16-arity butterfly. -/
def P3QueryPhase2Valid (tbl : List ByteArray) (qIdx : Nat) (qBlob acc108 e0 e1 e2 bf78 : ByteArray)
    (tw5 tw4 tw3 tw2 tw1 tw0 z1 x1 y1 z2 x2' y2 : Int)
    (u1 b1 c1 u2 b2 c2 r0 r1 r2 r3 : P3EF3)
    (t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 : Nat)
    (t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 : Nat)
    (t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 : Nat)
    (t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 : Nat)
    (fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 : Nat) : Prop :=
  let gHi := fpMul (fpMul (fpMul (fpMul tw5 tw4) tw3) tw2) tw1
  let gFull := fpMul gHi tw0
  let xSh := (gFull * 7) % P
  let x2 := fpMul xSh xSh
  let main1136 := qBlob.extract 0 1136
  let rA := main1136.extract 64 main1136.size
  let rB := rA.extract 176 rA.size
  let rC := rB.extract 512 rB.size
  let fri376 := rC.extract 0 376
  let inv8 := rC.extract 376 rC.size
  let inv := decodeScriptNum (inv8 ++ zeroByte)
  let d1 := fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh)
  let d2 := fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh)
  let invGhi := fpMul inv (fpMul d1 d2)
  let ig := fpMul inv gHi
  let invD1 := fpMul ig d2
  let invD2 := fpMul ig d1
  let l0 := decodeScriptNum ((p3Fn2Drop 18 0 acc108).extract 0 18) % P
  let l1 := decodeScriptNum ((p3Fn2Drop 18 1 acc108).extract 0 18) % P
  let l2 := decodeScriptNum ((p3Fn2Drop 18 2 acc108).extract 0 18) % P
  let l3 := decodeScriptNum ((p3Fn2Drop 18 3 acc108).extract 0 18) % P
  let l4 := decodeScriptNum ((p3Fn2Drop 18 4 acc108).extract 0 18) % P
  let l5 := decodeScriptNum ((p3Fn2Drop 18 5 acc108).extract 0 18) % P
  let q1 := p3Fn22Val c1 b1 ⟨l0, l1, l2⟩ u1 x2 xSh
  let q2 := p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh
  let comb : P3EF3 := ⟨(q1.c0 * invD1 + q2.c0 * invD2) % P, (q1.c1 * invD1 + q2.c1 * invD2) % P, (q1.c2 * invD1 + q2.c2 * invD2) % P⟩
  let fri360 := fri376.extract 0 360
  let pos := (qIdx % 16) * 24
  let full384 := (fri360.extract 0 pos ++ p3Encode24 comb) ++ fri360.extract pos fri360.size
  let y := fun j => p3Pack26Block ((p3Fn2Drop 24 j full384).extract 0 24)
  let f3 := p3Bf4Val (y 12) (y 13) (y 14) (y 15) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 invGhi)
    t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
  let f2 := p3Bf4Val (y 8) (y 9) (y 10) (y 11) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 invGhi)
    t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
  let f1 := p3Bf4Val (y 4) (y 5) (y 6) (y 7) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 invGhi)
    t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
  let f0 := p3Bf4Val (y 0) (y 1) (y 2) (y 3) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 invGhi)
    t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
  let bfOut := p3Bf4Val f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
    (fpMul (fpMul invGhi invGhi) (fpMul invGhi invGhi)) fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2
  tbl[219]? = some (encodeScriptNum u1.c0) ∧ tbl[218]? = some (encodeScriptNum u1.c1) ∧ tbl[217]? = some (encodeScriptNum u1.c2) ∧
  tbl[234]? = some (encodeScriptNum b1.c0) ∧ tbl[233]? = some (encodeScriptNum b1.c1) ∧ tbl[232]? = some (encodeScriptNum b1.c2) ∧
  tbl[231]? = some (encodeScriptNum c1.c0) ∧ tbl[230]? = some (encodeScriptNum c1.c1) ∧ tbl[229]? = some (encodeScriptNum c1.c2) ∧
  tbl[216]? = some (encodeScriptNum u2.c0) ∧ tbl[215]? = some (encodeScriptNum u2.c1) ∧ tbl[214]? = some (encodeScriptNum u2.c2) ∧
  tbl[225]? = some (encodeScriptNum b2.c0) ∧ tbl[224]? = some (encodeScriptNum b2.c1) ∧ tbl[223]? = some (encodeScriptNum b2.c2) ∧
  tbl[222]? = some (encodeScriptNum c2.c0) ∧ tbl[221]? = some (encodeScriptNum c2.c1) ∧ tbl[220]? = some (encodeScriptNum c2.c2) ∧
  u1.canonical ∧ b1.canonical ∧ c1.canonical ∧ u2.canonical ∧ b2.canonical ∧ c2.canonical ∧
  padScriptNum (encodeScriptNum comb.c0) 9 = some e0 ∧ e0.size = 9 ∧
  padScriptNum (encodeScriptNum comb.c1) 9 = some e1 ∧ e1.size = 9 ∧
  padScriptNum (encodeScriptNum comb.c2) 9 = some e2 ∧ e2.size = 9 ∧
  tbl[139]? = some (encodeScriptNum r0.c0) ∧ tbl[138]? = some (encodeScriptNum r0.c1) ∧ tbl[137]? = some (encodeScriptNum r0.c2) ∧
  tbl[136]? = some (encodeScriptNum r1.c0) ∧ tbl[135]? = some (encodeScriptNum r1.c1) ∧ tbl[134]? = some (encodeScriptNum r1.c2) ∧
  tbl[133]? = some (encodeScriptNum r2.c0) ∧ tbl[132]? = some (encodeScriptNum r2.c1) ∧ tbl[131]? = some (encodeScriptNum r2.c2) ∧
  tbl[130]? = some (encodeScriptNum r3.c0) ∧ tbl[129]? = some (encodeScriptNum r3.c1) ∧ tbl[128]? = some (encodeScriptNum r3.c2) ∧
  P3Bf4Valid (y 12) (y 13) (y 14) (y 15) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 invGhi)
    t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 ∧
  P3Bf4Valid (y 8) (y 9) (y 10) (y 11) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 invGhi)
    t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 ∧
  P3Bf4Valid (y 4) (y 5) (y 6) (y 7) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 invGhi)
    t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 ∧
  P3Bf4Valid (y 0) (y 1) (y 2) (y 3) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 invGhi)
    t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 ∧
  P3Bf4Valid f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2 (fpMul (fpMul invGhi invGhi) (fpMul invGhi invGhi))
    fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 ∧
  FitsNum bfOut ∧ padScriptNum (encodeScriptNum bfOut) 78 = some bf78 ∧ bf78.size = 78

/-- Phase 3 of `fn[2]`: final-poly Horner evaluation equality and 4-tree Merkle cap-5 authentication. -/
def P3QueryPhase3Valid (tbl : List ByteArray) (qIdx mIdx : Nat)
    (qBlob qIdx4 acc108 bf78 accFinal204 caps : ByteArray)
    (tw5 tw4 tw3 tw2 tw1 tw0 z1 x1 y1 z2 x2' y2 f1b31 accFinal : Int)
    (u1 b1 c1 u2 b2 c2 : P3EF3) : Prop :=
  let gHi := fpMul (fpMul (fpMul (fpMul tw5 tw4) tw3) tw2) tw1
  let gFull := fpMul gHi tw0
  let xSh := (gFull * 7) % P
  let x2 := fpMul xSh xSh
  let main1136 := qBlob.extract 0 1136
  let proofs2176 := qBlob.extract 1136 qBlob.size
  let b64 := main1136.extract 0 64
  let rA := main1136.extract 64 main1136.size
  let b176 := rA.extract 0 176
  let rB := rA.extract 176 rA.size
  let b512 := rB.extract 0 512
  let rC := rB.extract 512 rB.size
  let fri376 := rC.extract 0 376
  let inv8 := rC.extract 376 rC.size
  let leaf100 := ((qIdx4 ++ Sha256.sha256 b64) ++ Sha256.sha256 b176) ++ Sha256.sha256 b512
  let inv := decodeScriptNum (inv8 ++ zeroByte)
  let d1 := fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh)
  let d2 := fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh)
  let ig := fpMul inv gHi
  let invD1 := fpMul ig d2
  let invD2 := fpMul ig d1
  let l0 := decodeScriptNum ((p3Fn2Drop 18 0 acc108).extract 0 18) % P
  let l1 := decodeScriptNum ((p3Fn2Drop 18 1 acc108).extract 0 18) % P
  let l2 := decodeScriptNum ((p3Fn2Drop 18 2 acc108).extract 0 18) % P
  let l3 := decodeScriptNum ((p3Fn2Drop 18 3 acc108).extract 0 18) % P
  let l4 := decodeScriptNum ((p3Fn2Drop 18 4 acc108).extract 0 18) % P
  let l5 := decodeScriptNum ((p3Fn2Drop 18 5 acc108).extract 0 18) % P
  let q1 := p3Fn22Val c1 b1 ⟨l0, l1, l2⟩ u1 x2 xSh
  let q2 := p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh
  let comb : P3EF3 := ⟨(q1.c0 * invD1 + q2.c0 * invD2) % P, (q1.c1 * invD1 + q2.c1 * invD2) % P, (q1.c2 * invD1 + q2.c2 * invD2) % P⟩
  let fri360 := fri376.extract 0 360
  let fri16 := fri376.extract 360 fri376.size
  let pos := (qIdx % 16) * 24
  let full384 := (fri360.extract 0 pos ++ p3Encode24 comb) ++ fri360.extract pos fri360.size
  let leaf132 := leaf100 ++ Sha256.sha256 (full384 ++ fri16)
  let bf0 := bf78.extract 0 26
  let bf1 := (bf78.extract 26 bf78.size).extract 0 26
  let bf2 := (bf78.extract 26 bf78.size).extract 26 (bf78.extract 26 bf78.size).size
  let sc0 := fpMul (decodeScriptNum bf0 % P) p3Inv16
  let sc1 := fpMul (decodeScriptNum bf1 % P) p3Inv16
  let sc2 := fpMul (decodeScriptNum bf2 % P) p3Inv16
  let p16 := p3Pow16 gFull
  let p16_32 := p3Fn2PowTop 31 p16 p16
  let ps31 := p3Fn2PowChain 31 p16 p16 []
  let c := fun j => if j < 11 then (p3Fn2Drop 17 j accFinal204).extract 0 17 else p3Fn2Drop 17 11 accFinal204
  0 ≤ decodeScriptNum bf0 ∧ 0 ≤ decodeScriptNum bf1 ∧ 0 ≤ decodeScriptNum bf2 ∧
  tbl[31]? = some (encodeScriptNum f1b31) ∧
  P3Fn2FinalDotRun tbl 31 f1b31 ps31 accFinal ∧
  FitsNum accFinal ∧ padScriptNum (encodeScriptNum accFinal) 204 = some accFinal204 ∧ accFinal204.size = 204 ∧
  0 ≤ decodeScriptNum (c 0) ∧ 0 ≤ decodeScriptNum (c 1) ∧ 0 ≤ decodeScriptNum (c 2) ∧
  0 ≤ decodeScriptNum (c 3) ∧ 0 ≤ decodeScriptNum (c 4) ∧ 0 ≤ decodeScriptNum (c 5) ∧
  0 ≤ decodeScriptNum (c 6) ∧ 0 ≤ decodeScriptNum (c 7) ∧ 0 ≤ decodeScriptNum (c 8) ∧
  0 ≤ decodeScriptNum (c 9) ∧ 0 ≤ decodeScriptNum (c 10) ∧ 0 ≤ decodeScriptNum (c 11) ∧
  (((((decodeScriptNum (c 9) * p16_32 + decodeScriptNum (c 6)) % P) * p16_32 + decodeScriptNum (c 3)) % P) * p16_32 + decodeScriptNum (c 0)) % P = sc0 ∧
  (((((decodeScriptNum (c 10) * p16_32 + decodeScriptNum (c 7)) % P) * p16_32 + decodeScriptNum (c 4)) % P) * p16_32 + decodeScriptNum (c 1)) % P = sc1 ∧
  (((((decodeScriptNum (c 11) * p16_32 + decodeScriptNum (c 8)) % P) * p16_32 + decodeScriptNum (c 5)) % P) * p16_32 + decodeScriptNum (c 2)) % P = sc2 ∧
  tbl[255]? = some caps ∧
  decodeScriptNum (leaf132.extract 0 4) = Int.ofNat mIdx ∧ mIdx < 256 ^ 8 ∧
  (let l0 := leaf132.extract 4 leaf132.size
   let fin := p3MerkleClimbPairs 9 (mIdx + 8388608) (l0.extract 0 32) (proofs2176.extract 0 576)
   32 ≤ fin.1 ∧ 2048 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
   fin.2.1 = (caps.extract (2048 + (fin.1 - 32) * 32) caps.size).extract 0 32) ∧
  (let l1 := (leaf132.extract 4 leaf132.size).extract 32 (leaf132.extract 4 leaf132.size).size
   let p1 := proofs2176.extract 576 proofs2176.size
   let fin := p3MerkleClimbPairs 9 (mIdx + 8388608) (l1.extract 0 32) (p1.extract 0 576)
   32 ≤ fin.1 ∧ 0 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
   fin.2.1 = (caps.extract (0 + (fin.1 - 32) * 32) caps.size).extract 0 32) ∧
  (let l1 := (leaf132.extract 4 leaf132.size).extract 32 (leaf132.extract 4 leaf132.size).size
   let l2 := l1.extract 32 l1.size
   let p1 := proofs2176.extract 576 proofs2176.size
   let p2 := p1.extract 576 p1.size
   let fin := p3MerkleClimbPairs 9 (mIdx + 8388608) (l2.extract 0 32) (p2.extract 0 576)
   32 ≤ fin.1 ∧ 1024 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
   fin.2.1 = (caps.extract (1024 + (fin.1 - 32) * 32) caps.size).extract 0 32) ∧
  (let l1 := (leaf132.extract 4 leaf132.size).extract 32 (leaf132.extract 4 leaf132.size).size
   let l2 := l1.extract 32 l1.size
   let l3 := l2.extract 32 l2.size
   let p1 := proofs2176.extract 576 proofs2176.size
   let p2 := p1.extract 576 p1.size
   let p3 := p2.extract 576 p2.size
   let fin := p3MerkleClimbPairs 7 (mIdx / 2 ^ 4 + 524288) (l3.extract 0 32) (p3.extract 0 448)
   32 ≤ fin.1 ∧ 3072 + (fin.1 - 32) * 32 + 32 ≤ caps.size ∧
   fin.2.1 = (caps.extract (3072 + (fin.1 - 32) * 32) caps.size).extract 0 32)

/-- Complete algebraic and cryptographic validity predicate for a single Plonky3 FRI+DEEP+Merkle query
    verified by `fn[2]` (`id=0x4b`, `VERIFY_SINGLE_QUERY`, 500 ops) against the 256-entry table `tbl`. -/
def P3SingleQueryValid (tbl : List ByteArray) (q : Nat) (qBlob : ByteArray) : Prop :=
  tbl.length = 256 ∧ q < 17 ∧ qBlob.size = 3312 ∧
  ∃ (qIdx : Nat) (tw5 tw4 tw3 tw2 tw1 tw0 : Int) (qIdx4 : ByteArray)
    (acc1 : Int) (acc108 : ByteArray)
    (z1 x1 y1 z2 x2' y2 : Int)
    (u1 b1 c1 u2 b2 c2 : P3EF3)
    (e0 e1 e2 : ByteArray)
    (r0 r1 r2 r3 : P3EF3)
    (t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2 : Nat)
    (t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2 : Nat)
    (t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2 : Nat)
    (t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2 : Nat)
    (fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 : Nat)
    (bf78 : ByteArray)
    (f1b31 accFinal : Int) (accFinal204 : ByteArray)
    (caps : ByteArray) (mIdx : Nat),
    P3QueryPhase1Valid tbl q qIdx qBlob qIdx4 acc108 tw5 tw4 tw3 tw2 tw1 tw0 acc1 z1 x1 y1 z2 x2' y2 ∧
    P3QueryPhase2Valid tbl qIdx qBlob acc108 e0 e1 e2 bf78 tw5 tw4 tw3 tw2 tw1 tw0 z1 x1 y1 z2 x2' y2
      u1 b1 c1 u2 b2 c2 r0 r1 r2 r3
      t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
      t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
      t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
      t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
      fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2 ∧
    P3QueryPhase3Valid tbl qIdx mIdx qBlob qIdx4 acc108 bf78 accFinal204 caps
      tw5 tw4 tw3 tw2 tw1 tw0 z1 x1 y1 z2 x2' y2 f1b31 accFinal u1 b1 c1 u2 b2 c2

/-- **Certified `fn[2]` (`id=0x4b`, `VERIFY_SINGLE_QUERY`, 7355 steps):**
    100% pure-kernel certification of the complete Plonky3 FRI + DEEP + 4-tree Merkle cap-5
    single-query verifier (500 ops, 6 loops, 0 ifs) consuming one 3,312-byte query witness
    from the bottom of the stack below the 256-entry precomputed table `tbl`. -/
theorem cert_p3_fn2 :
    FnSpec p3FnOps_2 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧ cost = 7355 ∧
      ∃ (q endQ : Nat) (tbl qBlobs : List ByteArray) (qBlob : ByteArray),
        qBlobs.length < 32 ∧
        P3SingleQueryValid tbl q qBlob ∧
        sin = encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ (qBlobs ++ [qBlob])) ∧
        sout = encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qBlobs)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, q, endQ, tbl, qBlobs, qBlob, hqBLen, hv, rfl, rfl⟩
  rcases hv with ⟨htblLen, hqLt, hqbSz, qIdx, tw5, tw4, tw3, tw2, tw1, tw0, qIdx4,
    acc1, acc108, z1, x1, y1, z2, x2', y2, u1, b1, c1, u2, b2, c2, e0, e1, e2, r0, r1, r2, r3,
    t0a0, t0a1, t0a2, t0b0, t0b1, t0b2, t0c0, t0c1, t0c2,
    t1a0, t1a1, t1a2, t1b0, t1b1, t1b2, t1c0, t1c1, t1c2,
    t2a0, t2a1, t2a2, t2b0, t2b1, t2b2, t2c0, t2c1, t2c2,
    t3a0, t3a1, t3a2, t3b0, t3b1, t3b2, t3c0, t3c1, t3c2,
    fa0, fa1, fa2, fb0, fb1, fb2, fc0, fc1, fc2,
    bf78, f1b31, accFinal, accFinal204, caps, mIdx, hp1, hp2, hp3⟩
  rcases hp1 with ⟨hqIdxLt, htQ, ht5, ht4, ht3, ht2, ht1, ht0,
    htw5, htw4, htw3, htw2, htw1, htw0,
    hq4Pad, hq4Sz, hinv0, hinvLt, hdot74,
    hacc1Fit, hacc1Pad, hacc108Sz, hunp18nn,
    ht237, ht236, ht235, ht228, ht227, ht226,
    hz1, hx1, hy1, hz2, hx2', hy2, hInvChk⟩
  rcases hp2 with ⟨ht219, ht218, ht217, ht234, ht233, ht232, ht231, ht230, ht229,
    ht216, ht215, ht214, ht225, ht224, ht223, ht222, ht221, ht220,
    hu1, hb1, hc1, hu2, hb2, hc2,
    he0P, he0S, he1P, he1S, he2P, he2S,
    ht139, ht138, ht137, ht136, ht135, ht134, ht133, ht132, ht131, ht130, ht129, ht128,
    hbf0, hbf1, hbf2, hbf3, hbfF,
    hbfFit, hbfPad, hbf78Sz⟩
  rcases hp3 with ⟨hbf0nn, hbf1nn, hbf2nn,
    ht31, hdot31, haccFFit, haccFPad, haccF204Sz,
    hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11,
    heq0, heq1, heq2, ht255, hmIdxEq, hmIdxLt, hm0, hm1, hm2, hm3⟩
  let gHi := fpMul (fpMul (fpMul (fpMul tw5 tw4) tw3) tw2) tw1
  let gFull := fpMul gHi tw0
  let xSh := (gFull * 7) % P
  let main1136 := qBlob.extract 0 1136
  let proofs2176 := qBlob.extract 1136 qBlob.size
  let b64 := main1136.extract 0 64
  let rA := main1136.extract 64 main1136.size
  let b176 := rA.extract 0 176
  let rB := rA.extract 176 rA.size
  let b512 := rB.extract 0 512
  let rC := rB.extract 512 rB.size
  let fri376 := rC.extract 0 376
  let inv8 := rC.extract 376 rC.size
  let leaf100 := ((qIdx4 ++ Sha256.sha256 b64) ++ Sha256.sha256 b176) ++ Sha256.sha256 b512
  have hmainSz : main1136.size = 1136 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hproofsSz : proofs2176.size = 2176 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hrASz : rA.size = 1072 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hrBSz : rB.size = 896 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hrCSz : rC.size = 384 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hb512Sz : b512.size = 64 * 8 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hfri376Sz : fri376.size = 376 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hinv8Sz : inv8.size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hleaf100Sz : leaf100.size = 100 := by
    change leaf100.data.size = 100
    simp only [leaf100, ba_data_append, Array.size_append]
    have h1 : (Sha256.sha256 b64).data.size = 32 := sha256_size _
    have h2 : (Sha256.sha256 b176).data.size = 32 := sha256_size _
    have h3 : (Sha256.sha256 b512).data.size = 32 := sha256_size _
    have h0 : qIdx4.data.size = 4 := hq4Sz
    omega
  have hgHiC : FpCanon gHi := p3q_fpMul_canon
  have hgFullC : FpCanon gFull := p3q_fpMul_canon
  have hxShC : FpCanon xSh := p3q_modP_canon
  have hInvC : FpCanon (decodeScriptNum (inv8 ++ zeroByte)) := ⟨hinv0, hinvLt⟩
  have hseg0 := p3_fn2_seg0 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    q endQ qIdx tw5 tw4 tw3 tw2 tw1 tbl qBlobs qBlob
    htblLen hqLt hqIdxLt (by omega) hqbSz htQ ht5 ht4 ht3 ht2 ht1 htw5 htw4 htw3 htw2 htw1
  dsimp only at hseg0
  have hseg1 := p3_fn2_seg1 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    q endQ qIdx gHi tw0 main1136 qIdx4 tbl qBlobs
    hqIdxLt hmainSz ht0 hgHiC htw0 ⟨hq4Pad, hq4Sz⟩
  dsimp only at hseg1
  rw [p3q_unpackU64_split 20, p3q_unpackU64_split 6] at hseg1
  simp only [List.append_assoc, List.cons_append] at hseg0 hseg1
  have hloop1 := p3_fn2_loop1 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    8 b512 (p3UnpackU64Push (b176.extract 0 160) 20 [] ++ p3UnpackU64Push (b64.extract 0 48) 6 [] ++
      leaf100 :: inv8 :: fri376 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
      encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)
    (by decide) (by decide) hb512Sz
  rw [p3q_unpack64_split, ← List.append_assoc, ← List.append_assoc] at hloop1
  let xs74 := p3Fn2Unpack64 b512 8 [] ++ p3UnpackU64Push (b176.extract 0 160) 20 [] ++ p3UnpackU64Push (b64.extract 0 48) 6 []
  have hxs74Len : xs74.length = 74 := by
    simp only [xs74, List.length_append, p3q_unpack64_len, p3q_unpackU64_len, List.length_nil]
  have hseg2 := p3_fn2_seg2 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    xs74 inv8 leaf100
    (fri376 :: encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
     encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)
    hxs74Len hinv8Sz hinvLt
  let mid8 : List ByteArray :=
    [leaf100, fri376, encodeScriptNum xSh, encodeScriptNum gFull, encodeScriptNum gHi,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  have hloop2 := p3_fn2_loop2 tx idx cfg hcfg fnOut (proofs2176 :: altOut) cs ctrl hact
    tbl qBlobs (encodeScriptNum (decodeScriptNum (inv8 ++ zeroByte))) mid8 rfl 74 0 xs74 acc1 (by decide) (by decide) hdot74
  have hseg3 := p3_fn2_seg3 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    acc1 (decodeScriptNum (inv8 ++ zeroByte)) xSh gFull gHi z1 x1 y1 z2 x2' y2
    acc108 leaf100 fri376 qIdx q endQ tbl qBlobs
    ht237 ht236 ht235 ht228 ht227 ht226 hInvC hxShC hgHiC hz1 hx1 hy1 hz2 hx2' hy2
    hacc1Fit hacc1Pad hInvChk
  let x2 := fpMul xSh xSh
  let d1 := fpSub y1 (fpMul (((xSh - z1 + P) * xSh + x1) % P) xSh)
  let d2 := fpSub y2 (fpMul (((xSh - z2 + P) * xSh + x2') % P) xSh)
  let invGhi := fpMul (decodeScriptNum (inv8 ++ zeroByte)) (fpMul d1 d2)
  have hloop3 := p3_fn2_loop3 tx idx cfg hcfg fnOut (proofs2176 :: altOut) cs ctrl hact
    6 acc108
    (encodeScriptNum invGhi :: encodeScriptNum d2 :: encodeScriptNum d1 :: encodeScriptNum x2 ::
     encodeScriptNum (decodeScriptNum (inv8 ++ zeroByte)) :: leaf100 :: fri376 ::
     encodeScriptNum xSh :: encodeScriptNum gFull :: encodeScriptNum gHi ::
     encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)
    (by decide) (by decide) (by omega) hunp18nn
  rw [p3Fn2Unpack18_6] at hloop3
  let l0 := decodeScriptNum ((p3Fn2Drop 18 0 acc108).extract 0 18) % P
  let l1 := decodeScriptNum ((p3Fn2Drop 18 1 acc108).extract 0 18) % P
  let l2 := decodeScriptNum ((p3Fn2Drop 18 2 acc108).extract 0 18) % P
  let l3 := decodeScriptNum ((p3Fn2Drop 18 3 acc108).extract 0 18) % P
  let l4 := decodeScriptNum ((p3Fn2Drop 18 4 acc108).extract 0 18) % P
  let l5 := decodeScriptNum ((p3Fn2Drop 18 5 acc108).extract 0 18) % P
  have hseg4 := p3_fn2_seg4 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    l0 l1 l2 l3 l4 l5 invGhi d2 d1 x2 (decodeScriptNum (inv8 ++ zeroByte)) xSh gFull gHi
    leaf100 fri376 qIdx q endQ tbl qBlobs u1 b1 c1
    ht219 ht218 ht217 ht234 ht233 ht232 ht231 ht230 ht229
    p3q_modP_canon p3q_modP_canon p3q_modP_canon p3q_fpSub_canon p3q_fpSub_canon p3q_fpMul_canon
    hInvC hxShC hgHiC hu1 hb1 hc1
  let ig := fpMul (decodeScriptNum (inv8 ++ zeroByte)) gHi
  let invD1 := fpMul ig d2
  let invD2 := fpMul ig d1
  let q1 := p3Fn22Val c1 b1 ⟨l0, l1, l2⟩ u1 x2 xSh
  have hseg5 := p3_fn2_seg5 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    q1 u2 b2 c2 invD2 invD1 l5 l4 l3 invGhi x2 xSh gFull leaf100 fri376 e0 e1 e2 qIdx q endQ tbl qBlobs
    ht216 ht215 ht214 ht225 ht224 ht223 ht222 ht221 ht220
    (p3q_fn22_canon c1 b1 ⟨l0, l1, l2⟩ u1 x2 xSh) hu2 hb2 hc2
    p3q_fpMul_canon p3q_fpMul_canon p3q_modP_canon p3q_modP_canon p3q_modP_canon
    p3q_fpMul_canon hxShC ⟨he0P, he0S⟩ ⟨he1P, he1S⟩ ⟨he2P, he2S⟩
  let q2 := p3Fn22Val c2 b2 ⟨l3, l4, l5⟩ u2 x2 xSh
  let comb : P3EF3 := ⟨(q1.c0 * invD1 + q2.c0 * invD2) % P, (q1.c1 * invD1 + q2.c1 * invD2) % P, (q1.c2 * invD1 + q2.c2 * invD2) % P⟩
  have henc24Sz : (p3Encode24 comb).size = 24 := by
    change (p3Encode24 comb).data.size = 24
    unfold p3Encode24 p3EncodeU64LE
    rw [he0P, he1P, he2P]; dsimp only [Option.getD]
    simp only [ba_data_append, Array.size_append]
    have s0 : (e0.extract 0 8).data.size = 8 := by change (e0.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
    have s1 : (e1.extract 0 8).data.size = 8 := by change (e1.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
    have s2 : (e2.extract 0 8).data.size = 8 := by change (e2.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
    omega
  have hseg6 := p3_fn2_seg6 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    (p3Encode24 comb) leaf100 fri376 comb r0 r1 r2 r3 invGhi gFull qIdx q endQ tbl qBlobs
    t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
    t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
    t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
    t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
    fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2
    henc24Sz hleaf100Sz hfri376Sz (by omega) p3q_fpMul_canon
    ht139 ht138 ht137 ht136 ht135 ht134 ht133 ht132 ht131 ht130 ht129 ht128
    ⟨hbf0, hbf1, hbf2, hbf3, hbfF⟩
  let fri360 := fri376.extract 0 360
  let fri16 := fri376.extract 360 fri376.size
  let pos := (qIdx % 16) * 24
  let full384 := (fri360.extract 0 pos ++ p3Encode24 comb) ++ fri360.extract pos fri360.size
  let leaf132 := leaf100 ++ Sha256.sha256 (full384 ++ fri16)
  have hleaf132Sz : leaf132.size = 132 := by
    change leaf132.data.size = 132
    rw [ba_data_append, Array.size_append]
    have hs : (Sha256.sha256 (full384 ++ fri16)).data.size = 32 := sha256_size _
    have hl : leaf100.data.size = 100 := hleaf100Sz
    omega
  let y := fun j => p3Pack26Block ((p3Fn2Drop 24 j full384).extract 0 24)
  let f3 := p3Bf4Val (y 12) (y 13) (y 14) (y 15) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw0 invGhi)
    t0a0 t0a1 t0a2 t0b0 t0b1 t0b2 t0c0 t0c1 t0c2
  let f2 := p3Bf4Val (y 8) (y 9) (y 10) (y 11) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw1 invGhi)
    t1a0 t1a1 t1a2 t1b0 t1b1 t1b2 t1c0 t1c1 t1c2
  let f1 := p3Bf4Val (y 4) (y 5) (y 6) (y 7) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw2 invGhi)
    t2a0 t2a1 t2a2 t2b0 t2b1 t2b2 t2c0 t2c1 t2c2
  let f0 := p3Bf4Val (y 0) (y 1) (y 2) (y 3) r0.c0 r0.c1 r0.c2 r1.c0 r1.c1 r1.c2 (fpMul p3Fn8Tw3 invGhi)
    t3a0 t3a1 t3a2 t3b0 t3b1 t3b2 t3c0 t3c1 t3c2
  let bfOut := p3Bf4Val f0 f1 f2 f3 r2.c0 r2.c1 r2.c2 r3.c0 r3.c1 r3.c2
    (fpMul (fpMul invGhi invGhi) (fpMul invGhi invGhi)) fa0 fa1 fa2 fb0 fb1 fb2 fc0 fc1 fc2
  have hseg7 := p3_fn2_seg7 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    bfOut invGhi gFull bf78 leaf132
    (encodeScriptNum (Int.ofNat qIdx) :: encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: tbl ++ qBlobs)
    hbfFit hbfPad hbf78Sz hbf0nn hbf1nn hbf2nn p3q_fpMul_canon hgFullC
  let bf0 := bf78.extract 0 26
  let bf1 := (bf78.extract 26 bf78.size).extract 0 26
  let bf2 := (bf78.extract 26 bf78.size).extract 26 (bf78.extract 26 bf78.size).size
  let sc0 := fpMul (decodeScriptNum bf0 % P) p3Inv16
  let sc1 := fpMul (decodeScriptNum bf1 % P) p3Inv16
  let sc2 := fpMul (decodeScriptNum bf2 % P) p3Inv16
  let p16 := p3Pow16 gFull
  have hp16C : FpCanon p16 := by unfold p16 p3Pow16; exact p3q_fpMul_canon
  let mid7 : List ByteArray :=
    [encodeScriptNum sc2, encodeScriptNum sc1, encodeScriptNum sc0, leaf132,
     encodeScriptNum (Int.ofNat qIdx), encodeScriptNum (Int.ofNat q), encodeScriptNum (Int.ofNat endQ)]
  have hloop4 := p3_fn2_loop4 tx idx cfg hcfg fnOut htbl (proofs2176 :: altOut) cs ctrl hact
    31 p16 p16 (mid7 ++ tbl ++ qBlobs) (by decide) (by decide) hp16C hp16C
  rw [p3q_powChain_split] at hloop4
  let ps31 := p3Fn2PowChain 31 p16 p16 []
  let p16_32 := p3Fn2PowTop 31 p16 p16
  have hps31Len : ps31.length = 31 := by rw [p3q_powChain_len]; rfl
  have hseg8 := p3_fn2_seg8 tx idx cfg hcfg fnOut (proofs2176 :: altOut) cs ctrl hact
    p16 p16_32 f1b31 ps31 mid7 tbl qBlobs hps31Len rfl ht31
  have hloop5 := p3_fn2_loop5 tx idx cfg hcfg fnOut (encodeScriptNum p16_32 :: proofs2176 :: altOut) cs ctrl hact
    tbl qBlobs mid7 rfl 31 f1b31 ps31 accFinal (by decide) (by decide) hdot31
  have hseg9 := p3_fn2_seg9 tx idx cfg hcfg fnOut (encodeScriptNum p16_32 :: proofs2176 :: altOut) cs ctrl hact
    accFinal accFinal204 (mid7 ++ tbl ++ qBlobs) haccFFit haccFPad
  have hloop6 := p3_fn2_loop6 tx idx cfg hcfg fnOut (encodeScriptNum p16_32 :: proofs2176 :: altOut) cs ctrl hact
    11 accFinal204 (mid7 ++ tbl ++ qBlobs) (by decide) (by decide) (by omega)
  rw [p3Fn2Split17_11] at hloop6
  have hcSz : ∀ j : Nat, j < 11 → ((p3Fn2Drop 17 j accFinal204).extract 0 17).size = 17 := by
    intro j hj
    have hd := p3Fn2Drop_size 17 j accFinal204 (by omega)
    rw [ba_size_extract _ _ _ (by decide)]; omega
  have hc11Sz : (p3Fn2Drop 17 11 accFinal204).size = 17 := by
    have hd := p3Fn2Drop_size 17 11 accFinal204 (by omega); omega
  have hseg10 := p3_fn2_seg10 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    ((p3Fn2Drop 17 0 accFinal204).extract 0 17) ((p3Fn2Drop 17 1 accFinal204).extract 0 17)
    ((p3Fn2Drop 17 2 accFinal204).extract 0 17) ((p3Fn2Drop 17 3 accFinal204).extract 0 17)
    ((p3Fn2Drop 17 4 accFinal204).extract 0 17) ((p3Fn2Drop 17 5 accFinal204).extract 0 17)
    ((p3Fn2Drop 17 6 accFinal204).extract 0 17) ((p3Fn2Drop 17 7 accFinal204).extract 0 17)
    ((p3Fn2Drop 17 8 accFinal204).extract 0 17) ((p3Fn2Drop 17 9 accFinal204).extract 0 17)
    ((p3Fn2Drop 17 10 accFinal204).extract 0 17) (p3Fn2Drop 17 11 accFinal204)
    p16_32 sc0 sc1 sc2 leaf132 proofs2176 caps qIdx mIdx q endQ tbl qBlobs
    (hcSz 0 (by decide)) (hcSz 1 (by decide)) (hcSz 2 (by decide)) (hcSz 3 (by decide))
    (hcSz 4 (by decide)) (hcSz 5 (by decide)) (hcSz 6 (by decide)) (hcSz 7 (by decide))
    (hcSz 8 (by decide)) (hcSz 9 (by decide)) (hcSz 10 (by decide)) hc11Sz
    hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11
    (p3Fn2PowTop_canon 31 p16 p16 hp16C) p3q_fpMul_canon p3q_fpMul_canon p3q_fpMul_canon
    hleaf132Sz hproofsSz ht255 hmIdxEq hmIdxLt heq0 heq1 heq2 hm0 hm1 hm2 hm3
  have hA := runsTo_trans hseg0 (runsTo_trans hseg1 (runsTo_trans hloop1 (runsTo_trans hseg2 hloop2)))
  have hB := runsTo_trans hseg3 (runsTo_trans hloop3 (runsTo_trans hseg4 (runsTo_trans hseg5 hseg6)))
  have hC := runsTo_trans hseg7 (runsTo_trans hloop4 (runsTo_trans hseg8 (runsTo_trans hloop5 (runsTo_trans hseg9 (runsTo_trans hloop6 hseg10)))))
  rw [show p3FnOps_2.size = 500 from p3FnOps_2_size]
  apply rt_cast_cost (by omega :
    (90 + (333 + (592 + (15 + 1036)))) +
    ((116 + (60 + (193 + (245 + 1733)))) +
    (114 + (403 + (7 + (372 + (4 + (66 + 1976))))))) = 7355)
  exact runsTo_trans hA (runsTo_trans hB hC)

end CashVM.Plonky3D28Cert
