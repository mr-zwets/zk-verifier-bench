/-
  Plonky3D28CertRoleQuery.lean
  ============================
  100% pure-kernel Hoare certification of:
    - `fn[4]` (`id=0x0c`, `ROLE_QRY_CORE`, 362 B, 255 ops, 14 loops, 0 ifs)
    - `fn[91]` (`id=0x03ea = 1002`, Input 2 `ROLE_QRY_0`: queries `[0, 3)`)
    - `fn[92]` (`id=0x03eb = 1003`, Input 3 `ROLE_QRY_1`: queries `[3, 6)`)
    - `fn[93]` (`id=0x03ec = 1004`, Input 4 `ROLE_QRY_2`: queries `[6, 9)`)
    - `fn[94]` (`id=0x03ed = 1005`, Input 5 `ROLE_QRY_3`: queries `[9, 12)`)
    - `fn[95]` (`id=0x03ee = 1006`, Input 6 `ROLE_QRY_4`: queries `[12, 15)`)
    - `fn[90]` (`id=0x03ef = 1007`, Input 7 `ROLE_QRY_5`: queries `[15, 17)`)

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

import CashVM.Plonky3D28CertQuery

namespace CashVM.Plonky3D28Cert

set_option maxRecDepth 2000

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode

/-! ## Local Helpers & Constants -/

private theorem p3_fn4_lt (ip : Nat) (h : ip < 255) : ip < p3FnOps_4.size := by
  rw [p3FnOps_4_size]; exact h

private theorem p3rq_get_eq {ops : Array Opcode} {i j : Nat} (heq : i = j)
    (hi : i < ops.size) (hj : j < ops.size) (op : Opcode) (h : ops[j]'hj = op) : ops[i]'hi = op := by
  subst heq; exact h

private theorem p3rq_fits_nat (n : Nat) (h : n < 256 ^ 16) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 16 (by decide) h

private theorem p3rq_not_succ_toBool (n : Nat) :
    toBool (encodeScriptNum (if (Int.ofNat (n + 1) == 0) = true then 1 else 0)) = false := by
  have h : (Int.ofNat (n + 1) == 0) = false := beq_false_of_ne (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [h]; exact toBool_zero_false

private theorem p3rq_sub_nat {a b : Nat} (h : b ≤ a) :
    (Int.ofNat a - Int.ofNat b : Int) = Int.ofNat (a - b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3rq_add_nat (a b : Nat) :
    (Int.ofNat a + Int.ofNat b : Int) = Int.ofNat (a + b) := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem p3rq_decodeNatLE_lt (l : List UInt8) : decodeNatLE l < 256 ^ l.length := by
  induction l with
  | nil => decide
  | cons b t ih =>
    unfold decodeNatLE; simp only [List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toBitVec.isLt
    omega

private theorem p3rq_splitSign_len (l : List UInt8) : (splitSign l).2.length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simp only [splitSign, List.length_cons]; exact congrArg Nat.succ ih

private theorem p3rq_fits_decode_le (bs : ByteArray) (hsz : bs.data.size ≤ 9999) :
    FitsNum (decodeScriptNum bs) := by
  have h1 : (decodeScriptNum bs).natAbs < 256 ^ bs.data.toList.length := by
    unfold decodeScriptNum decodeScriptNumBytes
    have hlt : decodeNatLE (splitSign bs.data.toList).2 < 256 ^ bs.data.toList.length := by
      rw [← p3rq_splitSign_len]; exact p3rq_decodeNatLE_lt _
    cases h : (splitSign bs.data.toList).1 <;> simpa [h] using hlt
  have h2 : bs.data.toList.length ≤ 9999 := by simpa using hsz
  exact fitsNum_of_natAbs_lt _ bs.data.toList.length h2 h1

private theorem p3rq_rem_app (l1 l2 : List ByteArray) (k : Nat) (x : ByteArray) (l2' : List ByteArray)
    (h : removeAt k l2 = some (x, l2')) : removeAt (l1.length + k) (l1 ++ l2) = some (x, l1 ++ l2') := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simp only [List.length_cons, List.cons_append, Nat.succ_add, removeAt, ih]

private theorem p3rq_rem_last (pre : List ByteArray) (x : ByteArray) :
    removeAt pre.length (pre ++ [x]) = some (x, pre) := by
  induction pre with
  | nil => rfl
  | cons a t ih => simp only [List.length_cons, List.cons_append, removeAt, ih]

private theorem p3rq_get_app_right (l1 l2 : List ByteArray) (k : Nat) (v : ByteArray)
    (h : l2[k]? = some v) : (l1 ++ l2)[l1.length + k]? = some v := by
  induction l1 with
  | nil => simpa using h
  | cons a t ih => simpa [Nat.succ_add] using ih

private theorem p3rq_enc_4 : encodeScriptNum (Int.ofNat 4) = p3FnId_97 :=
  encodeScriptNum_of_pos_bytes 4 [4] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rq_enc_5 : encodeScriptNum (Int.ofNat 5) = p3FnId_100 :=
  encodeScriptNum_of_pos_bytes 5 [5] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rq_enc_10 : encodeScriptNum (Int.ofNat 10) = p3FnId_96 :=
  encodeScriptNum_of_pos_bytes 10 [10] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rq_enc_11 : encodeScriptNum (Int.ofNat 11) = p3FnId_69 :=
  encodeScriptNum_of_pos_bytes 11 [11] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rq_enc_12 : encodeScriptNum (Int.ofNat 12) = p3FnId_4 :=
  encodeScriptNum_of_pos_bytes 12 [12] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rq_enc_13 : encodeScriptNum (Int.ofNat 13) = p3FnId_10 :=
  encodeScriptNum_of_pos_bytes 13 [13] _ (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem p3rq_enc_17 : ByteArray.mk #[0x11] = encodeScriptNum (Int.ofNat 17) :=
  (encodeScriptNum_of_pos_bytes 17 [0x11] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_20 : ByteArray.mk #[0x14] = encodeScriptNum (Int.ofNat 20) :=
  (encodeScriptNum_of_pos_bytes 20 [0x14] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_21 : ByteArray.mk #[0x15] = encodeScriptNum (Int.ofNat 21) :=
  (encodeScriptNum_of_pos_bytes 21 [0x15] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_26 : ByteArray.mk #[0x1a] = encodeScriptNum (Int.ofNat 26) :=
  (encodeScriptNum_of_pos_bytes 26 [0x1a] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_31 : ByteArray.mk #[0x1f] = encodeScriptNum (Int.ofNat 31) :=
  (encodeScriptNum_of_pos_bytes 31 [0x1f] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_32 : ByteArray.mk #[0x20] = encodeScriptNum (Int.ofNat 32) :=
  (encodeScriptNum_of_pos_bytes 32 [0x20] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_34 : ByteArray.mk #[0x22] = encodeScriptNum (Int.ofNat 34) :=
  (encodeScriptNum_of_pos_bytes 34 [0x22] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_51 : ByteArray.mk #[0x33] = encodeScriptNum (Int.ofNat 51) :=
  (encodeScriptNum_of_pos_bytes 51 [0x33] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_100 : ByteArray.mk #[0x64] = encodeScriptNum (Int.ofNat 100) :=
  (encodeScriptNum_of_pos_bytes 100 [0x64] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_101 : ByteArray.mk #[0x65] = encodeScriptNum (Int.ofNat 101) :=
  (encodeScriptNum_of_pos_bytes 101 [0x65] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_102 : ByteArray.mk #[0x66] = encodeScriptNum (Int.ofNat 102) :=
  (encodeScriptNum_of_pos_bytes 102 [0x66] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_103 : ByteArray.mk #[0x67] = encodeScriptNum (Int.ofNat 103) :=
  (encodeScriptNum_of_pos_bytes 103 [0x67] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_256 : ByteArray.mk #[0x00, 0x01] = encodeScriptNum (Int.ofNat 256) :=
  (encodeScriptNum_of_pos_bytes 256 [0x00, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_257 : ByteArray.mk #[0x01, 0x01] = encodeScriptNum (Int.ofNat 257) :=
  (encodeScriptNum_of_pos_bytes 257 [0x01, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum (Int.ofNat 384) :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

/-- 6 radix-16 twiddle base constants hardcoded in `fn[4]` (`ip=153..168`). -/
def p3Fn4Tw0 : Int := 13797081185216407910
def p3Fn4Tw1 : Int := 17492915097719143606
def p3Fn4Tw2 : Int := 6115771955107415310
def p3Fn4Tw3 : Int := 3511170319078647661
def p3Fn4Tw4 : Int := 9713644485405565297
def p3Fn4Tw5 : Int := 17293822564807737345

private theorem p3rq_enc_tw0 : ByteArray.mk #[0x66, 0xa9, 0x0c, 0xe6, 0x3c, 0x14, 0x79, 0xbf, 0x00] = encodeScriptNum p3Fn4Tw0 :=
  (encodeScriptNum_of_pos_bytes 13797081185216407910 [0x66, 0xa9, 0x0c, 0xe6, 0x3c, 0x14, 0x79, 0xbf] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_tw1 : ByteArray.mk #[0xb6, 0xfc, 0x9d, 0x95, 0x99, 0x51, 0xc3, 0xf2, 0x00] = encodeScriptNum p3Fn4Tw1 :=
  (encodeScriptNum_of_pos_bytes 17492915097719143606 [0xb6, 0xfc, 0x9d, 0x95, 0x99, 0x51, 0xc3, 0xf2] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_tw2 : ByteArray.mk #[0x0e, 0x45, 0x79, 0xbf, 0x30, 0x96, 0xdf, 0x54] = encodeScriptNum p3Fn4Tw2 :=
  (encodeScriptNum_of_pos_bytes 6115771955107415310 [0x0e, 0x45, 0x79, 0xbf, 0x30, 0x96, 0xdf, 0x54] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_tw3 : ByteArray.mk #[0x6d, 0xe7, 0x93, 0x5e, 0xcd, 0x2e, 0xba, 0x30] = encodeScriptNum p3Fn4Tw3 :=
  (encodeScriptNum_of_pos_bytes 3511170319078647661 [0x6d, 0xe7, 0x93, 0x5e, 0xcd, 0x2e, 0xba, 0x30] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_tw4 : ByteArray.mk #[0x71, 0xe1, 0x07, 0xc3, 0x31, 0xcc, 0xcd, 0x86, 0x00] = encodeScriptNum p3Fn4Tw4 :=
  (encodeScriptNum_of_pos_bytes 9713644485405565297 [0x71, 0xe1, 0x07, 0xc3, 0x31, 0xcc, 0xcd, 0x86] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem p3rq_enc_tw5 : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xef, 0x00] = encodeScriptNum p3Fn4Tw5 :=
  (encodeScriptNum_of_pos_bytes 17293822564807737345 [0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xef] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem p3rq_tw_canon :
    FpCanon p3Fn4Tw0 ∧ FpCanon p3Fn4Tw1 ∧ FpCanon p3Fn4Tw2 ∧
    FpCanon p3Fn4Tw3 ∧ FpCanon p3Fn4Tw4 ∧ FpCanon p3Fn4Tw5 := by
  refine ⟨⟨by decide, by unfold P pGoldilocks p3Fn4Tw0; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn4Tw1; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn4Tw2; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn4Tw3; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn4Tw4; decide⟩,
          ⟨by decide, by unfold P pGoldilocks p3Fn4Tw5; decide⟩⟩

/-- 9-byte zero padding pushed at `ip=194` inside `fn[4]`. -/
def p3Fn4Zero9 : ByteArray := ByteArray.mk #[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-! ## Pure Mathematical Table-Building Specifications for `fn[4]` -/

/-- Unpack `n` 3-byte little-endian query indices (`ip=21..29`). -/
def p3Fn4Unpack3Aux (n : Nat) (bs : ByteArray) (acc : List ByteArray) : List ByteArray :=
  match n with
  | 0 => acc
  | k + 1 => p3Fn4Unpack3Aux k (bs.extract 3 bs.size) (encodeScriptNum (decodeScriptNum (bs.extract 0 3)) :: acc)

abbrev p3Fn4Unpack3 (bs : ByteArray) (n : Nat) (acc : List ByteArray) : List ByteArray :=
  p3Fn4Unpack3Aux n bs acc

private theorem p3Fn4Unpack3_succ (bs : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3Fn4Unpack3 bs (k + 1) acc =
      p3Fn4Unpack3 (bs.extract 3 bs.size) k (encodeScriptNum (decodeScriptNum (bs.extract 0 3)) :: acc) := rfl

private theorem p3Fn4Unpack3_len (bs : ByteArray) (n : Nat) (acc : List ByteArray) :
    (p3Fn4Unpack3 bs n acc).length = n + acc.length := by
  induction n generalizing bs acc with
  | zero => dsimp only [p3Fn4Unpack3, p3Fn4Unpack3Aux]; omega
  | succ k ih => rw [p3Fn4Unpack3_succ, ih]; simp only [List.length_cons]; omega

private theorem p3Fn4Unpack3_split (bs : ByteArray) (n : Nat) (acc : List ByteArray) :
    p3Fn4Unpack3 bs n acc = p3Fn4Unpack3 bs n [] ++ acc := by
  have hgen : ∀ m x r1 r2, p3Fn4Unpack3 x m (r1 ++ r2) = p3Fn4Unpack3 x m r1 ++ r2 := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ k ih => intro x r1 r2; rw [p3Fn4Unpack3_succ, p3Fn4Unpack3_succ]; exact ih _ (_ :: r1) r2
  exact hgen n bs [] acc

/-- `c * m^n` in `P3EF3`. -/
def p3Fn4PowEF3 : Nat → P3EF3 → P3EF3 → P3EF3
  | 0, _, c => c
  | k + 1, m, c => p3Fn4PowEF3 k m (P3EF3.mul c m)

private theorem p3Fn4PowEF3_canon (n : Nat) (m c : P3EF3) (hc : c.canonical) :
    (p3Fn4PowEF3 n m c).canonical := by
  induction n generalizing c with
  | zero => exact hc
  | succ k ih => exact ih (P3EF3.mul c m) (p3ef3_mul_canon c m)

/-- `n` consecutive `p3Pack144Lo` values pushed to altStack (`ip=45..50` and `ip=61..66`). -/
def p3Fn4PackLoAlt : Nat → P3EF3 → P3EF3 → List Int → List Int
  | 0, _, _, acc => acc
  | k + 1, m, c, acc => p3Fn4PackLoAlt k m (P3EF3.mul c m) (p3Pack144Lo c :: acc)

/-- `n` consecutive `p3Pack144Hi` values pushed to altStack (`ip=53..58`). -/
def p3Fn4PackHiAlt : Nat → P3EF3 → P3EF3 → List Int → List Int
  | 0, _, _, acc => acc
  | k + 1, m, c, acc => p3Fn4PackHiAlt k m (P3EF3.mul c m) (p3Pack144Hi c :: acc)

private theorem p3rq_pow2_8k (k : Nat) : (2 : Nat) ^ (8 * k) = 256 ^ k := by
  rw [Nat.pow_mul]

private theorem p3rq_pow2_le_256_k (k : Nat) {s : Nat} (hs : s ≤ 8 * k) : 2 ^ s ≤ 256 ^ k := by
  have h1 : 2 ^ s ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) hs
  rw [p3rq_pow2_8k k] at h1
  exact h1

private theorem p3rq_shift_bound {x : Int} (hx0 : 0 ≤ x) (hx : x < P) {s : Nat} (hs : s ≤ 8 * 90) :
    0 ≤ x * Int.ofNat (2 ^ s) ∧ x * Int.ofNat (2 ^ s) < Int.ofNat (256 ^ 98) := by
  have hP : P < Int.ofNat (256 ^ 8) := by unfold P pGoldilocks; decide
  have h2sPos : (0 : Int) < Int.ofNat (2 ^ s) := Int.natCast_pos.mpr (Nat.two_pow_pos s)
  have h2sLe : Int.ofNat (2 ^ s) ≤ Int.ofNat (256 ^ 90) := Int.ofNat_le.mpr (p3rq_pow2_le_256_k 90 hs)
  have h1 : x * Int.ofNat (2 ^ s) < Int.ofNat (256 ^ 8) * Int.ofNat (2 ^ s) :=
    Int.mul_lt_mul_of_pos_right (by omega) h2sPos
  have h2 : Int.ofNat (256 ^ 8) * Int.ofNat (2 ^ s) ≤ Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 90) :=
    Int.mul_le_mul_of_nonneg_left h2sLe (Int.natCast_nonneg _)
  have h3 : Int.ofNat (256 ^ 8) * Int.ofNat (256 ^ 90) = Int.ofNat (256 ^ 98) :=
    congrArg Int.ofNat ((Nat.pow_add 256 8 90).symm)
  exact ⟨Int.mul_nonneg hx0 (Int.natCast_nonneg _), Int.lt_of_lt_of_le h1 (h3 ▸ h2)⟩

private theorem p3rq_fits_of_lt_6_256_98 {z : Int} (h0 : 0 ≤ z) (hlt : z < 6 * Int.ofNat (256 ^ 98)) :
    FitsNum z := by
  have h6 : 6 * Int.ofNat (256 ^ 98) < Int.ofNat (256 ^ 100) := by
    have hsplit : (256 : Nat) ^ 100 = 256 ^ 98 * 256 ^ 2 := by rw [← Nat.pow_add]
    rw [hsplit]; simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
    have hpos : (0 : Int) < (256 ^ 98 : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have h4 : (6 : Int) < (256 ^ 2 : Nat) := by decide
    have := Int.mul_lt_mul_of_pos_left h4 hpos; omega
  have hnat : z.natAbs < 256 ^ 100 := by
    apply Int.ofNat_lt.mp; rw [Int.natAbs_of_nonneg h0]; exact Int.lt_trans hlt h6
  exact fitsNum_of_natAbs_lt z 100 (by decide) hnat

private theorem p3rq_packLo_bounds {c : P3EF3} (hc : c.canonical) :
    0 ≤ p3Pack144Lo c ∧ p3Pack144Lo c < 3 * Int.ofNat (256 ^ 98) := by
  unfold p3Pack144Lo
  have h0 := p3rq_shift_bound hc.1.1 hc.1.2 (s := 0) (by decide)
  have h1 := p3rq_shift_bound hc.2.1.1 hc.2.1.2 (s := 144) (by decide)
  have h2 := p3rq_shift_bound hc.2.2.1 hc.2.2.2 (s := 288) (by decide)
  rw [show Int.ofNat (2 ^ 0) = 1 from rfl, Int.mul_one] at h0
  exact ⟨by omega, by omega⟩

private theorem p3rq_packHi_bounds {c : P3EF3} (hc : c.canonical) :
    0 ≤ p3Pack144Hi c ∧ p3Pack144Hi c < 3 * Int.ofNat (256 ^ 98) := by
  unfold p3Pack144Hi
  have h0 := p3rq_shift_bound hc.1.1 hc.1.2 (s := 432) (by decide)
  have h1 := p3rq_shift_bound hc.2.1.1 hc.2.1.2 (s := 576) (by decide)
  have h2 := p3rq_shift_bound hc.2.2.1 hc.2.2.2 (s := 720) (by decide)
  exact ⟨by omega, by omega⟩

private theorem p3Fn4PackLoAlt_props (n : Nat) (m c : P3EF3) (acc : List Int) (hc : c.canonical)
    (hacc : ∀ x ∈ acc, 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98)) :
    (p3Fn4PackLoAlt n m c acc).length = n + acc.length ∧
    ∀ x ∈ p3Fn4PackLoAlt n m c acc, 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98) := by
  induction n generalizing c acc with
  | zero => exact ⟨by dsimp only [p3Fn4PackLoAlt]; omega, hacc⟩
  | succ k ih =>
    have hb := p3rq_packLo_bounds hc
    have hnext : ∀ x ∈ (p3Pack144Lo c :: acc), 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98) := by
      intro x hx; cases hx with
      | head => exact hb
      | tail _ h => exact hacc x h
    have r := ih (P3EF3.mul c m) (p3Pack144Lo c :: acc) (p3ef3_mul_canon c m) hnext
    exact ⟨by dsimp only [p3Fn4PackLoAlt]; rw [r.1]; simp only [List.length_cons]; omega, r.2⟩

private theorem p3Fn4PackHiAlt_props (n : Nat) (m c : P3EF3) (acc : List Int) (hc : c.canonical)
    (hacc : ∀ x ∈ acc, 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98)) :
    (p3Fn4PackHiAlt n m c acc).length = n + acc.length ∧
    ∀ x ∈ p3Fn4PackHiAlt n m c acc, 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98) := by
  induction n generalizing c acc with
  | zero => exact ⟨by dsimp only [p3Fn4PackHiAlt]; omega, hacc⟩
  | succ k ih =>
    have hb := p3rq_packHi_bounds hc
    have hnext : ∀ x ∈ (p3Pack144Hi c :: acc), 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98) := by
      intro x hx; cases hx with
      | head => exact hb
      | tail _ h => exact hacc x h
    have r := ih (P3EF3.mul c m) (p3Pack144Hi c :: acc) (p3ef3_mul_canon c m) hnext
    exact ⟨by dsimp only [p3Fn4PackHiAlt]; rw [r.1]; simp only [List.length_cons]; omega, r.2⟩

private theorem p3Fn4PackLoAlt_split (n : Nat) (m c : P3EF3) (acc : List Int) :
    p3Fn4PackLoAlt n m c acc = p3Fn4PackLoAlt n m c [] ++ acc := by
  have hgen : ∀ k c0 r1 r2, p3Fn4PackLoAlt k m c0 (r1 ++ r2) = p3Fn4PackLoAlt k m c0 r1 ++ r2 := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k' ih => intro c0 r1 r2; exact ih (P3EF3.mul c0 m) (p3Pack144Lo c0 :: r1) r2
  exact hgen n c [] acc

private theorem p3Fn4PackHiAlt_split (n : Nat) (m c : P3EF3) (acc : List Int) :
    p3Fn4PackHiAlt n m c acc = p3Fn4PackHiAlt n m c [] ++ acc := by
  have hgen : ∀ k c0 r1 r2, p3Fn4PackHiAlt k m c0 (r1 ++ r2) = p3Fn4PackHiAlt k m c0 r1 ++ r2 := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k' ih => intro c0 r1 r2; exact ih (P3EF3.mul c0 m) (p3Pack144Hi c0 :: r1) r2
  exact hgen n c [] acc

/-- Pairwise add loop spec (`ip=90..99`): pops `los` from altStack and adds to reversed `his`. -/
def p3Fn4AddPairs : List Int → List Int → List ByteArray → List ByteArray
  | [], _, done => done
  | l :: ls, hs, done =>
    match hs.reverse with
    | [] => done
    | h :: hr => p3Fn4AddPairs ls hr.reverse (encodeScriptNum (l + h) :: done)

private theorem p3Fn4AddPairs_len (los his : List Int) (done : List ByteArray) (heq : los.length = his.length) :
    (p3Fn4AddPairs los his done).length = los.length + done.length := by
  induction los generalizing his done with
  | nil => dsimp only [p3Fn4AddPairs]; simp
  | cons l ls ih =>
    simp only [List.length_cons] at heq ⊢
    cases hrev : his.reverse with
    | nil =>
      have : his.reverse.length = 0 := by rw [hrev]; rfl
      simp only [List.length_reverse] at this; omega
    | cons h hr =>
      dsimp only [p3Fn4AddPairs]; rw [hrev]; dsimp only
      have hlen : hr.reverse.length = ls.length := by
        have := congrArg List.length hrev
        simp only [List.length_reverse, List.length_cons] at this ⊢; omega
      rw [ih hr.reverse (encodeScriptNum (l + h) :: done) (by omega)]
      simp only [List.length_cons]; omega

/-- Pack a 24-byte EF3 block into 3×17 = 51 zero-padded bytes (`ip=190..207`). -/
def p3Fn4Pack24 (b24 : ByteArray) : ByteArray :=
  let a0 := b24.extract 0 8
  let r1 := b24.extract 8 b24.size
  let a1 := r1.extract 0 8
  let a2 := r1.extract 8 r1.size
  (a0 ++ p3Fn4Zero9) ++ ((a1 ++ p3Fn4Zero9) ++ (a2 ++ p3Fn4Zero9))

private theorem p3Fn4Pack24_size (b24 : ByteArray) (hb : b24.size = 24) :
    (p3Fn4Pack24 b24).size = 51 := by
  unfold p3Fn4Pack24
  change ((b24.extract 0 8 ++ p3Fn4Zero9) ++
    (((b24.extract 8 b24.size).extract 0 8 ++ p3Fn4Zero9) ++
     ((b24.extract 8 b24.size).extract 8 (b24.extract 8 b24.size).size ++ p3Fn4Zero9))).data.size = 51
  simp only [ba_data_append, Array.size_append]
  have hr1 : (b24.extract 8 b24.size).size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have ha0 : (b24.extract 0 8).data.size = 8 := by change (b24.extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
  have ha1 : ((b24.extract 8 b24.size).extract 0 8).data.size = 8 := by change ((b24.extract 8 b24.size).extract 0 8).size = 8; rw [ba_size_extract _ _ _ (by decide)]; omega
  have ha2 : ((b24.extract 8 b24.size).extract 8 (b24.extract 8 b24.size).size).data.size = 8 := by
    change ((b24.extract 8 b24.size).extract 8 (b24.extract 8 b24.size).size).size = 8
    rw [ba_size_extract _ _ _ (by omega)]; omega
  have hz : p3Fn4Zero9.data.size = 9 := rfl
  omega

/-- Rotate the 32nd bucket to the front and append `p3Fn4Pack24 b24`. -/
def p3Fn4RotBucket (b24 : ByteArray) (bks : List ByteArray) : List ByteArray :=
  match bks.reverse with
  | [] => bks
  | last :: revInit => (last ++ p3Fn4Pack24 b24) :: revInit.reverse

private theorem p3Fn4RotBucket_props (b24 : ByteArray) (bks : List ByteArray) (maxSz : Nat)
    (hb24 : b24.size = 24) (hlen : bks.length = 32) (hsz : ∀ b ∈ bks, b.size ≤ maxSz) :
    (p3Fn4RotBucket b24 bks).length = 32 ∧
    ∀ b ∈ p3Fn4RotBucket b24 bks, b.size ≤ maxSz + 51 := by
  cases hrev : bks.reverse with
  | nil =>
    have := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at this; omega
  | cons last revInit =>
    unfold p3Fn4RotBucket; rw [hrev]; dsimp only
    have hlen' : revInit.length = 31 := by
      have := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons] at this; omega
    have hbksEq : bks = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa [List.reverse_reverse] using this
    refine ⟨by simp [hlen'], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · have hlastMem : last ∈ bks := by rw [hbksEq]; simp
      have hlastSz := hsz last hlastMem
      have hp51 := p3Fn4Pack24_size b24 hb24
      change (last ++ p3Fn4Pack24 b24).data.size ≤ maxSz + 51
      rw [ba_data_append, Array.size_append]
      change last.size + (p3Fn4Pack24 b24).size ≤ maxSz + 51; omega
    · have hbMem : b ∈ bks := by rw [hbksEq]; exact List.mem_append_left [last] hmem
      have := hsz b hbMem; omega

/-- Inner 16-block packing loop (`ip=186..216`). -/
def p3Fn4PackInner : Nat → ByteArray → List ByteArray → List ByteArray
  | 0, _, bks => bks
  | k + 1, bs, bks => p3Fn4PackInner k (bs.extract 24 bs.size) (p3Fn4RotBucket (bs.extract 0 24) bks)

private theorem p3Fn4PackInner_props (n : Nat) (bs : ByteArray) (bks : List ByteArray) (maxSz : Nat)
    (hbs : bs.size = 24 * n) (hlen : bks.length = 32) (hsz : ∀ b ∈ bks, b.size ≤ maxSz) :
    (p3Fn4PackInner n bs bks).length = 32 ∧
    ∀ b ∈ p3Fn4PackInner n bs bks, b.size ≤ maxSz + 51 * n := by
  induction n generalizing bs bks maxSz with
  | zero => exact ⟨hlen, by simpa [p3Fn4PackInner] using hsz⟩
  | succ k ih =>
    have hb24 : (bs.extract 0 24).size = 24 := by rw [ba_size_extract _ _ _ (by decide)]; omega
    have hrem : (bs.extract 24 bs.size).size = 24 * k := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hrot := p3Fn4RotBucket_props (bs.extract 0 24) bks maxSz hb24 hlen hsz
    have r := ih (bs.extract 24 bs.size) (p3Fn4RotBucket (bs.extract 0 24) bks) (maxSz + 51) hrem hrot.1 hrot.2
    exact ⟨r.1, fun b hb => by have := r.2 b hb; omega⟩

/-- Outer 8-chunk packing loop (`ip=182..220`). -/
def p3Fn4PackOuter : Nat → ByteArray → List ByteArray → List ByteArray
  | 0, _, bks => bks
  | k + 1, bs, bks => p3Fn4PackOuter k (bs.extract 384 bs.size) (p3Fn4PackInner 16 (bs.extract 0 384) bks)

private theorem p3Fn4PackOuter_props (n : Nat) (bs : ByteArray) (bks : List ByteArray) (maxSz : Nat)
    (hbs : bs.size = 384 * n) (hlen : bks.length = 32) (hsz : ∀ b ∈ bks, b.size ≤ maxSz) :
    (p3Fn4PackOuter n bs bks).length = 32 ∧
    ∀ b ∈ p3Fn4PackOuter n bs bks, b.size ≤ maxSz + 816 * n := by
  induction n generalizing bs bks maxSz with
  | zero => exact ⟨hlen, by simpa [p3Fn4PackOuter] using hsz⟩
  | succ k ih =>
    have hb384 : (bs.extract 0 384).size = 24 * 16 := by rw [ba_size_extract _ _ _ (by decide)]; omega
    have hrem : (bs.extract 384 bs.size).size = 384 * k := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hinn := p3Fn4PackInner_props 16 (bs.extract 0 384) bks maxSz hb384 hlen hsz
    have r := ih (bs.extract 384 bs.size) (p3Fn4PackInner 16 (bs.extract 0 384) bks) (maxSz + 51 * 16) hrem hinn.1 hinn.2
    exact ⟨r.1, fun b hb => by have := r.2 b hb; omega⟩

/-- Convert the 32 packed byte buckets to script numbers in reverse order (`ip=224..235`). -/
def p3Fn4BucketsToNums : List ByteArray → List ByteArray → List ByteArray
  | [], done => done
  | b :: bs, done => p3Fn4BucketsToNums bs (encodeScriptNum (decodeScriptNum (b ++ zeroByte)) :: done)

private theorem p3Fn4BucketsToNums_len (bks done : List ByteArray) :
    (p3Fn4BucketsToNums bks done).length = bks.length + done.length := by
  induction bks generalizing done with
  | nil => dsimp only [p3Fn4BucketsToNums]; simp
  | cons b bs ih => dsimp only [p3Fn4BucketsToNums]; rw [ih]; simp only [List.length_cons]; omega

private theorem p3Fn4BucketsToNums_split (bks done : List ByteArray) :
    p3Fn4BucketsToNums bks done = p3Fn4BucketsToNums bks [] ++ done := by
  have hgen : ∀ l r1 r2, p3Fn4BucketsToNums l (r1 ++ r2) = p3Fn4BucketsToNums l r1 ++ r2 := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons b bs ih => intro r1 r2; exact ih (_ :: r1) r2
  exact hgen bks [] done

/-- Exact 256-entry precomputed query table built by `fn[4]` from the 9,803-byte HEAD blob `h`. -/
def p3Fn4BuildTable (h : ByteArray) : List ByteArray :=
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  let caps := f0 ++ f3
  let f4_51 := f4.extract 0 51
  let f4_240 := f4.extract 51 f4.size
  let b1 := f4_240.extract 8 f4_240.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let alpha : P3EF3 :=
    ⟨decodeScriptNum (f4_240.extract 0 8 ++ zeroByte),
     decodeScriptNum (b1.extract 0 8 ++ zeroByte),
     decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
  let beta : P3EF3 :=
    ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
     decodeScriptNum (b4.extract 0 8 ++ zeroByte),
     decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
  let qs17 := p3Fn4Unpack3 f4_51 17 []
  let u24 := (p3UnpackU64Push f4_240 30 []).take 24
  let c26 := p3Fn4PowEF3 26 alpha P3EF3.one
  let c46 := p3Fn4PowEF3 20 alpha c26
  let altLo26 := p3Fn4PackLoAlt 26 alpha P3EF3.one []
  let altHi20 := p3Fn4PackHiAlt 20 alpha c26 []
  let altLo48 := p3Fn4PackLoAlt 48 alpha c46 []
  let ap48 := (altLo48.map encodeScriptNum).reverse
  let ap20 := p3Fn4AddPairs (altLo26.take 20) altHi20.reverse []
  let ap6 := ((altLo26.drop 20).map encodeScriptNum).reverse
  let ap74 := ap6 ++ ap20 ++ ap48
  let k0 := p3Colsk26 beta
  let b2s := P3EF3.sq beta
  let k1 := p3Colsk26 b2s
  let b4s := P3EF3.sq b2s
  let k2 := p3Colsk26 b4s
  let b8s := P3EF3.sq b4s
  let k3 := p3Colsk26 b8s
  let k12 : List ByteArray :=
    [encodeScriptNum k3.2.2, encodeScriptNum k3.2.1, encodeScriptNum k3.1,
     encodeScriptNum k2.2.2, encodeScriptNum k2.2.1, encodeScriptNum k2.1,
     encodeScriptNum k1.2.2, encodeScriptNum k1.2.1, encodeScriptNum k1.1,
     encodeScriptNum k0.2.2, encodeScriptNum k0.2.1, encodeScriptNum k0.1]
  let tw96 := p3PowTable16 p3Fn4Tw5 (p3PowTable16 p3Fn4Tw4 (p3PowTable16 p3Fn4Tw3
    (p3PowTable16 p3Fn4Tw2 (p3PowTable16 p3Fn4Tw1 (p3PowTable16 p3Fn4Tw0 [])))))
  let tbl224 := tw96 ++ k12 ++ ap74 ++ u24 ++ qs17 ++ [caps]
  let bks32 := p3Fn4PackOuter 8 f1 (List.replicate 32 ByteArray.empty)
  p3Fn4BucketsToNums bks32.reverse [] ++ tbl224

/-- Inductive validity predicate for the query-verification loop (`ip=242..248`) over `q ∈ [startQ, endQ)`. -/
inductive P3QueryRangeValid (tbl : List ByteArray) : Nat → Nat → List ByteArray → Prop where
  | single {q : Nat} {qb : ByteArray} :
      P3SingleQueryValid tbl q qb →
      P3QueryRangeValid tbl q (q + 1) [qb]
  | step {q endQ : Nat} {qb : ByteArray} {qbs : List ByteArray} :
      q + 1 < endQ →
      P3SingleQueryValid tbl q qb →
      P3QueryRangeValid tbl (q + 1) endQ qbs →
      P3QueryRangeValid tbl q endQ (qbs ++ [qb])

private theorem p3QueryRangeValid_len {tbl q endQ qbs} (h : P3QueryRangeValid tbl q endQ qbs) :
    q < endQ ∧ qbs.length = endQ - q := by
  induction h with
  | single => exact ⟨by omega, by simp⟩
  | step hlt _ _ ih =>
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## Helper Lemmas for `p3UnpackU64Push 30` & `p3PowTable16` -/

private theorem p3rq_powTable16_app (x : Int) (r1 r2 : List ByteArray) :
    p3PowTable16 x (r1 ++ r2) = p3PowTable16 x r1 ++ r2 := by
  unfold p3PowTable16; simp only [List.cons_append]

private theorem p3rq_powTable16_split (x : Int) (r : List ByteArray) :
    p3PowTable16 x r = p3PowTable16 x [] ++ r := by
  simpa using p3rq_powTable16_app x [] r

private theorem p3rq_powTable16_len (x : Int) (r : List ByteArray) :
    (p3PowTable16 x r).length = 16 + r.length := by
  unfold p3PowTable16; simp only [List.length_cons]; omega

private theorem p3rq_unpack_step (x : ByteArray) (k : Nat) (acc : List ByteArray) :
    p3UnpackU64Push x (k + 1) acc =
      p3UnpackU64Push (x.extract 8 x.size) k (encodeScriptNum (decodeScriptNum (x.extract 0 8 ++ zeroByte)) :: acc) := rfl

private theorem p3rq_unpack30_decomp (bs : ByteArray) (r : List ByteArray) :
    let u30 := p3UnpackU64Push bs 30 []
    let b1 := bs.extract 8 bs.size
    let b2 := b1.extract 8 b1.size
    let b3 := b2.extract 8 b2.size
    let b4 := b3.extract 8 b3.size
    let b5 := b4.extract 8 b4.size
    let a0 := decodeScriptNum (bs.extract 0 8 ++ zeroByte)
    let a1 := decodeScriptNum (b1.extract 0 8 ++ zeroByte)
    let a2 := decodeScriptNum (b2.extract 0 8 ++ zeroByte)
    let g0 := decodeScriptNum (b3.extract 0 8 ++ zeroByte)
    let g1 := decodeScriptNum (b4.extract 0 8 ++ zeroByte)
    let g2 := decodeScriptNum (b5.extract 0 8 ++ zeroByte)
    p3UnpackU64Push bs 30 r =
      u30.take 24 ++
        [encodeScriptNum g2, encodeScriptNum g1, encodeScriptNum g0,
         encodeScriptNum a2, encodeScriptNum a1, encodeScriptNum a0] ++ r ∧
    (u30.take 24).length = 24 := by
  have hgen : ∀ n x acc, p3UnpackU64Push x n acc = p3UnpackU64Push x n [] ++ acc := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro x acc
      have h1 : ∀ y r1 r2, p3UnpackU64Push y k (r1 ++ r2) = p3UnpackU64Push y k r1 ++ r2 := by
        clear ih x acc
        induction k with
        | zero => intro _ _ _; rfl
        | succ m ihm => intro y r1 r2; exact ihm (y.extract 8 y.size) (_ :: r1) r2
      exact h1 (x.extract 8 x.size) [_] acc
  have hlen : ∀ n x acc, (p3UnpackU64Push x n acc).length = n + acc.length := by
    intro n; induction n with
    | zero => intro _ _; simp [p3UnpackU64Push]
    | succ k ih => intro x acc; rw [p3rq_unpack_step, ih]; simp; omega
  dsimp only
  let b1 := bs.extract 8 bs.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let b6 := b5.extract 8 b5.size
  have hunf : ∀ acc, p3UnpackU64Push bs 30 acc =
      p3UnpackU64Push b6 24
        (encodeScriptNum (decodeScriptNum (b5.extract 0 8 ++ zeroByte)) ::
         encodeScriptNum (decodeScriptNum (b4.extract 0 8 ++ zeroByte)) ::
         encodeScriptNum (decodeScriptNum (b3.extract 0 8 ++ zeroByte)) ::
         encodeScriptNum (decodeScriptNum (b2.extract 0 8 ++ zeroByte)) ::
         encodeScriptNum (decodeScriptNum (b1.extract 0 8 ++ zeroByte)) ::
         encodeScriptNum (decodeScriptNum (bs.extract 0 8 ++ zeroByte)) :: acc) := by
    intro acc
    rw [p3rq_unpack_step bs 29, p3rq_unpack_step b1 28, p3rq_unpack_step b2 27,
        p3rq_unpack_step b3 26, p3rq_unpack_step b4 25, p3rq_unpack_step b5 24]
  rw [hunf r, hunf [], hgen 24 b6 _, hgen 24 b6 (_ :: _)]
  have h24 : (p3UnpackU64Push b6 24 []).length = 24 := by rw [hlen]; rfl
  have htake : (p3UnpackU64Push b6 24 [] ++
      [encodeScriptNum (decodeScriptNum (b5.extract 0 8 ++ zeroByte)),
       encodeScriptNum (decodeScriptNum (b4.extract 0 8 ++ zeroByte)),
       encodeScriptNum (decodeScriptNum (b3.extract 0 8 ++ zeroByte)),
       encodeScriptNum (decodeScriptNum (b2.extract 0 8 ++ zeroByte)),
       encodeScriptNum (decodeScriptNum (b1.extract 0 8 ++ zeroByte)),
       encodeScriptNum (decodeScriptNum (bs.extract 0 8 ++ zeroByte))]).take 24 =
      p3UnpackU64Push b6 24 [] := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake]
  exact ⟨by simp only [b5, b4, b3, b2, b1, List.append_assoc, List.cons_append, List.nil_append], h24⟩

/-! ## Loop Lemmas for `fn[4]` -/

private theorem p3_fn4_loop1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (bs : ByteArray) (acc : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (hbs : bs.size = 3 * n) :
    RunsTo (8 * n)
      { ops := p3FnOps_4, ip := 22, codeSep := cs,
        stack := bs :: acc, altStack := alt, controlStack := .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 30, codeSep := cs,
        stack := ByteArray.empty :: p3Fn4Unpack3 bs n acc, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 21 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing bs acc with
  | zero => omega
  | succ k ih =>
    have h3sz : (bs.extract 0 3).data.size = 3 := by change (bs.extract 0 3).size = 3; rw [ba_size_extract _ _ _ (by decide)]; omega
    have hrem : (bs.extract 3 bs.size).size = 3 * k := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hstep : RunsTo 7
        { ops := p3FnOps_4, ip := 22, codeSep := cs,
          stack := bs :: acc, altStack := alt, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 29, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (3 * k) == 0) = true then 1 else 0) ::
                   bs.extract 3 bs.size :: encodeScriptNum (decodeScriptNum (bs.extract 0 3)) :: acc,
          altStack := alt, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = 7)
      apply rt_smallInt 3 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 22 (by decide))
      apply rt_split hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 23 (by decide)) (fitsNum_small 3 (by decide)) (by change 3 ≤ bs.size; omega)
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 24 (by decide))
      apply rt_bin2num hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 25 (by decide)) (by omega) (p3_fits_decode_le100 _ (by omega))
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 26 (by decide))
      apply rt_size hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 27 (by decide))
      rw [show (bs.extract 3 bs.size).data.size = 3 * k from hrem]
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 28 (by decide)) (p3rq_fits_nat (3 * k) (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      have hempty : bs.extract 3 bs.size = ByteArray.empty := p3_ba_eq_empty_of_size_zero hrem
      rw [hempty] at hstep
      apply rt_cast_cost (by omega : 7 + 1 = 8 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 29, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   ByteArray.empty :: encodeScriptNum (decodeScriptNum (bs.extract 0 3)) :: acc,
          altStack := alt, controlStack := .loop 21 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        21 ctrl _ _ rfl hact (p3_fn4_lt 29 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c0 29 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have htb : toBool (encodeScriptNum (if (Int.ofNat (3 * (k' + 1)) == 0) = true then 1 else 0)) = false := by
        rw [show 3 * (k' + 1) = (3 * k' + 2) + 1 from by omega]; exact p3rq_not_succ_toBool _
      apply rt_cast_cost (by omega : 7 + (1 + 8 * (k' + 1)) = 8 * (k' + 1 + 1))
      have hih := ih (bs.extract 3 bs.size) (encodeScriptNum (decodeScriptNum (bs.extract 0 3)) :: acc) (by omega) (by omega) hrem
      rw [p3Fn4Unpack3_succ]
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 29, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (3 * (k' + 1)) == 0) = true then 1 else 0) ::
                     bs.extract 3 bs.size :: encodeScriptNum (decodeScriptNum (bs.extract 0 3)) :: acc,
            altStack := alt, controlStack := .loop 21 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          21 ctrl _ _ rfl hact (p3_fn4_lt 29 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c0 29 (by decide))) rfl rfl htb)
        hih)

private theorem p3_fn4_loop2 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n : Nat) (m c : P3EF3) (r : List ByteArray) (altInts : List Int) (altRest : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (hm : m.canonical) (hc : c.canonical) :
    RunsTo (106 * n)
      { ops := p3FnOps_4, ip := 46, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: pushP3EF3 m (pushP3EF3 c r),
        altStack := altInts.map encodeScriptNum ++ altRest, controlStack := .loop 45 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 51, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 m (pushP3EF3 (p3Fn4PowEF3 n m c) r),
        altStack := (p3Fn4PackLoAlt n m c altInts).map encodeScriptNum ++ altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 45 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing c altInts with
  | zero => omega
  | succ k ih =>
    have hstep : RunsTo 105
        { ops := p3FnOps_4, ip := 46, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: pushP3EF3 m (pushP3EF3 c r),
          altStack := altInts.map encodeScriptNum ++ altRest, controlStack := .loop 45 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 50, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
          altStack := (p3Pack144Lo c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 45 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 101) + (1 + (1 + 0))) = 105)
      apply rt_push (.direct 1) p3FnId_26 hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 6 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn26 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 7 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_26) decode_p3FnBody_26
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat (k + 1), m, c, r,
         p3rq_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat k (by omega),
         hm, hc, rfl, rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 8 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 9 (by decide)) (p3rq_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 105 + 1 = 106 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 50, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
          altStack := (p3Pack144Lo c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 45 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        45 ctrl _ _ rfl hact (p3_fn4_lt 50 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 10 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 105 + (1 + 106 * (k' + 1)) = 106 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 50, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
            altStack := (p3Pack144Lo c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 45 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          45 ctrl _ _ rfl hact (p3_fn4_lt 50 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 10 (by decide))) rfl rfl (p3rq_not_succ_toBool k'))
        (ih (P3EF3.mul c m) (p3Pack144Lo c :: altInts) (by omega) (by omega) (p3ef3_mul_canon c m)))

private theorem p3_fn4_loop3 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n : Nat) (m c : P3EF3) (r : List ByteArray) (altInts : List Int) (altRest : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (hm : m.canonical) (hc : c.canonical) :
    RunsTo (108 * n)
      { ops := p3FnOps_4, ip := 54, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: pushP3EF3 m (pushP3EF3 c r),
        altStack := altInts.map encodeScriptNum ++ altRest, controlStack := .loop 53 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 59, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 m (pushP3EF3 (p3Fn4PowEF3 n m c) r),
        altStack := (p3Fn4PackHiAlt n m c altInts).map encodeScriptNum ++ altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 53 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing c altInts with
  | zero => omega
  | succ k ih =>
    have hstep : RunsTo 107
        { ops := p3FnOps_4, ip := 54, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: pushP3EF3 m (pushP3EF3 c r),
          altStack := altInts.map encodeScriptNum ++ altRest, controlStack := .loop 53 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 58, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
          altStack := (p3Pack144Hi c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 53 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 103) + (1 + (1 + 0))) = 107)
      apply rt_push (.direct 1) p3FnId_24 hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 14 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn24 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 15 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_24) decode_p3FnBody_24
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat (k + 1), m, c, r,
         p3rq_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat k (by omega),
         hm, hc, rfl, rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 16 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 17 (by decide)) (p3rq_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 107 + 1 = 108 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 58, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
          altStack := (p3Pack144Hi c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 53 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        53 ctrl _ _ rfl hact (p3_fn4_lt 58 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 18 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 107 + (1 + 108 * (k' + 1)) = 108 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 58, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
            altStack := (p3Pack144Hi c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 53 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          53 ctrl _ _ rfl hact (p3_fn4_lt 58 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 18 (by decide))) rfl rfl (p3rq_not_succ_toBool k'))
        (ih (P3EF3.mul c m) (p3Pack144Hi c :: altInts) (by omega) (by omega) (p3ef3_mul_canon c m)))

private theorem p3_fn4_loop4 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (n : Nat) (m c : P3EF3) (r : List ByteArray) (altInts : List Int) (altRest : List ByteArray)
    (hn1 : 1 ≤ n) (hnMax : n ≤ 64) (hm : m.canonical) (hc : c.canonical) :
    RunsTo (106 * n)
      { ops := p3FnOps_4, ip := 62, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: pushP3EF3 m (pushP3EF3 c r),
        altStack := altInts.map encodeScriptNum ++ altRest, controlStack := .loop 61 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 67, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 m (pushP3EF3 (p3Fn4PowEF3 n m c) r),
        altStack := (p3Fn4PackLoAlt n m c altInts).map encodeScriptNum ++ altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 61 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing c altInts with
  | zero => omega
  | succ k ih =>
    have hstep : RunsTo 105
        { ops := p3FnOps_4, ip := 62, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: pushP3EF3 m (pushP3EF3 c r),
          altStack := altInts.map encodeScriptNum ++ altRest, controlStack := .loop 61 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 66, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
          altStack := (p3Pack144Lo c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 61 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 101) + (1 + (1 + 0))) = 105)
      apply rt_push (.direct 1) p3FnId_26 hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 22 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn26 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 23 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_26) decode_p3FnBody_26
        ⟨hcfg, htbl, rfl, rfl, Int.ofNat (k + 1), m, c, r,
         p3rq_fits_nat (k + 1) (by omega),
         by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat k (by omega),
         hm, hc, rfl, rfl, rfl⟩
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 24 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 25 (by decide)) (p3rq_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 105 + 1 = 106 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 66, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
          altStack := (p3Pack144Lo c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 61 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        61 ctrl _ _ rfl hact (p3_fn4_lt 66 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 26 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      apply rt_cast_cost (by omega : 105 + (1 + 106 * (k' + 1)) = 106 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 66, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: pushP3EF3 m (pushP3EF3 (P3EF3.mul c m) r),
            altStack := (p3Pack144Lo c :: altInts).map encodeScriptNum ++ altRest, controlStack := .loop 61 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          61 ctrl _ _ rfl hact (p3_fn4_lt 66 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 26 (by decide))) rfl rfl (p3rq_not_succ_toBool k'))
        (ih (P3EF3.mul c m) (p3Pack144Lo c :: altInts) (by omega) (by omega) (p3ef3_mul_canon c m)))


private theorem p3_fn4_loop5 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (xs : List ByteArray) (s altRest : List ByteArray) (h1 : 1 ≤ xs.length) (hmax : xs.length ≤ 64) :
    RunsTo (6 * xs.length)
      { ops := p3FnOps_4, ip := 73, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat xs.length) :: s,
        altStack := xs ++ altRest, controlStack := .loop 72 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 79, codeSep := cs,
        stack := encodeScriptNum 0 :: (xs.reverse ++ s),
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 72 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction xs generalizing s with
  | nil => simp at h1
  | cons x rest ih =>
    have hstep : RunsTo 5
        { ops := p3FnOps_4, ip := 73, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (rest.length + 1)) :: s,
          altStack := x :: (rest ++ altRest), controlStack := .loop 72 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 78, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat rest.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat rest.length) :: x :: s,
          altStack := rest ++ altRest, controlStack := .loop 72 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
      apply rt_fromAlt hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 33 (by decide))
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 34 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 35 (by decide)) (p3rq_fits_nat (rest.length + 1) (by simp at hmax; omega))
        (by rw [show (Int.ofNat (rest.length + 1) - 1 : Int) = Int.ofNat rest.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat rest.length (by simp at hmax; omega))
      rw [show (Int.ofNat (rest.length + 1) - 1 : Int) = Int.ofNat rest.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 36 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 37 (by decide)) (p3rq_fits_nat rest.length (by simp at hmax; omega))
      exact runsTo_refl _
    cases rest with
    | nil =>
      apply rt_cast_cost (by omega : 5 + 1 = 6 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 78, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 :: x :: s,
          altStack := altRest, controlStack := .loop 72 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        72 ctrl _ _ rfl hact (p3_fn4_lt 78 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 38 (by decide))) rfl rfl toBool_one_true)
    | cons y rest' =>
      have htb := p3rq_not_succ_toBool rest'.length
      apply rt_cast_cost (by omega : 5 + (1 + 6 * (rest'.length + 1)) = 6 * (rest'.length + 1 + 1))
      have hih := ih (x :: s) (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hih ⊢
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 78, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (rest'.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (rest'.length + 1)) :: x :: s,
            altStack := y :: (rest' ++ altRest), controlStack := .loop 72 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          72 ctrl _ _ rfl hact (p3_fn4_lt 78 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 38 (by decide))) rfl rfl htb)
        hih)


private theorem p3_fn4_loop6 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (xs : List ByteArray) (s altRest : List ByteArray) (h1 : 1 ≤ xs.length) (hmax : xs.length ≤ 64) :
    RunsTo (6 * xs.length)
      { ops := p3FnOps_4, ip := 82, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat xs.length) :: s,
        altStack := xs ++ altRest, controlStack := .loop 81 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 88, codeSep := cs,
        stack := encodeScriptNum 0 :: (xs.reverse ++ s),
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 81 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction xs generalizing s with
  | nil => simp at h1
  | cons x rest ih =>
    have hstep : RunsTo 5
        { ops := p3FnOps_4, ip := 82, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (rest.length + 1)) :: s,
          altStack := x :: (rest ++ altRest), controlStack := .loop 81 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 87, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat rest.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat rest.length) :: x :: s,
          altStack := rest ++ altRest, controlStack := .loop 81 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
      apply rt_fromAlt hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 2 (by decide))
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 3 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 4 (by decide)) (p3rq_fits_nat (rest.length + 1) (by simp at hmax; omega))
        (by rw [show (Int.ofNat (rest.length + 1) - 1 : Int) = Int.ofNat rest.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat rest.length (by simp at hmax; omega))
      rw [show (Int.ofNat (rest.length + 1) - 1 : Int) = Int.ofNat rest.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 5 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 6 (by decide)) (p3rq_fits_nat rest.length (by simp at hmax; omega))
      exact runsTo_refl _
    cases rest with
    | nil =>
      apply rt_cast_cost (by omega : 5 + 1 = 6 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 87, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 :: x :: s,
          altStack := altRest, controlStack := .loop 81 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        81 ctrl _ _ rfl hact (p3_fn4_lt 87 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 7 (by decide))) rfl rfl toBool_one_true)
    | cons y rest' =>
      have htb := p3rq_not_succ_toBool rest'.length
      apply rt_cast_cost (by omega : 5 + (1 + 6 * (rest'.length + 1)) = 6 * (rest'.length + 1 + 1))
      have hih := ih (x :: s) (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hih ⊢
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 87, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (rest'.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (rest'.length + 1)) :: x :: s,
            altStack := y :: (rest' ++ altRest), controlStack := .loop 81 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          81 ctrl _ _ rfl hact (p3_fn4_lt 87 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 7 (by decide))) rfl rfl htb)
        hih)


private theorem p3_fn4_loop8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (xs : List ByteArray) (s altRest : List ByteArray) (h1 : 1 ≤ xs.length) (hmax : xs.length ≤ 64) :
    RunsTo (6 * xs.length)
      { ops := p3FnOps_4, ip := 103, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat xs.length) :: s,
        altStack := xs ++ altRest, controlStack := .loop 102 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 109, codeSep := cs,
        stack := encodeScriptNum 0 :: (xs.reverse ++ s),
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 102 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction xs generalizing s with
  | nil => simp at h1
  | cons x rest ih =>
    have hstep : RunsTo 5
        { ops := p3FnOps_4, ip := 103, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (rest.length + 1)) :: s,
          altStack := x :: (rest ++ altRest), controlStack := .loop 102 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 108, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat rest.length == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat rest.length) :: x :: s,
          altStack := rest ++ altRest, controlStack := .loop 102 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
      apply rt_fromAlt hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 23 (by decide))
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 24 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 25 (by decide)) (p3rq_fits_nat (rest.length + 1) (by simp at hmax; omega))
        (by rw [show (Int.ofNat (rest.length + 1) - 1 : Int) = Int.ofNat rest.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat rest.length (by simp at hmax; omega))
      rw [show (Int.ofNat (rest.length + 1) - 1 : Int) = Int.ofNat rest.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 26 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 27 (by decide)) (p3rq_fits_nat rest.length (by simp at hmax; omega))
      exact runsTo_refl _
    cases rest with
    | nil =>
      apply rt_cast_cost (by omega : 5 + 1 = 6 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 108, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: encodeScriptNum 0 :: x :: s,
          altStack := altRest, controlStack := .loop 102 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        102 ctrl _ _ rfl hact (p3_fn4_lt 108 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 28 (by decide))) rfl rfl toBool_one_true)
    | cons y rest' =>
      have htb := p3rq_not_succ_toBool rest'.length
      apply rt_cast_cost (by omega : 5 + (1 + 6 * (rest'.length + 1)) = 6 * (rest'.length + 1 + 1))
      have hih := ih (x :: s) (by simp) (by simp only [List.length_cons] at hmax ⊢; omega)
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at hih ⊢
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 108, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (rest'.length + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (rest'.length + 1)) :: x :: s,
            altStack := y :: (rest' ++ altRest), controlStack := .loop 102 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          102 ctrl _ _ rfl hact (p3_fn4_lt 108 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 28 (by decide))) rfl rfl htb)
        hih)


private theorem p3_fn4_loop7 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (los his : List Int) (done s altRest : List ByteArray)
    (h1 : 1 ≤ los.length) (heq : los.length = his.length)
    (htot : done.length + his.length = 20)
    (hloB : ∀ x ∈ los, 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98))
    (hhiB : ∀ x ∈ his, 0 ≤ x ∧ x < 3 * Int.ofNat (256 ^ 98)) :
    RunsTo (9 * los.length)
      { ops := p3FnOps_4, ip := 91, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat los.length) :: done ++ his.map encodeScriptNum ++ s,
        altStack := los.map encodeScriptNum ++ altRest, controlStack := .loop 90 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 100, codeSep := cs,
        stack := encodeScriptNum 0 :: p3Fn4AddPairs los his done ++ s,
        altStack := altRest, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 90 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction los generalizing his done with
  | nil => simp at h1
  | cons l ls ih =>
    simp only [List.length_cons] at heq
    have hlsLe : ls.length < 20 := by omega
    cases hrev : his.reverse with
    | nil =>
      have := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at this; omega
    | cons h hr =>
      have hhisEq : his = hr.reverse ++ [h] := by
        have := congrArg List.reverse hrev; simpa [List.reverse_reverse] using this
      have hhrLen : hr.reverse.length = ls.length := by
        have := congrArg List.length hhisEq; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
      have hlB := hloB l (by simp)
      have hhB := hhiB h (by rw [hhisEq]; simp)
      have hrm21 : removeAt 21 (encodeScriptNum l :: encodeScriptNum (Int.ofNat (ls.length + 1)) ::
            done ++ his.map encodeScriptNum ++ s) =
          some (encodeScriptNum h, encodeScriptNum l :: encodeScriptNum (Int.ofNat (ls.length + 1)) ::
            done ++ hr.reverse.map encodeScriptNum ++ s) := by
        rw [hhisEq, List.map_append, List.map_cons, List.map_nil]
        have hrm := p3rq_rem_app (encodeScriptNum l :: encodeScriptNum (Int.ofNat (ls.length + 1)) :: done ++ hr.reverse.map encodeScriptNum)
          (encodeScriptNum h :: s) 0 (encodeScriptNum h) s rfl
        rw [show (encodeScriptNum l :: encodeScriptNum (Int.ofNat (ls.length + 1)) :: done ++ hr.reverse.map encodeScriptNum).length + 0 = 21 from by
          simp only [List.length_cons, List.length_append, List.length_map, hhrLen]; omega] at hrm
        simpa [List.append_assoc] using hrm
      have hstep : RunsTo 8
          { ops := p3FnOps_4, ip := 91, codeSep := cs,
            stack := encodeScriptNum (Int.ofNat (ls.length + 1)) :: done ++ his.map encodeScriptNum ++ s,
            altStack := encodeScriptNum l :: (ls.map encodeScriptNum ++ altRest), controlStack := .loop 90 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_4, ip := 99, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat ls.length == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat ls.length) ::
                     (encodeScriptNum (l + h) :: done) ++ hr.reverse.map encodeScriptNum ++ s,
            altStack := ls.map encodeScriptNum ++ altRest, controlStack := .loop 90 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) = 8)
        apply rt_fromAlt hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 11 (by decide))
        apply rt_push (.direct 1) (ByteArray.mk #[0x15]) hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 12 (by decide)) (by decide) (by decide)
        rw [p3rq_enc_21]
        apply rt_roll hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 13 (by decide)) (fitsNum_small 21 (by decide)) (item := encodeScriptNum h)
          (r' := encodeScriptNum l :: encodeScriptNum (Int.ofNat (ls.length + 1)) :: done ++ hr.reverse.map encodeScriptNum ++ s) hrm21
        apply rt_add hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 14 (by decide))
          (p3rq_fits_of_lt_6_256_98 hlB.1 (by omega))
          (p3rq_fits_of_lt_6_256_98 hhB.1 (by omega))
          (p3rq_fits_of_lt_6_256_98 (by omega) (by omega))
        apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 15 (by decide))
        apply rt_1sub hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 16 (by decide)) (p3rq_fits_nat (ls.length + 1) (by omega))
          (by rw [show (Int.ofNat (ls.length + 1) - 1 : Int) = Int.ofNat ls.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat ls.length (by omega))
        rw [show (Int.ofNat (ls.length + 1) - 1 : Int) = Int.ofNat ls.length from by simp only [Int.ofNat_eq_natCast]; omega]
        apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 17 (by decide))
        apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 18 (by decide)) (p3rq_fits_nat ls.length (by omega))
        exact runsTo_refl _
      cases ls with
      | nil =>
        have hhrNil : hr.reverse = [] := List.eq_nil_of_length_eq_zero (by simpa using hhrLen)
        rw [hhrNil, List.map_nil, List.append_nil] at hstep
        dsimp only [p3Fn4AddPairs]; rw [hrev]; dsimp only [p3Fn4AddPairs]
        apply rt_cast_cost (by omega : 8 + 1 = 9 * 1)
        exact runsTo_trans hstep (runsTo_until_exit
          { ops := p3FnOps_4, ip := 99, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                     encodeScriptNum 0 :: (encodeScriptNum (l + h) :: done) ++ s,
            altStack := altRest, controlStack := .loop 90 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          90 ctrl _ _ rfl hact (p3_fn4_lt 99 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 19 (by decide))) rfl rfl toBool_one_true)
      | cons l' ls' =>
        have htb := p3rq_not_succ_toBool ls'.length
        have hih := ih hr.reverse (encodeScriptNum (l + h) :: done) (by simp) (by simp only [List.length_cons] at hhrLen ⊢; omega)
          (by simp only [List.length_cons] at hhrLen heq ⊢; omega)
          (fun x hx => hloB x (List.mem_cons_of_mem l hx))
          (fun x hx => hhiB x (by rw [hhisEq]; exact List.mem_append_left [h] hx))
        dsimp only [p3Fn4AddPairs]; rw [hrev]; dsimp only
        apply rt_cast_cost (by omega : 8 + (1 + 9 * (ls'.length + 1)) = 9 * (ls'.length + 1 + 1))
        exact runsTo_trans hstep (runsTo_trans
          (runsTo_until_continue
            { ops := p3FnOps_4, ip := 99, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat (ls'.length + 1) == 0) = true then 1 else 0) ::
                       encodeScriptNum (Int.ofNat (ls'.length + 1)) ::
                       (encodeScriptNum (l + h) :: done) ++ hr.reverse.map encodeScriptNum ++ s,
              altStack := (l' :: ls').map encodeScriptNum ++ altRest, controlStack := .loop 90 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            90 ctrl _ _ rfl hact (p3_fn4_lt 99 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 19 (by decide))) rfl rfl htb)
          hih)

private theorem p3_fn4_loop9 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (s : List ByteArray) (h1 : 1 ≤ n) (hmax : n ≤ 64) :
    RunsTo (6 * n)
      { ops := p3FnOps_4, ip := 173, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: s, altStack := alt, controlStack := .loop 172 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 179, codeSep := cs,
        stack := encodeScriptNum 0 :: (List.replicate n ByteArray.empty ++ s), altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 172 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing s with
  | zero => omega
  | succ k ih =>
    have hstep : RunsTo 5
        { ops := p3FnOps_4, ip := 173, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat (k + 1)) :: s, altStack := alt, controlStack := .loop 172 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 178, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat k == 0) = true then 1 else 0) ::
                   encodeScriptNum (Int.ofNat k) :: ByteArray.empty :: s,
          altStack := alt, controlStack := .loop 172 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + 0)))) = 5)
      apply rt_push .op0 ByteArray.empty hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 13 (by decide)) (by decide) (by decide)
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 14 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 15 (by decide)) (p3rq_fits_nat (k + 1) (by omega))
        (by rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat k (by omega))
      rw [show (Int.ofNat (k + 1) - 1 : Int) = Int.ofNat k from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 16 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 17 (by decide)) (p3rq_fits_nat k (by omega))
      exact runsTo_refl _
    cases k with
    | zero =>
      apply rt_cast_cost (by omega : 5 + 1 = 6 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 178, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   encodeScriptNum 0 :: ByteArray.empty :: s,
          altStack := alt, controlStack := .loop 172 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        172 ctrl _ _ rfl hact (p3_fn4_lt 178 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c4 18 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have hih := ih (ByteArray.empty :: s) (by omega) (by omega)
      rw [show List.replicate (k' + 1 + 1) ByteArray.empty ++ s = List.replicate (k' + 1) ByteArray.empty ++ (ByteArray.empty :: s) from by
        rw [List.replicate_succ', List.append_assoc]; rfl]
      apply rt_cast_cost (by omega : 5 + (1 + 6 * (k' + 1)) = 6 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 178, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (k' + 1) == 0) = true then 1 else 0) ::
                     encodeScriptNum (Int.ofNat (k' + 1)) :: ByteArray.empty :: s,
            altStack := alt, controlStack := .loop 172 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          172 ctrl _ _ rfl hact (p3_fn4_lt 178 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c4 18 (by decide))) rfl rfl (p3rq_not_succ_toBool k'))
        hih)

private theorem p3_fn4_loop10_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n maxSz : Nat) (bs outerRem : ByteArray) (bks rest : List ByteArray)
    (h1 : 1 ≤ n) (hmax : n ≤ 16) (hbs : bs.size = 24 * n)
    (hbksLen : bks.length = 32) (hsz : ∀ b ∈ bks, b.size ≤ maxSz) (hmaxB : maxSz + 51 * n ≤ 9000) :
    RunsTo (30 * n)
      { ops := p3FnOps_4, ip := 187, codeSep := cs,
        stack := bs :: outerRem :: (bks ++ rest), altStack := alt, controlStack := .loop 186 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 217, codeSep := cs,
        stack := ByteArray.empty :: outerRem :: (p3Fn4PackInner n bs bks ++ rest), altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 186 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing bs bks maxSz with
  | zero => omega
  | succ k ih =>
    cases hrev : bks.reverse with
    | nil =>
      have := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at this; omega
    | cons last revInit =>
      have hbksEq : bks = revInit.reverse ++ [last] := by
        have := congrArg List.reverse hrev; simpa [List.reverse_reverse] using this
      have hinitLen : revInit.reverse.length = 31 := by
        have := congrArg List.length hbksEq; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
      have hlastSz : last.size ≤ maxSz := hsz last (by rw [hbksEq]; simp)
      let b24 := bs.extract 0 24
      let bRest := bs.extract 24 bs.size
      have hb24 : b24.size = 24 := by rw [ba_size_extract _ _ _ (by decide)]; omega
      have hrem : bRest.size = 24 * k := by rw [ba_size_extract _ _ _ (by omega)]; omega
      let r1 := b24.extract 8 b24.size
      have hr1 : r1.size = 16 := by rw [ba_size_extract _ _ _ (by omega)]; omega
      have ha0 : (b24.extract 0 8).size = 8 := by rw [ba_size_extract _ _ _ (by decide)]; omega
      have ha1 : (r1.extract 0 8).size = 8 := by rw [ba_size_extract _ _ _ (by decide)]; omega
      have ha2 : (r1.extract 8 r1.size).size = 8 := by rw [ba_size_extract _ _ _ (by omega)]; omega
      have hp51 : (p3Fn4Pack24 b24).size = 51 := p3Fn4Pack24_size b24 hb24
      have hrm34 : removeAt 34 (p3Fn4Pack24 b24 :: bRest :: outerRem :: (bks ++ rest)) =
          some (last, p3Fn4Pack24 b24 :: bRest :: outerRem :: (revInit.reverse ++ rest)) := by
        rw [hbksEq]
        have h := p3rq_rem_app (p3Fn4Pack24 b24 :: bRest :: outerRem :: revInit.reverse) (last :: rest) 0 last rest rfl
        rw [show (p3Fn4Pack24 b24 :: bRest :: outerRem :: revInit.reverse).length + 0 = 34 from by simp only [List.length_cons, hinitLen]] at h
        simpa [List.append_assoc] using h
      have hstep : RunsTo 29
          { ops := p3FnOps_4, ip := 187, codeSep := cs,
            stack := bs :: outerRem :: (bks ++ rest), altStack := alt, controlStack := .loop 186 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_4, ip := 216, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (24 * k) == 0) = true then 1 else 0) ::
                     bRest :: outerRem :: (((last ++ p3Fn4Pack24 b24) :: revInit.reverse) ++ rest),
            altStack := alt, controlStack := .loop 186 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))))))))))))))))))))))) = 29)
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 27 (by decide)) (by decide) (by decide)
        rw [p3rq_enc_24]
        apply rt_split hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 28 (by decide)) (fitsNum_small 24 (by decide)) (by change 24 ≤ bs.size; omega)
        apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 29 (by decide))
        apply rt_smallInt 8 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 30 (by decide))
        apply rt_split hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 31 (by decide)) (fitsNum_small 8 (by decide)) (by change 8 ≤ b24.size; omega)
        apply rt_smallInt 8 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 32 (by decide))
        apply rt_split hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 33 (by decide)) (fitsNum_small 8 (by decide)) (by change 8 ≤ r1.size; omega)
        apply rt_push (.direct 9) p3Fn4Zero9 hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 34 (by decide)) (by decide) (by decide)
        apply rt_tuck hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 35 (by decide))
        apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 36 (by decide)) (by rw [ba_data_append, Array.size_append]; change (r1.extract 8 r1.size).size + p3Fn4Zero9.size ≤ 10000; have : p3Fn4Zero9.size = 9 := rfl; omega)
        apply rt_rot hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 37 (by decide))
        apply rt_smallInt 2 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 38 (by decide))
        apply rt_pick hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 39 (by decide)) (fitsNum_small 2 (by decide)) rfl
        apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 0 (by decide)) (by rw [ba_data_append, Array.size_append]; change (r1.extract 0 8).size + p3Fn4Zero9.size ≤ 10000; have : p3Fn4Zero9.size = 9 := rfl; omega)
        apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 1 (by decide))
        apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 2 (by decide)) (by simp only [ba_data_append, Array.size_append]; change ((r1.extract 0 8).size + p3Fn4Zero9.size) + ((r1.extract 8 r1.size).size + p3Fn4Zero9.size) ≤ 10000; have : p3Fn4Zero9.size = 9 := rfl; omega)
        apply rt_rot hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 3 (by decide))
        apply rt_rot hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 4 (by decide))
        apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 5 (by decide)) (by rw [ba_data_append, Array.size_append]; change (b24.extract 0 8).size + p3Fn4Zero9.size ≤ 10000; have : p3Fn4Zero9.size = 9 := rfl; omega)
        apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 6 (by decide))
        apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 7 (by decide)) (by change (p3Fn4Pack24 b24).size ≤ 10000; omega)
        apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 8 (by decide)) (by decide) (by decide)
        rw [p3rq_enc_34]
        apply rt_roll hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 9 (by decide)) (fitsNum_small 34 (by decide)) (item := last) (r' := p3Fn4Pack24 b24 :: bRest :: outerRem :: (revInit.reverse ++ rest)) hrm34
        apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 10 (by decide))
        apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 11 (by decide)) (by rw [ba_data_append, Array.size_append]; change last.size + (p3Fn4Pack24 b24).size ≤ 10000; omega)
        apply rt_rot hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 12 (by decide))
        apply rt_rot hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 13 (by decide))
        apply rt_size hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 14 (by decide))
        rw [show bRest.data.size = 24 * k from hrem]
        apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 15 (by decide)) (p3rq_fits_nat (24 * k) (by omega))
        exact runsTo_refl _
      have hrotEq : p3Fn4RotBucket b24 bks = (last ++ p3Fn4Pack24 b24) :: revInit.reverse := by
        unfold p3Fn4RotBucket; rw [hrev]
      cases k with
      | zero =>
        have hempty : bRest = ByteArray.empty := p3_ba_eq_empty_of_size_zero hrem
        rw [hempty] at hstep
        dsimp only [p3Fn4PackInner]; rw [hrotEq]
        apply rt_cast_cost (by omega : 29 + 1 = 30 * 1)
        exact runsTo_trans hstep (runsTo_until_exit
          { ops := p3FnOps_4, ip := 216, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                     ByteArray.empty :: outerRem :: (((last ++ p3Fn4Pack24 b24) :: revInit.reverse) ++ rest),
            altStack := alt, controlStack := .loop 186 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          186 ctrl _ _ rfl hact (p3_fn4_lt 216 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 16 (by decide))) rfl rfl toBool_one_true)
      | succ k' =>
        have htb : toBool (encodeScriptNum (if (Int.ofNat (24 * (k' + 1)) == 0) = true then 1 else 0)) = false := by
          rw [show 24 * (k' + 1) = (24 * k' + 23) + 1 from by omega]; exact p3rq_not_succ_toBool _
        have hrotP := p3Fn4RotBucket_props b24 bks maxSz hb24 hbksLen hsz
        have hih := ih (maxSz + 51) bRest (p3Fn4RotBucket b24 bks) (by omega) (by omega) hrem hrotP.1 hrotP.2 (by omega)
        rw [hrotEq] at hih
        conv => rhs; dsimp only [p3Fn4PackInner]
        rw [hrotEq]
        apply rt_cast_cost (by omega : 29 + (1 + 30 * (k' + 1)) = 30 * (k' + 1 + 1))
        exact runsTo_trans hstep (runsTo_trans
          (runsTo_until_continue
            { ops := p3FnOps_4, ip := 216, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat (24 * (k' + 1)) == 0) = true then 1 else 0) ::
                       bRest :: outerRem :: (((last ++ p3Fn4Pack24 b24) :: revInit.reverse) ++ rest),
              altStack := alt, controlStack := .loop 186 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            186 ctrl _ _ rfl hact (p3_fn4_lt 216 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 16 (by decide))) rfl rfl htb)
          hih)

private theorem p3_fn4_loop10_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n maxSz : Nat) (bs : ByteArray) (bks rest : List ByteArray)
    (h1 : 1 ≤ n) (hmax : n ≤ 8) (hbs : bs.size = 384 * n)
    (hbksLen : bks.length = 32) (hsz : ∀ b ∈ bks, b.size ≤ maxSz) (hmaxB : maxSz + 816 * n ≤ 9000) :
    RunsTo (488 * n)
      { ops := p3FnOps_4, ip := 183, codeSep := cs,
        stack := bs :: (bks ++ rest), altStack := alt, controlStack := .loop 182 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 221, codeSep := cs,
        stack := ByteArray.empty :: (p3Fn4PackOuter n bs bks ++ rest), altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 182 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction n generalizing bs bks maxSz with
  | zero => omega
  | succ k ih =>
    let c384 := bs.extract 0 384
    let oRem := bs.extract 384 bs.size
    have hc384 : c384.size = 24 * 16 := by rw [ba_size_extract _ _ _ (by decide)]; omega
    have hrem : oRem.size = 384 * k := by rw [ba_size_extract _ _ _ (by omega)]; omega
    have hpre : RunsTo 4
        { ops := p3FnOps_4, ip := 183, codeSep := cs,
          stack := bs :: (bks ++ rest), altStack := alt, controlStack := .loop 182 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 187, codeSep := cs,
          stack := c384 :: oRem :: (bks ++ rest), altStack := alt, controlStack := .loop 186 false :: .loop 182 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
      apply rt_push (.direct 2) (ByteArray.mk #[0x80, 0x01]) hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 23 (by decide)) (by decide) (by decide)
      rw [p3rq_enc_384]
      apply rt_split hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 24 (by decide)) (fitsNum_small 384 (by decide)) (by change 384 ≤ bs.size; omega)
      apply rt_swap hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 25 (by decide))
      exact runsTo_begin
        { ops := p3FnOps_4, ip := 186, codeSep := cs,
          stack := c384 :: oRem :: (bks ++ rest), altStack := alt, controlStack := .loop 182 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        rfl hact1 (p3_fn4_lt 186 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c4 26 (by decide)))
    have hinn := p3_fn4_loop10_inner tx idx cfg hcfg fn alt cs (.loop 182 false :: ctrl) hact1
      16 maxSz c384 oRem bks rest (by decide) (by decide) hc384 hbksLen hsz (by omega)
    have hpost : RunsTo 3
        { ops := p3FnOps_4, ip := 217, codeSep := cs,
          stack := ByteArray.empty :: oRem :: (p3Fn4PackInner 16 c384 bks ++ rest),
          altStack := alt, controlStack := .loop 182 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 220, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat (384 * k) == 0) = true then 1 else 0) ::
                   oRem :: (p3Fn4PackInner 16 c384 bks ++ rest),
          altStack := alt, controlStack := .loop 182 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
      apply rt_drop hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 17 (by decide))
      apply rt_size hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 18 (by decide))
      rw [show oRem.data.size = 384 * k from hrem]
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 19 (by decide)) (p3rq_fits_nat (384 * k) (by omega))
      exact runsTo_refl _
    have hstep := runsTo_trans hpre (runsTo_trans hinn hpost)
    cases k with
    | zero =>
      have hempty : oRem = ByteArray.empty := p3_ba_eq_empty_of_size_zero hrem
      rw [hempty] at hstep
      apply rt_cast_cost (by omega : (4 + (30 * 16 + 3)) + 1 = 488 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 220, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   ByteArray.empty :: (p3Fn4PackInner 16 c384 bks ++ rest),
          altStack := alt, controlStack := .loop 182 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        182 ctrl _ _ rfl hact (p3_fn4_lt 220 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 20 (by decide))) rfl rfl toBool_one_true)
    | succ k' =>
      have htb : toBool (encodeScriptNum (if (Int.ofNat (384 * (k' + 1)) == 0) = true then 1 else 0)) = false := by
        rw [show 384 * (k' + 1) = (384 * k' + 383) + 1 from by omega]; exact p3rq_not_succ_toBool _
      have hinnP := p3Fn4PackInner_props 16 c384 bks maxSz hc384 hbksLen hsz
      have hih := ih (maxSz + 51 * 16) oRem (p3Fn4PackInner 16 c384 bks) (by omega) (by omega) hrem hinnP.1 hinnP.2 (by omega)
      conv => rhs; dsimp only [p3Fn4PackOuter]
      apply rt_cast_cost (by omega : (4 + (30 * 16 + 3)) + (1 + 488 * (k' + 1)) = 488 * (k' + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 220, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (384 * (k' + 1)) == 0) = true then 1 else 0) ::
                     oRem :: (p3Fn4PackInner 16 c384 bks ++ rest),
            altStack := alt, controlStack := .loop 182 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          182 ctrl _ _ rfl hact (p3_fn4_lt 220 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 20 (by decide))) rfl rfl htb)
        hih)

private theorem p3_fn4_loop11 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (rem done rest : List ByteArray)
    (h1 : 1 ≤ rem.length) (htot : done.length + rem.length = 32)
    (hsz : ∀ b ∈ rem, b.size ≤ 9000) :
    RunsTo (11 * rem.length)
      { ops := p3FnOps_4, ip := 225, codeSep := cs,
        stack := done ++ rem.reverse ++ rest,
        altStack := encodeScriptNum (Int.ofNat rem.length) :: alt, controlStack := .loop 224 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 236, codeSep := cs,
        stack := p3Fn4BucketsToNums rem done ++ rest,
        altStack := encodeScriptNum 0 :: alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 224 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction rem generalizing done with
  | nil => simp at h1
  | cons b bs ih =>
    have hbsLe : bs.length < 32 := by simp only [List.length_cons] at htot; omega
    have hbSz : b.size ≤ 9000 := hsz b (by simp)
    have hcatSz : (b ++ zeroByte).data.size ≤ 9999 := by
      rw [ba_data_append, Array.size_append]; change b.size + 1 ≤ 9999; omega
    have hrm31 : removeAt 31 (done ++ (b :: bs).reverse ++ rest) =
        some (b, done ++ bs.reverse ++ rest) := by
      simp only [List.reverse_cons]
      have h := p3rq_rem_app (done ++ bs.reverse) (b :: rest) 0 b rest rfl
      rw [show (done ++ bs.reverse).length + 0 = 31 from by simp only [List.length_append, List.length_reverse]; simp at htot; omega] at h
      simpa [List.append_assoc] using h
    have hstep : RunsTo 10
        { ops := p3FnOps_4, ip := 225, codeSep := cs,
          stack := done ++ (b :: bs).reverse ++ rest,
          altStack := encodeScriptNum (Int.ofNat (bs.length + 1)) :: alt, controlStack := .loop 224 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 235, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat bs.length == 0) = true then 1 else 0) ::
                   (encodeScriptNum (decodeScriptNum (b ++ zeroByte)) :: done) ++ bs.reverse ++ rest,
          altStack := encodeScriptNum (Int.ofNat bs.length) :: alt, controlStack := .loop 224 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) = 10)
      apply rt_push (.direct 1) (ByteArray.mk #[0x1f]) hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 25 (by decide)) (by decide) (by decide)
      rw [p3rq_enc_31]
      apply rt_roll hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 26 (by decide)) (fitsNum_small 31 (by decide)) (item := b) (r' := done ++ bs.reverse ++ rest) hrm31
      apply rt_push (.direct 1) zeroByte hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 27 (by decide)) (by decide) (by decide)
      apply rt_cat hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 28 (by decide)) (by omega)
      apply rt_bin2num hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 29 (by decide)) (by omega) (p3rq_fits_decode_le _ hcatSz)
      apply rt_fromAlt hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 30 (by decide))
      apply rt_1sub hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 31 (by decide)) (p3rq_fits_nat (bs.length + 1) (by omega))
        (by rw [show (Int.ofNat (bs.length + 1) - 1 : Int) = Int.ofNat bs.length from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat bs.length (by omega))
      rw [show (Int.ofNat (bs.length + 1) - 1 : Int) = Int.ofNat bs.length from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 32 (by decide))
      apply rt_toAlt hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 33 (by decide))
      apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 34 (by decide)) (p3rq_fits_nat bs.length (by omega))
      exact runsTo_refl _
    cases bs with
    | nil =>
      simp only [List.reverse_nil, List.append_nil] at hstep
      apply rt_cast_cost (by omega : 10 + 1 = 11 * 1)
      exact runsTo_trans hstep (runsTo_until_exit
        { ops := p3FnOps_4, ip := 235, codeSep := cs,
          stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) ::
                   (encodeScriptNum (decodeScriptNum (b ++ zeroByte)) :: done) ++ rest,
          altStack := encodeScriptNum 0 :: alt, controlStack := .loop 224 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        224 ctrl _ _ rfl hact (p3_fn4_lt 235 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 35 (by decide))) rfl rfl toBool_one_true)
    | cons b' bs' =>
      have htb := p3rq_not_succ_toBool bs'.length
      have hih := ih (encodeScriptNum (decodeScriptNum (b ++ zeroByte)) :: done) (by simp) (by simp at htot ⊢; omega)
        (fun x hx => hsz x (List.mem_cons_of_mem b hx))
      apply rt_cast_cost (by omega : 10 + (1 + 11 * (bs'.length + 1)) = 11 * (bs'.length + 1 + 1))
      exact runsTo_trans hstep (runsTo_trans
        (runsTo_until_continue
          { ops := p3FnOps_4, ip := 235, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat (bs'.length + 1) == 0) = true then 1 else 0) ::
                     (encodeScriptNum (decodeScriptNum (b ++ zeroByte)) :: done) ++ (b' :: bs').reverse ++ rest,
            altStack := encodeScriptNum (Int.ofNat (bs'.length + 1)) :: alt, controlStack := .loop 224 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          224 ctrl _ _ rfl hact (p3_fn4_lt 235 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 35 (by decide))) rfl rfl htb)
        hih)

private theorem p3_fn4_loop12 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (tbl : List ByteArray) (q endQ : Nat) (qBlobs : List ByteArray)
    (hendLe : endQ ≤ 17) (hrange : P3QueryRangeValid tbl q endQ qBlobs) :
    RunsTo (7361 * (endQ - q))
      { ops := p3FnOps_4, ip := 243, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qBlobs),
        altStack := alt, controlStack := .loop 242 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 249, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat endQ) :: tbl,
        altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 242 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction hrange with
  | @single q qb hv =>
    have hstep : RunsTo 7360
        { ops := p3FnOps_4, ip := 243, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat (q + 1)) :: (tbl ++ ([] ++ [qb])),
          altStack := alt, controlStack := .loop 242 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 248, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat (q + 1) = Int.ofNat (q + 1))) ::
                   encodeScriptNum (Int.ofNat (q + 1)) :: encodeScriptNum (Int.ofNat (q + 1)) :: (tbl ++ []),
          altStack := alt, controlStack := .loop 242 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 7355) + (1 + (1 + (1 + 0)))) = 7360)
      apply rt_push (.direct 1) p3FnId_2 hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn2 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 4 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_2) decode_p3FnBody_2
        ⟨hcfg, htbl, rfl, rfl, rfl, q, q + 1, tbl, [], qb, by decide, hv, rfl, rfl⟩
      apply rt_1add hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 5 (by decide)) (p3rq_fits_nat q (by omega))
        (by rw [show (Int.ofNat q + 1 : Int) = Int.ofNat (q + 1) from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat (q + 1) (by omega))
      rw [show (Int.ofNat q + 1 : Int) = Int.ofNat (q + 1) from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_2dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 6 (by decide))
      apply rt_numEq hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 7 (by decide)) (p3rq_fits_nat (q + 1) (by omega)) (p3rq_fits_nat (q + 1) (by omega))
      exact runsTo_refl _
    simp only [List.nil_append, List.append_nil] at hstep
    have htb : toBool (encodeBool (decide True)) = true := by decide
    apply rt_cast_cost (by omega : 7360 + 1 = 7361 * (q + 1 - q))
    exact runsTo_trans hstep (runsTo_until_exit
      { ops := p3FnOps_4, ip := 248, codeSep := cs,
        stack := encodeBool (decide True) ::
                 encodeScriptNum (Int.ofNat (q + 1)) :: encodeScriptNum (Int.ofNat (q + 1)) :: tbl,
        altStack := alt, controlStack := .loop 242 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      242 ctrl _ _ rfl hact (p3_fn4_lt 248 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c6 8 (by decide))) rfl rfl htb)
  | @step q endQ qb qbs hlt hv hrest ih =>
    have hqbsLen := (p3QueryRangeValid_len hrest).2
    have hstep : RunsTo 7360
        { ops := p3FnOps_4, ip := 243, codeSep := cs,
          stack := encodeScriptNum (Int.ofNat q) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ (qbs ++ [qb])),
          altStack := alt, controlStack := .loop 242 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 248, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat endQ = Int.ofNat (q + 1))) ::
                   encodeScriptNum (Int.ofNat (q + 1)) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qbs),
          altStack := alt, controlStack := .loop 242 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1 + ((1 + 7355) + (1 + (1 + (1 + 0)))) = 7360)
      apply rt_push (.direct 1) p3FnId_2 hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 3 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_p3_fn2 hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 4 (by decide))
        (p3FnLookup_of_hasTable htbl p3FnLookup_2) decode_p3FnBody_2
        ⟨hcfg, htbl, rfl, rfl, rfl, q, endQ, tbl, qbs, qb, by omega, hv, rfl, rfl⟩
      apply rt_1add hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 5 (by decide)) (p3rq_fits_nat q (by omega))
        (by rw [show (Int.ofNat q + 1 : Int) = Int.ofNat (q + 1) from by simp only [Int.ofNat_eq_natCast]; omega]; exact p3rq_fits_nat (q + 1) (by omega))
      rw [show (Int.ofNat q + 1 : Int) = Int.ofNat (q + 1) from by simp only [Int.ofNat_eq_natCast]; omega]
      apply rt_2dup hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 6 (by decide))
      apply rt_numEq hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 7 (by decide)) (p3rq_fits_nat endQ (by omega)) (p3rq_fits_nat (q + 1) (by omega))
      exact runsTo_refl _
    have htb : toBool (encodeBool (decide (Int.ofNat endQ = Int.ofNat (q + 1)))) = false := by
      rw [decide_eq_false (by intro h; have := Int.ofNat.inj h; omega)]; decide
    apply rt_cast_cost (by omega : 7360 + (1 + 7361 * (endQ - (q + 1))) = 7361 * (endQ - q))
    exact runsTo_trans hstep (runsTo_trans
      (runsTo_until_continue
        { ops := p3FnOps_4, ip := 248, codeSep := cs,
          stack := encodeBool (decide (Int.ofNat endQ = Int.ofNat (q + 1))) ::
                   encodeScriptNum (Int.ofNat (q + 1)) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qbs),
          altStack := alt, controlStack := .loop 242 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        242 ctrl _ _ rfl hact (p3_fn4_lt 248 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c6 8 (by decide))) rfl rfl htb)
      (ih hendLe))

private theorem p3_fn4_loop13 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (s : List ByteArray) (h1 : 1 ≤ s.length) (hmax : s.length ≤ 512) :
    RunsTo (4 * s.length + 2)
      { ops := p3FnOps_4, ip := 249, codeSep := cs,
        stack := s, altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 255, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hact1 : executionIsActive (.loop 249 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hbeg := runsTo_begin
    { ops := p3FnOps_4, ip := 249, codeSep := cs, stack := s, altStack := alt, controlStack := ctrl,
      fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn4_lt 249 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c6 9 (by decide)))
  have hdrain : ∀ (l : List ByteArray), 1 ≤ l.length → l.length ≤ 512 →
      RunsTo (4 * l.length)
        { ops := p3FnOps_4, ip := 250, codeSep := cs, stack := l, altStack := alt, controlStack := .loop 249 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := p3FnOps_4, ip := 254, codeSep := cs, stack := [], altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons x xs ih =>
      intro _ hle
      have hstep : RunsTo 3
          { ops := p3FnOps_4, ip := 250, codeSep := cs, stack := x :: xs, altStack := alt, controlStack := .loop 249 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := p3FnOps_4, ip := 253, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat xs.length == 0) = true then 1 else 0) :: xs,
            altStack := alt, controlStack := .loop 249 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
        apply rt_drop hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 10 (by decide))
        apply rt_depth hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 11 (by decide))
        apply rt_not hcfg hact1 (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 12 (by decide)) (p3rq_fits_nat xs.length (by simp at hle; omega))
        exact runsTo_refl _
      cases xs with
      | nil =>
        apply rt_cast_cost (by omega : 3 + 1 = 4 * 1)
        exact runsTo_trans hstep (runsTo_until_exit
          { ops := p3FnOps_4, ip := 253, codeSep := cs,
            stack := encodeScriptNum (if (Int.ofNat 0 == 0) = true then 1 else 0) :: [],
            altStack := alt, controlStack := .loop 249 false :: ctrl,
            fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          249 ctrl _ _ rfl hact (p3_fn4_lt 253 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c6 13 (by decide))) rfl rfl toBool_one_true)
      | cons y ys =>
        have htb := p3rq_not_succ_toBool ys.length
        apply rt_cast_cost (by omega : 3 + (1 + 4 * (ys.length + 1)) = 4 * (ys.length + 1 + 1))
        exact runsTo_trans hstep (runsTo_trans
          (runsTo_until_continue
            { ops := p3FnOps_4, ip := 253, codeSep := cs,
              stack := encodeScriptNum (if (Int.ofNat (ys.length + 1) == 0) = true then 1 else 0) :: y :: ys,
              altStack := alt, controlStack := .loop 249 false :: ctrl,
              fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
            249 ctrl _ _ rfl hact (p3_fn4_lt 253 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c6 13 (by decide))) rfl rfl htb)
          (ih (by simp) (by simp only [List.length_cons] at hle ⊢; omega)))
  have hend : RunsTo 1
      { ops := p3FnOps_4, ip := 254, codeSep := cs, stack := [], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 255, codeSep := cs, stack := [encodeScriptNum 1], altStack := alt, controlStack := ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + 0 = 1)
    apply rt_smallInt 1 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 14 (by decide))
    exact runsTo_refl _
  apply rt_cast_cost (by omega : 1 + (4 * s.length + 1) = 4 * s.length + 2)
  exact runsTo_trans hbeg (runsTo_trans (hdrain s h1 hmax) hend)

/-! ## Straight-Line Segment Lemmas for `fn[4]` -/

private theorem p3_fn4_seg0 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (startQ endQ : Nat) (qBlobs : List ByteArray) (inp0 : TxInput) (h : ByteArray)
    (hstart : startQ < endQ) (hend : endQ ≤ 17) (hlen : qBlobs.length = endQ - startQ)
    (hinp0 : tx.inputs[0]? = some inp0) (hunlock : inp0.unlockingBytecode = p3HeadPrefix ++ h)
    (hhSz : h.size = 9803) :
    let s1 := h.extract 3072 h.size
    let s2 := s1.extract 3072 s1.size
    let s3 := s2.extract 2256 s2.size
    let s4 := s3.extract 1024 s3.size
    let f0 := h.extract 0 3072
    let f1 := s1.extract 0 3072
    let f3 := s3.extract 0 1024
    let f4 := s4.extract 0 291
    RunsTo 65
      { ops := p3FnOps_4, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 22, codeSep := cs,
        stack := f4.extract 0 51 :: f4.extract 51 f4.size :: (f0 ++ f3) :: f1 ::
                 encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs,
        altStack := alt, controlStack := .loop 21 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  have hs1 : s1.size = 6731 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf0 : f0.size = 3072 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf3 : f3.size = 1024 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf4 : f4.size = 291 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hdep : (encodeScriptNum (Int.ofNat (endQ - startQ + 3)) :: encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs).length = endQ - startQ + 3 := by
    simp only [List.length_cons, hlen]
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 31) + (1 + (1 + ((1 + 12) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))))))))) = 65)
  apply rt_dup hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 0 (by decide))
  apply rt_smallInt 2 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 1 (by decide))
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 2 (by decide)) (fitsNum_small 2 (by decide)) rfl
  apply rt_sub hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 3 (by decide)) (p3rq_fits_nat endQ (by omega)) (p3rq_fits_nat startQ (by omega)) (by rw [p3rq_sub_nat (by omega)]; exact p3rq_fits_nat _ (by omega))
  rw [p3rq_sub_nat (by omega)]
  apply rt_smallInt 3 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 4 (by decide))
  apply rt_add hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 5 (by decide)) (p3rq_fits_nat _ (by omega)) (fitsNum_small 3 (by decide)) (by rw [p3rq_add_nat]; exact p3rq_fits_nat _ (by omega))
  rw [p3rq_add_nat]
  apply rt_depth hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 6 (by decide))
  rw [hdep]
  apply rt_numEqVerify hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 7 (by decide)) (p3rq_fits_nat _ (by omega)) (p3rq_fits_nat _ (by omega)) rfl
  apply rt_push (.direct 1) p3FnId_43 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 8 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn43 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 9 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_43) decode_p3FnBody_43
    ⟨hcfg, htbl, rfl, rfl, rfl, inp0, h, _, hinp0, hunlock, hhSz, rfl, rfl⟩
  unfold p3SplitHeadStack
  apply rt_smallInt 7 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 10 (by decide))
  apply rt_push (.direct 1) p3FnId_71 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 11 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn71 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 12 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_71) decode_p3FnBody_71
    ⟨hcfg, rfl, rfl, rfl, 7, _, _, _, _, _, _, _, _, by decide, rfl, rfl, rfl⟩
  apply rt_smallInt 3 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 13 (by decide))
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 14 (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_rot hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 15 (by decide))
  apply rt_cat hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 16 (by decide)) (by rw [ba_data_append, Array.size_append]; change f0.size + f3.size ≤ 10000; omega)
  apply rt_swap hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 17 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x33]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 18 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_51]
  apply rt_split hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 19 (by decide)) (fitsNum_small 51 (by decide)) (by change 51 ≤ f4.size; omega)
  apply rt_swap hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 20 (by decide))
  exact runsTo_begin
    { ops := p3FnOps_4, ip := 21, codeSep := cs,
      stack := f4.extract 0 51 :: f4.extract 51 f4.size :: (f0 ++ f3) :: f1 ::
               encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs,
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn4_lt 21 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c0 21 (by decide)))

private theorem p3_fn4_seg1 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (qs17 : List ByteArray) (f4Rem : ByteArray) (rest : List ByteArray)
    (hqsLen : qs17.length = 17) (hf4Rem : f4Rem.size = 240) :
    let u30 := p3UnpackU64Push f4Rem 30 []
    let b1 := f4Rem.extract 8 f4Rem.size
    let b2 := b1.extract 8 b1.size
    let b3 := b2.extract 8 b2.size
    let b4 := b3.extract 8 b3.size
    let b5 := b4.extract 8 b4.size
    let alpha : P3EF3 :=
      ⟨decodeScriptNum (f4Rem.extract 0 8 ++ zeroByte),
       decodeScriptNum (b1.extract 0 8 ++ zeroByte),
       decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
    let beta : P3EF3 :=
      ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
       decodeScriptNum (b4.extract 0 8 ++ zeroByte),
       decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
    RunsTo 318
      { ops := p3FnOps_4, ip := 30, codeSep := cs,
        stack := ByteArray.empty :: qs17 ++ f4Rem :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 46, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 26) :: pushP3EF3 alpha (pushP3EF3 P3EF3.one
                  (u30.take 24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest)))),
        altStack := alt, controlStack := .loop 45 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  have hdec := p3rq_unpack30_decomp f4Rem (qs17 ++ rest)
  dsimp only at hdec
  let u24 := (p3UnpackU64Push f4Rem 30 []).take 24
  have hu24 : u24.length = 24 := hdec.2
  let b1 := f4Rem.extract 8 f4Rem.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let alpha : P3EF3 :=
    ⟨decodeScriptNum (f4Rem.extract 0 8 ++ zeroByte),
     decodeScriptNum (b1.extract 0 8 ++ zeroByte),
     decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
  let beta : P3EF3 :=
    ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
     decodeScriptNum (b4.extract 0 8 ++ zeroByte),
     decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
  have hrm17 : removeAt 17 (qs17 ++ f4Rem :: rest) = some (f4Rem, qs17 ++ rest) := by
    have h := p3rq_rem_app qs17 (f4Rem :: rest) 0 f4Rem rest rfl
    rw [show qs17.length + 0 = 17 from by omega] at h; exact h
  have hp0 : (pushP3EF3 P3EF3.one (u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))))[32]? = some (encodeScriptNum alpha.c0) := by
    have h := p3rq_get_app_right (encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 1 :: u24)
      (pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))) 5 (encodeScriptNum alpha.c0) rfl
    rw [show (encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 1 :: u24).length + 5 = 32 from by simp only [List.length_cons, hu24]] at h
    exact h
  have hp1 : (encodeScriptNum alpha.c0 :: pushP3EF3 P3EF3.one (u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))))[32]? = some (encodeScriptNum alpha.c1) := by
    have h := p3rq_get_app_right (encodeScriptNum alpha.c0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 1 :: u24)
      (pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))) 4 (encodeScriptNum alpha.c1) rfl
    rw [show (encodeScriptNum alpha.c0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 1 :: u24).length + 4 = 32 from by simp only [List.length_cons, hu24]] at h
    exact h
  have hp2 : (encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 :: pushP3EF3 P3EF3.one (u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))))[32]? = some (encodeScriptNum alpha.c2) := by
    have h := p3rq_get_app_right (encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 1 :: u24)
      (pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))) 3 (encodeScriptNum alpha.c2) rfl
    rw [show (encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 :: encodeScriptNum 0 :: encodeScriptNum 0 :: encodeScriptNum 1 :: u24).length + 3 = 32 from by simp only [List.length_cons, hu24]] at h
    exact h
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + ((1 + (2 + 10 * 30)) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) = 318)
  apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 30 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 31 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_17]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 32 (by decide)) (fitsNum_small 17 (by decide)) (item := f4Rem) (r' := qs17 ++ rest) hrm17
  apply rt_smallInt 11 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 33 (by decide))
  rw [p3rq_enc_11]
  apply rt_invoke cert_p3_fn69 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 34 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_69) decode_p3FnBody_69
    ⟨hcfg, rfl, rfl, 30, f4Rem, qs17 ++ rest, by decide, by decide, by omega, rfl, rfl, rfl⟩
  rw [hdec.1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  apply rt_smallInt 1 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 35 (by decide))
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 36 (by decide)) (by decide) (by decide)
  apply rt_push .op0 ByteArray.empty hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 37 (by decide)) (by decide) (by decide)
  rw [show (ByteArray.empty :: ByteArray.empty :: encodeScriptNum (Int.ofNat 1) ::
      ((p3UnpackU64Push f4Rem 30 []).take 24 ++
        (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
         encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 :: (qs17 ++ rest)))) =
      pushP3EF3 P3EF3.one (u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest))) from rfl]
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 38 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_32]
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c0 39 (by decide)) (fitsNum_small 32 (by decide)) (item := encodeScriptNum alpha.c0) hp0
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 0 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_32]
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 1 (by decide)) (fitsNum_small 32 (by decide)) (item := encodeScriptNum alpha.c1) hp1
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 2 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_32]
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 3 (by decide)) (fitsNum_small 32 (by decide)) (item := encodeScriptNum alpha.c2) hp2
  apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 4 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_26]
  exact runsTo_begin
    { ops := p3FnOps_4, ip := 45, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat 26) :: pushP3EF3 alpha (pushP3EF3 P3EF3.one
                (u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ rest)))),
      altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (p3_fn4_lt 45 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 5 (by decide)))

private theorem p3_fn4_seg8 (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (ap74 efRem24 : List ByteArray) (beta alpha : P3EF3) (rest : List ByteArray)
    (hapLen : ap74.length = 74) (hefLen : efRem24.length = 24) (hbeta : beta.canonical) :
    let k0 := p3Colsk26 beta
    let b2 := P3EF3.sq beta
    let k1 := p3Colsk26 b2
    let b4 := P3EF3.sq b2
    let k2 := p3Colsk26 b4
    let b8 := P3EF3.sq b4
    let k3 := p3Colsk26 b8
    let k12 : List ByteArray :=
      [encodeScriptNum k3.2.2, encodeScriptNum k3.2.1, encodeScriptNum k3.1,
       encodeScriptNum k2.2.2, encodeScriptNum k2.2.1, encodeScriptNum k2.1,
       encodeScriptNum k1.2.2, encodeScriptNum k1.2.1, encodeScriptNum k1.1,
       encodeScriptNum k0.2.2, encodeScriptNum k0.2.1, encodeScriptNum k0.1]
    let tw96 := p3PowTable16 p3Fn4Tw5 (p3PowTable16 p3Fn4Tw4 (p3PowTable16 p3Fn4Tw3
      (p3PowTable16 p3Fn4Tw2 (p3PowTable16 p3Fn4Tw1 (p3PowTable16 p3Fn4Tw0 [])))))
    RunsTo 1487
      { ops := p3FnOps_4, ip := 109, codeSep := cs,
        stack := encodeScriptNum 0 :: ap74 ++ efRem24 ++ pushP3EF3 beta (pushP3EF3 alpha rest),
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 173, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 32) :: (tw96 ++ k12 ++ ap74 ++ efRem24 ++ rest),
        altStack := alt, controlStack := .loop 172 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let pre98 := ap74 ++ efRem24
  have hpre98 : pre98.length = 98 := by simp [pre98, hapLen, hefLen]
  have hrm103 : removeAt 103 (pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
      encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 :: rest) =
      some (encodeScriptNum alpha.c0, pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
        encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: rest) := by
    have h := p3rq_rem_app pre98
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
       encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: encodeScriptNum alpha.c0 :: rest)
      5 (encodeScriptNum alpha.c0)
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
       encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: rest) rfl
    rw [show pre98.length + 5 = 103 from by omega] at h; exact h
  have hrm102 : removeAt 102 (pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
      encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: rest) =
      some (encodeScriptNum alpha.c1, pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
        encodeScriptNum alpha.c2 :: rest) := by
    have h := p3rq_rem_app pre98
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
       encodeScriptNum alpha.c2 :: encodeScriptNum alpha.c1 :: rest)
      4 (encodeScriptNum alpha.c1)
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
       encodeScriptNum alpha.c2 :: rest) rfl
    rw [show pre98.length + 4 = 102 from by omega] at h; exact h
  have hrm101 : removeAt 101 (pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
      encodeScriptNum alpha.c2 :: rest) =
      some (encodeScriptNum alpha.c2, pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest) := by
    have h := p3rq_rem_app pre98
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 ::
       encodeScriptNum alpha.c2 :: rest)
      3 (encodeScriptNum alpha.c2)
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest) rfl
    rw [show pre98.length + 3 = 101 from by omega] at h; exact h
  have hpk100a : (pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest)[100]? =
      some (encodeScriptNum beta.c0) := by
    have h := p3rq_get_app_right pre98 (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest) 2 (encodeScriptNum beta.c0) rfl
    rw [show pre98.length + 2 = 100 from by omega] at h; exact h
  have hpk100b : (encodeScriptNum beta.c0 :: pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest)[100]? =
      some (encodeScriptNum beta.c1) := by
    have h := p3rq_get_app_right (encodeScriptNum beta.c0 :: pre98) (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest) 1 (encodeScriptNum beta.c1) rfl
    rw [show (encodeScriptNum beta.c0 :: pre98).length + 1 = 100 from by simp [hpre98]] at h; exact h
  have hpk100c : (encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest)[100]? =
      some (encodeScriptNum beta.c2) := by
    have h := p3rq_get_app_right (encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: pre98) (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest) 0 (encodeScriptNum beta.c2) rfl
    rw [show (encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: pre98).length + 0 = 100 from by simp [hpre98]] at h; exact h
  let k0 := p3Colsk26 beta
  have hrm103a : removeAt 103 (encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 ::
      pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest) =
      some (encodeScriptNum beta.c0, encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 ::
        pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: rest) := by
    have h := p3rq_rem_app (encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98)
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: rest)
      2 (encodeScriptNum beta.c0)
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: rest) rfl
    rw [show (encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98).length + 2 = 103 from by simp [hpre98]] at h; exact h
  have hrm103b : removeAt 103 (encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 ::
      pre98 ++ encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: rest) =
      some (encodeScriptNum beta.c1, encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 ::
        pre98 ++ encodeScriptNum beta.c2 :: rest) := by
    have h := p3rq_rem_app (encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98)
      (encodeScriptNum beta.c2 :: encodeScriptNum beta.c1 :: rest)
      1 (encodeScriptNum beta.c1)
      (encodeScriptNum beta.c2 :: rest) rfl
    rw [show (encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98).length + 1 = 103 from by simp [hpre98]] at h; exact h
  have hrm103c : removeAt 103 (encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 ::
      pre98 ++ encodeScriptNum beta.c2 :: rest) =
      some (encodeScriptNum beta.c2, encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 ::
        pre98 ++ rest) := by
    have h := p3rq_rem_app (encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98)
      (encodeScriptNum beta.c2 :: rest)
      0 (encodeScriptNum beta.c2) rest rfl
    rw [show (encodeScriptNum beta.c1 :: encodeScriptNum beta.c0 :: encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98).length + 0 = 103 from by simp [hpre98]] at h; exact h
  have htw := p3rq_tw_canon
  have hb2C : (P3EF3.sq beta).canonical := p3ef3_mul_canon _ _
  have hb4C : (P3EF3.sq (P3EF3.sq beta)).canonical := p3ef3_mul_canon _ _
  have hb8C : (P3EF3.sq (P3EF3.sq (P3EF3.sq beta))).canonical := p3ef3_mul_canon _ _
  apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 43) + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((1 + 73) + (1 + ((1 + 6) + (1 + ((1 + 43) + (1 + ((1 + 6) + (1 + ((1 + 73) + (1 + ((1 + 6) + (1 + ((1 + 43) + (1 + ((1 + 6) + (1 + ((1 + 73) + (1 + ((1 + 43) + (1 + (1 + ((1 + 168) + (1 + (1 + ((1 + 168) + (1 + (1 + ((1 + 168) + (1 + (1 + ((1 + 168) + (1 + (1 + ((1 + 168) + (1 + (1 + ((1 + 168) + (1 + (1 + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 1487)
  apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 29 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x67]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 30 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_103]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 31 (by decide)) (fitsNum_small 103 (by decide)) (item := encodeScriptNum alpha.c0) (r' := _) hrm103
  apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 32 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x66]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 33 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_102]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 34 (by decide)) (fitsNum_small 102 (by decide)) (item := encodeScriptNum alpha.c1) (r' := _) hrm102
  apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 35 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x65]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 36 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_101]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 37 (by decide)) (fitsNum_small 101 (by decide)) (item := encodeScriptNum alpha.c2) (r' := _) hrm101
  apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 38 (by decide))
  apply rt_push (.direct 1) (ByteArray.mk #[0x64]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 39 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_100]
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 0 (by decide)) (fitsNum_small 100 (by decide)) (item := encodeScriptNum beta.c0) hpk100a
  apply rt_push (.direct 1) (ByteArray.mk #[0x64]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 1 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_100]
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 2 (by decide)) (fitsNum_small 100 (by decide)) (item := encodeScriptNum beta.c1) hpk100b
  apply rt_push (.direct 1) (ByteArray.mk #[0x64]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 3 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_100]
  apply rt_pick hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 4 (by decide)) (fitsNum_small 100 (by decide)) (item := encodeScriptNum beta.c2) hpk100c
  apply rt_push (.direct 1) p3FnId_18 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 5 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn18 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 6 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_18) decode_p3FnBody_18
    ⟨hcfg, rfl, rfl, rfl, beta, _, hbeta, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x67]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 7 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_103]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 8 (by decide)) (fitsNum_small 103 (by decide)) (item := encodeScriptNum beta.c0) (r' := _) hrm103a
  apply rt_push (.direct 1) (ByteArray.mk #[0x67]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 9 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_103]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 10 (by decide)) (fitsNum_small 103 (by decide)) (item := encodeScriptNum beta.c1) (r' := _) hrm103b
  apply rt_push (.direct 1) (ByteArray.mk #[0x67]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 11 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_103]
  apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 12 (by decide)) (fitsNum_small 103 (by decide)) (item := encodeScriptNum beta.c2) (r' := _) hrm103c
  apply rt_smallInt 5 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 13 (by decide))
  rw [p3rq_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 14 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
    ⟨hcfg, htbl, rfl, rfl, rfl, beta, _, hbeta, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 15 (by decide))
  rw [p3rq_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 16 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_18 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 17 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn18 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 18 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_18) decode_p3FnBody_18
    ⟨hcfg, rfl, rfl, rfl, P3EF3.sq beta, _, hb2C, rfl, rfl⟩
  apply rt_smallInt 10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 19 (by decide))
  rw [p3rq_enc_10]
  apply rt_invoke cert_p3_fn96 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 20 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 21 (by decide))
  rw [p3rq_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 22 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
    ⟨hcfg, htbl, rfl, rfl, rfl, P3EF3.sq beta, _, hb2C, rfl, rfl⟩
  apply rt_smallInt 4 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 23 (by decide))
  rw [p3rq_enc_4]
  apply rt_invoke cert_p3_fn97 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 24 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_97) decode_p3FnBody_97
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_18 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 25 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn18 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 26 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_18) decode_p3FnBody_18
    ⟨hcfg, rfl, rfl, rfl, P3EF3.sq (P3EF3.sq beta), _, hb4C, rfl, rfl⟩
  apply rt_smallInt 10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 27 (by decide))
  rw [p3rq_enc_10]
  apply rt_invoke cert_p3_fn96 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 28 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_96) decode_p3FnBody_96
    ⟨hcfg, rfl, rfl, rfl, _, _, _, _, _, _, _, rfl, rfl⟩
  apply rt_smallInt 5 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 29 (by decide))
  rw [p3rq_enc_5]
  apply rt_invoke cert_p3_fn100 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 30 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_100) decode_p3FnBody_100
    ⟨hcfg, htbl, rfl, rfl, rfl, P3EF3.sq (P3EF3.sq beta), _, hb4C, rfl, rfl⟩
  apply rt_push (.direct 1) p3FnId_18 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 31 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_p3_fn18 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 32 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_18) decode_p3FnBody_18
    ⟨hcfg, rfl, rfl, rfl, P3EF3.sq (P3EF3.sq (P3EF3.sq beta)), _, hb8C, rfl, rfl⟩
  apply rt_push (.direct 9) _ hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 33 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_tw0]
  apply rt_smallInt 13 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 34 (by decide))
  rw [p3rq_enc_13]
  apply rt_invoke cert_p3_fn10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 35 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_10) decode_p3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p3Fn4Tw0, _, htw.1, rfl, rfl⟩
  apply rt_push (.direct 9) _ hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 36 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_tw1]
  apply rt_smallInt 13 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 37 (by decide))
  rw [p3rq_enc_13]
  apply rt_invoke cert_p3_fn10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 38 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_10) decode_p3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p3Fn4Tw1, _, htw.2.1, rfl, rfl⟩
  apply rt_push (.direct 8) _ hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c3 39 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_tw2]
  apply rt_smallInt 13 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 0 (by decide))
  rw [p3rq_enc_13]
  apply rt_invoke cert_p3_fn10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 1 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_10) decode_p3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p3Fn4Tw2, _, htw.2.2.1, rfl, rfl⟩
  apply rt_push (.direct 8) _ hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 2 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_tw3]
  apply rt_smallInt 13 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 3 (by decide))
  rw [p3rq_enc_13]
  apply rt_invoke cert_p3_fn10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 4 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_10) decode_p3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p3Fn4Tw3, _, htw.2.2.2.1, rfl, rfl⟩
  apply rt_push (.direct 9) _ hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 5 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_tw4]
  apply rt_smallInt 13 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 6 (by decide))
  rw [p3rq_enc_13]
  apply rt_invoke cert_p3_fn10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 7 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_10) decode_p3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p3Fn4Tw4, _, htw.2.2.2.2.1, rfl, rfl⟩
  apply rt_push (.direct 9) _ hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 8 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_tw5]
  apply rt_smallInt 13 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 9 (by decide))
  rw [p3rq_enc_13]
  apply rt_invoke cert_p3_fn10 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 10 (by decide))
    (p3FnLookup_of_hasTable htbl p3FnLookup_10) decode_p3FnBody_10
    ⟨hcfg, htbl, rfl, rfl, rfl, p3Fn4Tw5, _, htw.2.2.2.2.2, rfl, rfl⟩
  apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 11 (by decide)) (by decide) (by decide)
  rw [p3rq_enc_32]
  have htwEq :
      p3PowTable16 p3Fn4Tw5 (p3PowTable16 p3Fn4Tw4 (p3PowTable16 p3Fn4Tw3
        (p3PowTable16 p3Fn4Tw2 (p3PowTable16 p3Fn4Tw1 (p3PowTable16 p3Fn4Tw0
          (encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq (P3EF3.sq beta)))).2.2 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq (P3EF3.sq beta)))).2.1 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq (P3EF3.sq beta)))).1 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq beta))).2.2 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq beta))).2.1 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq beta))).1 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq beta)).2.2 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq beta)).2.1 ::
           encodeScriptNum (p3Colsk26 (P3EF3.sq beta)).1 ::
           ((encodeScriptNum k0.2.2 :: encodeScriptNum k0.2.1 :: encodeScriptNum k0.1 :: pre98).append rest))))))) =
      p3PowTable16 p3Fn4Tw5 (p3PowTable16 p3Fn4Tw4 (p3PowTable16 p3Fn4Tw3
        (p3PowTable16 p3Fn4Tw2 (p3PowTable16 p3Fn4Tw1 (p3PowTable16 p3Fn4Tw0 []))))) ++
        [encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq (P3EF3.sq beta)))).2.2,
         encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq (P3EF3.sq beta)))).2.1,
         encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq (P3EF3.sq beta)))).1,
         encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq beta))).2.2,
         encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq beta))).2.1,
         encodeScriptNum (p3Colsk26 (P3EF3.sq (P3EF3.sq beta))).1,
         encodeScriptNum (p3Colsk26 (P3EF3.sq beta)).2.2,
         encodeScriptNum (p3Colsk26 (P3EF3.sq beta)).2.1,
         encodeScriptNum (p3Colsk26 (P3EF3.sq beta)).1,
         encodeScriptNum (p3Colsk26 beta).2.2,
         encodeScriptNum (p3Colsk26 beta).2.1,
         encodeScriptNum (p3Colsk26 beta).1] ++ ap74 ++ efRem24 ++ rest := by
    rw [p3rq_powTable16_split p3Fn4Tw0, p3rq_powTable16_app, p3rq_powTable16_app,
        p3rq_powTable16_app, p3rq_powTable16_app, p3rq_powTable16_app]
    simp only [k0, pre98, List.append_eq, List.append_assoc, List.cons_append, List.nil_append]
  rw [htwEq]
  exact runsTo_begin _ rfl hact (p3_fn4_lt 172 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c4 12 (by decide)))

/-! ## Master Query-Role Predicate & Certified `fn[4]` (`id=0x0c`, 255 ops) + 6 Wrappers `fn[90..95]` -/

/-- Complete validity predicate for a query-verification worker (`fn[4]` / `ROLE_QRY_0..5`). -/
def P3RoleQueryValid (tx : Tx) (startQ endQ : Nat) (qBlobs : List ByteArray) : Prop :=
  startQ < endQ ∧ endQ ≤ 17 ∧
  ∃ (inp0 : TxInput) (h : ByteArray),
    tx.inputs[0]? = some inp0 ∧
    inp0.unlockingBytecode = p3HeadPrefix ++ h ∧
    h.size = 9803 ∧
    let s1 := h.extract 3072 h.size
    let s2 := s1.extract 3072 s1.size
    let s3 := s2.extract 2256 s2.size
    let s4 := s3.extract 1024 s3.size
    let f4 := s4.extract 0 291
    let f4Rem := f4.extract 51 f4.size
    let b1 := f4Rem.extract 8 f4Rem.size
    let b2 := b1.extract 8 b1.size
    let b3 := b2.extract 8 b2.size
    let b4 := b3.extract 8 b3.size
    let b5 := b4.extract 8 b4.size
    let alpha : P3EF3 :=
      ⟨decodeScriptNum (f4Rem.extract 0 8 ++ zeroByte),
       decodeScriptNum (b1.extract 0 8 ++ zeroByte),
       decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
    let beta : P3EF3 :=
      ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
       decodeScriptNum (b4.extract 0 8 ++ zeroByte),
       decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
    alpha.canonical ∧ beta.canonical ∧
    P3QueryRangeValid (p3Fn4BuildTable h) startQ endQ qBlobs

private theorem p3_fn4_phaseA (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fnOut)
    (altOut : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (startQ endQ : Nat) (qBlobs : List ByteArray) (inp0 : TxInput) (h : ByteArray)
    (hstart : startQ < endQ) (hend : endQ ≤ 17) (hqLen : qBlobs.length = endQ - startQ)
    (hinp0 : tx.inputs[0]? = some inp0) (hunlock : inp0.unlockingBytecode = p3HeadPrefix ++ h)
    (hhSz : h.size = 9803)
    (halphaC :
      let f4 := (((((h.extract 3072 h.size).extract 3072 (h.extract 3072 h.size).size).extract 2256
        ((h.extract 3072 h.size).extract 3072 (h.extract 3072 h.size).size).size).extract 1024
        (((h.extract 3072 h.size).extract 3072 (h.extract 3072 h.size).size).extract 2256
          ((h.extract 3072 h.size).extract 3072 (h.extract 3072 h.size).size).size).size).extract 0 291)
      let f4_240 := f4.extract 51 f4.size
      let b1 := f4_240.extract 8 f4_240.size
      let b2 := b1.extract 8 b1.size
      (P3EF3.mk (decodeScriptNum (f4_240.extract 0 8 ++ zeroByte))
        (decodeScriptNum (b1.extract 0 8 ++ zeroByte))
        (decodeScriptNum (b2.extract 0 8 ++ zeroByte))).canonical) :
    let s1 := h.extract 3072 h.size
    let s2 := s1.extract 3072 s1.size
    let s3 := s2.extract 2256 s2.size
    let s4 := s3.extract 1024 s3.size
    let f0 := h.extract 0 3072
    let f1 := s1.extract 0 3072
    let f3 := s3.extract 0 1024
    let f4 := s4.extract 0 291
    let caps := f0 ++ f3
    let f4_51 := f4.extract 0 51
    let f4_240 := f4.extract 51 f4.size
    let b1 := f4_240.extract 8 f4_240.size
    let b2 := b1.extract 8 b1.size
    let b3 := b2.extract 8 b2.size
    let b4 := b3.extract 8 b3.size
    let b5 := b4.extract 8 b4.size
    let alpha : P3EF3 :=
      ⟨decodeScriptNum (f4_240.extract 0 8 ++ zeroByte),
       decodeScriptNum (b1.extract 0 8 ++ zeroByte),
       decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
    let beta : P3EF3 :=
      ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
       decodeScriptNum (b4.extract 0 8 ++ zeroByte),
       decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
    let qs17 := p3Fn4Unpack3 f4_51 17 []
    let u24 := (p3UnpackU64Push f4_240 30 []).take 24
    let c26 := p3Fn4PowEF3 26 alpha P3EF3.one
    let c46 := p3Fn4PowEF3 20 alpha c26
    let altLo26 := p3Fn4PackLoAlt 26 alpha P3EF3.one []
    let altHi20 := p3Fn4PackHiAlt 20 alpha c26 []
    let altLo48 := p3Fn4PackLoAlt 48 alpha c46 []
    let ap48 := (altLo48.map encodeScriptNum).reverse
    let ap20 := p3Fn4AddPairs (altLo26.take 20) altHi20.reverse []
    let ap6 := ((altLo26.drop 20).map encodeScriptNum).reverse
    let ap74 := ap6 ++ ap20 ++ ap48
    let tailRest : List ByteArray := caps :: f1 :: encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs
    RunsTo 11180
      { ops := p3FnOps_4, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 109, codeSep := cs,
        stack := encodeScriptNum 0 :: (ap74 ++ u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ tailRest))),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  let caps := f0 ++ f3
  let f4_51 := f4.extract 0 51
  let f4_240 := f4.extract 51 f4.size
  have hs1 : s1.size = 6731 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf4Sz : f4.size = 291 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf4_51 : f4_51.size = 3 * 17 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  have hf4_240 : f4_240.size = 240 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  let b1 := f4_240.extract 8 f4_240.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let alpha : P3EF3 :=
    ⟨decodeScriptNum (f4_240.extract 0 8 ++ zeroByte),
     decodeScriptNum (b1.extract 0 8 ++ zeroByte),
     decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
  let beta : P3EF3 :=
    ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
     decodeScriptNum (b4.extract 0 8 ++ zeroByte),
     decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
  let tailRest : List ByteArray := caps :: f1 :: encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs
  let qs17 := p3Fn4Unpack3 f4_51 17 []
  have hqsLen : qs17.length = 17 := by rw [p3Fn4Unpack3_len]; rfl
  let u24 := (p3UnpackU64Push f4_240 30 []).take 24
  have hseg0 := p3_fn4_seg0 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    startQ endQ qBlobs inp0 h hstart hend hqLen hinp0 hunlock hhSz
  dsimp only at hseg0
  have hloop1 := p3_fn4_loop1 tx idx cfg hcfg fnOut altOut cs ctrl hact
    17 f4_51 (f4_240 :: tailRest) (by decide) (by decide) hf4_51
  rw [p3Fn4Unpack3_split] at hloop1
  have hseg1 := p3_fn4_seg1 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    qs17 f4_240 tailRest hqsLen hf4_240
  dsimp only at hseg1
  let stkMid := u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ tailRest))
  have honeC : P3EF3.one.canonical := ⟨⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
  have hloop2 := p3_fn4_loop2 tx idx cfg hcfg fnOut htbl cs ctrl hact
    26 alpha P3EF3.one stkMid [] altOut (by decide) (by decide) halphaC honeC
  let c26 := p3Fn4PowEF3 26 alpha P3EF3.one
  have hc26C : c26.canonical := p3Fn4PowEF3_canon 26 alpha P3EF3.one honeC
  let altLo26 := p3Fn4PackLoAlt 26 alpha P3EF3.one []
  have haltLo26P := p3Fn4PackLoAlt_props 26 alpha P3EF3.one [] honeC (by intro x hx; cases hx)
  have hseg2 : RunsTo 3
      { ops := p3FnOps_4, ip := 51, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 alpha (pushP3EF3 c26 stkMid),
        altStack := altLo26.map encodeScriptNum ++ altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 54, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 20) :: pushP3EF3 alpha (pushP3EF3 c26 stkMid),
        altStack := altLo26.map encodeScriptNum ++ altOut, controlStack := .loop 53 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 11 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 12 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_20]
    exact runsTo_begin _ rfl hact (p3_fn4_lt 53 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 13 (by decide)))
  have hloop3 := p3_fn4_loop3 tx idx cfg hcfg fnOut htbl cs ctrl hact
    20 alpha c26 stkMid altLo26 altOut (by decide) (by decide) halphaC hc26C
  rw [p3Fn4PackHiAlt_split] at hloop3
  let c46 := p3Fn4PowEF3 20 alpha c26
  have hc46C : c46.canonical := p3Fn4PowEF3_canon 20 alpha c26 hc26C
  let altHi20 := p3Fn4PackHiAlt 20 alpha c26 []
  have haltHi20P := p3Fn4PackHiAlt_props 20 alpha c26 [] hc26C (by intro x hx; cases hx)
  have hseg3 : RunsTo 3
      { ops := p3FnOps_4, ip := 59, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 alpha (pushP3EF3 c46 stkMid),
        altStack := (altHi20 ++ altLo26).map encodeScriptNum ++ altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 62, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 48) :: pushP3EF3 alpha (pushP3EF3 c46 stkMid),
        altStack := (altHi20 ++ altLo26).map encodeScriptNum ++ altOut, controlStack := .loop 61 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 19 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 20 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_48]
    exact runsTo_begin _ rfl hact (p3_fn4_lt 61 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 21 (by decide)))
  have hloop4 := p3_fn4_loop4 tx idx cfg hcfg fnOut htbl cs ctrl hact
    48 alpha c46 stkMid (altHi20 ++ altLo26) altOut (by decide) (by decide) halphaC hc46C
  rw [p3Fn4PackLoAlt_split] at hloop4
  let altLo48 := p3Fn4PackLoAlt 48 alpha c46 []
  have haltLo48P := p3Fn4PackLoAlt_props 48 alpha c46 [] hc46C (by intro x hx; cases hx)
  have hseg4 : RunsTo 18
      { ops := p3FnOps_4, ip := 67, codeSep := cs,
        stack := encodeScriptNum 0 :: pushP3EF3 alpha (pushP3EF3 (p3Fn4PowEF3 48 alpha c46) stkMid),
        altStack := (altLo48 ++ (altHi20 ++ altLo26)).map encodeScriptNum ++ altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 73, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 48) :: stkMid,
        altStack := (altLo48 ++ (altHi20 ++ altLo26)).map encodeScriptNum ++ altOut, controlStack := .loop 72 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + 12) + (1 + (1 + 0))))) = 18)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 27 (by decide))
    apply rt_smallInt 5 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 28 (by decide))
    apply rt_push (.direct 1) p3FnId_71 hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 29 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_p3_fn71 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 30 (by decide))
      (p3FnLookup_of_hasTable htbl p3FnLookup_71) decode_p3FnBody_71
      ⟨hcfg, rfl, rfl, rfl, 5, _, _, _, _, _, _, _, stkMid, by decide, rfl, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 31 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_48]
    exact runsTo_begin _ rfl hact (p3_fn4_lt 72 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c1 32 (by decide)))
  have haltLo48Len : altLo48.length = 48 := by dsimp only [altLo48]; rw [haltLo48P.1]; rfl
  have haltHi20Len : altHi20.length = 20 := by dsimp only [altHi20]; rw [haltHi20P.1]; rfl
  have haltLo26Len : altLo26.length = 26 := by dsimp only [altLo26]; rw [haltLo26P.1]; rfl
  have hloop5 := p3_fn4_loop5 tx idx cfg hcfg fnOut cs ctrl hact
    (altLo48.map encodeScriptNum) stkMid ((altHi20 ++ altLo26).map encodeScriptNum ++ altOut)
    (by rw [List.length_map, haltLo48Len]; decide)
    (by rw [List.length_map, haltLo48Len]; decide)
  rw [show (altLo48.map encodeScriptNum).length = 48 from by rw [List.length_map, haltLo48Len]] at hloop5
  simp only [List.map_append, List.append_assoc] at hseg4 hloop5
  let ap48 := (altLo48.map encodeScriptNum).reverse
  have hseg5 : RunsTo 3
      { ops := p3FnOps_4, ip := 79, codeSep := cs,
        stack := encodeScriptNum 0 :: (ap48 ++ stkMid),
        altStack := altHi20.map encodeScriptNum ++ (altLo26.map encodeScriptNum ++ altOut), controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 82, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 20) :: (ap48 ++ stkMid),
        altStack := altHi20.map encodeScriptNum ++ (altLo26.map encodeScriptNum ++ altOut), controlStack := .loop 81 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c1 39 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 0 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_20]
    exact runsTo_begin _ rfl hact (p3_fn4_lt 81 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 1 (by decide)))
  have hloop6 := p3_fn4_loop6 tx idx cfg hcfg fnOut cs ctrl hact
    (altHi20.map encodeScriptNum) (ap48 ++ stkMid) (altLo26.map encodeScriptNum ++ altOut)
    (by rw [List.length_map, haltHi20Len]; decide)
    (by rw [List.length_map, haltHi20Len]; decide)
  rw [show (altHi20.map encodeScriptNum).length = 20 from by rw [List.length_map, haltHi20Len]] at hloop6
  have hlo26Split : altLo26 = altLo26.take 20 ++ altLo26.drop 20 := (List.take_append_drop 20 altLo26).symm
  have hlo20Len : (altLo26.take 20).length = 20 := by rw [List.length_take, haltLo26Len]; decide
  have hlo6Len : (altLo26.drop 20).length = 6 := by rw [List.length_drop, haltLo26Len]
  have hseg6 : RunsTo 3
      { ops := p3FnOps_4, ip := 88, codeSep := cs,
        stack := encodeScriptNum 0 :: ((altHi20.map encodeScriptNum).reverse ++ (ap48 ++ stkMid)),
        altStack := altLo26.map encodeScriptNum ++ altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 91, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 20) :: ([] ++ altHi20.reverse.map encodeScriptNum ++ (ap48 ++ stkMid)),
        altStack := (altLo26.take 20).map encodeScriptNum ++ ((altLo26.drop 20).map encodeScriptNum ++ altOut),
        controlStack := .loop 90 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [List.map_reverse, hlo26Split, List.map_append, List.append_assoc]
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 8 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 9 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_20]
    exact runsTo_begin _ rfl hact (p3_fn4_lt 90 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 10 (by decide)))
  have hloop7 := p3_fn4_loop7 tx idx cfg hcfg fnOut cs ctrl hact
    (altLo26.take 20) altHi20.reverse [] (ap48 ++ stkMid) ((altLo26.drop 20).map encodeScriptNum ++ altOut)
    (by omega) (by rw [hlo20Len, List.length_reverse, haltHi20Len])
    (by rw [List.length_nil, List.length_reverse, haltHi20Len])
    (fun x hx => haltLo26P.2 x (List.mem_of_mem_take hx))
    (fun x hx => haltHi20P.2 x (List.mem_reverse.mp hx))
  rw [hlo20Len] at hloop7
  let ap20 := p3Fn4AddPairs (altLo26.take 20) altHi20.reverse []
  have hseg7 : RunsTo 3
      { ops := p3FnOps_4, ip := 100, codeSep := cs,
        stack := encodeScriptNum 0 :: (ap20 ++ (ap48 ++ stkMid)),
        altStack := (altLo26.drop 20).map encodeScriptNum ++ altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 103, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 6) :: (ap20 ++ (ap48 ++ stkMid)),
        altStack := (altLo26.drop 20).map encodeScriptNum ++ altOut, controlStack := .loop 102 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + 0)) = 3)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 20 (by decide))
    apply rt_smallInt 6 hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c2 21 (by decide))
    exact runsTo_begin _ rfl hact (p3_fn4_lt 102 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c2 22 (by decide)))
  have hloop8 := p3_fn4_loop8 tx idx cfg hcfg fnOut cs ctrl hact
    ((altLo26.drop 20).map encodeScriptNum) (ap20 ++ (ap48 ++ stkMid)) altOut
    (by simp only [List.length_map, hlo6Len]; decide) (by simp only [List.length_map, hlo6Len]; decide)
  rw [show ((altLo26.drop 20).map encodeScriptNum).length = 6 from by simp only [List.length_map, hlo6Len]] at hloop8
  have hAssoc : ((altLo26.drop 20).map encodeScriptNum).reverse ++ (ap20 ++ (ap48 ++ stkMid)) =
      (((altLo26.drop 20).map encodeScriptNum).reverse ++ ap20 ++ ap48) ++ u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ tailRest)) := by
    have happ : ∀ (a b c d e : List ByteArray), a ++ (b ++ (c ++ (d ++ e))) = (a ++ b ++ c) ++ d ++ e := by
      intro a b c d e; simp only [List.append_assoc]
    exact happ ((altLo26.drop 20).map encodeScriptNum).reverse ap20 ap48 u24 (pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ tailRest)))
  rw [hAssoc] at hloop8
  have hP1 := runsTo_trans hseg0 (runsTo_trans hloop1 (runsTo_trans hseg1 (runsTo_trans hloop2 (runsTo_trans hseg2 hloop3))))
  have hP2 := runsTo_trans hseg3 (runsTo_trans hloop4 (runsTo_trans hseg4 (runsTo_trans hloop5 (runsTo_trans hseg5 hloop6))))
  have hP3 := runsTo_trans hseg6 (runsTo_trans hloop7 (runsTo_trans hseg7 hloop8))
  apply rt_cast_cost (by omega :
    (65 + (136 + (318 + (2756 + (3 + 2160))))) +
    ((3 + (5088 + (18 + (288 + (3 + 120))))) +
    (3 + (180 + (3 + 36)))) =
    11180)
  exact runsTo_trans hP1 (runsTo_trans hP2 hP3)

private theorem p3_fn4_phaseB (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fnOut)
    (altOut : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (ap74 u24 qs17 : List ByteArray) (beta alpha : P3EF3) (caps f1 : ByteArray) (qTail : List ByteArray)
    (hap74Len : ap74.length = 74) (hu24Len : u24.length = 24) (hqsLen : qs17.length = 17)
    (hbetaC : beta.canonical) (hf1Sz : f1.size = 384 * 8) :
    let k0 := p3Colsk26 beta
    let b2s := P3EF3.sq beta
    let k1 := p3Colsk26 b2s
    let b4s := P3EF3.sq b2s
    let k2 := p3Colsk26 b4s
    let b8s := P3EF3.sq b4s
    let k3 := p3Colsk26 b8s
    let k12 : List ByteArray :=
      [encodeScriptNum k3.2.2, encodeScriptNum k3.2.1, encodeScriptNum k3.1,
       encodeScriptNum k2.2.2, encodeScriptNum k2.2.1, encodeScriptNum k2.1,
       encodeScriptNum k1.2.2, encodeScriptNum k1.2.1, encodeScriptNum k1.1,
       encodeScriptNum k0.2.2, encodeScriptNum k0.2.1, encodeScriptNum k0.1]
    let tw96 := p3PowTable16 p3Fn4Tw5 (p3PowTable16 p3Fn4Tw4 (p3PowTable16 p3Fn4Tw3
      (p3PowTable16 p3Fn4Tw2 (p3PowTable16 p3Fn4Tw1 (p3PowTable16 p3Fn4Tw0 [])))))
    let tbl224 := tw96 ++ k12 ++ ap74 ++ u24 ++ qs17 ++ [caps]
    let bks32 := p3Fn4PackOuter 8 f1 (List.replicate 32 ByteArray.empty)
    RunsTo 5943
      { ops := p3FnOps_4, ip := 109, codeSep := cs,
        stack := encodeScriptNum 0 :: (ap74 ++ u24 ++ pushP3EF3 beta (pushP3EF3 alpha (qs17 ++ caps :: f1 :: qTail))),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 236, codeSep := cs,
        stack := (p3Fn4BucketsToNums bks32.reverse [] ++ tbl224) ++ qTail,
        altStack := encodeScriptNum 0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  dsimp only
  let k0 := p3Colsk26 beta
  let b2s := P3EF3.sq beta
  let k1 := p3Colsk26 b2s
  let b4s := P3EF3.sq b2s
  let k2 := p3Colsk26 b4s
  let b8s := P3EF3.sq b4s
  let k3 := p3Colsk26 b8s
  let k12 : List ByteArray :=
    [encodeScriptNum k3.2.2, encodeScriptNum k3.2.1, encodeScriptNum k3.1,
     encodeScriptNum k2.2.2, encodeScriptNum k2.2.1, encodeScriptNum k2.1,
     encodeScriptNum k1.2.2, encodeScriptNum k1.2.1, encodeScriptNum k1.1,
     encodeScriptNum k0.2.2, encodeScriptNum k0.2.1, encodeScriptNum k0.1]
  let tw96 := p3PowTable16 p3Fn4Tw5 (p3PowTable16 p3Fn4Tw4 (p3PowTable16 p3Fn4Tw3
    (p3PowTable16 p3Fn4Tw2 (p3PowTable16 p3Fn4Tw1 (p3PowTable16 p3Fn4Tw0 [])))))
  let tbl224 := tw96 ++ k12 ++ ap74 ++ u24 ++ qs17 ++ [caps]
  have htbl224Len : tbl224.length = 224 := by
    simp only [tbl224, tw96, k12, List.length_append, List.length_cons, List.length_nil,
      p3rq_powTable16_len, hap74Len, hu24Len, hqsLen]
  have hseg8 := p3_fn4_seg8 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    ap74 u24 beta alpha (qs17 ++ caps :: f1 :: qTail) hap74Len hu24Len hbetaC
  dsimp only at hseg8
  have hseg8Out : tw96 ++ k12 ++ ap74 ++ u24 ++ (qs17 ++ caps :: f1 :: qTail) = tbl224 ++ f1 :: qTail := by
    have happ : ∀ (a b c d e : List ByteArray) (x : ByteArray) (r : List ByteArray),
        a ++ b ++ c ++ d ++ (e ++ x :: r) = (a ++ b ++ c ++ d ++ e ++ [x]) ++ r := by
      intro a b c d e x r; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact happ tw96 k12 ap74 u24 qs17 caps (f1 :: qTail)
  rw [hseg8Out] at hseg8
  have hloop9 := p3_fn4_loop9 tx idx cfg hcfg fnOut altOut cs ctrl hact
    32 (tbl224 ++ f1 :: qTail) (by decide) (by decide)
  have hrm256 : removeAt 256 (List.replicate 32 ByteArray.empty ++ (tbl224 ++ f1 :: qTail)) =
      some (f1, List.replicate 32 ByteArray.empty ++ (tbl224 ++ qTail)) := by
    have h := p3rq_rem_app (List.replicate 32 ByteArray.empty ++ tbl224) (f1 :: qTail) 0 f1 qTail rfl
    rw [show (List.replicate 32 ByteArray.empty ++ tbl224).length + 0 = 256 from by simp [htbl224Len]] at h
    simpa [List.append_assoc] using h
  have hseg9 : RunsTo 4
      { ops := p3FnOps_4, ip := 179, codeSep := cs,
        stack := encodeScriptNum 0 :: (List.replicate 32 ByteArray.empty ++ (tbl224 ++ f1 :: qTail)),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 183, codeSep := cs,
        stack := f1 :: (List.replicate 32 ByteArray.empty ++ (tbl224 ++ qTail)),
        altStack := altOut, controlStack := .loop 182 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 19 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 20 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_256]
    apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c4 21 (by decide)) (fitsNum_small 256 (by decide)) (item := f1)
      (r' := List.replicate 32 ByteArray.empty ++ (tbl224 ++ qTail)) hrm256
    exact runsTo_begin _ rfl hact (p3_fn4_lt 182 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c4 22 (by decide)))
  have hloop10 := p3_fn4_loop10_outer tx idx cfg hcfg fnOut altOut cs ctrl hact
    8 0 f1 (List.replicate 32 ByteArray.empty) (tbl224 ++ qTail)
    (by decide) (by decide) hf1Sz (by simp)
    (fun b hb => by have := List.eq_of_mem_replicate hb; subst this; decide) (by decide)
  let bks32 := p3Fn4PackOuter 8 f1 (List.replicate 32 ByteArray.empty)
  have hbks32P := p3Fn4PackOuter_props 8 f1 (List.replicate 32 ByteArray.empty) 0 hf1Sz (by simp)
    (fun b hb => by have := List.eq_of_mem_replicate hb; subst this; decide)
  have hbks32Len : bks32.length = 32 := by dsimp only [bks32]; exact hbks32P.1
  have hseg10 : RunsTo 4
      { ops := p3FnOps_4, ip := 221, codeSep := cs,
        stack := ByteArray.empty :: (bks32 ++ (tbl224 ++ qTail)),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 225, codeSep := cs,
        stack := [] ++ bks32.reverse.reverse ++ (tbl224 ++ qTail),
        altStack := encodeScriptNum (Int.ofNat 32) :: altOut, controlStack := .loop 224 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [List.nil_append, List.reverse_reverse]
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + 0))) = 4)
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 21 (by decide))
    apply rt_push (.direct 1) (ByteArray.mk #[0x20]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 22 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_32]
    apply rt_toAlt hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 23 (by decide))
    exact runsTo_begin _ rfl hact (p3_fn4_lt 224 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c5 24 (by decide)))
  have hloop11 := p3_fn4_loop11 tx idx cfg hcfg fnOut altOut cs ctrl hact
    bks32.reverse [] (tbl224 ++ qTail)
    (by rw [List.length_reverse, hbks32Len]; decide)
    (by rw [List.length_nil, List.length_reverse, hbks32Len])
    (fun b hb => by have := hbks32P.2 b (List.mem_reverse.mp hb); omega)
  rw [show bks32.reverse.length = 32 from by rw [List.length_reverse, hbks32Len]] at hloop11
  rw [show p3Fn4BucketsToNums bks32.reverse [] ++ (tbl224 ++ qTail) =
      (p3Fn4BucketsToNums bks32.reverse [] ++ tbl224) ++ qTail from (List.append_assoc _ _ _).symm] at hloop11
  apply rt_cast_cost (by omega :
    1487 + (192 + (4 + (3904 + (4 + 352)))) = 5943)
  exact runsTo_trans hseg8 (runsTo_trans hloop9 (runsTo_trans hseg9 (runsTo_trans hloop10 (runsTo_trans hseg10 hloop11))))

private theorem p3_fn4_phaseC (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fnOut : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fnOut)
    (altOut : List ByteArray) (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (tbl : List ByteArray) (startQ endQ : Nat) (qBlobs : List ByteArray)
    (htblLen : tbl.length = 256) (hend : endQ ≤ 17) (hrange : P3QueryRangeValid tbl startQ endQ qBlobs) :
    RunsTo (1041 + 7361 * (endQ - startQ))
      { ops := p3FnOps_4, ip := 236, codeSep := cs,
        stack := tbl ++ encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs,
        altStack := encodeScriptNum 0 :: altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 255, codeSep := cs,
        stack := [encodeScriptNum 1], altStack := altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hrm256b : removeAt 256 (tbl ++ encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs) =
      some (encodeScriptNum (Int.ofNat endQ), tbl ++ encodeScriptNum (Int.ofNat startQ) :: qBlobs) := by
    have h := p3rq_rem_app tbl (encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs)
      0 (encodeScriptNum (Int.ofNat endQ)) (encodeScriptNum (Int.ofNat startQ) :: qBlobs) rfl
    rw [show tbl.length + 0 = 256 from by omega] at h; exact h
  have hrm257b : removeAt 257 (encodeScriptNum (Int.ofNat endQ) :: (tbl ++ encodeScriptNum (Int.ofNat startQ) :: qBlobs)) =
      some (encodeScriptNum (Int.ofNat startQ), encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qBlobs)) := by
    have h := p3rq_rem_app (encodeScriptNum (Int.ofNat endQ) :: tbl) (encodeScriptNum (Int.ofNat startQ) :: qBlobs)
      0 (encodeScriptNum (Int.ofNat startQ)) qBlobs rfl
    rw [show (encodeScriptNum (Int.ofNat endQ) :: tbl).length + 0 = 257 from by simp [htblLen]] at h
    simpa [List.append_assoc] using h
  have hseg11 : RunsTo 7
      { ops := p3FnOps_4, ip := 236, codeSep := cs,
        stack := tbl ++ encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs,
        altStack := encodeScriptNum 0 :: altOut, controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := p3FnOps_4, ip := 243, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat startQ) :: encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qBlobs),
        altStack := altOut, controlStack := .loop 242 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by omega : 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))) = 7)
    apply rt_fromAlt hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 36 (by decide))
    apply rt_drop hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 37 (by decide))
    apply rt_push (.direct 2) (ByteArray.mk #[0x00, 0x01]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 38 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_256]
    apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c5 39 (by decide)) (fitsNum_small 256 (by decide)) (item := encodeScriptNum (Int.ofNat endQ))
      (r' := tbl ++ encodeScriptNum (Int.ofNat startQ) :: qBlobs) hrm256b
    apply rt_push (.direct 2) (ByteArray.mk #[0x01, 0x01]) hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 0 (by decide)) (by decide) (by decide)
    rw [p3rq_enc_257]
    apply rt_roll hcfg hact (p3_fn4_lt _ (by decide)) (p3Fn4_op_c6 1 (by decide)) (fitsNum_small 257 (by decide)) (item := encodeScriptNum (Int.ofNat startQ))
      (r' := encodeScriptNum (Int.ofNat endQ) :: (tbl ++ qBlobs)) hrm257b
    exact runsTo_begin _ rfl hact (p3_fn4_lt 242 (by decide)) (p3rq_get_eq rfl _ _ _ (p3Fn4_op_c6 2 (by decide)))
  have hloop12 := p3_fn4_loop12 tx idx cfg hcfg fnOut htbl altOut cs ctrl hact tbl startQ endQ qBlobs hend hrange
  have hloop13 := p3_fn4_loop13 tx idx cfg hcfg fnOut altOut cs ctrl hact
    (encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat endQ) :: tbl)
    (by simp [htblLen]) (by simp [htblLen])
  rw [show (encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat endQ) :: tbl).length = 258 from by simp [htblLen]] at hloop13
  apply rt_cast_cost (by omega :
    7 + (7361 * (endQ - startQ) + (4 * 258 + 2)) = 1041 + 7361 * (endQ - startQ))
  exact runsTo_trans hseg11 (runsTo_trans hloop12 hloop13)

/-- **Certified `fn[4]` (`id=0x0c`, `ROLE_QRY_CORE`, `18164 + 7361 * (endQ - startQ)` steps):**
    100% pure-kernel certification of the complete query-worker core (255 ops, 14 loops, 0 ifs):
    validates witness arity, reads Input 0 HEAD, constructs the 256-entry precomputed query table
    (final-poly Kronecker buckets, 6×16 twiddles, 4 FRI challenges, 74 alpha powers, 24 DEEP EF3s,
    17 query indices, 4,096 B Merkle caps), verifies every query `q ∈ [startQ, endQ)` via `fn[2]`,
    drains the stack, and pushes `1`. -/
theorem cert_p3_fn4 :
    FnSpec p3FnOps_4 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (startQ endQ : Nat) (qBlobs : List ByteArray),
        cost = 18164 + 7361 * (endQ - startQ) ∧
        P3RoleQueryValid tx startQ endQ qBlobs ∧
        sin = encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs ∧
        sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, startQ, endQ, qBlobs, rfl, hv, rfl, rfl⟩
  rcases hv with ⟨hstart, hend, inp0, h, hinp0, hunlock, hhSz, halphaC, hbetaC, hrange⟩
  have hqLen : qBlobs.length = endQ - startQ := (p3QueryRangeValid_len hrange).2
  let s1 := h.extract 3072 h.size
  let s2 := s1.extract 3072 s1.size
  let s3 := s2.extract 2256 s2.size
  let s4 := s3.extract 1024 s3.size
  let f0 := h.extract 0 3072
  let f1 := s1.extract 0 3072
  let f3 := s3.extract 0 1024
  let f4 := s4.extract 0 291
  let caps := f0 ++ f3
  let f4_51 := f4.extract 0 51
  let f4_240 := f4.extract 51 f4.size
  have hs1 : s1.size = 6731 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs2 : s2.size = 3659 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs3 : s3.size = 1403 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hs4 : s4.size = 379 := by rw [ba_size_extract _ _ _ (by omega)]; omega
  have hf1Sz : f1.size = 384 * 8 := by rw [ba_size_extract _ _ _ (by decide)]; omega
  let b1 := f4_240.extract 8 f4_240.size
  let b2 := b1.extract 8 b1.size
  let b3 := b2.extract 8 b2.size
  let b4 := b3.extract 8 b3.size
  let b5 := b4.extract 8 b4.size
  let alpha : P3EF3 :=
    ⟨decodeScriptNum (f4_240.extract 0 8 ++ zeroByte),
     decodeScriptNum (b1.extract 0 8 ++ zeroByte),
     decodeScriptNum (b2.extract 0 8 ++ zeroByte)⟩
  let beta : P3EF3 :=
    ⟨decodeScriptNum (b3.extract 0 8 ++ zeroByte),
     decodeScriptNum (b4.extract 0 8 ++ zeroByte),
     decodeScriptNum (b5.extract 0 8 ++ zeroByte)⟩
  let qs17 := p3Fn4Unpack3 f4_51 17 []
  let u24 := (p3UnpackU64Push f4_240 30 []).take 24
  let c26 := p3Fn4PowEF3 26 alpha P3EF3.one
  let c46 := p3Fn4PowEF3 20 alpha c26
  let altLo26 := p3Fn4PackLoAlt 26 alpha P3EF3.one []
  let altHi20 := p3Fn4PackHiAlt 20 alpha c26 []
  let altLo48 := p3Fn4PackLoAlt 48 alpha c46 []
  let ap48 := (altLo48.map encodeScriptNum).reverse
  let ap20 := p3Fn4AddPairs (altLo26.take 20) altHi20.reverse []
  let ap6 := ((altLo26.drop 20).map encodeScriptNum).reverse
  let ap74 := ap6 ++ ap20 ++ ap48
  have honeC : P3EF3.one.canonical := ⟨⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩, ⟨by decide, by unfold P pGoldilocks; decide⟩⟩
  have hc26C : c26.canonical := p3Fn4PowEF3_canon 26 alpha P3EF3.one honeC
  have hc46C : c46.canonical := p3Fn4PowEF3_canon 20 alpha c26 hc26C
  have haltLo26Len : altLo26.length = 26 := by dsimp only [altLo26]; rw [(p3Fn4PackLoAlt_props 26 alpha P3EF3.one [] honeC (by intro x hx; cases hx)).1]; rfl
  have haltHi20Len : altHi20.length = 20 := by dsimp only [altHi20]; rw [(p3Fn4PackHiAlt_props 20 alpha c26 [] hc26C (by intro x hx; cases hx)).1]; rfl
  have haltLo48Len : altLo48.length = 48 := by dsimp only [altLo48]; rw [(p3Fn4PackLoAlt_props 48 alpha c46 [] hc46C (by intro x hx; cases hx)).1]; rfl
  have hlo20Len : (altLo26.take 20).length = 20 := by rw [List.length_take, haltLo26Len]; decide
  have hlo6Len : (altLo26.drop 20).length = 6 := by rw [List.length_drop, haltLo26Len]
  have hap74Len : ap74.length = 74 := by
    have h48 : ap48.length = 48 := by simp only [ap48, List.length_reverse, List.length_map, haltLo48Len]
    have h20 : ap20.length = 20 := by
      dsimp only [ap20]; rw [p3Fn4AddPairs_len _ _ _ (by rw [hlo20Len, List.length_reverse, haltHi20Len])]; simp [hlo20Len]
    have h6 : ap6.length = 6 := by simp only [ap6, List.length_reverse, List.length_map, hlo6Len]
    simp only [ap74, List.length_append, h6, h20, h48]
  have hu24Len : u24.length = 24 := (p3rq_unpack30_decomp f4_240 []).2
  have hqsLen : qs17.length = 17 := by rw [p3Fn4Unpack3_len]; rfl
  have htblLen : (p3Fn4BuildTable h).length = 256 := by
    have hbks := (p3Fn4PackOuter_props 8 f1 (List.replicate 32 ByteArray.empty) 0 hf1Sz (by simp)
      (fun b hb => by have := List.eq_of_mem_replicate hb; subst this; decide)).1
    have hlen7 : ∀ (a b c d e i j : List ByteArray),
        (a ++ (b ++ c ++ d ++ e ++ i ++ j)).length =
          a.length + b.length + c.length + d.length + e.length + i.length + j.length := by
      intro a b c d e i j; simp only [List.length_append]; omega
    unfold p3Fn4BuildTable; dsimp only
    rw [hlen7, p3Fn4BucketsToNums_len, List.length_reverse, hbks, hap74Len, hu24Len, hqsLen]
    simp only [List.length_cons, List.length_nil, p3rq_powTable16_len]
  have hA := p3_fn4_phaseA tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    startQ endQ qBlobs inp0 h hstart hend hqLen hinp0 hunlock hhSz halphaC
  dsimp only at hA
  have hB := p3_fn4_phaseB tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    ap74 u24 qs17 beta alpha caps f1 (encodeScriptNum (Int.ofNat endQ) :: encodeScriptNum (Int.ofNat startQ) :: qBlobs)
    hap74Len hu24Len hqsLen hbetaC hf1Sz
  dsimp only at hB
  have hC := p3_fn4_phaseC tx idx cfg hcfg fnOut htbl altOut cs ctrl hact
    (p3Fn4BuildTable h) startQ endQ qBlobs htblLen hend hrange
  rw [show p3FnOps_4.size = 255 from p3FnOps_4_size]
  apply rt_cast_cost (by omega :
    11180 +
    (5943 + (1041 + 7361 * (endQ - startQ))) =
    18164 + 7361 * (endQ - startQ))
  exact runsTo_trans hA (runsTo_trans hB hC)

/-! ## The 6 Role-Entry Query Wrappers (`fn[91..95]` & `fn[90]`, Inputs 2..7) -/

/-- **Certified `fn[91]` (`id=0x03ea = 1002`, Input 2 `ROLE_QRY_0`, queries `[0, 3)`).** -/
theorem cert_p3_fn91 :
    FnSpec p3FnOps_91 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 40251 ∧
      P3RoleQueryValid tx 0 3 sin ∧ sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, hv, rfl⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + (18164 + 7361 * (3 - 0))) + 0))) = 40251)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  rw [p3rq_enc_12]
  apply rt_invoke cert_p3_fn4 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_4) decode_p3FnBody_4
    ⟨hcfg, htbl, rfl, rfl, 0, 3, sin, rfl, hv, rfl, rfl⟩
  exact runsTo_refl _


/-- **Certified `fn[92]` (`id=0x03eb = 1003`, Input 3 `ROLE_QRY_1`, queries `[3, 6)`).** -/
theorem cert_p3_fn92 :
    FnSpec p3FnOps_92 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 40251 ∧
      P3RoleQueryValid tx 3 6 sin ∧ sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, hv, rfl⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + (18164 + 7361 * (6 - 3))) + 0))) = 40251)
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  rw [show (encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat 6) :: encodeScriptNum (Int.ofNat 3) :: sin) =
      p3FnId_4 :: encodeScriptNum (Int.ofNat 6) :: encodeScriptNum (Int.ofNat 3) :: sin from by rw [p3rq_enc_12]]
  apply rt_invoke cert_p3_fn4 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_4) decode_p3FnBody_4
    ⟨hcfg, htbl, rfl, rfl, 3, 6, sin, rfl, hv, rfl, rfl⟩
  exact runsTo_refl _


/-- **Certified `fn[93]` (`id=0x03ec = 1004`, Input 4 `ROLE_QRY_2`, queries `[6, 9)`).** -/
theorem cert_p3_fn93 :
    FnSpec p3FnOps_93 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 40251 ∧
      P3RoleQueryValid tx 6 9 sin ∧ sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, hv, rfl⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + (18164 + 7361 * (9 - 6))) + 0))) = 40251)
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  rw [show (encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat 9) :: encodeScriptNum (Int.ofNat 6) :: sin) =
      p3FnId_4 :: encodeScriptNum (Int.ofNat 9) :: encodeScriptNum (Int.ofNat 6) :: sin from by rw [p3rq_enc_12]]
  apply rt_invoke cert_p3_fn4 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_4) decode_p3FnBody_4
    ⟨hcfg, htbl, rfl, rfl, 6, 9, sin, rfl, hv, rfl, rfl⟩
  exact runsTo_refl _


/-- **Certified `fn[94]` (`id=0x03ed = 1005`, Input 5 `ROLE_QRY_3`, queries `[9, 12)`).** -/
theorem cert_p3_fn94 :
    FnSpec p3FnOps_94 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 40251 ∧
      P3RoleQueryValid tx 9 12 sin ∧ sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, hv, rfl⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + (18164 + 7361 * (12 - 9))) + 0))) = 40251)
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  rw [show (encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat 9) :: sin) =
      p3FnId_4 :: encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat 9) :: sin from by rw [p3rq_enc_12]]
  apply rt_invoke cert_p3_fn4 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_4) decode_p3FnBody_4
    ⟨hcfg, htbl, rfl, rfl, 9, 12, sin, rfl, hv, rfl, rfl⟩
  exact runsTo_refl _


/-- **Certified `fn[95]` (`id=0x03ee = 1006`, Input 6 `ROLE_QRY_4`, queries `[12, 15)`).** -/
theorem cert_p3_fn95 :
    FnSpec p3FnOps_95 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 40251 ∧
      P3RoleQueryValid tx 12 15 sin ∧ sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, hv, rfl⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + (18164 + 7361 * (15 - 12))) + 0))) = 40251)
  apply rt_smallInt 12 hact (by decide) rfl
  apply rt_smallInt 15 hact (by decide) rfl
  apply rt_smallInt 12 hact (by decide) rfl
  rw [show (encodeScriptNum (Int.ofNat 12) :: encodeScriptNum (Int.ofNat 15) :: encodeScriptNum (Int.ofNat 12) :: sin) =
      p3FnId_4 :: encodeScriptNum (Int.ofNat 15) :: encodeScriptNum (Int.ofNat 12) :: sin from by rw [p3rq_enc_12]]
  apply rt_invoke cert_p3_fn4 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_4) decode_p3FnBody_4
    ⟨hcfg, htbl, rfl, rfl, 12, 15, sin, rfl, hv, rfl, rfl⟩
  exact runsTo_refl _


/-- **Certified `fn[90]` (`id=0x03ef = 1007`, Input 7 `ROLE_QRY_5`, queries `[15, 17)`).** -/
theorem cert_p3_fn90 :
    FnSpec p3FnOps_90 (fun tx _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasPlonky3D28Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      cost = 32890 ∧
      P3RoleQueryValid tx 15 17 sin ∧ sout = [encodeScriptNum 1]) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut hpre cs ctrl hact
  rcases hpre with ⟨hcfg, htbl, rfl, rfl, rfl, hv, rfl⟩
  apply rt_cast_cost (by omega : 1 + (1 + (1 + ((1 + (18164 + 7361 * (17 - 15))) + 0))) = 32890)
  apply rt_smallInt 15 hact (by decide) rfl
  apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide)
  rw [p3rq_enc_17]
  apply rt_smallInt 12 hact (by decide) rfl
  rw [p3rq_enc_12]
  apply rt_invoke cert_p3_fn4 hact (by decide) rfl
    (p3FnLookup_of_hasTable htbl p3FnLookup_4) decode_p3FnBody_4
    ⟨hcfg, htbl, rfl, rfl, 15, 17, sin, rfl, hv, rfl, rfl⟩
  exact runsTo_refl _

end CashVM.Plonky3D28Cert
