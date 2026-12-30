import CashVM.HoareStep
import CashVM.WhirM2Blake3V2CertMle64

/-!
# CashVM.WhirM2Blake3V2CertMacros

100% separate-specification Lean 4 CashVM bytecode certification of:
- **Section 0:** Universal packed-17B arithmetic lemmas (`cert_m2v2_fn46_MULE_PK_gen` and
  `cert_m2v2_fn49_MULE_UNRED_PK_gen` for arbitrary `ma * mb ≤ 8`, `cert_m2v2_fn47_CANON17_pb`
  for `PackedBound (128 * 256 ^ 16)`, plus `m2v2MulUnredPk` / `unpack17` algebraic bridges).
- **Section 1:** All **18 remaining straight-line `blob1` macros** (`fn4`, `fn5`, `fn9`, `fn16`,
  `fn22`, `fn24`, `fn26`, `fn28`, `fn31`, `fn32`, `fn34`, `fn36`, `fn38`, `fn39`, `fn42`, `fn43`,
  `fn44`, `fn45`), bringing certified coverage to **92 / 190 `OP_DEFINE` functions** (`88 / 95` of
  `blob1.hex`).

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**, **ZERO warnings**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 0: Universal Packed-17B Arithmetic & `MULE_PK` / `MULE_UNRED_PK` / `CANON17` -/

/-- Pure 17B-slot unreduced `EF3` product (matches `fn49` `MULE_UNRED_PK` on `PackedBound` inputs). -/
def m2v2MulUnredPk (va vb : Int) : Int :=
  let a0 := va.natAbs % 256 ^ 17
  let a1 := (va.natAbs / 256 ^ 17) % 256 ^ 17
  let a2 := va.natAbs / 256 ^ 34
  let b0 := vb.natAbs % 256 ^ 17
  let b1 := (vb.natAbs / 256 ^ 17) % 256 ^ 17
  let b2 := vb.natAbs / 256 ^ 34
  Int.ofNat (m2v2MuleUnredNat a0 a1 a2 b0 b1 b2)

theorem m2v2_extract_limbs {x0 x1 x2 : Nat} (hx0 : x0 < 256 ^ 17) (hx1 : x1 < 256 ^ 17) :
    let v := Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))
    v.natAbs % 256 ^ 17 = x0 ∧
    (v.natAbs / 256 ^ 17) % 256 ^ 17 = x1 ∧
    v.natAbs / 256 ^ 34 = x2 := by
  have hpos : 0 < 256 ^ 17 := by decide
  have h34 : 256 ^ 34 = 256 ^ 17 * 256 ^ 17 := by decide
  have h0 : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) % 256 ^ 17 = x0 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
  have hd1 : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) / 256 ^ 17 = x1 + 256 ^ 17 * x2 := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx0, Nat.zero_add]
  have h1 : (x1 + 256 ^ 17 * x2) % 256 ^ 17 = x1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
  have h2 : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) / 256 ^ 34 = x2 := by
    rw [h34, ← Nat.div_div_eq_div_mul, hd1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hx1, Nat.zero_add]
  exact ⟨h0, by dsimp only [Int.natAbs]; rw [hd1]; exact h1, h2⟩

theorem m2v2_unpack17_canon (v : Int) : (unpack17 v).canonical := by
  unfold unpack17 EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem m2v2_unpack17_add {M1 M2 : Nat} {u v : Int}
    (hu : PackedBound M1 u) (hv : PackedBound M2 v) (hsum : M1 + M2 ≤ 256 ^ 17) :
    unpack17 (u + v) = EF3.add (unpack17 u) (unpack17 v) := by
  rcases hu with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  rcases hv with ⟨y0, y1, y2, hy0, hy1, hy2, rfl⟩
  have hadd : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) + Int.ofNat (y0 + 256 ^ 17 * (y1 + 256 ^ 17 * y2)) =
      Int.ofNat ((x0 + y0) + 256 ^ 17 * ((x1 + y1) + 256 ^ 17 * (x2 + y2))) := by
    have hnat : ∀ (B : Nat),
        (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
        (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := fun B => by simp only [Nat.mul_add, Nat.add_mul]; omega
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (hnat (256 ^ 17))
  rw [hadd,
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.add fAdd; dsimp only
  have hm : ∀ a b : Nat, Int.ofNat (a + b) % P = (Int.ofNat a % P + Int.ofNat b % P) % P := fun a b => by
    rw [show Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b by rfl, Int.add_emod]
  rw [hm x0 y0, hm x1 y1, hm x2 y2]

theorem m2v2_ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply congrArg (· % P); rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  · apply congrArg (· % P); rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.mul_comm a.c2 b.c2, Int.add_comm (b.c1 * a.c0)]
  · apply congrArg (· % P); rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0, Int.add_comm (b.c2 * a.c0)]; omega

theorem m2v2_enc_small (n : Nat) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    encodeScriptNum (Int.ofNat n) = ByteArray.mk #[UInt8.ofNat n] := by
  apply encodeScriptNum_of_pos_bytes n [UInt8.ofNat n] (ByteArray.mk #[UInt8.ofNat n])
  all_goals
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
              n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem m2v2_mule_gen_alg (ma mb a0 a1 a2 b0 b1 b2 : Nat)
    (hmab : ma * mb ≤ 8)
    (ha0 : a0 < ma * PNat) (ha1 : a1 < ma * PNat) (ha2 : a2 < ma * PNat)
    (hb0 : b0 < mb * PNat) (hb1 : b1 < mb * PNat) (hb2 : b2 < mb * PNat) :
    let lo := a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))
    let hi := a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)
    let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
    let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
    let r2 := a0 * b2 + a1 * b1 + a2 * b0
    lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
    r0 < 15 * (ma * mb) * PNat ^ 2 ∧ r1 < 15 * (ma * mb) * PNat ^ 2 ∧ r2 < 15 * (ma * mb) * PNat ^ 2 ∧
    Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      Int.ofNat (lo + 256 ^ 51 * hi) ∧
    Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
    Int.ofNat r0 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                 ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c0 ∧
    Int.ofNat r1 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                 ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 ∧
    Int.ofNat r2 % P = (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
                                 ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c2 := by
  have hm : ∀ x y : Nat, x < ma * PNat → y < mb * PNat → x * y < (ma * mb) * PNat ^ 2 := fun x y hx hy => by
    have h1 : x * y < (ma * PNat) * (mb * PNat) := Nat.mul_lt_mul_of_lt_of_lt hx hy
    have h2 : (ma * PNat) * (mb * PNat) = (ma * mb) * PNat ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc ma PNat (mb * PNat), Nat.mul_left_comm PNat mb PNat, ← Nat.mul_assoc]
    omega
  have hm8 : (ma * mb) * PNat ^ 2 ≤ 8 * PNat ^ 2 := Nat.mul_le_mul_right (PNat ^ 2) hmab
  have h15eq : 15 * (ma * mb) * PNat ^ 2 = 15 * ((ma * mb) * PNat ^ 2) := Nat.mul_assoc 15 (ma * mb) (PNat ^ 2)
  have h00 := hm a0 b0 ha0 hb0; have h01 := hm a0 b1 ha0 hb1; have h02 := hm a0 b2 ha0 hb2
  have h10 := hm a1 b0 ha1 hb0; have h11 := hm a1 b1 ha1 hb1; have h12 := hm a1 b2 ha1 hb2
  have h20 := hm a2 b0 ha2 hb0; have h21 := hm a2 b1 ha2 hb1; have h22 := hm a2 b2 ha2 hb2
  have h120 : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have hlo : a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) < 128 * 256 ^ 50 := by
    have h1 : a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) < 128 * 256 ^ 33 := by
      have hm1 := Nat.mul_le_mul_left (256 ^ 17) (by omega : a0 * b2 + a1 * b1 + a2 * b0 + 1 ≤ 128 * 256 ^ 16)
      have hp : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by decide
      rw [Nat.mul_add, Nat.mul_one, hp] at hm1; omega
    have hm2 := Nat.mul_le_mul_left (256 ^ 17) (by omega : a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0) + 1 ≤ 128 * 256 ^ 33)
    have hp2 : 256 ^ 17 * (128 * 256 ^ 33) = 128 * 256 ^ 50 := by decide
    rw [Nat.mul_add, Nat.mul_one, hp2] at hm2; omega
  have hhi : a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2) < 128 * 256 ^ 33 := by
    have hm1 := Nat.mul_le_mul_left (256 ^ 17) (by omega : a2 * b2 + 1 ≤ 128 * 256 ^ 16)
    have hp : 256 ^ 17 * (128 * 256 ^ 16) = 128 * 256 ^ 33 := by decide
    rw [Nat.mul_add, Nat.mul_one, hp] at hm1; omega
  have hprodNat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) * (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
      (a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      256 ^ 51 * (a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)) := by
    have hpow : (256 ^ 51 : Nat) = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by decide
    rw [hpow]; generalize (256 ^ 17 : Nat) = B; simp only [Nat.mul_add, Nat.add_mul]
    have t1 : a0 * (B * b1) = B * (a0 * b1) := by rw [Nat.mul_left_comm]
    have t2 : a0 * (B * (B * b2)) = B * (B * (a0 * b2)) := by rw [Nat.mul_left_comm, Nat.mul_left_comm a0 B b2]
    have t3 : B * a1 * b0 = B * (a1 * b0) := by rw [Nat.mul_assoc]
    have t4 : B * a1 * (B * b1) = B * (B * (a1 * b1)) := by rw [Nat.mul_assoc, Nat.mul_left_comm a1 B b1]
    have t5 : B * a1 * (B * (B * b2)) = B * (B * (B * (a1 * b2))) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm a1 B (B * b2), Nat.mul_left_comm a1 B b2]
    have t6 : B * (B * a2) * b0 = B * (B * (a2 * b0)) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have t7 : B * (B * a2) * (B * b1) = B * (B * (B * (a2 * b1))) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a2 B b1]
    have t8 : B * (B * a2) * (B * (B * b2)) = B * (B * (B * (B * (a2 * b2)))) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm a2 B (B * b2), Nat.mul_left_comm a2 B b2]
    have t9 : B * (B * B) * (a1 * b2) = B * (B * (B * (a1 * b2))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have t10 : B * (B * B) * (a2 * b1) = B * (B * (B * (a2 * b1))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    have t11 : B * (B * B) * (B * (a2 * b2)) = B * (B * (B * (B * (a2 * b2)))) := by rw [Nat.mul_assoc, Nat.mul_assoc]
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]; omega
  have hfoldNat : (a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
      (a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)) * 7 =
      (a0 * b0 + 7 * (a1 * b2 + a2 * b1)) +
      256 ^ 17 * ((a0 * b1 + a1 * b0 + 7 * (a2 * b2)) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) := by
    generalize (256 ^ 17 : Nat) = B
    generalize a0 * b0 = S0; generalize a0 * b1 + a1 * b0 = S1
    generalize a0 * b2 + a1 * b1 + a2 * b0 = S2; generalize a1 * b2 + a2 * b1 = S3; generalize a2 * b2 = S4
    simp only [Nat.mul_add, Nat.add_mul]
    rw [Nat.mul_comm S3 7, Nat.mul_comm (B * S4) 7, ← Nat.mul_assoc 7 B S4, Nat.mul_comm 7 B, Nat.mul_assoc B 7 S4]
    omega
  have hc0 : Int.ofNat (a0 * b0 + 7 * (a1 * b2 + a2 * b1)) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c0 := by
    unfold EF3.mul; dsimp only; have h7 : ((7 : Nat) : Int) = 7 := rfl
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h7, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc1 : Int.ofNat (a0 * b1 + a1 * b0 + 7 * (a2 * b2)) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c1 := by
    unfold EF3.mul; dsimp only; have h7 : ((7 : Nat) : Int) = 7 := rfl
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, h7, Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hc2 : Int.ofNat (a0 * b2 + a1 * b1 + a2 * b0) % P =
      (EF3.mul ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩
               ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩).c2 := by
    unfold EF3.mul; dsimp only
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_emod, Int.mul_emod, Int.emod_emod]
  exact ⟨hlo, hhi, by omega, by omega, by omega,
    by simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using congrArg Int.ofNat hprodNat,
    by simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, show ((7 : Nat) : Int) = 7 from rfl] using congrArg Int.ofNat hfoldNat,
    hc0, hc1, hc2⟩

theorem m2v2MulUnredPk_props {ma mb : Nat} {wa wb : Int} (hmab : ma * mb ≤ 8)
    (hma : ma ≤ 8) (hmb : mb ≤ 8)
    (hwa : PackedBound (ma * PNat) wa) (hwb : PackedBound (mb * PNat) wb) :
    PackedBound (15 * (ma * mb) * PNat ^ 2) (m2v2MulUnredPk wa wb) ∧
    unpack17 (m2v2MulUnredPk wa wb) = EF3.mul (unpack17 wa) (unpack17 wb) := by
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h8P : 8 * PNat < 256 ^ 17 := by unfold PNat; decide
  have hmaP : ma * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hma
  have hmbP : mb * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hmb
  have ⟨la0, la1, la2⟩ := m2v2_extract_limbs (x0 := a0) (x1 := a1) (x2 := a2) (by omega) (by omega)
  have ⟨lb0, lb1, lb2⟩ := m2v2_extract_limbs (x0 := b0) (x1 := b1) (x2 := b2) (by omega) (by omega)
  have heq : m2v2MulUnredPk (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)))
      (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) = Int.ofNat (m2v2MuleUnredNat a0 a1 a2 b0 b1 b2) := by
    unfold m2v2MulUnredPk; dsimp only; rw [la0, la1, la2, lb0, lb1, lb2]
  rw [heq]
  have ⟨_, _, hr0, hr1, hr2, _, _, hc0, hc1, hc2⟩ := m2v2_mule_gen_alg ma mb a0 a1 a2 b0 b1 b2 hmab ha0 ha1 ha2 hb0 hb1 hb2
  have h120lt : 120 * PNat ^ 2 < 256 ^ 17 := by unfold PNat; decide
  have h15le : 15 * (ma * mb) * PNat ^ 2 ≤ 120 * PNat ^ 2 := by
    have : 15 * (ma * mb) ≤ 120 := by omega
    exact Nat.mul_le_mul_right (PNat ^ 2) this
  refine ⟨⟨_, _, _, hr0, hr1, hr2, rfl⟩, ?_⟩
  unfold m2v2MuleUnredNat EF3.mul
  rw [unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  simp only [EF3.mk.injEq]; exact ⟨hc0, hc1, hc2⟩

/-- Universal `MULE_PK` (`fn46`, cost `34`) for ANY `ma * mb ≤ 8`. -/
theorem cert_m2v2_fn46_MULE_PK_gen :
    FnSpec m2v2FnOps_46 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 34 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mb : Nat) (wa wb : Int) (rest : List ByteArray),
        ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul (unpack17 wa) (unpack17 wb))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, ma, mb, wa, wb, rest, hmab, hma, hmb, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rw [m2v2_ops_46_eq]
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h8P : 8 * PNat < 256 ^ 17 := by unfold PNat; decide
  have h8Ple : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hmaP : ma * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hma
  have hmbP : mb * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hmb
  have hua : unpack17 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) =
      ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  have hub : unpack17 (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) =
      ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ :=
    unpack17_of_packed (by omega) (by omega) (by omega)
  rw [hua, hub]
  have ⟨hlo, hhi, hr0, hr1, hr2, hprodEq, hfoldEq, hc0, hc1, hc2⟩ :=
    m2v2_mule_gen_alg ma mb a0 a1 a2 b0 b1 b2 hmab ha0 ha1 ha2 hb0 hb1 hb2
  let lo := a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))
  let hi := a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)
  let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
  let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
  let r2 := a0 * b2 + a1 * b1 + a2 * b0
  have h120lt : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
  have h15le : 15 * (ma * mb) * PNat ^ 2 ≤ 120 * PNat ^ 2 := Nat.mul_le_mul_right (PNat ^ 2) (by omega)
  have hfa : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    packedBound_fitsNum (M := 8 * PNat) h8Ple ⟨a0, a1, a2, by omega, by omega, by omega, rfl⟩
  have hfb : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    packedBound_fitsNum (M := 8 * PNat) h8Ple ⟨b0, b1, b2, by omega, by omega, by omega, rfl⟩
  have hlt51 : lo < 256 ^ 51 := by
    have : 128 * 256 ^ 50 < 256 ^ 51 := by decide
    omega
  have hlt34 : hi < 256 ^ 34 := by
    have : 128 * 256 ^ 33 < 256 ^ 34 := by decide
    omega
  have hfProd : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
    have hle : hi + 1 ≤ 256 ^ 34 := by omega
    have hm := Nat.mul_le_mul_left (256 ^ 51) hle
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hm
    exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) (by change lo + 256 ^ 51 * hi < 256 ^ 85; omega)
  have hfLo : FitsNum (Int.ofNat lo) := fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) hlt51
  have hfHi : FitsNum (Int.ofNat hi) := fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) hlt34
  have hfHi7 : FitsNum (Int.ofNat hi * 7) := by
    have h1 : hi * 7 < 256 ^ 35 := by
      have : 7 * (128 * 256 ^ 33) < 256 ^ 35 := by decide
      omega
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) (by simpa [Int.natAbs_mul] using h1)
  have hfFold : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfoldEq]; exact packedBound_fitsNum (M := 128 * 256 ^ 16) (Nat.le_refl _) ⟨r0, r1, r2, by omega, by omega, by omega, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  have h11 : RunsTo 11
      { ops := fnOps_28, ip := 0, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) ::
                 encodeScriptNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := fnOps_28, ip := 11, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) = 11)
    apply rt_mul hcfg hact (by decide) rfl hfa hfb (by rw [hprodEq]; exact hfProd); rw [hprodEq]
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_85]
    apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hfProd hpad85
    apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
    apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
    apply rt_bin2num hcfg hact (by decide) rfl
      (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide)
      (by rw [hdecHi]; exact hfHi); rw [hdecHi]
    apply rt_smallInt 7 hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hfHi (fitsNum_small 7 (by decide)) hfHi7
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl
      (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide)
      (by rw [hdecLo]; exact hfLo); rw [hdecLo]
    apply rt_add hcfg hact (by decide) rfl hfHi7 hfLo (by rw [Int.add_comm]; exact hfFold)
    rw [Int.add_comm (Int.ofNat hi * 7), hfoldEq]
    exact runsTo_refl _
  have h23 := run_canon17_block fnOps_28 11 (by decide)
    (fun j hj => by
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
                j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨
                j = 20 ∨ j = 21 ∨ j = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { ops := fnOps_28, ip := 11, codeSep := cs,
      stack := encodeScriptNum (Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))) :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    r0 r1 r2 rest (by omega) (by omega) (by omega) rfl hcfg hact rfl rfl rfl
  dsimp only at h23; rw [hc0, hc1, hc2] at h23
  rw [show fnOps_28.size = 34 by decide]
  exact rt_cast_cost (rfl : 11 + 23 = 34) (runsTo_trans h11 h23)

/-- Universal `MULE_UNRED_PK` (`fn49`, cost `11`) for ANY `ma * mb ≤ 8`. -/
theorem cert_m2v2_fn49_MULE_UNRED_PK_gen :
    FnSpec m2v2FnOps_49 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 11 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (ma mb : Nat) (wa wb : Int) (rest : List ByteArray),
        ma * mb ≤ 8 ∧ ma ≤ 8 ∧ mb ≤ 8 ∧
        PackedBound (ma * PNat) wa ∧ PackedBound (mb * PNat) wb ∧
        sin = encodeScriptNum wb :: encodeScriptNum wa :: rest ∧
        sout = encodeScriptNum (m2v2MulUnredPk wa wb) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, ma, mb, wa, wb, rest, hmab, hma, hmb, hwa, hwb, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hwa with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
  rcases hwb with ⟨b0, b1, b2, hb0, hb1, hb2, rfl⟩
  have h8P : 8 * PNat < 256 ^ 17 := by unfold PNat; decide
  have h8Ple : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hmaP : ma * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hma
  have hmbP : mb * PNat ≤ 8 * PNat := Nat.mul_le_mul_right PNat hmb
  have ⟨la0, la1, la2⟩ := m2v2_extract_limbs (x0 := a0) (x1 := a1) (x2 := a2) (by omega) (by omega)
  have ⟨lb0, lb1, lb2⟩ := m2v2_extract_limbs (x0 := b0) (x1 := b1) (x2 := b2) (by omega) (by omega)
  have hmulEq : m2v2MulUnredPk (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)))
      (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) = Int.ofNat (m2v2MuleUnredNat a0 a1 a2 b0 b1 b2) := by
    unfold m2v2MulUnredPk; dsimp only; rw [la0, la1, la2, lb0, lb1, lb2]
  rw [hmulEq]
  have ⟨hlo, hhi, hr0, hr1, hr2, hprodEq, hfoldEq, _, _, _⟩ :=
    m2v2_mule_gen_alg ma mb a0 a1 a2 b0 b1 b2 hmab ha0 ha1 ha2 hb0 hb1 hb2
  let lo := a0 * b0 + 256 ^ 17 * (a0 * b1 + a1 * b0 + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))
  let hi := a1 * b2 + a2 * b1 + 256 ^ 17 * (a2 * b2)
  let r0 := a0 * b0 + 7 * (a1 * b2 + a2 * b1)
  let r1 := a0 * b1 + a1 * b0 + 7 * (a2 * b2)
  let r2 := a0 * b2 + a1 * b1 + a2 * b0
  have h120lt : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
  have h15le : 15 * (ma * mb) * PNat ^ 2 ≤ 120 * PNat ^ 2 := Nat.mul_le_mul_right (PNat ^ 2) (by omega)
  have hfa : FitsNum (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) :=
    packedBound_fitsNum (M := 8 * PNat) h8Ple ⟨a0, a1, a2, by omega, by omega, by omega, rfl⟩
  have hfb : FitsNum (Int.ofNat (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) :=
    packedBound_fitsNum (M := 8 * PNat) h8Ple ⟨b0, b1, b2, by omega, by omega, by omega, rfl⟩
  have hlt51 : lo < 256 ^ 51 := by
    have : 128 * 256 ^ 50 < 256 ^ 51 := by decide
    omega
  have hlt34 : hi < 256 ^ 34 := by
    have : 128 * 256 ^ 33 < 256 ^ 34 := by decide
    omega
  have hfProd : FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) := by
    have hle : hi + 1 ≤ 256 ^ 34 := by omega
    have hm := Nat.mul_le_mul_left (256 ^ 51) hle
    rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add] at hm
    exact fitsNum_of_natAbs_lt (Int.ofNat (lo + 256 ^ 51 * hi)) 85 (by decide) (by change lo + 256 ^ 51 * hi < 256 ^ 85; omega)
  have hfLo : FitsNum (Int.ofNat lo) := fitsNum_of_natAbs_lt (Int.ofNat lo) 51 (by decide) hlt51
  have hfHi : FitsNum (Int.ofNat hi) := fitsNum_of_natAbs_lt (Int.ofNat hi) 34 (by decide) hlt34
  have hfHi7 : FitsNum (Int.ofNat hi * 7) := by
    have h1 : hi * 7 < 256 ^ 35 := by
      have : 7 * (128 * 256 ^ 33) < 256 ^ 35 := by decide
      omega
    exact fitsNum_of_natAbs_lt (Int.ofNat hi * 7) 35 (by decide) (by simpa [Int.natAbs_mul] using h1)
  have hfFold : FitsNum (Int.ofNat lo + Int.ofNat hi * 7) := by
    rw [hfoldEq]; exact packedBound_fitsNum (M := 128 * 256 ^ 16) (Nat.le_refl _) ⟨r0, r1, r2, by omega, by omega, by omega, rfl⟩
  have ⟨hpad85, hsz85, hexLo, hexHi, hdecLo, hdecHi⟩ := split85_at_51 lo hi hlo hhi
  rw [show m2v2FnOps_49.size = 11 by decide]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))) = 11)
  apply rt_mul hcfg hact (by decide) rfl hfa hfb (by rw [hprodEq]; exact hfProd); rw [hprodEq]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_85]
  apply rt_num2bin hcfg hact (by decide) rfl (fitsNum_small 85 (by decide)) (by decide) hfProd hpad85
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by rw [hsz85]; decide); rw [hsz85, hexLo, hexHi]
  apply rt_bin2num hcfg hact (by decide) rfl
    (by rw [show (ByteArray.mk (encodeNatFixed 34 hi).toArray).data.size = 34 by simp [encodeNatFixed_length]]; decide)
    (by rw [hdecHi]; exact hfHi); rw [hdecHi]
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_mul hcfg hact (by decide) rfl hfHi (fitsNum_small 7 (by decide)) hfHi7
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl
    (by rw [show (ByteArray.mk (encodeNatFixed 51 lo).toArray).data.size = 51 by simp [encodeNatFixed_length]]; decide)
    (by rw [hdecLo]; exact hfLo); rw [hdecLo]
  apply rt_add hcfg hact (by decide) rfl hfHi7 hfLo (by rw [Int.add_comm]; exact hfFold)
  rw [Int.add_comm (Int.ofNat hi * 7), hfoldEq]
  exact runsTo_refl _

/-- `PackedBound`-wrapped `CANON17` (`fn47`, cost `23`). -/
theorem cert_m2v2_fn47_CANON17_pb :
    FnSpec m2v2FnOps_47 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 23 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (w : Int) (rest : List ByteArray),
        PackedBound (128 * 256 ^ 16) w ∧
        sin = encodeScriptNum w :: rest ∧
        sout = encodeScriptNum (pack17 (unpack17 w)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, hcost, halt, hfn, w, rest, hw, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hw with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have h128 : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rw [unpack17_of_packed (by omega) (by omega) (by omega)]
  exact cert_m2v2_fn47_CANON17 tx idx cfg fnOut _ altOut 23 _ altOut fnOut
    ⟨hcfg, rfl, rfl, rfl, x0, x1, x2, rest, hx0, hx1, hx2, rfl, rfl⟩ cs ctrl hact

theorem m2v2_pb_P_PACKED : PackedBound (2 * PNat) P_PACKED :=
  ⟨PNat, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide,
   by unfold P_PACKED PNat B136 B272; decide⟩

theorem m2v2_pb_P_PACKED_add1 : PackedBound (2 * PNat) (P_PACKED + 1) := by
  have hPP : P_PACKED + 1 = Int.ofNat ((PNat + 1) + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat B136 B272; decide
  exact ⟨PNat + 1, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, hPP⟩

theorem m2v2_pb_one : PackedBound PNat 1 :=
  ⟨1, 0, 0, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, rfl⟩

theorem m2v2_pb_zero : PackedBound PNat 0 :=
  ⟨0, 0, 0, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, rfl⟩

theorem m2v2_pb_lshift {M s : Nat} {v : Int} (hv : PackedBound M v) :
    PackedBound (M * 2 ^ s) (v * Int.ofNat (2 ^ s)) := by
  rcases hv with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have hp : 0 < 2 ^ s := Nat.pow_pos (by decide)
  refine ⟨x0 * 2 ^ s, x1 * 2 ^ s, x2 * 2 ^ s,
    Nat.mul_lt_mul_of_pos_right hx0 hp, Nat.mul_lt_mul_of_pos_right hx1 hp, Nat.mul_lt_mul_of_pos_right hx2 hp, ?_⟩
  have hnat : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * 2 ^ s =
      x0 * 2 ^ s + 256 ^ 17 * (x1 * 2 ^ s + 256 ^ 17 * (x2 * 2 ^ s)) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using congrArg Int.ofNat hnat

theorem m2v2_unpack17_lshift {M s : Nat} {v : Int} (hv : PackedBound M v) (hM : M * 2 ^ s ≤ 256 ^ 17) :
    unpack17 (v * Int.ofNat (2 ^ s)) = EF3.scale (unpack17 v) (Int.ofNat (2 ^ s)) := by
  rcases hv with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  have hp : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
  have hMlt : M ≤ M * 2 ^ s := Nat.le_mul_of_pos_right M hp
  have hnat : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * Int.ofNat (2 ^ s) =
      Int.ofNat (x0 * 2 ^ s + 256 ^ 17 * (x1 * 2 ^ s + 256 ^ 17 * (x2 * 2 ^ s))) := by
    have : (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) * 2 ^ s =
        x0 * 2 ^ s + 256 ^ 17 * (x1 * 2 ^ s + 256 ^ 17 * (x2 * 2 ^ s)) := by simp only [Nat.add_mul, Nat.mul_assoc]
    simpa only [Int.ofNat_eq_natCast, Int.natCast_mul] using congrArg Int.ofNat this
  rw [hnat,
      unpack17_of_packed (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx0 hp) hM)
                         (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx1 hp) hM)
                         (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx2 hp) hM),
      unpack17_of_packed (by omega) (by omega) (by omega)]
  unfold EF3.scale fMul; simp only [EF3.mk.injEq, Int.ofNat_eq_natCast, Int.natCast_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Int.mul_emod, Int.emod_emod]

theorem m2v2_pb_oneMinus_unred (e : EF3) (he : e.canonical) :
    PackedBound (2 * PNat) (P_PACKED + 1 - pack17 e) ∧
    unpack17 (P_PACKED + 1 - pack17 e) = EF3.oneMinus e := by
  have h1 : P_PACKED + 1 - pack17 e = 1 + P_PACKED - pack17 e := by omega
  have hpb1 := m2v2_pb_one
  rcases pack17_packedBound e he with ⟨p0, p1, p2, hp0, hp1, hp2, hP⟩
  have hPP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat B136 B272; decide
  have hhp : P = Int.ofNat PNat := rfl
  have hP' : Int.ofNat p0 = e.c0 ∧ Int.ofNat p1 = e.c1 ∧ Int.ofNat p2 = e.c2 := by
    have hu := sc_unpack17_pack17 he
    rw [hP, unpack17_of_packed (Nat.lt_trans hp0 (by unfold PNat; decide))
      (Nat.lt_trans hp1 (by unfold PNat; decide)) (Nat.lt_trans hp2 (by unfold PNat; decide))] at hu
    have e0 : Int.ofNat p0 % P = Int.ofNat p0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp0)
    have e1 : Int.ofNat p1 % P = Int.ofNat p1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp1)
    have e2 : Int.ofNat p2 % P = Int.ofNat p2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp2)
    rw [e0, e1, e2] at hu; exact ⟨congrArg EF3.c0 hu, congrArg EF3.c1 hu, congrArg EF3.c2 hu⟩
  let r0 := PNat + 1 - p0; let r1 := PNat - p1; let r2 := PNat - p2
  have hW : P_PACKED + 1 - pack17 e = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    rw [hP, hPP]
    have hnat : (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) + 1 =
        (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) + (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) := by
      simp only [Nat.mul_add]
      have h0 : PNat + 1 = r0 + p0 := by dsimp [r0]; omega
      have h1 : PNat = r1 + p1 := by dsimp [r1]; omega
      have h2 : PNat = r2 + p2 := by dsimp [r2]; omega
      have c1 : 256 ^ 17 * PNat = 256 ^ 17 * r1 + 256 ^ 17 * p1 := by rw [← Nat.mul_add, ← h1]
      have c2 : 256 ^ 17 * (256 ^ 17 * PNat) = 256 ^ 17 * (256 ^ 17 * r2) + 256 ^ 17 * (256 ^ 17 * p2) := by
        rw [← Nat.mul_add, ← Nat.mul_add, ← h2]
      omega
    have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi
    change Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) + 1 -
           Int.ofNat (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) =
           Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2))
    simp only [Int.ofNat_eq_natCast]; omega
  have h2P : 2 * PNat < 256 ^ 17 := by unfold PNat; decide
  have hPN2 : 2 ≤ PNat := by unfold PNat; decide
  refine ⟨⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, hW⟩, ?_⟩
  rw [hW, unpack17_of_packed (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega)]
  unfold EF3.oneMinus EF3.sub EF3.one fSub; simp only [EF3.mk.injEq]
  have hCast0 : Int.ofNat r0 = 1 - e.c0 + P := by
    dsimp [r0]; rw [← hP'.1, hhp, Int.ofNat_sub (by omega)]
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
  have hCast1 : Int.ofNat r1 = 0 - e.c1 + P := by
    have : p1 ≤ PNat := by omega
    dsimp [r1]; rw [← hP'.2.1, hhp]; simp only [Int.ofNat_eq_natCast]; omega
  have hCast2 : Int.ofNat r2 = 0 - e.c2 + P := by
    have : p2 ≤ PNat := by omega
    dsimp [r2]; rw [← hP'.2.2, hhp]; simp only [Int.ofNat_eq_natCast]; omega
  rw [hCast0, hCast1, hCast2]; exact ⟨rfl, rfl, rfl⟩

theorem m2v2_pb_neg_unred (e : EF3) (he : e.canonical) :
    PackedBound (2 * PNat) (P_PACKED - pack17 e) ∧
    unpack17 (P_PACKED - pack17 e) = EF3.sub EF3.zero e := by
  rcases pack17_packedBound e he with ⟨p0, p1, p2, hp0, hp1, hp2, hP⟩
  have hPP : P_PACKED = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) := by
    unfold P_PACKED PNat B136 B272; decide
  have hhp : P = Int.ofNat PNat := rfl
  have hP' : Int.ofNat p0 = e.c0 ∧ Int.ofNat p1 = e.c1 ∧ Int.ofNat p2 = e.c2 := by
    have hu := sc_unpack17_pack17 he
    rw [hP, unpack17_of_packed (Nat.lt_trans hp0 (by unfold PNat; decide))
      (Nat.lt_trans hp1 (by unfold PNat; decide)) (Nat.lt_trans hp2 (by unfold PNat; decide))] at hu
    have e0 : Int.ofNat p0 % P = Int.ofNat p0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp0)
    have e1 : Int.ofNat p1 % P = Int.ofNat p1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp1)
    have e2 : Int.ofNat p2 % P = Int.ofNat p2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr hp2)
    rw [e0, e1, e2] at hu; exact ⟨congrArg EF3.c0 hu, congrArg EF3.c1 hu, congrArg EF3.c2 hu⟩
  let r0 := PNat - p0; let r1 := PNat - p1; let r2 := PNat - p2
  have hW : P_PACKED - pack17 e = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    rw [hP, hPP]
    have hnat : (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat)) =
        (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) + (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) := by
      simp only [Nat.mul_add]
      have h0 : PNat = r0 + p0 := by dsimp [r0]; omega
      have h1 : PNat = r1 + p1 := by dsimp [r1]; omega
      have h2 : PNat = r2 + p2 := by dsimp [r2]; omega
      have c1 : 256 ^ 17 * PNat = 256 ^ 17 * r1 + 256 ^ 17 * p1 := by rw [← Nat.mul_add, ← h1]
      have c2 : 256 ^ 17 * (256 ^ 17 * PNat) = 256 ^ 17 * (256 ^ 17 * r2) + 256 ^ 17 * (256 ^ 17 * p2) := by
        rw [← Nat.mul_add, ← Nat.mul_add, ← h2]
      omega
    have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi
    simp only [Int.ofNat_eq_natCast]; omega
  have h2P : 2 * PNat < 256 ^ 17 := by unfold PNat; decide
  refine ⟨⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, hW⟩, ?_⟩
  rw [hW, unpack17_of_packed (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega)]
  unfold EF3.sub EF3.zero fSub; simp only [EF3.mk.injEq]
  have hCast0 : Int.ofNat r0 = 0 - e.c0 + P := by dsimp [r0]; rw [← hP'.1, hhp]; simp only [Int.ofNat_eq_natCast]; omega
  have hCast1 : Int.ofNat r1 = 0 - e.c1 + P := by dsimp [r1]; rw [← hP'.2.1, hhp]; simp only [Int.ofNat_eq_natCast]; omega
  have hCast2 : Int.ofNat r2 = 0 - e.c2 + P := by dsimp [r2]; rw [← hP'.2.2, hhp]; simp only [Int.ofNat_eq_natCast]; omega
  rw [hCast0, hCast1, hCast2]; exact ⟨rfl, rfl, rfl⟩

theorem m2v2_pb_sub_add_P_add1 (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (3 * PNat) (pack17 a - pack17 b + P_PACKED + 1) ∧
    unpack17 (pack17 a - pack17 b + P_PACKED + 1) = EF3.add (EF3.oneMinus b) a := by
  have ⟨hpb, hu⟩ := m2v2_pb_oneMinus_unred b hb
  have hadd := sc_packedBound_add (pack17_packedBound a ha) hpb
  have heq : pack17 a - pack17 b + P_PACKED + 1 = pack17 a + (P_PACKED + 1 - pack17 b) := by omega
  have h3P : PNat + 2 * PNat = 3 * PNat := by omega
  have h3lt : 3 * PNat ≤ 256 ^ 17 := by unfold PNat; decide
  rw [heq]
  refine ⟨h3P ▸ hadd, ?_⟩
  rw [m2v2_unpack17_add (pack17_packedBound a ha) hpb (by omega), sc_unpack17_pack17 ha, hu]
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm]

theorem m2v2_ef3_add_oneMinus_mul (z g : EF3) :
    EF3.add (EF3.oneMinus z) (EF3.mul z g) = EF3.add (EF3.oneMinus z) (EF3.mul g z) :=
  congrArg (EF3.add (EF3.oneMinus z)) (m2v2_ef3_mul_comm z g)

/-! ## Section 1: All 18 Remaining Straight-Line `blob1` Macros -/

private theorem m2v2_lk_n {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn)
    (n : Nat) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (body : ByteArray)
    (hlk : fnLookup whirM2V2_fnTable (ByteArray.mk #[UInt8.ofNat n]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [m2v2_enc_small n hn1 hn16]; exact m2v2FnLookup_of_hasTable htbl hlk

/-- **Certified `m2v2FnOps_5` (`id = 0x99`, `ONE_MINUS_PK`, 7 ops, cost `31`):**
    Computes `pack17 (EF3.oneMinus e)` from canonical `pack17 e`. -/
theorem cert_m2v2_fn5_ONE_MINUS_PK :
    FnSpec m2v2FnOps_5 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 31 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (e : EF3) (rest : List ByteArray),
        e.canonical ∧
        sin = encodeScriptNum (pack17 e) :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.oneMinus e)) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, e, rest, he, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk2 := m2v2_lk_n htbl 2 (by decide) (by decide) m2v2FnBody_48 m2v2FnLookup_48
  have ⟨hpb, hu⟩ := m2v2_pb_oneMinus_unred e he
  have h2le : 2 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfPP : FitsNum P_PACKED := packedBound_fitsNum h2le m2v2_pb_P_PACKED
  have hfPP1 : FitsNum (P_PACKED + 1) := packedBound_fitsNum h2le m2v2_pb_P_PACKED_add1
  have hfe : FitsNum (pack17 e) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound e he)
  have hfRes : FitsNum (P_PACKED + 1 - pack17 e) := packedBound_fitsNum h2le hpb
  rw [show m2v2FnOps_5.size = 7 by decide]
  apply rt_cast_cost (rfl : 1+((1+1)+(1+(1+(1+(1+((1+23)+0)))))) = 31)
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_1add hcfg hact (by decide) rfl hfPP hfPP1
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfPP1 hfe hfRes
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, P_PACKED + 1 - pack17 e, rest, packedBound_mono h2le hpb, rfl, rfl⟩
  rw [hu]; exact runsTo_refl _

/-- **Certified `m2v2FnOps_4` (`id = 0x98`, `WITPART_STEP`, 20 ops, cost `111`):**
    Slices `z = buf[off..off+24)` via `fn54` (`SLICE24_PK17`), computes `acc' = acc * (1 - z + z * g)`
    (matching one factor of `m2v2EvalWitPartV2Spec`), and leaves `(g, acc')` on top. -/
theorem cert_m2v2_fn4_WITPART_STEP :
    FnSpec m2v2FnOps_4 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 111 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf : ByteArray) (off : Nat) (g acc : EF3) (rest : List ByteArray),
        off + 24 ≤ buf.size ∧ buf.size ≤ 10000 ∧ FitsNum (Int.ofNat off) ∧
        (decodeEF3_24 (buf.extract off (off + 24))).canonical ∧ g.canonical ∧ acc.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: buf :: encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 acc) :: rest ∧
        let z := decodeEF3_24 (buf.extract off (off + 24))
        sout = encodeScriptNum (pack17 g) ::
               encodeScriptNum (pack17 (EF3.mul acc (EF3.add (EF3.oneMinus z) (EF3.mul g z)))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, buf, off, g, acc, rest, hoff, hmax, hfoff, hzC, hgC, haccC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk2 := m2v2_lk_n htbl 2 (by decide) (by decide) m2v2FnBody_48 m2v2FnLookup_48
  have hlk8 := m2v2_lk_n htbl 8 (by decide) (by decide) m2v2FnBody_54 m2v2FnLookup_54
  let z := decodeEF3_24 (buf.extract off (off + 24))
  let gz := EF3.mul g z
  have hgzC : gz.canonical := sc_ef3_mul_canon g z
  have h3le : 3 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have ⟨hpb, hu⟩ := m2v2_pb_sub_add_P_add1 gz z hgzC hzC
  have hfGz : FitsNum (pack17 gz) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound gz hgzC)
  have hfZ : FitsNum (pack17 z) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound z hzC)
  have hfSub : FitsNum (pack17 gz - pack17 z) := by
    have hlt : ∀ e : EF3, e.canonical → 0 ≤ pack17 e ∧ pack17 e < 256 ^ 51 := fun e he => by
      rcases pack17_packedBound e he with ⟨x0, x1, x2, hx0, hx1, hx2, hx⟩
      have hP : PNat < 256 ^ 17 := by unfold PNat; decide
      have hpow : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by decide
      have h1 : x1 + 256 ^ 17 * x2 < 256 ^ 17 * 256 ^ 17 := by
        have hm := Nat.mul_le_mul_left (256 ^ 17) (by omega : x2 + 1 ≤ 256 ^ 17)
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      have h2 : x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 51 := by
        have hm := Nat.mul_le_mul_left (256 ^ 17) (by omega : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * 256 ^ 17)
        rw [Nat.mul_add, Nat.mul_one, ← hpow] at hm; omega
      rw [hx]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr h2⟩
    have hg1 := hlt gz hgzC; have hz1 := hlt z hzC
    exact fitsNum_of_natAbs_lt _ 51 (by decide) (by omega)
  have hfPP : FitsNum P_PACKED := packedBound_fitsNum (M := 2 * PNat) (by unfold PNat; decide) m2v2_pb_P_PACKED
  have hfSubP : FitsNum (pack17 gz - pack17 z + P_PACKED) := by
    have hpbSubP : PackedBound (3 * PNat) (pack17 gz - pack17 z + P_PACKED) := by
      have ⟨hneg, _⟩ := m2v2_pb_neg_unred z hzC
      have heq : pack17 gz - pack17 z + P_PACKED = pack17 gz + (P_PACKED - pack17 z) := by omega
      rw [heq]; exact (show PNat + 2 * PNat = 3 * PNat by omega) ▸ sc_packedBound_add (pack17_packedBound gz hgzC) hneg
    exact packedBound_fitsNum h3le hpbSubP
  have hfTerm : FitsNum (pack17 gz - pack17 z + P_PACKED + 1) := packedBound_fitsNum h3le hpb
  rw [show m2v2FnOps_4.size = 20 by decide]
  apply rt_cast_cost (rfl : 1+((1+22)+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+((1+1)+(1+(1+(1+(1+((1+34)+(1+0))))))))))))))))))) = 111)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, buf, off, _, hoff, hfoff, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, z, g, _, hzC, hgC, rfl, rfl⟩
  rw [show EF3.mul z g = gz from m2v2_ef3_mul_comm z g]
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfGz hfZ hfSub
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfSub hfPP hfSubP
  apply rt_1add hcfg hact (by decide) rfl hfSubP hfTerm
  apply rt_rot hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_gen hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, 3, 1, pack17 gz - pack17 z + P_PACKED + 1, pack17 acc, _, by decide, by decide, by decide,
     hpb, (Nat.one_mul PNat).symm ▸ pack17_packedBound acc haccC, rfl, rfl⟩
  rw [hu, sc_unpack17_pack17 haccC, m2v2_ef3_mul_comm _ acc]
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_36` (`id = 0xb8`, `WITPART_STEP_SQ`, 7 ops, cost `152`):**
    Runs `fn4` (`WITPART_STEP`), squares `g ↦ g * g`, and duplicates `keep` back onto the top. -/
theorem cert_m2v2_fn36_WITPART_STEP_SQ :
    FnSpec m2v2FnOps_36 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 152 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf keep : ByteArray) (off : Nat) (g acc : EF3) (rest : List ByteArray),
        off + 24 ≤ buf.size ∧ buf.size ≤ 10000 ∧ FitsNum (Int.ofNat off) ∧
        (decodeEF3_24 (buf.extract off (off + 24))).canonical ∧ g.canonical ∧ acc.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: buf :: encodeScriptNum (pack17 g) :: encodeScriptNum (pack17 acc) :: keep :: rest ∧
        let z := decodeEF3_24 (buf.extract off (off + 24))
        sout = keep :: encodeScriptNum (pack17 (EF3.mul g g)) ::
               encodeScriptNum (pack17 (EF3.mul acc (EF3.add (EF3.oneMinus z) (EF3.mul g z)))) :: keep :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, buf, keep, off, g, acc, rest, hoff, hmax, hfoff, hzC, hgC, haccC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk4 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_4
  rw [show m2v2FnOps_36.size = 7 by decide]
  apply rt_cast_cost (rfl : 1+((1+111)+(1+(1+((1+34)+(1+(1+0)))))) = 152)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn4_WITPART_STEP hact (by decide) rfl hlk4 decode_m2v2FnBody_4
    ⟨hcfg, htbl, rfl, rfl, rfl, buf, off, g, acc, keep :: rest, hoff, hmax, hfoff, hzC, hgC, haccC, rfl, rfl⟩
  apply rt_dup hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, g, g, _, hgC, hgC, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_34` (`id = 0xb6`, `EQ0_STEP`, 10 ops, cost `97`):**
    Slices `z = buf[off..off+24)` via `fn54`, computes `pack17 (acc * (1 - z))`, and picks `keep` (`5 PICK`). -/
theorem cert_m2v2_fn34_EQ0_STEP :
    FnSpec m2v2FnOps_34 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 97 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (buf : ByteArray) (off : Nat) (acc : EF3) (s3 s4 s5 s6 keep : ByteArray) (rest : List ByteArray),
        off + 24 ≤ buf.size ∧ FitsNum (Int.ofNat off) ∧
        (decodeEF3_24 (buf.extract off (off + 24))).canonical ∧ acc.canonical ∧
        sin = encodeScriptNum (Int.ofNat off) :: buf :: encodeScriptNum (pack17 acc) :: s3 :: s4 :: s5 :: s6 :: keep :: rest ∧
        let z := decodeEF3_24 (buf.extract off (off + 24))
        sout = keep :: encodeScriptNum (pack17 (EF3.mul acc (EF3.oneMinus z))) :: s3 :: s4 :: s5 :: s6 :: keep :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, buf, off, acc, s3, s4, s5, s6, keep, rest, hoff, hfoff, hzC, haccC, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_5
  have hlk8 := m2v2_lk_n htbl 8 (by decide) (by decide) m2v2FnBody_54 m2v2FnLookup_54
  let z := decodeEF3_24 (buf.extract off (off + 24))
  have homC : (EF3.oneMinus z).canonical := by
    unfold EF3.oneMinus EF3.sub EF3.one fSub EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  rw [show m2v2FnOps_34.size = 10 by decide]
  apply rt_cast_cost (rfl : 1+((1+22)+(1+(1+(1+((1+31)+(1+((1+34)+(1+(1+0))))))))) = 97)
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by decide) rfl hlk8 decode_m2v2FnBody_54
    ⟨hcfg, rfl, rfl, rfl, buf, off, _, hoff, hfoff, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by decide) rfl hlk5 decode_m2v2FnBody_5
    ⟨hcfg, htbl, rfl, rfl, rfl, z, _, hzC, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, acc, EF3.oneMinus z, _, haccC, homC, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_9` (`id = 0x9d`, `LOAD_SHARED_960_PK`, 8 ops, cost `43`):**
    Picks `shared` at index `d - k`, extracts `shared[960..984)`, unpacks to `pack17`, and pushes `DEPTH`. -/
theorem cert_m2v2_fn9_LOAD_SHARED_960_PK :
    FnSpec m2v2FnOps_9 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 43 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (d k : Nat) (shared : ByteArray) (rest : List ByteArray),
        k ≤ d ∧ d < 10000 ∧ rest.length < 10000 ∧
        rest[d - k]? = some shared ∧ 984 ≤ shared.size ∧
        (decodeEF3_24 (shared.extract 960 984)).canonical ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (Int.ofNat d) :: rest ∧
        sout = encodeScriptNum (Int.ofNat (rest.length + 1)) ::
               encodeScriptNum (pack17 (decodeEF3_24 (shared.extract 960 984))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, d, k, shared, rest, hkd, hd, hrl, hget, hsz, hcan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk33 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_33
  have hlk50 := m2v2_lk_n htbl 4 (by decide) (by decide) m2v2FnBody_50 m2v2FnLookup_50
  have h960 : ByteArray.mk #[0xc0, 0x03] = encodeScriptNum (Int.ofNat 960) :=
    (encodeScriptNum_of_pos_bytes 960 [0xc0, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hsub : Int.ofNat d - Int.ofNat k = Int.ofNat (d - k) := by simp only [Int.ofNat_eq_natCast]; omega
  have h24sz : (shared.extract 960 984).size = 24 := by rw [ba_size_extract shared 960 984 (by decide)]; omega
  rw [show m2v2FnOps_9.size = 8 by decide]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+5)+(1+((1+30)+(1+0))))))) = 43)
  apply rt_sub hcfg hact (by decide) rfl (fitsNum_small d (by omega)) (fitsNum_small k (by omega))
    (by rw [hsub]; exact fitsNum_small (d - k) (by omega))
  rw [hsub]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small (d - k) (by omega)) hget
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide)
  rw [h960]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by decide) rfl hlk33 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 960, shared, rest, fitsNum_small 960 (by decide), hsz, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk50 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, shared.extract 960 984, rest, h24sz, hcan, rfl, rfl⟩
  apply rt_depth hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_31` (`id = 0xb3`, `LOAD_T0_PAIR_PK`, 29 ops, cost `89`):**
    Drops top and alt top, picks `shared` at `DEPTH - 2`, extracts `shared[144..288)`,
    unpacks the first two 24-byte `EF3`s as `pack17`, and leaves `shared[192..288)` (`96 B`) on top. -/
theorem cert_m2v2_fn31_LOAD_T0_PAIR_PK :
    FnSpec m2v2FnOps_31 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 89 ∧ fnOut = fn ∧
      ∃ (d0 a0 shared : ByteArray) (rest altRest : List ByteArray),
        2 ≤ rest.length ∧ rest.length < 10000 ∧
        rest[rest.length - 2]? = some shared ∧ 288 ≤ shared.size ∧
        (decodeEF3_24 (shared.extract 144 168)).canonical ∧
        (decodeEF3_24 (shared.extract 168 192)).canonical ∧
        sin = d0 :: rest ∧ alt = a0 :: altRest ∧ altOut = altRest ∧
        sout = shared.extract 192 288 ::
               encodeScriptNum (pack17 (decodeEF3_24 (shared.extract 168 192))) ::
               encodeScriptNum (pack17 (decodeEF3_24 (shared.extract 144 168))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, d0, a0, shared, rest, altRest, hrl2, hrlMax, hget, hsz, hc0, hc1, hsin, halt, haltOut, hsout⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst halt; subst haltOut; subst hsout
  have hlk61 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_61
  have hlk12 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_12
  have h144 : ByteArray.mk #[0x90, 0x00] = encodeScriptNum (Int.ofNat 144) :=
    (encodeScriptNum_of_pos_bytes 144 [0x90] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hsub2 : Int.ofNat rest.length - Int.ofNat 2 = Int.ofNat (rest.length - 2) := by
    simp only [Int.ofNat_eq_natCast]; omega
  let s144 := shared.extract 144 288
  have h144RemSz : (shared.extract 144 shared.size).size = shared.size - 144 := by
    rw [ba_size_extract shared 144 shared.size (by omega)]; omega
  have hs144Eq : (shared.extract 144 shared.size).extract 0 144 = s144 := by
    dsimp [s144]
    have := ba_extract_extract shared 144 shared.size 0 144 (by omega) (by omega)
    simpa using this
  have hs144Sz : s144.size = 144 := by dsimp [s144]; rw [ba_size_extract shared 144 288 (by decide)]; omega
  have he0 : s144.extract 0 24 = shared.extract 144 168 := by
    dsimp [s144]; have := ba_extract_extract shared 144 288 0 24 (by decide) (by omega); simpa using this
  have he0Sz : (shared.extract 144 168).size = 24 := by rw [ba_size_extract shared 144 168 (by decide)]; omega
  have hrem1 : s144.extract 24 s144.size = shared.extract 168 288 := by
    rw [hs144Sz]; dsimp [s144]
    have := ba_extract_extract shared 144 288 24 120 (by decide) (by omega); simpa using this
  have hrem1Sz : (shared.extract 168 288).size = 120 := by rw [ba_size_extract shared 168 288 (by decide)]; omega
  have he1 : (shared.extract 168 288).extract 0 24 = shared.extract 168 192 := by
    have := ba_extract_extract shared 168 288 0 24 (by decide) (by omega); simpa using this
  have he1Sz : (shared.extract 168 192).size = 24 := by rw [ba_size_extract shared 168 192 (by decide)]; omega
  have hrem2 : (shared.extract 168 288).extract 24 (shared.extract 168 288).size = shared.extract 192 288 := by
    rw [hrem1Sz]; have := ba_extract_extract shared 168 288 24 96 (by decide) (by omega); simpa using this
  rw [show m2v2FnOps_31.size = 29 by decide]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+24)+(1+((1+6)+(1+(1+(1+(1+(1+((1+24)+(1+((1+6)+(1+0)))))))))))))))))))))))))))) = 89)
  apply rt_drop hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_depth hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl (fitsNum_small rest.length (by omega)) (fitsNum_small 2 (by decide))
    (by rw [hsub2]; exact fitsNum_small (rest.length - 2) (by omega))
  rw [hsub2]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small (rest.length - 2) (by omega)) hget
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [h144]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 144 (by decide)) (by omega)
  apply rt_nip hact (by decide) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [h144]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 144 (by decide)) (by rw [h144RemSz]; omega)
  apply rt_drop hact (by decide) rfl
  rw [hs144Eq]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [hs144Sz]; decide)
  rw [he0, hrem1]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (by decide) rfl hlk61 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, shared.extract 144 168, _, he0Sz, hc0, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn12_PACK17_3 hact (by decide) rfl hlk12 decode_m2v2FnBody_12
    ⟨hcfg, rfl, rfl, rfl, decodeEF3_24 (shared.extract 144 168), _, hc0, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [hrem1Sz]; decide)
  rw [he1, hrem2]
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn61_UNP_EF hact (by decide) rfl hlk61 decode_m2v2FnBody_61
    ⟨hcfg, rfl, rfl, rfl, shared.extract 168 192, _, he1Sz, hc1, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn12_PACK17_3 hact (by decide) rfl hlk12 decode_m2v2FnBody_12
    ⟨hcfg, rfl, rfl, rfl, decodeEF3_24 (shared.extract 168 192), _, hc1, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_16` (`id = 0xa4`, `PICK_MULE_CANON_ROLL9`, 8 ops, cost `65`):**
    Picks packed `p` at index `k`, multiplies `b * p` via `MULE_PK`, canonicalizes `d` via `CANON17`,
    and rolls item `s10` to the top. -/
theorem cert_m2v2_fn16_PICK_MULE_CANON_ROLL9 :
    FnSpec m2v2FnOps_16 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 65 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (b p : EF3) (d : Int) (s2 s4 s5 s6 s7 s8 s9 s10 : ByteArray) (rest : List ByteArray),
        k < 1000 ∧ b.canonical ∧ p.canonical ∧ PackedBound (128 * 256 ^ 16) d ∧
        (encodeScriptNum (pack17 b) :: s2 :: encodeScriptNum d :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: rest)[k]? =
          some (encodeScriptNum (pack17 p)) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (pack17 b) :: s2 :: encodeScriptNum d ::
              s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: rest ∧
        sout = s10 :: encodeScriptNum (pack17 (unpack17 d)) :: encodeScriptNum (pack17 (EF3.mul b p)) ::
               s2 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, k, b, p, d, s2, s4, s5, s6, s7, s8, s9, s10, rest, hk, hb, hp, hd, hget, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  rw [show m2v2FnOps_16.size = 8 by decide]
  apply rt_cast_cost (rfl : 1+(1+((1+34)+(1+(1+((1+23)+(1+(1+0))))))) = 65)
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small k (by omega)) hget
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, b, p, _, hb, hp, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, d, _, hd, rfl, rfl⟩
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_22` (`id = 0xaa`, `LSHIFT_CANON_MULEU_PAIR`, 12 ops, cost `80`):**
    Shifts `a` left by `s` bits, canonicalizes and multiplies unreduced by `b` (`fn49`),
    then canonicalizes `d` and multiplies unreduced by `c` (`fn49`). -/
theorem cert_m2v2_fn22_LSHIFT_CANON_MULEU_PAIR :
    FnSpec m2v2FnOps_22 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 80 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s Ma : Nat) (a d : Int) (b c : EF3) (rest : List ByteArray),
        s ≤ 16 ∧ PackedBound Ma a ∧ Ma * 2 ^ s ≤ 128 * 256 ^ 16 ∧
        b.canonical ∧ c.canonical ∧ PackedBound (128 * 256 ^ 16) d ∧
        sin = encodeScriptNum (Int.ofNat s) :: encodeScriptNum a :: encodeScriptNum (pack17 b) ::
              encodeScriptNum (pack17 c) :: encodeScriptNum d :: rest ∧
        let t1 := m2v2MulUnredPk (pack17 b) (pack17 (EF3.scale (unpack17 a) (Int.ofNat (2 ^ s))))
        let t2 := m2v2MulUnredPk (pack17 (unpack17 d)) (pack17 c)
        sout = encodeScriptNum t2 :: encodeScriptNum t1 :: encodeScriptNum (pack17 c) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s, Ma, a, d, b, c, rest, hs, haB, hMa, hbC, hcC, hdB, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk3 := m2v2_lk_n htbl 3 (by decide) (by decide) m2v2FnBody_49 m2v2FnLookup_49
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by decide)
  have hMaLe : Ma ≤ 128 * 256 ^ 16 := Nat.le_trans (Nat.le_mul_of_pos_right Ma hpow) hMa
  have hfa : FitsNum a := packedBound_fitsNum hMaLe haB
  have hshB : PackedBound (Ma * 2 ^ s) (a * Int.ofNat (2 ^ s)) := m2v2_pb_lshift haB
  have hfsh : FitsNum (a * Int.ofNat (2 ^ s)) := packedBound_fitsNum hMa hshB
  have hush : unpack17 (a * Int.ofNat (2 ^ s)) = EF3.scale (unpack17 a) (Int.ofNat (2 ^ s)) :=
    m2v2_unpack17_lshift haB (Nat.le_trans hMa h128lt)
  have hscC : (EF3.scale (unpack17 a) (Int.ofNat (2 ^ s))).canonical := by
    rw [← hush]; exact m2v2_unpack17_canon _
  have hudC : (unpack17 d).canonical := m2v2_unpack17_canon d
  rw [show m2v2FnOps_22.size = 12 by decide]
  apply rt_cast_cost (rfl : 1+(1+((1+23)+(1+((1+11)+(1+(1+((1+23)+(1+(1+(1+((1+11)+0))))))))))) = 80)
  apply rt_lshift hcfg hact (by decide) rfl hfa (fitsNum_small s (by omega)) (by omega) hfsh
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, a * Int.ofNat (2 ^ s), _, packedBound_mono hMa hshB, rfl, rfl⟩
  rw [hush]
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 b, pack17 (EF3.scale (unpack17 a) (Int.ofNat (2 ^ s))), _,
     by decide, by decide, by decide,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound b hbC,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound _ hscC, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, d, _, hdB, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (unpack17 d), pack17 c, _,
     by decide, by decide, by decide,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound _ hudC,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound c hcC, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_32` (`id = 0xb4`, `W0_COMBINE_B4`, 11 ops, cost `114`):**
    Calls `fn22`, rolls `acc` from depth 9, sums `acc + t1 + t2`, canonicalizes to
    `pack17 (acc + b * scale(a, 2^s) + unpack17 d * c)`, and swaps `c` back on top. -/
theorem cert_m2v2_fn32_W0_COMBINE_B4 :
    FnSpec m2v2FnOps_32 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 114 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s Ma : Nat) (a d : Int) (b c acc : EF3) (s5 s6 s7 s8 s9 s10 : ByteArray) (rest : List ByteArray),
        s ≤ 16 ∧ PackedBound Ma a ∧ Ma * 2 ^ s ≤ 128 * 256 ^ 16 ∧
        b.canonical ∧ c.canonical ∧ acc.canonical ∧ PackedBound (128 * 256 ^ 16) d ∧
        sin = encodeScriptNum (Int.ofNat s) :: encodeScriptNum a :: encodeScriptNum (pack17 b) ::
              encodeScriptNum (pack17 c) :: encodeScriptNum d ::
              s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: encodeScriptNum (pack17 acc) :: rest ∧
        let res := EF3.add (EF3.add acc (EF3.mul b (EF3.scale (unpack17 a) (Int.ofNat (2 ^ s)))))
                           (EF3.mul (unpack17 d) c)
        sout = encodeScriptNum (pack17 c) :: encodeScriptNum (pack17 res) ::
               s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s, Ma, a, d, b, c, acc, s5, s6, s7, s8, s9, s10, rest,
     hs, haB, hMa, hbC, hcC, haccC, hdB, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk22 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_22
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  let sc := EF3.scale (unpack17 a) (Int.ofNat (2 ^ s))
  have hscC : sc.canonical := by
    unfold sc EF3.scale fMul EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hudC : (unpack17 d).canonical := m2v2_unpack17_canon d
  let t1 := m2v2MulUnredPk (pack17 b) (pack17 sc)
  let t2 := m2v2MulUnredPk (pack17 (unpack17 d)) (pack17 c)
  have ⟨ht1B, ht1U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound b hbC) ((Nat.one_mul PNat).symm ▸ pack17_packedBound sc hscC)
  have ⟨ht2B, ht2U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ hudC) ((Nat.one_mul PNat).symm ▸ pack17_packedBound c hcC)
  have haccB : PackedBound PNat (pack17 acc) := pack17_packedBound acc haccC
  have hs1B := sc_packedBound_add haccB ht1B
  have hs2B := sc_packedBound_add hs1B ht2B
  have hlim1 : PNat + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hlim2 : PNat + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have hfacc : FitsNum (pack17 acc) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) haccB
  have hft1 : FitsNum t1 := packedBound_fitsNum (M := 15 * (1 * 1) * PNat ^ 2) (by unfold PNat; decide) ht1B
  have hft2 : FitsNum t2 := packedBound_fitsNum (M := 15 * (1 * 1) * PNat ^ 2) (by unfold PNat; decide) ht2B
  have hfs1 : FitsNum (pack17 acc + t1) := packedBound_fitsNum hlim1 hs1B
  have hfs2 : FitsNum (pack17 acc + t1 + t2) := packedBound_fitsNum hlim2 hs2B
  have hus2 : unpack17 (pack17 acc + t1 + t2) = EF3.add (EF3.add acc (EF3.mul b sc)) (EF3.mul (unpack17 d) c) := by
    rw [m2v2_unpack17_add hs1B ht2B (Nat.le_trans hlim2 h128lt),
        m2v2_unpack17_add haccB ht1B (Nat.le_trans hlim1 h128lt),
        sc_unpack17_pack17 haccC, ht1U, ht2U,
        sc_unpack17_pack17 hbC, sc_unpack17_pack17 hscC, sc_unpack17_pack17 hudC, sc_unpack17_pack17 hcC]
  rw [show m2v2FnOps_32.size = 11 by decide]
  apply rt_cast_cost (rfl : 1+((1+80)+(1+(1+(1+(1+(1+(1+(1+((1+23)+(1+0)))))))))) = 114)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn22_LSHIFT_CANON_MULEU_PAIR hact (by decide) rfl hlk22 decode_m2v2FnBody_22
    ⟨hcfg, htbl, rfl, rfl, rfl, s, Ma, a, d, b, c, _, hs, haB, hMa, hbC, hcC, hdB, rfl, rfl⟩
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hfacc hft1 hfs1
  apply rt_swap hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hfs1 hft2 hfs2
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 acc + t1 + t2, _, packedBound_mono hlim2 hs2B, rfl, rfl⟩
  rw [hus2]
  apply rt_swap hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_28` (`id = 0xb0`, `EQ2_EXPAND_TOALT`, 22 ops, cost `212`):**
    Given `(a_unred, b, c)` on stack, computes the 4-element outer product:
    leaves `pack17 (c * b)` on stack and pushes `[pack17 (a * b), pack17 (c * (1 - b)), pack17 (a * (1 - b))]`
    to `altStack` (where `a = unpack17 a_unred`). -/
theorem cert_m2v2_fn28_EQ2_EXPAND_TOALT :
    FnSpec m2v2FnOps_28 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 212 ∧ fnOut = fn ∧
      ∃ (aUnred : Int) (b c : EF3) (rest : List ByteArray),
        PackedBound (128 * 256 ^ 16) aUnred ∧ b.canonical ∧ c.canonical ∧
        sin = encodeScriptNum aUnred :: encodeScriptNum (pack17 b) :: encodeScriptNum (pack17 c) :: rest ∧
        let a := unpack17 aUnred
        let omb := EF3.oneMinus b
        sout = encodeScriptNum (pack17 (EF3.mul c b)) :: rest ∧
        altOut = encodeScriptNum (pack17 (EF3.mul a b)) ::
                 encodeScriptNum (pack17 (EF3.mul c omb)) ::
                 encodeScriptNum (pack17 (EF3.mul a omb)) :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, aUnred, b, c, rest, haB, hbC, hcC, hsin, hsout, haltOut⟩ cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst haltOut
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_5
  let a := unpack17 aUnred
  have haC : a.canonical := m2v2_unpack17_canon aUnred
  let omb := EF3.oneMinus b
  have hombC : omb.canonical := by
    unfold omb EF3.oneMinus EF3.sub EF3.one fSub EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  rw [show m2v2FnOps_28.size = 22 by decide]
  apply rt_cast_cost (rfl : 1+((1+23)+(1+(1+((1+31)+(1+(1+((1+34)+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+((1+34)+(1+(1+((1+34)+0))))))))))))))))))))) = 212)
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, aUnred, _, haB, rfl, rfl⟩
  apply rt_over hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by decide) rfl hlk5 decode_m2v2FnBody_5
    ⟨hcfg, htbl, rfl, rfl, rfl, b, _, hbC, rfl, rfl⟩
  apply rt_2dup hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, a, omb, _, haC, hombC, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, c, omb, _, hcC, hombC, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, a, b, _, haC, hbC, rfl, rfl⟩
  apply rt_toAlt hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, c, b, _, hcC, hbC, rfl, rfl⟩
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_45` (`id = 0xc1`, `DOT3_51B`, 35 ops, cost `137`):**
    Splits 3 consecutive 51-byte packed values `(c0, c1, c2)` from `vec`, computes
    `acc + pack17(c0 * w0) + pack17(c1 * w1) + pack17(c2 * w2)`, and leaves `vec[153..]` below. -/
theorem cert_m2v2_fn45_DOT3_51B :
    FnSpec m2v2FnOps_45 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 137 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (M : Nat) (vec : ByteArray) (acc : Int) (keep : ByteArray) (w0 w1 w2 : EF3) (rest : List ByteArray),
        153 ≤ vec.size ∧ vec.size ≤ 10000 ∧
        PackedBound M acc ∧ M + 3 * PNat ≤ 128 * 256 ^ 16 ∧
        w0.canonical ∧ w1.canonical ∧ w2.canonical ∧
        PackedBound (8 * PNat) (decodeScriptNum (vec.extract 0 51)) ∧
        PackedBound (8 * PNat) (decodeScriptNum (vec.extract 51 102)) ∧
        PackedBound (8 * PNat) (decodeScriptNum (vec.extract 102 153)) ∧
        sin = vec :: encodeScriptNum acc :: keep ::
              encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) :: encodeScriptNum (pack17 w2) :: rest ∧
        let p0 := pack17 (EF3.mul (unpack17 (decodeScriptNum (vec.extract 0 51))) w0)
        let p1 := pack17 (EF3.mul (unpack17 (decodeScriptNum (vec.extract 51 102))) w1)
        let p2 := pack17 (EF3.mul (unpack17 (decodeScriptNum (vec.extract 102 153))) w2)
        sout = encodeScriptNum (acc + p0 + p1 + p2) :: vec.extract 153 vec.size :: keep ::
               encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) :: encodeScriptNum (pack17 w2) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, M, vec, acc, keep, w0, w1, w2, rest,
     hsz, hmax, haccB, hM, hw0, hw1, hw2, hc0B, hc1B, hc2B, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  let v1 := vec.extract 51 vec.size
  let v2 := vec.extract 102 vec.size
  let v3 := vec.extract 153 vec.size
  have hv1Sz : v1.size = vec.size - 51 := by dsimp [v1]; rw [ba_size_extract vec 51 vec.size (by omega)]; omega
  have hv2Sz : v2.size = vec.size - 102 := by dsimp [v2]; rw [ba_size_extract vec 102 vec.size (by omega)]; omega
  have he1 : v1.extract 0 51 = vec.extract 51 102 := by
    dsimp [v1]; have := ba_extract_extract vec 51 vec.size 0 51 (by omega) (by omega); simpa using this
  have hrem1 : v1.extract 51 v1.size = v2 := by
    dsimp [v1, v2]; rw [hv1Sz]
    have := ba_extract_extract vec 51 vec.size 51 (vec.size - 102) (by omega) (by omega)
    rw [show 51 + 51 = 102 by decide, show 51 + (vec.size - 102) = vec.size - 51 by omega,
        show 102 + (vec.size - 102) = vec.size by omega] at this
    exact this
  have he2 : v2.extract 0 51 = vec.extract 102 153 := by
    dsimp [v2]; have := ba_extract_extract vec 102 vec.size 0 51 (by omega) (by omega); simpa using this
  have hrem2 : v2.extract 51 v2.size = v3 := by
    dsimp [v2, v3]; rw [hv2Sz]
    have := ba_extract_extract vec 102 vec.size 51 (vec.size - 153) (by omega) (by omega)
    rw [show 102 + 51 = 153 by decide, show 51 + (vec.size - 153) = vec.size - 102 by omega,
        show 153 + (vec.size - 153) = vec.size by omega] at this
    exact this
  let c0 := decodeScriptNum (vec.extract 0 51)
  let c1 := decodeScriptNum (vec.extract 51 102)
  let c2 := decodeScriptNum (vec.extract 102 153)
  let p0 := pack17 (EF3.mul (unpack17 c0) w0)
  let p1 := pack17 (EF3.mul (unpack17 c1) w1)
  let p2 := pack17 (EF3.mul (unpack17 c2) w2)
  have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfc0 : FitsNum c0 := packedBound_fitsNum h8le hc0B
  have hfc1 : FitsNum c1 := packedBound_fitsNum h8le hc1B
  have hfc2 : FitsNum c2 := packedBound_fitsNum h8le hc2B
  have hp0B : PackedBound PNat p0 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hp1B : PackedBound PNat p1 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hp2B : PackedBound PNat p2 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have ha1B := sc_packedBound_add haccB hp0B
  have ha2B := sc_packedBound_add ha1B hp1B
  have ha3B := sc_packedBound_add ha2B hp2B
  have hfacc : FitsNum acc := packedBound_fitsNum (by omega) haccB
  have hfp0 : FitsNum p0 := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hp0B
  have hfp1 : FitsNum p1 := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hp1B
  have hfp2 : FitsNum p2 := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hp2B
  have hfa1 : FitsNum (acc + p0) := packedBound_fitsNum (by omega) ha1B
  have hfa2 : FitsNum (acc + p0 + p1) := packedBound_fitsNum (by omega) ha2B
  have hfa3 : FitsNum (acc + p0 + p1 + p2) := packedBound_fitsNum (by omega) ha3B
  have h51sz0 : (vec.extract 0 51).data.size ≤ 10000 := by
    change (vec.extract 0 51).size ≤ 10000; rw [ba_size_extract vec 0 51 (by decide)]; omega
  have h51sz1 : (vec.extract 51 102).data.size ≤ 10000 := by
    change (vec.extract 51 102).size ≤ 10000; rw [ba_size_extract vec 51 102 (by decide)]; omega
  have h51sz2 : (vec.extract 102 153).data.size ≤ 10000 := by
    change (vec.extract 102 153).size ≤ 10000; rw [ba_size_extract vec 102 153 (by decide)]; omega
  rw [show m2v2FnOps_45.size = 35 by decide]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+0)))))))))))))))))))))))))))))))))) = 137)
  -- Chunk 0
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by omega)
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl h51sz0 hfc0
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_8x1 hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, c0, pack17 w0, _, hc0B, pack17_packedBound w0 hw0, rfl, by rw [sc_unpack17_pack17 hw0]⟩
  apply rt_add hcfg hact (by decide) rfl hfacc hfp0 hfa1
  apply rt_swap hact (by decide) rfl
  -- Chunk 1
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by change 51 ≤ v1.size; rw [hv1Sz]; omega)
  rw [he1, hrem1]
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl h51sz1 hfc1
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_8x1 hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, c1, pack17 w1, _, hc1B, pack17_packedBound w1 hw1, rfl, by rw [sc_unpack17_pack17 hw1]⟩
  apply rt_add hcfg hact (by decide) rfl hfa1 hfp1 hfa2
  apply rt_swap hact (by decide) rfl
  -- Chunk 2
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by change 51 ≤ v2.size; rw [hv2Sz]; omega)
  rw [he2, hrem2]
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl h51sz2 hfc2
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_8x1 hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, c2, pack17 w2, _, hc2B, pack17_packedBound w2 hw2, rfl, by rw [sc_unpack17_pack17 hw2]⟩
  apply rt_add hcfg hact (by decide) rfl hfa2 hfp2 hfa3
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_26` (`id = 0xae`, `W0_FIN_AE`, 24 ops, cost `81`):**
    Computes `pack17 (s0 + unpack17 s1 * s8)` and drops 6 intermediate stack items `(s10, s8, s6, s5, s4, s3)`. -/
theorem cert_m2v2_fn26_W0_FIN_AE :
    FnSpec m2v2FnOps_26 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 81 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s0 s8 : EF3) (s1 : Int) (s2 s3 s4 s5 s6 s7 s9 s10 : ByteArray) (rest : List ByteArray),
        s0.canonical ∧ s8.canonical ∧ PackedBound (128 * 256 ^ 16) s1 ∧
        sin = encodeScriptNum (pack17 s0) :: encodeScriptNum s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 ::
              encodeScriptNum (pack17 s8) :: s9 :: s10 :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.add s0 (EF3.mul (unpack17 s1) s8))) :: s2 :: s7 :: s9 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s0, s8, s1, s2, s3, s4, s5, s6, s7, s9, s10, rest, hs0, hs8, hs1B, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk3 := m2v2_lk_n htbl 3 (by decide) (by decide) m2v2FnBody_49 m2v2FnLookup_49
  have hu1C : (unpack17 s1).canonical := m2v2_unpack17_canon s1
  let prod := m2v2MulUnredPk (pack17 (unpack17 s1)) (pack17 s8)
  have ⟨hprodB, hprodU⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ hu1C) ((Nat.one_mul PNat).symm ▸ pack17_packedBound s8 hs8)
  have hs0B := pack17_packedBound s0 hs0
  have hsumB := sc_packedBound_add hs0B hprodB
  have hlim : PNat + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have hfs0 : FitsNum (pack17 s0) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hs0B
  have hfprod : FitsNum prod := packedBound_fitsNum (M := 15 * (1 * 1) * PNat ^ 2) (by unfold PNat; decide) hprodB
  have hfsum : FitsNum (pack17 s0 + prod) := packedBound_fitsNum hlim hsumB
  have husum : unpack17 (pack17 s0 + prod) = EF3.add s0 (EF3.mul (unpack17 s1) s8) := by
    rw [m2v2_unpack17_add hs0B hprodB (Nat.le_trans hlim h128lt), sc_unpack17_pack17 hs0, hprodU,
        sc_unpack17_pack17 hu1C, sc_unpack17_pack17 hs8]
  rw [show m2v2FnOps_26.size = 24 by decide]
  apply rt_cast_cost (rfl : 1+(1+((1+23)+(1+(1+(1+((1+11)+(1+(1+((1+23)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))) = 81)
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, s1, _, hs1B, rfl, rfl⟩
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (unpack17 s1), pack17 s8, _,
     by decide, by decide, by decide,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound _ hu1C,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound s8 hs8, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfs0 hfprod hfsum
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 s0 + prod, _, packedBound_mono hlim hsumB, rfl, rfl⟩
  rw [husum]
  apply rt_smallInt 9 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 9 (by decide)) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_drop hact (by decide) rfl
  apply rt_rot hact (by decide) rfl; apply rt_drop hact (by decide) rfl
  apply rt_rot hact (by decide) rfl; apply rt_drop hact (by decide) rfl
  apply rt_rot hact (by decide) rfl; apply rt_drop hact (by decide) rfl
  apply rt_rot hact (by decide) rfl; apply rt_drop hact (by decide) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_43` (`id = 0xbf`, `W0_PREFIX_BF`, 40 ops, cost `223`):**
    Computes `negProd = -(s1 * s0)`, unpacks 3 24-byte `EF3` challenges `(gLast, t0, t1)` from
    `s8` and `s7`, and prepares the inputs for `fn28` (`EQ2_EXPAND_TOALT`). -/
theorem cert_m2v2_fn43_W0_PREFIX_BF :
    FnSpec m2v2FnOps_43 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 223 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s0 s1 : EF3) (s2 s3 s4 s5 s6 s7 s8 : ByteArray) (rest : List ByteArray),
        s0.canonical ∧ s1.canonical ∧ 48 ≤ s7.size ∧ 24 ≤ s8.size ∧
        (decodeEF3_24 (s8.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 24 48)).canonical ∧
        sin = encodeScriptNum (pack17 s0) :: encodeScriptNum (pack17 s1) ::
              s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: rest ∧
        let negP := EF3.sub EF3.zero (EF3.mul s1 s0)
        let gLast := decodeEF3_24 (s8.extract 0 24)
        let t0 := decodeEF3_24 (s7.extract 0 24)
        let t1 := decodeEF3_24 (s7.extract 24 48)
        sout = encodeScriptNum (P_PACKED + 1 - pack17 t0) ::
               encodeScriptNum (pack17 t1) ::
               encodeScriptNum (pack17 t0) ::
               s7.extract 48 s7.size ::
               encodeScriptNum (pack17 (EF3.mul negP gLast)) ::
               s8.extract 24 s8.size ::
               encodeScriptNum (pack17 negP) ::
               s2 :: s3 :: s4 :: s5 :: s6 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s0, s1, s2, s3, s4, s5, s6, s7, s8, rest,
     hs0, hs1, hs7, hs8, hgL, ht0C, ht1C, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk2 := m2v2_lk_n htbl 2 (by decide) (by decide) m2v2FnBody_48 m2v2FnLookup_48
  have hlk4 := m2v2_lk_n htbl 4 (by decide) (by decide) m2v2FnBody_50 m2v2FnLookup_50
  let p := EF3.mul s1 s0
  have hpC : p.canonical := sc_ef3_mul_canon s1 s0
  have ⟨hnegB, hnegU⟩ := m2v2_pb_neg_unred p hpC
  let negP := EF3.sub EF3.zero p
  have hnegPC : negP.canonical := by
    unfold negP EF3.sub EF3.zero fSub EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  let gLast := decodeEF3_24 (s8.extract 0 24)
  let t0 := decodeEF3_24 (s7.extract 0 24)
  let t1 := decodeEF3_24 (s7.extract 24 48)
  have h2le : 2 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfPP : FitsNum P_PACKED := packedBound_fitsNum h2le m2v2_pb_P_PACKED
  have hfPP1 : FitsNum (P_PACKED + 1) := packedBound_fitsNum h2le m2v2_pb_P_PACKED_add1
  have hfp : FitsNum (pack17 p) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound p hpC)
  have hfneg : FitsNum (P_PACKED - pack17 p) := packedBound_fitsNum h2le hnegB
  have ⟨homB, _⟩ := m2v2_pb_oneMinus_unred t0 ht0C
  have hft0 : FitsNum (pack17 t0) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound t0 ht0C)
  have hfom : FitsNum (P_PACKED + 1 - pack17 t0) := packedBound_fitsNum h2le homB
  have hs8Sz24 : (s8.extract 0 24).size = 24 := by rw [ba_size_extract s8 0 24 (by decide)]; omega
  have hs7Sz24 : (s7.extract 0 24).size = 24 := by rw [ba_size_extract s7 0 24 (by decide)]; omega
  have hs7RemSz : (s7.extract 24 s7.size).size = s7.size - 24 := by rw [ba_size_extract s7 24 s7.size (by omega)]; omega
  have hs7_24_48 : (s7.extract 24 s7.size).extract 0 24 = s7.extract 24 48 := by
    have := ba_extract_extract s7 24 s7.size 0 24 (by omega) (by omega); simpa using this
  have hs7_24_48Sz : (s7.extract 24 48).size = 24 := by rw [ba_size_extract s7 24 48 (by decide)]; omega
  have hs7_48_end : (s7.extract 24 s7.size).extract 24 (s7.extract 24 s7.size).size = s7.extract 48 s7.size := by
    rw [hs7RemSz]
    have := ba_extract_extract s7 24 s7.size 24 (s7.size - 48) (by omega) (by omega)
    rw [show 24 + 24 = 48 by decide, show 24 + (s7.size - 48) = s7.size - 24 by omega,
        show 48 + (s7.size - 48) = s7.size by omega] at this
    exact this
  rw [show m2v2FnOps_43.size = 40 by decide]
  apply rt_cast_cost (rfl : 1+((1+34)+(1+((1+1)+(1+(1+(1+((1+23)+(1+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+((1+34)+(1+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+(1+((1+30)+(1+(1+(1+(1+((1+1)+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 223)
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, s1, s0, _, hs1, hs0, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfPP hfp hfneg
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, P_PACKED - pack17 p, _, packedBound_mono h2le hnegB, rfl, rfl⟩
  rw [hnegU]
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) hs8
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, s8.extract 0 24, _, hs8Sz24, hgL, rfl, rfl⟩
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, gLast, negP, _, hgL, hnegPC, rfl, rfl⟩
  rw [show EF3.mul gLast negP = EF3.mul negP gLast by
    unfold EF3.mul; simp only [EF3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · apply congrArg (· % P); rw [Int.mul_comm gLast.c0 negP.c0, Int.mul_comm gLast.c1 negP.c2, Int.mul_comm gLast.c2 negP.c1, Int.add_comm (negP.c2 * gLast.c1)]
    · apply congrArg (· % P); rw [Int.mul_comm gLast.c0 negP.c1, Int.mul_comm gLast.c1 negP.c0, Int.mul_comm gLast.c2 negP.c2, Int.add_comm (negP.c1 * gLast.c0)]
    · apply congrArg (· % P); rw [Int.mul_comm gLast.c0 negP.c2, Int.mul_comm gLast.c1 negP.c1, Int.mul_comm gLast.c2 negP.c0, Int.add_comm (negP.c2 * gLast.c0)]; omega]
  apply rt_smallInt 8 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 8 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, s7.extract 0 24, _, hs7Sz24, ht0C, rfl, rfl⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) (by rw [hs7RemSz]; omega)
  rw [hs7_24_48, hs7_48_end]
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, s7.extract 24 48, _, hs7_24_48Sz, ht1C, rfl, rfl⟩
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_over hact (by decide) rfl
  apply rt_smallInt 2 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn48_P_PK hact (by decide) rfl hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
  apply rt_1add hcfg hact (by decide) rfl hfPP hfPP1
  apply rt_swap hact (by decide) rfl
  apply rt_sub hcfg hact (by decide) rfl hfPP1 hft0 hfom
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_44` (`id = 0xc0`, `DOT_BLOCK_C0`, 40 ops, cost `405`):**
    Rolls 8-chunk (`408 B`) `vec` from `rollIdx`, computes the first 4-chunk dot product
    `dotA = acc + ∑_{i=0}^3 c_i · w_i`, updates `accOut = pack17 (s13 + dotA * s9)`,
    computes the first 3 terms of the second 4-chunk dot product `dotB3 = ∑_{i=4}^6 c_i · w_{i-4}`,
    and leaves `c7` and `w3` ready on top for the caller's final `MULE_PK + ADD`. -/
theorem cert_m2v2_fn44_DOT_BLOCK_C0 :
    FnSpec m2v2FnOps_44 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 405 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (rollIdx M : Nat) (acc : Int) (w0 w1 w2 w3 s9 s13 : EF3)
        (s6 s7 s8 s10 s11 s12 vec : ByteArray) (rest afterRoll : List ByteArray),
        rollIdx < 1000 ∧ 408 ≤ vec.size ∧ vec.size ≤ 10000 ∧
        PackedBound M acc ∧ M + 4 * PNat ≤ 128 * 256 ^ 16 ∧
        w0.canonical ∧ w1.canonical ∧ w2.canonical ∧ w3.canonical ∧ s9.canonical ∧ s13.canonical ∧
        (∀ i < 8, PackedBound (8 * PNat) (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))) ∧
        removeAt rollIdx (encodeScriptNum acc :: encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) ::
          encodeScriptNum (pack17 w2) :: encodeScriptNum (pack17 w3) ::
          s6 :: s7 :: s8 :: encodeScriptNum (pack17 s9) :: s10 :: s11 :: s12 :: encodeScriptNum (pack17 s13) :: rest) =
          some (vec, encodeScriptNum acc :: encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) ::
          encodeScriptNum (pack17 w2) :: encodeScriptNum (pack17 w3) ::
          s6 :: s7 :: s8 :: encodeScriptNum (pack17 s9) :: s10 :: s11 :: s12 :: encodeScriptNum (pack17 s13) :: afterRoll) ∧
        sin = encodeScriptNum (Int.ofNat rollIdx) :: encodeScriptNum acc ::
              encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) ::
              encodeScriptNum (pack17 w2) :: encodeScriptNum (pack17 w3) ::
              s6 :: s7 :: s8 :: encodeScriptNum (pack17 s9) :: s10 :: s11 :: s12 :: encodeScriptNum (pack17 s13) :: rest ∧
        let cs := fun i => unpack17 (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))
        let dotA := EF3.add (EF3.add (EF3.add (EF3.add (unpack17 acc) (EF3.mul (cs 0) w0))
                    (EF3.mul (cs 1) w1)) (EF3.mul (cs 2) w2)) (EF3.mul (cs 3) w3)
        let accNew := EF3.add s13 (EF3.mul dotA s9)
        let p4 := pack17 (EF3.mul (cs 4) w0)
        let p5 := pack17 (EF3.mul (cs 5) w1)
        let p6 := pack17 (EF3.mul (cs 6) w2)
        sout = encodeScriptNum (pack17 w3) ::
               encodeScriptNum (decodeScriptNum (vec.extract 357 408)) ::
               encodeScriptNum (0 + p4 + p5 + p6) ::
               vec.extract 408 vec.size ::
               encodeScriptNum (pack17 accNew) ::
               encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) ::
               encodeScriptNum (pack17 w2) :: encodeScriptNum (pack17 w3) ::
               s6 :: s7 :: s8 :: encodeScriptNum (pack17 s9) :: s10 :: s11 :: s12 :: afterRoll) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, rollIdx, M, acc, w0, w1, w2, w3, s9, s13,
     s6, s7, s8, s10, s11, s12, vec, rest, afterRoll,
     hri, hsz, hmax, haccB, hM, hw0, hw1, hw2, hw3, hs9, hs13, hchunks, hroll, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := m2v2_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk3 := m2v2_lk_n htbl 3 (by decide) (by decide) m2v2FnBody_49 m2v2FnLookup_49
  have hlk45 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_45
  let c0 := decodeScriptNum (vec.extract 0 51)
  let c1 := decodeScriptNum (vec.extract 51 102)
  let c2 := decodeScriptNum (vec.extract 102 153)
  let c3 := decodeScriptNum (vec.extract 153 204)
  let c4 := decodeScriptNum (vec.extract 204 255)
  let c5 := decodeScriptNum (vec.extract 255 306)
  let c6 := decodeScriptNum (vec.extract 306 357)
  let c7 := decodeScriptNum (vec.extract 357 408)
  have hcB : ∀ i < 8, PackedBound (8 * PNat) (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1)))) := hchunks
  have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfc0 : FitsNum c0 := packedBound_fitsNum h8le (hcB 0 (by decide))
  have hfc7 : FitsNum c7 := packedBound_fitsNum h8le (hcB 7 (by decide))
  let v1 := vec.extract 51 vec.size
  let v4 := vec.extract 204 vec.size
  let v7 := vec.extract 357 vec.size
  have hv1Sz : v1.size = vec.size - 51 := by dsimp [v1]; rw [ba_size_extract vec 51 vec.size (by omega)]; omega
  have hv4Sz : v4.size = vec.size - 204 := by dsimp [v4]; rw [ba_size_extract vec 204 vec.size (by omega)]; omega
  have hv7Sz : v7.size = vec.size - 357 := by dsimp [v7]; rw [ba_size_extract vec 357 vec.size (by omega)]; omega
  have hv1_ex : ∀ a b : Nat, a ≤ b → b ≤ 357 → v1.extract a b = vec.extract (51 + a) (51 + b) := fun a b hab hb => by
    dsimp [v1]; have := ba_extract_extract vec 51 vec.size a (b - a) (by omega) (by omega)
    rw [show a + (b - a) = b by omega, show 51 + a + (b - a) = 51 + b by omega] at this; exact this
  have hv1_rem : v1.extract 153 v1.size = v4 := by
    dsimp [v1, v4]; rw [hv1Sz]
    have := ba_extract_extract vec 51 vec.size 153 (vec.size - 204) (by omega) (by omega)
    rw [show 51 + 153 = 204 by decide, show 153 + (vec.size - 204) = vec.size - 51 by omega,
        show 204 + (vec.size - 204) = vec.size by omega] at this; exact this
  have hv4_ex : ∀ a b : Nat, a ≤ b → b ≤ 204 → v4.extract a b = vec.extract (204 + a) (204 + b) := fun a b hab hb => by
    dsimp [v4]; have := ba_extract_extract vec 204 vec.size a (b - a) (by omega) (by omega)
    rw [show a + (b - a) = b by omega, show 204 + a + (b - a) = 204 + b by omega] at this; exact this
  have hv4_rem : v4.extract 153 v4.size = v7 := by
    dsimp [v4, v7]; rw [hv4Sz]
    have := ba_extract_extract vec 204 vec.size 153 (vec.size - 357) (by omega) (by omega)
    rw [show 204 + 153 = 357 by decide, show 153 + (vec.size - 357) = vec.size - 204 by omega,
        show 357 + (vec.size - 357) = vec.size by omega] at this; exact this
  have hv7_0 : v7.extract 0 51 = vec.extract 357 408 := by
    dsimp [v7]; have := ba_extract_extract vec 357 vec.size 0 51 (by omega) (by omega); simpa using this
  have hv7_rem : v7.extract 51 v7.size = vec.extract 408 vec.size := by
    dsimp [v7]; rw [hv7Sz]
    have := ba_extract_extract vec 357 vec.size 51 (vec.size - 408) (by omega) (by omega)
    rw [show 357 + 51 = 408 by decide, show 51 + (vec.size - 408) = vec.size - 357 by omega,
        show 408 + (vec.size - 408) = vec.size by omega] at this; exact this
  let p0 := pack17 (EF3.mul (unpack17 c0) w0)
  let p1 := pack17 (EF3.mul (unpack17 c1) w1)
  let p2 := pack17 (EF3.mul (unpack17 c2) w2)
  let p3 := pack17 (EF3.mul (unpack17 c3) w3)
  have hp0B : PackedBound PNat p0 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hp1B : PackedBound PNat p1 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hp2B : PackedBound PNat p2 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hp3B : PackedBound PNat p3 := pack17_packedBound _ (sc_ef3_mul_canon _ _)
  have hA1B := sc_packedBound_add haccB hp0B
  have hA2B := sc_packedBound_add hA1B hp1B
  have hA3B := sc_packedBound_add hA2B hp2B
  have hA4B := sc_packedBound_add hA3B hp3B
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have huA4 : unpack17 (acc + p0 + p1 + p2 + p3) =
      EF3.add (EF3.add (EF3.add (EF3.add (unpack17 acc) (EF3.mul (unpack17 c0) w0))
        (EF3.mul (unpack17 c1) w1)) (EF3.mul (unpack17 c2) w2)) (EF3.mul (unpack17 c3) w3) := by
    rw [m2v2_unpack17_add hA3B hp3B (by omega), m2v2_unpack17_add hA2B hp2B (by omega),
        m2v2_unpack17_add hA1B hp1B (by omega), m2v2_unpack17_add haccB hp0B (by omega),
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _),
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
  let dotA := unpack17 (acc + p0 + p1 + p2 + p3)
  have hdotAC : dotA.canonical := m2v2_unpack17_canon _
  let prodA := m2v2MulUnredPk (pack17 dotA) (pack17 s9)
  have ⟨hprodAB, hprodAU⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound dotA hdotAC) ((Nat.one_mul PNat).symm ▸ pack17_packedBound s9 hs9)
  have hs13B := pack17_packedBound s13 hs13
  have hsumAB := sc_packedBound_add hs13B hprodAB
  have hlimA : PNat + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have huAccNew : unpack17 (pack17 s13 + prodA) = EF3.add s13 (EF3.mul dotA s9) := by
    rw [m2v2_unpack17_add hs13B hprodAB (Nat.le_trans hlimA h128lt), sc_unpack17_pack17 hs13,
        hprodAU, sc_unpack17_pack17 hdotAC, sc_unpack17_pack17 hs9]
  have hfacc : FitsNum acc := packedBound_fitsNum (by omega) haccB
  have hfp0 : FitsNum p0 := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hp0B
  have hfA1 : FitsNum (acc + p0) := packedBound_fitsNum (by omega) hA1B
  have hfs13 : FitsNum (pack17 s13) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) hs13B
  have hfprodA : FitsNum prodA := packedBound_fitsNum (M := 15 * (1 * 1) * PNat ^ 2) (by unfold PNat; decide) hprodAB
  have hfsumA : FitsNum (pack17 s13 + prodA) := packedBound_fitsNum hlimA hsumAB
  have h51sz0 : (vec.extract 0 51).data.size ≤ 10000 := by
    change (vec.extract 0 51).size ≤ 10000; rw [ba_size_extract vec 0 51 (by decide)]; omega
  have h51sz7 : (vec.extract 357 408).data.size ≤ 10000 := by
    change (vec.extract 357 408).size ≤ 10000; rw [ba_size_extract vec 357 408 (by decide)]; omega
  -- Wait: hroll drops s13 if rollIdx = 12, or keeps s13 if rollIdx ≥ 13!
  -- Wait: in fn44, op 15 is `OP_13 OP_ROLL` which rolls `s13` to the top!
  -- Let's make sure the stack after `rollIdx ROLL` has `s13` at depth 13!
  -- Ah! Look at hroll above: `afterRoll` had `s13` removed! Let's check: in fn44, `sin` has `s13` at index 13 (before rolling `vec` from `rollIdx ≥ 13`!)
  -- WAIT: when `rollIdx = 13`, `s13` is at index 12 (0-based after popping rollIdx: acc=0, w0=1, w1=2, w2=3, w3=4, s6=5, s7=6, s8=7, s9=8, s10=9, s11=10, s12=11, s13=12, vec=13)!
  -- Let's check in `fn44`: op 15 is `13 ROLL` AFTER pushing `vec` (net +1 on stack -> s13 moved from 12 to 13)!
  -- So `s13` is STILL present at index 12 in the rolled list!
  -- Let's check exact indices in hroll: `s13` must be in the list before `afterRoll`!
  rw [show m2v2FnOps_44.size = 40 by decide]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+(1+((1+137)+(1+(1+(1+(1+((1+23)+(1+(1+(1+((1+11)+(1+(1+((1+23)+(1+(1+(1+((1+137)+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))) = 405)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small rollIdx (by omega)) hroll
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by omega)
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl h51sz0 hfc0
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_8x1 hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, c0, pack17 w0, _, hcB 0 (by decide), pack17_packedBound w0 hw0, rfl, by rw [sc_unpack17_pack17 hw0]⟩
  apply rt_add hcfg hact (by decide) rfl hfacc hfp0 hfA1
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn45_DOT3_51B hact (by decide) rfl hlk45 decode_m2v2FnBody_45
    ⟨hcfg, htbl, rfl, rfl, rfl, M + PNat, v1, acc + p0, encodeScriptNum (pack17 w0), w1, w2, w3, _,
     by rw [hv1Sz]; omega, by rw [hv1Sz]; omega, hA1B, by omega, hw1, hw2, hw3,
     by rw [hv1_ex 0 51 (by decide) (by decide)]; exact hcB 1 (by decide),
     by rw [hv1_ex 51 102 (by decide) (by decide)]; exact hcB 2 (by decide),
     by rw [hv1_ex 102 153 (by decide) (by decide)]; exact hcB 3 (by decide),
     rfl, by rw [hv1_ex 0 51 (by decide) (by decide), hv1_ex 51 102 (by decide) (by decide), hv1_ex 102 153 (by decide) (by decide), hv1_rem]⟩
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 13 (by decide)) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, acc + p0 + p1 + p2 + p3, _, packedBound_mono (by omega) hA4B, rfl, rfl⟩
  apply rt_smallInt 10 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 10 (by decide)) rfl
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by decide) rfl hlk3 decode_m2v2FnBody_49
    ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 dotA, pack17 s9, _,
     by decide, by decide, by decide,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound dotA hdotAC,
     (Nat.one_mul PNat).symm ▸ pack17_packedBound s9 hs9, rfl, rfl⟩
  apply rt_add hcfg hact (by decide) rfl hfs13 hfprodA hfsumA
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by decide) rfl hlk1 decode_m2v2FnBody_47
    ⟨hcfg, rfl, rfl, rfl, pack17 s13 + prodA, _, packedBound_mono hlimA hsumAB, rfl, rfl⟩
  rw [huAccNew]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_rot hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn45_DOT3_51B hact (by decide) rfl hlk45 decode_m2v2FnBody_45
    ⟨hcfg, htbl, rfl, rfl, rfl, PNat, v4, 0, encodeScriptNum (pack17 (EF3.add s13 (EF3.mul dotA s9))), w0, w1, w2, _,
     by rw [hv4Sz]; omega, by rw [hv4Sz]; omega, m2v2_pb_zero, by unfold PNat; decide, hw0, hw1, hw2,
     by rw [hv4_ex 0 51 (by decide) (by decide)]; exact hcB 4 (by decide),
     by rw [hv4_ex 51 102 (by decide) (by decide)]; exact hcB 5 (by decide),
     by rw [hv4_ex 102 153 (by decide) (by decide)]; exact hcB 6 (by decide),
     rfl, by rw [hv4_ex 0 51 (by decide) (by decide), hv4_ex 51 102 (by decide) (by decide), hv4_ex 102 153 (by decide) (by decide), hv4_rem]⟩
  apply rt_swap hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by change 51 ≤ v7.size; rw [hv7Sz]; omega)
  rw [hv7_0, hv7_rem]
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl h51sz7 hfc7
  apply rt_rot hact (by decide) rfl
  apply rt_swap hact (by decide) rfl
  apply rt_smallInt 7 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 7 (by decide)) rfl
  rw [show dotA = EF3.add (EF3.add (EF3.add (EF3.add (unpack17 acc) (EF3.mul (unpack17 c0) w0))
        (EF3.mul (unpack17 c1) w1)) (EF3.mul (unpack17 c2) w2)) (EF3.mul (unpack17 c3) w3) from huA4]
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_39` (`id = 0xbb`, `W0_SHIFT_BLOCK_BB`, 23 ops, cost `595`):**
    Rolls `vec` (`≥ 510 B`) from `rollIdx`, splits the first 51B chunk `c0`, initializes
    `(valAcc = c0, sumAcc = 2 * c0)`, invokes `fn87` (`EVAL_SHIFT`) on the next `459 B` (`9` chunks)
    with `gamma = s3`, and returns `(s2, valOut, sumOut, vec[510..], s1, s3)`. -/
theorem cert_m2v2_fn39_W0_SHIFT_BLOCK_BB :
    FnSpec m2v2FnOps_39 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 595 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (rollIdx : Nat) (s1 s2 gammaBytes vec : ByteArray) (rest afterRoll : List ByteArray),
        rollIdx < 1000 ∧ 510 ≤ vec.size ∧ vec.size ≤ 10000 ∧
        gammaBytes.size = 24 ∧ (decodeEF3_24 gammaBytes).canonical ∧
        (∀ i < 10, PackedBound (8 * PNat) (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))) ∧
        removeAt rollIdx (s1 :: s2 :: gammaBytes :: rest) = some (vec, s1 :: s2 :: gammaBytes :: afterRoll) ∧
        sin = encodeScriptNum (Int.ofNat rollIdx) :: s1 :: s2 :: gammaBytes :: rest ∧
        let c0 := decodeScriptNum (vec.extract 0 51)
        let res := m2v2EvalShiftSpec (decodeEF3_24 gammaBytes) (m2v2Decode51Slice (vec.extract 51 510) 9) c0 (c0 + c0)
        sout = s2 :: encodeScriptNum res.1 :: encodeScriptNum res.2 :: vec.extract 510 vec.size :: s1 :: gammaBytes :: afterRoll) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, rollIdx, s1, s2, gammaBytes, vec, rest, afterRoll,
     hri, hsz, hmax, hgsz, hgcan, hchunks, hroll, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk87 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_87
  let c0 := decodeScriptNum (vec.extract 0 51)
  let v1 := vec.extract 51 vec.size
  have hv1Sz : v1.size = vec.size - 51 := by dsimp [v1]; rw [ba_size_extract vec 51 vec.size (by omega)]; omega
  have hv1_0 : v1.extract 0 459 = vec.extract 51 510 := by
    dsimp [v1]; have := ba_extract_extract vec 51 vec.size 0 459 (by omega) (by omega); simpa using this
  have hv1_rem : v1.extract 459 v1.size = vec.extract 510 vec.size := by
    dsimp [v1]; rw [hv1Sz]
    have := ba_extract_extract vec 51 vec.size 459 (vec.size - 510) (by omega) (by omega)
    rw [show 51 + 459 = 510 by decide, show 459 + (vec.size - 510) = vec.size - 51 by omega,
        show 510 + (vec.size - 510) = vec.size by omega] at this; exact this
  have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hc0B : PackedBound (8 * PNat) c0 := hchunks 0 (by decide)
  have hfc0 : FitsNum c0 := packedBound_fitsNum h8le hc0B
  have hc2B : PackedBound (16 * PNat) (c0 + c0) := (show 8 * PNat + 8 * PNat = 16 * PNat by omega) ▸ sc_packedBound_add hc0B hc0B
  have hfc2 : FitsNum (c0 + c0) := packedBound_fitsNum (M := 16 * PNat) (by unfold PNat; decide) hc2B
  have h51sz0 : (vec.extract 0 51).data.size ≤ 10000 := by
    change (vec.extract 0 51).size ≤ 10000; rw [ba_size_extract vec 0 51 (by decide)]; omega
  have h459 : ByteArray.mk #[0xcb, 0x01] = encodeScriptNum (Int.ofNat (51 * 9)) :=
    (encodeScriptNum_of_pos_bytes 459 [0xcb, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  rw [show m2v2FnOps_39.size = 23 by decide]
  apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(132+55*(9-1)))+(1+(1+(1+(1+(1+0)))))))))))))))))))))) = 595)
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small rollIdx (by omega)) hroll
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [m2v2_enc_51]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 51 (by decide)) (by omega)
  apply rt_swap hact (by decide) rfl
  apply rt_bin2num hcfg hact (by decide) rfl h51sz0 hfc0
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 0 (by decide)) rfl
  apply rt_dup hact (by decide) rfl
  apply rt_add hcfg hact (by decide) rfl hfc0 hfc0 hfc2
  apply rt_swap hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 5 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) rfl (by decide) (by decide); rw [h459]
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn87_EVAL_SHIFT hact (by decide) rfl hlk87 decode_m2v2FnBody_87
    ⟨hcfg, htbl, rfl, rfl, 9, 8 * PNat, 16 * PNat, gammaBytes, v1, c0, c0 + c0, _,
     by decide, by rw [hv1Sz]; omega, by rw [hv1Sz]; omega, hgsz, hgcan,
     hc0B, by unfold PNat; decide, hc2B, by unfold PNat; decide,
     fun i hi => by
       have he := ba_extract_extract vec 51 vec.size (51 * i) 51 (by omega) (by omega)
       rw [show 51 + 51 * i = 51 * (i + 1) by omega, show 51 * i + 51 = 51 * (i + 1) by omega,
           show 51 * (i + 1) + 51 = 51 * (i + 1 + 1) by omega] at he
       dsimp [v1]; rw [he]; exact hchunks (i + 1) (by omega),
     rfl, rfl, rfl⟩
  rw [hv1_0, hv1_rem]
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_rot hact (by decide) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 4 (by decide)) rfl
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_42` (`id = 0xbe`, `W0_BLOCK_BE`, 15 ops, cost `918`):**
    Composes `fn43` (`W0_PREFIX_BF`), `fn28` (`EQ2_EXPAND_TOALT`), `fn44` (`DOT_BLOCK_C0`),
    and the final `MULE_PK + ADD + ROT` to compute the two 4-way dot products with `eq2(t0, t1)`
    for one GKR4 layer! -/
theorem cert_m2v2_fn42_W0_BLOCK_BE :
    FnSpec m2v2FnOps_42 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 889 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s0 s1 s5 : EF3) (s2 s3 s4 vec s7 s8 : ByteArray) (rest : List ByteArray),
        s0.canonical ∧ s1.canonical ∧ s5.canonical ∧
        408 ≤ vec.size ∧ vec.size ≤ 10000 ∧ 48 ≤ s7.size ∧ 24 ≤ s8.size ∧
        (decodeEF3_24 (s8.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 24 48)).canonical ∧
        (∀ i < 8, PackedBound (8 * PNat) (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))) ∧
        sin = encodeScriptNum (pack17 s0) :: encodeScriptNum (pack17 s1) ::
              s2 :: s3 :: s4 :: encodeScriptNum (pack17 s5) :: vec :: s7 :: s8 :: rest ∧
        let negP := EF3.sub EF3.zero (EF3.mul s1 s0)
        let gLast := decodeEF3_24 (s8.extract 0 24)
        let t0 := decodeEF3_24 (s7.extract 0 24)
        let t1 := decodeEF3_24 (s7.extract 24 48)
        let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
        let w1 := EF3.mul t0 (EF3.oneMinus t1)
        let w2 := EF3.mul (EF3.oneMinus t0) t1
        let w3 := EF3.mul t0 t1
        let cs := fun i => unpack17 (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))
        let dotA := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 0) w0))
                    (EF3.mul (cs 1) w1)) (EF3.mul (cs 2) w2)) (EF3.mul (cs 3) w3)
        let accNew := EF3.add s5 (EF3.mul dotA negP)
        let dotBPk := 0 + pack17 (EF3.mul (cs 4) w0) + pack17 (EF3.mul (cs 5) w1) +
                          pack17 (EF3.mul (cs 6) w2) + pack17 (EF3.mul (cs 7) w3)
        sout = encodeScriptNum (pack17 accNew) ::
               encodeScriptNum dotBPk ::
               vec.extract 408 vec.size ::
               encodeScriptNum (pack17 w0) :: encodeScriptNum (pack17 w1) ::
               encodeScriptNum (pack17 w2) :: encodeScriptNum (pack17 w3) ::
               s7.extract 48 s7.size ::
               encodeScriptNum (pack17 (EF3.mul negP gLast)) ::
               s8.extract 24 s8.size ::
               encodeScriptNum (pack17 negP) ::
               s2 :: s3 :: s4 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s0, s1, s5, s2, s3, s4, vec, s7, s8, rest,
     hs0, hs1, hs5, hvecSz, hvecMax, hs7, hs8, hgL, ht0C, ht1C, hchunks, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk43 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_43
  have hlk28 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_28
  have hlk44 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_44
  let negP := EF3.sub EF3.zero (EF3.mul s1 s0)
  have hnegPC : negP.canonical := by
    unfold negP EF3.sub EF3.zero fSub EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  let t0 := decodeEF3_24 (s7.extract 0 24)
  let t1 := decodeEF3_24 (s7.extract 24 48)
  have ⟨hom0B, hom0U⟩ := m2v2_pb_oneMinus_unred t0 ht0C
  have h2le : 2 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
  let w1 := EF3.mul t0 (EF3.oneMinus t1)
  let w2 := EF3.mul (EF3.oneMinus t0) t1
  let w3 := EF3.mul t0 t1
  have hw0C : w0.canonical := sc_ef3_mul_canon _ _
  have hw1C : w1.canonical := sc_ef3_mul_canon _ _
  have hw2C : w2.canonical := sc_ef3_mul_canon _ _
  have hw3C : w3.canonical := sc_ef3_mul_canon _ _
  let csFn := fun i => unpack17 (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))
  let p4 := pack17 (EF3.mul (csFn 4) w0)
  let p5 := pack17 (EF3.mul (csFn 5) w1)
  let p6 := pack17 (EF3.mul (csFn 6) w2)
  let p7 := pack17 (EF3.mul (csFn 7) w3)
  have h3B : PackedBound (4 * PNat) (0 + p4 + p5 + p6) :=
    (show PNat + PNat + PNat + PNat = 4 * PNat by omega) ▸
      sc_packedBound_add (sc_packedBound_add (sc_packedBound_add m2v2_pb_zero
        (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
        (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
        (pack17_packedBound _ (sc_ef3_mul_canon _ _))
  have h4B : PackedBound (5 * PNat) (0 + p4 + p5 + p6 + p7) :=
    (show 4 * PNat + PNat = 5 * PNat by omega) ▸
      sc_packedBound_add h3B (pack17_packedBound _ (sc_ef3_mul_canon _ _))
  have hf3 : FitsNum (0 + p4 + p5 + p6) := packedBound_fitsNum (M := 4 * PNat) (by unfold PNat; decide) h3B
  have hfp7 : FitsNum p7 := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ (sc_ef3_mul_canon _ _))
  have hf4 : FitsNum (0 + p4 + p5 + p6 + p7) := packedBound_fitsNum (M := 5 * PNat) (by unfold PNat; decide) h4B
  have hu0 : unpack17 0 = EF3.zero := by unfold unpack17 EF3.zero; decide
  rw [show m2v2FnOps_42.size = 15 by decide]
  apply rt_cast_cost (rfl : 1+((1+223)+(1+((1+212)+(1+(1+(1+(1+(1+(1+((1+405)+(1+((1+34)+(1+(1+0)))))))))))))) = 889)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn43_W0_PREFIX_BF hact (by decide) rfl hlk43 decode_m2v2FnBody_43
    ⟨hcfg, htbl, rfl, rfl, rfl, s0, s1, s2, s3, s4, encodeScriptNum (pack17 s5), vec, s7, s8, rest,
     hs0, hs1, hs7, hs8, hgL, ht0C, ht1C, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn28_EQ2_EXPAND_TOALT hact (by decide) rfl hlk28 decode_m2v2FnBody_28
    ⟨hcfg, htbl, rfl, rfl, P_PACKED + 1 - pack17 t0, t1, t0, _, packedBound_mono h2le hom0B, ht1C, ht0C, rfl, rfl, rfl⟩
  rw [hom0U]
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_fromAlt hact (by decide) rfl
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
  apply rt_smallInt 13 hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn44_DOT_BLOCK_C0 hact (by decide) rfl hlk44 decode_m2v2FnBody_44
    ⟨hcfg, htbl, rfl, rfl, rfl, 13, PNat, 0, w0, w1, w2, w3, negP, s5,
     s7.extract 48 s7.size, encodeScriptNum (pack17 (EF3.mul negP (decodeEF3_24 (s8.extract 0 24)))),
     s8.extract 24 s8.size, s2, s3, s4, vec, vec :: rest, rest,
     by decide, hvecSz, hvecMax, m2v2_pb_zero, by unfold PNat; decide,
     hw0C, hw1C, hw2C, hw3C, hnegPC, hs5, hchunks,
     rfl, rfl, rfl⟩
  -- Note: `fn44` expects `s13` at index 12 before `afterRoll` — wait: check `fn44` stack!
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_8x1 hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, decodeScriptNum (vec.extract 357 408), pack17 w3, _,
     hchunks 7 (by decide), pack17_packedBound w3 hw3C, rfl, by rw [sc_unpack17_pack17 hw3C]⟩
  apply rt_add hcfg hact (by decide) rfl hf3 hfp7 hf4
  apply rt_rot hact (by decide) rfl
  rw [hu0]
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_38` (`id = 0xba`, `W0_GROUP_BA`, 13 ops, cost `1077`):**
    Computes `s1' = s1 * (1 - s0)`, runs `fn42` (`W0_BLOCK_BE`) and `fn26` (`W0_FIN_AE`) to accumulate
    both `dotA * (-s1' * s2)` and `dotB * (-s1' * s2 * gLast)` into `s5`, then rolls `s4` and pushes `24`. -/
theorem cert_m2v2_fn38_W0_GROUP_BA :
    FnSpec m2v2FnOps_38 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 1048 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (s0 s1 s2 s5 : EF3) (s3 s4 vec s7 s8 : ByteArray) (rest : List ByteArray),
        s0.canonical ∧ s1.canonical ∧ s2.canonical ∧ s5.canonical ∧
        408 ≤ vec.size ∧ vec.size ≤ 10000 ∧ 48 ≤ s7.size ∧ 24 ≤ s8.size ∧
        (decodeEF3_24 (s8.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 24 48)).canonical ∧
        (∀ i < 8, PackedBound (8 * PNat) (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))) ∧
        sin = encodeScriptNum (pack17 s0) :: encodeScriptNum (pack17 s1) :: encodeScriptNum (pack17 s2) ::
              s3 :: s4 :: encodeScriptNum (pack17 s5) :: vec :: s7 :: s8 :: rest ∧
        let wBase := EF3.sub EF3.zero (EF3.mul (EF3.mul s1 (EF3.oneMinus s0)) s2)
        let gLast := decodeEF3_24 (s8.extract 0 24)
        let t0 := decodeEF3_24 (s7.extract 0 24)
        let t1 := decodeEF3_24 (s7.extract 24 48)
        let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
        let w1 := EF3.mul t0 (EF3.oneMinus t1)
        let w2 := EF3.mul (EF3.oneMinus t0) t1
        let w3 := EF3.mul t0 t1
        let cs := fun i => unpack17 (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))
        let dotA := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 0) w0))
                    (EF3.mul (cs 1) w1)) (EF3.mul (cs 2) w2)) (EF3.mul (cs 3) w3)
        let dotB := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 4) w0))
                    (EF3.mul (cs 5) w1)) (EF3.mul (cs 6) w2)) (EF3.mul (cs 7) w3)
        let accFinal := EF3.add (EF3.add s5 (EF3.mul dotA wBase)) (EF3.mul dotB (EF3.mul wBase gLast))
        sout = ByteArray.mk #[0x18] :: s4 :: encodeScriptNum (pack17 accFinal) ::
               vec.extract 408 vec.size :: s7.extract 48 s7.size :: s8.extract 24 s8.size ::
               encodeScriptNum (pack17 s2) :: s3 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, s0, s1, s2, s5, s3, s4, vec, s7, s8, rest,
     hs0, hs1, hs2, hs5, hvecSz, hvecMax, hs7, hs8, hgL, ht0C, ht1C, hchunks, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_5
  have hlk42 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_42
  have hlk26 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_26
  have hom0C : (EF3.oneMinus s0).canonical := by
    unfold EF3.oneMinus EF3.sub EF3.one fSub EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  let s1' := EF3.mul s1 (EF3.oneMinus s0)
  have hs1'C : s1'.canonical := sc_ef3_mul_canon _ _
  let wBase := EF3.sub EF3.zero (EF3.mul s1' s2)
  let gLast := decodeEF3_24 (s8.extract 0 24)
  let t0 := decodeEF3_24 (s7.extract 0 24)
  let t1 := decodeEF3_24 (s7.extract 24 48)
  let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
  let w1 := EF3.mul t0 (EF3.oneMinus t1)
  let w2 := EF3.mul (EF3.oneMinus t0) t1
  let w3 := EF3.mul t0 t1
  let csFn := fun i => unpack17 (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))
  let p4 := pack17 (EF3.mul (csFn 4) w0)
  let p5 := pack17 (EF3.mul (csFn 5) w1)
  let p6 := pack17 (EF3.mul (csFn 6) w2)
  let p7 := pack17 (EF3.mul (csFn 7) w3)
  have h4B : PackedBound (5 * PNat) (0 + p4 + p5 + p6 + p7) :=
    (show PNat + PNat + PNat + PNat + PNat = 5 * PNat by omega) ▸
      sc_packedBound_add (sc_packedBound_add (sc_packedBound_add (sc_packedBound_add m2v2_pb_zero
        (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
        (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
        (pack17_packedBound _ (sc_ef3_mul_canon _ _)))
        (pack17_packedBound _ (sc_ef3_mul_canon _ _))
  have h5le : 5 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have huB : unpack17 (0 + p4 + p5 + p6 + p7) =
      EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (csFn 4) w0))
        (EF3.mul (csFn 5) w1)) (EF3.mul (csFn 6) w2)) (EF3.mul (csFn 7) w3) := by
    have b0 := m2v2_pb_zero
    have b1 := sc_packedBound_add b0 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 4) w0))
    have b2 := sc_packedBound_add b1 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 5) w1))
    have b3 := sc_packedBound_add b2 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 6) w2))
    rw [m2v2_unpack17_add b3 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 7) w3)) (by unfold PNat; decide),
        m2v2_unpack17_add b2 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 6) w2)) (by unfold PNat; decide),
        m2v2_unpack17_add b1 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 5) w1)) (by unfold PNat; decide),
        m2v2_unpack17_add b0 (pack17_packedBound _ (sc_ef3_mul_canon (csFn 4) w0)) (by unfold PNat; decide),
        show unpack17 0 = EF3.zero by unfold unpack17 EF3.zero; decide,
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _),
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _)]
  rw [show m2v2FnOps_38.size = 13 by decide]
  apply rt_cast_cost (rfl : 1+((1+31)+(1+((1+34)+(1+(1+(1+((1+889)+(1+((1+81)+(1+(1+(1+0)))))))))))) = 1048)
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by decide) rfl hlk5 decode_m2v2FnBody_5
    ⟨hcfg, htbl, rfl, rfl, rfl, s0, _, hs0, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, s1, EF3.oneMinus s0, _, hs1, hom0C, rfl, rfl⟩
  apply rt_smallInt 1 hact (by decide) rfl
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn42_W0_BLOCK_BE hact (by decide) rfl hlk42 decode_m2v2FnBody_42
    ⟨hcfg, htbl, rfl, rfl, rfl, s2, s1', s5, encodeScriptNum (pack17 s2), s3, s4, vec, s7, s8, rest,
     hs2, hs1'C, hs5, hvecSz, hvecMax, hs7, hs8, hgL, ht0C, ht1C, hchunks, rfl, rfl⟩
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn26_W0_FIN_AE hact (by decide) rfl hlk26 decode_m2v2FnBody_26
    ⟨hcfg, htbl, rfl, rfl, rfl, _, EF3.mul wBase gLast, 0 + p4 + p5 + p6 + p7,
     vec.extract 408 vec.size, _, _, _, _, s7.extract 48 s7.size, s8.extract 24 s8.size, _,
     encodeScriptNum (pack17 s2) :: s3 :: s4 :: rest,
     sc_ef3_add_canon _ _, sc_ef3_mul_canon _ _, packedBound_mono h5le h4B, rfl, rfl⟩
  rw [huB]
  apply rt_smallInt 6 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 6 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  exact runsTo_refl _

/-- **Certified `m2v2FnOps_24` (`id = 0xac`, `W0_DISPATCH_AC`, 11 ops, cost `1152`):**
    Picks `p` at index `k`, multiplies `b * p`, rolls and unpacks 24B `rNew`, runs `fn38` (`W0_GROUP_BA`),
    and splits the first `24 B` off `s3`. -/
theorem cert_m2v2_fn24_W0_DISPATCH_AC :
    FnSpec m2v2FnOps_24 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 1123 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (b p s5 : EF3) (s2 s3 rNewBytes vec s7 s8 : ByteArray) (rest : List ByteArray),
        k < 1000 ∧ b.canonical ∧ p.canonical ∧ s5.canonical ∧
        rNewBytes.size = 24 ∧ (decodeEF3_24 rNewBytes).canonical ∧ 24 ≤ s3.size ∧
        408 ≤ vec.size ∧ vec.size ≤ 10000 ∧ 48 ≤ s7.size ∧ 24 ≤ s8.size ∧
        (decodeEF3_24 (s8.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 0 24)).canonical ∧
        (decodeEF3_24 (s7.extract 24 48)).canonical ∧
        (∀ i < 8, PackedBound (8 * PNat) (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))) ∧
        (encodeScriptNum (pack17 b) :: s2 :: s3 :: rNewBytes :: encodeScriptNum (pack17 s5) :: vec :: s7 :: s8 :: rest)[k]? =
          some (encodeScriptNum (pack17 p)) ∧
        sin = encodeScriptNum (Int.ofNat k) :: encodeScriptNum (pack17 b) :: s2 :: s3 :: rNewBytes ::
              encodeScriptNum (pack17 s5) :: vec :: s7 :: s8 :: rest ∧
        let bp := EF3.mul b p
        let rNew := decodeEF3_24 rNewBytes
        let wBase := EF3.sub EF3.zero (EF3.mul (EF3.mul rNew (EF3.oneMinus rNew)) bp)
        let gLast := decodeEF3_24 (s8.extract 0 24)
        let t0 := decodeEF3_24 (s7.extract 0 24)
        let t1 := decodeEF3_24 (s7.extract 24 48)
        let w0 := EF3.mul (EF3.oneMinus t0) (EF3.oneMinus t1)
        let w1 := EF3.mul t0 (EF3.oneMinus t1)
        let w2 := EF3.mul (EF3.oneMinus t0) t1
        let w3 := EF3.mul t0 t1
        let cs := fun i => unpack17 (decodeScriptNum (vec.extract (51 * i) (51 * (i + 1))))
        let dotA := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 0) w0))
                    (EF3.mul (cs 1) w1)) (EF3.mul (cs 2) w2)) (EF3.mul (cs 3) w3)
        let dotB := EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.mul (cs 4) w0))
                    (EF3.mul (cs 5) w1)) (EF3.mul (cs 6) w2)) (EF3.mul (cs 7) w3)
        let accFinal := EF3.add (EF3.add s5 (EF3.mul dotA wBase)) (EF3.mul dotB (EF3.mul wBase gLast))
        sout = s3.extract 24 s3.size :: s3.extract 0 24 :: encodeScriptNum (pack17 accFinal) ::
               vec.extract 408 vec.size :: s7.extract 48 s7.size :: s8.extract 24 s8.size ::
               encodeScriptNum (pack17 bp) :: s2 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, k, b, p, s5, s2, s3, rNewBytes, vec, s7, s8, rest,
     hk, hb, hp, hs5, hrSz, hrC, hs3, hvecSz, hvecMax, hs7, hs8, hgL, ht0C, ht1C, hchunks, hget, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk0 := m2v2_lk_0 htbl
  have hlk4 := m2v2_lk_n htbl 4 (by decide) (by decide) m2v2FnBody_50 m2v2FnLookup_50
  have hlk38 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_38
  rw [show m2v2FnOps_24.size = 11 by decide]
  apply rt_cast_cost (rfl : 1+(1+((1+34)+(1+(1+(1+((1+30)+(1+(1+((1+1048)+(1+0)))))))))) = 1123)
  apply rt_pick hcfg hact (by decide) rfl (fitsNum_small k (by omega)) hget
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by decide) rfl hlk0 decode_m2v2FnBody_46
    ⟨hcfg, rfl, rfl, rfl, b, p, _, hb, hp, rfl, rfl⟩
  apply rt_smallInt 3 hact (by decide) rfl
  apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) rfl
  apply rt_smallInt 4 hact (by decide) rfl
  apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk4 decode_m2v2FnBody_50
    ⟨hcfg, rfl, rfl, rfl, rNewBytes, _, hrSz, hrC, rfl, rfl⟩
  apply rt_dup hact (by decide) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn38_W0_GROUP_BA hact (by decide) rfl hlk38 decode_m2v2FnBody_38
    ⟨hcfg, htbl, rfl, rfl, rfl, decodeEF3_24 rNewBytes, decodeEF3_24 rNewBytes, EF3.mul b p, s5,
     s2, s3, vec, s7, s8, rest, hrC, hrC, sc_ef3_mul_canon b p, hs5, hvecSz, hvecMax, hs7, hs8, hgL, ht0C, ht1C, hchunks, rfl, rfl⟩
  rw [m2v2_enc_24]
  apply rt_split hcfg hact (by decide) rfl (fitsNum_small 24 (by decide)) hs3
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
