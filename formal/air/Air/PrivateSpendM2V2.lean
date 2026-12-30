import Air.Goldilocks
import Air.Blake3

/-!
# Air.PrivateSpendM2V2

Formal **Layer 3 `AIR ⇒ M2` semantic soundness & completeness bridge** for the
zero-Poseidon, 29-constraint, 1-Full-G/Row dual-width `XOR6`/`XOR7` BLAKE3 STARK verifier
**`whir-m2-blake3-v2`** (`private-spend-blake3.open-system.bch-2026.128/whir-m2-blake3-v2`):

- Exact 64-column × 2,048-row (`N_NEXT = 0`) trace geometry (`c = 0..21` active BLAKE3 compressions,
  `c = 22..23` `T_XOR6` supply, `c = 24..31` `T_XOR7` supply).
- Exact analytic `RowCoordsV2` selectors (`evalRowCoordsV2`) and exact 29 AIR constraints
  (`m2V2AirConstraints`, `length = 29`) verbatim from `blake3_m2_v2.rs` / `air_v2.mjs`.
- Exact 32 LogUp slots (`m2V2Slot`) and factored binary-subset-sum `T_XOR6`/`T_XOR7` table
  denominator verification (`evalTableSlot_bools`).
- **32-bit Limb, XOR, & Rotation Lemmas:** `reconA` (`6+6+7+7+6`) and `reconB` (`7+7+6+6+6`)
  checked via `T_XOR6`/`T_XOR7` + boolean split bits force exact 32-bit unsigned values, exact
  32-bit XOR, and exact `ROTR16`, `ROTR12`, `ROTR8`, `ROTR7` without Goldilocks mod-`P` wraparound.
- **Signed-Residue `mx`/`my` Extraction Lemma (`carry3_extract`):** Even for raw witness words
  (`sk`, `note_rand`, Merkle siblings) not individually range-checked to `< 2^32`, the carry
  equation `aIn + bIn + m - a1 = 2^32 * k` (`k ∈ {0, 1, 2}`) in Goldilocks (`P = 2^64 - 2^32 + 1`)
  uniquely forces `a1 = (aIn + bIn + extractWord m) mod 2^32`, where `extractWord` reduces the
  unique signed residue in `[-2*2^32 + 2, 3*2^32 - 1]` modulo `2^32` (handling both positive
  overflow and negative wraparound modulo `P ≡ 1 (mod 2^32)`!), while chained hash outputs
  (`outE`, `outO`) satisfy `< 2^32` so `extractWord out = out.val` identically.
- **Unconditional Soundness (`m2_v2_air_sound`, `m2_v2_air_sound_t0`):** ZERO underconstrained
  gaps — any trace satisfying the 29 AIR constraints + LogUp multiset conservation yields an
  extracted 32-bit witness satisfying the exact unmodified `private-spend-blake3/M2` relation.
- **Completeness (`m2_v2_air_complete`):** Every valid `M2` witness constructively yields a
  64 × 2,048 trace satisfying all 29 AIR constraints on all 2,048 rows and exact LogUp balance.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Air.PrivateSpendM2V2

open Air Air.Fp Air.Blake3

/-! ## 1. Constants, Limb Reconstructions, & Exact Bitwise/Carry/Extraction Lemmas -/

/-- Exact inverse of `2^32` in Goldilocks `Fp`: `2^32 * INV_2_32 = 1 (mod P)`. -/
def INV_2_32 : Fp := Fp.ofNat 0xFFFFFFFE00000002

theorem mul_2_32_inv : Fp.ofNat (2 ^ 32) * INV_2_32 = 1 := by decide

/-- LogUp bus channel tags (pairwise distinct in `Fp`). -/
def TAG_XOR6  : Fp := Fp.ofNat 1
def TAG_XOR7  : Fp := Fp.ofNat 2
def TAG_STATE : Fp := Fp.ofNat 3
def TAG_MSG   : Fp := Fp.ofNat 4
def TAG_BLIND : Fp := Fp.ofNat 5

/-- Width-A `[6, 6, 7, 7, 6]` limb reconstruction (bit offsets `0, 6, 12, 19, 26`). -/
def reconA (v0 v1 v2 v3 v4 : Fp) : Fp :=
  v0 + v1 * Fp.ofNat 64 + v2 * Fp.ofNat 4096 + v3 * Fp.ofNat 524288 + v4 * Fp.ofNat 67108864

/-- Width-B `[7, 7, 6, 6, 6]` limb reconstruction (bit offsets `0, 7, 14, 20, 26`). -/
def reconB (v0 v1 v2 v3 v4 : Fp) : Fp :=
  v0 + v1 * Fp.ofNat 128 + v2 * Fp.ofNat 16384 + v3 * Fp.ofNat 1048576 + v4 * Fp.ofNat 67108864

/-- Split a 32-bit word into Width-A `[6, 6, 7, 7, 6]` limbs. -/
def splitWidthA (w : Nat) (j : Fin 5) : Nat :=
  match j.val with
  | 0 => w % 64
  | 1 => (w / 64) % 64
  | 2 => (w / 4096) % 128
  | 3 => (w / 524288) % 128
  | _ => (w / 67108864) % 64

/-- Split a 32-bit word into Width-B `[7, 7, 6, 6, 6]` limbs. -/
def splitWidthB (w : Nat) (j : Fin 5) : Nat :=
  match j.val with
  | 0 => w % 128
  | 1 => (w / 128) % 128
  | 2 => (w / 16384) % 64
  | 3 => (w / 1048576) % 64
  | _ => (w / 67108864) % 64

/-- `Nat.xor` distributes across disjoint bit-field concatenation `x0 + 2^k * x1` (`x0, y0 < 2^k`). -/
theorem nat_xor_concat (k x0 x1 y0 y1 : Nat) (hx0 : x0 < 2 ^ k) (hy0 : y0 < 2 ^ k) :
    Nat.xor (x0 + 2 ^ k * x1) (y0 + 2 ^ k * y1) = Nat.xor x0 y0 + 2 ^ k * Nat.xor x1 y1 := by
  have hbit_add : ∀ (a b i : Nat), a < 2 ^ k →
      (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
    intro a b i ha
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    by_cases hi : i < k
    · rw [ite_eq_left hi]
      have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
      have hge1 : 1 ≤ k - i := by omega
      have h2dvd : 2 ∣ 2 ^ (k - i) := by
        have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
          conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        exact ⟨2 ^ (k - i - 1), this⟩
      have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) * b := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      rw [hdiv]
      rcases h2dvd with ⟨q, hq⟩
      rw [hq, Nat.mul_assoc]
      have hmod : (a / 2 ^ i + 2 * (q * b)) % 2 = (a / 2 ^ i) % 2 := Nat.add_mul_mod_self_left _ _ _
      simp [hmod]
    · rw [ite_eq_right hi]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + 2 ^ k * b) / 2 ^ i = b / 2 ^ (i - k) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
            Nat.div_eq_of_lt ha, Nat.zero_add]
      rw [hdiv]
  apply Nat.eq_of_testBit_eq
  intro i
  have htx : ∀ (u v j : Nat), (Nat.xor u v).testBit j = (u.testBit j ^^ v.testBit j) := fun u v j =>
    Nat.testBit_xor u v j
  have hxlt : Nat.xor x0 y0 < 2 ^ k := Nat.xor_lt_two_pow hx0 hy0
  rw [htx, hbit_add _ _ i hx0, hbit_add _ _ i hy0, hbit_add _ _ i hxlt]
  by_cases hi : i < k <;> simp [hi]

theorem reconA_val {v0 v1 v2 v3 v4 : Fp}
    (h0 : v0.val < 64) (h1 : v1.val < 64) (h2 : v2.val < 128) (h3 : v3.val < 128) (h4 : v4.val < 64) :
    (reconA v0 v1 v2 v3 v4).val =
      v0.val + 64 * v1.val + 4096 * v2.val + 524288 * v3.val + 67108864 * v4.val ∧
    (reconA v0 v1 v2 v3 v4).val < 2 ^ 32 := by
  have hsum_lt : v0.val + 64 * v1.val + 4096 * v2.val + 524288 * v3.val + 67108864 * v4.val < 2 ^ 32 := by
    omega
  have hP : 2 ^ 32 < P := by decide
  have hEq : reconA v0 v1 v2 v3 v4 =
      Fp.ofNat (v0.val + 64 * v1.val + 4096 * v2.val + 524288 * v3.val + 67108864 * v4.val) := by
    calc reconA v0 v1 v2 v3 v4
        = reconA (Fp.ofNat v0.val) (Fp.ofNat v1.val) (Fp.ofNat v2.val) (Fp.ofNat v3.val) (Fp.ofNat v4.val) := by
          rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]
      _ = Fp.ofNat (v0.val + 64 * v1.val + 4096 * v2.val + 524288 * v3.val + 67108864 * v4.val) := by
          unfold reconA; simp only [← ofNat_mul, ← ofNat_add]; congr 1; omega
  rw [hEq, ofNat_eq_of_lt (by omega)]
  exact ⟨rfl, hsum_lt⟩

theorem reconB_val {v0 v1 v2 v3 v4 : Fp}
    (h0 : v0.val < 128) (h1 : v1.val < 128) (h2 : v2.val < 64) (h3 : v3.val < 64) (h4 : v4.val < 64) :
    (reconB v0 v1 v2 v3 v4).val =
      v0.val + 128 * v1.val + 16384 * v2.val + 1048576 * v3.val + 67108864 * v4.val ∧
    (reconB v0 v1 v2 v3 v4).val < 2 ^ 32 := by
  have hsum_lt : v0.val + 128 * v1.val + 16384 * v2.val + 1048576 * v3.val + 67108864 * v4.val < 2 ^ 32 := by
    omega
  have hP : 2 ^ 32 < P := by decide
  have hEq : reconB v0 v1 v2 v3 v4 =
      Fp.ofNat (v0.val + 128 * v1.val + 16384 * v2.val + 1048576 * v3.val + 67108864 * v4.val) := by
    calc reconB v0 v1 v2 v3 v4
        = reconB (Fp.ofNat v0.val) (Fp.ofNat v1.val) (Fp.ofNat v2.val) (Fp.ofNat v3.val) (Fp.ofNat v4.val) := by
          rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]
      _ = Fp.ofNat (v0.val + 128 * v1.val + 16384 * v2.val + 1048576 * v3.val + 67108864 * v4.val) := by
          unfold reconB; simp only [← ofNat_mul, ← ofNat_add]; congr 1; omega
  rw [hEq, ofNat_eq_of_lt (by omega)]
  exact ⟨rfl, hsum_lt⟩

theorem reconA_xor {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Fp}
    (hx0 : x0.val < 64)  (hx1 : x1.val < 64)  (hx2 : x2.val < 128) (hx3 : x3.val < 128) (hx4 : x4.val < 64)
    (hy0 : y0.val < 64)  (hy1 : y1.val < 64)  (hy2 : y2.val < 128) (hy3 : y3.val < 128) (hy4 : y4.val < 64)
    (hz0 : z0.val = Nat.xor x0.val y0.val)
    (hz1 : z1.val = Nat.xor x1.val y1.val)
    (hz2 : z2.val = Nat.xor x2.val y2.val)
    (hz3 : z3.val = Nat.xor x3.val y3.val)
    (hz4 : z4.val = Nat.xor x4.val y4.val) :
    (reconA z0 z1 z2 z3 z4).val = xor32 (reconA x0 x1 x2 x3 x4).val (reconA y0 y1 y2 y3 y4).val := by
  have hz0' : z0.val < 64 := hz0 ▸ Nat.xor_lt_two_pow (show x0.val < 2 ^ 6 by omega) (show y0.val < 2 ^ 6 by omega)
  have hz1' : z1.val < 64 := hz1 ▸ Nat.xor_lt_two_pow (show x1.val < 2 ^ 6 by omega) (show y1.val < 2 ^ 6 by omega)
  have hz2' : z2.val < 128 := hz2 ▸ Nat.xor_lt_two_pow (show x2.val < 2 ^ 7 by omega) (show y2.val < 2 ^ 7 by omega)
  have hz3' : z3.val < 128 := hz3 ▸ Nat.xor_lt_two_pow (show x3.val < 2 ^ 7 by omega) (show y3.val < 2 ^ 7 by omega)
  have hz4' : z4.val < 64 := hz4 ▸ Nat.xor_lt_two_pow (show x4.val < 2 ^ 6 by omega) (show y4.val < 2 ^ 6 by omega)
  obtain ⟨hxV, hxLt⟩ := reconA_val hx0 hx1 hx2 hx3 hx4
  obtain ⟨hyV, hyLt⟩ := reconA_val hy0 hy1 hy2 hy3 hy4
  obtain ⟨hzV, _⟩ := reconA_val hz0' hz1' hz2' hz3' hz4'
  rw [xor32_eq_xor hxLt hyLt, hxV, hyV, hzV, hz0, hz1, hz2, hz3, hz4]
  have hf : ∀ a0 a1 a2 a3 a4 : Nat,
      a0 + 64 * a1 + 4096 * a2 + 524288 * a3 + 67108864 * a4 =
        a0 + 2 ^ 6 * (a1 + 2 ^ 6 * (a2 + 2 ^ 7 * (a3 + 2 ^ 7 * a4))) := fun _ _ _ _ _ => by omega
  rw [hf, hf, hf]
  rw [nat_xor_concat 6 _ _ _ _ (by omega) (by omega),
      nat_xor_concat 6 _ _ _ _ (by omega) (by omega),
      nat_xor_concat 7 _ _ _ _ (by omega) (by omega),
      nat_xor_concat 7 _ _ _ _ (by omega) (by omega)]

theorem reconB_xor {x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 : Fp}
    (hx0 : x0.val < 128) (hx1 : x1.val < 128) (hx2 : x2.val < 64) (hx3 : x3.val < 64) (hx4 : x4.val < 64)
    (hy0 : y0.val < 128) (hy1 : y1.val < 128) (hy2 : y2.val < 64) (hy3 : y3.val < 64) (hy4 : y4.val < 64)
    (hz0 : z0.val = Nat.xor x0.val y0.val)
    (hz1 : z1.val = Nat.xor x1.val y1.val)
    (hz2 : z2.val = Nat.xor x2.val y2.val)
    (hz3 : z3.val = Nat.xor x3.val y3.val)
    (hz4 : z4.val = Nat.xor x4.val y4.val) :
    (reconB z0 z1 z2 z3 z4).val = xor32 (reconB x0 x1 x2 x3 x4).val (reconB y0 y1 y2 y3 y4).val := by
  have hz0' : z0.val < 128 := hz0 ▸ Nat.xor_lt_two_pow (show x0.val < 2 ^ 7 by omega) (show y0.val < 2 ^ 7 by omega)
  have hz1' : z1.val < 128 := hz1 ▸ Nat.xor_lt_two_pow (show x1.val < 2 ^ 7 by omega) (show y1.val < 2 ^ 7 by omega)
  have hz2' : z2.val < 64 := hz2 ▸ Nat.xor_lt_two_pow (show x2.val < 2 ^ 6 by omega) (show y2.val < 2 ^ 6 by omega)
  have hz3' : z3.val < 64 := hz3 ▸ Nat.xor_lt_two_pow (show x3.val < 2 ^ 6 by omega) (show y3.val < 2 ^ 6 by omega)
  have hz4' : z4.val < 64 := hz4 ▸ Nat.xor_lt_two_pow (show x4.val < 2 ^ 6 by omega) (show y4.val < 2 ^ 6 by omega)
  obtain ⟨hxV, hxLt⟩ := reconB_val hx0 hx1 hx2 hx3 hx4
  obtain ⟨hyV, hyLt⟩ := reconB_val hy0 hy1 hy2 hy3 hy4
  obtain ⟨hzV, _⟩ := reconB_val hz0' hz1' hz2' hz3' hz4'
  rw [xor32_eq_xor hxLt hyLt, hxV, hyV, hzV, hz0, hz1, hz2, hz3, hz4]
  have hf : ∀ a0 a1 a2 a3 a4 : Nat,
      a0 + 128 * a1 + 16384 * a2 + 1048576 * a3 + 67108864 * a4 =
        a0 + 2 ^ 7 * (a1 + 2 ^ 7 * (a2 + 2 ^ 6 * (a3 + 2 ^ 6 * a4))) := fun _ _ _ _ _ => by omega
  rw [hf, hf, hf]
  rw [nat_xor_concat 7 _ _ _ _ (by omega) (by omega),
      nat_xor_concat 7 _ _ _ _ (by omega) (by omega),
      nat_xor_concat 6 _ _ _ _ (by omega) (by omega),
      nat_xor_concat 6 _ _ _ _ (by omega) (by omega)]

/-- Pure-kernel proof: `lo4 < 64 ∧ (lo4 XOR 48) = lo4 + 48 → lo4 < 16` (checks upper 2 bits of 6-bit limb are 0). -/
theorem lo4_lt_16_of_xor48 {a : Nat} (ha : a < 64) (h : Nat.xor a 48 = a + 48) : a < 16 :=
  (by decide : ∀ n : Fin 64, Nat.xor n.val 48 = n.val + 48 → n.val < 16) ⟨a, ha⟩ h

/-- Exact `ROTR16` theorem for Width-A `z0` using boolean split bits `rb0, rb1, rb2` and `lo4 < 16`. -/
theorem rotr16_exact {z00 z01 z02 z03 z04 rb0 rb1 rb2 : Fp}
    (h0 : z00.val < 64) (h1 : z01.val < 64) (h2 : z02.val < 128) (h3 : z03.val < 128) (h4 : z04.val < 64)
    (hb0 : rb0 * (rb0 - 1) = 0) (hb1 : rb1 * (rb1 - 1) = 0) (hb2 : rb2 * (rb2 - 1) = 0)
    (hlo : let hi3 := rb0 + rb1 * Fp.ofNat 2 + rb2 * Fp.ofNat 4
           let lo4 := z02 - hi3 * Fp.ofNat 16
           lo4.val < 64 ∧ (lo4 + Fp.ofNat 48).val = Nat.xor lo4.val 48) :
    let hi3 := rb0 + rb1 * Fp.ofNat 2 + rb2 * Fp.ofNat 4
    let lo4 := z02 - hi3 * Fp.ofNat 16
    let r16 := hi3 + z03 * Fp.ofNat 8 + z04 * Fp.ofNat 1024 + z00 * Fp.ofNat 65536 +
               z01 * Fp.ofNat 4194304 + lo4 * Fp.ofNat 268435456
    r16.val = rotr32 16 (reconA z00 z01 z02 z03 z04).val ∧ r16.val < 2 ^ 32 := by
  obtain ⟨b0, hb0'⟩ := eq_ofBool_of_bool_chk hb0
  obtain ⟨b1, hb1'⟩ := eq_ofBool_of_bool_chk hb1
  obtain ⟨b2, hb2'⟩ := eq_ofBool_of_bool_chk hb2
  subst hb0'; subst hb1'; subst hb2'
  dsimp only at hlo ⊢
  let hi3 := ofBool b0 + ofBool b1 * Fp.ofNat 2 + ofBool b2 * Fp.ofNat 4
  let lo4 := z02 - hi3 * Fp.ofNat 16
  change lo4.val < 64 ∧ (lo4 + Fp.ofNat 48).val = Nat.xor lo4.val 48 at hlo
  change (hi3 + z03 * Fp.ofNat 8 + z04 * Fp.ofNat 1024 + z00 * Fp.ofNat 65536 +
          z01 * Fp.ofNat 4194304 + lo4 * Fp.ofNat 268435456).val =
         rotr32 16 (reconA z00 z01 z02 z03 z04).val ∧ _
  have hhi3_lt : hi3.val < 8 := by
    change (ofBool b0 + ofBool b1 * Fp.ofNat 2 + ofBool b2 * Fp.ofNat 4).val < 8
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hP : 2 ^ 32 < P := by decide
  have hlo4_add : (lo4 + Fp.ofNat 48).val = lo4.val + 48 := by
    simp only [add_val, ofNat_val]
    have h48 : 48 % P = 48 := by decide
    rw [h48, Nat.mod_eq_of_lt (by omega)]
  have hlo4_lt : lo4.val < 16 := lo4_lt_16_of_xor48 hlo.1 (by rw [← hlo4_add]; exact hlo.2.symm)
  have hz02_eq : z02.val = lo4.val + 16 * hi3.val := by
    have hfp : z02 = lo4 + hi3 * Fp.ofNat 16 := (sub_add_cancel z02 (hi3 * Fp.ofNat 16)).symm
    have hmul : (hi3 * Fp.ofNat 16).val = 16 * hi3.val := by
      simp only [mul_val, ofNat_val]
      have h16 : 16 % P = 16 := by decide
      rw [h16, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    have hadd : (lo4 + hi3 * Fp.ofNat 16).val = lo4.val + 16 * hi3.val := by
      simp only [add_val, hmul]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hfp, hadd]
  obtain ⟨hzV, hzLt⟩ := reconA_val h0 h1 h2 h3 h4
  have hr16_eq :
      (hi3 + z03 * Fp.ofNat 8 + z04 * Fp.ofNat 1024 + z00 * Fp.ofNat 65536 +
       z01 * Fp.ofNat 4194304 + lo4 * Fp.ofNat 268435456) =
      Fp.ofNat (hi3.val + 8 * z03.val + 1024 * z04.val + 65536 * z00.val +
                4194304 * z01.val + 268435456 * lo4.val) := by
    calc hi3 + z03 * Fp.ofNat 8 + z04 * Fp.ofNat 1024 + z00 * Fp.ofNat 65536 +
         z01 * Fp.ofNat 4194304 + lo4 * Fp.ofNat 268435456
        = Fp.ofNat hi3.val + Fp.ofNat z03.val * Fp.ofNat 8 + Fp.ofNat z04.val * Fp.ofNat 1024 +
          Fp.ofNat z00.val * Fp.ofNat 65536 + Fp.ofNat z01.val * Fp.ofNat 4194304 +
          Fp.ofNat lo4.val * Fp.ofNat 268435456 := by
          rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]
      _ = Fp.ofNat (hi3.val + 8 * z03.val + 1024 * z04.val + 65536 * z00.val +
                    4194304 * z01.val + 268435456 * lo4.val) := by
          simp only [← ofNat_mul, ← ofNat_add]; congr 1; omega
  have hr16_lt :
      hi3.val + 8 * z03.val + 1024 * z04.val + 65536 * z00.val +
        4194304 * z01.val + 268435456 * lo4.val < 2 ^ 32 := by omega
  rw [hr16_eq, ofNat_eq_of_lt (by omega)]
  refine ⟨?_, hr16_lt⟩
  unfold rotr32; dsimp only
  rw [Nat.mod_eq_of_lt hzLt, hzV, hz02_eq]
  omega

/-- Exact `ROTR12` theorem: cyclic Width-A → Width-B limb permutation `[z1[2], z1[3], z1[4], z1[0], z1[1]]`. -/
theorem rotr12_exact {z10 z11 z12 z13 z14 : Fp}
    (h0 : z10.val < 64) (h1 : z11.val < 64) (h2 : z12.val < 128) (h3 : z13.val < 128) (h4 : z14.val < 64) :
    (reconB z12 z13 z14 z10 z11).val = rotr32 12 (reconA z10 z11 z12 z13 z14).val ∧
    (reconB z12 z13 z14 z10 z11).val < 2 ^ 32 := by
  obtain ⟨haV, haLt⟩ := reconA_val h0 h1 h2 h3 h4
  obtain ⟨hbV, hbLt⟩ := reconB_val h2 h3 h4 h0 h1
  refine ⟨?_, hbLt⟩
  rw [hbV]
  unfold rotr32; dsimp only
  rw [Nat.mod_eq_of_lt haLt, haV]
  omega

/-- Exact `ROTR8` theorem for Width-B `z2` using boolean `b8` and 6-bit `z2hi6` with `z2[1] = b8 + 2*z2hi6`. -/
theorem rotr8_exact {z20 z21 z22 z23 z24 b8 z2hi6 : Fp}
    (h0 : z20.val < 128) (h1 : z21.val < 128) (h2 : z22.val < 64) (h3 : z23.val < 64) (h4 : z24.val < 64)
    (hb8 : b8 * (b8 - 1) = 0) (hhi6 : z2hi6.val < 64)
    (hsplit : z21 - b8 - z2hi6 * Fp.ofNat 2 = 0) :
    let r8 := z2hi6 + z22 * Fp.ofNat 64 + z23 * Fp.ofNat 4096 + z24 * Fp.ofNat 262144 +
              z20 * Fp.ofNat 16777216 + b8 * Fp.ofNat 2147483648
    r8.val = rotr32 8 (reconB z20 z21 z22 z23 z24).val ∧ r8.val < 2 ^ 32 := by
  obtain ⟨bb, hbb'⟩ := eq_ofBool_of_bool_chk hb8
  subst hbb'
  have hbb_lt : (ofBool bb).val < 2 := by cases bb <;> decide
  have hP : 2 ^ 32 < P := by decide
  have hz21_eq : z21.val = (ofBool bb).val + 2 * z2hi6.val := by
    have hfp : z21 = ofBool bb + z2hi6 * Fp.ofNat 2 := by
      rw [sub_sub] at hsplit
      exact sub_eq_zero.mp hsplit
    have hmul : (z2hi6 * Fp.ofNat 2).val = 2 * z2hi6.val := by
      simp only [mul_val, ofNat_val]
      have h2 : 2 % P = 2 := by decide
      rw [h2, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [hfp, add_val, hmul, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hzV, hzLt⟩ := reconB_val h0 h1 h2 h3 h4
  have hr8_eq :
      (z2hi6 + z22 * Fp.ofNat 64 + z23 * Fp.ofNat 4096 + z24 * Fp.ofNat 262144 +
       z20 * Fp.ofNat 16777216 + ofBool bb * Fp.ofNat 2147483648) =
      Fp.ofNat (z2hi6.val + 64 * z22.val + 4096 * z23.val + 262144 * z24.val +
                16777216 * z20.val + 2147483648 * (ofBool bb).val) := by
    calc z2hi6 + z22 * Fp.ofNat 64 + z23 * Fp.ofNat 4096 + z24 * Fp.ofNat 262144 +
         z20 * Fp.ofNat 16777216 + ofBool bb * Fp.ofNat 2147483648
        = Fp.ofNat z2hi6.val + Fp.ofNat z22.val * Fp.ofNat 64 + Fp.ofNat z23.val * Fp.ofNat 4096 +
          Fp.ofNat z24.val * Fp.ofNat 262144 + Fp.ofNat z20.val * Fp.ofNat 16777216 +
          Fp.ofNat (ofBool bb).val * Fp.ofNat 2147483648 := by
          rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]
      _ = Fp.ofNat (z2hi6.val + 64 * z22.val + 4096 * z23.val + 262144 * z24.val +
                    16777216 * z20.val + 2147483648 * (ofBool bb).val) := by
          simp only [← ofNat_mul, ← ofNat_add]; congr 1; omega
  have hr8_lt :
      z2hi6.val + 64 * z22.val + 4096 * z23.val + 262144 * z24.val +
        16777216 * z20.val + 2147483648 * (ofBool bb).val < 2 ^ 32 := by omega
  dsimp only
  rw [hr8_eq, ofNat_eq_of_lt (by omega)]
  refine ⟨?_, hr8_lt⟩
  unfold rotr32; dsimp only
  rw [Nat.mod_eq_of_lt hzLt, hzV, hz21_eq]
  omega

/-- Exact `ROTR7` theorem for Width-B `z3`: cyclic shift `[z3[1], z3[2], z3[3], z3[4], z3[0]]`. -/
theorem rotr7_exact {z30 z31 z32 z33 z34 : Fp}
    (h0 : z30.val < 128) (h1 : z31.val < 128) (h2 : z32.val < 64) (h3 : z33.val < 64) (h4 : z34.val < 64) :
    let r7 := z31 + z32 * Fp.ofNat 128 + z33 * Fp.ofNat 8192 + z34 * Fp.ofNat 524288 +
              z30 * Fp.ofNat 33554432
    r7.val = rotr32 7 (reconB z30 z31 z32 z33 z34).val ∧ r7.val < 2 ^ 32 := by
  have hP : 2 ^ 32 < P := by decide
  obtain ⟨hzV, hzLt⟩ := reconB_val h0 h1 h2 h3 h4
  have hr7_eq :
      (z31 + z32 * Fp.ofNat 128 + z33 * Fp.ofNat 8192 + z34 * Fp.ofNat 524288 +
       z30 * Fp.ofNat 33554432) =
      Fp.ofNat (z31.val + 128 * z32.val + 8192 * z33.val + 524288 * z34.val + 33554432 * z30.val) := by
    calc z31 + z32 * Fp.ofNat 128 + z33 * Fp.ofNat 8192 + z34 * Fp.ofNat 524288 +
         z30 * Fp.ofNat 33554432
        = Fp.ofNat z31.val + Fp.ofNat z32.val * Fp.ofNat 128 + Fp.ofNat z33.val * Fp.ofNat 8192 +
          Fp.ofNat z34.val * Fp.ofNat 524288 + Fp.ofNat z30.val * Fp.ofNat 33554432 := by
          rw [ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq, ofNat_val_eq]
      _ = Fp.ofNat (z31.val + 128 * z32.val + 8192 * z33.val + 524288 * z34.val + 33554432 * z30.val) := by
          simp only [← ofNat_mul, ← ofNat_add]; congr 1; omega
  have hr7_lt :
      z31.val + 128 * z32.val + 8192 * z33.val + 524288 * z34.val + 33554432 * z30.val < 2 ^ 32 := by
    omega
  dsimp only
  rw [hr7_eq, ofNat_eq_of_lt (by omega)]
  refine ⟨?_, hr7_lt⟩
  unfold rotr32; dsimp only
  rw [Nat.mod_eq_of_lt hzLt, hzV]
  omega

/-- Signed-residue extraction map for arbitrary Goldilocks field elements `x : Fp`:
    maps the unique signed representative of `x` in `[-2*2^32 + 2, 3*2^32 - 1]` to its
    canonical residue in `[0, 2^32 - 1]`. Agrees identically with `x.val` whenever `x.val < 2^32`. -/
def signedResidue (x : Fp) : Int :=
  if x.val < 3 * 2 ^ 32 then (x.val : Int) else (x.val : Int) - (P : Int)

def extractWord (x : Fp) : Nat :=
  (signedResidue x % (2 ^ 32 : Int)).toNat

theorem extractWord_lt (x : Fp) : extractWord x < 2 ^ 32 := by
  unfold extractWord
  have hnn : 0 ≤ signedResidue x % (2 ^ 32 : Int) :=
    Int.emod_nonneg _ (by decide : (2 ^ 32 : Int) ≠ 0)
  have hlt : signedResidue x % (2 ^ 32 : Int) < (2 ^ 32 : Int) :=
    Int.emod_lt_of_pos _ (by decide : (0 : Int) < (2 ^ 32 : Int))
  omega

theorem extractWord_of_lt {x : Fp} (hx : x.val < 2 ^ 32) : extractWord x = x.val := by
  unfold extractWord signedResidue
  have h3 : x.val < 3 * 2 ^ 32 := by omega
  rw [ite_eq_left h3]
  have hcast : ((x.val : Int) % (2 ^ 32 : Int)) = ((x.val % 2 ^ 32 : Nat) : Int) :=
    (Int.natCast_emod x.val (2 ^ 32)).symm
  rw [hcast, Nat.mod_eq_of_lt hx]
  rfl

/-- Exact 2-operand carry lemma (`k1`, `k3`): `k ∈ {0, 1}` with `< 2^32` operands forces
    `out = (a + b) mod 2^32` with zero Goldilocks wraparound. -/
theorem carry2_exact {a b out : Fp}
    (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) (hout : out.val < 2 ^ 32)
    (hk : let k := (a + b - out) * INV_2_32; k * (k - 1) = 0) :
    out.val = add32 a.val b.val := by
  dsimp only at hk
  let k := (a + b - out) * INV_2_32
  change k * (k - 1) = 0 at hk
  have hmul : a + b = out + Fp.ofNat (2 ^ 32) * k := by
    have h1 : Fp.ofNat (2 ^ 32) * k = a + b - out := by
      dsimp only [k]
      rw [mul_comm, mul_assoc, mul_comm INV_2_32, mul_2_32_inv, mul_one]
    rw [h1, add_comm out, sub_add_cancel]
  have hP : 2 * 2 ^ 32 < P := by decide
  rcases (bool_constraint_iff k).mp hk with hk0 | hk1
  · rw [hk0, mul_zero, add_zero] at hmul
    have hv : a.val + b.val = out.val := by
      have := congrArg Fp.val hmul
      simp only [add_val] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact this
    unfold add32; rw [hv, Nat.mod_eq_of_lt hout]
  · rw [hk1, mul_one] at hmul
    have hv : a.val + b.val = out.val + 2 ^ 32 := by
      have := congrArg Fp.val hmul
      simp only [add_val, ofNat_val] at this
      have h232 : 2 ^ 32 % P = 2 ^ 32 := by decide
      rw [h232, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    unfold add32; rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt hout]

/-- **Signed-Residue Message-Word Extraction Theorem (`k0`, `k2`):**
    For any `a, b, out < 2^32` and ANY field element `m : Fp`, if
    `k = (a + b + m - out) * INV_2_32` satisfies `k * (k - 1) * (k - 2) = 0` in Goldilocks `Fp`,
    then `out.val = add32 (add32 a.val b.val) (extractWord m)`!
    Works uniformly for valid 32-bit words, positive overflow (`[2^32, 3*2^32-1]`), AND negative
    wraparound (`[P - 2*2^32 + 2, P - 1]`) despite `P ≡ 1 (mod 2^32)`. -/
theorem carry3_extract {a b m out : Fp}
    (ha : a.val < 2 ^ 32) (hb : b.val < 2 ^ 32) (hout : out.val < 2 ^ 32)
    (hk : let k := (a + b + m - out) * INV_2_32; k * (k - 1) * (k - 2) = 0) :
    out.val = add32 (add32 a.val b.val) (extractWord m) := by
  dsimp only at hk
  let k := (a + b + m - out) * INV_2_32
  change k * (k - 1) * (k - 2) = 0 at hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
    rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hk
    rcases hk with (h0 | h1) | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hk_lt : k.val ≤ 2 := by
    rcases hk_cases with h | h | h <;> rw [h] <;> decide
  have hmul : a + b + m = out + Fp.ofNat (2 ^ 32) * k := by
    have h1 : Fp.ofNat (2 ^ 32) * k = a + b + m - out := by
      dsimp only [k]
      rw [mul_comm, mul_assoc, mul_comm INV_2_32, mul_2_32_inv, mul_one]
    rw [h1, add_comm out, sub_add_cancel]
  have hP : 5 * 2 ^ 32 < P := by decide
  have h232 : 2 ^ 32 % P = 2 ^ 32 := by decide
  have hval := congrArg Fp.val hmul
  simp only [add_val, mul_val, ofNat_val, h232] at hval
  have hmk : 2 ^ 32 * k.val < P := by omega
  rw [Nat.mod_eq_of_lt (by omega : a.val + b.val < P),
      Nat.mod_eq_of_lt hmk,
      Nat.mod_eq_of_lt (by omega : out.val + 2 ^ 32 * k.val < P)] at hval
  have hm_lt := m.lt
  -- Exact integer identity `signedResidue m = out + 2^32 * k - a - b`
  have hres : signedResidue m = (out.val : Int) + (2 ^ 32 : Int) * (k.val : Int) - (a.val : Int) - (b.val : Int) := by
    unfold signedResidue
    by_cases hwrap : a.val + b.val + m.val < P
    · rw [Nat.mod_eq_of_lt hwrap] at hval
      have hm3 : m.val < 3 * 2 ^ 32 := by omega
      rw [ite_eq_left hm3]; omega
    · have hlt2P : a.val + b.val + m.val < 2 * P := by omega
      have hmod : (a.val + b.val + m.val) % P = a.val + b.val + m.val - P := by
        have h1 : a.val + b.val + m.val = P + (a.val + b.val + m.val - P) := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      have hm_ge : ¬ (m.val < 3 * 2 ^ 32) := by omega
      rw [ite_eq_right hm_ge]; omega
  -- Take `% 2^32` on both sides of `a + b + signedResidue m = out + 2^32 * k`
  have hmodZ : ((a.val : Int) + (b.val : Int) + signedResidue m) % (2 ^ 32 : Int) = (out.val : Int) := by
    have hsum : (a.val : Int) + (b.val : Int) + signedResidue m =
        (out.val : Int) + (k.val : Int) * (2 ^ 32 : Int) := by
      rw [hres]; omega
    rw [hsum, Int.add_mul_emod_self_right]
    have hcast : ((out.val : Int) % (2 ^ 32 : Int)) = ((out.val % 2 ^ 32 : Nat) : Int) :=
      (Int.natCast_emod out.val (2 ^ 32)).symm
    rw [hcast, Nat.mod_eq_of_lt hout]
  have hEW : (extractWord m : Int) = signedResidue m % (2 ^ 32 : Int) := by
    unfold extractWord
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (2 ^ 32 : Int) ≠ 0))
  have hnatZ : (((a.val + b.val) % 2 ^ 32 + extractWord m) % 2 ^ 32 : Nat) = out.val := by
    have h232I : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := rfl
    have h1 : ((((a.val + b.val) % 2 ^ 32 + extractWord m) % 2 ^ 32 : Nat) : Int) = (out.val : Int) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.natCast_add, hEW, h232I]
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
      exact hmodZ
    exact Int.ofNat.inj h1
  exact hnatZ.symm

/-! ## 2. Analytic Row Coordinates (`RowCoordsV2`) & Boolean-Hypercube Selectors -/

/-- Exact 11-bit row coordinates for `row : Fin 2048` (LSB-first: `x[0..10]`). -/
def rowBits (row : Fin 2048) (b : Fin 11) : Fp :=
  Fp.ofBool ((row.val / 2 ^ b.val) % 2 == 1)

def eq2Table (x0 x1 : Fp) : Fin 4 → Fp
  | ⟨0, _⟩ => (1 - x0) * (1 - x1)
  | ⟨1, _⟩ => x0 * (1 - x1)
  | ⟨2, _⟩ => (1 - x0) * x1
  | ⟨_, _⟩ => x0 * x1

def eq3Table (x0 x1 x2 : Fp) : Fin 8 → Fp :=
  let e2 := eq2Table x0 x1
  fun i => if h : i.val < 4 then e2 ⟨i.val, h⟩ * (1 - x2) else e2 ⟨i.val - 4, by omega⟩ * x2

/-- Exact analytic row-coordinate bundle matching `RowCoordsV2` in `blake3_m2_v2.rs`. -/
structure RowCoordsV2 where
  x : Fin 11 → Fp
  eq2 : Fin 4 → Fp
  eqG : Fin 8 → Fp
  eqR : Fin 8 → Fp
  isT6 : Fp
  isT7 : Fp
  isAct : Fp
  isC0 : Fp
  isC1 : Fp
  isC21 : Fp
  isC4_7 : Fp
  isFinMuxComp : Fp
  r7 : Fp
  isG : Fp
  isIv : Fp
  isStateRd : Fp
  isFin : Fp
  isFin0 : Fp
  is60_63 : Fp
  cVal : Fp
  i2_2 : Fp
  epIn : Fp
  epOut : Fp
  ia : Fp
  ib : Fp
  ic : Fp
  id : Fp
  imx : Fp
  imy : Fp
  ivA : Fp
  ivB : Fp
  ivDBase : Fp

/-- Exact analytic evaluator matching `eval_row_coords_v2` in `blake3_m2_v2.rs`. -/
def evalRowCoordsV2 (x : Fin 11 → Fp) : RowCoordsV2 :=
  let x0 := x ⟨0, by decide⟩;  let x1 := x ⟨1, by decide⟩;  let x2 := x ⟨2, by decide⟩
  let x3 := x ⟨3, by decide⟩;  let x4 := x ⟨4, by decide⟩;  let x5 := x ⟨5, by decide⟩
  let x6 := x ⟨6, by decide⟩;  let x7 := x ⟨7, by decide⟩;  let x8 := x ⟨8, by decide⟩
  let x9 := x ⟨9, by decide⟩;  let x10 := x ⟨10, by decide⟩
  let o2 := 1 - x2; let o6 := 1 - x6; let o7 := 1 - x7
  let o8 := 1 - x8; let o9 := 1 - x9; let o10 := 1 - x10
  let eq2 := eq2Table x0 x1
  let eqG := eq3Table x0 x1 x2
  let eqR := eq3Table x3 x4 x5
  let isT7 := x10 * x9
  let isT6 := x10 * o9 * x8 * x7
  let isAct := 1 - isT7 - isT6
  let o9_o10 := o9 * o10
  let o7_o8_o9_o10 := o7 * o8 * o9_o10
  let isC0 := o6 * o7_o8_o9_o10
  let isC1 := x6 * o7_o8_o9_o10
  let isC21 := x6 * o7 * x8 * o9 * x10
  let isC4_7 := o9_o10 * x8
  let isFinMuxComp := isAct - isC1 - isC21
  let r7 := eqR ⟨7, by decide⟩
  let isG := 1 - r7
  let isIv := eqR ⟨0, by decide⟩ * o2
  let isStateRd := isG - isIv
  let isFin := r7 * o2
  let isFin0 := isFin * eq2 ⟨0, by decide⟩
  let is60_63 := r7 * x2
  let cVal := x6 + x7 * Fp.ofNat 2 + x8 * Fp.ofNat 4 + x9 * Fp.ofNat 8 + x10 * Fp.ofNat 16
  let i2_2 := x0 * Fp.ofNat 2 + x1 * Fp.ofNat 4
  let epIn := x2 + x3 * Fp.ofNat 2 + x4 * Fp.ofNat 4 + x5 * Fp.ofNat 8
  let epOut := epIn + 1
  let linG (k : Fin 4) : Fp :=
    (List.finRange 8).foldl (fun acc g => acc + eqG g * Fp.ofNat (G_INDICES g k).val) 0
  let ia := linG ⟨0, by decide⟩
  let ib := linG ⟨1, by decide⟩
  let ic := linG ⟨2, by decide⟩
  let id := linG ⟨3, by decide⟩
  let linMsg (side : Fin 2) : Fp :=
    (List.finRange 7).foldl (fun acc r =>
      let sr := (List.finRange 8).foldl
        (fun a g => a + eqG g * Fp.ofNat (MSG_SCHED r g side).val) 0
      acc + eqR ⟨r.val, by omega⟩ * sr) 0
  let imx := linMsg ⟨0, by decide⟩
  let imy := linMsg ⟨1, by decide⟩
  let ivA := (List.finRange 4).foldl (fun acc i => acc + eq2 i * Fp.ofNat (BLAKE3_IV ⟨i.val, by omega⟩)) 0
  let ivB := (List.finRange 4).foldl (fun acc i => acc + eq2 i * Fp.ofNat (BLAKE3_IV ⟨4 + i.val, by omega⟩)) 0
  let ivDBase := eq2 ⟨2, by decide⟩ * Fp.ofNat 64 + eq2 ⟨3, by decide⟩ * Fp.ofNat 0x0B
  { x, eq2, eqG, eqR, isT6, isT7, isAct, isC0, isC1, isC21, isC4_7, isFinMuxComp,
    r7, isG, isIv, isStateRd, isFin, isFin0, is60_63, cVal, i2_2, epIn, epOut,
    ia, ib, ic, id, imx, imy, ivA, ivB, ivDBase }

/-- Compact row-decomposition coordinates `(c, loc)` (`row = 64 * c + loc`). -/
def rowComp (row : Fin 2048) : Fin 32 := ⟨row.val / 64, by omega⟩
def rowLocal (row : Fin 2048) : Fin 64 := ⟨row.val % 64, by omega⟩

/-- Helper to construct a `Fin 2048` row from compression `c : Fin 32` and local row `loc : Fin 64`. -/
def mkRow (c : Fin 32) (loc : Fin 64) : Fin 2048 := ⟨64 * c.val + loc.val, by omega⟩

theorem mkRow_comp (c : Fin 32) (loc : Fin 64) : rowComp (mkRow c loc) = c := by
  ext; simp [rowComp, mkRow]; omega

theorem mkRow_local (c : Fin 32) (loc : Fin 64) : rowLocal (mkRow c loc) = loc := by
  ext; simp [rowLocal, mkRow]

theorem mkRow_eta (row : Fin 2048) : mkRow (rowComp row) (rowLocal row) = row := by
  ext; simp [mkRow, rowComp, rowLocal]; omega

/-- Pure-kernel evaluation of `eq2`, `eqG`, `eqR` and local-row selectors (depends only on `loc : Fin 64`!). -/
private def locBits (loc : Fin 64) (b : Fin 6) : Fp :=
  Fp.ofBool ((loc.val / 2 ^ b.val) % 2 == 1)

private def compBits (c : Fin 32) (b : Fin 5) : Fp :=
  Fp.ofBool ((c.val / 2 ^ b.val) % 2 == 1)

private theorem rowBits_lo (c : Fin 32) (loc : Fin 64) (b : Nat) (hb : b < 6) :
    rowBits (mkRow c loc) ⟨b, by omega⟩ = locBits loc ⟨b, hb⟩ := by
  unfold rowBits locBits mkRow
  congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem rowBits_hi (c : Fin 32) (loc : Fin 64) (b : Nat) (hb : b < 5) :
    rowBits (mkRow c loc) ⟨6 + b, by omega⟩ = compBits c ⟨b, hb⟩ := by
  unfold rowBits compBits mkRow
  congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exact boolean-hypercube evaluation of ALL compression-indexed selectors on `row = mkRow c loc`. -/
theorem evalRowCoordsV2_comp (c : Fin 32) (loc : Fin 64) :
    let rc := evalRowCoordsV2 (rowBits (mkRow c loc))
    rc.isT7 = Fp.ofBool (24 ≤ c.val) ∧
    rc.isT6 = Fp.ofBool (c.val = 22 ∨ c.val = 23) ∧
    rc.isAct = Fp.ofBool (c.val < 22) ∧
    rc.isC0 = Fp.ofBool (c.val = 0) ∧
    rc.isC1 = Fp.ofBool (c.val = 1) ∧
    rc.isC21 = Fp.ofBool (c.val = 21) ∧
    rc.isC4_7 = Fp.ofBool (4 ≤ c.val ∧ c.val ≤ 7) ∧
    rc.isFinMuxComp = Fp.ofBool (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) ∧
    rc.cVal = Fp.ofNat c.val := by
  have h6  := rowBits_hi c loc 0 (by decide)
  have h7  := rowBits_hi c loc 1 (by decide)
  have h8  := rowBits_hi c loc 2 (by decide)
  have h9  := rowBits_hi c loc 3 (by decide)
  have h10 := rowBits_hi c loc 4 (by decide)
  dsimp only [evalRowCoordsV2]
  rw [h6, h7, h8, h9, h10]
  clear h6 h7 h8 h9 h10 loc
  revert c
  decide

/-- Exact boolean-hypercube evaluation of ALL local-row selectors on `row = mkRow c loc`. -/
theorem evalRowCoordsV2_local (c : Fin 32) (loc : Fin 64) :
    let rc := evalRowCoordsV2 (rowBits (mkRow c loc))
    (∀ i : Fin 4, rc.eq2 i = Fp.ofBool (loc.val % 4 = i.val)) ∧
    (∀ g : Fin 8, rc.eqG g = Fp.ofBool (loc.val % 8 = g.val)) ∧
    (∀ r : Fin 8, rc.eqR r = Fp.ofBool (loc.val / 8 = r.val)) ∧
    rc.r7 = Fp.ofBool (56 ≤ loc.val) ∧
    rc.isG = Fp.ofBool (loc.val < 56) ∧
    rc.isIv = Fp.ofBool (loc.val < 4) ∧
    rc.isStateRd = Fp.ofBool (4 ≤ loc.val ∧ loc.val < 56) ∧
    rc.isFin = Fp.ofBool (56 ≤ loc.val ∧ loc.val < 60) ∧
    rc.isFin0 = Fp.ofBool (loc.val = 56) ∧
    rc.is60_63 = Fp.ofBool (60 ≤ loc.val) ∧
    rc.i2_2 = Fp.ofNat (2 * (loc.val % 4)) ∧
    rc.epIn = Fp.ofNat (loc.val / 4) ∧
    rc.epOut = Fp.ofNat (loc.val / 4 + 1) ∧
    rc.ia = Fp.ofNat (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩).val ∧
    rc.ib = Fp.ofNat (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩).val ∧
    rc.ic = Fp.ofNat (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨2, by decide⟩).val ∧
    rc.id = Fp.ofNat (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩).val ∧
    rc.imx = (if h : loc.val < 56 then Fp.ofNat (MSG_SCHED ⟨loc.val / 8, by omega⟩ ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩).val else 0) ∧
    rc.imy = (if h : loc.val < 56 then Fp.ofNat (MSG_SCHED ⟨loc.val / 8, by omega⟩ ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩).val else 0) ∧
    rc.ivA = Fp.ofNat (BLAKE3_IV ⟨loc.val % 4, by omega⟩) ∧
    rc.ivB = Fp.ofNat (BLAKE3_IV ⟨4 + loc.val % 4, by omega⟩) ∧
    rc.ivDBase = Fp.ofNat (match loc.val % 4 with | 2 => 64 | 3 => 0x0B | _ => 0) := by
  have h0 := rowBits_lo c loc 0 (by decide)
  have h1 := rowBits_lo c loc 1 (by decide)
  have h2 := rowBits_lo c loc 2 (by decide)
  have h3 := rowBits_lo c loc 3 (by decide)
  have h4 := rowBits_lo c loc 4 (by decide)
  have h5 := rowBits_lo c loc 5 (by decide)
  dsimp only [evalRowCoordsV2]
  rw [h0, h1, h2, h3, h4, h5]
  clear h0 h1 h2 h3 h4 h5 c
  revert loc
  decide

/-! ## 3. Exact 29 AIR Constraints (`whir-m2-blake3-v2`) -/

/-- All 29 `whir-m2-blake3-v2` AIR constraints at `(rc, col)` against public `(pubRoot, pubNf)`
    (exact 1-to-1 mirror of `eval_m2_v2_air` in `blake3_m2_v2.rs` and `air_v2.mjs`). -/
def m2V2AirConstraints (rc : RowCoordsV2) (col : Fin 64 → Fp)
    (pubRoot pubNf : Fin 8 → Nat) : List Fp :=
  let c (i : Nat) (h : i < 64 := by decide) : Fp := col ⟨i, h⟩
  let dIn  := reconA (c 0)  (c 1)  (c 2)  (c 3)  (c 4)
  let a1   := reconA (c 5)  (c 6)  (c 7)  (c 8)  (c 9)
  let outE := reconA (c 10) (c 11) (c 12) (c 13) (c 14)
  let bIn  := reconA (c 15) (c 16) (c 17) (c 18) (c 19)
  let c1   := reconA (c 20) (c 21) (c 22) (c 23) (c 24)
  let outO := reconA (c 25) (c 26) (c 27) (c 28) (c 29)
  let d1   := reconB (c 30) (c 31) (c 32) (c 33) (c 34)
  let a2   := reconB (c 35) (c 36) (c 37) (c 38) (c 39)
  let c2   := reconB (c 45) (c 46) (c 47) (c 48) (c 49)
  let b1   := reconB (c 27) (c 28) (c 29) (c 25) (c 26)
  let aIn  := c 55; let cIn  := c 56; let mx   := c 57; let my := c 58
  let rb0  := c 59; let rb1  := c 60; let rb2  := c 61
  let b8   := c 62; let z2hi6 := c 63
  let hi3  := rb0 + rb1 * Fp.ofNat 2 + rb2 * Fp.ofNat 4
  let lo4  := c 12 - hi3 * Fp.ofNat 16
  let r16Z0 := hi3 + c 13 * Fp.ofNat 8 + c 14 * Fp.ofNat 1024 + c 10 * Fp.ofNat 65536 +
               c 11 * Fp.ofNat 4194304 + lo4 * Fp.ofNat 268435456
  let r8Z2  := z2hi6 + c 42 * Fp.ofNat 64 + c 43 * Fp.ofNat 4096 + c 44 * Fp.ofNat 262144 +
               c 40 * Fp.ofNat 16777216 + b8 * Fp.ofNat 2147483648
  let k0 := (aIn + bIn + mx - a1) * INV_2_32
  let k1 := (cIn + d1 - c1) * INV_2_32
  let k2 := (a1 + b1 + my - a2) * INV_2_32
  let k3 := (c1 + r8Z2 - c2) * INV_2_32
  let ac     := rc.isAct
  let acG    := ac * rc.isG
  let acIv   := ac * rc.isIv
  let acFin  := ac * rc.isFin
  let finMux := rc.isFinMuxComp * rc.isFin
  let dir    := b8
  let omDir  := 1 - dir
  let sibE   := c 30
  let sibO   := c 31
  let leftEMux  := omDir * outE + dir * sibE
  let rightEMux := dir * outE + omDir * sibE
  let leftOMux  := omDir * outO + dir * sibO
  let rightOMux := dir * outO + omDir * sibO
  let nfE := (List.finRange 4).foldl (fun acc i => acc + rc.eq2 i * Fp.ofNat (pubNf ⟨2 * i.val, by omega⟩)) 0
  let nfO := (List.finRange 4).foldl (fun acc i => acc + rc.eq2 i * Fp.ofNat (pubNf ⟨2 * i.val + 1, by omega⟩)) 0
  let rtE := (List.finRange 4).foldl (fun acc i => acc + rc.eq2 i * Fp.ofNat (pubRoot ⟨2 * i.val, by omega⟩)) 0
  let rtO := (List.finRange 4).foldl (fun acc i => acc + rc.eq2 i * Fp.ofNat (pubRoot ⟨2 * i.val + 1, by omega⟩)) 0
  let flagDelta := rc.eq2 ⟨3, by decide⟩ * (rc.isC0 * Fp.ofNat 0x20 + rc.isC1 * Fp.ofNat 0x40)
  [ -- 0..3: inline carry range checks
    acG * k0 * (k0 - 1) * (k0 - Fp.ofNat 2),
    acG * k1 * (k1 - 1),
    acG * k2 * (k2 - 1) * (k2 - Fp.ofNat 2),
    acG * k3 * (k3 - 1),
    -- 4..7: ROTR16 bit booleans + exact link d1 == r16(z0)
    acG * rb0 * (rb0 - 1),
    acG * rb1 * (rb1 - 1),
    acG * rb2 * (rb2 - 1),
    acG * (d1 - r16Z0),
    -- 8..9: b8/dir boolean + ROTR8 split col[41] == b8 + 2*z2hi6
    ac * (rc.isG + rc.isFin) * b8 * (b8 - 1),
    acG * (c 41 - b8 - z2hi6 * Fp.ofNat 2),
    -- 10..13: direct analytic BLAKE3_IV on local 0..3
    acIv * (aIn - rc.ivA),
    acIv * (bIn - rc.ivB),
    acIv * (cIn - rc.ivA),
    rc.isIv * (ac * (dIn - rc.ivDBase) - flagDelta),
    -- 14..16: fin State-Read bindings + dir broadcast binding
    acFin * (aIn - a1),
    acFin * (cIn - c1),
    acFin * (a2 - dir),
    -- 17..20: Merkle L/R mux on fin (c = 0, 2..20)
    finMux * (mx - leftEMux),
    finMux * (my - rightEMux),
    finMux * (c 42 - leftOMux),
    finMux * (c 43 - rightOMux),
    -- 21..24: c=0 cm handoff (fin) + c=0 sk handoff (local 60..63)
    rc.isC0 * rc.isFin * (c 44 - outE),
    rc.isC0 * rc.isFin * (c 52 - outO),
    rc.isC0 * rc.is60_63 * (c 44 - mx),
    rc.isC0 * rc.is60_63 * (c 52 - c 42),
    -- 25..28: PUBLIC NF (c=1 fin) & PUBLIC ROOT (c=21 fin)
    rc.isC1 * rc.isFin * (outE - nfE),
    rc.isC1 * rc.isFin * (outO - nfO),
    rc.isC21 * rc.isFin * (outE - rtE),
    rc.isC21 * rc.isFin * (outO - rtO) ]

theorem m2V2AirConstraints_length (rc : RowCoordsV2) (col : Fin 64 → Fp)
    (pubRoot pubNf : Fin 8 → Nat) :
    (m2V2AirConstraints rc col pubRoot pubNf).length = 29 := rfl

/-- Complete Horner `eval_m2_v2_air` evaluation (reverse Horner matching `blake3_m2_v2.rs`). -/
def evalM2V2Air (rc : RowCoordsV2) (col : Fin 64 → Fp)
    (pubRoot pubNf : Fin 8 → Nat) (alpha : Fp) : Fp :=
  horner alpha (m2V2AirConstraints rc col pubRoot pubNf).reverse

theorem evalM2V2Air_zero_of_satisfied (rc : RowCoordsV2) (col : Fin 64 → Fp)
    (pubRoot pubNf : Fin 8 → Nat) (alpha : Fp)
    (h : ∀ c ∈ m2V2AirConstraints rc col pubRoot pubNf, c = 0) :
    evalM2V2Air rc col pubRoot pubNf alpha = 0 :=
  horner_all_zero alpha _ (fun c hc => h c (List.mem_reverse.mp hc))

/-! ## 4. Exact 32 LogUp Slots & Analytic `T_XOR6`/`T_XOR7` Table Verification -/

/-- Canonical 5-field LogUp tuple `(tag, t1, t2, t3, t4)` (`t4 = 0` for 4-field `enc4`). -/
abbrev LogUpTuple := Fp × Fp × Fp × Fp × Fp

def enc4T (t0 t1 t2 t3 : Fp) : LogUpTuple := (t0, t1, t2, t3, 0)
def enc5T (t0 t1 t2 t3 t4 : Fp) : LogUpTuple := (t0, t1, t2, t3, t4)

/-- Polynomial fingerprint of a `LogUpTuple` at random challenges `(gamma, beta)`. -/
def evalTupleFP (gamma beta : Fp) (t : LogUpTuple) : Fp :=
  let b2 := beta * beta; let b3 := b2 * beta; let b4 := b3 * beta
  gamma + t.1 + beta * t.2.1 + b2 * t.2.2.1 + b3 * t.2.2.2.1 + b4 * t.2.2.2.2

/-- Exact factored `T_XOR6` + `T_XOR7` binary-subset-sum table denominator `t_tbl[s]`
    matching `eval_m2_v2_leaf_groups` in `blake3_m2_v2.rs`. -/
def evalTableSlot (x : Fin 11 → Fp) (s : Fin 32) (gamma beta : Fp) : Fp :=
  let rc := evalRowCoordsV2 x
  let b2 := beta * beta; let b3 := b2 * beta
  let enc4 (t0 t1 t2 t3 : Fp) : Fp := gamma + t0 + beta * t1 + b2 * t2 + b3 * t3
  let x0 := x ⟨0, by decide⟩; let x1 := x ⟨1, by decide⟩; let x2 := x ⟨2, by decide⟩
  let x3 := x ⟨3, by decide⟩; let x4 := x ⟨4, by decide⟩; let x5 := x ⟨5, by decide⟩
  let x6 := x ⟨6, by decide⟩; let x7 := x ⟨7, by decide⟩; let x8 := x ⟨8, by decide⟩
  let xorB (a b : Fp) : Fp := a + b - a * b * Fp.ofNat 2
  let a6Lo5 := x1 + x2 * Fp.ofNat 2 + x3 * Fp.ofNat 4 + x4 * Fp.ofNat 8 + x5 * Fp.ofNat 16
  let a6 := a6Lo5 + x6 * Fp.ofNat 32
  let d6Base := enc4 TAG_XOR6 a6 (x0 * Fp.ofNat 32) (a6Lo5 + xorB x6 x0 * Fp.ofNat 32)
  let a7Lo5 := x2 + x3 * Fp.ofNat 2 + x4 * Fp.ofNat 4 + x5 * Fp.ofNat 8 + x6 * Fp.ofNat 16
  let a7 := a7Lo5 + x7 * Fp.ofNat 32 + x8 * Fp.ofNat 64
  let d7Base := enc4 TAG_XOR7 a7 (x0 * Fp.ofNat 32 + x1 * Fp.ofNat 64)
    (a7Lo5 + xorB x7 x0 * Fp.ofNat 32 + xorB x8 x1 * Fp.ofNat 64)
  let tBase := rc.isT6 * d6Base + rc.isT7 * d7Base
  let delta (k : Fin 5) : Fp :=
    let powK := Fp.ofNat (2 ^ k.val)
    let xk6 := x ⟨k.val + 1, by omega⟩
    let xk7 := x ⟨k.val + 2, by omega⟩
    let d6k := (b2 + b3 * (1 - xk6 * Fp.ofNat 2)) * powK
    let d7k := (b2 + b3 * (1 - xk7 * Fp.ofNat 2)) * powK
    rc.isT6 * d6k + rc.isT7 * d7k
  (List.finRange 5).foldl
    (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + delta k else acc) tBase

/-- Canonical `T_XOR6` / `T_XOR7` table tuple on row `row = mkRow c loc`, slot `s`. -/
def tableSlotTuple (c : Fin 32) (loc : Fin 64) (s : Fin 32) : LogUpTuple :=
  if c.val = 22 ∨ c.val = 23 then
    let rowIdx6 := (c.val - 22) * 64 + loc.val
    let a6 := rowIdx6 / 2
    let b6 := s.val + 32 * (rowIdx6 % 2)
    enc4T TAG_XOR6 (Fp.ofNat a6) (Fp.ofNat b6) (Fp.ofNat (Nat.xor a6 b6))
  else
    let rowIdx7 := (c.val - 24) * 64 + loc.val
    let a7 := rowIdx7 / 4
    let b7 := s.val + 32 * (rowIdx7 % 4)
    enc4T TAG_XOR7 (Fp.ofNat a7) (Fp.ofNat b7) (Fp.ofNat (Nat.xor a7 b7))

private theorem xor_lo5_eq_sum (a : Fin 32) (s : Fin 32) :
    Fp.ofNat (Nat.xor a.val s.val) =
      Fp.ofNat a.val +
      (List.finRange 5).foldl
        (fun acc k =>
          if (s.val / 2 ^ k.val) % 2 = 1 then
            acc + (1 - Fp.ofBool ((a.val / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2) * Fp.ofNat (2 ^ k.val)
          else acc) 0 := by
  revert a s
  decide

private theorem sum_pow2_bits (s : Fin 32) :
    (List.finRange 5).foldl
      (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + Fp.ofNat (2 ^ k.val) else acc) 0 =
      Fp.ofNat s.val := by
  revert s; decide

private theorem t6_bits_helper (cOff : Fin 2) (loc : Fin 64) :
    let c : Fin 32 := ⟨22 + cOff.val, by omega⟩
    let rowIdx6 := cOff.val * 64 + loc.val
    let a6 := rowIdx6 / 2
    (locBits loc ⟨1, by decide⟩ + locBits loc ⟨2, by decide⟩ * Fp.ofNat 2 +
     locBits loc ⟨3, by decide⟩ * Fp.ofNat 4 + locBits loc ⟨4, by decide⟩ * Fp.ofNat 8 +
     locBits loc ⟨5, by decide⟩ * Fp.ofNat 16 = Fp.ofNat (a6 % 32)) ∧
    (Fp.ofNat (a6 % 32) + compBits c ⟨0, by decide⟩ * Fp.ofNat 32 = Fp.ofNat a6) ∧
    (locBits loc ⟨0, by decide⟩ * Fp.ofNat 32 = Fp.ofNat (32 * (rowIdx6 % 2))) ∧
    ((compBits c ⟨0, by decide⟩ + locBits loc ⟨0, by decide⟩ -
      compBits c ⟨0, by decide⟩ * locBits loc ⟨0, by decide⟩ * Fp.ofNat 2) * Fp.ofNat 32 =
     Fp.ofNat (32 * Nat.xor (a6 / 32) (rowIdx6 % 2))) := by
  revert cOff loc; decide

private theorem t7_bits_helper (cOff : Fin 8) (loc : Fin 64) :
    let c : Fin 32 := ⟨24 + cOff.val, by omega⟩
    let rowIdx7 := cOff.val * 64 + loc.val
    let a7 := rowIdx7 / 4
    (locBits loc ⟨2, by decide⟩ + locBits loc ⟨3, by decide⟩ * Fp.ofNat 2 +
     locBits loc ⟨4, by decide⟩ * Fp.ofNat 4 + locBits loc ⟨5, by decide⟩ * Fp.ofNat 8 +
     compBits c ⟨0, by decide⟩ * Fp.ofNat 16 = Fp.ofNat (a7 % 32)) ∧
    (Fp.ofNat (a7 % 32) + compBits c ⟨1, by decide⟩ * Fp.ofNat 32 +
     compBits c ⟨2, by decide⟩ * Fp.ofNat 64 = Fp.ofNat a7) ∧
    (locBits loc ⟨0, by decide⟩ * Fp.ofNat 32 +
     locBits loc ⟨1, by decide⟩ * Fp.ofNat 64 = Fp.ofNat (32 * (rowIdx7 % 4))) ∧
    ((compBits c ⟨1, by decide⟩ + locBits loc ⟨0, by decide⟩ -
        compBits c ⟨1, by decide⟩ * locBits loc ⟨0, by decide⟩ * Fp.ofNat 2) * Fp.ofNat 32 +
     (compBits c ⟨2, by decide⟩ + locBits loc ⟨1, by decide⟩ -
        compBits c ⟨2, by decide⟩ * locBits loc ⟨1, by decide⟩ * Fp.ofNat 2) * Fp.ofNat 64 =
     Fp.ofNat (32 * Nat.xor (a7 / 32) (rowIdx7 % 4))) := by
  revert cOff loc; decide

/-- **Exact Factored Table Evaluation Theorem:**
    On all 2,048 rows and 32 slots, the binary-subset-sum table denominator `evalTableSlot`
    equals `0` on active rows (`c < 22`), `evalTupleFP (TAG_XOR6, a6, b6, a6 XOR b6)` on
    `c ∈ {22, 23}`, and `evalTupleFP (TAG_XOR7, a7, b7, a7 XOR b7)` on `c ∈ 24..31`! -/
theorem evalTableSlot_bools (c : Fin 32) (loc : Fin 64) (s : Fin 32) (gamma beta : Fp) :
    evalTableSlot (rowBits (mkRow c loc)) s gamma beta =
      if c.val < 22 then 0
      else evalTupleFP gamma beta (tableSlotTuple c loc s) := by
  have hc := evalRowCoordsV2_comp c loc
  dsimp only at hc
  obtain ⟨hT7, hT6, _, _, _, _, _, _, _⟩ := hc
  have hb0 := rowBits_lo c loc 0 (by decide)
  have hb1 := rowBits_lo c loc 1 (by decide)
  have hb2 := rowBits_lo c loc 2 (by decide)
  have hb3 := rowBits_lo c loc 3 (by decide)
  have hb4 := rowBits_lo c loc 4 (by decide)
  have hb5 := rowBits_lo c loc 5 (by decide)
  have hb6 := rowBits_hi c loc 0 (by decide)
  have hb7 := rowBits_hi c loc 1 (by decide)
  have hb8 := rowBits_hi c loc 2 (by decide)
  have hfold_lin : ∀ (tBase : Fp) (d : Fin 5 → Fp),
      (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + d k else acc) tBase =
      tBase + (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + d k else acc) 0 := by
    intro tBase d
    have haux : ∀ (l : List (Fin 5)) (init : Fp),
        l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + d k else acc) init =
        init + l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + d k else acc) 0 := by
      intro l
      induction l with
      | nil => intro init; simp [add_zero]
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons]
        split
        · rw [ih (init + d x), ih (0 + d x), zero_add, add_assoc]
        · exact ih init
    exact haux (List.finRange 5) tBase
  have hfold_zero : ∀ (d : Fin 5 → Fp), (∀ k, d k = 0) →
      (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + d k else acc) 0 = 0 := by
    intro d hd
    have haux : ∀ (l : List (Fin 5)),
        l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + d k else acc) 0 = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons, hd x, add_zero, ite_self]
        exact ih
    exact haux (List.finRange 5)
  have hfold_distrib : ∀ (b2 b3 : Fp) (f : Fin 5 → Fp),
      (List.finRange 5).foldl
        (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + (b2 + b3 * f k) * Fp.ofNat (2 ^ k.val) else acc) 0 =
      b2 * Fp.ofNat s.val +
      b3 * (List.finRange 5).foldl
        (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + f k * Fp.ofNat (2 ^ k.val) else acc) 0 := by
    intro b2 b3 f
    rw [← sum_pow2_bits s]
    have haux : ∀ (l : List (Fin 5)) (a1 a2 : Fp),
        l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + (b2 + b3 * f k) * Fp.ofNat (2 ^ k.val) else acc)
          (b2 * a1 + b3 * a2) =
        b2 * l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + Fp.ofNat (2 ^ k.val) else acc) a1 +
        b3 * l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then acc + f k * Fp.ofNat (2 ^ k.val) else acc) a2 := by
      intro l
      induction l with
      | nil => intro a1 a2; rfl
      | cons x xs ih =>
        intro a1 a2
        simp only [List.foldl_cons]
        split
        · have heq : (b2 * a1 + b3 * a2) + (b2 + b3 * f x) * Fp.ofNat (2 ^ x.val) =
              b2 * (a1 + Fp.ofNat (2 ^ x.val)) + b3 * (a2 + f x * Fp.ofNat (2 ^ x.val)) := by
            rw [right_distrib, left_distrib, left_distrib, mul_assoc]
            rw [add_assoc (b2 * a1), ← add_assoc (b3 * a2), add_comm (b3 * a2),
                add_assoc (b2 * Fp.ofNat (2 ^ x.val)), ← add_assoc (b2 * a1)]
          rw [heq]; exact ih _ _
        · exact ih _ _
    simpa [mul_zero, add_zero] using haux (List.finRange 5) 0 0
  have hcomb : ∀ (g b2 b3 x0 x1 y0 y1 : Fp),
      (g + b2 * x0 + b3 * y0) + (b2 * x1 + b3 * y1) =
      g + b2 * (x0 + x1) + b3 * (y0 + y1) := by
    intro g b2 b3 x0 x1 y0 y1
    rw [left_distrib, left_distrib]
    rw [add_assoc (g + b2 * x0), ← add_assoc (b3 * y0), add_comm (b3 * y0) (b2 * x1),
        add_assoc (b2 * x1), ← add_assoc (g + b2 * x0), add_assoc g (b2 * x0)]
  unfold evalTableSlot
  dsimp only
  rw [hT6, hT7]
  by_cases hact : c.val < 22
  · have h6f : ¬ (c.val = 22 ∨ c.val = 23) := by omega
    have h7f : ¬ (24 ≤ c.val) := by omega
    simp only [ite_eq_left hact, h6f, h7f, decide_false, ofBool, Bool.false_eq_true, ite_false,
               zero_mul, add_zero, ite_self]
    rfl
  · simp only [ite_eq_right hact]
    by_cases h6t : c.val = 22 ∨ c.val = 23
    · have h7f : ¬ (24 ≤ c.val) := by omega
      simp only [h6t, h7f, decide_true, decide_false, ofBool, Bool.false_eq_true, ite_true, ite_false,
                 one_mul, zero_mul, add_zero]
      rw [hfold_lin]
      have hdk : ∀ k : Fin 5,
          ((beta * beta + beta * beta * beta * (1 - rowBits (mkRow c loc) ⟨k.val + 1, by omega⟩ * Fp.ofNat 2)) *
            Fp.ofNat (2 ^ k.val)) =
          (beta * beta + beta * beta * beta *
            (1 - Fp.ofBool (((((c.val - 22) * 64 + loc.val) / 2 % 32) / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2)) *
            Fp.ofNat (2 ^ k.val) := by
        intro k
        congr 3
        have hbit : rowBits (mkRow c loc) ⟨k.val + 1, by omega⟩ =
            Fp.ofBool (((((c.val - 22) * 64 + loc.val) / 2 % 32) / 2 ^ k.val) % 2 == 1) := by
          rw [rowBits_lo c loc (k.val + 1) (by omega)]
          unfold locBits
          have hloc_eq : ((c.val - 22) * 64 + loc.val) / 2 % 32 = loc.val / 2 := by omega
          rw [hloc_eq]
          congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          have hk5 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
          rcases hk5 with h | h | h | h | h <;> rw [h] <;> omega
        rw [hbit]
      have hfold_congr :
          (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
            acc + (beta * beta + beta * beta * beta * (1 - rowBits (mkRow c loc) ⟨k.val + 1, by omega⟩ * Fp.ofNat 2)) *
              Fp.ofNat (2 ^ k.val) else acc) 0 =
          (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
            acc + (beta * beta + beta * beta * beta *
              (1 - Fp.ofBool (((((c.val - 22) * 64 + loc.val) / 2 % 32) / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2)) *
              Fp.ofNat (2 ^ k.val) else acc) 0 := by
        have haux : ∀ (l : List (Fin 5)) (init : Fp),
            l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
              acc + (beta * beta + beta * beta * beta * (1 - rowBits (mkRow c loc) ⟨k.val + 1, by omega⟩ * Fp.ofNat 2)) *
                Fp.ofNat (2 ^ k.val) else acc) init =
            l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
              acc + (beta * beta + beta * beta * beta *
                (1 - Fp.ofBool (((((c.val - 22) * 64 + loc.val) / 2 % 32) / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2)) *
                Fp.ofNat (2 ^ k.val) else acc) init := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro init; simp only [List.foldl_cons, hdk x]; exact ih _
        exact haux (List.finRange 5) 0
      rw [hfold_congr, hfold_distrib]
      unfold tableSlotTuple evalTupleFP enc4T
      rw [ite_eq_left h6t]
      dsimp only
      rw [mul_zero, add_zero]
      let cOff : Fin 2 := ⟨c.val - 22, by omega⟩
      have hc_eq : (⟨22 + cOff.val, by omega⟩ : Fin 32) = c := by ext; dsimp [cOff]; omega
      have h6b := t6_bits_helper cOff loc
      dsimp only at h6b
      rw [hc_eq] at h6b
      have hcsub : cOff.val = c.val - 22 := rfl
      rw [hcsub] at h6b
      obtain ⟨ha6Lo5, ha6_eq, hb6_base, hxor_hi⟩ := h6b
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, ha6Lo5, ha6_eq, hb6_base, hxor_hi]
      let rowIdx6 := (c.val - 22) * 64 + loc.val
      let a6 := rowIdx6 / 2
      let b6 := s.val + 32 * (rowIdx6 % 2)
      have hxor_full : Nat.xor a6 b6 = Nat.xor (a6 % 32) s.val + 32 * Nat.xor (a6 / 32) (rowIdx6 % 2) := by
        have ha6_sp : a6 = a6 % 32 + 2 ^ 5 * (a6 / 32) := by omega
        have hb6_sp : b6 = s.val + 2 ^ 5 * (rowIdx6 % 2) := by omega
        conv => lhs; rw [ha6_sp, hb6_sp]
        exact nat_xor_concat 5 (a6 % 32) (a6 / 32) s.val (rowIdx6 % 2) (Nat.mod_lt _ (by decide)) s.isLt
      have hlo5 := xor_lo5_eq_sum ⟨a6 % 32, Nat.mod_lt _ (by decide)⟩ s
      dsimp only at hlo5
      have hb6_sum : Fp.ofNat (32 * (rowIdx6 % 2)) + Fp.ofNat s.val = Fp.ofNat b6 := by
        rw [← ofNat_add]; congr 1; omega
      rw [hcomb, hb6_sum, hxor_full]
      congr 1
      rw [ofNat_add, add_assoc, add_comm (Fp.ofNat (32 * Nat.xor (a6 / 32) (rowIdx6 % 2))),
          ← add_assoc, ← hlo5]
    · -- `c ∈ 24..31` (`is_t7 = 1`)
      have h7t : 24 ≤ c.val := by omega
      simp only [h6t, h7t, decide_true, decide_false, ofBool, Bool.false_eq_true, ite_true, ite_false,
                 one_mul, zero_mul, zero_add]
      rw [hfold_lin]
      have hdk : ∀ k : Fin 5,
          ((beta * beta + beta * beta * beta * (1 - rowBits (mkRow c loc) ⟨k.val + 2, by omega⟩ * Fp.ofNat 2)) *
            Fp.ofNat (2 ^ k.val)) =
          (beta * beta + beta * beta * beta *
            (1 - Fp.ofBool (((((c.val - 24) * 64 + loc.val) / 4 % 32) / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2)) *
            Fp.ofNat (2 ^ k.val) := by
        intro k
        congr 3
        have hbit : rowBits (mkRow c loc) ⟨k.val + 2, by omega⟩ =
            Fp.ofBool (((((c.val - 24) * 64 + loc.val) / 4 % 32) / 2 ^ k.val) % 2 == 1) := by
          have hk5 : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
          rcases hk5 with hk | hk | hk | hk | hk
          · have hk' : k = ⟨0, by decide⟩ := Fin.ext hk; subst hk'
            rw [rowBits_lo c loc 2 (by decide)]; unfold locBits
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          · have hk' : k = ⟨1, by decide⟩ := Fin.ext hk; subst hk'
            rw [rowBits_lo c loc 3 (by decide)]; unfold locBits
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          · have hk' : k = ⟨2, by decide⟩ := Fin.ext hk; subst hk'
            rw [rowBits_lo c loc 4 (by decide)]; unfold locBits
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          · have hk' : k = ⟨3, by decide⟩ := Fin.ext hk; subst hk'
            rw [rowBits_lo c loc 5 (by decide)]; unfold locBits
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
          · have hk' : k = ⟨4, by decide⟩ := Fin.ext hk; subst hk'
            rw [rowBits_hi c loc 0 (by decide)]; unfold compBits
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hbit]
      have hfold_congr :
          (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
            acc + (beta * beta + beta * beta * beta * (1 - rowBits (mkRow c loc) ⟨k.val + 2, by omega⟩ * Fp.ofNat 2)) *
              Fp.ofNat (2 ^ k.val) else acc) 0 =
          (List.finRange 5).foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
            acc + (beta * beta + beta * beta * beta *
              (1 - Fp.ofBool (((((c.val - 24) * 64 + loc.val) / 4 % 32) / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2)) *
              Fp.ofNat (2 ^ k.val) else acc) 0 := by
        have haux : ∀ (l : List (Fin 5)) (init : Fp),
            l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
              acc + (beta * beta + beta * beta * beta * (1 - rowBits (mkRow c loc) ⟨k.val + 2, by omega⟩ * Fp.ofNat 2)) *
                Fp.ofNat (2 ^ k.val) else acc) init =
            l.foldl (fun acc k => if (s.val / 2 ^ k.val) % 2 = 1 then
              acc + (beta * beta + beta * beta * beta *
                (1 - Fp.ofBool (((((c.val - 24) * 64 + loc.val) / 4 % 32) / 2 ^ k.val) % 2 == 1) * Fp.ofNat 2)) *
                Fp.ofNat (2 ^ k.val) else acc) init := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro init; simp only [List.foldl_cons, hdk x]; exact ih _
        exact haux (List.finRange 5) 0
      rw [hfold_congr, hfold_distrib]
      unfold tableSlotTuple evalTupleFP enc4T
      rw [ite_eq_right h6t]
      dsimp only
      rw [mul_zero, add_zero]
      let cOff : Fin 8 := ⟨c.val - 24, by omega⟩
      have hc_eq : (⟨24 + cOff.val, by omega⟩ : Fin 32) = c := by ext; dsimp [cOff]; omega
      have h7b := t7_bits_helper cOff loc
      dsimp only at h7b
      rw [hc_eq] at h7b
      have hcsub : cOff.val = c.val - 24 := rfl
      rw [hcsub] at h7b
      obtain ⟨ha7Lo5, ha7_eq, hb7_base, hxor7_hi⟩ := h7b
      rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, ha7Lo5, ha7_eq, hb7_base,
          add_assoc (Fp.ofNat (((c.val - 24) * 64 + loc.val) / 4 % 32)), hxor7_hi]
      let rowIdx7 := (c.val - 24) * 64 + loc.val
      let a7 := rowIdx7 / 4
      let b7 := s.val + 32 * (rowIdx7 % 4)
      have hxor7_full : Nat.xor a7 b7 = Nat.xor (a7 % 32) s.val + 32 * Nat.xor (a7 / 32) (rowIdx7 % 4) := by
        have ha7_sp : a7 = a7 % 32 + 2 ^ 5 * (a7 / 32) := by omega
        have hb7_sp : b7 = s.val + 2 ^ 5 * (rowIdx7 % 4) := by omega
        conv => lhs; rw [ha7_sp, hb7_sp]
        exact nat_xor_concat 5 (a7 % 32) (a7 / 32) s.val (rowIdx7 % 4) (Nat.mod_lt _ (by decide)) s.isLt
      have hlo5 := xor_lo5_eq_sum ⟨a7 % 32, Nat.mod_lt _ (by decide)⟩ s
      dsimp only at hlo5
      have hb7_sum : Fp.ofNat (32 * (rowIdx7 % 4)) + Fp.ofNat s.val = Fp.ofNat b7 := by
        rw [← ofNat_add]; congr 1; omega
      rw [hcomb, hb7_sum, hxor7_full]
      congr 1
      rw [ofNat_add, add_assoc, add_comm (Fp.ofNat (32 * Nat.xor (a7 / 32) (rowIdx7 % 4))),
          ← add_assoc, ← hlo5]

/-! ## 5. Exact 32 LogUp Slots, Multiset Balance, & `M2V2AirSatisfied` -/

/-- Exact 32 active-row LogUp slots `(n_act[s], tuple_act[s])` verbatim from
    `eval_m2_v2_leaf_groups` in `blake3_m2_v2.rs` and `air_v2.mjs`. -/
def m2V2ActiveSlot (rc : RowCoordsV2) (col : Fin 64 → Fp) (s : Fin 32) : Fp × LogUpTuple :=
  let c (i : Nat) (h : i < 64 := by decide) : Fp := col ⟨i, h⟩
  let ac := rc.isAct
  let isG := rc.isG
  let r7 := rc.r7
  let o2 := 1 - rc.x ⟨2, by decide⟩
  let isXor01 := ac * (isG + rc.isFin)
  let isXor23 := ac * isG
  let isStRd := ac * (rc.isStateRd + rc.isFin)
  let isGkrBl := rc.isC4_7 * rc.is60_63
  let msgWrMux := rc.isFinMuxComp * rc.isFin + rc.isC0 * rc.is60_63
  let nMsgGWr := isXor23 - msgWrMux * Fp.ofNat 7
  let nMsgC0 := isXor23 - rc.isC0 * r7 * Fp.ofNat 7
  let nSw := -isXor23
  let nSw0 := nSw + rc.isFinMuxComp * (rc.isFin - rc.isFin0 * Fp.ofNat 4)
  let tagT7B := TAG_XOR7 + rc.is60_63 * Fp.ofNat 3
  let tagT6M := TAG_XOR6 + r7 * Fp.ofNat 3
  let hi3 := c 59 + c 60 * Fp.ofNat 2 + c 61 * Fp.ofNat 4
  let lo4 := c 12 - hi3 * Fp.ofNat 16
  let dIn := reconA (c 0) (c 1) (c 2) (c 3) (c 4)
  let bIn := reconA (c 15) (c 16) (c 17) (c 18) (c 19)
  let a2 := reconB (c 35) (c 36) (c 37) (c 38) (c 39)
  let c2 := reconB (c 45) (c 46) (c 47) (c 48) (c 49)
  let r8Z2 := c 63 + c 42 * Fp.ofNat 64 + c 43 * Fp.ofNat 4096 + c 44 * Fp.ofNat 262144 +
              c 40 * Fp.ofNat 16777216 + c 62 * Fp.ofNat 2147483648
  let r7Z3 := c 51 + c 52 * Fp.ofNat 128 + c 53 * Fp.ofNat 8192 + c 54 * Fp.ofNat 524288 +
              c 50 * Fp.ofNat 33554432
  let cMsgDel := o2 * (1 + rc.isC0)
  let cMsg := rc.cVal + r7 * cMsgDel
  let r7CMsg := r7 * (rc.cVal + cMsgDel)
  let off8O2 := o2 * Fp.ofNat 8
  let m7Bl := -(c 55 + c 56 + c 57 + c 58 + c 59 + c 60 + c 61)
  match s.val with
  -- Group 0
  | 0  => (isXor01 + isGkrBl * c 55, enc4T tagT7B (c 2) (c 7) (c 12))
  | 1  => (isXor01, enc4T TAG_XOR6 (c 0) (c 5) (c 10))
  | 2  => (isXor01, enc4T TAG_XOR6 (c 1) (c 6) (c 11))
  | 3  => (isXor01, enc4T TAG_XOR6 (c 4) (c 9) (c 14))
  -- Group 1
  | 4  => (isXor01 + isGkrBl * c 56, enc4T tagT7B (c 3) (c 8) (c 13))
  | 5  => (isXor01, enc4T TAG_XOR6 (c 15) (c 20) (c 25))
  | 6  => (isXor01, enc4T TAG_XOR6 (c 16) (c 21) (c 26))
  | 7  => (isXor01, enc4T TAG_XOR6 (c 19) (c 24) (c 29))
  -- Group 2
  | 8  => (isXor01 + isGkrBl * c 57, enc4T tagT7B (c 17) (c 22) (c 27))
  | 9  => (isXor23, enc4T TAG_XOR6 (c 25) (c 48) (c 53))
  | 10 => (isXor23, enc4T TAG_XOR6 (c 26) (c 49) (c 54))
  | 11 => (isXor23, enc4T TAG_XOR6 lo4 (Fp.ofNat 48) (lo4 + Fp.ofNat 48))
  -- Group 3
  | 12 => (isXor01 + isGkrBl * c 58, enc4T tagT7B (c 18) (c 23) (c 28))
  | 13 => (isXor23, enc4T TAG_XOR6 (c 63) 0 (c 63))
  | 14 => (nMsgGWr, enc4T tagT6M (isG * c 32 + r7CMsg) (isG * c 37 + r7 * (1 + rc.i2_2)) (c 42))
  | 15 => (nMsgGWr, enc4T tagT6M (isG * c 33 + r7CMsg) (isG * c 38 + r7 * (Fp.ofNat 9 + rc.i2_2)) (c 43))
  -- Group 4
  | 16 => (isXor23 + isGkrBl * c 59, enc4T tagT7B (c 30) (c 35) (c 40))
  | 17 => (nMsgC0, enc4T tagT6M (isG * c 34 + r7) (isG * c 39 + r7 * (off8O2 + rc.i2_2)) (c 44))
  | 18 => (nMsgC0, enc4T tagT6M (isG * c 29 + r7) (isG * c 47 + r7 * (off8O2 + 1 + rc.i2_2)) (c 52))
  | 19 => (nMsgGWr, enc4T TAG_MSG cMsg (rc.imx + r7 * rc.i2_2) (c 57))
  -- Group 5
  | 20 => (isXor23 + isGkrBl * c 60, enc4T tagT7B (c 31) (c 36) (c 41))
  | 21 => (nMsgGWr, enc4T TAG_MSG cMsg (rc.imy + r7 * (Fp.ofNat 8 + rc.i2_2)) (c 58))
  | 22 => (isStRd, enc5T TAG_STATE rc.cVal rc.epIn (isG * rc.ia + r7 * (Fp.ofNat 8 + rc.i2_2)) (c 55))
  | 23 => (isStRd, enc5T TAG_STATE rc.cVal rc.epIn (isG * rc.ib + r7 * (1 + rc.i2_2)) bIn)
  -- Group 6
  | 24 => (isXor23 + isGkrBl * c 61, enc4T tagT7B (c 27) (c 45) (c 50))
  | 25 => (isStRd, enc5T TAG_STATE rc.cVal rc.epIn (isG * rc.ic + r7 * (Fp.ofNat 9 + rc.i2_2)) (c 56))
  | 26 => (isStRd, enc5T TAG_STATE rc.cVal rc.epIn (isG * rc.id + r7 * rc.i2_2) dIn)
  | 27 => (nSw0, enc5T TAG_STATE rc.cVal rc.epOut (isG * rc.ia + r7 * Fp.ofNat 16) a2)
  -- Group 7
  | 28 => (isXor23 + isGkrBl * m7Bl, enc4T tagT7B (c 28) (c 46) (c 51))
  | 29 => (nSw, enc5T TAG_STATE rc.cVal rc.epOut rc.ib r7Z3)
  | 30 => (nSw, enc5T TAG_STATE rc.cVal rc.epOut rc.ic c2)
  | _  => (nSw, enc5T TAG_STATE rc.cVal rc.epOut rc.id r8Z2)

/-- Complete `(multiplicity, tuple)` for all 2,048 rows × 32 slots:
    active rows (`c < 22`) emit `m2V2ActiveSlot`; table supply rows (`c ≥ 22`) emit
    `(-col[s], tableSlotTuple c loc s)`. -/
def m2V2Slot (tr : Fin 2048 → Fin 64 → Fp) (row : Fin 2048) (s : Fin 32) : Fp × LogUpTuple :=
  let c := rowComp row
  let loc := rowLocal row
  if c.val < 22 then
    m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) (tr row) s
  else
    (-(tr row ⟨s.val, by omega⟩), tableSlotTuple c loc s)

theorem m2V2Slot_mkRow (tr : Fin 2048 → Fin 64 → Fp) (c : Fin 32) (loc : Fin 64) (s : Fin 32) :
    m2V2Slot tr (mkRow c loc) s =
      if c.val < 22 then m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow c loc))) (tr (mkRow c loc)) s
      else (-(tr (mkRow c loc) ⟨s.val, by omega⟩), tableSlotTuple c loc s) := by
  unfold m2V2Slot
  rw [mkRow_comp, mkRow_local]

/-- Verify that on every table supply row (`c ≥ 22`), `n_act[s] = 0` for all 32 slots,
    so `n_act[s] - tbl_sel * col[s] = -col[s]` matches `eval_m2_v2_leaf_groups` identically. -/
theorem m2V2ActiveSlot_zero_on_table (c : Fin 32) (loc : Fin 64) (hc : 22 ≤ c.val)
    (col : Fin 64 → Fp) (s : Fin 32) :
    (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow c loc))) col s).1 = 0 := by
  have hrc := evalRowCoordsV2_comp c loc
  dsimp only at hrc
  obtain ⟨_, _, hAct, hC0, _, _, hC47, hFinMux, _⟩ := hrc
  have hAct0 : (evalRowCoordsV2 (rowBits (mkRow c loc))).isAct = 0 := by
    rw [hAct]; have h : ¬ (c.val < 22) := by omega
    simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
  have hC00 : (evalRowCoordsV2 (rowBits (mkRow c loc))).isC0 = 0 := by
    rw [hC0]; have h : ¬ (c.val = 0) := by omega
    simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
  have hC470 : (evalRowCoordsV2 (rowBits (mkRow c loc))).isC4_7 = 0 := by
    rw [hC47]; have h : ¬ (4 ≤ c.val ∧ c.val ≤ 7) := by omega
    simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
  have hFM0 : (evalRowCoordsV2 (rowBits (mkRow c loc))).isFinMuxComp = 0 := by
    rw [hFinMux]; have h : ¬ (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) := by omega
    simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
  unfold m2V2ActiveSlot
  rw [hAct0, hC00, hC470, hFM0]
  have hneg0 : -(0 : Fp) = 0 := by decide
  have hsub0 : (0 : Fp) - 0 = 0 := by decide
  rcases s with ⟨sv, hsv⟩
  dsimp only
  match sv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 =>
    simp only [zero_mul, add_zero, hneg0, hsub0]
  | _ + 32 => omega

/-- Sum of LogUp multiplicities emitted for `tup` across all `2,048 × 32 = 65,536` trace slots. -/
def slotMultiplicitySum (tr : Fin 2048 → Fin 64 → Fp) (tup : LogUpTuple) : Fp :=
  sumRange 2048 (fun r =>
    if hr : r < 2048 then
      sumRange 32 (fun s =>
        if hs : s < 32 then
          let p := m2V2Slot tr ⟨r, hr⟩ ⟨s, hs⟩
          if p.2 = tup then p.1 else 0
        else 0)
    else 0)

/-- Exact LogUp multiset-conservation predicate (equivalent to rational-function identity
    `∑_{r,s} n(r,s) / (γ + enc(t(r,s))) = 0` over `F_{p^3}(γ, β)`). -/
def LogUpBalanced (tr : Fin 2048 → Fin 64 → Fp) : Prop :=
  ∀ tup : LogUpTuple, slotMultiplicitySum tr tup = 0

/-- Full Layer-3 AIR + LogUp satisfaction predicate for `whir-m2-blake3-v2`. -/
def M2V2AirSatisfied (tr : Fin 2048 → Fin 64 → Fp) (pubRoot pubNf : Fin 8 → Nat) : Prop :=
  (∀ row : Fin 2048,
    ∀ c ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits row)) (tr row) pubRoot pubNf, c = 0) ∧
  LogUpBalanced tr

/-! ## 6. Unified LogUp Counting Lemma & All 5 Bus Soundness Theorems -/

/-- Sum of `n` elements in `{0, 1}` equals `Fp.ofNat cnt` for some `cnt ≤ n` (`1 ≤ cnt` if any term is `1`). -/
private theorem sumRange_bool_bound (n : Nat) (f : Nat → Fp)
    (h01 : ∀ k < n, f k = 0 ∨ f k = 1) :
    ∃ cnt : Nat, cnt ≤ n ∧ sumRange n f = Fp.ofNat cnt ∧
      ((∃ k0 < n, f k0 = 1) → 1 ≤ cnt) := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl 0, rfl, ?_⟩
    rintro ⟨k0, hk0, _⟩; omega
  | succ n ih =>
    obtain ⟨cnt, hle, hsum, hpos⟩ := ih (fun k hk => h01 k (by omega))
    rcases h01 n (Nat.lt_succ_self n) with h0 | h1
    · refine ⟨cnt, by omega, ?_, ?_⟩
      · rw [sumRange_succ, hsum, h0, add_zero]
      · rintro ⟨k0, hk0, hk1⟩
        by_cases hkn : k0 = n
        · subst hkn; rw [h0] at hk1; exact absurd hk1.symm one_ne_zero
        · exact hpos ⟨k0, by omega, hk1⟩
    · refine ⟨cnt + 1, by omega, ?_, fun _ => by omega⟩
      rw [sumRange_succ, hsum, h1, ofNat_add]; rfl

/-- **Unified LogUp Non-Unit Writer Existence Lemma:**
    If `LogUpBalanced tr` and some `(r0, s0)` emits `(1, tup)`, then because `2048 × 32 = 65536 < P`,
    there MUST exist some `(rW, sW)` emitting `(nW, tup)` with `nW ≠ 0 ∧ nW ≠ 1`! -/
theorem logup_exists_nonunit_writer {tr : Fin 2048 → Fin 64 → Fp} (hbal : LogUpBalanced tr)
    {r0 : Fin 2048} {s0 : Fin 32} {tup : LogUpTuple}
    (h0 : m2V2Slot tr r0 s0 = (1, tup)) :
    ∃ (rW : Fin 2048) (sW : Fin 32),
      (m2V2Slot tr rW sW).2 = tup ∧ (m2V2Slot tr rW sW).1 ≠ 0 ∧ (m2V2Slot tr rW sW).1 ≠ 1 := by
  apply Classical.byContradiction
  intro hnone
  have hall01 : ∀ (r : Fin 2048) (s : Fin 32),
      (if (m2V2Slot tr r s).2 = tup then (m2V2Slot tr r s).1 else 0) = 0 ∨
      (if (m2V2Slot tr r s).2 = tup then (m2V2Slot tr r s).1 else 0) = 1 := by
    intro r s
    split
    · next heq =>
      by_cases hn0 : (m2V2Slot tr r s).1 = 0
      · exact Or.inl hn0
      · by_cases hn1 : (m2V2Slot tr r s).1 = 1
        · exact Or.inr hn1
        · exact absurd ⟨r, s, heq, hn0, hn1⟩ hnone
    · exact Or.inl rfl
  -- Bound the double sum as `Fp.ofNat total` with `1 ≤ total ≤ 2048 * 32 = 65536 < P`
  have hrow : ∀ r : Nat, ∃ cr : Nat, cr ≤ 32 ∧
      (if hr : r < 2048 then
        sumRange 32 (fun s => if hs : s < 32 then
          let p := m2V2Slot tr ⟨r, hr⟩ ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0)
      else 0) = Fp.ofNat cr ∧
      (r = r0.val → 1 ≤ cr) := by
    intro r
    by_cases hr : r < 2048
    · rw [dite_eq_left hr]
      obtain ⟨cr, hle, hsum, hpos⟩ := sumRange_bool_bound 32
        (fun s => if hs : s < 32 then
          let p := m2V2Slot tr ⟨r, hr⟩ ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0)
        (fun s hs => by dsimp only; rw [dite_eq_left hs]; exact hall01 ⟨r, hr⟩ ⟨s, hs⟩)
      refine ⟨cr, hle, hsum, fun hreq => hpos ⟨s0.val, s0.isLt, ?_⟩⟩
      rw [dite_eq_left s0.isLt]
      have hrEq : (⟨r, hr⟩ : Fin 2048) = r0 := Fin.ext hreq
      have hsEq : (⟨s0.val, s0.isLt⟩ : Fin 32) = s0 := rfl
      dsimp only
      rw [hrEq, hsEq, h0, ite_eq_left rfl]
    · rw [dite_eq_right hr]
      exact ⟨0, by omega, rfl, fun hreq => absurd (hreq ▸ r0.isLt) hr⟩
  have h2d : ∀ k ≤ 2048, ∃ tot : Nat, tot ≤ 32 * k ∧
      sumRange k (fun r =>
        if hr : r < 2048 then
          sumRange 32 (fun s => if hs : s < 32 then
            let p := m2V2Slot tr ⟨r, hr⟩ ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0)
        else 0) = Fp.ofNat tot ∧
      (r0.val < k → 1 ≤ tot) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, by omega, rfl, fun h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨tot, hle, hsum, hpos⟩ := ih (by omega)
      obtain ⟨ck, hck_le, hck_eq, hck_pos⟩ := hrow k
      refine ⟨tot + ck, by omega, ?_, ?_⟩
      · rw [sumRange_succ, hsum, hck_eq, ofNat_add]
      · intro hr0
        by_cases hkeq : r0.val = k
        · have := hck_pos hkeq.symm; omega
        · have := hpos (by omega); omega
  obtain ⟨tot, htot_le, htot_eq, htot_pos⟩ := h2d 2048 (Nat.le_refl 2048)
  have hge1 : 1 ≤ tot := htot_pos r0.isLt
  have hltP : tot < P := by
    have : 32 * 2048 < P := by decide
    omega
  have hzero : slotMultiplicitySum tr tup = 0 := hbal tup
  unfold slotMultiplicitySum at hzero
  rw [htot_eq] at hzero
  have hv := congrArg Fp.val hzero
  rw [ofNat_eq_of_lt hltP, zero_val] at hv
  omega

/-- Key classification lemma: on any active row (`c < 22`), every slot whose multiplicity is
    neither `0` nor `1` MUST belong to `TAG_STATE`, `TAG_MSG`, or `TAG_BLIND` — NEVER `TAG_XOR6`
    or `TAG_XOR7` — and has exact pinned `(c, loc, s)`! -/
private theorem active_nonunit_classify (c : Fin 32) (loc : Fin 64) (hc : c.val < 22)
    (col : Fin 64 → Fp) (s : Fin 32)
    (hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow c loc))) col s).1 ≠ 0)
    (hn1 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow c loc))) col s).1 ≠ 1) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow c loc))) col s
    p.2.1 ≠ TAG_XOR6 ∧
    p.2.1 ≠ TAG_XOR7 ∧
    (p.2.1 = TAG_STATE →
      (loc.val < 56 ∧ (s.val = 27 ∨ s.val = 29 ∨ s.val = 30 ∨ s.val = 31)) ∨
      ((c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) ∧ loc.val = 56 ∧ s.val = 27)) ∧
    (p.2.1 = TAG_MSG →
      (56 ≤ loc.val ∧ loc.val < 60 ∧ (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) ∧
        (s.val = 14 ∨ s.val = 15 ∨ s.val = 19 ∨ s.val = 21)) ∨
      (60 ≤ loc.val ∧ c.val = 0 ∧ (s.val = 14 ∨ s.val = 15 ∨ s.val = 19 ∨ s.val = 21)) ∨
      (56 ≤ loc.val ∧ c.val = 0 ∧ (s.val = 17 ∨ s.val = 18))) := by
  have hcomp := evalRowCoordsV2_comp c loc
  have hloc := evalRowCoordsV2_local c loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, hAct, hC0, _, _, hC47, hFM, _⟩ := hcomp
  obtain ⟨_, _, _, hR7, hIsG, _, hStRd, hFin, hFin0, h60, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  have hAct1 : (evalRowCoordsV2 (rowBits (mkRow c loc))).isAct = 1 := by
    rw [hAct]; simp [hc, ofBool]
  have htag_ne : TAG_XOR6 ≠ TAG_XOR7 ∧ TAG_XOR6 ≠ TAG_STATE ∧ TAG_XOR6 ≠ TAG_MSG ∧ TAG_XOR6 ≠ TAG_BLIND ∧
      TAG_XOR7 ≠ TAG_STATE ∧ TAG_XOR7 ≠ TAG_MSG ∧ TAG_XOR7 ≠ TAG_BLIND ∧
      TAG_STATE ≠ TAG_MSG ∧ TAG_STATE ≠ TAG_BLIND ∧ TAG_MSG ≠ TAG_BLIND := by decide
  have htag5 : TAG_XOR7 + 1 * Fp.ofNat 3 = TAG_BLIND := by decide
  have htag4 : TAG_XOR6 + 1 * Fp.ofNat 3 = TAG_MSG := by decide
  have hsub11 : (1 : Fp) - 1 = 0 := sub_self 1
  have hsub10 : (1 : Fp) - 0 = 1 := sub_zero 1
  have h10 : (1 : Fp) + 0 = 1 := add_zero 1
  have h01 : (0 : Fp) + 1 = 1 := zero_add 1
  have h00 : (0 : Fp) + 0 = 0 := add_zero 0
  have hneg0 : -(0 : Fp) = 0 := by decide
  have hsub0 : (0 : Fp) - 0 = 0 := by decide
  have hsub0_7 : (0 : Fp) - 0 * Fp.ofNat 7 = 0 := by decide
  rcases s with ⟨sv, hsv⟩
  unfold m2V2ActiveSlot at hn0 hn1 ⊢
  dsimp only at hn0 hn1 ⊢
  rw [hAct1, hC0, hC47, hFM, hR7, hIsG, hStRd, hFin, hFin0, h60] at hn0 hn1 ⊢
  match sv with
  | 0 | 4 | 8 | 12 =>
    -- tagT7B: if loc < 60, is60_63 = 0 so mult is 0 or 1; if 60 ≤ loc, tag is TAG_BLIND
    by_cases h60' : 60 ≤ loc.val
    · have hG : ¬ (loc.val < 56) := by omega
      have hF : ¬ (56 ≤ loc.val ∧ loc.val < 60) := by omega
      simp only [h60', decide_true, ofBool, ite_true, htag5, enc4T]
      refine ⟨htag_ne.2.2.2.1.symm, htag_ne.2.2.2.2.2.2.1.symm,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.2.1,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.2.2⟩
    · simp only [h60', decide_false, ofBool, Bool.false_eq_true, ite_false,
                 mul_zero, zero_mul, add_zero, one_mul] at hn0 hn1
      by_cases hG : loc.val < 56
      · have hF : ¬ (56 ≤ loc.val ∧ loc.val < 60) := by omega
        simp only [hG, hF, decide_true, decide_false, ite_true] at hn1
        exact absurd rfl hn1
      · by_cases hF : 56 ≤ loc.val ∧ loc.val < 60
        · simp only [hG, hF, decide_false] at hn1
          exact absurd rfl hn1
        · omega
  | 16 | 20 | 24 | 28 =>
    by_cases h60' : 60 ≤ loc.val
    · simp only [h60', decide_true, ofBool, ite_true, htag5, enc4T]
      refine ⟨htag_ne.2.2.2.1.symm, htag_ne.2.2.2.2.2.2.1.symm,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.2.1,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.2.2⟩
    · simp only [h60', decide_false, ofBool, Bool.false_eq_true, ite_false,
                 mul_zero, zero_mul, add_zero, one_mul] at hn0 hn1
      by_cases hG : loc.val < 56
      · simp only [hG, decide_true, ite_true] at hn1; exact absurd rfl hn1
      · simp only [hG, decide_false] at hn0; exact absurd rfl hn0
  | 1 | 2 | 3 | 5 | 6 | 7 =>
    exfalso
    by_cases hG : loc.val < 56
    · have hF : ¬ (56 ≤ loc.val ∧ loc.val < 60) := by omega
      simp only [hG, hF, decide_true, decide_false, ofBool, Bool.false_eq_true,
                 ite_true, ite_false, add_zero, one_mul] at hn1
      exact hn1 rfl
    · by_cases hF : 56 ≤ loc.val ∧ loc.val < 60
      · simp only [hG, hF, decide_false, ofBool, Bool.false_eq_true,
                   ite_false, zero_add, one_mul] at hn1
        exact hn1 rfl
      · simp only [hG, hF, decide_false, ofBool, Bool.false_eq_true,
                   ite_false, add_zero, mul_zero] at hn0
        exact hn0 rfl
  | 9 | 10 | 11 | 13 =>
    exfalso
    by_cases hG : loc.val < 56
    · simp only [hG, decide_true, ofBool, ite_true, one_mul] at hn1; exact hn1 rfl
    · simp only [hG, decide_false, ofBool, Bool.false_eq_true, ite_false, mul_zero] at hn0; exact hn0 rfl
  | 14 | 15 =>
    by_cases h56 : 56 ≤ loc.val
    · have hG : ¬ (loc.val < 56) := by omega
      have h56t : decide (56 ≤ loc.val) = true := decide_eq_true h56
      have hGf : decide (loc.val < 56) = false := decide_eq_false hG
      simp only [h56t, hGf, ofBool, Bool.false_eq_true, ite_true, ite_false, htag4, enc4T, mul_zero] at hn0 hn1
      simp only [h56t, hGf, ofBool, Bool.false_eq_true, ite_true, ite_false, htag4, enc4T]
      refine ⟨htag_ne.2.2.1.symm, htag_ne.2.2.2.2.2.1.symm,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.1, fun _ => ?_⟩
      by_cases h60' : 60 ≤ loc.val
      · have h60t : decide (60 ≤ loc.val) = true := decide_eq_true h60'
        have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false (by omega)
        simp only [h60t, hFf, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add, mul_one] at hn0
        by_cases hc0 : c.val = 0
        · right; left; exact ⟨h60', hc0, by decide⟩
        · have hc0f : decide (c.val = 0) = false := decide_eq_false hc0
          simp only [hc0f, Bool.false_eq_true, ite_false, zero_mul, hsub0] at hn0
          exact absurd rfl hn0
      · have hF : 56 ≤ loc.val ∧ loc.val < 60 := by omega
        have hFt : decide (56 ≤ loc.val ∧ loc.val < 60) = true := decide_eq_true hF
        have h60f : decide (60 ≤ loc.val) = false := decide_eq_false h60'
        simp only [h60f, hFt, Bool.false_eq_true, ite_true, ite_false, mul_zero, add_zero, mul_one] at hn0
        by_cases hfm : c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20
        · left; exact ⟨hF.1, hF.2, hfm, by decide⟩
        · have hfmf : decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = false := decide_eq_false hfm
          simp only [hfmf, Bool.false_eq_true, ite_false, zero_mul, hsub0] at hn0
          exact absurd rfl hn0
    · exfalso
      have hGt : decide (loc.val < 56) = true := decide_eq_true (by omega)
      have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false (by omega)
      have h60f : decide (60 ≤ loc.val) = false := decide_eq_false (by omega)
      simp only [hGt, hFf, h60f, ofBool, Bool.false_eq_true,
                 ite_true, ite_false, one_mul, mul_zero, add_zero, zero_mul, sub_zero] at hn1
      exact hn1 rfl
  | 17 | 18 =>
    by_cases h56 : 56 ≤ loc.val
    · have h56t : decide (56 ≤ loc.val) = true := decide_eq_true h56
      have hGf : decide (loc.val < 56) = false := decide_eq_false (by omega)
      simp only [h56t, hGf, ofBool, Bool.false_eq_true, ite_true, ite_false, htag4, enc4T, mul_zero, mul_one] at hn0 hn1
      simp only [h56t, hGf, ofBool, Bool.false_eq_true, ite_true, ite_false, htag4, enc4T]
      refine ⟨htag_ne.2.2.1.symm, htag_ne.2.2.2.2.2.1.symm,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.1, fun _ => ?_⟩
      by_cases hc0 : c.val = 0
      · right; right; exact ⟨h56, hc0, by decide⟩
      · have hc0f : decide (c.val = 0) = false := decide_eq_false hc0
        simp only [hc0f, Bool.false_eq_true, ite_false, zero_mul, hsub0] at hn0
        exact absurd rfl hn0
    · exfalso
      have h56f : decide (56 ≤ loc.val) = false := decide_eq_false h56
      have hGt : decide (loc.val < 56) = true := decide_eq_true (by omega)
      simp only [h56f, hGt, ofBool, Bool.false_eq_true,
                 ite_true, ite_false, one_mul, mul_zero, zero_mul, sub_zero] at hn1
      exact hn1 rfl
  | 19 | 21 =>
    by_cases h56 : 56 ≤ loc.val
    · have h56t : decide (56 ≤ loc.val) = true := decide_eq_true h56
      have hGf : decide (loc.val < 56) = false := decide_eq_false (by omega)
      simp only [h56t, hGf, ofBool, Bool.false_eq_true, ite_true, ite_false, enc4T, mul_zero] at hn0 hn1
      simp only [h56t, hGf, ofBool, Bool.false_eq_true, ite_true, ite_false, enc4T]
      refine ⟨htag_ne.2.2.1.symm, htag_ne.2.2.2.2.2.1.symm,
              fun h => absurd h.symm htag_ne.2.2.2.2.2.2.2.1, fun _ => ?_⟩
      by_cases h60' : 60 ≤ loc.val
      · have h60t : decide (60 ≤ loc.val) = true := decide_eq_true h60'
        have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false (by omega)
        simp only [h60t, hFf, Bool.false_eq_true, ite_true, ite_false, mul_zero, zero_add, mul_one] at hn0
        by_cases hc0 : c.val = 0
        · right; left; exact ⟨h60', hc0, by decide⟩
        · have hc0f : decide (c.val = 0) = false := decide_eq_false hc0
          simp only [hc0f, Bool.false_eq_true, ite_false, zero_mul, hsub0] at hn0
          exact absurd rfl hn0
      · have hF : 56 ≤ loc.val ∧ loc.val < 60 := by omega
        have hFt : decide (56 ≤ loc.val ∧ loc.val < 60) = true := decide_eq_true hF
        have h60f : decide (60 ≤ loc.val) = false := decide_eq_false h60'
        simp only [h60f, hFt, Bool.false_eq_true, ite_true, ite_false, mul_zero, add_zero, mul_one] at hn0
        by_cases hfm : c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20
        · left; exact ⟨hF.1, hF.2, hfm, by decide⟩
        · have hfmf : decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = false := decide_eq_false hfm
          simp only [hfmf, Bool.false_eq_true, ite_false, zero_mul, hsub0] at hn0
          exact absurd rfl hn0
    · exfalso
      have hGt : decide (loc.val < 56) = true := decide_eq_true (by omega)
      have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false (by omega)
      have h60f : decide (60 ≤ loc.val) = false := decide_eq_false (by omega)
      simp only [hGt, hFf, h60f, ofBool, Bool.false_eq_true,
                 ite_true, ite_false, one_mul, mul_zero, add_zero, zero_mul, sub_zero] at hn1
      exact hn1 rfl
  | 22 | 23 | 25 | 26 =>
    exfalso
    by_cases hsr : 4 ≤ loc.val ∧ loc.val < 56
    · have hsrt : decide (4 ≤ loc.val ∧ loc.val < 56) = true := decide_eq_true hsr
      have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false (by omega)
      simp only [hsrt, hFf, ofBool, Bool.false_eq_true, ite_true, ite_false, add_zero, one_mul] at hn1
      exact hn1 rfl
    · by_cases hF : 56 ≤ loc.val ∧ loc.val < 60
      · have hsrf : decide (4 ≤ loc.val ∧ loc.val < 56) = false := decide_eq_false hsr
        have hFt : decide (56 ≤ loc.val ∧ loc.val < 60) = true := decide_eq_true hF
        simp only [hsrf, hFt, ofBool, Bool.false_eq_true, ite_true, ite_false, zero_add, one_mul] at hn1
        exact hn1 rfl
      · have hsrf : decide (4 ≤ loc.val ∧ loc.val < 56) = false := decide_eq_false hsr
        have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false hF
        simp only [hsrf, hFf, ofBool, Bool.false_eq_true, ite_false, add_zero, mul_zero] at hn0
        exact hn0 rfl
  | 27 =>
    simp only [enc5T]
    refine ⟨htag_ne.2.1.symm, htag_ne.2.2.2.2.1.symm, fun _ => ?_,
            fun h => absurd h htag_ne.2.2.2.2.2.2.2.1⟩
    by_cases hG : loc.val < 56
    · left; exact ⟨hG, Or.inl trivial⟩
    · right
      have hGf : decide (loc.val < 56) = false := decide_eq_false hG
      by_cases hfm : c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20
      · have hfmt : decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = true := decide_eq_true hfm
        by_cases h56eq : loc.val = 56
        · exact ⟨hfm, h56eq, trivial⟩
        · exfalso
          have h56f : decide (loc.val = 56) = false := decide_eq_false h56eq
          by_cases hF : 56 ≤ loc.val ∧ loc.val < 60
          · have hFt : decide (56 ≤ loc.val ∧ loc.val < 60) = true := decide_eq_true hF
            simp only [hGf, hfmt, h56f, hFt, ofBool, Bool.false_eq_true,
                       ite_true, ite_false, mul_zero, zero_mul, hneg0, zero_add, one_mul, sub_zero] at hn1
            exact hn1 rfl
          · have hFf : decide (56 ≤ loc.val ∧ loc.val < 60) = false := decide_eq_false hF
            simp only [hGf, hfmt, h56f, hFf, ofBool, Bool.false_eq_true,
                       ite_true, ite_false, mul_zero, zero_mul, hneg0, zero_add, sub_zero] at hn0
            exact hn0 rfl
      · exfalso
        have hfmf : decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = false := decide_eq_false hfm
        simp only [hGf, hfmf, ofBool, Bool.false_eq_true,
                   ite_false, mul_zero, zero_mul, hneg0, add_zero] at hn0
        exact hn0 rfl
  | 29 | 30 | 31 =>
    simp only [enc5T]
    refine ⟨htag_ne.2.1.symm, htag_ne.2.2.2.2.1.symm, fun _ => ?_,
            fun h => absurd h htag_ne.2.2.2.2.2.2.2.1⟩
    by_cases hG : loc.val < 56
    · left; exact ⟨hG, by decide⟩
    · exfalso
      simp only [hG, decide_false, ofBool, Bool.false_eq_true, ite_false, mul_zero, hneg0] at hn0
      exact hn0 rfl
  | _ + 32 => omega

/-- **Bus Soundness 1 (`T_XOR6`):** Every active slot emitting `(1, enc4T TAG_XOR6 a b z)`
    satisfies `a.val < 64 ∧ b.val < 64 ∧ z.val = Nat.xor a.val b.val`. -/
theorem logup_xor6_valid {tr : Fin 2048 → Fin 64 → Fp} (hbal : LogUpBalanced tr)
    {r0 : Fin 2048} {s0 : Fin 32} {a b z : Fp}
    (h0 : m2V2Slot tr r0 s0 = (1, enc4T TAG_XOR6 a b z)) :
    a.val < 64 ∧ b.val < 64 ∧ z.val = Nat.xor a.val b.val := by
  obtain ⟨rW, sW, htup, hn0, hn1⟩ := logup_exists_nonunit_writer hbal h0
  rw [← mkRow_eta rW, m2V2Slot_mkRow] at htup hn0 hn1
  let cW := rowComp rW
  let locW := rowLocal rW
  by_cases hc : cW.val < 22
  · rw [ite_eq_left hc] at htup hn0 hn1
    have hcl := active_nonunit_classify cW locW hc (tr (mkRow cW locW)) sW hn0 hn1
    dsimp only at hcl
    rw [htup] at hcl
    exact absurd rfl hcl.1
  · rw [ite_eq_right hc] at htup
    dsimp only at htup
    unfold tableSlotTuple enc4T at htup
    by_cases h6 : cW.val = 22 ∨ cW.val = 23
    · rw [ite_eq_left h6] at htup
      have h1 := congrArg (fun t : LogUpTuple => t.2.1) htup
      have h2 := congrArg (fun t : LogUpTuple => t.2.2.1) htup
      have h3 := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
      dsimp only at h1 h2 h3
      let rowIdx6 := (cW.val - 22) * 64 + locW.val
      let a6 := rowIdx6 / 2
      let b6 := sW.val + 32 * (rowIdx6 % 2)
      have ha6 : a6 < 64 := by omega
      have hb6 : b6 < 64 := by omega
      have hz6 : Nat.xor a6 b6 < 64 := Nat.xor_lt_two_pow (show a6 < 2 ^ 6 by omega) (show b6 < 2 ^ 6 by omega)
      have hP : 64 < P := by decide
      have haV : a.val = a6 := by rw [← h1, ofNat_eq_of_lt (Nat.lt_trans ha6 hP)]
      have hbV : b.val = b6 := by rw [← h2, ofNat_eq_of_lt (Nat.lt_trans hb6 hP)]
      have hzV : z.val = Nat.xor a6 b6 := by rw [← h3, ofNat_eq_of_lt (Nat.lt_trans hz6 hP)]
      rw [haV, hbV, hzV]
      exact ⟨ha6, hb6, rfl⟩
    · rw [ite_eq_right h6] at htup
      have htag := congrArg Prod.fst htup
      dsimp only at htag
      have hne : TAG_XOR7 ≠ TAG_XOR6 := by decide
      exact absurd htag hne

/-- **Bus Soundness 2 (`T_XOR7`):** Every active slot emitting `(1, enc4T TAG_XOR7 a b z)`
    satisfies `a.val < 128 ∧ b.val < 128 ∧ z.val = Nat.xor a.val b.val`. -/
theorem logup_xor7_valid {tr : Fin 2048 → Fin 64 → Fp} (hbal : LogUpBalanced tr)
    {r0 : Fin 2048} {s0 : Fin 32} {a b z : Fp}
    (h0 : m2V2Slot tr r0 s0 = (1, enc4T TAG_XOR7 a b z)) :
    a.val < 128 ∧ b.val < 128 ∧ z.val = Nat.xor a.val b.val := by
  obtain ⟨rW, sW, htup, hn0, hn1⟩ := logup_exists_nonunit_writer hbal h0
  rw [← mkRow_eta rW, m2V2Slot_mkRow] at htup hn0 hn1
  let cW := rowComp rW
  let locW := rowLocal rW
  by_cases hc : cW.val < 22
  · rw [ite_eq_left hc] at htup hn0 hn1
    have hcl := active_nonunit_classify cW locW hc (tr (mkRow cW locW)) sW hn0 hn1
    dsimp only at hcl
    rw [htup] at hcl
    exact absurd rfl hcl.2.1
  · rw [ite_eq_right hc] at htup
    dsimp only at htup
    unfold tableSlotTuple enc4T at htup
    by_cases h6 : cW.val = 22 ∨ cW.val = 23
    · rw [ite_eq_left h6] at htup
      have htag := congrArg Prod.fst htup
      dsimp only at htag
      have hne : TAG_XOR6 ≠ TAG_XOR7 := by decide
      exact absurd htag hne
    · rw [ite_eq_right h6] at htup
      have h1 := congrArg (fun t : LogUpTuple => t.2.1) htup
      have h2 := congrArg (fun t : LogUpTuple => t.2.2.1) htup
      have h3 := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
      dsimp only at h1 h2 h3
      let rowIdx7 := (cW.val - 24) * 64 + locW.val
      let a7 := rowIdx7 / 4
      let b7 := sW.val + 32 * (rowIdx7 % 4)
      have hge24 : 24 ≤ cW.val := by omega
      have ha7 : a7 < 128 := by omega
      have hb7 : b7 < 128 := by omega
      have hz7 : Nat.xor a7 b7 < 128 := Nat.xor_lt_two_pow (show a7 < 2 ^ 7 by omega) (show b7 < 2 ^ 7 by omega)
      have hP : 128 < P := by decide
      have haV : a.val = a7 := by rw [← h1, ofNat_eq_of_lt (Nat.lt_trans ha7 hP)]
      have hbV : b.val = b7 := by rw [← h2, ofNat_eq_of_lt (Nat.lt_trans hb7 hP)]
      have hzV : z.val = Nat.xor a7 b7 := by rw [← h3, ofNat_eq_of_lt (Nat.lt_trans hz7 hP)]
      rw [haV, hbV, hzV]
      exact ⟨ha7, hb7, rfl⟩

/-- Unique state-write output value produced by G-row `(c, loc)` (`loc < 56`) for lane `k : Fin 4`
    (`0 ↦ a2`, `1 ↦ r7Z3`, `2 ↦ c2`, `3 ↦ r8Z2`). -/
def gRowOutVal (col : Fin 64 → Fp) (k : Fin 4) : Fp :=
  let c (i : Nat) (h : i < 64 := by decide) : Fp := col ⟨i, h⟩
  match k.val with
  | 0 => reconB (c 35) (c 36) (c 37) (c 38) (c 39)
  | 1 => c 51 + c 52 * Fp.ofNat 128 + c 53 * Fp.ofNat 8192 + c 54 * Fp.ofNat 524288 +
         c 50 * Fp.ofNat 33554432
  | 2 => reconB (c 45) (c 46) (c 47) (c 48) (c 49)
  | _ => c 63 + c 42 * Fp.ofNat 64 + c 43 * Fp.ofNat 4096 + c 44 * Fp.ofNat 262144 +
         c 40 * Fp.ofNat 16777216 + c 62 * Fp.ofNat 2147483648

/-- **Bus Soundness 3 (`TAG_STATE`):** Every state read `(1, enc5T TAG_STATE c ep idx valR)`
    for `c < 22`, `1 ≤ ep ≤ 14`, `idx < 16` matches the unique G-row writer `(locW, kW)`
    in half-round `ep - 1` with `G_INDICES (locW % 8) kW = idx`! -/
theorem logup_state_read_eq {tr : Fin 2048 → Fin 64 → Fp} (hbal : LogUpBalanced tr)
    {r0 : Fin 2048} {s0 : Fin 32} {c : Fin 22} {ep : Nat} {idx : Fin 16} {valR : Fp}
    (hep1 : 1 ≤ ep) (hep14 : ep ≤ 14)
    (h0 : m2V2Slot tr r0 s0 = (1, enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat ep) (Fp.ofNat idx.val) valR)) :
    ∃ (locW : Fin 64) (kW : Fin 4),
      locW.val < 56 ∧ locW.val / 4 = ep - 1 ∧
      G_INDICES ⟨locW.val % 8, Nat.mod_lt _ (by decide)⟩ kW = idx ∧
      valR = gRowOutVal (tr (mkRow ⟨c.val, by omega⟩ locW)) kW := by
  obtain ⟨rW, sW, htup, hn0, hn1⟩ := logup_exists_nonunit_writer hbal h0
  rw [← mkRow_eta rW, m2V2Slot_mkRow] at htup hn0 hn1
  let cW := rowComp rW
  let locW := rowLocal rW
  by_cases hc : cW.val < 22
  · rw [ite_eq_left hc] at htup hn0 hn1
    have hcl := active_nonunit_classify cW locW hc (tr (mkRow cW locW)) sW hn0 hn1
    have htag : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow cW locW))) (tr (mkRow cW locW)) sW).2.1 = TAG_STATE := by
      rw [htup]; rfl
    have hst := hcl.2.2.1 htag
    have hcomp := evalRowCoordsV2_comp cW locW
    have hloc := evalRowCoordsV2_local cW locW
    dsimp only at hcomp hloc
    obtain ⟨_, _, _, _, _, _, _, _, hCVal⟩ := hcomp
    obtain ⟨_, _, _, hR7, hIsG, _, _, _, _, _, _, _, hEpOut, hIa, hIb, hIc, hId, _, _, _, _, _⟩ := hloc
    have hP : 64 < P := by decide
    rcases hst with ⟨hloc56, hsW⟩ | ⟨_, hloc56eq, hs27⟩
    · -- G-row writer `(cW, locW)` with `sW ∈ {27, 29, 30, 31}`
      have hIsG1 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).isG = 1 := by
        rw [hIsG]; simp only [hloc56, decide_true, ofBool, ite_true]
      have hR70 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).r7 = 0 := by
        rw [hR7]; have h : ¬ (56 ≤ locW.val) := by omega
        simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
      have hmatch : ∀ (k : Fin 4) (sVal : Nat) (hsVal : sVal < 32), sW.val = sVal →
          (sVal = 27 ∧ k = ⟨0, by decide⟩ ∨ sVal = 29 ∧ k = ⟨1, by decide⟩ ∨
           sVal = 30 ∧ k = ⟨2, by decide⟩ ∨ sVal = 31 ∧ k = ⟨3, by decide⟩) →
          ∃ (kW : Fin 4), locW.val / 4 = ep - 1 ∧
            G_INDICES ⟨locW.val % 8, Nat.mod_lt _ (by decide)⟩ kW = idx ∧
            valR = gRowOutVal (tr (mkRow ⟨c.val, by omega⟩ locW)) kW := by
        intro k sVal hsVal hsEq hks
        have hsFin : sW = ⟨sVal, hsVal⟩ := Fin.ext hsEq
        rw [hsFin] at htup
        rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [m2V2ActiveSlot, enc5T] at htup
          rw [hCVal, hEpOut] at htup
          try rw [hIsG1, hR70, one_mul, zero_mul, add_zero] at htup
          try rw [hIa] at htup
          try rw [hIb] at htup
          try rw [hIc] at htup
          try rw [hId] at htup
          have hcEq : Fp.ofNat cW.val = Fp.ofNat c.val := congrArg (fun t : LogUpTuple => t.2.1) htup
          have hepEq : Fp.ofNat (locW.val / 4 + 1) = Fp.ofNat ep := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          have hidxEq := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
          have hvalEq := congrArg (fun t : LogUpTuple => t.2.2.2.2) htup
          dsimp only at hcEq hepEq hidxEq hvalEq
          have hcNat : cW.val = c.val := by
            have := congrArg Fp.val hcEq
            rwa [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at this
          have hepNat : locW.val / 4 + 1 = ep := by
            have := congrArg Fp.val hepEq
            rwa [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at this
          have hidxNat := congrArg Fp.val hidxEq
          rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hidxNat
          have hcFin : rowComp rW = ⟨c.val, by omega⟩ := Fin.ext hcNat
          rw [hcFin] at hvalEq
          exact ⟨_, by omega, Fin.ext hidxNat, hvalEq.symm⟩
      rcases hsW with h27 | h29 | h30 | h31
      · obtain ⟨kW, h1, h2, h3⟩ := hmatch ⟨0, by decide⟩ 27 (by decide) h27 (Or.inl ⟨rfl, rfl⟩)
        exact ⟨locW, kW, hloc56, h1, h2, h3⟩
      · obtain ⟨kW, h1, h2, h3⟩ := hmatch ⟨1, by decide⟩ 29 (by decide) h29 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact ⟨locW, kW, hloc56, h1, h2, h3⟩
      · obtain ⟨kW, h1, h2, h3⟩ := hmatch ⟨2, by decide⟩ 30 (by decide) h30 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        exact ⟨locW, kW, hloc56, h1, h2, h3⟩
      · obtain ⟨kW, h1, h2, h3⟩ := hmatch ⟨3, by decide⟩ 31 (by decide) h31 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        exact ⟨locW, kW, hloc56, h1, h2, h3⟩
    · -- Impossible: `locW = 56` emits `epOut = 15`, contradicting `ep ≤ 14`
      exfalso
      have hsFin : sW = ⟨27, by decide⟩ := Fin.ext hs27
      rw [hsFin] at htup
      simp only [m2V2ActiveSlot, enc5T] at htup
      rw [hEpOut, hloc56eq] at htup
      have hepEq : Fp.ofNat 15 = Fp.ofNat ep := congrArg (fun t : LogUpTuple => t.2.2.1) htup
      have hv := congrArg Fp.val hepEq
      rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv
      omega
  · rw [ite_eq_right hc] at htup
    dsimp only at htup
    unfold tableSlotTuple enc4T at htup
    split at htup
    · exact absurd (congrArg Prod.fst htup) (by decide : TAG_XOR6 ≠ TAG_STATE)
    · exact absurd (congrArg Prod.fst htup) (by decide : TAG_XOR7 ≠ TAG_STATE)

/-- **Bus Soundness 4 (`dir` Constancy Bus):** For every mux compression `c ∈ {0} ∪ {2..20}`
    and `i2 ∈ {1, 2, 3}`, `a2` on finalization row `(c, 56 + i2)` equals `a2` on `(c, 56)`. -/
theorem logup_dir_const {tr : Fin 2048 → Fin 64 → Fp} (hbal : LogUpBalanced tr)
    (c : Fin 32) (hc : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) (i2 : Fin 4) :
    let a2At (j : Fin 4) : Fp :=
      let col := tr (mkRow c ⟨56 + j.val, by omega⟩)
      reconB (col ⟨35, by decide⟩) (col ⟨36, by decide⟩) (col ⟨37, by decide⟩)
             (col ⟨38, by decide⟩) (col ⟨39, by decide⟩)
    a2At i2 = a2At ⟨0, by decide⟩ := by
  dsimp only
  by_cases hi0 : i2.val = 0
  · have : i2 = ⟨0, by decide⟩ := Fin.ext hi0; subst this; rfl
  · let row0 := mkRow c ⟨56 + i2.val, by omega⟩
    have hc22 : c.val < 22 := by omega
    have hcomp := evalRowCoordsV2_comp c ⟨56 + i2.val, by omega⟩
    have hloc := evalRowCoordsV2_local c ⟨56 + i2.val, by omega⟩
    dsimp only at hcomp hloc
    obtain ⟨_, _, hAct, _, _, _, _, hFM, hCVal⟩ := hcomp
    obtain ⟨_, _, _, hR7, hIsG, _, _, hFin, hFin0, _, _, _, hEpOut, _, _, _, _, _, _, _, _, _⟩ := hloc
    have hslot : m2V2Slot tr row0 ⟨27, by decide⟩ =
        (1, enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat 15) (Fp.ofNat 16)
          (reconB (tr row0 ⟨35, by decide⟩) (tr row0 ⟨36, by decide⟩) (tr row0 ⟨37, by decide⟩)
                  (tr row0 ⟨38, by decide⟩) (tr row0 ⟨39, by decide⟩))) := by
      unfold m2V2Slot
      rw [mkRow_comp, mkRow_local, ite_eq_left hc22]
      simp only [m2V2ActiveSlot, row0]
      rw [hAct, hFM, hCVal, hR7, hIsG, hFin, hFin0, hEpOut]
      have hG : ¬ (56 + i2.val < 56) := by omega
      have hF : 56 ≤ 56 + i2.val ∧ 56 + i2.val < 60 := by omega
      have h56n : ¬ (56 + i2.val = 56) := by omega
      have h56ge : 56 ≤ 56 + i2.val := by omega
      have hep : (56 + i2.val) / 4 + 1 = 15 := by omega
      have hneg0 : -(0 : Fp) = 0 := by decide
      have hF' : decide (56 ≤ 56 + i2.val ∧ 56 + i2.val < 60) = true := decide_eq_true hF
      have hfm' : decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = true := decide_eq_true hc
      have h56t : decide (56 ≤ 56 + i2.val) = true := decide_eq_true h56ge
      have hGf : decide (56 + i2.val < 56) = false := decide_eq_false hG
      have h56nf : decide (56 + i2.val = 56) = false := decide_eq_false h56n
      have hc22t : decide (c.val < 22) = true := decide_eq_true hc22
      simp only [hc22t, hfm', hGf, hF', h56nf, h56t, hep,
                 ofBool, Bool.false_eq_true, ite_true, ite_false,
                 mul_zero, zero_mul, one_mul, mul_one, hneg0, zero_add, sub_zero]
    obtain ⟨rW, sW, htup, hn0, hn1⟩ := logup_exists_nonunit_writer hbal hslot
    rw [← mkRow_eta rW, m2V2Slot_mkRow] at htup hn0 hn1
    let cW := rowComp rW
    let locW := rowLocal rW
    by_cases hcW : cW.val < 22
    · rw [ite_eq_left hcW] at htup hn0 hn1
      have hcl := active_nonunit_classify cW locW hcW (tr (mkRow cW locW)) sW hn0 hn1
      have htag : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow cW locW))) (tr (mkRow cW locW)) sW).2.1 = TAG_STATE := by
        rw [htup]; rfl
      have hcompW := evalRowCoordsV2_comp cW locW
      have hlocW := evalRowCoordsV2_local cW locW
      dsimp only at hcompW hlocW
      obtain ⟨_, _, _, _, _, _, _, _, hCValW⟩ := hcompW
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hEpOutW, _, _, _, _, _, _, _, _, _⟩ := hlocW
      have hP : 64 < P := by decide
      rcases hcl.2.2.1 htag with ⟨hloc56, hsW⟩ | ⟨_, hloc56eq, hs27⟩
      · exfalso
        have hepW : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow cW locW))) (tr (mkRow cW locW)) sW).2.2.2.1 =
            Fp.ofNat (locW.val / 4 + 1) := by
          rcases hsW with h | h | h | h
          · have hsF : sW = ⟨27, by decide⟩ := Fin.ext h
            rw [hsF]; unfold m2V2ActiveSlot enc5T; dsimp only; exact hEpOutW
          · have hsF : sW = ⟨29, by decide⟩ := Fin.ext h
            rw [hsF]; unfold m2V2ActiveSlot enc5T; dsimp only; exact hEpOutW
          · have hsF : sW = ⟨30, by decide⟩ := Fin.ext h
            rw [hsF]; unfold m2V2ActiveSlot enc5T; dsimp only; exact hEpOutW
          · have hsF : sW = ⟨31, by decide⟩ := Fin.ext h
            rw [hsF]; unfold m2V2ActiveSlot enc5T; dsimp only; exact hEpOutW
        rw [htup] at hepW
        have hv := congrArg Fp.val hepW
        dsimp only [enc5T] at hv
        rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv
        omega
      · have hsF : sW = ⟨27, by decide⟩ := Fin.ext hs27
        have hlocF : rowLocal rW = ⟨56, by decide⟩ := Fin.ext hloc56eq
        rw [hsF] at htup
        simp only [m2V2ActiveSlot, enc5T] at htup
        rw [hCValW] at htup
        have hcEq : Fp.ofNat cW.val = Fp.ofNat c.val := congrArg (fun t : LogUpTuple => t.2.1) htup
        have hcNat : cW.val = c.val := by
          have := congrArg Fp.val hcEq
          rwa [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at this
        have hcF : rowComp rW = c := Fin.ext hcNat
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.2) htup
        dsimp only at hval
        rw [hcF, hlocF] at hval
        exact hval.symm
    · rw [ite_eq_right hcW] at htup
      dsimp only at htup
      unfold tableSlotTuple enc4T at htup
      split at htup
      · exact absurd (congrArg Prod.fst htup) (by decide : TAG_XOR6 ≠ TAG_STATE)
      · exact absurd (congrArg Prod.fst htup) (by decide : TAG_XOR7 ≠ TAG_STATE)

/-- Unique message-bus writer value for compression `c : Fin 22` and word index `w : Fin 16`:
    - `c = 0`: written on `(0, 60 + i2)` via slots `19 (mx), 14 (col[42]), 21 (my), 15 (col[43])`.
    - `c = 1`: written on `(0, 60 + i2)` (`w < 8`) and `(0, 56 + i2)` (`w ≥ 8`) via slots `17 (col[44]), 18 (col[52])`.
    - `c = 2`: written on `(0, 56 + i2)` via slots `19 (mx), 14 (col[42]), 21 (my), 15 (col[43])`.
    - `c ∈ 3..21`: written on `(c - 1, 56 + i2)` via slots `19 (mx), 14 (col[42]), 21 (my), 15 (col[43])`. -/
def msgWriterVal (tr : Fin 2048 → Fin 64 → Fp) (c : Fin 22) (w : Fin 16) : Fp :=
  if c.val = 0 then
    let i2 := (w.val % 8) / 2
    let col := tr (mkRow ⟨0, by decide⟩ ⟨60 + i2, by omega⟩)
    if w.val < 8 then
      if w.val % 2 = 0 then col ⟨57, by decide⟩ else col ⟨42, by decide⟩
    else
      if w.val % 2 = 0 then col ⟨58, by decide⟩ else col ⟨43, by decide⟩
  else if c.val = 1 then
    let i2 := (w.val % 8) / 2
    let loc := if w.val < 8 then 60 + i2 else 56 + i2
    let col := tr (mkRow ⟨0, by decide⟩ ⟨loc, by dsimp [loc]; split <;> omega⟩)
    if w.val % 2 = 0 then col ⟨44, by decide⟩ else col ⟨52, by decide⟩
  else
    let srcC : Fin 32 := if c.val = 2 then ⟨0, by decide⟩ else ⟨c.val - 1, by omega⟩
    let i2 := (w.val % 8) / 2
    let col := tr (mkRow srcC ⟨56 + i2, by omega⟩)
    if w.val < 8 then
      if w.val % 2 = 0 then col ⟨57, by decide⟩ else col ⟨42, by decide⟩
    else
      if w.val % 2 = 0 then col ⟨58, by decide⟩ else col ⟨43, by decide⟩

/-- **Bus Soundness 5 (`TAG_MSG`):** Every message read `(1, enc4T TAG_MSG c w valR)`
    for `c < 22`, `w < 16` equals the unique `-7` writer value `msgWriterVal tr c w`! -/
theorem logup_msg_read_eq {tr : Fin 2048 → Fin 64 → Fp} (hbal : LogUpBalanced tr)
    {r0 : Fin 2048} {s0 : Fin 32} {c : Fin 22} {w : Fin 16} {valR : Fp}
    (h0 : m2V2Slot tr r0 s0 = (1, enc4T TAG_MSG (Fp.ofNat c.val) (Fp.ofNat w.val) valR)) :
    valR = msgWriterVal tr c w := by
  obtain ⟨rW, sW, htup, hn0, hn1⟩ := logup_exists_nonunit_writer hbal h0
  rw [← mkRow_eta rW, m2V2Slot_mkRow] at htup hn0 hn1
  let cW := rowComp rW
  let locW := rowLocal rW
  by_cases hcW : cW.val < 22
  · rw [ite_eq_left hcW] at htup hn0 hn1
    have hcl := active_nonunit_classify cW locW hcW (tr (mkRow cW locW)) sW hn0 hn1
    have htag : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow cW locW))) (tr (mkRow cW locW)) sW).2.1 = TAG_MSG := by
      rw [htup]; rfl
    have hcompW := evalRowCoordsV2_comp cW locW
    have hlocW := evalRowCoordsV2_local cW locW
    dsimp only at hcompW hlocW
    obtain ⟨_, _, _, hC0W, _, _, _, _, hCValW⟩ := hcompW
    obtain ⟨_, _, _, hR7W, hIsGW, _, _, _, _, _, hI2W, _, _, _, _, _, _, hImxW, hImyW, _, _, _⟩ := hlocW
    have hrcX : (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩ =
        rowBits (mkRow cW locW) ⟨2, by decide⟩ := rfl
    have hP : 64 < P := by decide
    have hEqNat : ∀ a b : Nat, a < 64 → b < 64 → Fp.ofNat a = Fp.ofNat b → a = b := by
      intro a b ha hb h
      have := congrArg Fp.val h
      rwa [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at this
    rcases hcl.2.2.2 htag with ⟨h56, h60, hfm, hsW⟩ | ⟨h60, hc0, hsW⟩ | ⟨h56, hc0, hsW⟩
    · -- Fin-mux writer (`cW ∈ {0, 2..20}`, `56 ≤ locW < 60`, `sW ∈ {14, 15, 19, 21}`)
      have hG0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).isG = 0 := by
        rw [hIsGW]; have h : ¬ (locW.val < 56) := by omega
        simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
      have hR71 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).r7 = 1 := by
        rw [hR7W]; simp only [h56, decide_true, ofBool, ite_true]
      have hx2 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩ = 0 := by
        rw [hrcX, rowBits_lo cW locW 2 (by decide)]; unfold locBits
        have h : (locW.val / 4) % 2 = 0 := by omega
        simp [h, ofBool]
      have himx0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).imx = 0 := by
        rw [hImxW, dite_eq_right (by omega : ¬ locW.val < 56)]
      have himy0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).imy = 0 := by
        rw [hImyW, dite_eq_right (by omega : ¬ locW.val < 56)]
      let targetC : Nat := if cW.val = 0 then 2 else cW.val + 1
      have htarget_lt : targetC < 64 := by dsimp [targetC]; split <;> omega
      have hcMsgEq : (evalRowCoordsV2 (rowBits (mkRow cW locW))).cVal +
          (1 - (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩) *
            (1 + (evalRowCoordsV2 (rowBits (mkRow cW locW))).isC0) = Fp.ofNat targetC := by
        rw [hCValW, hx2, hC0W, sub_zero, one_mul]
        by_cases hc0' : cW.val = 0
        · simp only [targetC, hc0', ite_true, decide_true, ofBool]; decide
        · simp only [targetC, hc0', ite_false, decide_false, ofBool, Bool.false_eq_true, add_zero]
          show Fp.ofNat cW.val + Fp.ofNat 1 = Fp.ofNat (cW.val + 1)
          rw [← ofNat_add]
      have hcMsgEq2 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).cVal +
          (evalRowCoordsV2 (rowBits (mkRow cW locW))).r7 *
            ((1 - (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩) *
              (1 + (evalRowCoordsV2 (rowBits (mkRow cW locW))).isC0)) = Fp.ofNat targetC := by
        rw [hR71, one_mul]; exact hcMsgEq
      have hsrcC : targetC = c.val → c.val ≠ 0 ∧ c.val ≠ 1 ∧
          (if c.val = 2 then (⟨0, by decide⟩ : Fin 32) else ⟨c.val - 1, by omega⟩) = rowComp rW := by
        intro ht
        refine ⟨by dsimp [targetC] at ht; split at ht <;> omega,
                by dsimp [targetC] at ht; split at ht <;> omega, ?_⟩
        ext; split <;> dsimp only [targetC] at ht ⊢ <;> split at ht <;> omega
      rcases hsW with h14 | h15 | h19 | h21
      · have hsF : sW = ⟨14, by decide⟩ := Fin.ext h14
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hG0, hR71, hI2W, hcMsgEq] at htup
        simp only [zero_mul, zero_add, one_mul] at htup
        have hcN : targetC = c.val := hEqNat _ _ htarget_lt (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (1 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [show (1 : Fp) = Fp.ofNat 1 from rfl, ← ofNat_add] at this
        have hwN : 1 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        obtain ⟨hcne0, hcne1, hsrcEq⟩ := hsrcC hcN
        unfold msgWriterVal
        rw [ite_eq_right hcne0, ite_eq_right hcne1, hsrcEq]
        have hlt8 : w.val < 8 := by omega
        have hodd : ¬ (w.val % 2 = 0) := by omega
        have hlocEq : (⟨56 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [ite_eq_left hlt8, ite_eq_right hodd, hlocEq]
        exact hval.symm
      · have hsF : sW = ⟨15, by decide⟩ := Fin.ext h15
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hG0, hR71, hI2W, hcMsgEq] at htup
        simp only [zero_mul, zero_add, one_mul] at htup
        have hcN : targetC = c.val := hEqNat _ _ htarget_lt (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (9 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [← ofNat_add] at this
        have hwN : 9 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        obtain ⟨hcne0, hcne1, hsrcEq⟩ := hsrcC hcN
        unfold msgWriterVal
        rw [ite_eq_right hcne0, ite_eq_right hcne1, hsrcEq]
        have hlt8 : ¬ (w.val < 8) := by omega
        have hodd : ¬ (w.val % 2 = 0) := by omega
        have hlocEq : (⟨56 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [ite_eq_right hlt8, ite_eq_right hodd, hlocEq]
        exact hval.symm
      · have hsF : sW = ⟨19, by decide⟩ := Fin.ext h19
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hcMsgEq2, himx0, hR71, hI2W] at htup
        simp only [zero_add, one_mul] at htup
        have hcN : targetC = c.val := hEqNat _ _ htarget_lt (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwN : 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) (congrArg (fun t : LogUpTuple => t.2.2.1) htup)
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        obtain ⟨hcne0, hcne1, hsrcEq⟩ := hsrcC hcN
        unfold msgWriterVal
        rw [ite_eq_right hcne0, ite_eq_right hcne1, hsrcEq]
        have hlt8 : w.val < 8 := by omega
        have hev : w.val % 2 = 0 := by omega
        have hlocEq : (⟨56 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [ite_eq_left hlt8, ite_eq_left hev, hlocEq]
        exact hval.symm
      · have hsF : sW = ⟨21, by decide⟩ := Fin.ext h21
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hcMsgEq2, himy0, hR71, hI2W] at htup
        simp only [zero_add, one_mul] at htup
        have hcN : targetC = c.val := hEqNat _ _ htarget_lt (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (8 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [← ofNat_add] at this
        have hwN : 8 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        obtain ⟨hcne0, hcne1, hsrcEq⟩ := hsrcC hcN
        unfold msgWriterVal
        rw [ite_eq_right hcne0, ite_eq_right hcne1, hsrcEq]
        have hlt8 : ¬ (w.val < 8) := by omega
        have hev : w.val % 2 = 0 := by omega
        have hlocEq : (⟨56 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [ite_eq_right hlt8, ite_eq_left hev, hlocEq]
        exact hval.symm
    · -- `cW = 0, 60 ≤ locW`, `sW ∈ {14, 15, 19, 21}` (writes `c = 0`)
      have hcW0 : rowComp rW = ⟨0, by decide⟩ := Fin.ext hc0
      have hG0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).isG = 0 := by
        rw [hIsGW]; have h : ¬ (locW.val < 56) := by omega
        simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
      have hR71 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).r7 = 1 := by
        rw [hR7W]; have h : 56 ≤ locW.val := by omega
        simp only [h, decide_true, ofBool, ite_true]
      have hx2 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩ = 1 := by
        rw [hrcX, rowBits_lo cW locW 2 (by decide)]; unfold locBits
        have h : (locW.val / 4) % 2 = 1 := by omega
        simp [h, ofBool]
      have himx0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).imx = 0 := by
        rw [hImxW, dite_eq_right (by omega : ¬ locW.val < 56)]
      have himy0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).imy = 0 := by
        rw [hImyW, dite_eq_right (by omega : ¬ locW.val < 56)]
      have hcMsg0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).cVal +
          (1 - (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩) *
            (1 + (evalRowCoordsV2 (rowBits (mkRow cW locW))).isC0) = Fp.ofNat 0 := by
        rw [hCValW, hc0, hx2, sub_self, zero_mul, add_zero]
      have hcMsg02 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).cVal +
          (evalRowCoordsV2 (rowBits (mkRow cW locW))).r7 *
            ((1 - (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩) *
              (1 + (evalRowCoordsV2 (rowBits (mkRow cW locW))).isC0)) = Fp.ofNat 0 := by
        rw [hR71, one_mul]; exact hcMsg0
      rcases hsW with h14 | h15 | h19 | h21
      · have hsF : sW = ⟨14, by decide⟩ := Fin.ext h14
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hG0, hR71, hI2W, hcMsg0] at htup
        simp only [zero_mul, zero_add, one_mul] at htup
        have hcN : 0 = c.val := hEqNat _ _ (by decide) (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (1 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [show (1 : Fp) = Fp.ofNat 1 from rfl, ← ofNat_add] at this
        have hwN : 1 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        unfold msgWriterVal; rw [ite_eq_left hcN.symm, ite_eq_left (by omega : w.val < 8), ite_eq_right (by omega : ¬ w.val % 2 = 0)]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [hlocEq, ← hcW0]; exact hval.symm
      · have hsF : sW = ⟨15, by decide⟩ := Fin.ext h15
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hG0, hR71, hI2W, hcMsg0] at htup
        simp only [zero_mul, zero_add, one_mul] at htup
        have hcN : 0 = c.val := hEqNat _ _ (by decide) (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (9 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [← ofNat_add] at this
        have hwN : 9 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        unfold msgWriterVal; rw [ite_eq_left hcN.symm, ite_eq_right (by omega : ¬ w.val < 8), ite_eq_right (by omega : ¬ w.val % 2 = 0)]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [hlocEq, ← hcW0]; exact hval.symm
      · have hsF : sW = ⟨19, by decide⟩ := Fin.ext h19
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hcMsg02, himx0, hR71, hI2W] at htup
        simp only [zero_add, one_mul] at htup
        have hcN : 0 = c.val := hEqNat _ _ (by decide) (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwN : 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) (congrArg (fun t : LogUpTuple => t.2.2.1) htup)
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        unfold msgWriterVal; rw [ite_eq_left hcN.symm, ite_eq_left (by omega : w.val < 8), ite_eq_left (by omega : w.val % 2 = 0)]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [hlocEq, ← hcW0]; exact hval.symm
      · have hsF : sW = ⟨21, by decide⟩ := Fin.ext h21
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hcMsg02, himy0, hR71, hI2W] at htup
        simp only [zero_add, one_mul] at htup
        have hcN : 0 = c.val := hEqNat _ _ (by decide) (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (8 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [← ofNat_add] at this
        have hwN : 8 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        unfold msgWriterVal; rw [ite_eq_left hcN.symm, ite_eq_right (by omega : ¬ w.val < 8), ite_eq_left (by omega : w.val % 2 = 0)]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = rowLocal rW := by ext; dsimp only; omega
        rw [hlocEq, ← hcW0]; exact hval.symm
    · -- `cW = 0, 56 ≤ locW`, `sW ∈ {17, 18}` (writes `c = 1`)
      have hcW0 : rowComp rW = ⟨0, by decide⟩ := Fin.ext hc0
      have hG0 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).isG = 0 := by
        rw [hIsGW]; have h : ¬ (locW.val < 56) := by omega
        simp only [h, decide_false, ofBool, Bool.false_eq_true, ite_false]
      have hR71 : (evalRowCoordsV2 (rowBits (mkRow cW locW))).r7 = 1 := by
        rw [hR7W]; simp only [h56, decide_true, ofBool, ite_true]
      let off8 : Nat := if locW.val < 60 then 8 else 0
      have hoff8 : (1 - (evalRowCoordsV2 (rowBits (mkRow cW locW))).x ⟨2, by decide⟩) * Fp.ofNat 8 =
          Fp.ofNat off8 := by
        rw [hrcX, rowBits_lo cW locW 2 (by decide)]; unfold locBits
        by_cases h60' : locW.val < 60
        · have h : (locW.val / 4) % 2 = 0 := by omega
          simp [off8, h60', h, ofBool, sub_zero, one_mul]
        · have h : (locW.val / 4) % 2 = 1 := by omega
          simp only [off8, h60', ite_false, h, beq_self_eq_true, ofBool, ite_true, sub_self, zero_mul]
          rfl
      rcases hsW with h17 | h18
      · have hsF : sW = ⟨17, by decide⟩ := Fin.ext h17
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hG0, hR71, hI2W, hoff8] at htup
        simp only [zero_mul, zero_add, one_mul, mul_one] at htup
        have hcN : 1 = c.val := hEqNat _ _ (by decide) (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (off8 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [← ofNat_add] at this
        have hwN : off8 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by dsimp [off8]; split <;> omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        unfold msgWriterVal
        rw [ite_eq_right (by omega : ¬ c.val = 0), ite_eq_left hcN.symm, ite_eq_left (by dsimp [off8] at hwN; split at hwN <;> omega : w.val % 2 = 0)]
        have hlocEq : (⟨if w.val < 8 then 60 + w.val % 8 / 2 else 56 + w.val % 8 / 2, by split <;> omega⟩ : Fin 64) = rowLocal rW := by
          ext; dsimp [off8] at hwN ⊢; split at hwN <;> split <;> omega
        rw [hlocEq, ← hcW0]; exact hval.symm
      · have hsF : sW = ⟨18, by decide⟩ := Fin.ext h18
        rw [hsF] at htup; unfold m2V2ActiveSlot enc4T at htup; dsimp only at htup
        rw [hG0, hR71, hI2W, hoff8] at htup
        simp only [zero_mul, zero_add, one_mul, mul_one] at htup
        have hcN : 1 = c.val := hEqNat _ _ (by decide) (by omega) (congrArg (fun t : LogUpTuple => t.2.1) htup)
        have hwEq : Fp.ofNat (off8 + 1 + 2 * (locW.val % 4)) = Fp.ofNat w.val := by
          have := congrArg (fun t : LogUpTuple => t.2.2.1) htup
          dsimp only at this; rwa [show (1 : Fp) = Fp.ofNat 1 from rfl, ← ofNat_add, ← ofNat_add] at this
        have hwN : off8 + 1 + 2 * (locW.val % 4) = w.val := hEqNat _ _ (by dsimp [off8]; split <;> omega) (by omega) hwEq
        have hval := congrArg (fun t : LogUpTuple => t.2.2.2.1) htup
        dsimp only at hval
        unfold msgWriterVal
        rw [ite_eq_right (by omega : ¬ c.val = 0), ite_eq_left hcN.symm, ite_eq_right (by dsimp [off8] at hwN; split at hwN <;> omega : ¬ w.val % 2 = 0)]
        have hlocEq : (⟨if w.val < 8 then 60 + w.val % 8 / 2 else 56 + w.val % 8 / 2, by split <;> omega⟩ : Fin 64) = rowLocal rW := by
          ext; dsimp [off8] at hwN ⊢; split at hwN <;> split <;> omega
        rw [hlocEq, ← hcW0]; exact hval.symm
  · rw [ite_eq_right hcW] at htup
    dsimp only at htup
    unfold tableSlotTuple enc4T at htup
    split at htup
    · exact absurd (congrArg Prod.fst htup) (by decide : TAG_XOR6 ≠ TAG_MSG)
    · exact absurd (congrArg Prod.fst htup) (by decide : TAG_XOR7 ≠ TAG_MSG)

/-! ## 7. Per-G-Row, Per-Compression, & End-to-End Unconditional Soundness (`AIR ⇒ M2`) -/

/-- Helper: extract the `k`-th constraint from `m2V2AirConstraints` vanishing on `row`. -/
private theorem air_constraint_zero {tr : Fin 2048 → Fin 64 → Fp} {pubRoot pubNf : Fin 8 → Nat}
    (hsat : M2V2AirSatisfied tr pubRoot pubNf) (row : Fin 2048) (k : Fin 29) :
    (m2V2AirConstraints (evalRowCoordsV2 (rowBits row)) (tr row) pubRoot pubNf)[k.val]'(by
      rw [m2V2AirConstraints_length]; exact k.isLt) = 0 :=
  hsat.1 row _ (List.getElem_mem _)

/-- Helper: foldl of 4-element `eq2` dot product on boolean row `loc`. -/
private theorem eq2_dot4_local (c : Fin 32) (loc : Fin 64) (f : Fin 4 → Nat) :
    (List.finRange 4).foldl
      (fun acc i => acc + (evalRowCoordsV2 (rowBits (mkRow c loc))).eq2 i * Fp.ofNat (f i)) 0 =
    Fp.ofNat (f ⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩) := by
  have hloc := evalRowCoordsV2_local c loc
  dsimp only at hloc
  obtain ⟨heq2, _⟩ := hloc
  have h0 := heq2 ⟨0, by decide⟩
  have h1 := heq2 ⟨1, by decide⟩
  have h2 := heq2 ⟨2, by decide⟩
  have h3 := heq2 ⟨3, by decide⟩
  simp only [List.finRange, List.ofFn, Fin.foldr]
  change (((0 + (evalRowCoordsV2 (rowBits (mkRow c loc))).eq2 ⟨0, by decide⟩ * Fp.ofNat (f ⟨0, by decide⟩)) +
           (evalRowCoordsV2 (rowBits (mkRow c loc))).eq2 ⟨1, by decide⟩ * Fp.ofNat (f ⟨1, by decide⟩)) +
          (evalRowCoordsV2 (rowBits (mkRow c loc))).eq2 ⟨2, by decide⟩ * Fp.ofNat (f ⟨2, by decide⟩)) +
         (evalRowCoordsV2 (rowBits (mkRow c loc))).eq2 ⟨3, by decide⟩ * Fp.ofNat (f ⟨3, by decide⟩) = _
  rw [h0, h1, h2, h3]
  have hm : loc.val % 4 = 0 ∨ loc.val % 4 = 1 ∨ loc.val % 4 = 2 ∨ loc.val % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm
  · have hfin : (⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨0, by decide⟩ := Fin.ext hm
    rw [hfin, hm]
    simp [ofBool, one_mul, zero_mul, add_zero, zero_add]
  · have hfin : (⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨1, by decide⟩ := Fin.ext hm
    rw [hfin, hm]
    simp [ofBool, one_mul, zero_mul, add_zero, zero_add]
  · have hfin : (⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨2, by decide⟩ := Fin.ext hm
    rw [hfin, hm]
    simp [ofBool, one_mul, zero_mul, add_zero, zero_add]
  · have hfin : (⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = ⟨3, by decide⟩ := Fin.ext hm
    rw [hfin, hm]
    simp [ofBool, one_mul, zero_mul, add_zero, zero_add]

/-- **Per-G-Row Theorem (`g_row_computes_blake3G`):**
    On any active G-row `(c, r, g)` (`c < 22`, `r < 7`, `g < 8`), assuming `M2V2AirSatisfied`
    and `aIn, cIn < 2^32`, the 4 state-write outputs `(a2, r7Z3, c2, r8Z2)` are strictly `< 2^32`
    and equal exact 32-bit `blake3G aIn bIn cIn dIn (extractWord mx) (extractWord my)`, while
    `mx` and `my` equal `msgWriterVal tr c (MSG_SCHED r g 0/1)`! -/
theorem g_row_computes_blake3G {tr : Fin 2048 → Fin 64 → Fp} {pubRoot pubNf : Fin 8 → Nat}
    (hsat : M2V2AirSatisfied tr pubRoot pubNf) (c : Fin 22) (r : Fin 7) (g : Fin 8)
    (haIn_lt : (tr (mkRow ⟨c.val, by omega⟩ ⟨8 * r.val + g.val, by omega⟩) ⟨55, by decide⟩).val < 2 ^ 32)
    (hcIn_lt : (tr (mkRow ⟨c.val, by omega⟩ ⟨8 * r.val + g.val, by omega⟩) ⟨56, by decide⟩).val < 2 ^ 32) :
    let loc : Fin 64 := ⟨8 * r.val + g.val, by omega⟩
    let col := tr (mkRow ⟨c.val, by omega⟩ loc)
    let dIn := reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                      (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)
    let bIn := reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                      (col ⟨18, by decide⟩) (col ⟨19, by decide⟩)
    let mx := col ⟨57, by decide⟩
    let my := col ⟨58, by decide⟩
    let res := blake3G (col ⟨55, by decide⟩).val bIn.val (col ⟨56, by decide⟩).val dIn.val
                       (extractWord mx) (extractWord my)
    mx = msgWriterVal tr c (MSG_SCHED r g ⟨0, by decide⟩) ∧
    my = msgWriterVal tr c (MSG_SCHED r g ⟨1, by decide⟩) ∧
    (gRowOutVal col ⟨0, by decide⟩).val = res.1 ∧
    (gRowOutVal col ⟨1, by decide⟩).val = res.2.1 ∧
    (gRowOutVal col ⟨2, by decide⟩).val = res.2.2.1 ∧
    (gRowOutVal col ⟨3, by decide⟩).val = res.2.2.2 ∧
    (gRowOutVal col ⟨0, by decide⟩).val < 2 ^ 32 ∧
    (gRowOutVal col ⟨1, by decide⟩).val < 2 ^ 32 ∧
    (gRowOutVal col ⟨2, by decide⟩).val < 2 ^ 32 ∧
    (gRowOutVal col ⟨3, by decide⟩).val < 2 ^ 32 := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let loc : Fin 64 := ⟨8 * r.val + g.val, by omega⟩
  let row := mkRow cF loc
  let col := tr row
  have hc22 : cF.val < 22 := c.isLt
  have hloc56 : loc.val < 56 := by dsimp [loc]; omega
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, hAct, hC0, _, _, hC47, hFM, hCVal⟩ := hcomp
  obtain ⟨_, _, _, hR7, hIsG, _, _, hFin, _, h60, _, _, _, _, _, _, _, hImx, hImy, _, _, _⟩ := hloc
  have hAct1 : (evalRowCoordsV2 (rowBits row)).isAct = 1 := by
    rw [hAct]; simp only [decide_eq_true hc22, ofBool, ite_true]
  have hIsG1 : (evalRowCoordsV2 (rowBits row)).isG = 1 := by
    rw [hIsG]; simp only [decide_eq_true hloc56, ofBool, ite_true]
  have hR70 : (evalRowCoordsV2 (rowBits row)).r7 = 0 := by
    rw [hR7]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  have hFin0' : (evalRowCoordsV2 (rowBits row)).isFin = 0 := by
    rw [hFin]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
  have h600 : (evalRowCoordsV2 (rowBits row)).is60_63 = 0 := by
    rw [h60]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  have hImxEq : (evalRowCoordsV2 (rowBits row)).imx = Fp.ofNat (MSG_SCHED r g ⟨0, by decide⟩).val := by
    rw [hImx, dite_eq_left hloc56]
    have hr' : (⟨loc.val / 8, by omega⟩ : Fin 7) = r := by ext; dsimp [loc]; omega
    have hg' : (⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = g := by ext; dsimp [loc]; omega
    rw [hr', hg']
  have hImyEq : (evalRowCoordsV2 (rowBits row)).imy = Fp.ofNat (MSG_SCHED r g ⟨1, by decide⟩).val := by
    rw [hImy, dite_eq_left hloc56]
    have hr' : (⟨loc.val / 8, by omega⟩ : Fin 7) = r := by ext; dsimp [loc]; omega
    have hg' : (⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = g := by ext; dsimp [loc]; omega
    rw [hr', hg']
  -- Helper to extract XOR6 / XOR7 lookups on this G-row
  have hslot_act : ∀ s : Fin 32, m2V2Slot tr row s = m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s := by
    intro s; dsimp [row]; rw [m2V2Slot_mkRow, ite_eq_left hc22]
  have hxor6 : ∀ (s : Fin 32) (a b z : Fp),
      m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s = (1, enc4T TAG_XOR6 a b z) →
      a.val < 64 ∧ b.val < 64 ∧ z.val = Nat.xor a.val b.val := by
    intro s a b z hs
    exact logup_xor6_valid hsat.2 (by rw [hslot_act s]; exact hs)
  have hxor7 : ∀ (s : Fin 32) (a b z : Fp),
      m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s = (1, enc4T TAG_XOR7 a b z) →
      a.val < 128 ∧ b.val < 128 ∧ z.val = Nat.xor a.val b.val := by
    intro s a b z hs
    exact logup_xor7_valid hsat.2 (by rw [hslot_act s]; exact hs)
  -- Extract all 22 XOR lookups!
  have hx0_0 := hxor6 ⟨1, by decide⟩ (col ⟨0, by decide⟩) (col ⟨5, by decide⟩) (col ⟨10, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', add_zero, one_mul])
  have hx0_1 := hxor6 ⟨2, by decide⟩ (col ⟨1, by decide⟩) (col ⟨6, by decide⟩) (col ⟨11, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', add_zero, one_mul])
  have hx0_2 := hxor7 ⟨0, by decide⟩ (col ⟨2, by decide⟩) (col ⟨7, by decide⟩) (col ⟨12, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx0_3 := hxor7 ⟨4, by decide⟩ (col ⟨3, by decide⟩) (col ⟨8, by decide⟩) (col ⟨13, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx0_4 := hxor6 ⟨3, by decide⟩ (col ⟨4, by decide⟩) (col ⟨9, by decide⟩) (col ⟨14, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', add_zero, one_mul])
  have hx1_0 := hxor6 ⟨5, by decide⟩ (col ⟨15, by decide⟩) (col ⟨20, by decide⟩) (col ⟨25, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', add_zero, one_mul])
  have hx1_1 := hxor6 ⟨6, by decide⟩ (col ⟨16, by decide⟩) (col ⟨21, by decide⟩) (col ⟨26, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', add_zero, one_mul])
  have hx1_2 := hxor7 ⟨8, by decide⟩ (col ⟨17, by decide⟩) (col ⟨22, by decide⟩) (col ⟨27, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx1_3 := hxor7 ⟨12, by decide⟩ (col ⟨18, by decide⟩) (col ⟨23, by decide⟩) (col ⟨28, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx1_4 := hxor6 ⟨7, by decide⟩ (col ⟨19, by decide⟩) (col ⟨24, by decide⟩) (col ⟨29, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', add_zero, one_mul])
  have hx2_0 := hxor7 ⟨16, by decide⟩ (col ⟨30, by decide⟩) (col ⟨35, by decide⟩) (col ⟨40, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx2_1 := hxor7 ⟨20, by decide⟩ (col ⟨31, by decide⟩) (col ⟨36, by decide⟩) (col ⟨41, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx2_2 := hxor6 ⟨14, by decide⟩ (col ⟨32, by decide⟩) (col ⟨37, by decide⟩) (col ⟨42, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', h600, hR70]
    simp only [add_zero, one_mul, mul_zero, zero_mul, sub_zero])
  have hx2_3 := hxor6 ⟨15, by decide⟩ (col ⟨33, by decide⟩) (col ⟨38, by decide⟩) (col ⟨43, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hFin0', h600, hR70]
    simp only [add_zero, one_mul, mul_zero, zero_mul, sub_zero])
  have hx2_4 := hxor6 ⟨17, by decide⟩ (col ⟨34, by decide⟩) (col ⟨39, by decide⟩) (col ⟨44, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hR70]
    simp only [add_zero, one_mul, mul_zero, zero_mul, sub_zero])
  have hx3_0 := hxor7 ⟨24, by decide⟩ (col ⟨27, by decide⟩) (col ⟨45, by decide⟩) (col ⟨50, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx3_1 := hxor7 ⟨28, by decide⟩ (col ⟨28, by decide⟩) (col ⟨46, by decide⟩) (col ⟨51, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, h600]
    simp only [add_zero, one_mul, mul_zero, zero_mul])
  have hx3_2 := hxor6 ⟨18, by decide⟩ (col ⟨29, by decide⟩) (col ⟨47, by decide⟩) (col ⟨52, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, hR70]
    simp only [add_zero, one_mul, mul_zero, zero_mul, sub_zero])
  have hx3_3 := hxor6 ⟨9, by decide⟩ (col ⟨25, by decide⟩) (col ⟨48, by decide⟩) (col ⟨53, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, one_mul])
  have hx3_4 := hxor6 ⟨10, by decide⟩ (col ⟨26, by decide⟩) (col ⟨49, by decide⟩) (col ⟨54, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, one_mul])
  let hi3 := col ⟨59, by decide⟩ + col ⟨60, by decide⟩ * Fp.ofNat 2 + col ⟨61, by decide⟩ * Fp.ofNat 4
  let lo4 := col ⟨12, by decide⟩ - hi3 * Fp.ofNat 16
  have hlo4_xor := hxor6 ⟨11, by decide⟩ lo4 (Fp.ofNat 48) (lo4 + Fp.ofNat 48) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, one_mul])
  have hz2hi6_xor := hxor6 ⟨13, by decide⟩ (col ⟨63, by decide⟩) 0 (col ⟨63, by decide⟩) (by
    simp only [m2V2ActiveSlot]; rw [hAct1, hIsG1, one_mul])
  -- Extract message reads `mx` and `my`!
  have hmx_eq : col ⟨57, by decide⟩ = msgWriterVal tr c (MSG_SCHED r g ⟨0, by decide⟩) :=
    logup_msg_read_eq hsat.2 (r0 := row) (s0 := ⟨19, by decide⟩) (by
      rw [hslot_act ⟨19, by decide⟩]; simp only [m2V2ActiveSlot]
      rw [hAct1, hIsG1, hFin0', h600, hR70, hCVal, hImxEq]
      simp only [add_zero, one_mul, mul_zero, zero_mul, sub_zero]; rfl)
  have hmy_eq : col ⟨58, by decide⟩ = msgWriterVal tr c (MSG_SCHED r g ⟨1, by decide⟩) :=
    logup_msg_read_eq hsat.2 (r0 := row) (s0 := ⟨21, by decide⟩) (by
      rw [hslot_act ⟨21, by decide⟩]; simp only [m2V2ActiveSlot]
      rw [hAct1, hIsG1, hFin0', h600, hR70, hCVal, hImyEq]
      simp only [add_zero, one_mul, mul_zero, zero_mul, sub_zero]; rfl)
  -- Extract AIR constraints 0..9!
  have hc0 := air_constraint_zero hsat row ⟨0, by decide⟩
  have hc1 := air_constraint_zero hsat row ⟨1, by decide⟩
  have hc2 := air_constraint_zero hsat row ⟨2, by decide⟩
  have hc3 := air_constraint_zero hsat row ⟨3, by decide⟩
  have hc4 := air_constraint_zero hsat row ⟨4, by decide⟩
  have hc5 := air_constraint_zero hsat row ⟨5, by decide⟩
  have hc6 := air_constraint_zero hsat row ⟨6, by decide⟩
  have hc7 := air_constraint_zero hsat row ⟨7, by decide⟩
  have hc8 := air_constraint_zero hsat row ⟨8, by decide⟩
  have hc9 := air_constraint_zero hsat row ⟨9, by decide⟩
  simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
             hAct1, hIsG1, hFin0', one_mul, add_zero] at hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9
  -- Limb bounds for `z0, z1, z2, z3`
  have hz0_lt : (col ⟨10, by decide⟩).val < 64 ∧ (col ⟨11, by decide⟩).val < 64 ∧
      (col ⟨12, by decide⟩).val < 128 ∧ (col ⟨13, by decide⟩).val < 128 ∧ (col ⟨14, by decide⟩).val < 64 :=
    ⟨hx0_0.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx0_1.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx0_2.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx0_3.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx0_4.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega)⟩
  have hz1_lt : (col ⟨25, by decide⟩).val < 64 ∧ (col ⟨26, by decide⟩).val < 64 ∧
      (col ⟨27, by decide⟩).val < 128 ∧ (col ⟨28, by decide⟩).val < 128 ∧ (col ⟨29, by decide⟩).val < 64 :=
    ⟨hx1_0.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx1_1.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx1_2.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx1_3.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx1_4.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega)⟩
  have hz2_lt : (col ⟨40, by decide⟩).val < 128 ∧ (col ⟨41, by decide⟩).val < 128 ∧
      (col ⟨42, by decide⟩).val < 64 ∧ (col ⟨43, by decide⟩).val < 64 ∧ (col ⟨44, by decide⟩).val < 64 :=
    ⟨hx2_0.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx2_1.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx2_2.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx2_3.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx2_4.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega)⟩
  have hz3_lt : (col ⟨50, by decide⟩).val < 128 ∧ (col ⟨51, by decide⟩).val < 128 ∧
      (col ⟨52, by decide⟩).val < 64 ∧ (col ⟨53, by decide⟩).val < 64 ∧ (col ⟨54, by decide⟩).val < 64 :=
    ⟨hx3_0.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx3_1.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 7 by omega) (show _ < 2 ^ 7 by omega),
     hx3_2.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx3_3.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega),
     hx3_4.2.2 ▸ Nat.xor_lt_two_pow (show _ < 2 ^ 6 by omega) (show _ < 2 ^ 6 by omega)⟩
  -- Word `< 2^32` bounds
  have ha1_lt := (reconA_val hx0_0.2.1 hx0_1.2.1 hx0_2.2.1 hx0_3.2.1 hx0_4.2.1).2
  have hbIn_lt := (reconA_val hx1_0.1 hx1_1.1 hx1_2.1 hx1_3.1 hx1_4.1).2
  have hc1_lt := (reconA_val hx1_0.2.1 hx1_1.2.1 hx1_2.2.1 hx1_3.2.1 hx1_4.2.1).2
  have hd1_lt := (reconB_val hx2_0.1 hx2_1.1 hx2_2.1 hx2_3.1 hx2_4.1).2
  have ha2_lt := (reconB_val hx2_0.2.1 hx2_1.2.1 hx2_2.2.1 hx2_3.2.1 hx2_4.2.1).2
  have hc2_lt := (reconB_val hx3_0.2.1 hx3_1.2.1 hx3_2.2.1 hx3_3.2.1 hx3_4.2.1).2
  -- Step 0: `a1 = aIn + bIn + extractWord mx`, `z0 = dIn XOR a1`, `d1 = ROTR16(z0)`
  have ha1_eq := carry3_extract haIn_lt hbIn_lt ha1_lt hc0
  have hz0_eq := reconA_xor hx0_0.1 hx0_1.1 hx0_2.1 hx0_3.1 hx0_4.1
                            hx0_0.2.1 hx0_1.2.1 hx0_2.2.1 hx0_3.2.1 hx0_4.2.1
                            hx0_0.2.2 hx0_1.2.2 hx0_2.2.2 hx0_3.2.2 hx0_4.2.2
  have h48val : (Fp.ofNat 48).val = 48 := by decide
  have hr16 := rotr16_exact hz0_lt.1 hz0_lt.2.1 hz0_lt.2.2.1 hz0_lt.2.2.2.1 hz0_lt.2.2.2.2
    hc4 hc5 hc6 ⟨hlo4_xor.1, by rw [← h48val]; exact hlo4_xor.2.2⟩
  have hd1_eq : (reconB (col ⟨30, by decide⟩) (col ⟨31, by decide⟩) (col ⟨32, by decide⟩)
                        (col ⟨33, by decide⟩) (col ⟨34, by decide⟩)).val =
      rotr32 16 (xor32 (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                               (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)).val
                       (reconA (col ⟨5, by decide⟩) (col ⟨6, by decide⟩) (col ⟨7, by decide⟩)
                               (col ⟨8, by decide⟩) (col ⟨9, by decide⟩)).val) := by
    rw [sub_eq_zero.mp hc7, hr16.1, hz0_eq]
  -- Step 1: `c1 = cIn + d1`, `z1 = bIn XOR c1`, `b1 = ROTR12(z1)`
  have hc1_eq := carry2_exact hcIn_lt hd1_lt hc1_lt hc1
  have hz1_eq := reconA_xor hx1_0.1 hx1_1.1 hx1_2.1 hx1_3.1 hx1_4.1
                            hx1_0.2.1 hx1_1.2.1 hx1_2.2.1 hx1_3.2.1 hx1_4.2.1
                            hx1_0.2.2 hx1_1.2.2 hx1_2.2.2 hx1_3.2.2 hx1_4.2.2
  have hb1 := rotr12_exact hz1_lt.1 hz1_lt.2.1 hz1_lt.2.2.1 hz1_lt.2.2.2.1 hz1_lt.2.2.2.2
  -- Step 2: `a2 = a1 + b1 + extractWord my`, `z2 = d1 XOR a2`, `r8Z2 = ROTR8(z2)`
  have ha2_eq := carry3_extract ha1_lt hb1.2 ha2_lt hc2
  have hz2_eq := reconB_xor hx2_0.1 hx2_1.1 hx2_2.1 hx2_3.1 hx2_4.1
                            hx2_0.2.1 hx2_1.2.1 hx2_2.2.1 hx2_3.2.1 hx2_4.2.1
                            hx2_0.2.2 hx2_1.2.2 hx2_2.2.2 hx2_3.2.2 hx2_4.2.2
  have hr8 := rotr8_exact hz2_lt.1 hz2_lt.2.1 hz2_lt.2.2.1 hz2_lt.2.2.2.1 hz2_lt.2.2.2.2
    hc8 hz2hi6_xor.1 hc9
  -- Step 3: `c2 = c1 + r8Z2`, `z3 = b1 XOR c2`, `r7Z3 = ROTR7(z3)`
  have hc2_eq := carry2_exact hc1_lt hr8.2 hc2_lt hc3
  have hz3_eq := reconB_xor hx3_0.1 hx3_1.1 hx3_2.1 hx3_3.1 hx3_4.1
                            hx3_0.2.1 hx3_1.2.1 hx3_2.2.1 hx3_3.2.1 hx3_4.2.1
                            hx3_0.2.2 hx3_1.2.2 hx3_2.2.2 hx3_3.2.2 hx3_4.2.2
  have hr7 := rotr7_exact hz3_lt.1 hz3_lt.2.1 hz3_lt.2.2.1 hz3_lt.2.2.2.1 hz3_lt.2.2.2.2
  -- Assemble `blake3G`!
  simp only [gRowOutVal, blake3G]
  refine ⟨hmx_eq, hmy_eq, ?_, ?_, ?_, ?_, ha2_lt, hr7.2, hc2_lt, hr8.2⟩
  · rw [ha2_eq, hb1.1, hz1_eq, hc1_eq, hd1_eq, ha1_eq]
  · rw [hr7.1, hz3_eq, hc2_eq, hr8.1, hz2_eq, ha2_eq, hb1.1, hz1_eq, hc1_eq, hd1_eq, ha1_eq]
  · rw [hc2_eq, hr8.1, hz2_eq, ha2_eq, hb1.1, hz1_eq, hc1_eq, hd1_eq, ha1_eq]
  · rw [hr8.1, hz2_eq, ha2_eq, hb1.1, hz1_eq, hc1_eq, hd1_eq, ha1_eq]

private theorem blake3_epoch0_init (blk : Fin 16 → Nat) (flags : Nat) (hfl : flags < 2 ^ 32) (j : Fin 4) :
    blake3EpochState blk flags 0 (G_INDICES ⟨j.val, by omega⟩ ⟨0, by decide⟩) = BLAKE3_IV ⟨j.val, by omega⟩ ∧
    blake3EpochState blk flags 0 (G_INDICES ⟨j.val, by omega⟩ ⟨1, by decide⟩) = BLAKE3_IV ⟨4 + j.val, by omega⟩ ∧
    blake3EpochState blk flags 0 (G_INDICES ⟨j.val, by omega⟩ ⟨2, by decide⟩) = BLAKE3_IV ⟨j.val, by omega⟩ ∧
    blake3EpochState blk flags 0 (G_INDICES ⟨j.val, by omega⟩ ⟨3, by decide⟩) =
      (match j.val with | 2 => 64 | 3 => flags | _ => 0) := by
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl, rfl⟩
  | 3 =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [blake3EpochState, blake3InitState, G_INDICES]
    exact Nat.mod_eq_of_lt hfl
  | _ + 4 => omega

/-- Helper: G-row outputs at half-round `ep ∈ 1..14` match `blake3EpochState` lane-for-lane! -/
private theorem comp_epoch_sound {tr : Fin 2048 → Fin 64 → Fp} {pubRoot pubNf : Fin 8 → Nat}
    (hsat : M2V2AirSatisfied tr pubRoot pubNf) (c : Fin 22) :
    let blk : Fin 16 → Nat := fun w => extractWord (msgWriterVal tr c w)
    ∀ (ep : Nat), 1 ≤ ep → ep ≤ 14 →
      ∀ (loc : Fin 64) (k : Fin 4), loc.val / 4 = ep - 1 →
        let idx := G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ k
        let out := gRowOutVal (tr (mkRow ⟨c.val, by omega⟩ loc)) k
        out.val = blake3EpochState blk (compFlags c.val) ep idx ∧ out.val < 2 ^ 32 := by
  intro blk ep
  induction ep with
  | zero => intro h1; omega
  | succ ep' ih =>
    intro _ hep14 loc k hdiv
    let cF : Fin 32 := ⟨c.val, by omega⟩
    let row := mkRow cF loc
    let col := tr row
    have hloc56 : loc.val < 56 := by omega
    let r : Fin 7 := ⟨loc.val / 8, by omega⟩
    let g : Fin 8 := ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩
    have hlocEq : loc = ⟨8 * r.val + g.val, by omega⟩ := by ext; dsimp [r, g]; omega
    let isDiag : Bool := (ep' % 2 == 1)
    let j : Fin 4 := ⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩
    have hgEq : g = ⟨(if isDiag then 4 else 0) + j.val, by cases isDiag <;> simp <;> omega⟩ := by
      ext; dsimp [g, isDiag, j]
      by_cases hodd : ep' % 2 = 1
      · simp [hodd]; omega
      · have hev : ep' % 2 = 0 := by omega
        simp [hev]; omega
    have hrEq : r = ⟨(ep' / 2) % 7, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [r]; omega
    -- Show inputs `(aIn, bIn, cIn, dIn)` equal `blake3EpochState blk (compFlags c) ep'` at `(ia, ib, ic, id)` and `< 2^32`!
    have hin :
        (col ⟨55, by decide⟩).val = blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨0, by decide⟩) ∧
        (reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                (col ⟨18, by decide⟩) (col ⟨19, by decide⟩)).val =
          blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨1, by decide⟩) ∧
        (col ⟨56, by decide⟩).val = blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨2, by decide⟩) ∧
        (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)).val =
          blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨3, by decide⟩) ∧
        (col ⟨55, by decide⟩).val < 2 ^ 32 ∧ (col ⟨56, by decide⟩).val < 2 ^ 32 := by
      cases ep' with
      | zero =>
        -- Direct analytic BLAKE3_IV on `loc < 4` (constraints 10..13)!
        have hloc4 : loc.val < 4 := by omega
        have hcomp := evalRowCoordsV2_comp cF loc
        have hloc' := evalRowCoordsV2_local cF loc
        dsimp only at hcomp hloc'
        obtain ⟨_, _, hAct, hC0, hC1, _, _, _, _⟩ := hcomp
        obtain ⟨heq2, _, _, _, _, hIsIv, _, _, _, _, _, _, _, _, _, _, _, _, _, hIvA, hIvB, hIvD⟩ := hloc'
        have hAct1 : (evalRowCoordsV2 (rowBits row)).isAct = 1 := by
          rw [hAct]; simp only [cF, decide_eq_true c.isLt, ofBool, ite_true]
        have hIv1 : (evalRowCoordsV2 (rowBits row)).isIv = 1 := by
          rw [hIsIv]; simp only [decide_eq_true hloc4, ofBool, ite_true]
        have hc10 := air_constraint_zero hsat row ⟨10, by decide⟩
        have hc11 := air_constraint_zero hsat row ⟨11, by decide⟩
        have hc12 := air_constraint_zero hsat row ⟨12, by decide⟩
        have hc13 := air_constraint_zero hsat row ⟨13, by decide⟩
        simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
                   hAct1, hIv1, one_mul] at hc10 hc11 hc12 hc13
        have haEq : col ⟨55, by decide⟩ = Fp.ofNat (BLAKE3_IV ⟨loc.val % 4, by omega⟩) := by
          have h := sub_eq_zero.mp hc10; rw [hIvA] at h; exact h
        have hbEq : reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                           (col ⟨18, by decide⟩) (col ⟨19, by decide⟩) =
            Fp.ofNat (BLAKE3_IV ⟨4 + loc.val % 4, by omega⟩) := by
          have h := sub_eq_zero.mp hc11; rw [hIvB] at h; exact h
        have hcEq : col ⟨56, by decide⟩ = Fp.ofNat (BLAKE3_IV ⟨loc.val % 4, by omega⟩) := by
          have h := sub_eq_zero.mp hc12; rw [hIvA] at h; exact h
        have hdEq : reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                           (col ⟨3, by decide⟩) (col ⟨4, by decide⟩) =
            Fp.ofNat (match loc.val % 4 with | 2 => 64 | 3 => compFlags c.val | _ => 0) := by
          have hsub := sub_eq_zero.mp hc13
          rw [hIvD, hC0, hC1, heq2 ⟨3, by decide⟩] at hsub
          have hd' : reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                            (col ⟨3, by decide⟩) (col ⟨4, by decide⟩) =
              Fp.ofNat (match loc.val % 4 with | 2 => 64 | 3 => 0x0B | _ => 0) +
              Fp.ofBool (loc.val % 4 = 3) * (Fp.ofBool (cF.val = 0) * Fp.ofNat 0x20 +
                                              Fp.ofBool (cF.val = 1) * Fp.ofNat 0x40) := by
            have hcancel := sub_add_cancel (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                              (col ⟨3, by decide⟩) (col ⟨4, by decide⟩))
                            (Fp.ofNat (match loc.val % 4 with | 2 => 64 | 3 => 0x0B | _ => 0))
            rw [← hcancel]; dsimp [col] at hsub ⊢; rw [hsub, add_comm]; rfl
          rw [hd']
          by_cases h3 : loc.val % 4 = 3
          · rw [h3]; simp only [decide_true, ofBool, ite_true, one_mul]
            by_cases hc0' : c.val = 0
            · have hc1' : ¬ (c.val = 1) := by omega
              simp only [cF, compFlags, hc0', decide_true,
                         ite_true, one_mul]
              decide
            · by_cases hc1' : c.val = 1
              · simp only [cF, compFlags, hc1', decide_true,
                           ite_true, one_mul]
                decide
              · simp only [cF, hc0', hc1', decide_false, Bool.false_eq_true, ite_false,
                           zero_mul, add_zero]
                have hcf : compFlags c.val = 0x0B := by
                  unfold compFlags; cases h : c.val with
                  | zero => omega
                  | succ n => cases n with | zero => omega | succ _ => rfl
                rw [hcf]
          · have h3f : decide (loc.val % 4 = 3) = false := decide_eq_false h3
            simp only [h3f, ofBool, Bool.false_eq_true, ite_false, zero_mul, add_zero]
            have hcases : loc.val % 4 = 0 ∨ loc.val % 4 = 1 ∨ loc.val % 4 = 2 := by omega
            rcases hcases with h | h | h <;> simp [h]
        have hP : 2 ^ 32 < P := by decide
        have hloc_cases : loc.val = 0 ∨ loc.val = 1 ∨ loc.val = 2 ∨ loc.val = 3 := by omega
        have haV : (col ⟨55, by decide⟩).val = BLAKE3_IV ⟨loc.val % 4, by omega⟩ := by
          rw [haEq, ofNat_eq_of_lt (Nat.lt_trans (BLAKE3_IV_lt _) hP)]
        have hbV : (reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                           (col ⟨18, by decide⟩) (col ⟨19, by decide⟩)).val =
            BLAKE3_IV ⟨4 + loc.val % 4, by omega⟩ := by
          rw [hbEq, ofNat_eq_of_lt (Nat.lt_trans (BLAKE3_IV_lt _) hP)]
        have hcV : (col ⟨56, by decide⟩).val = BLAKE3_IV ⟨loc.val % 4, by omega⟩ := by
          rw [hcEq, ofNat_eq_of_lt (Nat.lt_trans (BLAKE3_IV_lt _) hP)]
        have hcf_lt : compFlags c.val < 2 ^ 32 := by
          unfold compFlags
          cases c.val with
          | zero => decide
          | succ n => cases n with
            | zero => decide
            | succ _ => show FLAG_NODE < 2 ^ 32; decide
        have hdV : (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                           (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)).val =
            (match loc.val % 4 with | 2 => 64 | 3 => compFlags c.val | _ => 0) := by
          rw [hdEq, ofNat_eq_of_lt]
          rcases hloc_cases with h | h | h | h <;> simp [h] <;> omega
        have hinit := blake3_epoch0_init blk (compFlags c.val) hcf_lt ⟨loc.val % 4, by omega⟩
        have hg_eq : g = ⟨loc.val % 4, by omega⟩ := by ext; dsimp [g]; omega
        rw [hg_eq]
        exact ⟨haV.trans hinit.1.symm, hbV.trans hinit.2.1.symm, hcV.trans hinit.2.2.1.symm,
               hdV.trans hinit.2.2.2.symm, haV ▸ BLAKE3_IV_lt _, hcV ▸ BLAKE3_IV_lt _⟩
      | succ ep'' =>
        -- State reads from epoch `ep'' + 1` (`4 ≤ loc.val < 56`) via `logup_state_read_eq` + IH!
        have hloc4 : 4 ≤ loc.val := by omega
        have hcomp := evalRowCoordsV2_comp cF loc
        have hloc' := evalRowCoordsV2_local cF loc
        dsimp only at hcomp hloc'
        obtain ⟨_, _, hAct, _, _, _, _, _, hCVal⟩ := hcomp
        obtain ⟨_, _, _, hR7, hIsG, _, hStRd, hFin, _, _, _, hEpIn, _, hIa, hIb, hIc, hId, _, _, _, _, _⟩ := hloc'
        have hAct1 : (evalRowCoordsV2 (rowBits row)).isAct = 1 := by
          rw [hAct]; simp only [cF, decide_eq_true c.isLt, ofBool, ite_true]
        have hIsG1 : (evalRowCoordsV2 (rowBits row)).isG = 1 := by
          rw [hIsG]; simp only [decide_eq_true hloc56, ofBool, ite_true]
        have hR70 : (evalRowCoordsV2 (rowBits row)).r7 = 0 := by
          rw [hR7]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
        have hStRd1 : (evalRowCoordsV2 (rowBits row)).isStateRd = 1 := by
          rw [hStRd]; simp only [decide_eq_true (And.intro hloc4 hloc56), ofBool, ite_true]
        have hFin0' : (evalRowCoordsV2 (rowBits row)).isFin = 0 := by
          rw [hFin]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
        have hslot_rd : ∀ (s : Fin 32) (idx : Fin 16) (val : Fp),
            m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s =
              (1, enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep'' + 1)) (Fp.ofNat idx.val) val) →
            val.val = blake3EpochState blk (compFlags c.val) (ep'' + 1) idx ∧ val.val < 2 ^ 32 := by
          intro s idx val hs
          have hs' : m2V2Slot tr row s =
              (1, enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep'' + 1)) (Fp.ofNat idx.val) val) := by
            dsimp [row]; rw [m2V2Slot_mkRow, ite_eq_left c.isLt]; exact hs
          obtain ⟨locW, kW, _, hdivW, hidxW, hvalW⟩ :=
            logup_state_read_eq hsat.2 (c := c) (ep := ep'' + 1) (idx := idx) (by omega) (by omega) hs'
          have hih := ih (by omega) (by omega) locW kW hdivW
          rw [hidxW] at hih
          rw [hvalW]; exact hih
        have hA := hslot_rd ⟨22, by decide⟩ (G_INDICES g ⟨0, by decide⟩) (col ⟨55, by decide⟩) (by
          simp only [m2V2ActiveSlot]
          rw [hAct1, hStRd1, hFin0', hCVal, hEpIn, hIsG1, hR70, hIa, hdiv]
          simp only [add_zero, one_mul, zero_mul]; rfl)
        have hB := hslot_rd ⟨23, by decide⟩ (G_INDICES g ⟨1, by decide⟩)
          (reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                  (col ⟨18, by decide⟩) (col ⟨19, by decide⟩)) (by
          simp only [m2V2ActiveSlot]
          rw [hAct1, hStRd1, hFin0', hCVal, hEpIn, hIsG1, hR70, hIb, hdiv]
          simp only [add_zero, one_mul, zero_mul]; rfl)
        have hC := hslot_rd ⟨25, by decide⟩ (G_INDICES g ⟨2, by decide⟩) (col ⟨56, by decide⟩) (by
          simp only [m2V2ActiveSlot]
          rw [hAct1, hStRd1, hFin0', hCVal, hEpIn, hIsG1, hR70, hIc, hdiv]
          simp only [add_zero, one_mul, zero_mul]; rfl)
        have hD := hslot_rd ⟨26, by decide⟩ (G_INDICES g ⟨3, by decide⟩)
          (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                  (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)) (by
          simp only [m2V2ActiveSlot]
          rw [hAct1, hStRd1, hFin0', hCVal, hEpIn, hIsG1, hR70, hId, hdiv]
          simp only [add_zero, one_mul, zero_mul]; rfl)
        exact ⟨hA.1, hB.1, hC.1, hD.1, hA.2, hC.2⟩
    obtain ⟨haE, hbE, hcE, hdE, haLt, hcLt⟩ := hin
    have hG := g_row_computes_blake3G hsat c r g (by rwa [← hlocEq]) (by rwa [← hlocEq])
    dsimp only at hG
    rw [← hlocEq] at hG
    obtain ⟨hmxE, hmyE, ho0, ho1, ho2, ho3, hlt0, hlt1, hlt2, hlt3⟩ := hG
    have hlane := blake3HalfRound_lane r isDiag blk (blake3EpochState blk (compFlags c.val) ep') j
    dsimp only at hlane
    rw [← hgEq] at hlane
    have hstepEq : blake3EpochState blk (compFlags c.val) (ep' + 1) =
        blake3HalfRound r isDiag blk (blake3EpochState blk (compFlags c.val) ep') := by
      conv => lhs; unfold blake3EpochState
      dsimp only; rw [← hrEq]
    dsimp only
    rw [hstepEq]
    have hGeq : blake3G (col ⟨55, by decide⟩).val
        (reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                (col ⟨18, by decide⟩) (col ⟨19, by decide⟩)).val
        (col ⟨56, by decide⟩).val
        (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)).val
        (extractWord (col ⟨57, by decide⟩)) (extractWord (col ⟨58, by decide⟩)) =
        blake3G (blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨0, by decide⟩))
                (blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨1, by decide⟩))
                (blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨2, by decide⟩))
                (blake3EpochState blk (compFlags c.val) ep' (G_INDICES g ⟨3, by decide⟩))
                (blk (MSG_SCHED r g ⟨0, by decide⟩)) (blk (MSG_SCHED r g ⟨1, by decide⟩)) := by
      rw [haE, hbE, hcE, hdE]; dsimp only [col, row, cF]; rw [hmxE, hmyE]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => exact ⟨by rw [ho0, hGeq, ← hlane.1], hlt0⟩
    | 1 => exact ⟨by rw [ho1, hGeq, ← hlane.2.1], hlt1⟩
    | 2 => exact ⟨by rw [ho2, hGeq, ← hlane.2.2.1], hlt2⟩
    | 3 => exact ⟨by rw [ho3, hGeq, ← hlane.2.2.2], hlt3⟩
    | _ + 4 => omega

/-- Helper: output word `(outE, outO)` on finalization row `(c, 56 + i2)` for `i2 : Fin 4`. -/
def finOutWord (tr : Fin 2048 → Fin 64 → Fp) (c : Fin 22) (w : Fin 8) : Fp :=
  let col := tr (mkRow ⟨c.val, by omega⟩ ⟨56 + w.val / 2, by omega⟩)
  if w.val % 2 = 0 then
    reconA (col ⟨10, by decide⟩) (col ⟨11, by decide⟩) (col ⟨12, by decide⟩)
           (col ⟨13, by decide⟩) (col ⟨14, by decide⟩)
  else
    reconA (col ⟨25, by decide⟩) (col ⟨26, by decide⟩) (col ⟨27, by decide⟩)
           (col ⟨28, by decide⟩) (col ⟨29, by decide⟩)

/-- **Per-Compression Theorem (`comp_computes_blake3Compress`):**
    For every active compression `c : Fin 22`, the 8 finalization output words `finOutWord tr c`
    are strictly `< 2^32` and equal exact unmodified single-chunk BLAKE3 compression
    `blake3Compress BLAKE3_IV (fun w => extractWord (msgWriterVal tr c w)) 0 64 (compFlags c.val)`! -/
theorem comp_computes_blake3Compress {tr : Fin 2048 → Fin 64 → Fp} {pubRoot pubNf : Fin 8 → Nat}
    (hsat : M2V2AirSatisfied tr pubRoot pubNf) (c : Fin 22) (w : Fin 8) :
    (finOutWord tr c w).val =
      blake3Compress BLAKE3_IV (fun j => extractWord (msgWriterVal tr c j)) 0 64 (compFlags c.val) w ∧
    (finOutWord tr c w).val < 2 ^ 32 := by
  let blk : Fin 16 → Nat := fun j => extractWord (msgWriterVal tr c j)
  let i2 : Fin 4 := ⟨w.val / 2, by omega⟩
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let loc : Fin 64 := ⟨56 + i2.val, by omega⟩
  let row := mkRow cF loc
  let col := tr row
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, hAct, _, _, _, _, _, hCVal⟩ := hcomp
  obtain ⟨_, _, _, hR7, hIsG, _, hStRd, hFin, _, h60, hI2, hEpIn, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  have hAct1 : (evalRowCoordsV2 (rowBits row)).isAct = 1 := by
    rw [hAct]; simp only [cF, decide_eq_true c.isLt, ofBool, ite_true]
  have hIsG0 : (evalRowCoordsV2 (rowBits row)).isG = 0 := by
    rw [hIsG]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ loc.val < 56), ofBool, Bool.false_eq_true, ite_false]
  have hR71 : (evalRowCoordsV2 (rowBits row)).r7 = 1 := by
    rw [hR7]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val), ofBool, ite_true]
  have hStRd0 : (evalRowCoordsV2 (rowBits row)).isStateRd = 0 := by
    rw [hStRd]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ (4 ≤ loc.val ∧ loc.val < 56)), ofBool, Bool.false_eq_true, ite_false]
  have hFin1 : (evalRowCoordsV2 (rowBits row)).isFin = 1 := by
    rw [hFin]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
  have h600 : (evalRowCoordsV2 (rowBits row)).is60_63 = 0 := by
    rw [h60]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  have hEp14 : (evalRowCoordsV2 (rowBits row)).epIn = Fp.ofNat 14 := by
    rw [hEpIn]; congr 1; dsimp [loc]; omega
  have hI2Eq : (evalRowCoordsV2 (rowBits row)).i2_2 = Fp.ofNat (2 * i2.val) := by
    rw [hI2]; congr 1; dsimp [loc]; omega
  -- Helper for epoch-14 state reads
  have hrd14 : ∀ (s : Fin 32) (idx : Fin 16) (val : Fp),
      m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s =
        (1, enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat 14) (Fp.ofNat idx.val) val) →
      val.val = blake3EpochState blk (compFlags c.val) 14 idx := by
    intro s idx val hs
    have hs' : m2V2Slot tr row s =
        (1, enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat 14) (Fp.ofNat idx.val) val) := by
      dsimp [row]; rw [m2V2Slot_mkRow, ite_eq_left c.isLt]; exact hs
    obtain ⟨locW, kW, _, hdivW, hidxW, hvalW⟩ :=
      logup_state_read_eq hsat.2 (c := c) (ep := 14) (idx := idx) (by decide) (by decide) hs'
    have h14 := comp_epoch_sound hsat c 14 (by decide) (by decide) locW kW hdivW
    rw [hidxW] at h14
    rw [hvalW]; exact h14.1
  -- Helper for XOR6/XOR7 lookups on `isFin`
  have hslot_act : ∀ s : Fin 32, m2V2Slot tr row s = m2V2ActiveSlot (evalRowCoordsV2 (rowBits row)) col s := by
    intro s; dsimp [row]; rw [m2V2Slot_mkRow, ite_eq_left c.isLt]
  -- Extract constraints 14 & 15 (`aIn = a1`, `cIn = c1`)
  have hc14 := air_constraint_zero hsat row ⟨14, by decide⟩
  have hc15 := air_constraint_zero hsat row ⟨15, by decide⟩
  simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
             hAct1, hFin1, one_mul] at hc14 hc15
  have haIn_eq_a1 := sub_eq_zero.mp hc14
  have hcIn_eq_c1 := sub_eq_zero.mp hc15
  rw [blake3Compress_eq_epoch14]
  unfold finOutWord
  dsimp only
  by_cases hev : w.val % 2 = 0
  · rw [ite_eq_left hev]
    have hx0 := logup_xor6_valid hsat.2 (r0 := row) (s0 := ⟨1, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, zero_add, one_mul])
    have hx1 := logup_xor6_valid hsat.2 (r0 := row) (s0 := ⟨2, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, zero_add, one_mul])
    have hx2 := logup_xor7_valid hsat.2 (r0 := row) (s0 := ⟨0, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, h600]
      simp only [zero_add, one_mul, mul_zero, zero_mul, add_zero]; rfl)
    have hx3 := logup_xor7_valid hsat.2 (r0 := row) (s0 := ⟨4, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, h600]
      simp only [zero_add, one_mul, mul_zero, zero_mul, add_zero]; rfl)
    have hx4 := logup_xor6_valid hsat.2 (r0 := row) (s0 := ⟨3, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, zero_add, one_mul])
    have hxor := reconA_xor hx0.1 hx1.1 hx2.1 hx3.1 hx4.1
                            hx0.2.1 hx1.2.1 hx2.2.1 hx3.2.1 hx4.2.1
                            hx0.2.2 hx1.2.2 hx2.2.2 hx3.2.2 hx4.2.2
    have hlo := hrd14 ⟨26, by decide⟩ ⟨2 * i2.val, by omega⟩
      (reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
              (col ⟨3, by decide⟩) (col ⟨4, by decide⟩)) (by
      simp only [m2V2ActiveSlot]
      rw [hAct1, hStRd0, hFin1, hCVal, hEp14, hIsG0, hR71, hI2Eq]
      simp only [zero_add, one_mul, zero_mul]; rfl)
    have hhi := hrd14 ⟨22, by decide⟩ ⟨8 + 2 * i2.val, by omega⟩ (col ⟨55, by decide⟩) (by
      simp only [m2V2ActiveSlot]
      rw [hAct1, hStRd0, hFin1, hCVal, hEp14, hIsG0, hR71, hI2Eq]
      simp only [zero_add, one_mul, zero_mul, ← ofNat_add]; rfl)
    have hw0 : (⟨w.val, by omega⟩ : Fin 16) = ⟨2 * i2.val, by omega⟩ := by ext; dsimp [i2]; omega
    have hw8 : (⟨w.val + 8, by omega⟩ : Fin 16) = ⟨8 + 2 * i2.val, by omega⟩ := by ext; dsimp [i2]; omega
    have houtLt : (reconA (col ⟨10, by decide⟩) (col ⟨11, by decide⟩) (col ⟨12, by decide⟩)
                          (col ⟨13, by decide⟩) (col ⟨14, by decide⟩)).val < 2 ^ 32 := by
      rw [hxor]; exact xor32_lt _ _
    refine ⟨?_, houtLt⟩
    rw [hxor, ← haIn_eq_a1, hlo, hhi, hw0, hw8]
  · rw [ite_eq_right hev]
    have hx0 := logup_xor6_valid hsat.2 (r0 := row) (s0 := ⟨5, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, zero_add, one_mul])
    have hx1 := logup_xor6_valid hsat.2 (r0 := row) (s0 := ⟨6, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, zero_add, one_mul])
    have hx2 := logup_xor7_valid hsat.2 (r0 := row) (s0 := ⟨8, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, h600]
      simp only [zero_add, one_mul, mul_zero, zero_mul, add_zero]; rfl)
    have hx3 := logup_xor7_valid hsat.2 (r0 := row) (s0 := ⟨12, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, h600]
      simp only [zero_add, one_mul, mul_zero, zero_mul, add_zero]; rfl)
    have hx4 := logup_xor6_valid hsat.2 (r0 := row) (s0 := ⟨7, by decide⟩) (by
      rw [hslot_act]; simp only [m2V2ActiveSlot]; rw [hAct1, hIsG0, hFin1, zero_add, one_mul])
    have hxor := reconA_xor hx0.1 hx1.1 hx2.1 hx3.1 hx4.1
                            hx0.2.1 hx1.2.1 hx2.2.1 hx3.2.1 hx4.2.1
                            hx0.2.2 hx1.2.2 hx2.2.2 hx3.2.2 hx4.2.2
    have hlo := hrd14 ⟨23, by decide⟩ ⟨1 + 2 * i2.val, by omega⟩
      (reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
              (col ⟨18, by decide⟩) (col ⟨19, by decide⟩)) (by
      simp only [m2V2ActiveSlot]
      rw [hAct1, hStRd0, hFin1, hCVal, hEp14, hIsG0, hR71, hI2Eq]
      simp only [zero_add, one_mul, zero_mul]
      rw [show (1 : Fp) + Fp.ofNat (2 * i2.val) = Fp.ofNat (1 + 2 * i2.val) from
        (ofNat_add 1 (2 * i2.val)).symm])
    have hhi := hrd14 ⟨25, by decide⟩ ⟨9 + 2 * i2.val, by omega⟩ (col ⟨56, by decide⟩) (by
      simp only [m2V2ActiveSlot]
      rw [hAct1, hStRd0, hFin1, hCVal, hEp14, hIsG0, hR71, hI2Eq]
      simp only [zero_add, one_mul, zero_mul, ← ofNat_add]; rfl)
    have hw0 : (⟨w.val, by omega⟩ : Fin 16) = ⟨1 + 2 * i2.val, by omega⟩ := by ext; dsimp [i2]; omega
    have hw8 : (⟨w.val + 8, by omega⟩ : Fin 16) = ⟨9 + 2 * i2.val, by omega⟩ := by ext; dsimp [i2]; omega
    have houtLt : (reconA (col ⟨25, by decide⟩) (col ⟨26, by decide⟩) (col ⟨27, by decide⟩)
                          (col ⟨28, by decide⟩) (col ⟨29, by decide⟩)).val < 2 ^ 32 := by
      rw [hxor]; exact xor32_lt _ _
    refine ⟨?_, houtLt⟩
    rw [hxor, ← hcIn_eq_c1, hlo, hhi, hw0, hw8]

/-- **Main Layer-3 Soundness Theorem (`m2_v2_air_sound`):**
    ZERO underconstrained gaps! Any 64 × 2,048 Goldilocks trace satisfying all 29
    `whir-m2-blake3-v2` AIR constraints on all 2,048 rows and exact LogUp multiset balance
    against 32-bit public `(pubRoot, pubNf)` yields an extracted 32-bit witness
    `(sk, noteRand, dirs, sibs)` satisfying the exact unmodified `private-spend-blake3/M2`
    relation (`M2Valid pubRoot pubNf`)! -/
theorem m2_v2_air_sound {tr : Fin 2048 → Fin 64 → Fp} {pubRoot pubNf : Fin 8 → Nat}
    (hRootLt : ∀ i : Fin 8, pubRoot i < 2 ^ 32)
    (hNfLt : ∀ i : Fin 8, pubNf i < 2 ^ 32)
    (hsat : M2V2AirSatisfied tr pubRoot pubNf) :
    M2Valid pubRoot pubNf := by
  -- 1. Extract the 32-bit M2 witness `(sk, noteRand, dirs, sibs)` directly from the trace!
  let sk : Fin 8 → Nat := fun i =>
    let col := tr (mkRow ⟨0, by decide⟩ ⟨60 + i.val / 2, by omega⟩)
    extractWord (if i.val % 2 = 0 then col ⟨57, by decide⟩ else col ⟨42, by decide⟩)
  let noteRand : Fin 8 → Nat := fun i =>
    let col := tr (mkRow ⟨0, by decide⟩ ⟨60 + i.val / 2, by omega⟩)
    extractWord (if i.val % 2 = 0 then col ⟨58, by decide⟩ else col ⟨43, by decide⟩)
  let srcComp (d : Fin 20) : Fin 32 := if d.val = 0 then ⟨0, by decide⟩ else ⟨d.val + 1, by omega⟩
  let dirs : Fin 20 → Bool := fun d =>
    (tr (mkRow (srcComp d) ⟨56, by decide⟩) ⟨62, by decide⟩ == 1)
  let sibs : Fin 20 → Fin 8 → Nat := fun d i =>
    let col := tr (mkRow (srcComp d) ⟨56 + i.val / 2, by omega⟩)
    extractWord (if i.val % 2 = 0 then col ⟨30, by decide⟩ else col ⟨31, by decide⟩)
  refine ⟨sk, noteRand, dirs, sibs, fun _ => extractWord_lt _, fun _ => extractWord_lt _,
          fun _ _ => extractWord_lt _, ?_, ?_⟩
  · -- 2. Compression 0 (`cm`) and Compression 1 (`nf = pubNf`)
    have hblk0 : (fun w : Fin 16 => extractWord (msgWriterVal tr ⟨0, by decide⟩ w)) = concat8 sk noteRand := by
      funext w
      unfold msgWriterVal concat8
      simp only [ite_true]
      by_cases hw : w.val < 8
      · rw [dite_eq_left hw, ite_eq_left hw]; dsimp [sk]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = ⟨60 + w.val / 2, by omega⟩ := by
          ext; dsimp; omega
        rw [hlocEq]
      · rw [dite_eq_right hw, ite_eq_right hw]; dsimp [noteRand]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = ⟨60 + (w.val - 8) / 2, by omega⟩ := by
          ext; dsimp; omega
        have hpar : (w.val - 8) % 2 = w.val % 2 := by omega
        rw [hlocEq, hpar]
    have hcm : ∀ i : Fin 8,
        (finOutWord tr ⟨0, by decide⟩ i).val =
          blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM i ∧
        (finOutWord tr ⟨0, by decide⟩ i).val < 2 ^ 32 := by
      intro i
      have h0 := comp_computes_blake3Compress hsat ⟨0, by decide⟩ i
      rw [hblk0] at h0; exact h0
    -- Constraints 21..24 bind compression 1's message block to `sk ‖ cm`!
    have hblk1 : (fun w : Fin 16 => extractWord (msgWriterVal tr ⟨1, by decide⟩ w)) =
        concat8 sk (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) := by
      funext w
      unfold msgWriterVal concat8
      simp only [show ¬ ((1 : Nat) = 0) by decide, ite_false, ite_true]
      by_cases hw : w.val < 8
      · rw [dite_eq_left hw]
        have hlocIf : (⟨if w.val < 8 then 60 + w.val % 8 / 2 else 56 + w.val % 8 / 2, by split <;> omega⟩ : Fin 64) =
            ⟨60 + w.val % 8 / 2, by omega⟩ := by ext; dsimp; rw [ite_eq_left hw]
        rw [hlocIf]
        let loc : Fin 64 := ⟨60 + w.val % 8 / 2, by omega⟩
        let row := mkRow ⟨0, by decide⟩ loc
        have hcomp := evalRowCoordsV2_comp ⟨0, by decide⟩ loc
        have hloc := evalRowCoordsV2_local ⟨0, by decide⟩ loc
        dsimp only at hcomp hloc
        have hC01 : (evalRowCoordsV2 (rowBits row)).isC0 = 1 := by
          rw [hcomp.2.2.2.1]; decide
        have h601 : (evalRowCoordsV2 (rowBits row)).is60_63 = 1 := by
          rw [hloc.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 60 ≤ loc.val), ofBool, ite_true]
        have hc23 := air_constraint_zero hsat row ⟨23, by decide⟩
        have hc24 := air_constraint_zero hsat row ⟨24, by decide⟩
        simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
                   hC01, h601, one_mul] at hc23 hc24
        have h44 := sub_eq_zero.mp hc23
        have h52 := sub_eq_zero.mp hc24
        dsimp [sk]
        have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = ⟨60 + w.val / 2, by omega⟩ := by
          ext; dsimp; omega
        by_cases hev : w.val % 2 = 0
        · rw [ite_eq_left hev, ite_eq_left hev]; dsimp [row, loc] at h44; rw [h44, hlocEq]
        · rw [ite_eq_right hev, ite_eq_right hev]; dsimp [row, loc] at h52; rw [h52, hlocEq]
      · rw [dite_eq_right hw]
        have hlocIf : (⟨if w.val < 8 then 60 + w.val % 8 / 2 else 56 + w.val % 8 / 2, by split <;> omega⟩ : Fin 64) =
            ⟨56 + w.val % 8 / 2, by omega⟩ := by ext; dsimp; rw [ite_eq_right hw]
        rw [hlocIf]
        let loc : Fin 64 := ⟨56 + w.val % 8 / 2, by omega⟩
        let row := mkRow ⟨0, by decide⟩ loc
        have hcomp := evalRowCoordsV2_comp ⟨0, by decide⟩ loc
        have hloc := evalRowCoordsV2_local ⟨0, by decide⟩ loc
        dsimp only at hcomp hloc
        have hC01 : (evalRowCoordsV2 (rowBits row)).isC0 = 1 := by
          rw [hcomp.2.2.2.1]; decide
        have hFin1 : (evalRowCoordsV2 (rowBits row)).isFin = 1 := by
          rw [hloc.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
        have hc21 := air_constraint_zero hsat row ⟨21, by decide⟩
        have hc22 := air_constraint_zero hsat row ⟨22, by decide⟩
        simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
                   hC01, hFin1, one_mul] at hc21 hc22
        have h44 := sub_eq_zero.mp hc21
        have h52 := sub_eq_zero.mp hc22
        let j : Fin 8 := ⟨w.val - 8, by omega⟩
        have hcmj := hcm j
        have hlocEq : (⟨56 + j.val / 2, by omega⟩ : Fin 64) = ⟨56 + w.val % 8 / 2, by omega⟩ := by
          ext; dsimp [j]; omega
        have hpar : w.val % 2 = j.val % 2 := by dsimp [j]; omega
        by_cases hev : w.val % 2 = 0
        · rw [ite_eq_left hev]
          dsimp only [row, loc] at h44
          rw [h44]
          have hfinEq : finOutWord tr ⟨0, by decide⟩ j =
              reconA (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨10, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨11, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨12, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨13, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨14, by decide⟩) := by
            unfold finOutWord; rw [ite_eq_left (hpar ▸ hev), hlocEq]
          rw [← hfinEq, extractWord_of_lt hcmj.2, hcmj.1]; rfl
        · rw [ite_eq_right hev]
          dsimp only [row, loc] at h52
          rw [h52]
          have hfinEq : finOutWord tr ⟨0, by decide⟩ j =
              reconA (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨25, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨26, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨27, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨28, by decide⟩)
                     (tr (mkRow ⟨0, by decide⟩ ⟨56 + w.val % 8 / 2, by omega⟩) ⟨29, by decide⟩) := by
            unfold finOutWord; rw [ite_eq_right (hpar ▸ hev), hlocEq]
          rw [← hfinEq, extractWord_of_lt hcmj.2, hcmj.1]; rfl
    -- Public NF boundary (constraints 25..26 on `c = 1, isFin`)
    funext i
    have h1 := comp_computes_blake3Compress hsat ⟨1, by decide⟩ i
    have hcf1 : compFlags (⟨1, by decide⟩ : Fin 22).val = FLAG_NF := rfl
    rw [hblk1, hcf1] at h1
    let i2 : Fin 4 := ⟨i.val / 2, by omega⟩
    let loc : Fin 64 := ⟨56 + i2.val, by omega⟩
    let row := mkRow ⟨1, by decide⟩ loc
    have hcomp := evalRowCoordsV2_comp ⟨1, by decide⟩ loc
    have hloc := evalRowCoordsV2_local ⟨1, by decide⟩ loc
    dsimp only at hcomp hloc
    have hC11 : (evalRowCoordsV2 (rowBits row)).isC1 = 1 := by rw [hcomp.2.2.2.2.1]; decide
    have hFin1 : (evalRowCoordsV2 (rowBits row)).isFin = 1 := by
      rw [hloc.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
    have hc25 := air_constraint_zero hsat row ⟨25, by decide⟩
    have hc26 := air_constraint_zero hsat row ⟨26, by decide⟩
    simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
               hC11, hFin1, one_mul] at hc25 hc26
    have hnfE := eq2_dot4_local ⟨1, by decide⟩ loc (fun j => pubNf ⟨2 * j.val, by omega⟩)
    have hnfO := eq2_dot4_local ⟨1, by decide⟩ loc (fun j => pubNf ⟨2 * j.val + 1, by omega⟩)
    rw [hnfE] at hc25; rw [hnfO] at hc26
    have hP : 2 ^ 32 < P := by decide
    rw [← h1.1]; unfold finOutWord; dsimp only
    by_cases hev : i.val % 2 = 0
    · rw [ite_eq_left hev]
      have heq := sub_eq_zero.mp hc25
      have hiEq : (⟨2 * (loc.val % 4), by omega⟩ : Fin 8) = i := by ext; dsimp [loc, i2]; omega
      rw [hiEq] at heq
      have hv := congrArg Fp.val heq
      rw [ofNat_eq_of_lt (Nat.lt_trans (hNfLt i) hP)] at hv
      exact hv.symm
    · rw [ite_eq_right hev]
      have heq := sub_eq_zero.mp hc26
      have hiEq : (⟨2 * (loc.val % 4) + 1, by omega⟩ : Fin 8) = i := by ext; dsimp [loc, i2]; omega
      rw [hiEq] at heq
      have hv := congrArg Fp.val heq
      rw [ofNat_eq_of_lt (Nat.lt_trans (hNfLt i) hP)] at hv
      exact hv.symm
  · -- 3. Depth-20 BLAKE3 Merkle chain (`c = 0 → 2 → 3 → ... → 21`) & Public ROOT (constraints 27..28)
    let cm := blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM
    have hchain : ∀ (k : Nat) (hk : k ≤ 20) (i : Fin 8),
        (finOutWord tr (if k = 0 then ⟨0, by decide⟩ else ⟨k + 1, by omega⟩) i).val =
          merkleClimbM2 cm dirs sibs k hk i ∧
        (finOutWord tr (if k = 0 then ⟨0, by decide⟩ else ⟨k + 1, by omega⟩) i).val < 2 ^ 32 := by
      intro k
      induction k with
      | zero =>
        intro _ i
        dsimp only [merkleClimbM2]
        have h0 := comp_computes_blake3Compress hsat ⟨0, by decide⟩ i
        have hblk0 : (fun w : Fin 16 => extractWord (msgWriterVal tr ⟨0, by decide⟩ w)) = concat8 sk noteRand := by
          funext w; unfold msgWriterVal concat8; simp only [ite_true]
          by_cases hw : w.val < 8
          · rw [dite_eq_left hw, ite_eq_left hw]; dsimp [sk]
            have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = ⟨60 + w.val / 2, by omega⟩ := by
              ext; dsimp; omega
            rw [hlocEq]
          · rw [dite_eq_right hw, ite_eq_right hw]; dsimp [noteRand]
            have hlocEq : (⟨60 + w.val % 8 / 2, by omega⟩ : Fin 64) = ⟨60 + (w.val - 8) / 2, by omega⟩ := by
              ext; dsimp; omega
            have hpar : (w.val - 8) % 2 = w.val % 2 := by omega
            rw [hlocEq, hpar]
        rw [hblk0] at h0; exact h0
      | succ d ih =>
        intro hd i
        dsimp only [merkleClimbM2]
        let dF : Fin 20 := ⟨d, by omega⟩
        let prevComp : Fin 22 := if d = 0 then ⟨0, by decide⟩ else ⟨d + 1, by omega⟩
        let curComp : Fin 22 := ⟨d + 2, by omega⟩
        have hprev := ih (by omega)
        -- Show `msgBlock curComp = swap8 (dirs dF) (merkleClimbM2 cm dirs sibs d _) (sibs dF)`
        have hsrc_eq : srcComp dF = ⟨prevComp.val, Nat.lt_trans prevComp.isLt (by decide)⟩ := by
          ext; dsimp [srcComp, prevComp, dF]; split <;> rfl
        have hsrc_fm : (srcComp dF).val = 0 ∨ (2 ≤ (srcComp dF).val ∧ (srcComp dF).val ≤ 20) := by
          by_cases hd0 : d = 0 <;> simp [srcComp, dF, hd0] <;> omega
        -- Dir constancy across all 4 fin rows `56..59` of `srcComp dF`!
        have hdir_all : ∀ i2 : Fin 4,
            tr (mkRow (srcComp dF) ⟨56 + i2.val, by omega⟩) ⟨62, by decide⟩ = Fp.ofBool (dirs dF) := by
          intro i2
          have hconst := logup_dir_const hsat.2 (srcComp dF) hsrc_fm i2
          dsimp only at hconst
          -- Constraint 16 on `56 + i2` and `56`: `a2 = dir`, and constraint 8 on `56`: `dir` is boolean!
          have hbind : ∀ j : Fin 4,
              reconB (tr (mkRow (srcComp dF) ⟨56 + j.val, by omega⟩) ⟨35, by decide⟩)
                     (tr (mkRow (srcComp dF) ⟨56 + j.val, by omega⟩) ⟨36, by decide⟩)
                     (tr (mkRow (srcComp dF) ⟨56 + j.val, by omega⟩) ⟨37, by decide⟩)
                     (tr (mkRow (srcComp dF) ⟨56 + j.val, by omega⟩) ⟨38, by decide⟩)
                     (tr (mkRow (srcComp dF) ⟨56 + j.val, by omega⟩) ⟨39, by decide⟩) =
              tr (mkRow (srcComp dF) ⟨56 + j.val, by omega⟩) ⟨62, by decide⟩ := by
            intro j
            let rowJ := mkRow (srcComp dF) ⟨56 + j.val, by omega⟩
            have hcompJ := evalRowCoordsV2_comp (srcComp dF) ⟨56 + j.val, by omega⟩
            have hlocJ := evalRowCoordsV2_local (srcComp dF) ⟨56 + j.val, by omega⟩
            dsimp only at hcompJ hlocJ
            have hAct1 : (evalRowCoordsV2 (rowBits rowJ)).isAct = 1 := by
              rw [hcompJ.2.2.1]; simp only [decide_eq_true (by omega : (srcComp dF).val < 22), ofBool, ite_true]
            have hFin1 : (evalRowCoordsV2 (rowBits rowJ)).isFin = 1 := by
              rw [hlocJ.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ 56 + j.val ∧ 56 + j.val < 60), ofBool, ite_true]
            have hc16 := air_constraint_zero hsat rowJ ⟨16, by decide⟩
            simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
                       hAct1, hFin1, one_mul] at hc16
            exact sub_eq_zero.mp hc16
          have hdirEq : tr (mkRow (srcComp dF) ⟨56 + i2.val, by omega⟩) ⟨62, by decide⟩ =
              tr (mkRow (srcComp dF) ⟨56, by decide⟩) ⟨62, by decide⟩ := by
            rw [← hbind i2, hconst, hbind ⟨0, by decide⟩]; rfl
          rw [hdirEq]
          -- Boolean constraint 8 on row `(srcComp dF, 56)`
          let row0 := mkRow (srcComp dF) ⟨56, by decide⟩
          have hcomp0 := evalRowCoordsV2_comp (srcComp dF) ⟨56, by decide⟩
          have hloc0 := evalRowCoordsV2_local (srcComp dF) ⟨56, by decide⟩
          dsimp only at hcomp0 hloc0
          have hAct1 : (evalRowCoordsV2 (rowBits row0)).isAct = 1 := by
            rw [hcomp0.2.2.1]; simp only [decide_eq_true (by omega : (srcComp dF).val < 22), ofBool, ite_true]
          have hIsG0 : (evalRowCoordsV2 (rowBits row0)).isG = 0 := by rw [hloc0.2.2.2.2.1]; decide
          have hFin1 : (evalRowCoordsV2 (rowBits row0)).isFin = 1 := by rw [hloc0.2.2.2.2.2.2.2.1]; decide
          have hc8 := air_constraint_zero hsat row0 ⟨8, by decide⟩
          simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
                     hAct1, hIsG0, hFin1, zero_add, one_mul] at hc8
          rcases (bool_constraint_iff _).mp hc8 with h0 | h1
          · dsimp only [dirs, row0] at h0 ⊢; rw [h0]; decide
          · dsimp only [dirs, row0] at h1 ⊢; rw [h1]; decide
        have hblkCur : (fun w : Fin 16 => extractWord (msgWriterVal tr curComp w)) =
            swap8 (dirs dF) (merkleClimbM2 cm dirs sibs d (by omega)) (sibs dF) := by
          funext w
          unfold msgWriterVal
          have hne0 : ¬ (curComp.val = 0) := by dsimp [curComp]; omega
          have hne1 : ¬ (curComp.val = 1) := by dsimp [curComp]; omega
          rw [ite_eq_right hne0, ite_eq_right hne1]
          have hsrc_if : (if curComp.val = 2 then (⟨0, by decide⟩ : Fin 32) else ⟨curComp.val - 1, by omega⟩) = srcComp dF := by
            ext; dsimp [curComp, srcComp, dF]; split <;> split <;> omega
          rw [hsrc_if]
          let i2 : Fin 4 := ⟨w.val % 8 / 2, by omega⟩
          let loc : Fin 64 := ⟨56 + i2.val, by omega⟩
          let row := mkRow (srcComp dF) loc
          have hcomp := evalRowCoordsV2_comp (srcComp dF) loc
          have hloc := evalRowCoordsV2_local (srcComp dF) loc
          dsimp only at hcomp hloc
          have hFM1 : (evalRowCoordsV2 (rowBits row)).isFinMuxComp = 1 := by
            rw [hcomp.2.2.2.2.2.2.2.1]; simp only [decide_eq_true hsrc_fm, ofBool, ite_true]
          have hFin1 : (evalRowCoordsV2 (rowBits row)).isFin = 1 := by
            rw [hloc.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
          have hc17 := air_constraint_zero hsat row ⟨17, by decide⟩
          have hc18 := air_constraint_zero hsat row ⟨18, by decide⟩
          have hc19 := air_constraint_zero hsat row ⟨19, by decide⟩
          have hc20 := air_constraint_zero hsat row ⟨20, by decide⟩
          simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
                     hFM1, hFin1, one_mul] at hc17 hc18 hc19 hc20
          have hmxM := sub_eq_zero.mp hc17
          have hmyM := sub_eq_zero.mp hc18
          have h42M := sub_eq_zero.mp hc19
          have h43M := sub_eq_zero.mp hc20
          have hdirI2 := hdir_all i2
          rw [hdirI2] at hmxM hmyM h42M h43M
          let j : Fin 8 := ⟨w.val % 8, Nat.mod_lt _ (by decide)⟩
          have hpj := hprev j
          have hj_div : j.val / 2 = i2.val := rfl
          have hj_par : j.val % 2 = w.val % 2 := by dsimp [j]; omega
          have hfinE : j.val % 2 = 0 → finOutWord tr prevComp j =
              reconA (tr row ⟨10, by decide⟩) (tr row ⟨11, by decide⟩) (tr row ⟨12, by decide⟩)
                     (tr row ⟨13, by decide⟩) (tr row ⟨14, by decide⟩) := by
            intro hev; unfold finOutWord; rw [ite_eq_left hev]; dsimp [row, loc, hj_div]; rw [← hsrc_eq]
          have hfinO : j.val % 2 ≠ 0 → finOutWord tr prevComp j =
              reconA (tr row ⟨25, by decide⟩) (tr row ⟨26, by decide⟩) (tr row ⟨27, by decide⟩)
                     (tr row ⟨28, by decide⟩) (tr row ⟨29, by decide⟩) := by
            intro hodd; unfold finOutWord; rw [ite_eq_right hodd]; dsimp [row, loc, hj_div]; rw [← hsrc_eq]
          unfold swap8 concat8
          cases hdb : dirs dF
          · -- `dirs dF = false`: `cur ‖ sib`
            simp only [hdb, Bool.false_eq_true, ite_false, ofBool, sub_zero, one_mul, zero_mul, add_zero, zero_add] at hmxM hmyM h42M h43M ⊢
            by_cases hw : w.val < 8
            · rw [ite_eq_left hw, dite_eq_left hw]
              have hjW : (⟨w.val, hw⟩ : Fin 8) = j := by ext; dsimp [j]; omega
              rw [hjW]
              by_cases hev : w.val % 2 = 0
              · rw [ite_eq_left hev]; dsimp only [row, loc, i2] at hmxM; rw [hmxM, ← hfinE (hj_par ▸ hev), extractWord_of_lt hpj.2, hpj.1]
              · rw [ite_eq_right hev]; dsimp only [row, loc, i2] at h42M; rw [h42M, ← hfinO (hj_par ▸ hev), extractWord_of_lt hpj.2, hpj.1]
            · rw [ite_eq_right hw, dite_eq_right hw]
              have hjW : (⟨w.val - 8, by omega⟩ : Fin 8) = j := by ext; dsimp [j]; omega
              rw [hjW]; dsimp only [sibs]
              by_cases hev : w.val % 2 = 0
              · rw [ite_eq_left hev, ite_eq_left (hj_par ▸ hev)]; dsimp only [row, loc, i2] at hmyM; rw [hmyM]
              · rw [ite_eq_right hev, ite_eq_right (hj_par ▸ hev)]; dsimp only [row, loc, i2] at h43M; rw [h43M]
          · -- `dirs dF = true`: `sib ‖ cur`
            simp only [hdb, ite_true, ofBool, sub_self, one_mul, zero_mul, add_zero, zero_add] at hmxM hmyM h42M h43M ⊢
            by_cases hw : w.val < 8
            · rw [ite_eq_left hw, dite_eq_left hw]
              have hjW : (⟨w.val, hw⟩ : Fin 8) = j := by ext; dsimp [j]; omega
              rw [hjW]; dsimp only [sibs]
              by_cases hev : w.val % 2 = 0
              · rw [ite_eq_left hev, ite_eq_left (hj_par ▸ hev)]; dsimp only [row, loc, i2] at hmxM; rw [hmxM]
              · rw [ite_eq_right hev, ite_eq_right (hj_par ▸ hev)]; dsimp only [row, loc, i2] at h42M; rw [h42M]
            · rw [ite_eq_right hw, dite_eq_right hw]
              have hjW : (⟨w.val - 8, by omega⟩ : Fin 8) = j := by ext; dsimp [j]; omega
              rw [hjW]
              by_cases hev : w.val % 2 = 0
              · rw [ite_eq_left hev]; dsimp only [row, loc, i2] at hmyM; rw [hmyM, ← hfinE (hj_par ▸ hev), extractWord_of_lt hpj.2, hpj.1]
              · rw [ite_eq_right hev]; dsimp only [row, loc, i2] at h43M; rw [h43M, ← hfinO (hj_par ▸ hev), extractWord_of_lt hpj.2, hpj.1]
        have hcur := comp_computes_blake3Compress hsat curComp i
        have hcf : compFlags curComp.val = FLAG_NODE := by dsimp [curComp, compFlags]; rfl
        rw [hblkCur, hcf] at hcur
        exact hcur
    -- Match `merkleClimbM2 cm dirs sibs 20` against `pubRoot` via constraints 27..28 on `c = 21`!
    funext i
    have h20 := hchain 20 (Nat.le_refl 20) i
    let i2 : Fin 4 := ⟨i.val / 2, by omega⟩
    let loc : Fin 64 := ⟨56 + i2.val, by omega⟩
    let row := mkRow ⟨21, by decide⟩ loc
    have hcomp := evalRowCoordsV2_comp ⟨21, by decide⟩ loc
    have hloc := evalRowCoordsV2_local ⟨21, by decide⟩ loc
    dsimp only at hcomp hloc
    have hC211 : (evalRowCoordsV2 (rowBits row)).isC21 = 1 := by rw [hcomp.2.2.2.2.2.1]; decide
    have hFin1 : (evalRowCoordsV2 (rowBits row)).isFin = 1 := by
      rw [hloc.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
    have hc27 := air_constraint_zero hsat row ⟨27, by decide⟩
    have hc28 := air_constraint_zero hsat row ⟨28, by decide⟩
    simp only [m2V2AirConstraints, List.getElem_cons_zero, List.getElem_cons_succ,
               hC211, hFin1, one_mul] at hc27 hc28
    have hrtE := eq2_dot4_local ⟨21, by decide⟩ loc (fun j => pubRoot ⟨2 * j.val, by omega⟩)
    have hrtO := eq2_dot4_local ⟨21, by decide⟩ loc (fun j => pubRoot ⟨2 * j.val + 1, by omega⟩)
    rw [hrtE] at hc27; rw [hrtO] at hc28
    have hP : 2 ^ 32 < P := by decide
    rw [← h20.1]; unfold finOutWord; dsimp only
    by_cases hev : i.val % 2 = 0
    · rw [ite_eq_left hev]
      have heq := sub_eq_zero.mp hc27
      have hiEq : (⟨2 * (loc.val % 4), by omega⟩ : Fin 8) = i := by ext; dsimp [loc, i2]; omega
      rw [hiEq] at heq
      have hv := congrArg Fp.val heq
      rw [ofNat_eq_of_lt (Nat.lt_trans (hRootLt i) hP)] at hv
      exact hv
    · rw [ite_eq_right hev]
      have heq := sub_eq_zero.mp hc28
      have hiEq : (⟨2 * (loc.val % 4) + 1, by omega⟩ : Fin 8) = i := by ext; dsimp [loc, i2]; omega
      rw [hiEq] at heq
      have hv := congrArg Fp.val heq
      rw [ofNat_eq_of_lt (Nat.lt_trans (hRootLt i) hP)] at hv
      exact hv

/-- **Specialization to Benchmark Tree `T0` (`m2_v2_air_sound_t0`):**
    Any valid `whir-m2-blake3-v2` trace against `ROOT_T0` and `pubNf` implies `M2Valid ROOT_T0 pubNf`. -/
theorem m2_v2_air_sound_t0 {tr : Fin 2048 → Fin 64 → Fp} {pubNf : Fin 8 → Nat}
    (hNfLt : ∀ i : Fin 8, pubNf i < 2 ^ 32)
    (hsat : M2V2AirSatisfied tr ROOT_T0 pubNf) :
    M2Valid ROOT_T0 pubNf :=
  m2_v2_air_sound ROOT_T0_lt hNfLt hsat

/-! ## 8. Honest Trace Construction & Full Completeness Theorem (`m2_v2_air_complete`) -/

/-- Width-A `(6, 6, 7, 7, 6)` limb decomposition of a 32-bit word. -/
def splitA (x : Nat) (i : Fin 5) : Nat :=
  match i.val with
  | 0 => x % 64
  | 1 => (x / 64) % 64
  | 2 => (x / 4096) % 128
  | 3 => (x / 524288) % 128
  | _ => (x / 67108864) % 64

/-- Width-B `(7, 7, 6, 6, 6)` limb decomposition of a 32-bit word. -/
def splitB (x : Nat) (i : Fin 5) : Nat :=
  match i.val with
  | 0 => x % 128
  | 1 => (x / 128) % 128
  | 2 => (x / 16384) % 64
  | 3 => (x / 1048576) % 64
  | _ => (x / 67108864) % 64

private theorem splitA_lt (x : Nat) :
    splitA x ⟨0, by decide⟩ < 64 ∧ splitA x ⟨1, by decide⟩ < 64 ∧
    splitA x ⟨2, by decide⟩ < 128 ∧ splitA x ⟨3, by decide⟩ < 128 ∧
    splitA x ⟨4, by decide⟩ < 64 := by
  unfold splitA; exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem splitB_lt (x : Nat) :
    splitB x ⟨0, by decide⟩ < 128 ∧ splitB x ⟨1, by decide⟩ < 128 ∧
    splitB x ⟨2, by decide⟩ < 64 ∧ splitB x ⟨3, by decide⟩ < 64 ∧
    splitB x ⟨4, by decide⟩ < 64 := by
  unfold splitB; exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

private theorem reconA_splitA {x : Nat} (hx : x < 2 ^ 32) :
    reconA (Fp.ofNat (splitA x ⟨0, by decide⟩)) (Fp.ofNat (splitA x ⟨1, by decide⟩))
           (Fp.ofNat (splitA x ⟨2, by decide⟩)) (Fp.ofNat (splitA x ⟨3, by decide⟩))
           (Fp.ofNat (splitA x ⟨4, by decide⟩)) = Fp.ofNat x := by
  have hlt := splitA_lt x
  have hP : 2 ^ 32 < P := by decide
  have h0 : (Fp.ofNat (splitA x ⟨0, by decide⟩)).val < 64 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.1
  have h1 : (Fp.ofNat (splitA x ⟨1, by decide⟩)).val < 64 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.1
  have h2 : (Fp.ofNat (splitA x ⟨2, by decide⟩)).val < 128 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.1
  have h3 : (Fp.ofNat (splitA x ⟨3, by decide⟩)).val < 128 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.1
  have h4 : (Fp.ofNat (splitA x ⟨4, by decide⟩)).val < 64 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.2
  have hv := reconA_val h0 h1 h2 h3 h4
  apply Fp.ext
  rw [hv.1, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega),
      ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]
  simp only [splitA]; omega

private theorem reconB_splitB {x : Nat} (hx : x < 2 ^ 32) :
    reconB (Fp.ofNat (splitB x ⟨0, by decide⟩)) (Fp.ofNat (splitB x ⟨1, by decide⟩))
           (Fp.ofNat (splitB x ⟨2, by decide⟩)) (Fp.ofNat (splitB x ⟨3, by decide⟩))
           (Fp.ofNat (splitB x ⟨4, by decide⟩)) = Fp.ofNat x := by
  have hlt := splitB_lt x
  have hP : 2 ^ 32 < P := by decide
  have h0 : (Fp.ofNat (splitB x ⟨0, by decide⟩)).val < 128 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.1
  have h1 : (Fp.ofNat (splitB x ⟨1, by decide⟩)).val < 128 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.1
  have h2 : (Fp.ofNat (splitB x ⟨2, by decide⟩)).val < 64 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.1
  have h3 : (Fp.ofNat (splitB x ⟨3, by decide⟩)).val < 64 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.1
  have h4 : (Fp.ofNat (splitB x ⟨4, by decide⟩)).val < 64 := by
    rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.2
  have hv := reconB_val h0 h1 h2 h3 h4
  apply Fp.ext
  rw [hv.1, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega),
      ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]
  simp only [splitB]; omega

private theorem nat_div_mod_xor (x y k w : Nat) :
    ((Nat.xor x y) / 2 ^ k) % 2 ^ w = Nat.xor ((x / 2 ^ k) % 2 ^ w) ((y / 2 ^ k) % 2 ^ w) := by
  apply Nat.eq_of_testBit_eq
  intro b
  have hxor : ∀ a c : Nat, Nat.xor a c = a ^^^ c := fun _ _ => rfl
  rw [hxor, hxor, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hb : b < w
  · simp only [decide_eq_true hb, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
               Nat.testBit_shiftRight, Nat.testBit_xor]
  · simp only [decide_eq_false hb, Bool.false_and, Bool.xor_false]

private theorem splitA_xor (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5) :
    splitA (xor32 x y) i = Nat.xor (splitA x i) (splitA y i) := by
  rw [xor32_eq_xor hx hy]
  rcases i with ⟨iv, hiv⟩
  unfold splitA; dsimp only
  match iv with
  | 0 => simpa only [Nat.pow_zero, Nat.div_one] using nat_div_mod_xor x y 0 6
  | 1 => exact nat_div_mod_xor x y 6 6
  | 2 => exact nat_div_mod_xor x y 12 7
  | 3 => exact nat_div_mod_xor x y 19 7
  | 4 => exact nat_div_mod_xor x y 26 6
  | _ + 5 => omega

private theorem splitB_xor (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5) :
    splitB (xor32 x y) i = Nat.xor (splitB x i) (splitB y i) := by
  rw [xor32_eq_xor hx hy]
  rcases i with ⟨iv, hiv⟩
  unfold splitB; dsimp only
  match iv with
  | 0 => simpa only [Nat.pow_zero, Nat.div_one] using nat_div_mod_xor x y 0 7
  | 1 => exact nat_div_mod_xor x y 7 7
  | 2 => exact nat_div_mod_xor x y 14 6
  | 3 => exact nat_div_mod_xor x y 20 6
  | 4 => exact nat_div_mod_xor x y 26 6
  | _ + 5 => omega

private theorem add32_carry2 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    let k := (Fp.ofNat x + Fp.ofNat y - Fp.ofNat (add32 x y)) * INV_2_32
    k * (k - 1) = 0 := by
  intro k
  let q := (x + y) / 2 ^ 32
  have hq : q = 0 ∨ q = 1 := by dsimp [q]; omega
  have hsum : Fp.ofNat x + Fp.ofNat y - Fp.ofNat (add32 x y) = Fp.ofNat q * Fp.ofNat (2 ^ 32) := by
    rw [← ofNat_add, ← ofNat_mul]
    have hdiv : x + y = q * 2 ^ 32 + add32 x y := by
      unfold add32; dsimp [q]; omega
    rw [hdiv, ofNat_add, add_sub_cancel]
  have hk : k = Fp.ofNat q := by
    dsimp only [k]; rw [hsum, mul_assoc, mul_2_32_inv, mul_one]
  rw [hk]
  rcases hq with h0 | h1
  · rw [h0]; show (0 : Fp) * (0 - 1) = 0; rw [zero_mul]
  · rw [h1]; show (1 : Fp) * (1 - 1) = 0; rw [sub_self, mul_zero]

private theorem add32_carry3 {x y m : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hm : m < 2 ^ 32) :
    let k := (Fp.ofNat x + Fp.ofNat y + Fp.ofNat m - Fp.ofNat (add32 (add32 x y) m)) * INV_2_32
    k * (k - 1) * (k - Fp.ofNat 2) = 0 := by
  intro k
  let q := (x + y + m) / 2 ^ 32
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by dsimp [q]; omega
  have hadd : add32 (add32 x y) m = (x + y + m) % 2 ^ 32 := by
    unfold add32; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : Fp.ofNat x + Fp.ofNat y + Fp.ofNat m - Fp.ofNat (add32 (add32 x y) m) =
      Fp.ofNat q * Fp.ofNat (2 ^ 32) := by
    rw [← ofNat_add, ← ofNat_add, ← ofNat_mul]
    have hdiv : x + y + m = q * 2 ^ 32 + add32 (add32 x y) m := by rw [hadd]; dsimp [q]; omega
    rw [hdiv, ofNat_add, add_sub_cancel]
  have hk : k = Fp.ofNat q := by
    dsimp only [k]; rw [hsum, mul_assoc, mul_2_32_inv, mul_one]
  rw [hk]
  rcases hq with h0 | h1 | h2
  · rw [h0]; show (0 : Fp) * (0 - 1) * (0 - Fp.ofNat 2) = 0; rw [zero_mul, zero_mul]
  · rw [h1]; show (1 : Fp) * (1 - 1) * (1 - Fp.ofNat 2) = 0; rw [sub_self, mul_zero, zero_mul]
  · rw [h2]; rw [sub_self, mul_zero]

private def gInvLane (isDiag : Bool) (i : Fin 16) : Fin 4 × Fin 4 :=
  if isDiag then (⟨(i.val % 4 + 4 - i.val / 4) % 4, Nat.mod_lt _ (by decide)⟩, ⟨i.val / 4, by omega⟩)
  else (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨i.val / 4, by omega⟩)

private theorem g_indices_cover :
    ∀ (isDiag : Bool) (i : Fin 16),
      G_INDICES ⟨(if isDiag then 4 else 0) + (gInvLane isDiag i).1.val, by split <;> omega⟩
                (gInvLane isDiag i).2 = i := by
  intro isDiag; cases isDiag <;> decide

private theorem blake3EpochState_lt (blk : Fin 16 → Nat) (flags : Nat) (ep : Nat) (i : Fin 16) :
    blake3EpochState blk flags ep i < 2 ^ 32 := by
  induction ep generalizing i with
  | zero =>
    unfold blake3EpochState blake3InitState
    split
    · exact BLAKE3_IV_lt _
    · split
      · exact BLAKE3_IV_lt _
      · split
        · decide
        · decide
        · decide
        · exact Nat.mod_lt _ (by decide)
  | succ ep' _ =>
    unfold blake3EpochState
    dsimp only
    let r : Fin 7 := ⟨ep' / 2 % 7, Nat.mod_lt _ (by decide)⟩
    let isDiag : Bool := (ep' % 2 == 1)
    let j := (gInvLane isDiag i).1
    let k := (gInvLane isDiag i).2
    have hjk : G_INDICES ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ k = i :=
      g_indices_cover isDiag i
    have hlane := blake3HalfRound_lane r isDiag blk (blake3EpochState blk flags ep') j
    have hglt := blake3G_lt
      (blake3EpochState blk flags ep' (G_INDICES ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ ⟨0, by decide⟩))
      (blake3EpochState blk flags ep' (G_INDICES ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ ⟨1, by decide⟩))
      (blake3EpochState blk flags ep' (G_INDICES ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ ⟨2, by decide⟩))
      (blake3EpochState blk flags ep' (G_INDICES ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ ⟨3, by decide⟩))
      (blk (MSG_SCHED r ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ ⟨0, by decide⟩))
      (blk (MSG_SCHED r ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ ⟨1, by decide⟩))
    rw [← hjk]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => rw [hlane.1]; exact hglt.1
    | 1 => rw [hlane.2.1]; exact hglt.2.1
    | 2 => rw [hlane.2.2.1]; exact hglt.2.2.1
    | 3 => rw [hlane.2.2.2]; exact hglt.2.2.2
    | _ + 4 => omega

/-- Message block fed to compression `c : Fin 22` from an M2 witness `(sk, noteRand, dirs, sibs)`. -/
def compMsgBlock (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat)
    (c : Fin 22) : Fin 16 → Nat :=
  let cm := blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM
  if c.val = 0 then concat8 sk noteRand
  else if c.val = 1 then concat8 sk cm
  else
    let d : Fin 20 := ⟨c.val - 2, by omega⟩
    swap8 (dirs d) (merkleClimbM2 cm dirs sibs d.val (by omega)) (sibs d)

private theorem compMsgBlock_lt {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat}
    (hSk : ∀ i, sk i < 2 ^ 32) (hRn : ∀ i, noteRand i < 2 ^ 32)
    (hSib : ∀ d i, sibs d i < 2 ^ 32) (c : Fin 22) (w : Fin 16) :
    compMsgBlock sk noteRand dirs sibs c w < 2 ^ 32 := by
  have hclimb_lt : ∀ (k : Nat) (hk : k ≤ 20) (i : Fin 8),
      merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs k hk i < 2 ^ 32 := by
    intro k
    induction k with
    | zero => intro _ i; exact blake3Compress_lt _ _ _ _ _ i
    | succ d _ => intro hd i; exact blake3Compress_lt _ _ _ _ _ i
  unfold compMsgBlock
  split
  · unfold concat8; split
    · exact hSk _
    · exact hRn _
  · split
    · unfold concat8; split
      · exact hSk _
      · exact blake3Compress_lt _ _ _ _ _ _
    · unfold swap8 concat8; dsimp only; split
      · dsimp only; split
        · exact hSib _ _
        · exact hclimb_lt _ _ _
      · dsimp only; split
        · exact hclimb_lt _ _ _
        · exact hSib _ _

/-- Active-row honest witness assignment for compression `c : Fin 22`, local row `loc : Fin 64`. -/
def buildM2V2ActiveRow (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat)
    (c : Fin 22) (loc : Fin 64) : Fin 64 → Fp :=
  let blk := compMsgBlock sk noteRand dirs sibs c
  let flags := compFlags c.val
  if hG : loc.val < 56 then
    let ep := loc.val / 4
    let r : Fin 7 := ⟨loc.val / 8, by omega⟩
    let g : Fin 8 := ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩
    let st := blake3EpochState blk flags ep
    let aIn := st (G_INDICES g ⟨0, by decide⟩)
    let bIn := st (G_INDICES g ⟨1, by decide⟩)
    let cIn := st (G_INDICES g ⟨2, by decide⟩)
    let dIn := st (G_INDICES g ⟨3, by decide⟩)
    let mx := blk (MSG_SCHED r g ⟨0, by decide⟩)
    let my := blk (MSG_SCHED r g ⟨1, by decide⟩)
    let a1 := add32 (add32 aIn bIn) mx
    let z0 := xor32 dIn a1
    let d1 := rotr32 16 z0
    let c1 := add32 cIn d1
    let z1 := xor32 bIn c1
    let b1 := rotr32 12 z1
    let a2 := add32 (add32 a1 b1) my
    let z2 := xor32 d1 a2
    let d2 := rotr32 8 z2
    let c2 := add32 c1 d2
    let z3 := xor32 b1 c2
    fun col =>
      if h0 : col.val < 5 then Fp.ofNat (splitA dIn ⟨col.val, h0⟩)
      else if h1 : col.val < 10 then Fp.ofNat (splitA a1 ⟨col.val - 5, by omega⟩)
      else if h2 : col.val < 15 then Fp.ofNat (splitA z0 ⟨col.val - 10, by omega⟩)
      else if h3 : col.val < 20 then Fp.ofNat (splitA bIn ⟨col.val - 15, by omega⟩)
      else if h4 : col.val < 25 then Fp.ofNat (splitA c1 ⟨col.val - 20, by omega⟩)
      else if h5 : col.val < 30 then Fp.ofNat (splitA z1 ⟨col.val - 25, by omega⟩)
      else if h6 : col.val < 35 then Fp.ofNat (splitB d1 ⟨col.val - 30, by omega⟩)
      else if h7 : col.val < 40 then Fp.ofNat (splitB a2 ⟨col.val - 35, by omega⟩)
      else if h8 : col.val < 45 then Fp.ofNat (splitB z2 ⟨col.val - 40, by omega⟩)
      else if h9 : col.val < 50 then Fp.ofNat (splitB c2 ⟨col.val - 45, by omega⟩)
      else if h10 : col.val < 55 then Fp.ofNat (splitB z3 ⟨col.val - 50, by omega⟩)
      else match col.val with
        | 55 => Fp.ofNat aIn
        | 56 => Fp.ofNat cIn
        | 57 => Fp.ofNat mx
        | 58 => Fp.ofNat my
        | 59 => Fp.ofNat ((splitA z0 ⟨2, by decide⟩ / 16) % 2)
        | 60 => Fp.ofNat ((splitA z0 ⟨2, by decide⟩ / 32) % 2)
        | 61 => Fp.ofNat ((splitA z0 ⟨2, by decide⟩ / 64) % 2)
        | 62 => Fp.ofNat (splitB z2 ⟨1, by decide⟩ % 2)
        | _  => Fp.ofNat (splitB z2 ⟨1, by decide⟩ / 2)
  else if hF : loc.val < 60 then
    let i2 := loc.val - 56
    let st14 := blake3EpochState blk flags 14
    let loE := st14 ⟨2 * i2, by omega⟩
    let hiE := st14 ⟨8 + 2 * i2, by omega⟩
    let outE := xor32 loE hiE
    let loO := st14 ⟨1 + 2 * i2, by omega⟩
    let hiO := st14 ⟨9 + 2 * i2, by omega⟩
    let outO := xor32 loO hiO
    let hasMux : Bool := decide (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20))
    let dirB : Bool := if h : c.val = 0 then dirs ⟨0, by decide⟩
                       else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩
                       else false
    let sibE : Nat := if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨2 * i2, by omega⟩
                      else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨2 * i2, by omega⟩
                      else 0
    let sibO : Nat := if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨1 + 2 * i2, by omega⟩
                      else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨1 + 2 * i2, by omega⟩
                      else 0
    let leftE := if hasMux then (if dirB then sibE else outE) else 0
    let rightE := if hasMux then (if dirB then outE else sibE) else 0
    let leftO := if hasMux then (if dirB then sibO else outO) else 0
    let rightO := if hasMux then (if dirB then outO else sibO) else 0
    fun col =>
      if h0 : col.val < 5 then Fp.ofNat (splitA loE ⟨col.val, h0⟩)
      else if h1 : col.val < 10 then Fp.ofNat (splitA hiE ⟨col.val - 5, by omega⟩)
      else if h2 : col.val < 15 then Fp.ofNat (splitA outE ⟨col.val - 10, by omega⟩)
      else if h3 : col.val < 20 then Fp.ofNat (splitA loO ⟨col.val - 15, by omega⟩)
      else if h4 : col.val < 25 then Fp.ofNat (splitA hiO ⟨col.val - 20, by omega⟩)
      else if h5 : col.val < 30 then Fp.ofNat (splitA outO ⟨col.val - 25, by omega⟩)
      else match col.val with
        | 30 => Fp.ofNat sibE
        | 31 => Fp.ofNat sibO
        | 35 => Fp.ofBool dirB
        | 42 => Fp.ofNat leftO
        | 43 => Fp.ofNat rightO
        | 44 => if c.val = 0 then Fp.ofNat outE else 0
        | 52 => if c.val = 0 then Fp.ofNat outO else 0
        | 55 => Fp.ofNat hiE
        | 56 => Fp.ofNat hiO
        | 57 => Fp.ofNat leftE
        | 58 => Fp.ofNat rightE
        | 62 => Fp.ofBool dirB
        | _  => 0
  else
    let i2 := loc.val - 60
    if c.val = 0 then
      fun col => match col.val with
        | 42 => Fp.ofNat (sk ⟨1 + 2 * i2, by omega⟩)
        | 43 => Fp.ofNat (noteRand ⟨1 + 2 * i2, by omega⟩)
        | 44 => Fp.ofNat (sk ⟨2 * i2, by omega⟩)
        | 52 => Fp.ofNat (sk ⟨1 + 2 * i2, by omega⟩)
        | 57 => Fp.ofNat (sk ⟨2 * i2, by omega⟩)
        | 58 => Fp.ofNat (noteRand ⟨2 * i2, by omega⟩)
        | _  => 0
    else fun _ => 0

/-- Active-row total multiplicity emitted for `tup` across all `22 × 64 × 32` active slots. -/
def activeSlotMultSum (actRow : Fin 22 → Fin 64 → Fin 64 → Fp) (tup : LogUpTuple) : Fp :=
  sumRange 1408 (fun r =>
    if hr : r < 1408 then
      let c : Fin 22 := ⟨r / 64, by omega⟩
      let loc : Fin 64 := ⟨r % 64, Nat.mod_lt _ (by decide)⟩
      let rc := evalRowCoordsV2 (rowBits ⟨r, by omega⟩)
      let col := actRow c loc
      sumRange 32 (fun s =>
        if hs : s < 32 then
          let p := m2V2ActiveSlot rc col ⟨s, hs⟩
          if p.2 = tup then p.1 else 0
        else 0)
    else 0)

/-- Complete honest 64 × 2,048 witness trace for `whir-m2-blake3-v2`:
    rows `0..1407` (`c = 0..21`) hold active G/fin/handoff rows;
    rows `1408..2047` (`c = 22..31`) hold exact `T_XOR6`/`T_XOR7` lookup multiplicities in cols `0..31`. -/
def buildM2V2Trace (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) :
    Fin 2048 → Fin 64 → Fp :=
  let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
  fun row col =>
    let c := rowComp row
    let loc := rowLocal row
    if hc : c.val < 22 then
      actRow ⟨c.val, hc⟩ loc col
    else if hs : col.val < 32 then
      activeSlotMultSum actRow (tableSlotTuple c loc ⟨col.val, hs⟩)
    else 0

private theorem buildM2V2Trace_active_eq (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool)
    (sibs : Fin 20 → Fin 8 → Nat) (c : Fin 22) (loc : Fin 64) :
    buildM2V2Trace sk noteRand dirs sibs (mkRow ⟨c.val, by omega⟩ loc) =
      buildM2V2ActiveRow sk noteRand dirs sibs c loc := by
  funext col
  unfold buildM2V2Trace
  dsimp only
  rw [mkRow_comp, mkRow_local, dite_eq_left c.isLt]

private theorem splitA_rotr12 {z : Nat} (hz : z < 2 ^ 32) :
    reconB (Fp.ofNat (splitA z ⟨2, by decide⟩)) (Fp.ofNat (splitA z ⟨3, by decide⟩))
           (Fp.ofNat (splitA z ⟨4, by decide⟩)) (Fp.ofNat (splitA z ⟨0, by decide⟩))
           (Fp.ofNat (splitA z ⟨1, by decide⟩)) = Fp.ofNat (rotr32 12 z) := by
  have hlt := splitA_lt z
  have hP : 2 ^ 32 < P := by decide
  have hrec := reconA_splitA hz
  have h0 : (Fp.ofNat (splitA z ⟨0, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.1
  have h1 : (Fp.ofNat (splitA z ⟨1, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.1
  have h2 : (Fp.ofNat (splitA z ⟨2, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.1
  have h3 : (Fp.ofNat (splitA z ⟨3, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.1
  have h4 : (Fp.ofNat (splitA z ⟨4, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.2
  have hr12 := rotr12_exact h0 h1 h2 h3 h4
  have hrlt : rotr32 12 z < 2 ^ 32 := rotr32_lt (by decide) _
  apply Fp.ext
  rw [hr12.1, hrec, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]

private theorem nat_mod2_bool (n : Nat) :
    Fp.ofNat (n % 2) * (Fp.ofNat (n % 2) - 1) = 0 := by
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h0 | h1
  · rw [h0]; show (0 : Fp) * (0 - 1) = 0; rw [zero_mul]
  · rw [h1]; show (1 : Fp) * (1 - 1) = 0; rw [sub_self, mul_zero]

private theorem splitA_rotr16 {z : Nat} (hz : z < 2 ^ 32) :
    let l2 := splitA z ⟨2, by decide⟩
    let rb0 := Fp.ofNat ((l2 / 16) % 2)
    let rb1 := Fp.ofNat ((l2 / 32) % 2)
    let rb2 := Fp.ofNat ((l2 / 64) % 2)
    let hi3 := rb0 + rb1 * Fp.ofNat 2 + rb2 * Fp.ofNat 4
    let lo4 := Fp.ofNat l2 - hi3 * Fp.ofNat 16
    hi3 + Fp.ofNat (splitA z ⟨3, by decide⟩) * Fp.ofNat 8 +
      Fp.ofNat (splitA z ⟨4, by decide⟩) * Fp.ofNat 1024 +
      Fp.ofNat (splitA z ⟨0, by decide⟩) * Fp.ofNat 65536 +
      Fp.ofNat (splitA z ⟨1, by decide⟩) * Fp.ofNat 4194304 +
      lo4 * Fp.ofNat 268435456 = Fp.ofNat (rotr32 16 z) := by
  intro l2 rb0 rb1 rb2 hi3 lo4
  have hlt := splitA_lt z
  have hP : 2 ^ 32 < P := by decide
  have hrec := reconA_splitA hz
  have hl2 : l2 < 128 := hlt.2.2.1
  have h0 : (Fp.ofNat (splitA z ⟨0, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.1
  have h1 : (Fp.ofNat (splitA z ⟨1, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.1
  have h2 : (Fp.ofNat (splitA z ⟨2, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.1
  have h3 : (Fp.ofNat (splitA z ⟨3, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.1
  have h4 : (Fp.ofNat (splitA z ⟨4, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.2
  have hhi3_eq : hi3 = Fp.ofNat (l2 / 16) := by
    dsimp only [hi3, rb0, rb1, rb2]
    rw [← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_add]; congr 1; omega
  have hlo4_eq : lo4 = Fp.ofNat (l2 % 16) := by
    have hsp : Fp.ofNat l2 = Fp.ofNat (l2 % 16) + Fp.ofNat (l2 / 16) * Fp.ofNat 16 := by
      rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
    dsimp only [lo4]; rw [hhi3_eq, hsp, add_sub_cancel]
  have hlo4_xor48 : ∀ k : Fin 16, k.val + 48 = Nat.xor k.val 48 := by decide
  have hlo4_spec : lo4.val < 64 ∧ (lo4 + Fp.ofNat 48).val = Nat.xor lo4.val 48 := by
    rw [hlo4_eq, ← ofNat_add, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]
    exact ⟨by omega, hlo4_xor48 ⟨l2 % 16, by omega⟩⟩
  have hr16 := rotr16_exact h0 h1 h2 h3 h4
    (nat_mod2_bool (l2 / 16)) (nat_mod2_bool (l2 / 32)) (nat_mod2_bool (l2 / 64)) hlo4_spec
  have hrlt : rotr32 16 z < 2 ^ 32 := rotr32_lt (by decide) _
  apply Fp.ext
  rw [hr16.1, hrec, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]

private theorem splitB_rotr8 {z : Nat} (hz : z < 2 ^ 32) :
    let l1 := splitB z ⟨1, by decide⟩
    Fp.ofNat (l1 / 2) + Fp.ofNat (splitB z ⟨2, by decide⟩) * Fp.ofNat 64 +
      Fp.ofNat (splitB z ⟨3, by decide⟩) * Fp.ofNat 4096 +
      Fp.ofNat (splitB z ⟨4, by decide⟩) * Fp.ofNat 262144 +
      Fp.ofNat (splitB z ⟨0, by decide⟩) * Fp.ofNat 16777216 +
      Fp.ofNat (l1 % 2) * Fp.ofNat 2147483648 = Fp.ofNat (rotr32 8 z) := by
  intro l1
  have hlt := splitB_lt z
  have hP : 2 ^ 32 < P := by decide
  have hrec := reconB_splitB hz
  have hl1 : l1 < 128 := hlt.2.1
  have h0 : (Fp.ofNat (splitB z ⟨0, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.1
  have h1 : (Fp.ofNat (splitB z ⟨1, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.1
  have h2 : (Fp.ofNat (splitB z ⟨2, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.1
  have h3 : (Fp.ofNat (splitB z ⟨3, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.1
  have h4 : (Fp.ofNat (splitB z ⟨4, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.2
  have hsplit : Fp.ofNat l1 - Fp.ofNat (l1 % 2) - Fp.ofNat (l1 / 2) * Fp.ofNat 2 = 0 := by
    have hsp : Fp.ofNat l1 = Fp.ofNat (l1 / 2) * Fp.ofNat 2 + Fp.ofNat (l1 % 2) := by
      rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
    rw [hsp, add_sub_cancel, sub_self]
  have hr8 := rotr8_exact h0 h1 h2 h3 h4
    (nat_mod2_bool l1)
    (show (Fp.ofNat (l1 / 2)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; omega) hsplit
  have hrlt : rotr32 8 z < 2 ^ 32 := rotr32_lt (by decide) _
  apply Fp.ext
  rw [hr8.1, hrec, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]

private theorem splitB_rotr7 {z : Nat} (hz : z < 2 ^ 32) :
    Fp.ofNat (splitB z ⟨1, by decide⟩) + Fp.ofNat (splitB z ⟨2, by decide⟩) * Fp.ofNat 128 +
      Fp.ofNat (splitB z ⟨3, by decide⟩) * Fp.ofNat 8192 +
      Fp.ofNat (splitB z ⟨4, by decide⟩) * Fp.ofNat 524288 +
      Fp.ofNat (splitB z ⟨0, by decide⟩) * Fp.ofNat 33554432 = Fp.ofNat (rotr32 7 z) := by
  have hlt := splitB_lt z
  have hP : 2 ^ 32 < P := by decide
  have hrec := reconB_splitB hz
  have h0 : (Fp.ofNat (splitB z ⟨0, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.1
  have h1 : (Fp.ofNat (splitB z ⟨1, by decide⟩)).val < 128 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.1
  have h2 : (Fp.ofNat (splitB z ⟨2, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.1
  have h3 : (Fp.ofNat (splitB z ⟨3, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.1
  have h4 : (Fp.ofNat (splitB z ⟨4, by decide⟩)).val < 64 := by rw [ofNat_eq_of_lt (by omega)]; exact hlt.2.2.2.2
  have hr7 := rotr7_exact h0 h1 h2 h3 h4
  have hrlt : rotr32 7 z < 2 ^ 32 := rotr32_lt (by decide) _
  apply Fp.ext
  rw [hr7.1, hrec, ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)]

private theorem buildM2V2Trace_air_zero_G {pubRoot pubNf sk noteRand : Fin 8 → Nat}
    {dirs : Fin 20 → Bool} {sibs : Fin 20 → Fin 8 → Nat}
    (hSk : ∀ i, sk i < 2 ^ 32) (hRn : ∀ i, noteRand i < 2 ^ 32) (hSib : ∀ d i, sibs d i < 2 ^ 32)
    (c : Fin 22) (loc : Fin 64) (hG : loc.val < 56) :
    ∀ eqv ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
              (buildM2V2ActiveRow sk noteRand dirs sibs c loc) pubRoot pubNf, eqv = 0 := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, hAct, hC0, hC1, _, _, _, _⟩ := hcomp
  obtain ⟨heq2, _, _, _, hIsG, hIsIv, _, hFin, _, h60, _, _, _, _, _, _, _, _, _, hIvA, hIvB, hIvD⟩ := hloc
  have hAct1 : rc.isAct = 1 := by dsimp [rc]; rw [hAct]; simp only [cF, decide_eq_true c.isLt, ofBool, ite_true]
  have hIsG1 : rc.isG = 1 := by dsimp [rc]; rw [hIsG]; simp only [decide_eq_true hG, ofBool, ite_true]
  have hFin0 : rc.isFin = 0 := by dsimp [rc]; rw [hFin]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
  have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [h60]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  let blk := compMsgBlock sk noteRand dirs sibs c
  let flags := compFlags c.val
  have hblkLt : ∀ w : Fin 16, blk w < 2 ^ 32 := compMsgBlock_lt hSk hRn hSib c
  have hcfLt : flags < 2 ^ 32 := by
    dsimp [flags, compFlags]
    cases c.val with
    | zero => decide
    | succ n => cases n with
      | zero => decide
      | succ _ => show FLAG_NODE < 2 ^ 32; decide
  let ep := loc.val / 4
  let r : Fin 7 := ⟨loc.val / 8, by omega⟩
  let g : Fin 8 := ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩
  let st := blake3EpochState blk flags ep
  let aIn := st (G_INDICES g ⟨0, by decide⟩)
  let bIn := st (G_INDICES g ⟨1, by decide⟩)
  let cIn := st (G_INDICES g ⟨2, by decide⟩)
  let dIn := st (G_INDICES g ⟨3, by decide⟩)
  let mx := blk (MSG_SCHED r g ⟨0, by decide⟩)
  let my := blk (MSG_SCHED r g ⟨1, by decide⟩)
  let a1 := add32 (add32 aIn bIn) mx
  let z0 := xor32 dIn a1
  let d1 := rotr32 16 z0
  let c1 := add32 cIn d1
  let z1 := xor32 bIn c1
  let b1 := rotr32 12 z1
  let a2 := add32 (add32 a1 b1) my
  let z2 := xor32 d1 a2
  let d2 := rotr32 8 z2
  let c2 := add32 c1 d2
  have haInLt : aIn < 2 ^ 32 := blake3EpochState_lt blk flags ep _
  have hbInLt : bIn < 2 ^ 32 := blake3EpochState_lt blk flags ep _
  have hcInLt : cIn < 2 ^ 32 := blake3EpochState_lt blk flags ep _
  have hdInLt : dIn < 2 ^ 32 := blake3EpochState_lt blk flags ep _
  have hmxLt : mx < 2 ^ 32 := hblkLt _
  have hmyLt : my < 2 ^ 32 := hblkLt _
  have ha1Lt : a1 < 2 ^ 32 := add32_lt _ _
  have hz0Lt : z0 < 2 ^ 32 := xor32_lt _ _
  have hd1Lt : d1 < 2 ^ 32 := rotr32_lt (by decide) _
  have hc1Lt : c1 < 2 ^ 32 := add32_lt _ _
  have hz1Lt : z1 < 2 ^ 32 := xor32_lt _ _
  have hb1Lt : b1 < 2 ^ 32 := rotr32_lt (by decide) _
  have ha2Lt : a2 < 2 ^ 32 := add32_lt _ _
  have hz2Lt : z2 < 2 ^ 32 := xor32_lt _ _
  have hd2Lt : d2 < 2 ^ 32 := rotr32_lt (by decide) _
  have hc2Lt : c2 < 2 ^ 32 := add32_lt _ _
  have hbit01 : ∀ n : Nat, Fp.ofNat (n % 2) * (Fp.ofNat (n % 2) - 1) = 0 := by
    intro n; have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases h2 with h0 | h1
    · rw [h0]; show (0 : Fp) * (0 - 1) = 0; rw [zero_mul]
    · rw [h1]; show (1 : Fp) * (1 - 1) = 0; rw [sub_self, mul_zero]
  generalize hcolDef : buildM2V2ActiveRow sk noteRand dirs sibs c loc = col
  have hcol_dIn : reconA (col ⟨0, by decide⟩) (col ⟨1, by decide⟩) (col ⟨2, by decide⟩)
                         (col ⟨3, by decide⟩) (col ⟨4, by decide⟩) = Fp.ofNat dIn := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconA_splitA hdInLt
  have hcol_a1 : reconA (col ⟨5, by decide⟩) (col ⟨6, by decide⟩) (col ⟨7, by decide⟩)
                        (col ⟨8, by decide⟩) (col ⟨9, by decide⟩) = Fp.ofNat a1 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconA_splitA ha1Lt
  have hcol_bIn : reconA (col ⟨15, by decide⟩) (col ⟨16, by decide⟩) (col ⟨17, by decide⟩)
                         (col ⟨18, by decide⟩) (col ⟨19, by decide⟩) = Fp.ofNat bIn := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconA_splitA hbInLt
  have hcol_c1 : reconA (col ⟨20, by decide⟩) (col ⟨21, by decide⟩) (col ⟨22, by decide⟩)
                        (col ⟨23, by decide⟩) (col ⟨24, by decide⟩) = Fp.ofNat c1 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconA_splitA hc1Lt
  have hcol_d1 : reconB (col ⟨30, by decide⟩) (col ⟨31, by decide⟩) (col ⟨32, by decide⟩)
                        (col ⟨33, by decide⟩) (col ⟨34, by decide⟩) = Fp.ofNat d1 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconB_splitB hd1Lt
  have hcol_a2 : reconB (col ⟨35, by decide⟩) (col ⟨36, by decide⟩) (col ⟨37, by decide⟩)
                        (col ⟨38, by decide⟩) (col ⟨39, by decide⟩) = Fp.ofNat a2 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconB_splitB ha2Lt
  have hcol_c2 : reconB (col ⟨45, by decide⟩) (col ⟨46, by decide⟩) (col ⟨47, by decide⟩)
                        (col ⟨48, by decide⟩) (col ⟨49, by decide⟩) = Fp.ofNat c2 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact reconB_splitB hc2Lt
  have hcol_b1 : reconB (col ⟨27, by decide⟩) (col ⟨28, by decide⟩) (col ⟨29, by decide⟩)
                        (col ⟨25, by decide⟩) (col ⟨26, by decide⟩) = Fp.ofNat b1 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact splitA_rotr12 hz1Lt
  have hcol_r16 :
      let hi3 := col ⟨59, by decide⟩ + col ⟨60, by decide⟩ * Fp.ofNat 2 + col ⟨61, by decide⟩ * Fp.ofNat 4
      let lo4 := col ⟨12, by decide⟩ - hi3 * Fp.ofNat 16
      hi3 + col ⟨13, by decide⟩ * Fp.ofNat 8 + col ⟨14, by decide⟩ * Fp.ofNat 1024 +
        col ⟨10, by decide⟩ * Fp.ofNat 65536 + col ⟨11, by decide⟩ * Fp.ofNat 4194304 +
        lo4 * Fp.ofNat 268435456 = Fp.ofNat d1 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact splitA_rotr16 hz0Lt
  have hcol_r8 :
      col ⟨63, by decide⟩ + col ⟨42, by decide⟩ * Fp.ofNat 64 + col ⟨43, by decide⟩ * Fp.ofNat 4096 +
        col ⟨44, by decide⟩ * Fp.ofNat 262144 + col ⟨40, by decide⟩ * Fp.ofNat 16777216 +
        col ⟨62, by decide⟩ * Fp.ofNat 2147483648 = Fp.ofNat d2 := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact splitB_rotr8 hz2Lt
  have hcol_aIn : col ⟨55, by decide⟩ = Fp.ofNat aIn := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  have hcol_cIn : col ⟨56, by decide⟩ = Fp.ofNat cIn := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  have hcol_mx : col ⟨57, by decide⟩ = Fp.ofNat mx := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  have hcol_my : col ⟨58, by decide⟩ = Fp.ofNat my := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  have hcol_41 : col ⟨41, by decide⟩ = Fp.ofNat (splitB z2 ⟨1, by decide⟩) := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  have hcol_62 : col ⟨62, by decide⟩ = Fp.ofNat (splitB z2 ⟨1, by decide⟩ % 2) := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  have hcol_63 : col ⟨63, by decide⟩ = Fp.ofNat (splitB z2 ⟨1, by decide⟩ / 2) := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
  change ∀ eqv ∈ m2V2AirConstraints rc col pubRoot pubNf, eqv = 0
  intro eqv hmem
  simp only [m2V2AirConstraints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hAct1, hIsG1, one_mul, hcol_aIn, hcol_bIn, hcol_mx, hcol_a1, one_mul]; exact add32_carry3 haInLt hbInLt hmxLt
  · rw [hAct1, hIsG1, one_mul, hcol_cIn, hcol_d1, hcol_c1, one_mul]; exact add32_carry2 hcInLt hd1Lt
  · rw [hAct1, hIsG1, one_mul, hcol_a1, hcol_b1, hcol_my, hcol_a2, one_mul]; exact add32_carry3 ha1Lt hb1Lt hmyLt
  · rw [hAct1, hIsG1, one_mul, hcol_c1, hcol_r8, hcol_c2, one_mul]; exact add32_carry2 hc1Lt hd2Lt
  · rw [hAct1, hIsG1, one_mul, one_mul, ← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact hbit01 _
  · rw [hAct1, hIsG1, one_mul, one_mul, ← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact hbit01 _
  · rw [hAct1, hIsG1, one_mul, one_mul, ← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; exact hbit01 _
  · rw [hAct1, hIsG1, one_mul, one_mul, hcol_d1, hcol_r16, sub_self]
  · rw [hAct1, hIsG1, hFin0, add_zero, one_mul, one_mul, hcol_62]; exact hbit01 _
  · rw [hAct1, hIsG1, one_mul, one_mul, hcol_41, hcol_62, hcol_63]
    let l1 := splitB z2 ⟨1, by decide⟩
    have hsp : Fp.ofNat l1 = Fp.ofNat (l1 / 2) * Fp.ofNat 2 + Fp.ofNat (l1 % 2) := by
      rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
    rw [hsp, add_sub_cancel, sub_self]
  · by_cases hiv : loc.val < 4
    · have hep0 : ep = 0 := by dsimp [ep]; omega
      have hg4 : g = ⟨loc.val % 4, by omega⟩ := by ext; dsimp [g]; omega
      have hinit := blake3_epoch0_init blk flags hcfLt ⟨loc.val % 4, by omega⟩
      rw [hcol_aIn]; dsimp only [rc]; rw [hIvA]
      have ha : aIn = BLAKE3_IV ⟨loc.val % 4, by omega⟩ := by dsimp [aIn, st]; rw [hep0, hg4]; exact hinit.1
      rw [ha, sub_self, mul_zero]
    · have hIv0 : rc.isIv = 0 := by dsimp [rc]; rw [hIsIv]; simp only [decide_eq_false hiv, ofBool, Bool.false_eq_true, ite_false]
      rw [hIv0, mul_zero, zero_mul]
  · by_cases hiv : loc.val < 4
    · have hep0 : ep = 0 := by dsimp [ep]; omega
      have hg4 : g = ⟨loc.val % 4, by omega⟩ := by ext; dsimp [g]; omega
      have hinit := blake3_epoch0_init blk flags hcfLt ⟨loc.val % 4, by omega⟩
      rw [hcol_bIn]; dsimp only [rc]; rw [hIvB]
      have hb : bIn = BLAKE3_IV ⟨4 + loc.val % 4, by omega⟩ := by dsimp [bIn, st]; rw [hep0, hg4]; exact hinit.2.1
      rw [hb, sub_self, mul_zero]
    · have hIv0 : rc.isIv = 0 := by dsimp [rc]; rw [hIsIv]; simp only [decide_eq_false hiv, ofBool, Bool.false_eq_true, ite_false]
      rw [hIv0, mul_zero, zero_mul]
  · by_cases hiv : loc.val < 4
    · have hep0 : ep = 0 := by dsimp [ep]; omega
      have hg4 : g = ⟨loc.val % 4, by omega⟩ := by ext; dsimp [g]; omega
      have hinit := blake3_epoch0_init blk flags hcfLt ⟨loc.val % 4, by omega⟩
      rw [hcol_cIn]; dsimp only [rc]; rw [hIvA]
      have hc' : cIn = BLAKE3_IV ⟨loc.val % 4, by omega⟩ := by dsimp [cIn, st]; rw [hep0, hg4]; exact hinit.2.2.1
      rw [hc', sub_self, mul_zero]
    · have hIv0 : rc.isIv = 0 := by dsimp [rc]; rw [hIsIv]; simp only [decide_eq_false hiv, ofBool, Bool.false_eq_true, ite_false]
      rw [hIv0, mul_zero, zero_mul]
  · by_cases hiv : loc.val < 4
    · have hep0 : ep = 0 := by dsimp [ep]; omega
      have hg4 : g = ⟨loc.val % 4, by omega⟩ := by ext; dsimp [g]; omega
      have hinit := blake3_epoch0_init blk flags hcfLt ⟨loc.val % 4, by omega⟩
      rw [hAct1, one_mul, hcol_dIn]; dsimp only [rc]; rw [hIvD, hC0, hC1, heq2 ⟨3, by decide⟩]
      have hd : dIn = (match loc.val % 4 with | 2 => 64 | 3 => flags | _ => 0) := by
        dsimp [dIn, st]; rw [hep0, hg4]; exact hinit.2.2.2
      rw [hd]
      have hmatch : Fp.ofNat (match loc.val % 4 with | 2 => 64 | 3 => flags | _ => 0) -
          Fp.ofNat (match loc.val % 4 with | 2 => 64 | 3 => 0x0B | _ => 0) =
          Fp.ofBool (decide (loc.val % 4 = (⟨3, by decide⟩ : Fin 4).val)) *
            (Fp.ofBool (decide (cF.val = 0)) * Fp.ofNat 0x20 +
             Fp.ofBool (decide (cF.val = 1)) * Fp.ofNat 0x40) := by
        have h4 : loc.val % 4 = 0 ∨ loc.val % 4 = 1 ∨ loc.val % 4 = 2 ∨ loc.val % 4 = 3 := by omega
        rcases h4 with h | h | h | h
        · rw [h]; show Fp.ofNat 0 - Fp.ofNat 0 = Fp.ofBool false * _; simp only [ofBool, Bool.false_eq_true, ite_false, zero_mul, sub_self]
        · rw [h]; show Fp.ofNat 0 - Fp.ofNat 0 = Fp.ofBool false * _; simp only [ofBool, Bool.false_eq_true, ite_false, zero_mul, sub_self]
        · rw [h]; show Fp.ofNat 64 - Fp.ofNat 64 = Fp.ofBool false * _; simp only [ofBool, Bool.false_eq_true, ite_false, zero_mul, sub_self]
        · rw [h]; show Fp.ofNat flags - Fp.ofNat 0x0B = Fp.ofBool true * _
          simp only [ofBool, ite_true, one_mul]
          by_cases hc0 : c.val = 0
          · have hc1 : ¬ (c.val = 1) := by omega
            have hfl : flags = FLAG_CM := by simp only [flags, compFlags, hc0]
            rw [hfl]; simp only [cF, hc0, decide_true, ite_true, one_mul]
            decide
          · by_cases hc1 : c.val = 1
            · have hfl : flags = FLAG_NF := by simp only [flags, compFlags, hc1]
              rw [hfl]; simp only [cF, hc1, decide_true, ite_true, one_mul]
              decide
            · have hfl : flags = 0x0B := by
                dsimp [flags, compFlags]; cases h' : c.val with
                | zero => omega | succ n => cases n with | zero => omega | succ _ => rfl
              rw [hfl]; simp only [cF, hc0, hc1, decide_false, Bool.false_eq_true, ite_false, zero_mul, add_zero, sub_self]
      rw [hmatch, sub_self, mul_zero]
    · have hIv0 : rc.isIv = 0 := by dsimp [rc]; rw [hIsIv]; simp only [decide_eq_false hiv, ofBool, Bool.false_eq_true, ite_false]
      rw [hIv0, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [h600, mul_zero, zero_mul]
  · rw [h600, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]

private theorem compMsgBlock_1 (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) :
    blake3Compress BLAKE3_IV (compMsgBlock sk noteRand dirs sibs ⟨1, by decide⟩) 0 64 (compFlags 1) =
      blake3Compress BLAKE3_IV (concat8 sk (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM)) 0 64 FLAG_NF := rfl

private theorem compMsgBlock_21 (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) :
    blake3Compress BLAKE3_IV (compMsgBlock sk noteRand dirs sibs ⟨21, by decide⟩) 0 64 (compFlags 21) =
      merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs 20 (Nat.le_refl 20) := rfl

private theorem buildM2V2Trace_air_zero_fin {pubRoot pubNf sk noteRand : Fin 8 → Nat}
    {dirs : Fin 20 → Bool} {sibs : Fin 20 → Fin 8 → Nat}
    (hrel : M2Relation pubRoot pubNf sk noteRand dirs sibs)
    (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (hF : loc.val < 60) :
    ∀ eqv ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
              (buildM2V2ActiveRow sk noteRand dirs sibs c loc) pubRoot pubNf, eqv = 0 := by
  obtain ⟨_, _, _, hNfEq, hRtEq⟩ := hrel
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, hAct, hC0, hC1, hC21, _, hFM, _⟩ := hcomp
  obtain ⟨_, _, _, _, hIsG, hIsIv, _, hFin, _, h60, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  have hAct1 : rc.isAct = 1 := by dsimp [rc]; rw [hAct]; simp only [cF, decide_eq_true c.isLt, ofBool, ite_true]
  have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hIsG]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
  have hIsIv0 : rc.isIv = 0 := by dsimp [rc]; rw [hIsIv]; simp only [decide_eq_false (by omega : ¬ loc.val < 4), ofBool, Bool.false_eq_true, ite_false]
  have hFin1 : rc.isFin = 1 := by dsimp [rc]; rw [hFin]; simp only [decide_eq_true (by omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
  have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [h60]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  let blk := compMsgBlock sk noteRand dirs sibs c
  let flags := compFlags c.val
  let i2 := loc.val - 56
  let st14 := blake3EpochState blk flags 14
  let loE := st14 ⟨2 * i2, by omega⟩
  let hiE := st14 ⟨8 + 2 * i2, by omega⟩
  let outE := xor32 loE hiE
  let loO := st14 ⟨1 + 2 * i2, by omega⟩
  let hiO := st14 ⟨9 + 2 * i2, by omega⟩
  let outO := xor32 loO hiO
  have hhiELt : hiE < 2 ^ 32 := blake3EpochState_lt blk flags 14 _
  have hhiOLt : hiO < 2 ^ 32 := blake3EpochState_lt blk flags 14 _
  have houtELt : outE < 2 ^ 32 := xor32_lt _ _
  have houtOLt : outO < 2 ^ 32 := xor32_lt _ _
  let hasMux : Bool := decide (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20))
  let dirB : Bool := if h : c.val = 0 then dirs ⟨0, by decide⟩
                     else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩
                     else false
  let sibE : Nat := if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨2 * i2, by omega⟩
                    else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨2 * i2, by omega⟩
                    else 0
  let sibO : Nat := if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨1 + 2 * i2, by omega⟩
                    else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨1 + 2 * i2, by omega⟩
                    else 0
  generalize hcolDef : buildM2V2ActiveRow sk noteRand dirs sibs c loc = col
  have hcol_a1 : reconA (col ⟨5, by decide⟩) (col ⟨6, by decide⟩) (col ⟨7, by decide⟩)
                        (col ⟨8, by decide⟩) (col ⟨9, by decide⟩) = Fp.ofNat hiE := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; exact reconA_splitA hhiELt
  have hcol_c1 : reconA (col ⟨20, by decide⟩) (col ⟨21, by decide⟩) (col ⟨22, by decide⟩)
                        (col ⟨23, by decide⟩) (col ⟨24, by decide⟩) = Fp.ofNat hiO := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; exact reconA_splitA hhiOLt
  have hcol_outE : reconA (col ⟨10, by decide⟩) (col ⟨11, by decide⟩) (col ⟨12, by decide⟩)
                          (col ⟨13, by decide⟩) (col ⟨14, by decide⟩) = Fp.ofNat outE := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; exact reconA_splitA houtELt
  have hcol_outO : reconA (col ⟨25, by decide⟩) (col ⟨26, by decide⟩) (col ⟨27, by decide⟩)
                          (col ⟨28, by decide⟩) (col ⟨29, by decide⟩) = Fp.ofNat outO := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; exact reconA_splitA houtOLt
  have hcol_aIn : col ⟨55, by decide⟩ = Fp.ofNat hiE := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_cIn : col ⟨56, by decide⟩ = Fp.ofNat hiO := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_dir : col ⟨62, by decide⟩ = Fp.ofBool dirB := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_sibE : col ⟨30, by decide⟩ = Fp.ofNat sibE := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_sibO : col ⟨31, by decide⟩ = Fp.ofNat sibO := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_35 : col ⟨35, by decide⟩ = Fp.ofBool dirB := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_36 : col ⟨36, by decide⟩ = 0 := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_37 : col ⟨37, by decide⟩ = 0 := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_38 : col ⟨38, by decide⟩ = 0 := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_39 : col ⟨39, by decide⟩ = 0 := by rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_57 : col ⟨57, by decide⟩ = Fp.ofNat (if hasMux then (if dirB then sibE else outE) else 0) := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_58 : col ⟨58, by decide⟩ = Fp.ofNat (if hasMux then (if dirB then outE else sibE) else 0) := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_42 : col ⟨42, by decide⟩ = Fp.ofNat (if hasMux then (if dirB then sibO else outO) else 0) := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_43 : col ⟨43, by decide⟩ = Fp.ofNat (if hasMux then (if dirB then outO else sibO) else 0) := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_44 : col ⟨44, by decide⟩ = (if c.val = 0 then Fp.ofNat outE else 0) := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_52 : col ⟨52, by decide⟩ = (if c.val = 0 then Fp.ofNat outO else 0) := by
    rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
  have hcol_a2 : reconB (col ⟨35, by decide⟩) (col ⟨36, by decide⟩) (col ⟨37, by decide⟩)
                        (col ⟨38, by decide⟩) (col ⟨39, by decide⟩) = Fp.ofBool dirB := by
    rw [hcol_35, hcol_36, hcol_37, hcol_38, hcol_39]; unfold reconB; simp only [zero_mul, add_zero]
  have hout_eq_comp : ∀ (j : Fin 8),
      xor32 (st14 ⟨j.val, by omega⟩) (st14 ⟨j.val + 8, by omega⟩) =
        blake3Compress BLAKE3_IV blk 0 64 flags j := fun j => (congrFun (blake3Compress_eq_epoch14 blk flags) j).symm
  change ∀ eqv ∈ m2V2AirConstraints rc col pubRoot pubNf, eqv = 0
  intro eqv hmem
  simp only [m2V2AirConstraints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hIsG0, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul]
  · rw [hAct1, hIsG0, hFin1, zero_add, one_mul, one_mul, hcol_dir]; cases dirB <;> simp only [ofBool, Bool.false_eq_true, ite_true, ite_false, zero_mul, sub_self, mul_zero]
  · rw [hIsG0, mul_zero, zero_mul]
  · rw [hIsIv0, mul_zero, zero_mul]
  · rw [hIsIv0, mul_zero, zero_mul]
  · rw [hIsIv0, mul_zero, zero_mul]
  · rw [hIsIv0, zero_mul]
  · rw [hcol_aIn, hcol_a1, sub_self, mul_zero]
  · rw [hcol_cIn, hcol_c1, sub_self, mul_zero]
  · rw [hcol_a2, hcol_dir, sub_self, mul_zero]
  · by_cases hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)
    · have hm : hasMux = true := decide_eq_true hfm
      rw [hcol_57, hm, hcol_outE, hcol_sibE, hcol_dir]
      cases dirB <;> simp only [ofBool, Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, mul_zero]
    · have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hFM]; simp only [cF, decide_eq_false hfm, ofBool, Bool.false_eq_true, ite_false]
      rw [hFM0, zero_mul, zero_mul]
  · by_cases hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)
    · have hm : hasMux = true := decide_eq_true hfm
      rw [hcol_58, hm, hcol_outE, hcol_sibE, hcol_dir]
      cases dirB <;> simp only [ofBool, Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, mul_zero]
    · have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hFM]; simp only [cF, decide_eq_false hfm, ofBool, Bool.false_eq_true, ite_false]
      rw [hFM0, zero_mul, zero_mul]
  · by_cases hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)
    · have hm : hasMux = true := decide_eq_true hfm
      rw [hcol_42, hm, hcol_outO, hcol_sibO, hcol_dir]
      cases dirB <;> simp only [ofBool, Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, mul_zero]
    · have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hFM]; simp only [cF, decide_eq_false hfm, ofBool, Bool.false_eq_true, ite_false]
      rw [hFM0, zero_mul, zero_mul]
  · by_cases hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)
    · have hm : hasMux = true := decide_eq_true hfm
      rw [hcol_43, hm, hcol_outO, hcol_sibO, hcol_dir]
      cases dirB <;> simp only [ofBool, Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add, mul_zero]
    · have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hFM]; simp only [cF, decide_eq_false hfm, ofBool, Bool.false_eq_true, ite_false]
      rw [hFM0, zero_mul, zero_mul]
  · by_cases hc0 : c.val = 0
    · rw [hcol_44, ite_eq_left hc0, hcol_outE, sub_self, mul_zero]
    · have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hC0]; simp only [cF, decide_eq_false hc0, ofBool, Bool.false_eq_true, ite_false]
      rw [hC00, zero_mul, zero_mul]
  · by_cases hc0 : c.val = 0
    · rw [hcol_52, ite_eq_left hc0, hcol_outO, sub_self, mul_zero]
    · have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hC0]; simp only [cF, decide_eq_false hc0, ofBool, Bool.false_eq_true, ite_false]
      rw [hC00, zero_mul, zero_mul]
  · rw [h600, mul_zero, zero_mul]
  · rw [h600, mul_zero, zero_mul]
  · by_cases hc1 : c.val = 1
    · rw [hcol_outE]; dsimp only [rc]
      rw [eq2_dot4_local cF loc (fun j => pubNf ⟨2 * j.val, by omega⟩)]
      have hidx : (⟨2 * (loc.val % 4), by omega⟩ : Fin 8) = ⟨2 * i2, by omega⟩ := by ext; dsimp [i2]; omega
      rw [hidx]
      have hhi_eq : (⟨8 + 2 * i2, by omega⟩ : Fin 16) = ⟨2 * i2 + 8, by omega⟩ := by ext; dsimp only; omega
      have hcEq : c = ⟨1, by decide⟩ := Fin.ext hc1
      have hout_nf : outE = pubNf ⟨2 * i2, by omega⟩ := by
        dsimp only [outE, loE, hiE]; rw [hhi_eq, hout_eq_comp ⟨2 * i2, by omega⟩]
        dsimp only [blk, flags]; rw [hcEq]
        exact congrFun ((compMsgBlock_1 sk noteRand dirs sibs).trans hNfEq.symm) ⟨2 * i2, by omega⟩
      rw [hout_nf, sub_self, mul_zero]
    · have hC10 : rc.isC1 = 0 := by dsimp [rc]; rw [hC1]; simp only [cF, decide_eq_false hc1, ofBool, Bool.false_eq_true, ite_false]
      rw [hC10, zero_mul, zero_mul]
  · by_cases hc1 : c.val = 1
    · rw [hcol_outO]; dsimp only [rc]
      rw [eq2_dot4_local cF loc (fun j => pubNf ⟨2 * j.val + 1, by omega⟩)]
      have hidx : (⟨2 * (loc.val % 4) + 1, by omega⟩ : Fin 8) = ⟨1 + 2 * i2, by omega⟩ := by ext; dsimp [i2]; omega
      rw [hidx]
      have hhi_eq : (⟨9 + 2 * i2, by omega⟩ : Fin 16) = ⟨(1 + 2 * i2) + 8, by omega⟩ := by ext; dsimp only; omega
      have hcEq : c = ⟨1, by decide⟩ := Fin.ext hc1
      have hout_nf : outO = pubNf ⟨1 + 2 * i2, by omega⟩ := by
        dsimp only [outO, loO, hiO]; rw [hhi_eq, hout_eq_comp ⟨1 + 2 * i2, by omega⟩]
        dsimp only [blk, flags]; rw [hcEq]
        exact congrFun ((compMsgBlock_1 sk noteRand dirs sibs).trans hNfEq.symm) ⟨1 + 2 * i2, by omega⟩
      rw [hout_nf, sub_self, mul_zero]
    · have hC10 : rc.isC1 = 0 := by dsimp [rc]; rw [hC1]; simp only [cF, decide_eq_false hc1, ofBool, Bool.false_eq_true, ite_false]
      rw [hC10, zero_mul, zero_mul]
  · by_cases hc21 : c.val = 21
    · rw [hcol_outE]; dsimp only [rc]
      rw [eq2_dot4_local cF loc (fun j => pubRoot ⟨2 * j.val, by omega⟩)]
      have hidx : (⟨2 * (loc.val % 4), by omega⟩ : Fin 8) = ⟨2 * i2, by omega⟩ := by ext; dsimp [i2]; omega
      rw [hidx]
      have hhi_eq : (⟨8 + 2 * i2, by omega⟩ : Fin 16) = ⟨2 * i2 + 8, by omega⟩ := by ext; dsimp only; omega
      have hcEq : c = ⟨21, by decide⟩ := Fin.ext hc21
      have hout_rt : outE = pubRoot ⟨2 * i2, by omega⟩ := by
        dsimp only [outE, loE, hiE]; rw [hhi_eq, hout_eq_comp ⟨2 * i2, by omega⟩]
        dsimp only [blk, flags]; rw [hcEq]
        exact congrFun ((compMsgBlock_21 sk noteRand dirs sibs).trans hRtEq) ⟨2 * i2, by omega⟩
      rw [hout_rt, sub_self, mul_zero]
    · have hC210 : rc.isC21 = 0 := by dsimp [rc]; rw [hC21]; simp only [cF, decide_eq_false hc21, ofBool, Bool.false_eq_true, ite_false]
      rw [hC210, zero_mul, zero_mul]
  · by_cases hc21 : c.val = 21
    · rw [hcol_outO]; dsimp only [rc]
      rw [eq2_dot4_local cF loc (fun j => pubRoot ⟨2 * j.val + 1, by omega⟩)]
      have hidx : (⟨2 * (loc.val % 4) + 1, by omega⟩ : Fin 8) = ⟨1 + 2 * i2, by omega⟩ := by ext; dsimp [i2]; omega
      rw [hidx]
      have hhi_eq : (⟨9 + 2 * i2, by omega⟩ : Fin 16) = ⟨(1 + 2 * i2) + 8, by omega⟩ := by ext; dsimp only; omega
      have hcEq : c = ⟨21, by decide⟩ := Fin.ext hc21
      have hout_rt : outO = pubRoot ⟨1 + 2 * i2, by omega⟩ := by
        dsimp only [outO, loO, hiO]; rw [hhi_eq, hout_eq_comp ⟨1 + 2 * i2, by omega⟩]
        dsimp only [blk, flags]; rw [hcEq]
        exact congrFun ((compMsgBlock_21 sk noteRand dirs sibs).trans hRtEq) ⟨1 + 2 * i2, by omega⟩
      rw [hout_rt, sub_self, mul_zero]
    · have hC210 : rc.isC21 = 0 := by dsimp [rc]; rw [hC21]; simp only [cF, decide_eq_false hc21, ofBool, Bool.false_eq_true, ite_false]
      rw [hC210, zero_mul, zero_mul]

private theorem buildM2V2Trace_air_zero_60_63 {pubRoot pubNf sk noteRand : Fin 8 → Nat}
    {dirs : Fin 20 → Bool} {sibs : Fin 20 → Fin 8 → Nat}
    (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (hF : ¬ loc.val < 60) :
    ∀ eqv ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
              (buildM2V2ActiveRow sk noteRand dirs sibs c loc) pubRoot pubNf, eqv = 0 := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, _, hC0, _, _, _, _, _⟩ := hcomp
  obtain ⟨_, _, _, _, hIsG, hIsIv, _, hFin, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hIsG]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
  have hIsIv0 : rc.isIv = 0 := by dsimp [rc]; rw [hIsIv]; simp only [decide_eq_false (by omega : ¬ loc.val < 4), ofBool, Bool.false_eq_true, ite_false]
  have hFin0 : rc.isFin = 0 := by dsimp [rc]; rw [hFin]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
  generalize hcolDef : buildM2V2ActiveRow sk noteRand dirs sibs c loc = col
  change ∀ eqv ∈ m2V2AirConstraints rc col pubRoot pubNf, eqv = 0
  intro eqv hmem
  simp only [m2V2AirConstraints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hIsG0, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul]
  · rw [hIsG0, hFin0, add_zero, mul_zero, zero_mul, zero_mul]
  · rw [hIsG0, mul_zero, zero_mul]
  · rw [hIsIv0, mul_zero, zero_mul]
  · rw [hIsIv0, mul_zero, zero_mul]
  · rw [hIsIv0, mul_zero, zero_mul]
  · rw [hIsIv0, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · by_cases hc0 : c.val = 0
    · rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]; simp only [sub_self, mul_zero]
    · have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hC0]; simp only [cF, decide_eq_false hc0, ofBool, Bool.false_eq_true, ite_false]
      rw [hC00, zero_mul, zero_mul]
  · by_cases hc0 : c.val = 0
    · rw [← hcolDef]; dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]; simp only [sub_self, mul_zero]
    · have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hC0]; simp only [cF, decide_eq_false hc0, ofBool, Bool.false_eq_true, ite_false]
      rw [hC00, zero_mul, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]
  · rw [hFin0, mul_zero, zero_mul]

private theorem buildM2V2Trace_air_zero_table (pubRoot pubNf : Fin 8 → Nat)
    (col : Fin 64 → Fp) (cF : Fin 32) (loc : Fin 64) (hc : ¬ cF.val < 22) :
    ∀ eqv ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits (mkRow cF loc))) col pubRoot pubNf, eqv = 0 := by
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  dsimp only at hcomp
  obtain ⟨_, _, hAct, hC0, hC1, hC21, _, hFM, _⟩ := hcomp
  have hAct0 : rc.isAct = 0 := by dsimp [rc]; rw [hAct]; simp only [decide_eq_false hc, ofBool, Bool.false_eq_true, ite_false]
  have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hC0]; simp only [decide_eq_false (by omega : ¬ cF.val = 0), ofBool, Bool.false_eq_true, ite_false]
  have hC10 : rc.isC1 = 0 := by dsimp [rc]; rw [hC1]; simp only [decide_eq_false (by omega : ¬ cF.val = 1), ofBool, Bool.false_eq_true, ite_false]
  have hC210 : rc.isC21 = 0 := by dsimp [rc]; rw [hC21]; simp only [decide_eq_false (by omega : ¬ cF.val = 21), ofBool, Bool.false_eq_true, ite_false]
  have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hFM]; simp only [decide_eq_false (by omega : ¬ (cF.val = 0 ∨ (2 ≤ cF.val ∧ cF.val ≤ 20))), ofBool, Bool.false_eq_true, ite_false]
  change ∀ eqv ∈ m2V2AirConstraints rc col pubRoot pubNf, eqv = 0
  intro eqv hmem
  simp only [m2V2AirConstraints, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hAct0, hC00, hC10, hC210, hFM0, zero_mul, mul_zero, add_zero, sub_zero]

/-- All 29 AIR constraints vanish on all 2,048 rows of `buildM2V2Trace` for any valid `M2Relation` witness! -/
private theorem buildM2V2Trace_air_zero {pubRoot pubNf sk noteRand : Fin 8 → Nat}
    {dirs : Fin 20 → Bool} {sibs : Fin 20 → Fin 8 → Nat}
    (hrel : M2Relation pubRoot pubNf sk noteRand dirs sibs) :
    ∀ (row : Fin 2048),
      ∀ c ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits row))
              (buildM2V2Trace sk noteRand dirs sibs row) pubRoot pubNf, c = 0 := by
  intro row
  have hrowEq : row = mkRow (rowComp row) (rowLocal row) := (mkRow_eta row).symm
  let cF := rowComp row
  let loc := rowLocal row
  rw [hrowEq]
  change ∀ eqv ∈ m2V2AirConstraints (evalRowCoordsV2 (rowBits (mkRow cF loc)))
            (buildM2V2Trace sk noteRand dirs sibs (mkRow cF loc)) pubRoot pubNf, eqv = 0
  by_cases hc : cF.val < 22
  · let c : Fin 22 := ⟨cF.val, hc⟩
    have hcF_eq : cF = ⟨c.val, by omega⟩ := rfl
    rw [hcF_eq, buildM2V2Trace_active_eq]
    by_cases hG : loc.val < 56
    · exact buildM2V2Trace_air_zero_G hrel.1 hrel.2.1 hrel.2.2.1 c loc hG
    · by_cases hF : loc.val < 60
      · exact buildM2V2Trace_air_zero_fin hrel c loc hG hF
      · exact buildM2V2Trace_air_zero_60_63 c loc hG hF
  · exact buildM2V2Trace_air_zero_table pubRoot pubNf _ cF loc hc

/-! ### LogUp Multiset Balance for `buildM2V2Trace` -/

private theorem sumRange_add (m n : Nat) (f : Nat → Fp) :
    sumRange (m + n) f = sumRange m f + sumRange n (fun k => f (m + k)) := by
  induction n with
  | zero => rw [Nat.add_zero]; show sumRange m f = sumRange m f + 0; rw [add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, sumRange_succ, sumRange_succ, ih, add_assoc]

private theorem sumRange_mul (m n : Nat) (f : Nat → Fp) :
    sumRange (m * n) f = sumRange m (fun a => sumRange n (fun b => f (a * n + b))) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [Nat.succ_mul, sumRange_add, sumRange_succ, ih]

private theorem sumRange_single (n j : Nat) (hj : j < n) (f : Nat → Fp)
    (h : ∀ k < n, k ≠ j → f k = 0) :
    sumRange n f = f j := by
  have hc : sumRange n f = sumRange n (fun k => (if k = j then (1 : Fp) else 0) * f k) :=
    sumRange_congr fun k hk => by
      by_cases hkj : k = j
      · rw [ite_eq_left hkj, one_mul]
      · rw [ite_eq_right hkj, zero_mul, h k hk hkj]
  rw [hc]
  exact sumRange_indicator n j hj f

private theorem sumRange_neg (n : Nat) (f : Nat → Fp) :
    sumRange n (fun k => -(f k)) = -(sumRange n f) := by
  induction n with
  | zero =>
    show (0 : Fp) = -(0 : Fp)
    have h := add_neg_cancel (0 : Fp); rw [zero_add] at h; exact h.symm
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih]
    have hadd : (sumRange n f + f n) + (-(sumRange n f) + -(f n)) = 0 := by
      rw [add_assoc, ← add_assoc (f n), add_comm (f n) (-(sumRange n f)),
          add_assoc (-(sumRange n f)), add_neg_cancel, add_zero, add_neg_cancel]
    have h := congrArg (fun x => x + -(sumRange n f + f n)) hadd
    rw [zero_add, add_comm (sumRange n f + f n), add_assoc, add_neg_cancel, add_zero] at h
    exact h

private theorem splitB_rotr12_eq_splitA {z : Nat} (hz : z < 2 ^ 32) :
    splitB (rotr32 12 z) ⟨0, by decide⟩ = splitA z ⟨2, by decide⟩ ∧
    splitB (rotr32 12 z) ⟨1, by decide⟩ = splitA z ⟨3, by decide⟩ ∧
    splitB (rotr32 12 z) ⟨2, by decide⟩ = splitA z ⟨4, by decide⟩ ∧
    splitB (rotr32 12 z) ⟨3, by decide⟩ = splitA z ⟨0, by decide⟩ ∧
    splitB (rotr32 12 z) ⟨4, by decide⟩ = splitA z ⟨1, by decide⟩ := by
  have h1 := reconB_splitB (rotr32_lt (by decide : 12 ≤ 32) z)
  have h2 := splitA_rotr12 hz
  have heq : reconB (Fp.ofNat (splitB (rotr32 12 z) ⟨0, by decide⟩))
                    (Fp.ofNat (splitB (rotr32 12 z) ⟨1, by decide⟩))
                    (Fp.ofNat (splitB (rotr32 12 z) ⟨2, by decide⟩))
                    (Fp.ofNat (splitB (rotr32 12 z) ⟨3, by decide⟩))
                    (Fp.ofNat (splitB (rotr32 12 z) ⟨4, by decide⟩)) =
             reconB (Fp.ofNat (splitA z ⟨2, by decide⟩))
                    (Fp.ofNat (splitA z ⟨3, by decide⟩))
                    (Fp.ofNat (splitA z ⟨4, by decide⟩))
                    (Fp.ofNat (splitA z ⟨0, by decide⟩))
                    (Fp.ofNat (splitA z ⟨1, by decide⟩)) := h1.trans h2.symm
  have hP : 2 ^ 32 < P := by decide
  have hb := splitB_lt (rotr32 12 z)
  have ha := splitA_lt z
  have hv1 := reconB_val
    (show (Fp.ofNat (splitB (rotr32 12 z) ⟨0, by decide⟩)).val < 128 by rw [ofNat_eq_of_lt (by omega)]; exact hb.1)
    (show (Fp.ofNat (splitB (rotr32 12 z) ⟨1, by decide⟩)).val < 128 by rw [ofNat_eq_of_lt (by omega)]; exact hb.2.1)
    (show (Fp.ofNat (splitB (rotr32 12 z) ⟨2, by decide⟩)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; exact hb.2.2.1)
    (show (Fp.ofNat (splitB (rotr32 12 z) ⟨3, by decide⟩)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; exact hb.2.2.2.1)
    (show (Fp.ofNat (splitB (rotr32 12 z) ⟨4, by decide⟩)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; exact hb.2.2.2.2)
  have hv2 := reconB_val
    (show (Fp.ofNat (splitA z ⟨2, by decide⟩)).val < 128 by rw [ofNat_eq_of_lt (by omega)]; exact ha.2.2.1)
    (show (Fp.ofNat (splitA z ⟨3, by decide⟩)).val < 128 by rw [ofNat_eq_of_lt (by omega)]; exact ha.2.2.2.1)
    (show (Fp.ofNat (splitA z ⟨4, by decide⟩)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; exact ha.2.2.2.2)
    (show (Fp.ofNat (splitA z ⟨0, by decide⟩)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; exact ha.1)
    (show (Fp.ofNat (splitA z ⟨1, by decide⟩)).val < 64 by rw [ofNat_eq_of_lt (by omega)]; exact ha.2.1)
  have hval := congrArg Fp.val heq
  rw [hv1.1, hv2.1,
      ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega),
      ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega),
      ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega),
      ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hval
  omega

/-- Injectivity of `tableSlotTuple` across all `10 × 64 × 32 = 20,480` table supply slots (`c ∈ 22..31`). -/
private theorem tableSlotTuple_inj {c1 c2 : Fin 32} {loc1 loc2 : Fin 64} {s1 s2 : Fin 32}
    (hc1 : 22 ≤ c1.val) (hc2 : 22 ≤ c2.val)
    (heq : tableSlotTuple c1 loc1 s1 = tableSlotTuple c2 loc2 s2) :
    c1 = c2 ∧ loc1 = loc2 ∧ s1 = s2 := by
  have hP : 128 < P := by decide
  unfold tableSlotTuple at heq
  by_cases h1 : c1.val = 22 ∨ c1.val = 23
  · rw [ite_eq_left h1] at heq
    by_cases h2 : c2.val = 22 ∨ c2.val = 23
    · rw [ite_eq_left h2] at heq
      have ht1 := congrArg (fun t : LogUpTuple => t.2.1.val) heq
      have ht2 := congrArg (fun t : LogUpTuple => t.2.2.1.val) heq
      dsimp only [enc4T] at ht1 ht2
      rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at ht1 ht2
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
    · rw [ite_eq_right h2] at heq
      have htag := congrArg (fun t : LogUpTuple => t.1) heq
      dsimp only [enc4T] at htag; exact absurd htag (by decide)
  · rw [ite_eq_right h1] at heq
    by_cases h2 : c2.val = 22 ∨ c2.val = 23
    · rw [ite_eq_left h2] at heq
      have htag := congrArg (fun t : LogUpTuple => t.1) heq
      dsimp only [enc4T] at htag; exact absurd htag (by decide)
    · rw [ite_eq_right h2] at heq
      have ht1 := congrArg (fun t : LogUpTuple => t.2.1.val) heq
      have ht2 := congrArg (fun t : LogUpTuple => t.2.2.1.val) heq
      dsimp only [enc4T] at ht1 ht2
      rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at ht1 ht2
      exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Table-supply total multiplicity on `buildM2V2Trace` for `tup`. -/
private def tableSlotMultSum (actRow : Fin 22 → Fin 64 → Fin 64 → Fp) (tup : LogUpTuple) : Fp :=
  sumRange 640 (fun off =>
    if hoff : off < 640 then
      let c : Fin 32 := ⟨22 + off / 64, by omega⟩
      let loc : Fin 64 := ⟨off % 64, Nat.mod_lt _ (by decide)⟩
      sumRange 32 (fun s =>
        if hs : s < 32 then
          let t := tableSlotTuple c loc ⟨s, hs⟩
          if t = tup then -(activeSlotMultSum actRow t) else 0
        else 0)
    else 0)

private theorem add_congr {a b c d : Fp} (h1 : a = c) (h2 : b = d) : a + b = c + d := by
  rw [h1, h2]

/-- Split `slotMultiplicitySum` of `buildM2V2Trace` into `activeSlotMultSum + tableSlotMultSum`. -/
private theorem slotMultiplicitySum_buildM2V2_split (sk noteRand : Fin 8 → Nat)
    (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) (tup : LogUpTuple) :
    let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
    slotMultiplicitySum (buildM2V2Trace sk noteRand dirs sibs) tup =
      activeSlotMultSum actRow tup + tableSlotMultSum actRow tup := by
  intro actRow
  unfold slotMultiplicitySum activeSlotMultSum tableSlotMultSum
  have h2048 : ∀ f, sumRange 2048 f = sumRange 1408 f + sumRange 640 (fun k => f (1408 + k)) :=
    fun f => sumRange_add 1408 640 f
  rw [h2048]
  apply add_congr
  · refine sumRange_congr fun r hr => ?_
    rw [dite_eq_left (by omega : r < 2048), dite_eq_left hr]
    refine sumRange_congr fun s hs => ?_
    rw [dite_eq_left hs, dite_eq_left hs]
    have hrow : (⟨r, by omega⟩ : Fin 2048) = mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp [mkRow]; omega
    rw [hrow, m2V2Slot_mkRow, ite_eq_left (by dsimp only; omega : (⟨r / 64, by omega⟩ : Fin 32).val < 22)]
    have htr : buildM2V2Trace sk noteRand dirs sibs (mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩) =
        actRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ :=
      buildM2V2Trace_active_eq sk noteRand dirs sibs ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩
    rw [htr, ← hrow]
  · refine sumRange_congr fun off hoff => ?_
    rw [dite_eq_left (by omega : 1408 + off < 2048), dite_eq_left hoff]
    refine sumRange_congr fun s hs => ?_
    rw [dite_eq_left hs, dite_eq_left hs]
    let c : Fin 32 := ⟨22 + off / 64, by omega⟩
    let loc : Fin 64 := ⟨off % 64, Nat.mod_lt _ (by decide)⟩
    have hrow : (⟨1408 + off, by omega⟩ : Fin 2048) = mkRow c loc := by
      ext; dsimp [mkRow, c, loc]; omega
    rw [hrow, m2V2Slot_mkRow, ite_eq_right (by dsimp [c]; omega : ¬ c.val < 22)]
    have htr : buildM2V2Trace sk noteRand dirs sibs (mkRow c loc) ⟨s, by omega⟩ =
        activeSlotMultSum actRow (tableSlotTuple c loc ⟨s, hs⟩) := by
      unfold buildM2V2Trace; dsimp only
      rw [mkRow_comp, mkRow_local, dite_eq_right (by dsimp [c]; omega), dite_eq_left hs]
    rw [htr]

/-- When `tup` is hit by a table supply slot `(c0, loc0, s0)` (`22 ≤ c0`), `tableSlotMultSum` equals `-activeSlotMultSum`! -/
private theorem tableSlotMultSum_of_hit (actRow : Fin 22 → Fin 64 → Fin 64 → Fp)
    {tup : LogUpTuple} {c0 : Fin 32} {loc0 : Fin 64} {s0 : Fin 32}
    (hc0 : 22 ≤ c0.val) (hhit : tableSlotTuple c0 loc0 s0 = tup) :
    tableSlotMultSum actRow tup = -(activeSlotMultSum actRow tup) := by
  unfold tableSlotMultSum
  let off0 : Nat := (c0.val - 22) * 64 + loc0.val
  have hoff0 : off0 < 640 := by dsimp [off0]; omega
  rw [sumRange_single 640 off0 hoff0]
  · rw [dite_eq_left hoff0]
    have hcEq : (⟨22 + off0 / 64, by omega⟩ : Fin 32) = c0 := by ext; dsimp [off0]; omega
    have hlEq : (⟨off0 % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = loc0 := by ext; dsimp [off0]; omega
    rw [sumRange_single 32 s0.val s0.isLt]
    · rw [dite_eq_left s0.isLt, hcEq, hlEq, hhit, ite_eq_left rfl]
    · intro s hs hne
      rw [dite_eq_left hs, hcEq, hlEq]; dsimp only
      split
      · next h =>
        have hinj := tableSlotTuple_inj hc0 hc0 (h.trans hhit.symm)
        exact absurd (congrArg Fin.val hinj.2.2) hne
      · rfl
  · intro off hoff hne
    rw [dite_eq_left hoff]
    refine sumRange_zero_all fun s hs => ?_
    rw [dite_eq_left hs]; dsimp only
    split
    · next h =>
      have hinj := tableSlotTuple_inj (by dsimp only; omega) hc0 (h.trans hhit.symm)
      have hcV := congrArg Fin.val hinj.1
      have hlV := congrArg Fin.val hinj.2.1
      dsimp only at hcV hlV
      exact absurd (by dsimp [off0]; omega) hne
    · rfl

/-- When NO table slot hits `tup`, `tableSlotMultSum` is `0`. -/
private theorem tableSlotMultSum_of_miss (actRow : Fin 22 → Fin 64 → Fin 64 → Fp)
    {tup : LogUpTuple}
    (hmiss : ∀ (c : Fin 32) (loc : Fin 64) (s : Fin 32), 22 ≤ c.val → tableSlotTuple c loc s ≠ tup) :
    tableSlotMultSum actRow tup = 0 := by
  unfold tableSlotMultSum
  refine sumRange_zero_all fun off hoff => ?_
  rw [dite_eq_left hoff]
  refine sumRange_zero_all fun s hs => ?_
  rw [dite_eq_left hs, ite_eq_right (hmiss ⟨22 + off / 64, by omega⟩ ⟨off % 64, Nat.mod_lt _ (by decide)⟩ ⟨s, hs⟩ (by dsimp only; omega))]

/-- Surjectivity of `tableSlotTuple` on all valid 6-bit XOR triples. -/
private theorem tableSlotTuple_surj_xor6 {a b : Nat} (ha : a < 64) (hb : b < 64) :
    ∃ (c : Fin 32) (loc : Fin 64) (s : Fin 32), 22 ≤ c.val ∧
      tableSlotTuple c loc s = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
  let rowIdx := 2 * a + b / 32
  refine ⟨⟨22 + rowIdx / 64, by dsimp [rowIdx]; omega⟩, ⟨rowIdx % 64, Nat.mod_lt _ (by decide)⟩,
          ⟨b % 32, Nat.mod_lt _ (by decide)⟩, by dsimp only; omega, ?_⟩
  unfold tableSlotTuple
  have h6 : 22 + rowIdx / 64 = 22 ∨ 22 + rowIdx / 64 = 23 := by dsimp [rowIdx]; omega
  rw [ite_eq_left h6]
  have haEq : ((22 + rowIdx / 64 - 22) * 64 + rowIdx % 64) / 2 = a := by dsimp [rowIdx]; omega
  have hbEq : b % 32 + 32 * (((22 + rowIdx / 64 - 22) * 64 + rowIdx % 64) % 2) = b := by dsimp [rowIdx]; omega
  dsimp only; rw [haEq, hbEq]

/-- Surjectivity of `tableSlotTuple` on all valid 7-bit XOR triples. -/
private theorem tableSlotTuple_surj_xor7 {a b : Nat} (ha : a < 128) (hb : b < 128) :
    ∃ (c : Fin 32) (loc : Fin 64) (s : Fin 32), 22 ≤ c.val ∧
      tableSlotTuple c loc s = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
  let rowIdx := 4 * a + b / 32
  refine ⟨⟨24 + rowIdx / 64, by dsimp [rowIdx]; omega⟩, ⟨rowIdx % 64, Nat.mod_lt _ (by decide)⟩,
          ⟨b % 32, Nat.mod_lt _ (by decide)⟩, by dsimp only; omega, ?_⟩
  unfold tableSlotTuple
  have h6 : ¬ (24 + rowIdx / 64 = 22 ∨ 24 + rowIdx / 64 = 23) := by dsimp [rowIdx]; omega
  rw [ite_eq_right h6]
  have haEq : ((24 + rowIdx / 64 - 24) * 64 + rowIdx % 64) / 4 = a := by dsimp [rowIdx]; omega
  have hbEq : b % 32 + 32 * (((24 + rowIdx / 64 - 24) * 64 + rowIdx % 64) % 4) = b := by dsimp [rowIdx]; omega
  dsimp only; rw [haEq, hbEq]

/-- Helper for `activeSlot_xor_and_tag_valid` on G-rows (`loc < 56`). -/
private theorem activeSlot_xor_and_tag_valid_G {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : loc.val < 56) (s : Fin 32) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 →
      (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG) := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hloc
  obtain ⟨_, _, _, hR7, hIsG, _, _, _, _, h60, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  let blk := compMsgBlock sk noteRand dirs sibs c
  let flags := compFlags c.val
  have hx6_ne7 : TAG_XOR6 ≠ TAG_XOR7 := by decide
  have hx6_neS : TAG_XOR6 ≠ TAG_STATE := by decide
  have hx6_neM : TAG_XOR6 ≠ TAG_MSG := by decide
  have hx7_neS : TAG_XOR7 ≠ TAG_STATE := by decide
  have hx7_neM : TAG_XOR7 ≠ TAG_MSG := by decide
  have hIsG1 : rc.isG = 1 := by dsimp [rc]; rw [hIsG]; simp only [decide_eq_true hG, ofBool, ite_true]
  have hR70 : rc.r7 = 0 := by dsimp [rc]; rw [hR7]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [h60]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  let ep := loc.val / 4
  let r : Fin 7 := ⟨loc.val / 8, by omega⟩
  let g : Fin 8 := ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩
  let st := blake3EpochState blk flags ep
  let aIn := st (G_INDICES g ⟨0, by decide⟩)
  let bIn := st (G_INDICES g ⟨1, by decide⟩)
  let cIn := st (G_INDICES g ⟨2, by decide⟩)
  let dIn := st (G_INDICES g ⟨3, by decide⟩)
  let mx := blk (MSG_SCHED r g ⟨0, by decide⟩)
  let my := blk (MSG_SCHED r g ⟨1, by decide⟩)
  let a1 := add32 (add32 aIn bIn) mx
  let z0 := xor32 dIn a1
  let d1 := rotr32 16 z0
  let c1 := add32 cIn d1
  let z1 := xor32 bIn c1
  let b1 := rotr32 12 z1
  let a2 := add32 (add32 a1 b1) my
  let z2 := xor32 d1 a2
  let d2 := rotr32 8 z2
  let c2 := add32 c1 d2
  let z3 := xor32 b1 c2
  have hdInLt : dIn < 2 ^ 32 := blake3EpochState_lt blk flags ep _
  have hbInLt : bIn < 2 ^ 32 := blake3EpochState_lt blk flags ep _
  have ha1Lt : a1 < 2 ^ 32 := add32_lt _ _
  have hd1Lt : d1 < 2 ^ 32 := rotr32_lt (by decide) _
  have hc1Lt : c1 < 2 ^ 32 := add32_lt _ _
  have hz1Lt : z1 < 2 ^ 32 := xor32_lt _ _
  have hb1Lt : b1 < 2 ^ 32 := rotr32_lt (by decide) _
  have ha2Lt : a2 < 2 ^ 32 := add32_lt _ _
  have hc2Lt : c2 < 2 ^ 32 := add32_lt _ _
  have hsb1 := splitB_rotr12_eq_splitA hz1Lt
  have hlo4_xor : ∀ k : Fin 16, Nat.xor k.val 48 = k.val + 48 := by decide
  have hslot6A : ∀ (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5),
      splitA x i < 64 → splitA y i < 64 →
      ∃ a b, a < 64 ∧ b < 64 ∧
        enc4T TAG_XOR6 (Fp.ofNat (splitA x i)) (Fp.ofNat (splitA y i)) (Fp.ofNat (splitA (xor32 x y) i)) =
          enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
    intro x y hx hy i hxi hyi
    exact ⟨splitA x i, splitA y i, hxi, hyi, by rw [splitA_xor x y hx hy i]⟩
  have hslot7A : ∀ (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5),
      splitA x i < 128 → splitA y i < 128 →
      ∃ a b, a < 128 ∧ b < 128 ∧
        enc4T TAG_XOR7 (Fp.ofNat (splitA x i)) (Fp.ofNat (splitA y i)) (Fp.ofNat (splitA (xor32 x y) i)) =
          enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
    intro x y hx hy i hxi hyi
    exact ⟨splitA x i, splitA y i, hxi, hyi, by rw [splitA_xor x y hx hy i]⟩
  have hslot6B : ∀ (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5),
      splitB x i < 64 → splitB y i < 64 →
      ∃ a b, a < 64 ∧ b < 64 ∧
        enc4T TAG_XOR6 (Fp.ofNat (splitB x i)) (Fp.ofNat (splitB y i)) (Fp.ofNat (splitB (xor32 x y) i)) =
          enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
    intro x y hx hy i hxi hyi
    exact ⟨splitB x i, splitB y i, hxi, hyi, by rw [splitB_xor x y hx hy i]⟩
  have hslot7B : ∀ (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5),
      splitB x i < 128 → splitB y i < 128 →
      ∃ a b, a < 128 ∧ b < 128 ∧
        enc4T TAG_XOR7 (Fp.ofNat (splitB x i)) (Fp.ofNat (splitB y i)) (Fp.ofNat (splitB (xor32 x y) i)) =
          enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
    intro x y hx hy i hxi hyi
    exact ⟨splitB x i, splitB y i, hxi, hyi, by rw [splitB_xor x y hx hy i]⟩
  intro _ _
  change (let p := m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s;
    (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
    (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
    (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG))
  dsimp only
  simp only [m2V2ActiveSlot]
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot7A dIn a1 hdInLt ha1Lt ⟨2, by decide⟩ (splitA_lt _).2.2.1 (splitA_lt _).2.2.1
  | 1 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6A dIn a1 hdInLt ha1Lt ⟨0, by decide⟩ (splitA_lt _).1 (splitA_lt _).1
  | 2 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6A dIn a1 hdInLt ha1Lt ⟨1, by decide⟩ (splitA_lt _).2.1 (splitA_lt _).2.1
  | 3 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6A dIn a1 hdInLt ha1Lt ⟨4, by decide⟩ (splitA_lt _).2.2.2.2 (splitA_lt _).2.2.2.2
  | 4 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot7A dIn a1 hdInLt ha1Lt ⟨3, by decide⟩ (splitA_lt _).2.2.2.1 (splitA_lt _).2.2.2.1
  | 5 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6A bIn c1 hbInLt hc1Lt ⟨0, by decide⟩ (splitA_lt _).1 (splitA_lt _).1
  | 6 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6A bIn c1 hbInLt hc1Lt ⟨1, by decide⟩ (splitA_lt _).2.1 (splitA_lt _).2.1
  | 7 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6A bIn c1 hbInLt hc1Lt ⟨4, by decide⟩ (splitA_lt _).2.2.2.2 (splitA_lt _).2.2.2.2
  | 8 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot7A bIn c1 hbInLt hc1Lt ⟨2, by decide⟩ (splitA_lt _).2.2.1 (splitA_lt _).2.2.1
  | 9 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    show ∃ a b, a < 64 ∧ b < 64 ∧
      enc4T TAG_XOR6 (Fp.ofNat (splitA z1 ⟨0, by decide⟩)) (Fp.ofNat (splitB c2 ⟨3, by decide⟩)) (Fp.ofNat (splitB (xor32 b1 c2) ⟨3, by decide⟩)) =
      enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
    rw [← hsb1.2.2.2.1]
    exact hslot6B b1 c2 hb1Lt hc2Lt ⟨3, by decide⟩ (splitB_lt _).2.2.2.1 (splitB_lt _).2.2.2.1
  | 10 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    show ∃ a b, a < 64 ∧ b < 64 ∧
      enc4T TAG_XOR6 (Fp.ofNat (splitA z1 ⟨1, by decide⟩)) (Fp.ofNat (splitB c2 ⟨4, by decide⟩)) (Fp.ofNat (splitB (xor32 b1 c2) ⟨4, by decide⟩)) =
      enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
    rw [← hsb1.2.2.2.2]
    exact hslot6B b1 c2 hb1Lt hc2Lt ⟨4, by decide⟩ (splitB_lt _).2.2.2.2 (splitB_lt _).2.2.2.2
  | 11 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    let l2 := splitA z0 ⟨2, by decide⟩
    have hl2 : l2 < 128 := (splitA_lt z0).2.2.1
    have hhi3 : Fp.ofNat ((l2 / 16) % 2) + Fp.ofNat ((l2 / 32) % 2) * Fp.ofNat 2 +
                Fp.ofNat ((l2 / 64) % 2) * Fp.ofNat 4 = Fp.ofNat (l2 / 16) := by
      rw [← ofNat_mul, ← ofNat_add, ← ofNat_mul, ← ofNat_add]; congr 1; omega
    have hlo4 : Fp.ofNat l2 - Fp.ofNat (l2 / 16) * Fp.ofNat 16 = Fp.ofNat (l2 % 16) := by
      have hsp : Fp.ofNat l2 = Fp.ofNat (l2 % 16) + Fp.ofNat (l2 / 16) * Fp.ofNat 16 := by
        rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
      rw [hsp, add_sub_cancel]
    refine ⟨l2 % 16, 48, by omega, by decide, ?_⟩
    show enc4T TAG_XOR6
        (Fp.ofNat l2 - (Fp.ofNat ((l2 / 16) % 2) + Fp.ofNat ((l2 / 32) % 2) * Fp.ofNat 2 + Fp.ofNat ((l2 / 64) % 2) * Fp.ofNat 4) * Fp.ofNat 16)
        (Fp.ofNat 48)
        (Fp.ofNat l2 - (Fp.ofNat ((l2 / 16) % 2) + Fp.ofNat ((l2 / 32) % 2) * Fp.ofNat 2 + Fp.ofNat ((l2 / 64) % 2) * Fp.ofNat 4) * Fp.ofNat 16 + Fp.ofNat 48) =
      enc4T TAG_XOR6 (Fp.ofNat (l2 % 16)) (Fp.ofNat 48) (Fp.ofNat (Nat.xor (l2 % 16) 48))
    rw [hhi3, hlo4, ← ofNat_add, hlo4_xor ⟨l2 % 16, by omega⟩]
  | 12 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot7A bIn c1 hbInLt hc1Lt ⟨3, by decide⟩ (splitA_lt _).2.2.2.1 (splitA_lt _).2.2.2.1
  | 13 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    let l1 := splitB z2 ⟨1, by decide⟩
    have hl1 : l1 < 128 := (splitB_lt z2).2.1
    have hxz : Nat.xor (l1 / 2) 0 = l1 / 2 := Nat.xor_zero (l1 / 2)
    exact ⟨l1 / 2, 0, by omega, by decide, by rw [hxz]; rfl⟩
  | 14 =>
    rw [hR70, hIsG1, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    simp only [zero_mul, one_mul, add_zero]
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6B d1 a2 hd1Lt ha2Lt ⟨2, by decide⟩ (splitB_lt _).2.2.1 (splitB_lt _).2.2.1
  | 15 =>
    rw [hR70, hIsG1, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    simp only [zero_mul, one_mul, add_zero]
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6B d1 a2 hd1Lt ha2Lt ⟨3, by decide⟩ (splitB_lt _).2.2.2.1 (splitB_lt _).2.2.2.1
  | 16 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot7B d1 a2 hd1Lt ha2Lt ⟨0, by decide⟩ (splitB_lt _).1 (splitB_lt _).1
  | 17 =>
    rw [hR70, hIsG1, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    simp only [zero_mul, one_mul, add_zero]
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot6B d1 a2 hd1Lt ha2Lt ⟨4, by decide⟩ (splitB_lt _).2.2.2.2 (splitB_lt _).2.2.2.2
  | 18 =>
    rw [hR70, hIsG1, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    simp only [zero_mul, one_mul, add_zero]
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    show ∃ a b, a < 64 ∧ b < 64 ∧
      enc4T TAG_XOR6 (Fp.ofNat (splitA z1 ⟨4, by decide⟩)) (Fp.ofNat (splitB c2 ⟨2, by decide⟩)) (Fp.ofNat (splitB (xor32 b1 c2) ⟨2, by decide⟩)) =
      enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
    rw [← hsb1.2.2.1]
    exact hslot6B b1 c2 hb1Lt hc2Lt ⟨2, by decide⟩ (splitB_lt _).2.2.1 (splitB_lt _).2.2.1
  | 19 => exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 20 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    exact hslot7B d1 a2 hd1Lt ha2Lt ⟨1, by decide⟩ (splitB_lt _).2.1 (splitB_lt _).2.1
  | 21 => exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 22 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 23 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 24 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    show ∃ a b, a < 128 ∧ b < 128 ∧
      enc4T TAG_XOR7 (Fp.ofNat (splitA z1 ⟨2, by decide⟩)) (Fp.ofNat (splitB c2 ⟨0, by decide⟩)) (Fp.ofNat (splitB (xor32 b1 c2) ⟨0, by decide⟩)) =
      enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
    rw [← hsb1.1]
    exact hslot7B b1 c2 hb1Lt hc2Lt ⟨0, by decide⟩ (splitB_lt _).1 (splitB_lt _).1
  | 25 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 26 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 27 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 28 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only
    show ∃ a b, a < 128 ∧ b < 128 ∧
      enc4T TAG_XOR7 (Fp.ofNat (splitA z1 ⟨3, by decide⟩)) (Fp.ofNat (splitB c2 ⟨1, by decide⟩)) (Fp.ofNat (splitB (xor32 b1 c2) ⟨1, by decide⟩)) =
      enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
    rw [← hsb1.2.1]
    exact hslot7B b1 c2 hb1Lt hc2Lt ⟨1, by decide⟩ (splitB_lt _).2.1 (splitB_lt _).2.1
  | 29 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 30 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 31 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | _ + 32 => omega

/-- Helper for `activeSlot_xor_and_tag_valid` on Fin rows (`56 ≤ loc < 60`). -/
private theorem activeSlot_xor_and_tag_valid_fin {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (hF : loc.val < 60) (s : Fin 32) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 →
      (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG) := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hloc
  obtain ⟨_, _, _, hR7, hIsG, _, _, _, _, h60, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  let blk := compMsgBlock sk noteRand dirs sibs c
  let flags := compFlags c.val
  have hx6_ne7 : TAG_XOR6 ≠ TAG_XOR7 := by decide
  have hx6_neS : TAG_XOR6 ≠ TAG_STATE := by decide
  have hx6_neM : TAG_XOR6 ≠ TAG_MSG := by decide
  have hx7_neS : TAG_XOR7 ≠ TAG_STATE := by decide
  have hx7_neM : TAG_XOR7 ≠ TAG_MSG := by decide
  have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hIsG]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
  have hR71 : rc.r7 = 1 := by dsimp [rc]; rw [hR7]; simp only [decide_eq_true (by omega : 56 ≤ loc.val), ofBool, ite_true]
  have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [h60]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  let i2 := loc.val - 56
  let st14 := blake3EpochState blk flags 14
  let loE := st14 ⟨2 * i2, by omega⟩
  let hiE := st14 ⟨8 + 2 * i2, by omega⟩
  let loO := st14 ⟨1 + 2 * i2, by omega⟩
  let hiO := st14 ⟨9 + 2 * i2, by omega⟩
  have hloELt : loE < 2 ^ 32 := blake3EpochState_lt blk flags 14 _
  have hhiELt : hiE < 2 ^ 32 := blake3EpochState_lt blk flags 14 _
  have hloOLt : loO < 2 ^ 32 := blake3EpochState_lt blk flags 14 _
  have hhiOLt : hiO < 2 ^ 32 := blake3EpochState_lt blk flags 14 _
  have hslot6A : ∀ (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5),
      splitA x i < 64 → splitA y i < 64 →
      ∃ a b, a < 64 ∧ b < 64 ∧
        enc4T TAG_XOR6 (Fp.ofNat (splitA x i)) (Fp.ofNat (splitA y i)) (Fp.ofNat (splitA (xor32 x y) i)) =
          enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
    intro x y hx hy i hxi hyi; exact ⟨splitA x i, splitA y i, hxi, hyi, by rw [splitA_xor x y hx hy i]⟩
  have hslot7A : ∀ (x y : Nat) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (i : Fin 5),
      splitA x i < 128 → splitA y i < 128 →
      ∃ a b, a < 128 ∧ b < 128 ∧
        enc4T TAG_XOR7 (Fp.ofNat (splitA x i)) (Fp.ofNat (splitA y i)) (Fp.ofNat (splitA (xor32 x y) i)) =
          enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b)) := by
    intro x y hx hy i hxi hyi; exact ⟨splitA x i, splitA y i, hxi, hyi, by rw [splitA_xor x y hx hy i]⟩
  have htagM : TAG_XOR6 + (1 : Fp) * Fp.ofNat 3 = TAG_MSG := by decide
  intro _ hne
  change (m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s).1 ≠ 0 at hne
  change (let p := m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s;
    (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
    (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
    (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG))
  dsimp only
  unfold m2V2ActiveSlot at hne ⊢; dsimp only at hne ⊢
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot7A loE hiE hloELt hhiELt ⟨2, by decide⟩ (splitA_lt _).2.2.1 (splitA_lt _).2.2.1
  | 1 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot6A loE hiE hloELt hhiELt ⟨0, by decide⟩ (splitA_lt _).1 (splitA_lt _).1
  | 2 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot6A loE hiE hloELt hhiELt ⟨1, by decide⟩ (splitA_lt _).2.1 (splitA_lt _).2.1
  | 3 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot6A loE hiE hloELt hhiELt ⟨4, by decide⟩ (splitA_lt _).2.2.2.2 (splitA_lt _).2.2.2.2
  | 4 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot7A loE hiE hloELt hhiELt ⟨3, by decide⟩ (splitA_lt _).2.2.2.1 (splitA_lt _).2.2.2.1
  | 5 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot6A loO hiO hloOLt hhiOLt ⟨0, by decide⟩ (splitA_lt _).1 (splitA_lt _).1
  | 6 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot6A loO hiO hloOLt hhiOLt ⟨1, by decide⟩ (splitA_lt _).2.1 (splitA_lt _).2.1
  | 7 =>
    dsimp only [enc4T]
    refine ⟨fun _ => ?_, fun h => absurd h hx6_ne7, Or.inl rfl⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot6A loO hiO hloOLt hhiOLt ⟨4, by decide⟩ (splitA_lt _).2.2.2.2 (splitA_lt _).2.2.2.2
  | 8 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot7A loO hiO hloOLt hhiOLt ⟨2, by decide⟩ (splitA_lt _).2.2.1 (splitA_lt _).2.2.1
  | 9 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 10 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 11 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 12 =>
    rw [h600, zero_mul, add_zero]; dsimp only [enc4T]
    refine ⟨fun h => absurd h hx6_ne7.symm, fun _ => ?_, Or.inr (Or.inl rfl)⟩
    dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; dsimp only
    exact hslot7A loO hiO hloOLt hhiOLt ⟨3, by decide⟩ (splitA_lt _).2.2.2.1 (splitA_lt _).2.2.2.1
  | 13 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 14 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 15 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 16 => simp only [hIsG0, h600, mul_zero, zero_mul, add_zero] at hne; exact absurd rfl hne
  | 17 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 18 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 19 => exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 20 => simp only [hIsG0, h600, mul_zero, zero_mul, add_zero] at hne; exact absurd rfl hne
  | 21 => exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 22 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 23 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 24 => simp only [hIsG0, h600, mul_zero, zero_mul, add_zero] at hne; exact absurd rfl hne
  | 25 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 26 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 27 => exact ⟨fun h => absurd h hx6_neS.symm, fun h => absurd h hx7_neS.symm, Or.inr (Or.inr (Or.inl rfl))⟩
  | 28 => simp only [hIsG0, h600, mul_zero, zero_mul, add_zero] at hne; exact absurd rfl hne
  | 29 => simp only [hIsG0, mul_zero] at hne; exact absurd (by decide : -(0 : Fp) = 0) hne
  | 30 => simp only [hIsG0, mul_zero] at hne; exact absurd (by decide : -(0 : Fp) = 0) hne
  | 31 => simp only [hIsG0, mul_zero] at hne; exact absurd (by decide : -(0 : Fp) = 0) hne
  | _ + 32 => omega

/-- Helper for `activeSlot_xor_and_tag_valid` on rows `60..63`. -/
private theorem activeSlot_xor_and_tag_valid_60_63 {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (hF : ¬ loc.val < 60) (s : Fin 32) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 →
      (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG) := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc
  obtain ⟨_, _, _, _, _, _, hC47, _, _⟩ := hcomp
  obtain ⟨_, _, _, hR7, hIsG, _, hStRd, hFin, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc
  have hx6_neM : TAG_XOR6 ≠ TAG_MSG := by decide
  have hx7_neM : TAG_XOR7 ≠ TAG_MSG := by decide
  have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hIsG]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
  have hStRd0 : rc.isStateRd = 0 := by dsimp [rc]; rw [hStRd]; simp only [decide_eq_false (by omega : ¬ (4 ≤ loc.val ∧ loc.val < 56)), ofBool, Bool.false_eq_true, ite_false]
  have hFin0 : rc.isFin = 0 := by dsimp [rc]; rw [hFin]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
  have hR71 : rc.r7 = 1 := by dsimp [rc]; rw [hR7]; simp only [decide_eq_true (by omega : 56 ≤ loc.val), ofBool, ite_true]
  have htagM : TAG_XOR6 + (1 : Fp) * Fp.ofNat 3 = TAG_MSG := by decide
  have hbl0 : ∀ k : Fin 64, rc.isC4_7 * rc.is60_63 * buildM2V2ActiveRow sk noteRand dirs sibs c loc k = 0 := by
    intro k
    by_cases h47 : 4 ≤ c.val ∧ c.val ≤ 7
    · have hne0 : ¬ (c.val = 0) := by omega
      have hcol0 : buildM2V2ActiveRow sk noteRand dirs sibs c loc k = 0 := by
        dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_right hne0]
      rw [hcol0, mul_zero]
    · have h470 : rc.isC4_7 = 0 := by dsimp [rc]; rw [hC47]; simp only [cF, decide_eq_false h47, ofBool, Bool.false_eq_true, ite_false]
      rw [h470, zero_mul, zero_mul]
  have hblM7 : rc.isC4_7 * rc.is60_63 *
      -(buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨55, by decide⟩ +
        buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨56, by decide⟩ +
        buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨57, by decide⟩ +
        buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨58, by decide⟩ +
        buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨59, by decide⟩ +
        buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨60, by decide⟩ +
        buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨61, by decide⟩) = 0 := by
    by_cases h47 : 4 ≤ c.val ∧ c.val ≤ 7
    · have hne0 : ¬ (c.val = 0) := by omega
      have hcol0 : ∀ k : Fin 64, buildM2V2ActiveRow sk noteRand dirs sibs c loc k = 0 := fun k => by
        dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_right hne0]
      simp only [hcol0, add_zero, show -(0 : Fp) = 0 by decide, mul_zero]
    · have h470 : rc.isC4_7 = 0 := by dsimp [rc]; rw [hC47]; simp only [cF, decide_eq_false h47, ofBool, Bool.false_eq_true, ite_false]
      rw [h470, zero_mul, zero_mul]
  intro _ hne
  change (m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s).1 ≠ 0 at hne
  change (let p := m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s;
    (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
    (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
    (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG))
  dsimp only
  unfold m2V2ActiveSlot at hne ⊢; dsimp only at hne ⊢
  rcases s with ⟨sv, hsv⟩
  match sv with
  | 0  => simp only [hIsG0, hFin0, add_zero, mul_zero, hbl0] at hne; exact absurd rfl hne
  | 1  => simp only [hIsG0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 2  => simp only [hIsG0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 3  => simp only [hIsG0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 4  => simp only [hIsG0, hFin0, add_zero, mul_zero, hbl0] at hne; exact absurd rfl hne
  | 5  => simp only [hIsG0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 6  => simp only [hIsG0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 7  => simp only [hIsG0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 8  => simp only [hIsG0, hFin0, add_zero, mul_zero, hbl0] at hne; exact absurd rfl hne
  | 9  => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 10 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 11 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 12 => simp only [hIsG0, hFin0, add_zero, mul_zero, hbl0] at hne; exact absurd rfl hne
  | 13 => simp only [hIsG0, mul_zero] at hne; exact absurd rfl hne
  | 14 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 15 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 16 => simp only [hIsG0, mul_zero, zero_add, hbl0] at hne; exact absurd rfl hne
  | 17 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 18 => rw [hR71, htagM]; dsimp only [enc4T]; exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 19 => exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 20 => simp only [hIsG0, mul_zero, zero_add, hbl0] at hne; exact absurd rfl hne
  | 21 => exact ⟨fun h => absurd h hx6_neM.symm, fun h => absurd h hx7_neM.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  | 22 => simp only [hStRd0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 23 => simp only [hStRd0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 24 => simp only [hIsG0, mul_zero, zero_add, hbl0] at hne; exact absurd rfl hne
  | 25 => simp only [hStRd0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 26 => simp only [hStRd0, hFin0, add_zero, mul_zero] at hne; exact absurd rfl hne
  | 27 =>
    have hFin00 : rc.isFin0 = 0 := by
      dsimp [rc]; rw [(evalRowCoordsV2_local cF loc).2.2.2.2.2.2.2.2.1, decide_eq_false (by omega : ¬ loc.val = 56)]; rfl
    dsimp only at hne
    simp only [hIsG0, hFin0, hFin00, mul_zero, zero_mul, sub_zero, add_zero, show -(0 : Fp) = 0 by decide] at hne
    exact absurd rfl hne
  | 28 => simp only [hIsG0, mul_zero, zero_add, hblM7] at hne; exact absurd rfl hne
  | 29 => simp only [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide] at hne; exact absurd rfl hne
  | 30 => simp only [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide] at hne; exact absurd rfl hne
  | 31 => simp only [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide] at hne; exact absurd rfl hne
  | _ + 32 => omega

/-- Every active slot on `buildM2V2ActiveRow` with nonzero multiplicity emits a valid
    `TAG_XOR6` / `TAG_XOR7` triple whenever its tag is `TAG_XOR6` or `TAG_XOR7`, and NEVER emits
    any tag outside `{TAG_XOR6, TAG_XOR7, TAG_STATE, TAG_MSG}`! -/
private theorem activeSlot_xor_and_tag_valid {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (s : Fin 32) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 →
      (p.2.1 = TAG_XOR6 → ∃ a b, a < 64 ∧ b < 64 ∧ p.2 = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR7 → ∃ a b, a < 128 ∧ b < 128 ∧ p.2 = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))) ∧
      (p.2.1 = TAG_XOR6 ∨ p.2.1 = TAG_XOR7 ∨ p.2.1 = TAG_STATE ∨ p.2.1 = TAG_MSG) := by
  by_cases hG : loc.val < 56
  · exact activeSlot_xor_and_tag_valid_G c loc hG s
  · by_cases hF : loc.val < 60
    · exact activeSlot_xor_and_tag_valid_fin c loc hG hF s
    · exact activeSlot_xor_and_tag_valid_60_63 c loc hG hF s

private theorem sumRange_add_fn (n : Nat) (f g : Nat → Fp) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => show (0 : Fp) = 0 + 0; rw [add_zero]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    rw [add_assoc, ← add_assoc (sumRange n g), add_comm (sumRange n g) (f n), add_assoc (f n), ← add_assoc]

private theorem sumRange_two (n i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (f : Nat → Fp) (h0 : ∀ k < n, k ≠ i → k ≠ j → f k = 0) :
    sumRange n f = f i + f j := by
  have hc : sumRange n f = sumRange n (fun k => (if k = i then f k else 0) + (if k = j then f k else 0)) :=
    sumRange_congr fun k hk => by
      by_cases hki : k = i
      · have hkj : k ≠ j := by omega
        rw [ite_eq_left hki, ite_eq_right hkj, add_zero]
      · by_cases hkj : k = j
        · rw [ite_eq_right hki, ite_eq_left hkj, zero_add]
        · rw [ite_eq_right hki, ite_eq_right hkj, add_zero, h0 k hk hki hkj]
  rw [hc, sumRange_add_fn]
  rw [sumRange_single n i hi _ (fun k _ hne => ite_eq_right hne), ite_eq_left rfl]
  rw [sumRange_single n j hj _ (fun k _ hne => ite_eq_right hne), ite_eq_left rfl]

private theorem sumRange_four (n a b c d : Nat) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (f : Nat → Fp) (h0 : ∀ k < n, k ≠ a → k ≠ b → k ≠ c → k ≠ d → f k = 0) :
    sumRange n f = f a + f b + f c + f d := by
  have hcongr : sumRange n f = sumRange n (fun k =>
      ((if k = a then f k else 0) + (if k = b then f k else 0)) +
      ((if k = c then f k else 0) + (if k = d then f k else 0))) :=
    sumRange_congr fun k hk => by
      by_cases hka : k = a
      · rw [ite_eq_left hka, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero, add_zero]
      · by_cases hkb : k = b
        · rw [ite_eq_right hka, ite_eq_left hkb, ite_eq_right (by omega), ite_eq_right (by omega), zero_add, add_zero, add_zero]
        · by_cases hkc : k = c
          · rw [ite_eq_right hka, ite_eq_right hkb, ite_eq_left hkc, ite_eq_right (by omega), add_zero, zero_add, add_zero]
          · by_cases hkd : k = d
            · rw [ite_eq_right hka, ite_eq_right hkb, ite_eq_right hkc, ite_eq_left hkd, add_zero, zero_add, zero_add]
            · rw [ite_eq_right hka, ite_eq_right hkb, ite_eq_right hkc, ite_eq_right hkd, add_zero, add_zero, h0 k hk hka hkb hkc hkd]
  rw [hcongr, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn]
  rw [sumRange_single n a ha _ (fun k _ hne => ite_eq_right hne)]
  rw [sumRange_single n b hb _ (fun k _ hne => ite_eq_right hne)]
  rw [sumRange_single n c hc _ (fun k _ hne => ite_eq_right hne)]
  rw [sumRange_single n d hd _ (fun k _ hne => ite_eq_right hne)]
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← add_assoc]

/-- Purely combinatorial state-write multiplicity sum over the 4 rows of half-round `ep`. -/
private def stateWriteComb (ep : Fin 14) (idx : Fin 16) : Fp :=
  sumRange 4 (fun j =>
    let g : Fin 8 := ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩
    (if G_INDICES g ⟨0, by decide⟩ = idx then -(1 : Fp) else 0) +
    (if G_INDICES g ⟨1, by decide⟩ = idx then -(1 : Fp) else 0) +
    (if G_INDICES g ⟨2, by decide⟩ = idx then -(1 : Fp) else 0) +
    (if G_INDICES g ⟨3, by decide⟩ = idx then -(1 : Fp) else 0))

private theorem stateWriteComb_eq_neg_one :
    ∀ (ep : Fin 14) (idx : Fin 16), stateWriteComb ep idx = -(1 : Fp) := by
  decide

/-- Purely combinatorial state-read multiplicity sum over the 4 rows reading epoch `ep + 1`. -/
private def stateReadComb (ep : Fin 14) (idx : Fin 16) : Fp :=
  sumRange 4 (fun j =>
    if ep.val < 13 then
      let g : Fin 8 := ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩
      (if G_INDICES g ⟨0, by decide⟩ = idx then (1 : Fp) else 0) +
      (if G_INDICES g ⟨1, by decide⟩ = idx then (1 : Fp) else 0) +
      (if G_INDICES g ⟨2, by decide⟩ = idx then (1 : Fp) else 0) +
      (if G_INDICES g ⟨3, by decide⟩ = idx then (1 : Fp) else 0)
    else
      (if 8 + 2 * j = idx.val then (1 : Fp) else 0) +
      (if 1 + 2 * j = idx.val then (1 : Fp) else 0) +
      (if 9 + 2 * j = idx.val then (1 : Fp) else 0) +
      (if 2 * j = idx.val then (1 : Fp) else 0))

private theorem stateReadComb_eq_one :
    ∀ (ep : Fin 14) (idx : Fin 16), stateReadComb ep idx = 1 := by
  decide

/-- Purely combinatorial message-read multiplicity sum across all 7 rounds (`56` G-rows). -/
private def msgReadComb (w : Fin 16) : Fp :=
  sumRange 56 (fun loc =>
    if h : loc < 56 then
      let r : Fin 7 := ⟨loc / 8, by omega⟩
      let g : Fin 8 := ⟨loc % 8, Nat.mod_lt _ (by decide)⟩
      (if MSG_SCHED r g ⟨0, by decide⟩ = w then (1 : Fp) else 0) +
      (if MSG_SCHED r g ⟨1, by decide⟩ = w then (1 : Fp) else 0)
    else 0)

private theorem msgReadComb_eq_seven : ∀ w : Fin 16, msgReadComb w = Fp.ofNat 7 := by
  decide

/-- Helper: G-row write outputs (`a2, r7Z3, c2, r8Z2`) on `buildM2V2ActiveRow` match
    `blake3EpochState blk (compFlags c) (loc / 4 + 1)` at `G_INDICES (loc % 8) 0..3`! -/
private theorem activeRow_G_outputs {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : loc.val < 56) :
    let col := buildM2V2ActiveRow sk noteRand dirs sibs c loc
    let blk := compMsgBlock sk noteRand dirs sibs c
    let stNext := blake3EpochState blk (compFlags c.val) (loc.val / 4 + 1)
    let g : Fin 8 := ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩
    let a2 := reconB (col ⟨35, by decide⟩) (col ⟨36, by decide⟩) (col ⟨37, by decide⟩)
                     (col ⟨38, by decide⟩) (col ⟨39, by decide⟩)
    let r7Z3 := col ⟨51, by decide⟩ + col ⟨52, by decide⟩ * Fp.ofNat 128 +
                col ⟨53, by decide⟩ * Fp.ofNat 8192 + col ⟨54, by decide⟩ * Fp.ofNat 524288 +
                col ⟨50, by decide⟩ * Fp.ofNat 33554432
    let c2 := reconB (col ⟨45, by decide⟩) (col ⟨46, by decide⟩) (col ⟨47, by decide⟩)
                     (col ⟨48, by decide⟩) (col ⟨49, by decide⟩)
    let r8Z2 := col ⟨63, by decide⟩ + col ⟨42, by decide⟩ * Fp.ofNat 64 +
                col ⟨43, by decide⟩ * Fp.ofNat 4096 + col ⟨44, by decide⟩ * Fp.ofNat 262144 +
                col ⟨40, by decide⟩ * Fp.ofNat 16777216 + col ⟨62, by decide⟩ * Fp.ofNat 2147483648
    a2 = Fp.ofNat (stNext (G_INDICES g ⟨0, by decide⟩)) ∧
    r7Z3 = Fp.ofNat (stNext (G_INDICES g ⟨1, by decide⟩)) ∧
    c2 = Fp.ofNat (stNext (G_INDICES g ⟨2, by decide⟩)) ∧
    r8Z2 = Fp.ofNat (stNext (G_INDICES g ⟨3, by decide⟩)) := by
  intro col blk stNext g a2 r7Z3 c2 r8Z2
  let ep := loc.val / 4
  let r : Fin 7 := ⟨loc.val / 8, by omega⟩
  let isDiag : Bool := (ep % 2 == 1)
  let j : Fin 4 := ⟨loc.val % 4, Nat.mod_lt _ (by decide)⟩
  have hrEq : r = ⟨ep / 2 % 7, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [r, ep]; omega
  have hgEq : g = ⟨(if isDiag = true then 4 else 0) + j.val, by split <;> omega⟩ := by
    ext; dsimp [g, isDiag, ep, j]
    by_cases hodd : (loc.val / 4) % 2 = 1
    · simp [hodd]; omega
    · have hev : (loc.val / 4) % 2 = 0 := by omega
      simp [hev]; omega
  have hlane := blake3HalfRound_lane r isDiag blk (blake3EpochState blk (compFlags c.val) ep) j
  dsimp only at hlane
  rw [← hgEq] at hlane
  have hstep : stNext = blake3HalfRound r isDiag blk (blake3EpochState blk (compFlags c.val) ep) := by
    dsimp only [stNext]; conv => lhs; unfold blake3EpochState
    dsimp only; rw [← hrEq]
  have ha2 : a2 = Fp.ofNat (blake3G (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨0, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨1, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨2, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨3, by decide⟩))
      (blk (MSG_SCHED r g ⟨0, by decide⟩)) (blk (MSG_SCHED r g ⟨1, by decide⟩))).1 := by
    dsimp only [a2, col, buildM2V2ActiveRow, blake3G]; rw [dite_eq_left hG]; exact reconB_splitB (add32_lt _ _)
  have hb2 : r7Z3 = Fp.ofNat (blake3G (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨0, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨1, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨2, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨3, by decide⟩))
      (blk (MSG_SCHED r g ⟨0, by decide⟩)) (blk (MSG_SCHED r g ⟨1, by decide⟩))).2.1 := by
    dsimp only [r7Z3, col, buildM2V2ActiveRow, blake3G]; rw [dite_eq_left hG]; exact splitB_rotr7 (xor32_lt _ _)
  have hc2 : c2 = Fp.ofNat (blake3G (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨0, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨1, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨2, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨3, by decide⟩))
      (blk (MSG_SCHED r g ⟨0, by decide⟩)) (blk (MSG_SCHED r g ⟨1, by decide⟩))).2.2.1 := by
    dsimp only [c2, col, buildM2V2ActiveRow, blake3G]; rw [dite_eq_left hG]; exact reconB_splitB (add32_lt _ _)
  have hd2 : r8Z2 = Fp.ofNat (blake3G (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨0, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨1, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨2, by decide⟩))
      (blake3EpochState blk (compFlags c.val) ep (G_INDICES g ⟨3, by decide⟩))
      (blk (MSG_SCHED r g ⟨0, by decide⟩)) (blk (MSG_SCHED r g ⟨1, by decide⟩))).2.2.2 := by
    dsimp only [r8Z2, col, buildM2V2ActiveRow, blake3G]; rw [dite_eq_left hG]; exact splitB_rotr8 (xor32_lt _ _)
  rw [hstep, hlane.1, hlane.2.1, hlane.2.2.1, hlane.2.2.2]
  exact ⟨ha2, hb2, hc2, hd2⟩

/-- Helper: any non-state slot `s ∉ {22, 23, 25, 26, 27, 29, 30, 31}` contributes `0` for `TAG_STATE`. -/
private theorem activeSlot_state_nonState_zero {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (tup : LogUpTuple) (htag : tup.1 = TAG_STATE)
    (loc : Fin 64) (s : Nat) (hs : s < 32)
    (h22 : s ≠ 22) (h23 : s ≠ 23) (h25 : s ≠ 25) (h26 : s ≠ 26)
    (h27 : s ≠ 27) (h29 : s ≠ 29) (h30 : s ≠ 30) (h31 : s ≠ 31) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) ⟨s, hs⟩
    (if p.2 = tup then p.1 else 0) = 0 := by
  have hx6_neS : TAG_XOR6 ≠ TAG_STATE := by decide
  have hM_neS : TAG_MSG ≠ TAG_STATE := by decide
  dsimp only
  split
  · next heq =>
    by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                                   (buildM2V2ActiveRow sk noteRand dirs sibs c loc) ⟨s, hs⟩).1 = 0
    · exact hn0
    · exfalso
      have htg : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                                 (buildM2V2ActiveRow sk noteRand dirs sibs c loc) ⟨s, hs⟩).2.1 = TAG_STATE := by
        rw [heq]; exact htag
      have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
      have hs_cases :
          (s = 0 ∨ s = 4 ∨ s = 8 ∨ s = 12 ∨ s = 16 ∨ s = 20 ∨ s = 24 ∨ s = 28) ∨
          (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 13) ∨
          (s = 14 ∨ s = 15 ∨ s = 17 ∨ s = 18) ∨
          (s = 19 ∨ s = 21) := by omega
      rcases hs_cases with h | h | h | h
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          have h60 := hloc'.2.2.2.2.2.2.2.2.2.1
          simp only [m2V2ActiveSlot, enc4T] at htg
          by_cases h60b : 60 ≤ loc.val
          · rw [h60, decide_eq_true h60b] at htg; exact absurd htg (by decide)
          · rw [h60, decide_eq_false h60b] at htg; exact absurd htg (by decide))
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          simp only [m2V2ActiveSlot, enc4T] at htg; exact absurd htg hx6_neS)
      · rcases h with rfl | rfl | rfl | rfl <;> (
          have hr7 := hloc'.2.2.2.1
          simp only [m2V2ActiveSlot, enc4T] at htg
          by_cases hr7b : 56 ≤ loc.val
          · rw [hr7, decide_eq_true hr7b] at htg; exact absurd htg (by decide)
          · rw [hr7, decide_eq_false hr7b] at htg; exact absurd htg (by decide))
      · rcases h with rfl | rfl <;> (
          simp only [m2V2ActiveSlot, enc4T] at htg; exact absurd htg hM_neS)
  · rfl

/-- Case 1 of `TAG_STATE` cancellation: `dir` broadcast `(15, 16)` on `loc = 56..59`. -/
private theorem activeSlot_state_dir_zero {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (tup : LogUpTuple)
    (htag : tup.1 = TAG_STATE) (hcMatch : tup.2.1 = Fp.ofNat c.val)
    (hdirT : tup.2.2.1 = Fp.ofNat 15 ∧ tup.2.2.2.1 = Fp.ofNat 16) :
    sumRange 64 (fun loc =>
      if hloc : loc < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨loc, hloc⟩))
        let col := buildM2V2ActiveRow sk noteRand dirs sibs c ⟨loc, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) = 0 := by
  let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
  have hP : 64 < P := by decide
  let dirB : Bool := if h : c.val = 0 then dirs ⟨0, by decide⟩
                     else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩
                     else false
  have hgrp : ∀ grp < 16, grp ≠ 14 →
      sumRange 4 (fun j =>
        if hloc : grp * 4 + j < 64 then
          let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨grp * 4 + j, hloc⟩))
          let col := actRow c ⟨grp * 4 + j, hloc⟩
          sumRange 32 (fun s =>
            if hs : s < 32 then
              let p := m2V2ActiveSlot rc col ⟨s, hs⟩
              if p.2 = tup then p.1 else 0
            else 0)
        else 0) = 0 := by
    intro grp hgrpLt hne14
    refine sumRange_zero_all fun j hj => ?_
    have hloc : grp * 4 + j < 64 := by omega
    rw [dite_eq_left hloc]
    let loc : Fin 64 := ⟨grp * 4 + j, hloc⟩
    change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = 0
    refine sumRange_zero_all fun s hs => ?_
    rw [dite_eq_left hs]
    by_cases hst : s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 29 ∨ s = 30 ∨ s = 31
    · have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
      have hEpIn := hloc'.2.2.2.2.2.2.2.2.2.2.2.1
      have hEpOut := hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1
      by_cases hg15 : grp = 15
      · have h60 : 60 ≤ loc.val := by dsimp [loc]; omega
        have hIsG0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 0 := by
          rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ loc.val < 56), ofBool, Bool.false_eq_true, ite_false]
        have hSt0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isStateRd = 0 := by
          rw [hloc'.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (4 ≤ loc.val ∧ loc.val < 56)), ofBool, Bool.false_eq_true, ite_false]
        have hFin0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 0 := by
          rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
        have hFin00 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin0 = 0 := by
          rw [hloc'.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ loc.val = 56), ofBool, Bool.false_eq_true, ite_false]
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; simp only [m2V2ActiveSlot];
           simp only [hIsG0, hSt0, hFin0, hFin00, add_zero, sub_zero, mul_zero, zero_mul, show -(0 : Fp) = 0 by decide]; split <;> rfl)
      · have hlt14 : grp < 14 := by omega
        have hepIn_ne : Fp.ofNat (loc.val / 4) ≠ Fp.ofNat 15 := by
          intro h; have hv := congrArg Fp.val h
          rw [ofNat_eq_of_lt (by dsimp [loc]; omega), ofNat_eq_of_lt (by omega)] at hv; dsimp [loc] at hv; omega
        have hepOut_ne : Fp.ofNat (loc.val / 4 + 1) ≠ Fp.ofNat 15 := by
          intro h; have hv := congrArg Fp.val h
          rw [ofNat_eq_of_lt (by dsimp [loc]; omega), ofNat_eq_of_lt (by omega)] at hv; dsimp [loc] at hv; omega
        rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut, ← hdirT.1, ← h]; rfl))]
    · exact activeSlot_state_nonState_zero c tup htag loc s hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h64 : ∀ f, sumRange 64 f = sumRange 16 (fun grp => sumRange 4 (fun j => f (grp * 4 + j))) :=
    fun f => sumRange_mul 16 4 f
  rw [h64, sumRange_single 16 14 (by decide) _ hgrp]
  have hfin_row : ∀ j < 4,
      (if hloc : 14 * 4 + j < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨14 * 4 + j, hloc⟩))
        let col := actRow c ⟨14 * 4 + j, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) =
      if (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) ∧ tup.2.2.2.2 = Fp.ofBool dirB then
        if j = 0 then -(Fp.ofNat 3) else 1
      else 0 := by
    intro j hj
    have hloc : 14 * 4 + j < 64 := by omega
    rw [dite_eq_left hloc]
    let loc : Fin 64 := ⟨14 * 4 + j, hloc⟩
    change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = _
    have hcomp := evalRowCoordsV2_comp ⟨c.val, by omega⟩ loc
    have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
    dsimp only at hcomp hloc'
    have hIsG0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 0 := by
      rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ loc.val < 56), ofBool, Bool.false_eq_true, ite_false]
    have hR71 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 1 := by
      rw [hloc'.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val), ofBool, ite_true]
    have hFin1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 1 := by
      rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
    have hEp14 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).epIn = Fp.ofNat 14 := by
      rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.1]; congr 1; dsimp [loc]; omega
    have hEp15 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).epOut = Fp.ofNat 15 := by
      rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1]; congr 1; dsimp [loc]; omega
    have h14ne15 : Fp.ofNat 14 ≠ Fp.ofNat 15 := by decide
    rw [sumRange_single 32 27 (by decide)]
    · rw [dite_eq_left (by decide)]
      simp only [m2V2ActiveSlot]
      rw [hcomp.2.2.2.2.2.2.2.2, hcomp.2.2.2.2.2.2.2.1, hloc'.2.2.2.2.2.2.2.2.1,
          hIsG0, hR71, hFin1, hEp15]
      have ha2 : reconB (actRow c loc ⟨35, by decide⟩) (actRow c loc ⟨36, by decide⟩)
                        (actRow c loc ⟨37, by decide⟩) (actRow c loc ⟨38, by decide⟩)
                        (actRow c loc ⟨39, by decide⟩) = Fp.ofBool dirB := by
        have hG' : ¬ loc.val < 56 := by dsimp [loc]; omega
        have hF' : loc.val < 60 := by dsimp [loc]; omega
        have h35 : actRow c loc ⟨35, by decide⟩ = Fp.ofBool dirB := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG', dite_eq_left hF']; rfl
        have h36 : actRow c loc ⟨36, by decide⟩ = 0 := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG', dite_eq_left hF']; rfl
        have h37 : actRow c loc ⟨37, by decide⟩ = 0 := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG', dite_eq_left hF']; rfl
        have h38 : actRow c loc ⟨38, by decide⟩ = 0 := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG', dite_eq_left hF']; rfl
        have h39 : actRow c loc ⟨39, by decide⟩ = 0 := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG', dite_eq_left hF']; rfl
        unfold reconB; rw [h35, h36, h37, h38, h39]; simp only [zero_mul, add_zero]
      rw [ha2]
      simp only [mul_zero, zero_mul, zero_add, one_mul, show -(0 : Fp) = 0 by decide]
      have htEq : enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat 15) (Fp.ofNat 16) (Fp.ofBool dirB) = tup ↔
          tup.2.2.2.2 = Fp.ofBool dirB := by
        constructor
        · intro h; rw [← h]; rfl
        · intro hv; rcases tup with ⟨t0, t1, t2, t3, t4⟩
          dsimp only at htag hcMatch hdirT hv
          rw [htag, hcMatch, hdirT.1, hdirT.2, hv]; rfl
      by_cases hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)
      · rw [decide_eq_true hfm, show Fp.ofBool true = 1 from rfl, one_mul]
        by_cases hv : tup.2.2.2.2 = Fp.ofBool dirB
        · rw [ite_eq_left (htEq.mpr hv), ite_eq_left ⟨hfm, hv⟩]
          by_cases hj0 : j = 0
          · have hl56 : loc.val = 56 := by dsimp [loc]; omega
            simp only [hl56, hj0, decide_true, ofBool, ite_true, one_mul]; decide
          · have hl56 : ¬ (loc.val = 56) := by dsimp [loc]; omega
            simp only [hl56, hj0, decide_false, ofBool, Bool.false_eq_true, ite_false, zero_mul, sub_zero]
        · rw [ite_eq_right (fun h => hv (htEq.mp h)), ite_eq_right (fun h => hv h.2)]
      · rw [decide_eq_false hfm, show Fp.ofBool false = 0 from rfl, zero_mul,
            ite_eq_right (fun h : (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) ∧ _ => hfm h.1)]
        split <;> rfl
    · intro s hs hne27
      rw [dite_eq_left hs]
      by_cases hst : s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26 ∨ s = 29 ∨ s = 30 ∨ s = 31
      · rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [ite_eq_right (fun h => h14ne15 (by rw [← hEp14, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => h14ne15 (by rw [← hEp14, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => h14ne15 (by rw [← hEp14, ← hdirT.1, ← h]; rfl))]
        · rw [ite_eq_right (fun h => h14ne15 (by rw [← hEp14, ← hdirT.1, ← h]; rfl))]
        · simp only [m2V2ActiveSlot]; rw [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide]; split <;> rfl
        · simp only [m2V2ActiveSlot]; rw [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide]; split <;> rfl
        · simp only [m2V2ActiveSlot]; rw [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide]; split <;> rfl
      · exact activeSlot_state_nonState_zero c tup htag loc s hs (by omega) (by omega) (by omega) (by omega) hne27 (by omega) (by omega) (by omega)
  rw [sumRange_congr hfin_row]
  by_cases hcond : (c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)) ∧ tup.2.2.2.2 = Fp.ofBool dirB
  · simp only [ite_eq_left hcond]; decide
  · simp only [ite_eq_right hcond]; exact sumRange_zero_all fun _ _ => rfl

/-- Case 2a of `TAG_STATE` cancellation: honest `(ep+1, idx, st (ep+1) idx)` tuple. -/
private theorem activeSlot_state_epoch_zero {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (tup : LogUpTuple) (htag : tup.1 = TAG_STATE)
    (ep : Fin 14) (idx : Fin 16)
    (htupEq : tup = enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep.val + 1)) (Fp.ofNat idx.val)
                      (Fp.ofNat (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (ep.val + 1) idx))) :
    sumRange 64 (fun loc =>
      if hloc : loc < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨loc, hloc⟩))
        let col := buildM2V2ActiveRow sk noteRand dirs sibs c ⟨loc, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) = 0 := by
  let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
  let blk := compMsgBlock sk noteRand dirs sibs c
  let flags := compFlags c.val
  have hP : 64 < P := by decide
  have hother : ∀ grp < 16, grp ≠ ep.val → grp ≠ ep.val + 1 →
      sumRange 4 (fun j =>
        if hloc : grp * 4 + j < 64 then
          let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨grp * 4 + j, hloc⟩))
          let col := actRow c ⟨grp * 4 + j, hloc⟩
          sumRange 32 (fun s =>
            if hs : s < 32 then
              let p := m2V2ActiveSlot rc col ⟨s, hs⟩
              if p.2 = tup then p.1 else 0
            else 0)
        else 0) = 0 := by
    intro grp hgrpLt hneW hneR
    refine sumRange_zero_all fun j hj => ?_
    have hloc : grp * 4 + j < 64 := by omega
    rw [dite_eq_left hloc]
    let loc : Fin 64 := ⟨grp * 4 + j, hloc⟩
    change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = 0
    refine sumRange_zero_all fun s hs => ?_
    rw [dite_eq_left hs]
    by_cases hst : s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 29 ∨ s = 30 ∨ s = 31
    · have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
      have hEpIn := hloc'.2.2.2.2.2.2.2.2.2.2.2.1
      have hEpOut := hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hepIn_ne : Fp.ofNat (loc.val / 4) ≠ Fp.ofNat (ep.val + 1) := by
        intro h; have hv := congrArg Fp.val h
        rw [ofNat_eq_of_lt (by dsimp [loc]; omega), ofNat_eq_of_lt (by omega)] at hv; dsimp [loc] at hv; omega
      have hepOut_ne : Fp.ofNat (loc.val / 4 + 1) ≠ Fp.ofNat (ep.val + 1) := by
        intro h; have hv := congrArg Fp.val h
        rw [ofNat_eq_of_lt (by dsimp [loc]; omega), ofNat_eq_of_lt (by omega)] at hv; dsimp [loc] at hv; omega
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
    · exact activeSlot_state_nonState_zero c tup htag loc s hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h64 : ∀ f, sumRange 64 f = sumRange 16 (fun grp => sumRange 4 (fun j => f (grp * 4 + j))) :=
    fun f => sumRange_mul 16 4 f
  rw [h64, sumRange_two 16 ep.val (ep.val + 1) (by omega) (by omega) (by omega) _ hother]
  have hW : sumRange 4 (fun j =>
      if hloc : ep.val * 4 + j < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨ep.val * 4 + j, hloc⟩))
        let col := actRow c ⟨ep.val * 4 + j, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) = stateWriteComb ep idx := by
    unfold stateWriteComb
    refine sumRange_congr fun j hj => ?_
    have hloc : ep.val * 4 + j < 64 := by omega
    have hG : ep.val * 4 + j < 56 := by omega
    rw [dite_eq_left hloc]
    let loc : Fin 64 := ⟨ep.val * 4 + j, hloc⟩
    change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = _
    have hcomp := evalRowCoordsV2_comp ⟨c.val, by omega⟩ loc
    have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
    dsimp only at hcomp hloc'
    have hAct1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isAct = 1 := by
      rw [hcomp.2.2.1]; simp only [decide_eq_true c.isLt, ofBool, ite_true]
    have hIsG1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 1 := by
      rw [hloc'.2.2.2.2.1]; simp only [decide_eq_true (by dsimp [loc]; omega : loc.val < 56), ofBool, ite_true]
    have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 0 := by
      rw [hloc'.2.2.2.1]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ 56 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
    have hFin0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 0 := by
      rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
    have hFin00 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin0 = 0 := by
      rw [hloc'.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by dsimp [loc]; omega : ¬ loc.val = 56), ofBool, Bool.false_eq_true, ite_false]
    have hEpIn := hloc'.2.2.2.2.2.2.2.2.2.2.2.1
    have hEpOut := hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdiv : loc.val / 4 = ep.val := by dsimp [loc]; omega
    have hepIn_ne : Fp.ofNat (loc.val / 4) ≠ Fp.ofNat (ep.val + 1) := by
      intro h; have hv := congrArg Fp.val h
      rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv; omega
    rw [sumRange_four 32 27 29 30 31 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · have hout := activeRow_G_outputs (sk := sk) (noteRand := noteRand) (dirs := dirs) (sibs := sibs) c loc hG
      dsimp only at hout
      rw [hdiv] at hout
      have hgEq : (⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
          ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [loc]; omega
      have hidx_iff : ∀ k : Fin 4,
          enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep.val + 1))
                (Fp.ofNat (G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ k).val)
                (Fp.ofNat (blake3EpochState blk flags (ep.val + 1)
                  (G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ k))) = tup ↔
          G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ k = idx := by
        intro k; rw [htupEq]; constructor
        · intro h; have hv := congrArg (fun t : LogUpTuple => t.2.2.2.1.val) h
          dsimp only [enc5T] at hv
          rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv
          exact Fin.ext hv
        · intro hk; rw [hk]
      rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide)]
      simp only [m2V2ActiveSlot]
      rw [hAct1, hIsG1, hR70, hFin0, hFin00, hcomp.2.2.2.2.2.2.2.2, hEpOut, hdiv,
          hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      simp only [one_mul, zero_mul, mul_zero, sub_zero, add_zero]
      rw [hout.1, hout.2.1, hout.2.2.1, hout.2.2.2, hgEq]
      have h0 := hidx_iff ⟨0, by decide⟩; have h1 := hidx_iff ⟨1, by decide⟩
      have h2 := hidx_iff ⟨2, by decide⟩; have h3 := hidx_iff ⟨3, by decide⟩
      apply add_congr
      · apply add_congr
        · apply add_congr
          · by_cases h : G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩ = idx
            · rw [ite_eq_left (h0.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (h0.mp hm)), ite_eq_right h]
          · by_cases h : G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩ = idx
            · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (h1.mp hm)), ite_eq_right h]
        · by_cases h : G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨2, by decide⟩ = idx
          · rw [ite_eq_left (h2.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hm => h (h2.mp hm)), ite_eq_right h]
      · by_cases h : G_INDICES ⟨(4 * ep.val + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩ = idx
        · rw [ite_eq_left (h3.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hm => h (h3.mp hm)), ite_eq_right h]
    · intro s hs h27 h29 h30 h31
      rw [dite_eq_left hs]
      by_cases hst : s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26
      · rcases hst with rfl | rfl | rfl | rfl
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
        · rw [ite_eq_right (fun h => hepIn_ne (by rw [← hEpIn]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · exact activeSlot_state_nonState_zero c tup htag loc s hs (by omega) (by omega) (by omega) (by omega) h27 h29 h30 h31
  have hR : sumRange 4 (fun j =>
      if hloc : (ep.val + 1) * 4 + j < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨(ep.val + 1) * 4 + j, hloc⟩))
        let col := actRow c ⟨(ep.val + 1) * 4 + j, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) = stateReadComb ep idx := by
    unfold stateReadComb
    refine sumRange_congr fun j hj => ?_
    have hloc : (ep.val + 1) * 4 + j < 64 := by omega
    rw [dite_eq_left hloc]
    let loc : Fin 64 := ⟨(ep.val + 1) * 4 + j, hloc⟩
    change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = _
    have hcomp := evalRowCoordsV2_comp ⟨c.val, by omega⟩ loc
    have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
    dsimp only at hcomp hloc'
    have hAct1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isAct = 1 := by
      rw [hcomp.2.2.1]; simp only [decide_eq_true c.isLt, ofBool, ite_true]
    have hEpIn := hloc'.2.2.2.2.2.2.2.2.2.2.2.1
    have hEpOut := hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hdiv : loc.val / 4 = ep.val + 1 := by dsimp [loc]; omega
    have hepOut_ne : Fp.ofNat (loc.val / 4 + 1) ≠ Fp.ofNat (ep.val + 1) := by
      intro h; have hv := congrArg Fp.val h
      rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv; omega
    rw [sumRange_four 32 22 23 25 26 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide), dite_eq_left (by decide)]
      by_cases h13 : ep.val < 13
      · rw [ite_eq_left h13]
        have hG : loc.val < 56 := by dsimp [loc]; omega
        have hIsG1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 1 := by
          rw [hloc'.2.2.2.2.1]; simp only [decide_eq_true hG, ofBool, ite_true]
        have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 0 := by
          rw [hloc'.2.2.2.1, decide_eq_false (by dsimp [loc]; omega : ¬ 56 ≤ loc.val)]; rfl
        have hStRd1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isStateRd = 1 := by
          rw [hloc'.2.2.2.2.2.2.1, decide_eq_true (by dsimp [loc]; omega : 4 ≤ loc.val ∧ loc.val < 56)]; rfl
        have hFin0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 0 := by
          rw [hloc'.2.2.2.2.2.2.2.1, decide_eq_false (by dsimp [loc]; omega : ¬ (56 ≤ loc.val ∧ loc.val < 60))]; rfl
        have hgEq : (⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) =
            ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [loc]; omega
        have haV : actRow c loc ⟨55, by decide⟩ = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩)) := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only; rw [hdiv]; rfl
        have hbV : reconA (actRow c loc ⟨15, by decide⟩) (actRow c loc ⟨16, by decide⟩)
                          (actRow c loc ⟨17, by decide⟩) (actRow c loc ⟨18, by decide⟩)
                          (actRow c loc ⟨19, by decide⟩) = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only; rw [hdiv]; exact reconA_splitA (blake3EpochState_lt _ _ _ _)
        have hcV : actRow c loc ⟨56, by decide⟩ = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨2, by decide⟩)) := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only; rw [hdiv]; rfl
        have hdV : reconA (actRow c loc ⟨0, by decide⟩) (actRow c loc ⟨1, by decide⟩)
                          (actRow c loc ⟨2, by decide⟩) (actRow c loc ⟨3, by decide⟩)
                          (actRow c loc ⟨4, by decide⟩) = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) := by
          dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; dsimp only; rw [hdiv]; exact reconA_splitA (blake3EpochState_lt _ _ _ _)
        have hidx_iff : ∀ k : Fin 4,
            enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep.val + 1))
                  (Fp.ofNat (G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ k).val)
                  (Fp.ofNat (blake3EpochState blk flags (ep.val + 1)
                    (G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ k))) = tup ↔
            G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ k = idx := by
          intro k; rw [htupEq]; constructor
          · intro h; have hv := congrArg (fun t : LogUpTuple => t.2.2.2.1.val) h
            dsimp only [enc5T] at hv
            rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv
            exact Fin.ext hv
          · intro hk; rw [hk]
        simp only [m2V2ActiveSlot]
        rw [hAct1, hStRd1, hFin0, hIsG1, hR70, hcomp.2.2.2.2.2.2.2.2, hEpIn, hdiv,
            hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp only [one_mul, zero_mul, add_zero]
        rw [haV, hbV, hcV, hdV, hgEq]
        have h0 := hidx_iff ⟨0, by decide⟩; have h1 := hidx_iff ⟨1, by decide⟩
        have h2 := hidx_iff ⟨2, by decide⟩; have h3 := hidx_iff ⟨3, by decide⟩
        apply add_congr
        · apply add_congr
          · apply add_congr
            · by_cases h : G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩ = idx
              · rw [ite_eq_left (h0.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun hm => h (h0.mp hm)), ite_eq_right h]
            · by_cases h : G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩ = idx
              · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun hm => h (h1.mp hm)), ite_eq_right h]
          · by_cases h : G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨2, by decide⟩ = idx
            · rw [ite_eq_left (h2.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (h2.mp hm)), ite_eq_right h]
        · by_cases h : G_INDICES ⟨(4 * (ep.val + 1) + j) % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩ = idx
          · rw [ite_eq_left (h3.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hm => h (h3.mp hm)), ite_eq_right h]
      · rw [ite_eq_right h13]
        have hep13 : ep.val = 13 := by omega
        have hG : ¬ loc.val < 56 := by dsimp [loc]; omega
        have hF : loc.val < 60 := by dsimp [loc]; omega
        have hIsG0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 0 := by
          rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
        have hR71 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 1 := by
          rw [hloc'.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ loc.val), ofBool, ite_true]
        have hStRd0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isStateRd = 0 := by
          rw [hloc'.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (4 ≤ loc.val ∧ loc.val < 56)), ofBool, Bool.false_eq_true, ite_false]
        have hFin1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 1 := by
          rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
        have hI2 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).i2_2 = Fp.ofNat (2 * j) := by
          rw [hloc'.2.2.2.2.2.2.2.2.2.2.1]; congr 1; dsimp [loc]; omega
        have hhiE : actRow c loc ⟨55, by decide⟩ = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) ⟨8 + 2 * j, by omega⟩) := by
          have h55 : actRow c loc ⟨55, by decide⟩ = Fp.ofNat (blake3EpochState blk flags 14 ⟨8 + 2 * (loc.val - 56), by omega⟩) := by
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
          have hidx : (⟨8 + 2 * (loc.val - 56), by omega⟩ : Fin 16) = ⟨8 + 2 * j, by omega⟩ := by ext; dsimp [loc]; omega
          rw [h55, hidx, hep13]
        have hloO : reconA (actRow c loc ⟨15, by decide⟩) (actRow c loc ⟨16, by decide⟩)
                           (actRow c loc ⟨17, by decide⟩) (actRow c loc ⟨18, by decide⟩)
                           (actRow c loc ⟨19, by decide⟩) = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) ⟨1 + 2 * j, by omega⟩) := by
          have hrec : reconA (actRow c loc ⟨15, by decide⟩) (actRow c loc ⟨16, by decide⟩)
                             (actRow c loc ⟨17, by decide⟩) (actRow c loc ⟨18, by decide⟩)
                             (actRow c loc ⟨19, by decide⟩) =
              reconA (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨1 + 2 * (loc.val - 56), by omega⟩) ⟨0, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨1 + 2 * (loc.val - 56), by omega⟩) ⟨1, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨1 + 2 * (loc.val - 56), by omega⟩) ⟨2, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨1 + 2 * (loc.val - 56), by omega⟩) ⟨3, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨1 + 2 * (loc.val - 56), by omega⟩) ⟨4, by decide⟩)) := by
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
          have hidx : (⟨1 + 2 * (loc.val - 56), by omega⟩ : Fin 16) = ⟨1 + 2 * j, by omega⟩ := by ext; dsimp [loc]; omega
          rw [hrec, reconA_splitA (blake3EpochState_lt _ _ _ _), hidx, hep13]
        have hhiO : actRow c loc ⟨56, by decide⟩ = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) ⟨9 + 2 * j, by omega⟩) := by
          have h56' : actRow c loc ⟨56, by decide⟩ = Fp.ofNat (blake3EpochState blk flags 14 ⟨9 + 2 * (loc.val - 56), by omega⟩) := by
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
          have hidx : (⟨9 + 2 * (loc.val - 56), by omega⟩ : Fin 16) = ⟨9 + 2 * j, by omega⟩ := by ext; dsimp [loc]; omega
          rw [h56', hidx, hep13]
        have hloE : reconA (actRow c loc ⟨0, by decide⟩) (actRow c loc ⟨1, by decide⟩)
                           (actRow c loc ⟨2, by decide⟩) (actRow c loc ⟨3, by decide⟩)
                           (actRow c loc ⟨4, by decide⟩) = Fp.ofNat (blake3EpochState blk flags (ep.val + 1) ⟨2 * j, by omega⟩) := by
          have hrec : reconA (actRow c loc ⟨0, by decide⟩) (actRow c loc ⟨1, by decide⟩)
                             (actRow c loc ⟨2, by decide⟩) (actRow c loc ⟨3, by decide⟩)
                             (actRow c loc ⟨4, by decide⟩) =
              reconA (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨2 * (loc.val - 56), by omega⟩) ⟨0, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨2 * (loc.val - 56), by omega⟩) ⟨1, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨2 * (loc.val - 56), by omega⟩) ⟨2, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨2 * (loc.val - 56), by omega⟩) ⟨3, by decide⟩))
                     (Fp.ofNat (splitA (blake3EpochState blk flags 14 ⟨2 * (loc.val - 56), by omega⟩) ⟨4, by decide⟩)) := by
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
          have hidx : (⟨2 * (loc.val - 56), by omega⟩ : Fin 16) = ⟨2 * j, by omega⟩ := by ext; dsimp [loc]; omega
          rw [hrec, reconA_splitA (blake3EpochState_lt _ _ _ _), hidx, hep13]
        have hidx_fin : ∀ (m : Fin 16),
            enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep.val + 1)) (Fp.ofNat m.val)
                  (Fp.ofNat (blake3EpochState blk flags (ep.val + 1) m)) = tup ↔
            m.val = idx.val := by
          intro m; rw [htupEq]; constructor
          · intro h; have hv := congrArg (fun t : LogUpTuple => t.2.2.2.1.val) h
            dsimp only [enc5T] at hv
            rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv; exact hv
          · intro hm; have hmeq : m = idx := Fin.ext hm; rw [hmeq]
        simp only [m2V2ActiveSlot]
        rw [hAct1, hStRd0, hFin1, hIsG0, hR71, hcomp.2.2.2.2.2.2.2.2, hEpIn, hdiv, hI2]
        simp only [one_mul, zero_mul, zero_add]
        rw [hhiE, hloO, hhiO, hloE, ← ofNat_add, ← ofNat_add,
            show (1 : Fp) + Fp.ofNat (2 * j) = Fp.ofNat (1 + 2 * j) from (ofNat_add 1 (2 * j)).symm]
        have h0 := hidx_fin ⟨8 + 2 * j, by omega⟩
        have h1 := hidx_fin ⟨1 + 2 * j, by omega⟩
        have h2 := hidx_fin ⟨9 + 2 * j, by omega⟩
        have h3 := hidx_fin ⟨2 * j, by omega⟩
        apply add_congr
        · apply add_congr
          · apply add_congr
            · by_cases h : 8 + 2 * j = idx.val
              · rw [ite_eq_left (h0.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun hm => h (h0.mp hm)), ite_eq_right h]
            · by_cases h : 1 + 2 * j = idx.val
              · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
              · rw [ite_eq_right (fun hm => h (h1.mp hm)), ite_eq_right h]
          · by_cases h : 9 + 2 * j = idx.val
            · rw [ite_eq_left (h2.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (h2.mp hm)), ite_eq_right h]
        · by_cases h : 2 * j = idx.val
          · rw [ite_eq_left (h3.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hm => h (h3.mp hm)), ite_eq_right h]
    · intro s hs h22 h23 h25 h26
      rw [dite_eq_left hs]
      by_cases hst : s = 27 ∨ s = 29 ∨ s = 30 ∨ s = 31
      · rcases hst with rfl | rfl | rfl | rfl
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
        · rw [ite_eq_right (fun h => hepOut_ne (by rw [← hEpOut]; exact congrArg (fun t : LogUpTuple => t.2.2.1) (h.trans htupEq)))]
      · exact activeSlot_state_nonState_zero c tup htag loc s hs h22 h23 h25 h26 (by omega) (by omega) (by omega) (by omega)
  rw [hW, hR, stateWriteComb_eq_neg_one ep idx, stateReadComb_eq_one ep idx, add_comm, add_neg_cancel]

/-- Case 2b of `TAG_STATE` cancellation: neither `(15, 16)` nor any honest `(ep+1, idx, st)`. -/
private theorem activeSlot_state_other_zero {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (tup : LogUpTuple) (htag : tup.1 = TAG_STATE)
    (hdirT : ¬ (tup.2.2.1 = Fp.ofNat 15 ∧ tup.2.2.2.1 = Fp.ofNat 16))
    (hex : ¬ ∃ (ep : Fin 14) (idx : Fin 16),
      tup = enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep.val + 1)) (Fp.ofNat idx.val)
              (Fp.ofNat (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (ep.val + 1) idx))) :
    sumRange 64 (fun loc =>
      if hloc : loc < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨loc, hloc⟩))
        let col := buildM2V2ActiveRow sk noteRand dirs sibs c ⟨loc, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) = 0 := by
  let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
  refine sumRange_zero_all fun locV hlocV => ?_
  rw [dite_eq_left hlocV]
  let loc : Fin 64 := ⟨locV, hlocV⟩
  change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = 0
  refine sumRange_zero_all fun s hs => ?_
  rw [dite_eq_left hs]
  by_cases hst : s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 29 ∨ s = 30 ∨ s = 31
  · dsimp only
    by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩).1 = 0
    · rw [hn0]; split <;> rfl
    · split
      · next heq =>
        exfalso
        have hcomp := evalRowCoordsV2_comp ⟨c.val, by omega⟩ loc
        have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
        dsimp only at hcomp hloc'
        by_cases hG : loc.val < 56
        · have hIsG1 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 1 := by
            rw [hloc'.2.2.2.2.1]; simp only [decide_eq_true hG, ofBool, ite_true]
          have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 0 := by
            rw [hloc'.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
          have hFin0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 0 := by
            rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
          have hout := activeRow_G_outputs (sk := sk) (noteRand := noteRand) (dirs := dirs) (sibs := sibs) c loc hG
          dsimp only at hout
          have h4_of_rd : ∀ (s' : Fin 32), (s'.val = 22 ∨ s'.val = 23 ∨ s'.val = 25 ∨ s'.val = 26) →
              (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) s').1 ≠ 0 →
              4 ≤ loc.val := by
            intro s' hs' hne'; by_cases h4 : 4 ≤ loc.val
            · exact h4
            · exfalso
              have hSt0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isStateRd = 0 := by
                rw [hloc'.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (4 ≤ loc.val ∧ loc.val < 56)), ofBool, Bool.false_eq_true, ite_false]
              rcases hs' with h | h | h | h <;>
                (unfold m2V2ActiveSlot at hne'; rw [h] at hne'; dsimp only at hne';
                 simp only [hSt0, hFin0, add_zero, mul_zero] at hne'; exact absurd rfl hne')
          rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h4 := h4_of_rd ⟨22, by decide⟩ (Or.inl rfl) hn0
            exact hex ⟨⟨loc.val / 4 - 1, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.1, hIsG1, hR70,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, one_mul, zero_mul, add_zero]
              have hsub : loc.val / 4 - 1 + 1 = loc.val / 4 := by omega
              rw [hsub]; dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl⟩
          · have h4 := h4_of_rd ⟨23, by decide⟩ (Or.inr (Or.inl rfl)) hn0
            exact hex ⟨⟨loc.val / 4 - 1, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.1, hIsG1, hR70,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, one_mul, zero_mul, add_zero]
              have hsub : loc.val / 4 - 1 + 1 = loc.val / 4 := by omega
              have hrec : reconA (actRow c loc ⟨15, by decide⟩) (actRow c loc ⟨16, by decide⟩)
                                 (actRow c loc ⟨17, by decide⟩) (actRow c loc ⟨18, by decide⟩)
                                 (actRow c loc ⟨19, by decide⟩) =
                  Fp.ofNat (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4)
                    (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) := by
                have h0 : reconA (actRow c loc ⟨15, by decide⟩) (actRow c loc ⟨16, by decide⟩)
                                 (actRow c loc ⟨17, by decide⟩) (actRow c loc ⟨18, by decide⟩)
                                 (actRow c loc ⟨19, by decide⟩) =
                    reconA (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) ⟨0, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) ⟨1, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) ⟨2, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) ⟨3, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) ⟨4, by decide⟩)) := by
                  dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
                rw [h0, reconA_splitA (blake3EpochState_lt _ _ _ _)]
              rw [hsub, hrec]⟩
          · have h4 := h4_of_rd ⟨25, by decide⟩ (Or.inr (Or.inr (Or.inl rfl))) hn0
            exact hex ⟨⟨loc.val / 4 - 1, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨2, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.1, hIsG1, hR70,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, one_mul, zero_mul, add_zero]
              have hsub : loc.val / 4 - 1 + 1 = loc.val / 4 := by omega
              rw [hsub]; dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl⟩
          · have h4 := h4_of_rd ⟨26, by decide⟩ (Or.inr (Or.inr (Or.inr rfl))) hn0
            exact hex ⟨⟨loc.val / 4 - 1, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.1, hIsG1, hR70,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, one_mul, zero_mul, add_zero]
              have hsub : loc.val / 4 - 1 + 1 = loc.val / 4 := by omega
              have hrec : reconA (actRow c loc ⟨0, by decide⟩) (actRow c loc ⟨1, by decide⟩)
                                 (actRow c loc ⟨2, by decide⟩) (actRow c loc ⟨3, by decide⟩)
                                 (actRow c loc ⟨4, by decide⟩) =
                  Fp.ofNat (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4)
                    (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) := by
                have h0 : reconA (actRow c loc ⟨0, by decide⟩) (actRow c loc ⟨1, by decide⟩)
                                 (actRow c loc ⟨2, by decide⟩) (actRow c loc ⟨3, by decide⟩)
                                 (actRow c loc ⟨4, by decide⟩) =
                    reconA (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) ⟨0, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) ⟨1, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) ⟨2, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) ⟨3, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (loc.val / 4) (G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩)) ⟨4, by decide⟩)) := by
                  dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hG]; rfl
                rw [h0, reconA_splitA (blake3EpochState_lt _ _ _ _)]
              rw [hsub, hrec]⟩
          · exact hex ⟨⟨loc.val / 4, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1, hIsG1, hR70,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, one_mul, zero_mul, add_zero, hout.1]⟩
          · exact hex ⟨⟨loc.val / 4, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hout.2.1]⟩
          · exact hex ⟨⟨loc.val / 4, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨2, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hout.2.2.1]⟩
          · exact hex ⟨⟨loc.val / 4, by omega⟩, G_INDICES ⟨loc.val % 8, Nat.mod_lt _ (by decide)⟩ ⟨3, by decide⟩, by
              rw [← heq]; simp only [m2V2ActiveSlot]
              rw [hcomp.2.2.2.2.2.2.2.2, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hout.2.2.2]⟩
        · by_cases hF : loc.val < 60
          · have hIsG0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 0 := by
              rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
            have hR71 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 1 := by
              rw [hloc'.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ loc.val), ofBool, ite_true]
            have hEp14 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).epIn = Fp.ofNat 14 := by
              rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.1]; congr 1; omega
            have hEp15 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).epOut = Fp.ofNat 15 := by
              rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.2.1]; congr 1; omega
            let i2 := loc.val - 56
            have hI2 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).i2_2 = Fp.ofNat (2 * i2) := by
              rw [hloc'.2.2.2.2.2.2.2.2.2.2.1]; congr 1; dsimp [i2]; omega
            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hex ⟨⟨13, by decide⟩, ⟨8 + 2 * i2, by omega⟩, by
                rw [← heq]; simp only [m2V2ActiveSlot]
                rw [hcomp.2.2.2.2.2.2.2.2, hEp14, hIsG0, hR71, hI2, zero_mul, zero_add, one_mul, ← ofNat_add]
                dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl⟩
            · exact hex ⟨⟨13, by decide⟩, ⟨1 + 2 * i2, by omega⟩, by
                rw [← heq]; simp only [m2V2ActiveSlot]
                rw [hcomp.2.2.2.2.2.2.2.2, hEp14, hIsG0, hR71, hI2, zero_mul, zero_add, one_mul,
                    show (1 : Fp) + Fp.ofNat (2 * i2) = Fp.ofNat (1 + 2 * i2) from (ofNat_add 1 (2 * i2)).symm]
                have h0 : reconA (actRow c loc ⟨15, by decide⟩) (actRow c loc ⟨16, by decide⟩)
                                 (actRow c loc ⟨17, by decide⟩) (actRow c loc ⟨18, by decide⟩)
                                 (actRow c loc ⟨19, by decide⟩) =
                    reconA (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩) ⟨0, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩) ⟨1, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩) ⟨2, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩) ⟨3, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩) ⟨4, by decide⟩)) := by
                  dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
                rw [h0, reconA_splitA (blake3EpochState_lt _ _ _ _)]⟩
            · exact hex ⟨⟨13, by decide⟩, ⟨9 + 2 * i2, by omega⟩, by
                rw [← heq]; simp only [m2V2ActiveSlot]
                rw [hcomp.2.2.2.2.2.2.2.2, hEp14, hIsG0, hR71, hI2, zero_mul, zero_add, one_mul, ← ofNat_add]
                dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl⟩
            · exact hex ⟨⟨13, by decide⟩, ⟨2 * i2, by omega⟩, by
                rw [← heq]; simp only [m2V2ActiveSlot]
                rw [hcomp.2.2.2.2.2.2.2.2, hEp14, hIsG0, hR71, hI2, zero_mul, zero_add, one_mul]
                have h0 : reconA (actRow c loc ⟨0, by decide⟩) (actRow c loc ⟨1, by decide⟩)
                                 (actRow c loc ⟨2, by decide⟩) (actRow c loc ⟨3, by decide⟩)
                                 (actRow c loc ⟨4, by decide⟩) =
                    reconA (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩) ⟨0, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩) ⟨1, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩) ⟨2, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩) ⟨3, by decide⟩))
                           (Fp.ofNat (splitA (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩) ⟨4, by decide⟩)) := by
                  dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
                rw [h0, reconA_splitA (blake3EpochState_lt _ _ _ _)]⟩
            · exact hdirT (by
                rw [← heq]; simp only [m2V2ActiveSlot, enc5T]
                rw [hEp15, hIsG0, hR71, zero_mul, zero_add, one_mul]; exact ⟨rfl, rfl⟩)
            · simp only [m2V2ActiveSlot] at hn0; rw [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide] at hn0; exact absurd rfl hn0
            · simp only [m2V2ActiveSlot] at hn0; rw [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide] at hn0; exact absurd rfl hn0
            · simp only [m2V2ActiveSlot] at hn0; rw [hIsG0, mul_zero, show -(0 : Fp) = 0 by decide] at hn0; exact absurd rfl hn0
          · have hIsG0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isG = 0 := by
              rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
            have hSt0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isStateRd = 0 := by
              rw [hloc'.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (4 ≤ loc.val ∧ loc.val < 56)), ofBool, Bool.false_eq_true, ite_false]
            have hFin0 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin = 0 := by
              rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
            have hFin00 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).isFin0 = 0 := by
              rw [hloc'.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ loc.val = 56), ofBool, Bool.false_eq_true, ite_false]
            rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [m2V2ActiveSlot] at hn0;
               simp only [hIsG0, hSt0, hFin0, hFin00, add_zero, sub_zero, mul_zero, zero_mul, show -(0 : Fp) = 0 by decide] at hn0;
               exact hn0 trivial)
      · rfl
  · exact activeSlot_state_nonState_zero c tup htag loc s hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Exact `TAG_STATE` cancellation per compression `c : Fin 22` on `buildM2V2ActiveRow`! -/
private theorem activeSlot_state_comp_zero {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (tup : LogUpTuple) (htag : tup.1 = TAG_STATE) :
    sumRange 64 (fun loc =>
      if hloc : loc < 64 then
        let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨loc, hloc⟩))
        let col := buildM2V2ActiveRow sk noteRand dirs sibs c ⟨loc, hloc⟩
        sumRange 32 (fun s =>
          if hs : s < 32 then
            let p := m2V2ActiveSlot rc col ⟨s, hs⟩
            if p.2 = tup then p.1 else 0
          else 0)
      else 0) = 0 := by
  by_cases hcMatch : tup.2.1 = Fp.ofNat c.val
  · by_cases hdirT : tup.2.2.1 = Fp.ofNat 15 ∧ tup.2.2.2.1 = Fp.ofNat 16
    · exact activeSlot_state_dir_zero c tup htag hcMatch hdirT
    · by_cases hex : ∃ (ep : Fin 14) (idx : Fin 16),
          tup = enc5T TAG_STATE (Fp.ofNat c.val) (Fp.ofNat (ep.val + 1)) (Fp.ofNat idx.val)
                  (Fp.ofNat (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) (ep.val + 1) idx))
      · obtain ⟨ep, idx, htupEq⟩ := hex
        exact activeSlot_state_epoch_zero c tup htag ep idx htupEq
      · exact activeSlot_state_other_zero c tup htag hdirT hex
  · refine sumRange_zero_all fun locV hlocV => ?_
    rw [dite_eq_left hlocV]
    let loc : Fin 64 := ⟨locV, hlocV⟩
    change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (buildM2V2ActiveRow sk noteRand dirs sibs c loc) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = 0
    refine sumRange_zero_all fun s hs => ?_
    rw [dite_eq_left hs]
    by_cases hst : s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 29 ∨ s = 30 ∨ s = 31
    · have hCVal := (evalRowCoordsV2_comp ⟨c.val, by omega⟩ loc).2.2.2.2.2.2.2.2
      rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rw [ite_eq_right (fun h => hcMatch (by rw [← h]; simp only [m2V2ActiveSlot, enc5T]; exact hCVal))]
    · exact activeSlot_state_nonState_zero c tup htag loc s hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Helper: BLAKE3 output of the Merkle-source compression `src(d)` equals `merkleClimbM2 cm dirs sibs d`. -/
private theorem compMsgBlock_merkle_out (sk noteRand : Fin 8 → Nat) (dirs : Fin 20 → Bool)
    (sibs : Fin 20 → Fin 8 → Nat) (d : Fin 20) :
    let cSrc : Fin 22 := if d.val = 0 then ⟨0, by decide⟩ else ⟨d.val + 1, by omega⟩
    blake3Compress BLAKE3_IV (compMsgBlock sk noteRand dirs sibs cSrc) 0 64 (compFlags cSrc.val) =
      merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs d.val (by omega) := by
  rcases d with ⟨dv, hdv⟩
  cases dv with
  | zero => rfl
  | succ d' => rfl

/-- Unique `(cW, locW, sW)` emitting the `-7` `TAG_MSG` write for `(cDst, w)`. -/
private def msgWriterLoc (cDst : Fin 22) (w : Fin 16) : Fin 22 × Fin 64 × Fin 32 :=
  let cW : Fin 22 := if cDst.val ≤ 2 then ⟨0, by decide⟩ else ⟨cDst.val - 1, by omega⟩
  let locW : Fin 64 :=
    if cDst.val = 0 ∨ (cDst.val = 1 ∧ w.val < 8) then ⟨60 + w.val % 8 / 2, by omega⟩
    else ⟨56 + w.val % 8 / 2, by omega⟩
  let sW : Fin 32 :=
    if cDst.val = 1 then (if w.val % 2 = 0 then ⟨17, by decide⟩ else ⟨18, by decide⟩)
    else if w.val < 8 then (if w.val % 2 = 0 then ⟨19, by decide⟩ else ⟨14, by decide⟩)
    else (if w.val % 2 = 0 then ⟨21, by decide⟩ else ⟨15, by decide⟩)
  (cW, locW, sW)

/-- Helper for `activeSlot_msg_writer_iff` on Fin rows (`56 ≤ loc < 60`). -/
private theorem activeSlot_msg_writer_iff_fin {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (hF : loc.val < 60) (s : Fin 32)
    (hs_msg : s.val = 14 ∨ s.val = 15 ∨ s.val = 17 ∨ s.val = 18 ∨ s.val = 19 ∨ s.val = 21) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 →
      ∃ (cDst : Fin 22) (w : Fin 16),
        (c, loc, s) = msgWriterLoc cDst w ∧
        p = (-(Fp.ofNat 7), enc4T TAG_MSG (Fp.ofNat cDst.val) (Fp.ofNat w.val)
                               (Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst w))) := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc' := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc'
  have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
  have hR71 : rc.r7 = 1 := by dsimp [rc]; rw [hloc'.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ loc.val), ofBool, ite_true]
  have htagM : TAG_XOR6 + (1 : Fp) * Fp.ofNat 3 = TAG_MSG := by decide
  have h0_sub_7 : (0 : Fp) - Fp.ofNat 7 = -(Fp.ofNat 7) := by
    have h2 : ((0 : Fp) - Fp.ofNat 7) + Fp.ofNat 7 = -(Fp.ofNat 7) + Fp.ofNat 7 := by
      rw [sub_add_cancel, add_comm, add_neg_cancel]
    have h3 := congrArg (fun x => x - Fp.ofNat 7) h2
    rw [add_sub_cancel, add_sub_cancel] at h3; exact h3
  have hx2_eq : rc.x ⟨2, by decide⟩ = Fp.ofBool (decide (60 ≤ loc.val)) := by
    dsimp only [rc, evalRowCoordsV2]; rw [rowBits_lo cF loc 2 (by decide)]
    unfold locBits; congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; omega
  have hI2 : rc.i2_2 = Fp.ofNat (2 * (loc.val % 4)) := hloc'.2.2.2.2.2.2.2.2.2.2.1
  have hImx : rc.imx = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dite_eq_right hG]
  have hImy : rc.imy = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dite_eq_right hG]
  have hCVal : rc.cVal = Fp.ofNat c.val := hcomp.2.2.2.2.2.2.2.2
  let i2 := loc.val - 56
  have hi2_mod : loc.val % 4 = i2 := by dsimp [i2]; omega
  have hFin1 : rc.isFin = 1 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ loc.val ∧ loc.val < 60), ofBool, ite_true]
  have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  have hx20 : rc.x ⟨2, by decide⟩ = 0 := by rw [hx2_eq]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
  intro _ hn0
  change (m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s).1 ≠ 0 at hn0
  change ∃ cDst w, (c, loc, s) = msgWriterLoc cDst w ∧
    m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s = _
  have hfin_mux_aux : ∀ (hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20)),
      let d : Fin 20 := if h : c.val = 0 then ⟨0, by decide⟩ else ⟨c.val - 1, by omega⟩
      let cDst : Fin 22 := ⟨d.val + 2, by omega⟩
      (if d.val = 0 then (⟨0, by decide⟩ : Fin 22) else ⟨d.val + 1, by omega⟩) = c ∧
      (if cDst.val ≤ 2 then (⟨0, by decide⟩ : Fin 22) else ⟨cDst.val - 1, by omega⟩) = c ∧
      Fp.ofNat c.val + (1 + rc.isC0) = Fp.ofNat cDst.val ∧
      (if h : c.val = 0 then dirs ⟨0, by decide⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩ else false) = dirs d ∧
      ∀ k : Fin 8, (if h : c.val = 0 then sibs ⟨0, by decide⟩ k else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ k else 0) = sibs d k := by
    intro hfm d cDst
    by_cases hc0 : c.val = 0
    · have hd0 : d = ⟨0, by decide⟩ := by dsimp [d]; rw [dite_eq_left hc0]
      have hdv : d.val = 0 := by rw [hd0]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ite_eq_left hdv]; exact Fin.ext hc0.symm
      · have hle : cDst.val ≤ 2 := by dsimp [cDst]; omega
        rw [ite_eq_left hle]; exact Fin.ext hc0.symm
      · dsimp only [rc, cDst]; rw [hcomp.2.2.2.1, hdv]; simp only [cF, hc0, decide_true, ofBool, ite_true]; decide
      · rw [dite_eq_left hc0, hd0]
      · intro k; rw [dite_eq_left hc0, hd0]
    · have h220 : 2 ≤ c.val ∧ c.val ≤ 20 := by omega
      have hd1 : d = ⟨c.val - 1, by omega⟩ := by dsimp [d]; rw [dite_eq_right hc0]
      have hdv : d.val = c.val - 1 := by rw [hd1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ite_eq_right (by omega : ¬ d.val = 0)]; ext; dsimp only; omega
      · rw [ite_eq_right (by dsimp [cDst]; omega : ¬ cDst.val ≤ 2)]; ext; dsimp [cDst]; omega
      · dsimp only [rc, cDst]; rw [hcomp.2.2.2.1, hdv]
        simp only [cF, hc0, decide_false, ofBool, Bool.false_eq_true, ite_false, add_zero]
        rw [show (1 : Fp) = Fp.ofNat 1 from rfl, ← ofNat_add]; congr 1; omega
      · rw [dite_eq_right hc0, dite_eq_left h220, hd1]
      · intro k; rw [dite_eq_right hc0, dite_eq_left h220, hd1]
  rcases hs_msg with hs | hs | hs | hs | hs | hs
  · -- s = 14 (leftO)
    have hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20) := by
      apply Classical.byContradiction; intro hnot
      have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
      unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0
      simp only [hIsG0, hFM0, h600, mul_zero, zero_mul, add_zero, sub_self] at hn0; exact absurd rfl hn0
    let d : Fin 20 := if h : c.val = 0 then ⟨0, by decide⟩ else ⟨c.val - 1, by omega⟩
    let cDst : Fin 22 := ⟨d.val + 2, by omega⟩
    let w : Fin 16 := ⟨1 + 2 * i2, by omega⟩
    obtain ⟨hcSrc, hcW, hCDel, hdirEq, hsibEq⟩ := hfin_mux_aux hfm
    have hFM1 : rc.isFinMuxComp = 1 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_true hfm, ofBool, ite_true]
    refine ⟨cDst, w, ?_, ?_⟩
    · unfold msgWriterLoc; dsimp only [w]
      have hne0 : ¬ (cDst.val = 0) := by dsimp [cDst]; omega
      have hne1 : ¬ (cDst.val = 1) := by dsimp [cDst]; omega
      simp only [hne0, hne1, false_and, or_self, show 1 + 2 * i2 < 8 by omega, show ¬ ((1 + 2 * i2) % 2 = 0) by omega, ite_true, ite_false]
      exact Prod.ext hcW.symm (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin1, h600, hFM1, hx20, hCVal, hI2, hi2_mod]
      simp only [sub_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add, h0_sub_7]
      rw [hCDel, show (1 : Fp) + Fp.ofNat (2 * i2) = Fp.ofNat (1 + 2 * i2) from (ofNat_add 1 (2 * i2)).symm]
      congr 1; unfold enc4T; congr 2
      have hcol42 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨42, by decide⟩ =
          Fp.ofNat (if dirs d then sibs d ⟨1 + 2 * i2, by omega⟩
                    else merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs d.val (by omega) ⟨1 + 2 * i2, by omega⟩) := by
        have h42 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨42, by decide⟩ =
            Fp.ofNat (if decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = true then
              (if (if h : c.val = 0 then dirs ⟨0, by decide⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩ else false) = true
               then (if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨1 + 2 * i2, by omega⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨1 + 2 * i2, by omega⟩ else 0)
               else xor32 (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩)
                          (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨9 + 2 * i2, by omega⟩))
              else 0) := by
          dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
        have h9 : (⟨9 + 2 * i2, by omega⟩ : Fin 16) = ⟨(1 + 2 * i2) + 8, by omega⟩ := by ext; dsimp only; omega
        have hco := compMsgBlock_merkle_out sk noteRand dirs sibs d
        dsimp only at hco; rw [hcSrc] at hco
        have hout := congrFun ((blake3Compress_eq_epoch14 (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val)).symm.trans hco) ⟨1 + 2 * i2, by omega⟩
        dsimp only at hout
        rw [h42, decide_eq_true hfm, ite_eq_left rfl, hdirEq, hsibEq ⟨1 + 2 * i2, by omega⟩, h9, hout]
      rw [hcol42]; congr 1
      unfold compMsgBlock swap8 concat8; dsimp only [cDst, w]
      simp only [show ¬ (d.val + 2 = 0) by omega, show ¬ (d.val + 2 = 1) by omega, ite_false]
      have hdEq : (⟨d.val + 2 - 2, by omega⟩ : Fin 20) = d := by ext; dsimp only; omega
      rw [hdEq]; cases dirs d <;> simp [show (1 + 2 * i2) < 8 by omega]
  · -- s = 15 (rightO)
    have hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20) := by
      apply Classical.byContradiction; intro hnot
      have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
      unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0
      simp only [hIsG0, hFM0, h600, mul_zero, zero_mul, add_zero, sub_self] at hn0; exact absurd rfl hn0
    let d : Fin 20 := if h : c.val = 0 then ⟨0, by decide⟩ else ⟨c.val - 1, by omega⟩
    let cDst : Fin 22 := ⟨d.val + 2, by omega⟩
    let w : Fin 16 := ⟨9 + 2 * i2, by omega⟩
    obtain ⟨hcSrc, hcW, hCDel, hdirEq, hsibEq⟩ := hfin_mux_aux hfm
    have hFM1 : rc.isFinMuxComp = 1 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_true hfm, ofBool, ite_true]
    refine ⟨cDst, w, ?_, ?_⟩
    · unfold msgWriterLoc; dsimp only [w]
      have hne0 : ¬ (cDst.val = 0) := by dsimp [cDst]; omega
      have hne1 : ¬ (cDst.val = 1) := by dsimp [cDst]; omega
      simp only [hne0, hne1, false_and, or_self, show ¬ (9 + 2 * i2 < 8) by omega, show ¬ ((9 + 2 * i2) % 2 = 0) by omega, ite_false]
      exact Prod.ext hcW.symm (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin1, h600, hFM1, hx20, hCVal, hI2, hi2_mod]
      simp only [sub_zero, one_mul, zero_mul, mul_zero, add_zero, zero_add, h0_sub_7]
      rw [hCDel, ← ofNat_add]
      congr 1; unfold enc4T; congr 2
      have hcol43 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨43, by decide⟩ =
          Fp.ofNat (if dirs d then merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs d.val (by omega) ⟨1 + 2 * i2, by omega⟩
                    else sibs d ⟨1 + 2 * i2, by omega⟩) := by
        have h43 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨43, by decide⟩ =
            Fp.ofNat (if decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = true then
              (if (if h : c.val = 0 then dirs ⟨0, by decide⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩ else false) = true
               then xor32 (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨1 + 2 * i2, by omega⟩)
                          (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨9 + 2 * i2, by omega⟩)
               else (if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨1 + 2 * i2, by omega⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨1 + 2 * i2, by omega⟩ else 0))
              else 0) := by
          dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
        have h9 : (⟨9 + 2 * i2, by omega⟩ : Fin 16) = ⟨(1 + 2 * i2) + 8, by omega⟩ := by ext; dsimp only; omega
        have hco := compMsgBlock_merkle_out sk noteRand dirs sibs d
        dsimp only at hco; rw [hcSrc] at hco
        have hout := congrFun ((blake3Compress_eq_epoch14 (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val)).symm.trans hco) ⟨1 + 2 * i2, by omega⟩
        dsimp only at hout
        rw [h43, decide_eq_true hfm, ite_eq_left rfl, hdirEq, hsibEq ⟨1 + 2 * i2, by omega⟩, h9, hout]
      rw [hcol43]; congr 1
      unfold compMsgBlock swap8 concat8; dsimp only [cDst, w]
      simp only [show ¬ (d.val + 2 = 0) by omega, show ¬ (d.val + 2 = 1) by omega, ite_false]
      have hdEq : (⟨d.val + 2 - 2, by omega⟩ : Fin 20) = d := by ext; dsimp only; omega
      rw [hdEq]; cases dirs d <;> simp [show ¬ (9 + 2 * i2 < 8) by omega, show 9 + 2 * i2 - 8 = 1 + 2 * i2 by omega]
  · -- s = 17 (`c = 0` cmE → `cDst = 1`, `w = 8 + 2*i2`)
    have hc0 : c.val = 0 := by
      apply Classical.byContradiction; intro hnot
      have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hcomp.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
      unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0
      simp only [hIsG0, hC00, mul_zero, zero_mul, sub_self] at hn0; exact absurd rfl hn0
    have hC01 : rc.isC0 = 1 := by dsimp [rc]; rw [hcomp.2.2.2.1]; simp only [cF, decide_eq_true hc0, ofBool, ite_true]
    let w : Fin 16 := ⟨8 + 2 * i2, by omega⟩
    refine ⟨⟨1, by decide⟩, w, ?_, ?_⟩
    · unfold msgWriterLoc; dsimp only [w]
      simp only [show ¬ ((1 : Nat) = 0) by decide, show ¬ (8 + 2 * i2 < 8) by omega, and_false, or_self,
                 show (8 + 2 * i2) % 2 = 0 by omega, ite_true, ite_false]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hC01, hx20, hI2, hi2_mod]
      simp only [sub_zero, one_mul, zero_mul, mul_zero, zero_add, h0_sub_7, ← ofNat_add]
      congr 1; unfold enc4T; congr 2
      have hcol44 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨44, by decide⟩ =
          Fp.ofNat (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM ⟨2 * i2, by omega⟩) := by
        dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]
        have hcEq : c = ⟨0, by decide⟩ := Fin.ext hc0
        have h8 : (⟨8 + 2 * i2, by omega⟩ : Fin 16) = ⟨2 * i2 + 8, by omega⟩ := by ext; dsimp only; omega
        have hout := congrFun (blake3Compress_eq_epoch14 (concat8 sk noteRand) FLAG_CM).symm ⟨2 * i2, by omega⟩
        dsimp only; rw [ite_eq_left hc0, hcEq, h8]; exact congrArg Fp.ofNat hout
      rw [hcol44]; congr 1
      unfold compMsgBlock concat8; dsimp only [w]
      simp only [show ¬ ((1 : Nat) = 0) by decide, ite_false, ite_true, show ¬ (8 + 2 * i2 < 8) by omega, dite_false]
      congr 1; congr 1; congr 1; ext; dsimp only; omega
  · -- s = 18 (`c = 0` cmO → `cDst = 1`, `w = 9 + 2*i2`)
    have hc0 : c.val = 0 := by
      apply Classical.byContradiction; intro hnot
      have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hcomp.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
      unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0
      simp only [hIsG0, hC00, mul_zero, zero_mul, sub_self] at hn0; exact absurd rfl hn0
    have hC01 : rc.isC0 = 1 := by dsimp [rc]; rw [hcomp.2.2.2.1]; simp only [cF, decide_eq_true hc0, ofBool, ite_true]
    let w : Fin 16 := ⟨9 + 2 * i2, by omega⟩
    refine ⟨⟨1, by decide⟩, w, ?_, ?_⟩
    · unfold msgWriterLoc; dsimp only [w]
      simp only [show ¬ ((1 : Nat) = 0) by decide, show ¬ (9 + 2 * i2 < 8) by omega, and_false, or_self,
                 show ¬ ((9 + 2 * i2) % 2 = 0) by omega, ite_true, ite_false]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hC01, hx20, hI2, hi2_mod]
      simp only [sub_zero, one_mul, zero_mul, mul_zero, zero_add, h0_sub_7]
      rw [show Fp.ofNat 8 + 1 + Fp.ofNat (2 * i2) = Fp.ofNat (9 + 2 * i2) by
        rw [show (1 : Fp) = Fp.ofNat 1 from rfl, ← ofNat_add, ← ofNat_add]]
      congr 1; unfold enc4T; congr 2
      have hcol52 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨52, by decide⟩ =
          Fp.ofNat (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM ⟨1 + 2 * i2, by omega⟩) := by
        dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]
        have hcEq : c = ⟨0, by decide⟩ := Fin.ext hc0
        have h9 : (⟨9 + 2 * i2, by omega⟩ : Fin 16) = ⟨(1 + 2 * i2) + 8, by omega⟩ := by ext; dsimp only; omega
        have hout := congrFun (blake3Compress_eq_epoch14 (concat8 sk noteRand) FLAG_CM).symm ⟨1 + 2 * i2, by omega⟩
        dsimp only; rw [ite_eq_left hc0, hcEq, h9]; exact congrArg Fp.ofNat hout
      rw [hcol52]; congr 1
      unfold compMsgBlock concat8; dsimp only [w]
      simp only [show ¬ ((1 : Nat) = 0) by decide, ite_false, ite_true, show ¬ (9 + 2 * i2 < 8) by omega, dite_false]
      congr 1; congr 1; congr 1; ext; dsimp only; omega
  · -- s = 19 (leftE)
    have hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20) := by
      apply Classical.byContradiction; intro hnot
      have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
      unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0
      simp only [hIsG0, hFM0, h600, mul_zero, zero_mul, add_zero, sub_self] at hn0; exact absurd rfl hn0
    let d : Fin 20 := if h : c.val = 0 then ⟨0, by decide⟩ else ⟨c.val - 1, by omega⟩
    let cDst : Fin 22 := ⟨d.val + 2, by omega⟩
    let w : Fin 16 := ⟨2 * i2, by omega⟩
    obtain ⟨hcSrc, hcW, hCDel, hdirEq, hsibEq⟩ := hfin_mux_aux hfm
    have hFM1 : rc.isFinMuxComp = 1 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_true hfm, ofBool, ite_true]
    refine ⟨cDst, w, ?_, ?_⟩
    · unfold msgWriterLoc; dsimp only [w]
      have hne0 : ¬ (cDst.val = 0) := by dsimp [cDst]; omega
      have hne1 : ¬ (cDst.val = 1) := by dsimp [cDst]; omega
      simp only [hne0, hne1, false_and, or_self, show 2 * i2 < 8 by omega, show (2 * i2) % 2 = 0 by omega, ite_true, ite_false]
      exact Prod.ext hcW.symm (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin1, h600, hFM1, hx20, hCVal, hImx, hI2, hi2_mod]
      simp only [sub_zero, one_mul, mul_zero, add_zero, zero_add, h0_sub_7]
      rw [hCDel]
      congr 1; unfold enc4T; congr 2
      have hcol57 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨57, by decide⟩ =
          Fp.ofNat (if dirs d then sibs d ⟨2 * i2, by omega⟩
                    else merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs d.val (by omega) ⟨2 * i2, by omega⟩) := by
        have h57 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨57, by decide⟩ =
            Fp.ofNat (if decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = true then
              (if (if h : c.val = 0 then dirs ⟨0, by decide⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩ else false) = true
               then (if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨2 * i2, by omega⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨2 * i2, by omega⟩ else 0)
               else xor32 (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩)
                          (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨8 + 2 * i2, by omega⟩))
              else 0) := by
          dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
        have h8 : (⟨8 + 2 * i2, by omega⟩ : Fin 16) = ⟨2 * i2 + 8, by omega⟩ := by ext; dsimp only; omega
        have hco := compMsgBlock_merkle_out sk noteRand dirs sibs d
        dsimp only at hco; rw [hcSrc] at hco
        have hout := congrFun ((blake3Compress_eq_epoch14 (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val)).symm.trans hco) ⟨2 * i2, by omega⟩
        dsimp only at hout
        rw [h57, decide_eq_true hfm, ite_eq_left rfl, hdirEq, hsibEq ⟨2 * i2, by omega⟩, h8, hout]
      rw [hcol57]; congr 1
      unfold compMsgBlock swap8 concat8; dsimp only [cDst, w]
      simp only [show ¬ (d.val + 2 = 0) by omega, show ¬ (d.val + 2 = 1) by omega, ite_false]
      have hdEq : (⟨d.val + 2 - 2, by omega⟩ : Fin 20) = d := by ext; dsimp only; omega
      rw [hdEq]; cases dirs d <;> simp [show 2 * i2 < 8 by omega]
  · -- s = 21 (rightE)
    have hfm : c.val = 0 ∨ (2 ≤ c.val ∧ c.val ≤ 20) := by
      apply Classical.byContradiction; intro hnot
      have hFM0 : rc.isFinMuxComp = 0 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
      unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0
      simp only [hIsG0, hFM0, h600, mul_zero, zero_mul, add_zero, sub_self] at hn0; exact absurd rfl hn0
    let d : Fin 20 := if h : c.val = 0 then ⟨0, by decide⟩ else ⟨c.val - 1, by omega⟩
    let cDst : Fin 22 := ⟨d.val + 2, by omega⟩
    let w : Fin 16 := ⟨8 + 2 * i2, by omega⟩
    obtain ⟨hcSrc, hcW, hCDel, hdirEq, hsibEq⟩ := hfin_mux_aux hfm
    have hFM1 : rc.isFinMuxComp = 1 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_true hfm, ofBool, ite_true]
    refine ⟨cDst, w, ?_, ?_⟩
    · unfold msgWriterLoc; dsimp only [w]
      have hne0 : ¬ (cDst.val = 0) := by dsimp [cDst]; omega
      have hne1 : ¬ (cDst.val = 1) := by dsimp [cDst]; omega
      simp only [hne0, hne1, false_and, or_self, show ¬ (8 + 2 * i2 < 8) by omega, show (8 + 2 * i2) % 2 = 0 by omega, ite_true, ite_false]
      exact Prod.ext hcW.symm (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin1, h600, hFM1, hx20, hCVal, hImy, hI2, hi2_mod]
      simp only [sub_zero, one_mul, mul_zero, add_zero, zero_add, h0_sub_7, ← ofNat_add]
      rw [hCDel]
      congr 1; unfold enc4T; congr 2
      have hcol58 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨58, by decide⟩ =
          Fp.ofNat (if dirs d then merkleClimbM2 (blake3Compress BLAKE3_IV (concat8 sk noteRand) 0 64 FLAG_CM) dirs sibs d.val (by omega) ⟨2 * i2, by omega⟩
                    else sibs d ⟨2 * i2, by omega⟩) := by
        have h58 : buildM2V2ActiveRow sk noteRand dirs sibs c loc ⟨58, by decide⟩ =
            Fp.ofNat (if decide (c.val = 0 ∨ 2 ≤ c.val ∧ c.val ≤ 20) = true then
              (if (if h : c.val = 0 then dirs ⟨0, by decide⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then dirs ⟨c.val - 1, by omega⟩ else false) = true
               then xor32 (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨2 * i2, by omega⟩)
                          (blake3EpochState (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val) 14 ⟨8 + 2 * i2, by omega⟩)
               else (if h : c.val = 0 then sibs ⟨0, by decide⟩ ⟨2 * i2, by omega⟩ else if h2 : 2 ≤ c.val ∧ c.val ≤ 20 then sibs ⟨c.val - 1, by omega⟩ ⟨2 * i2, by omega⟩ else 0))
              else 0) := by
          dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_left hF]; rfl
        have h8 : (⟨8 + 2 * i2, by omega⟩ : Fin 16) = ⟨2 * i2 + 8, by omega⟩ := by ext; dsimp only; omega
        have hco := compMsgBlock_merkle_out sk noteRand dirs sibs d
        dsimp only at hco; rw [hcSrc] at hco
        have hout := congrFun ((blake3Compress_eq_epoch14 (compMsgBlock sk noteRand dirs sibs c) (compFlags c.val)).symm.trans hco) ⟨2 * i2, by omega⟩
        dsimp only at hout
        rw [h58, decide_eq_true hfm, ite_eq_left rfl, hdirEq, hsibEq ⟨2 * i2, by omega⟩, h8, hout]
      rw [hcol58]; congr 1
      unfold compMsgBlock swap8 concat8; dsimp only [cDst, w]
      simp only [show ¬ (d.val + 2 = 0) by omega, show ¬ (d.val + 2 = 1) by omega, ite_false]
      have hdEq : (⟨d.val + 2 - 2, by omega⟩ : Fin 20) = d := by ext; dsimp only; omega
      rw [hdEq]; cases dirs d <;> simp [show ¬ (8 + 2 * i2 < 8) by omega, show 8 + 2 * i2 - 8 = 2 * i2 by omega]

/-- Helper for `activeSlot_msg_writer_iff` on rows `60..63`. -/
private theorem activeSlot_msg_writer_iff_60_63 {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (hF : ¬ loc.val < 60) (s : Fin 32)
    (hs_msg : s.val = 14 ∨ s.val = 15 ∨ s.val = 17 ∨ s.val = 18 ∨ s.val = 19 ∨ s.val = 21) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 →
      ∃ (cDst : Fin 22) (w : Fin 16),
        (c, loc, s) = msgWriterLoc cDst w ∧
        p = (-(Fp.ofNat 7), enc4T TAG_MSG (Fp.ofNat cDst.val) (Fp.ofNat w.val)
                               (Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst w))) := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hcomp := evalRowCoordsV2_comp cF loc
  have hloc' := evalRowCoordsV2_local cF loc
  dsimp only at hcomp hloc'
  have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false hG, ofBool, Bool.false_eq_true, ite_false]
  have hR71 : rc.r7 = 1 := by dsimp [rc]; rw [hloc'.2.2.2.1]; simp only [decide_eq_true (by omega : 56 ≤ loc.val), ofBool, ite_true]
  have htagM : TAG_XOR6 + (1 : Fp) * Fp.ofNat 3 = TAG_MSG := by decide
  have h0_sub_7 : (0 : Fp) - Fp.ofNat 7 = -(Fp.ofNat 7) := by
    have h2 : ((0 : Fp) - Fp.ofNat 7) + Fp.ofNat 7 = -(Fp.ofNat 7) + Fp.ofNat 7 := by
      rw [sub_add_cancel, add_comm, add_neg_cancel]
    have h3 := congrArg (fun x => x - Fp.ofNat 7) h2
    rw [add_sub_cancel, add_sub_cancel] at h3; exact h3
  have hx2_eq : rc.x ⟨2, by decide⟩ = Fp.ofBool (decide (60 ≤ loc.val)) := by
    dsimp only [rc, evalRowCoordsV2]; rw [rowBits_lo cF loc 2 (by decide)]
    unfold locBits; congr 1; apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, decide_eq_true_eq]; omega
  have hI2 : rc.i2_2 = Fp.ofNat (2 * (loc.val % 4)) := hloc'.2.2.2.2.2.2.2.2.2.2.1
  have hImx : rc.imx = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dite_eq_right hG]
  have hImy : rc.imy = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dite_eq_right hG]
  have hCVal : rc.cVal = Fp.ofNat c.val := hcomp.2.2.2.2.2.2.2.2
  let i2 := loc.val - 60
  have hi2_mod : loc.val % 4 = i2 := by dsimp [i2]; omega
  have hFin0 : rc.isFin = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc.val ∧ loc.val < 60)), ofBool, Bool.false_eq_true, ite_false]
  have h601 : rc.is60_63 = 1 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_true (by omega : 60 ≤ loc.val), ofBool, ite_true]
  have hx21 : rc.x ⟨2, by decide⟩ = 1 := by rw [hx2_eq]; simp only [decide_eq_true (by omega : 60 ≤ loc.val), ofBool, ite_true]
  intro _ hn0
  change (m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s).1 ≠ 0 at hn0
  change ∃ cDst w, (c, loc, s) = msgWriterLoc cDst w ∧
    m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s = _
  have hc0 : c.val = 0 := by
    apply Classical.byContradiction; intro hnot
    have hC00 : rc.isC0 = 0 := by dsimp [rc]; rw [hcomp.2.2.2.1]; simp only [cF, decide_eq_false hnot, ofBool, Bool.false_eq_true, ite_false]
    rcases hs_msg with hs | hs | hs | hs | hs | hs <;>
      (unfold m2V2ActiveSlot at hn0; rw [hs] at hn0; dsimp only at hn0;
       simp only [hIsG0, hFin0, hC00, mul_zero, zero_mul, add_zero, sub_self] at hn0; exact absurd rfl hn0)
  have hC01 : rc.isC0 = 1 := by dsimp [rc]; rw [hcomp.2.2.2.1]; simp only [cF, decide_eq_true hc0, ofBool, ite_true]
  rcases hs_msg with hs | hs | hs | hs | hs | hs
  · refine ⟨⟨0, by decide⟩, ⟨1 + 2 * i2, by omega⟩, ?_, ?_⟩
    · unfold msgWriterLoc; simp only [ite_true, show ¬ ((0 : Nat) = 1) by decide, ite_false, show 1 + 2 * i2 < 8 by omega, show ¬ ((1 + 2 * i2) % 2 = 0) by omega]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin0, h601, hC01, hx21, hCVal, hc0, hI2, hi2_mod]
      simp only [sub_self, one_mul, zero_mul, mul_zero, add_zero, zero_add, h0_sub_7]
      rw [show (1 : Fp) + Fp.ofNat (2 * i2) = Fp.ofNat (1 + 2 * i2) from (ofNat_add 1 (2 * i2)).symm]
      congr 1; unfold enc4T; congr 2
      dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]
      unfold compMsgBlock concat8; simp only [ite_true, show 1 + 2 * i2 < 8 by omega]; rfl
  · refine ⟨⟨0, by decide⟩, ⟨9 + 2 * i2, by omega⟩, ?_, ?_⟩
    · unfold msgWriterLoc; simp only [show ¬ ((0 : Nat) = 1) by decide, ite_false, show ¬ (9 + 2 * i2 < 8) by omega, show ¬ ((9 + 2 * i2) % 2 = 0) by omega]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin0, h601, hC01, hx21, hCVal, hc0, hI2, hi2_mod]
      simp only [sub_self, one_mul, zero_mul, mul_zero, add_zero, zero_add, h0_sub_7, ← ofNat_add]
      congr 1; unfold enc4T; congr 2
      dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]
      unfold compMsgBlock concat8; simp only [ite_true, show ¬ (9 + 2 * i2 < 8) by omega, show 9 + 2 * i2 - 8 = 1 + 2 * i2 by omega]; rfl
  · refine ⟨⟨1, by decide⟩, ⟨2 * i2, by omega⟩, ?_, ?_⟩
    · unfold msgWriterLoc; simp only [show ¬ ((1 : Nat) = 0) by decide, show 2 * i2 < 8 by omega, show (2 * i2) % 2 = 0 by omega, ite_true, and_self, or_true]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hC01, hx21, hI2, hi2_mod]
      simp only [sub_self, one_mul, zero_mul, mul_zero, zero_add, h0_sub_7]
      congr 1; unfold enc4T; congr 2
      dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]
      unfold compMsgBlock concat8; simp only [show ¬ ((1 : Nat) = 0) by decide, ite_false, ite_true, show 2 * i2 < 8 by omega]; rfl
  · refine ⟨⟨1, by decide⟩, ⟨1 + 2 * i2, by omega⟩, ?_, ?_⟩
    · unfold msgWriterLoc; simp only [show ¬ ((1 : Nat) = 0) by decide, show 1 + 2 * i2 < 8 by omega, show ¬ ((1 + 2 * i2) % 2 = 0) by omega, ite_true, ite_false, and_self, or_true]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hC01, hx21, hI2, hi2_mod]
      simp only [sub_self, one_mul, zero_mul, mul_zero, zero_add, h0_sub_7]
      rw [show (1 : Fp) + Fp.ofNat (2 * i2) = Fp.ofNat (1 + 2 * i2) from (ofNat_add 1 (2 * i2)).symm]
      congr 1; unfold enc4T; congr 2
      dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]
      unfold compMsgBlock concat8; simp only [show ¬ ((1 : Nat) = 0) by decide, ite_false, ite_true, show 1 + 2 * i2 < 8 by omega]; rfl
  · refine ⟨⟨0, by decide⟩, ⟨2 * i2, by omega⟩, ?_, ?_⟩
    · unfold msgWriterLoc; simp only [ite_true, show ¬ ((0 : Nat) = 1) by decide, ite_false, show 2 * i2 < 8 by omega, show (2 * i2) % 2 = 0 by omega]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin0, h601, hC01, hx21, hCVal, hc0, hImx, hI2, hi2_mod]
      simp only [sub_self, one_mul, zero_mul, mul_zero, add_zero, zero_add, h0_sub_7]
      congr 1; unfold enc4T; congr 2
      dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]
      unfold compMsgBlock concat8; simp only [ite_true, show 2 * i2 < 8 by omega]; rfl
  · refine ⟨⟨0, by decide⟩, ⟨8 + 2 * i2, by omega⟩, ?_, ?_⟩
    · unfold msgWriterLoc; simp only [ite_true, show ¬ ((0 : Nat) = 1) by decide, ite_false, show ¬ (8 + 2 * i2 < 8) by omega, show (8 + 2 * i2) % 2 = 0 by omega]
      refine Prod.ext (Fin.ext hc0) (Prod.ext (by ext; dsimp [i2]; omega) (Fin.ext hs))
    · unfold m2V2ActiveSlot; rw [hs]; dsimp only
      rw [hIsG0, hR71, hFin0, h601, hC01, hx21, hCVal, hc0, hImy, hI2, hi2_mod]
      simp only [sub_self, one_mul, zero_mul, mul_zero, add_zero, zero_add, h0_sub_7, ← ofNat_add]
      congr 1; unfold enc4T; congr 2
      dsimp only [buildM2V2ActiveRow]; rw [dite_eq_right hG, dite_eq_right hF, ite_eq_left hc0]
      unfold compMsgBlock concat8; simp only [ite_true, show ¬ (8 + 2 * i2 < 8) by omega, show 8 + 2 * i2 - 8 = 2 * i2 by omega]; rfl

/-- Exact classification of every `TAG_MSG` writer slot (`56 ≤ loc < 64`) on `buildM2V2ActiveRow`! -/
private theorem activeSlot_msg_writer_iff {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (c : Fin 22) (loc : Fin 64) (hG : ¬ loc.val < 56) (s : Fin 32) :
    let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc)))
                            (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s
    p.1 ≠ 0 → p.2.1 = TAG_MSG →
      ∃ (cDst : Fin 22) (w : Fin 16),
        (c, loc, s) = msgWriterLoc cDst w ∧
        p = (-(Fp.ofNat 7), enc4T TAG_MSG (Fp.ofNat cDst.val) (Fp.ofNat w.val)
                               (Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst w))) := by
  let cF : Fin 32 := ⟨c.val, by omega⟩
  let rc := evalRowCoordsV2 (rowBits (mkRow cF loc))
  have hloc' := evalRowCoordsV2_local cF loc
  dsimp only at hloc'
  have hx6_neM : TAG_XOR6 ≠ TAG_MSG := by decide
  have hS_neM : TAG_STATE ≠ TAG_MSG := by decide
  intro _ hn0 htg
  change (m2V2ActiveSlot rc (buildM2V2ActiveRow sk noteRand dirs sibs c loc) s).2.1 = TAG_MSG at htg
  have hs_msg : s.val = 14 ∨ s.val = 15 ∨ s.val = 17 ∨ s.val = 18 ∨ s.val = 19 ∨ s.val = 21 := by
    rcases s with ⟨sv, hsv⟩
    match sv with
    | 14 => exact Or.inl rfl
    | 15 => exact Or.inr (Or.inl rfl)
    | 17 => exact Or.inr (Or.inr (Or.inl rfl))
    | 18 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 19 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 21 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | 0 | 4 | 8 | 12 | 16 | 20 | 24 | 28 =>
      simp only [m2V2ActiveSlot, enc4T] at htg
      by_cases h60 : 60 ≤ loc.val
      · have h601 : rc.is60_63 = 1 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_true h60, ofBool, ite_true]
        rw [h601] at htg; exact absurd htg (by decide)
      · have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false h60, ofBool, Bool.false_eq_true, ite_false]
        rw [h600] at htg; exact absurd htg (by decide)
    | 1 | 2 | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 13 =>
      simp only [m2V2ActiveSlot] at htg; exact absurd htg hx6_neM
    | 22 | 23 | 25 | 26 | 27 | 29 | 30 | 31 =>
      simp only [m2V2ActiveSlot] at htg; exact absurd htg hS_neM
    | _ + 32 => omega
  by_cases hF : loc.val < 60
  · exact activeSlot_msg_writer_iff_fin c loc hG hF s hs_msg hn0
  · exact activeSlot_msg_writer_iff_60_63 c loc hG hF s hs_msg hn0

private def msgWriterLoc_inv (t : Fin 22 × Fin 64 × Fin 32) : Fin 22 × Fin 16 :=
  let cW := t.1; let locW := t.2.1; let sW := t.2.2
  if sW.val = 17 ∨ sW.val = 18 then
    (⟨1, by decide⟩,
     ⟨((if locW.val < 60 then 8 else 0) + 2 * (locW.val % 4) + (if sW.val = 18 then 1 else 0)) % 16,
      Nat.mod_lt _ (by decide)⟩)
  else if 60 ≤ locW.val then
    (⟨0, by decide⟩,
     ⟨((if sW.val = 15 ∨ sW.val = 21 then 8 else 0) + 2 * (locW.val % 4) + (if sW.val = 14 ∨ sW.val = 15 then 1 else 0)) % 16,
      Nat.mod_lt _ (by decide)⟩)
  else
    (⟨(if cW.val = 0 then 2 else cW.val + 1) % 22, Nat.mod_lt _ (by decide)⟩,
     ⟨((if sW.val = 15 ∨ sW.val = 21 then 8 else 0) + 2 * (locW.val % 4) + (if sW.val = 14 ∨ sW.val = 15 then 1 else 0)) % 16,
      Nat.mod_lt _ (by decide)⟩)

private theorem msgWriterLoc_left_inv :
    ∀ (cDst : Fin 22) (w : Fin 16), msgWriterLoc_inv (msgWriterLoc cDst w) = (cDst, w) := by
  decide

private theorem msgWriterLoc_props :
    ∀ (cDst : Fin 22) (w : Fin 16),
      let loc3 := msgWriterLoc cDst w
      56 ≤ loc3.2.1.val ∧
      (loc3.2.2.val = 14 ∨ loc3.2.2.val = 15 ∨ loc3.2.2.val = 17 ∨ loc3.2.2.val = 18 ∨ loc3.2.2.val = 19 ∨ loc3.2.2.val = 21) ∧
      ((loc3.1.val = 0 ∧ 60 ≤ loc3.2.1.val ∧ (loc3.2.2.val = 14 ∨ loc3.2.2.val = 15 ∨ loc3.2.2.val = 19 ∨ loc3.2.2.val = 21)) ∨
       (loc3.1.val = 0 ∧ (loc3.2.2.val = 17 ∨ loc3.2.2.val = 18)) ∨
       ((loc3.1.val = 0 ∨ (2 ≤ loc3.1.val ∧ loc3.1.val ≤ 20)) ∧ 56 ≤ loc3.2.1.val ∧ loc3.2.1.val < 60 ∧
        (loc3.2.2.val = 14 ∨ loc3.2.2.val = 15 ∨ loc3.2.2.val = 19 ∨ loc3.2.2.val = 21))) := by
  decide

/-- Converse: at `msgWriterLoc cDst w`, `m2V2ActiveSlot` emits the exact `-7` `TAG_MSG` write! -/
private theorem activeSlot_msg_writer_hit {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (cDst : Fin 22) (w : Fin 16) :
    let loc3 := msgWriterLoc cDst w
    56 ≤ loc3.2.1.val ∧
    m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨loc3.1.val, by omega⟩ loc3.2.1)))
                   (buildM2V2ActiveRow sk noteRand dirs sibs loc3.1 loc3.2.1) loc3.2.2 =
      (-(Fp.ofNat 7), enc4T TAG_MSG (Fp.ofNat cDst.val) (Fp.ofNat w.val)
                             (Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst w))) := by
  intro loc3
  have hprops :
      56 ≤ loc3.2.1.val ∧
      (loc3.2.2.val = 14 ∨ loc3.2.2.val = 15 ∨ loc3.2.2.val = 17 ∨ loc3.2.2.val = 18 ∨ loc3.2.2.val = 19 ∨ loc3.2.2.val = 21) ∧
      ((loc3.1.val = 0 ∧ 60 ≤ loc3.2.1.val ∧ (loc3.2.2.val = 14 ∨ loc3.2.2.val = 15 ∨ loc3.2.2.val = 19 ∨ loc3.2.2.val = 21)) ∨
       (loc3.1.val = 0 ∧ (loc3.2.2.val = 17 ∨ loc3.2.2.val = 18)) ∨
       ((loc3.1.val = 0 ∨ (2 ≤ loc3.1.val ∧ loc3.1.val ≤ 20)) ∧ 56 ≤ loc3.2.1.val ∧ loc3.2.1.val < 60 ∧
        (loc3.2.2.val = 14 ∨ loc3.2.2.val = 15 ∨ loc3.2.2.val = 19 ∨ loc3.2.2.val = 21))) :=
    msgWriterLoc_props cDst w
  obtain ⟨h56, hsAll, hcase⟩ := hprops
  refine ⟨h56, ?_⟩
  have hne0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨loc3.1.val, by omega⟩ loc3.2.1)))
                  (buildM2V2ActiveRow sk noteRand dirs sibs loc3.1 loc3.2.1) loc3.2.2).1 ≠ 0 := by
    let cF : Fin 32 := ⟨loc3.1.val, by omega⟩
    let rc := evalRowCoordsV2 (rowBits (mkRow cF loc3.2.1))
    have hcomp := evalRowCoordsV2_comp cF loc3.2.1
    have hloc' := evalRowCoordsV2_local cF loc3.2.1
    dsimp only at hcomp hloc'
    have hIsG0 : rc.isG = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ loc3.2.1.val < 56), ofBool, Bool.false_eq_true, ite_false]
    have hR71 : rc.r7 = 1 := by dsimp [rc]; rw [hloc'.2.2.2.1]; simp only [decide_eq_true h56, ofBool, ite_true]
    have hne7 : (0 : Fp) - Fp.ofNat 7 ≠ 0 := by decide
    change (m2V2ActiveSlot rc _ _).1 ≠ 0
    simp only [m2V2ActiveSlot]
    rcases hcase with ⟨hl1, hl2, hs⟩ | ⟨hl1, hs⟩ | ⟨hfm, hf1, hf2, hs⟩
    · have hC01 : rc.isC0 = 1 := by dsimp [rc]; rw [hcomp.2.2.2.1]; dsimp only [cF]; rw [hl1]; decide
      have h601 : rc.is60_63 = 1 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_true hl2, ofBool, ite_true]
      have hFin0 : rc.isFin = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc3.2.1.val ∧ loc3.2.1.val < 60)), ofBool, Bool.false_eq_true, ite_false]
      rcases hs with h | h | h | h <;> (rw [h]; simp only [hIsG0, hFin0, h601, hC01, mul_zero, zero_mul, zero_add, one_mul]; exact hne7)
    · have hC01 : rc.isC0 = 1 := by dsimp [rc]; rw [hcomp.2.2.2.1]; dsimp only [cF]; rw [hl1]; decide
      rcases hs with h | h <;> (rw [h]; simp only [hIsG0, hR71, hC01, mul_zero, one_mul]; exact hne7)
    · have hFM1 : rc.isFinMuxComp = 1 := by dsimp [rc]; rw [hcomp.2.2.2.2.2.2.2.1]; simp only [cF, decide_eq_true hfm, ofBool, ite_true]
      have hFin1 : rc.isFin = 1 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.1, decide_eq_true (And.intro hf1 hf2)]; rfl
      have h600 : rc.is60_63 = 0 := by dsimp [rc]; rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc3.2.1.val), ofBool, Bool.false_eq_true, ite_false]
      rcases hs with h | h | h | h <;> (rw [h]; simp only [hIsG0, hFM1, hFin1, h600, mul_zero, zero_mul, add_zero, one_mul]; exact hne7)
  have htg : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨loc3.1.val, by omega⟩ loc3.2.1)))
                 (buildM2V2ActiveRow sk noteRand dirs sibs loc3.1 loc3.2.1) loc3.2.2).2.1 = TAG_MSG := by
    have hR71 : (evalRowCoordsV2 (rowBits (mkRow ⟨loc3.1.val, by omega⟩ loc3.2.1))).r7 = 1 := by
      rw [(evalRowCoordsV2_local ⟨loc3.1.val, by omega⟩ loc3.2.1).2.2.2.1]; simp only [decide_eq_true h56, ofBool, ite_true]
    have htagM : TAG_XOR6 + (1 : Fp) * Fp.ofNat 3 = TAG_MSG := by decide
    rcases hsAll with h | h | h | h | h | h
    · unfold m2V2ActiveSlot; rw [h]; dsimp only [enc4T]; rw [hR71]; exact htagM
    · unfold m2V2ActiveSlot; rw [h]; dsimp only [enc4T]; rw [hR71]; exact htagM
    · unfold m2V2ActiveSlot; rw [h]; dsimp only [enc4T]; rw [hR71]; exact htagM
    · unfold m2V2ActiveSlot; rw [h]; dsimp only [enc4T]; rw [hR71]; exact htagM
    · unfold m2V2ActiveSlot; rw [h]; rfl
    · unfold m2V2ActiveSlot; rw [h]; rfl
  obtain ⟨cDst', w', hlocEq, hpEq⟩ := activeSlot_msg_writer_iff loc3.1 loc3.2.1 (by omega) loc3.2.2 hne0 htg
  have hinj : cDst' = cDst ∧ w' = w := by
    have h := congrArg msgWriterLoc_inv hlocEq.symm
    dsimp only [loc3] at h
    rw [msgWriterLoc_left_inv, msgWriterLoc_left_inv] at h
    exact Prod.mk.inj h
  rw [hinj.1, hinj.2] at hpEq
  exact hpEq

/-- Exact `TAG_MSG` cancellation across all 22 compressions on `buildM2V2ActiveRow`! -/
private theorem activeSlot_msg_zero {sk noteRand : Fin 8 → Nat} {dirs : Fin 20 → Bool}
    {sibs : Fin 20 → Fin 8 → Nat} (tup : LogUpTuple) (htag : tup.1 = TAG_MSG) :
    activeSlotMultSum (buildM2V2ActiveRow sk noteRand dirs sibs) tup = 0 := by
  let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
  have hP : 64 < P := by decide
  have hx6_neM : TAG_XOR6 ≠ TAG_MSG := by decide
  have hx7_neM : TAG_XOR7 ≠ TAG_MSG := by decide
  have hS_neM : TAG_STATE ≠ TAG_MSG := by decide
  -- Split `1408 = 22 * 64`, and inside each `c`, split `64 = 56 + 8` (G-readers + r7-writers)!
  have hsplit : activeSlotMultSum actRow tup =
      sumRange 22 (fun c =>
        if hc : c < 22 then
          sumRange 56 (fun loc =>
            if hloc : loc < 56 then
              let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨loc, by omega⟩))
              sumRange 32 (fun s =>
                if hs : s < 32 then
                  let p := m2V2ActiveSlot rc (actRow ⟨c, hc⟩ ⟨loc, by omega⟩) ⟨s, hs⟩
                  if p.2 = tup then p.1 else 0
                else 0)
            else 0)
        else 0) +
      sumRange 22 (fun c =>
        if hc : c < 22 then
          sumRange 8 (fun off =>
            if hoff : off < 8 then
              let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨56 + off, by omega⟩))
              sumRange 32 (fun s =>
                if hs : s < 32 then
                  let p := m2V2ActiveSlot rc (actRow ⟨c, hc⟩ ⟨56 + off, by omega⟩) ⟨s, hs⟩
                  if p.2 = tup then p.1 else 0
                else 0)
            else 0)
        else 0) := by
    unfold activeSlotMultSum
    have h1408 : ∀ f, sumRange 1408 f = sumRange 22 (fun c => sumRange 64 (fun loc => f (c * 64 + loc))) :=
      fun f => sumRange_mul 22 64 f
    have h64 : ∀ f, sumRange 64 f = sumRange 56 f + sumRange 8 (fun off => f (56 + off)) :=
      fun f => sumRange_add 56 8 f
    rw [h1408, ← sumRange_add_fn]
    refine sumRange_congr fun c hc => ?_
    rw [dite_eq_left hc, dite_eq_left hc, h64]
    apply add_congr
    · refine sumRange_congr fun loc hloc => ?_
      rw [dite_eq_left (by omega : c * 64 + loc < 1408), dite_eq_left hloc]
      have hrow : (⟨c * 64 + loc, by omega⟩ : Fin 2048) = mkRow ⟨c, by omega⟩ ⟨loc, by omega⟩ := by ext; dsimp [mkRow]; omega
      have hcEq : (⟨(c * 64 + loc) / 64, by omega⟩ : Fin 22) = ⟨c, hc⟩ := by ext; dsimp only; omega
      have hlEq : (⟨(c * 64 + loc) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = ⟨loc, by omega⟩ := by ext; dsimp only; omega
      rw [hrow, hcEq, hlEq]
    · refine sumRange_congr fun off hoff => ?_
      rw [dite_eq_left (by omega : c * 64 + (56 + off) < 1408), dite_eq_left hoff]
      have hrow : (⟨c * 64 + (56 + off), by omega⟩ : Fin 2048) = mkRow ⟨c, by omega⟩ ⟨56 + off, by omega⟩ := by ext; dsimp [mkRow]; omega
      have hcEq : (⟨(c * 64 + (56 + off)) / 64, by omega⟩ : Fin 22) = ⟨c, hc⟩ := by ext; dsimp only; omega
      have hlEq : (⟨(c * 64 + (56 + off)) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = ⟨56 + off, by omega⟩ := by ext; dsimp only; omega
      rw [hrow, hcEq, hlEq]
  rw [hsplit]
  -- Helper: on G-rows (`loc < 56`), ONLY slots `19` and `21` can emit `TAG_MSG`!
  have hG_nonMsg : ∀ (c : Fin 22) (loc : Fin 64), loc.val < 56 → ∀ (s : Nat) (hs : s < 32), s ≠ 19 → s ≠ 21 →
      let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩
      (if p.2 = tup then p.1 else 0) = 0 := by
    intro c loc hG s hs h19 h21
    dsimp only; split
    · next heq =>
      exfalso
      have htg : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))) (actRow c loc) ⟨s, hs⟩).2.1 = TAG_MSG := by
        rw [heq]; exact htag
      have hloc' := evalRowCoordsV2_local ⟨c.val, by omega⟩ loc
      have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).r7 = 0 := by
        rw [hloc'.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
      have h600 : (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ loc))).is60_63 = 0 := by
        rw [hloc'.2.2.2.2.2.2.2.2.2.1]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc.val), ofBool, Bool.false_eq_true, ite_false]
      have hs_cases :
          (s = 0 ∨ s = 4 ∨ s = 8 ∨ s = 12 ∨ s = 16 ∨ s = 20 ∨ s = 24 ∨ s = 28) ∨
          (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 13) ∨
          (s = 14 ∨ s = 15 ∨ s = 17 ∨ s = 18) ∨
          (s = 22 ∨ s = 23 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 29 ∨ s = 30 ∨ s = 31) := by omega
      rcases hs_cases with h | h | h | h
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          simp only [m2V2ActiveSlot, enc4T] at htg
          rw [h600, zero_mul, add_zero] at htg; exact absurd htg hx7_neM)
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          simp only [m2V2ActiveSlot] at htg; exact absurd htg hx6_neM)
      · rcases h with rfl | rfl | rfl | rfl <;> (
          simp only [m2V2ActiveSlot, enc4T] at htg
          rw [hR70, zero_mul, add_zero] at htg; exact absurd htg hx6_neM)
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
          simp only [m2V2ActiveSlot] at htg; exact absurd htg hS_neM)
    · rfl
  by_cases hex : ∃ (cDst : Fin 22) (w : Fin 16),
      tup = enc4T TAG_MSG (Fp.ofNat cDst.val) (Fp.ofNat w.val)
                  (Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst w))
  · obtain ⟨cDst, w, htupEq⟩ := hex
    -- 1. Reader sum = `msgReadComb w = Fp.ofNat 7`!
    have hRd : sumRange 22 (fun c =>
        if hc : c < 22 then
          sumRange 56 (fun loc =>
            if hloc : loc < 56 then
              let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨loc, by omega⟩))
              sumRange 32 (fun s =>
                if hs : s < 32 then
                  let p := m2V2ActiveSlot rc (actRow ⟨c, hc⟩ ⟨loc, by omega⟩) ⟨s, hs⟩
                  if p.2 = tup then p.1 else 0
                else 0)
            else 0)
        else 0) = msgReadComb w := by
      rw [sumRange_single 22 cDst.val cDst.isLt]
      · rw [dite_eq_left cDst.isLt]
        unfold msgReadComb
        refine sumRange_congr fun loc hloc => ?_
        rw [dite_eq_left hloc, dite_eq_left hloc]
        let locF : Fin 64 := ⟨loc, by omega⟩
        change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨cDst.val, by omega⟩ locF))) (actRow cDst locF) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = _
        have hcomp := evalRowCoordsV2_comp ⟨cDst.val, by omega⟩ locF
        have hloc' := evalRowCoordsV2_local ⟨cDst.val, by omega⟩ locF
        dsimp only at hcomp hloc'
        have hAct1 : (evalRowCoordsV2 (rowBits (mkRow ⟨cDst.val, by omega⟩ locF))).isAct = 1 := by
          rw [hcomp.2.2.1]; simp only [decide_eq_true cDst.isLt, ofBool, ite_true]
        have hIsG1 : (evalRowCoordsV2 (rowBits (mkRow ⟨cDst.val, by omega⟩ locF))).isG = 1 := by
          rw [hloc'.2.2.2.2.1]; dsimp only [locF]; simp only [decide_eq_true hloc, ofBool, ite_true]
        have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨cDst.val, by omega⟩ locF))).r7 = 0 := by
          rw [hloc'.2.2.2.1]; dsimp only [locF]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc), ofBool, Bool.false_eq_true, ite_false]
        have hFin0 : (evalRowCoordsV2 (rowBits (mkRow ⟨cDst.val, by omega⟩ locF))).isFin = 0 := by
          rw [hloc'.2.2.2.2.2.2.2.1]; dsimp only [locF]; simp only [decide_eq_false (by omega : ¬ (56 ≤ loc ∧ loc < 60)), ofBool, Bool.false_eq_true, ite_false]
        have h600 : (evalRowCoordsV2 (rowBits (mkRow ⟨cDst.val, by omega⟩ locF))).is60_63 = 0 := by
          rw [hloc'.2.2.2.2.2.2.2.2.2.1]; dsimp only [locF]; simp only [decide_eq_false (by omega : ¬ 60 ≤ loc), ofBool, Bool.false_eq_true, ite_false]
        rw [sumRange_two 32 19 21 (by decide) (by decide) (by decide)]
        · rw [dite_eq_left (by decide), dite_eq_left (by decide)]
          simp only [m2V2ActiveSlot]
          rw [hAct1, hIsG1, hR70, hFin0, h600, hcomp.2.2.2.2.2.2.2.2,
              hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              dite_eq_left hloc, dite_eq_left hloc]
          simp only [one_mul, zero_mul, mul_zero, add_zero, sub_zero]
          have h57 : actRow cDst locF ⟨57, by decide⟩ = Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst (MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩)) := by
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hloc]; rfl
          have h58 : actRow cDst locF ⟨58, by decide⟩ = Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst (MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩)) := by
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hloc]; rfl
          rw [h57, h58]
          have hw_iff : ∀ side : Fin 2,
              enc4T TAG_MSG (Fp.ofNat cDst.val)
                    (Fp.ofNat (MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ side).val)
                    (Fp.ofNat (compMsgBlock sk noteRand dirs sibs cDst (MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ side))) = tup ↔
              MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ side = w := by
            intro side; rw [htupEq]; constructor
            · intro h; have hv := congrArg (fun t : LogUpTuple => t.2.2.1.val) h
              dsimp only [enc4T] at hv
              rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv; exact Fin.ext hv
            · intro h; rw [h]
          have h0 := hw_iff ⟨0, by decide⟩; have h1 := hw_iff ⟨1, by decide⟩
          apply add_congr
          · by_cases h : MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩ = w
            · rw [ite_eq_left (h0.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (h0.mp hm)), ite_eq_right h]
          · by_cases h : MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩ = w
            · rw [ite_eq_left (h1.mpr h), ite_eq_left h]
            · rw [ite_eq_right (fun hm => h (h1.mp hm)), ite_eq_right h]
        · intro s hs h19 h21; rw [dite_eq_left hs]; exact hG_nonMsg cDst locF hloc s hs h19 h21
      · intro c hc hne
        rw [dite_eq_left hc]
        refine sumRange_zero_all fun loc hloc => ?_
        rw [dite_eq_left hloc]
        let locF : Fin 64 := ⟨loc, by omega⟩
        refine sumRange_zero_all fun s hs => ?_
        rw [dite_eq_left hs]
        by_cases h1921 : s = 19 ∨ s = 21
        · have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ locF))).r7 = 0 := by
            rw [(evalRowCoordsV2_local ⟨c, by omega⟩ locF).2.2.2.1]; dsimp only [locF]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc), ofBool, Bool.false_eq_true, ite_false]
          have hCVal := (evalRowCoordsV2_comp ⟨c, by omega⟩ locF).2.2.2.2.2.2.2.2
          have hneC : Fp.ofNat c ≠ Fp.ofNat cDst.val := by
            intro h; have hv := congrArg Fp.val h
            rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hv; exact hne hv
          rcases h1921 with rfl | rfl <;>
            rw [ite_eq_right (fun h => hneC (by
              have h1 := congrArg (fun t : LogUpTuple => t.2.1) (h.trans htupEq)
              simp only [m2V2ActiveSlot, enc4T] at h1
              rw [hCVal, hR70, zero_mul, add_zero] at h1; exact h1))]
        · exact hG_nonMsg ⟨c, hc⟩ locF hloc s hs (by omega) (by omega)
    -- 2. Writer sum = `-(Fp.ofNat 7)` at unique `msgWriterLoc cDst w`!
    let loc3 := msgWriterLoc cDst w
    have hhit := activeSlot_msg_writer_hit (sk := sk) (noteRand := noteRand) (dirs := dirs) (sibs := sibs) cDst w
    have hWr : sumRange 22 (fun c =>
        if hc : c < 22 then
          sumRange 8 (fun off =>
            if hoff : off < 8 then
              let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨56 + off, by omega⟩))
              sumRange 32 (fun s =>
                if hs : s < 32 then
                  let p := m2V2ActiveSlot rc (actRow ⟨c, hc⟩ ⟨56 + off, by omega⟩) ⟨s, hs⟩
                  if p.2 = tup then p.1 else 0
                else 0)
            else 0)
        else 0) = -(Fp.ofNat 7) := by
      have hmissW : ∀ (c : Fin 22) (off : Fin 8) (s : Fin 32),
          (c, (⟨56 + off.val, by omega⟩ : Fin 64), s) ≠ loc3 →
          let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨56 + off.val, by omega⟩)))
                                  (actRow c ⟨56 + off.val, by omega⟩) s
          (if p.2 = tup then p.1 else 0) = 0 := by
        intro c off s hneLoc
        dsimp only
        by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨56 + off.val, by omega⟩)))
                                       (actRow c ⟨56 + off.val, by omega⟩) s).1 = 0
        · rw [hn0]; split <;> rfl
        · split
          · next heq =>
            exfalso
            have htg' : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c.val, by omega⟩ ⟨56 + off.val, by omega⟩)))
                                        (actRow c ⟨56 + off.val, by omega⟩) s).2.1 = TAG_MSG := by rw [heq]; exact htag
            obtain ⟨cDst', w', hlocEq, hpEq⟩ := activeSlot_msg_writer_iff c ⟨56 + off.val, by omega⟩ (by dsimp only; omega) s hn0 htg'
            have ht2 := (congrArg Prod.snd hpEq).symm.trans (heq.trans htupEq)
            have hcV := congrArg (fun t : LogUpTuple => t.2.1.val) ht2
            have hwV := congrArg (fun t : LogUpTuple => t.2.2.1.val) ht2
            dsimp only [enc4T] at hcV hwV
            rw [ofNat_eq_of_lt (by omega), ofNat_eq_of_lt (by omega)] at hcV hwV
            have hEqD : cDst' = cDst := Fin.ext hcV
            have hEqW : w' = w := Fin.ext hwV
            rw [hEqD, hEqW] at hlocEq
            exact hneLoc hlocEq
          · rfl
      rw [sumRange_single 22 loc3.1.val loc3.1.isLt]
      · rw [dite_eq_left loc3.1.isLt]
        have h56 : 56 ≤ loc3.2.1.val := hhit.1
        have hoffLt : loc3.2.1.val - 56 < 8 := by have := loc3.2.1.isLt; omega
        rw [sumRange_single 8 (loc3.2.1.val - 56) hoffLt]
        · rw [dite_eq_left hoffLt]
          have hlocEq : (⟨56 + (loc3.2.1.val - 56), by omega⟩ : Fin 64) = loc3.2.1 := by ext; dsimp only; omega
          rw [sumRange_single 32 loc3.2.2.val loc3.2.2.isLt]
          · rw [dite_eq_left loc3.2.2.isLt, hlocEq, hhit.2, htupEq, ite_eq_left rfl]
          · intro s hs hneS; rw [dite_eq_left hs]
            exact hmissW loc3.1 ⟨loc3.2.1.val - 56, hoffLt⟩ ⟨s, hs⟩ (fun h => hneS (by have hv := congrArg (fun x => x.2.2.val) h; dsimp only at hv; exact hv))
        · intro off hoff hneO; rw [dite_eq_left hoff]
          refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]
          exact hmissW loc3.1 ⟨off, hoff⟩ ⟨s, hs⟩ (fun h => hneO (by have hv := congrArg (fun x => x.2.1.val) h; dsimp only at hv; omega))
      · intro c hc hneC; rw [dite_eq_left hc]
        refine sumRange_zero_all fun off hoff => ?_; rw [dite_eq_left hoff]
        refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]
        exact hmissW ⟨c, hc⟩ ⟨off, hoff⟩ ⟨s, hs⟩ (fun h => hneC (by have hv := congrArg (fun x => x.1.val) h; dsimp only at hv; exact hv))
    rw [hRd, hWr, msgReadComb_eq_seven w, add_neg_cancel]
  · -- Not of the form `enc4T TAG_MSG cDst w (compMsgBlock cDst w)`: BOTH sums are 0!
    have hRd0 : sumRange 22 (fun c =>
        if hc : c < 22 then
          sumRange 56 (fun loc =>
            if hloc : loc < 56 then
              let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨loc, by omega⟩))
              sumRange 32 (fun s =>
                if hs : s < 32 then
                  let p := m2V2ActiveSlot rc (actRow ⟨c, hc⟩ ⟨loc, by omega⟩) ⟨s, hs⟩
                  if p.2 = tup then p.1 else 0
                else 0)
            else 0)
        else 0) = 0 := by
      refine sumRange_zero_all fun c hc => ?_; rw [dite_eq_left hc]
      refine sumRange_zero_all fun loc hloc => ?_; rw [dite_eq_left hloc]
      let locF : Fin 64 := ⟨loc, by omega⟩
      change sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ locF))) (actRow ⟨c, hc⟩ locF) ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0) = 0
      have hcomp := evalRowCoordsV2_comp ⟨c, by omega⟩ locF
      have hloc' := evalRowCoordsV2_local ⟨c, by omega⟩ locF
      dsimp only at hcomp hloc'
      have hR70 : (evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ locF))).r7 = 0 := by
        rw [hloc'.2.2.2.1]; dsimp only [locF]; simp only [decide_eq_false (by omega : ¬ 56 ≤ loc), ofBool, Bool.false_eq_true, ite_false]
      refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]
      by_cases h1921 : s = 19 ∨ s = 21
      · rcases h1921 with rfl | rfl
        · rw [ite_eq_right (fun heq => hex ⟨⟨c, hc⟩, MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ ⟨0, by decide⟩, by
            rw [← heq]; simp only [m2V2ActiveSlot]
            rw [hcomp.2.2.2.2.2.2.2.2, hR70, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dite_eq_left hloc, zero_mul, add_zero, zero_mul, add_zero]
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hloc]; rfl⟩)]
        · rw [ite_eq_right (fun heq => hex ⟨⟨c, hc⟩, MSG_SCHED ⟨loc / 8, by omega⟩ ⟨loc % 8, Nat.mod_lt _ (by decide)⟩ ⟨1, by decide⟩, by
            rw [← heq]; simp only [m2V2ActiveSlot]
            rw [hcomp.2.2.2.2.2.2.2.2, hR70, hloc'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dite_eq_left hloc, zero_mul, add_zero, zero_mul, add_zero]
            dsimp only [actRow, buildM2V2ActiveRow]; rw [dite_eq_left hloc]; rfl⟩)]
      · exact hG_nonMsg ⟨c, hc⟩ locF hloc s hs (by omega) (by omega)
    have hWr0 : sumRange 22 (fun c =>
        if hc : c < 22 then
          sumRange 8 (fun off =>
            if hoff : off < 8 then
              let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨56 + off, by omega⟩))
              sumRange 32 (fun s =>
                if hs : s < 32 then
                  let p := m2V2ActiveSlot rc (actRow ⟨c, hc⟩ ⟨56 + off, by omega⟩) ⟨s, hs⟩
                  if p.2 = tup then p.1 else 0
                else 0)
            else 0)
        else 0) = 0 := by
      refine sumRange_zero_all fun c hc => ?_; rw [dite_eq_left hc]
      refine sumRange_zero_all fun off hoff => ?_; rw [dite_eq_left hoff]
      refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]; dsimp only
      by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨56 + off, by omega⟩)))
                                     (actRow ⟨c, hc⟩ ⟨56 + off, by omega⟩) ⟨s, hs⟩).1 = 0
      · rw [hn0]; split <;> rfl
      · split
        · next heq =>
          exfalso
          have htg' : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨56 + off, by omega⟩)))
                                      (actRow ⟨c, hc⟩ ⟨56 + off, by omega⟩) ⟨s, hs⟩).2.1 = TAG_MSG := by rw [heq]; exact htag
          obtain ⟨cDst', w', _, hpEq⟩ := activeSlot_msg_writer_iff ⟨c, hc⟩ ⟨56 + off, by omega⟩ (by dsimp only; omega) ⟨s, hs⟩ hn0 htg'
          exact hex ⟨cDst', w', heq.symm.trans (congrArg Prod.snd hpEq)⟩
        · rfl
    rw [hRd0, hWr0, add_zero]

/-- Exact LogUp multiset conservation across all 2,048 rows × 32 slots on `buildM2V2Trace`! -/
private theorem buildM2V2Trace_logup_balanced (sk noteRand : Fin 8 → Nat)
    (dirs : Fin 20 → Bool) (sibs : Fin 20 → Fin 8 → Nat) :
    LogUpBalanced (buildM2V2Trace sk noteRand dirs sibs) := by
  intro tup
  let actRow := buildM2V2ActiveRow sk noteRand dirs sibs
  rw [slotMultiplicitySum_buildM2V2_split]
  by_cases h6 : tup.1 = TAG_XOR6
  · by_cases hv : ∃ a b, a < 64 ∧ b < 64 ∧ tup = enc4T TAG_XOR6 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
    · obtain ⟨a, b, ha, hb, htEq⟩ := hv
      obtain ⟨c0, loc0, s0, hc0, hhit⟩ := tableSlotTuple_surj_xor6 ha hb
      rw [tableSlotMultSum_of_hit actRow hc0 (hhit.trans htEq.symm), add_neg_cancel]
    · have hmiss : ∀ (c : Fin 32) (loc : Fin 64) (s : Fin 32), 22 ≤ c.val → tableSlotTuple c loc s ≠ tup := by
        intro c loc s hc heq
        unfold tableSlotTuple at heq
        by_cases h6c : c.val = 22 ∨ c.val = 23
        · rw [ite_eq_left h6c] at heq
          exact hv ⟨((c.val - 22) * 64 + loc.val) / 2, s.val + 32 * (((c.val - 22) * 64 + loc.val) % 2),
                    by omega, by omega, heq.symm⟩
        · rw [ite_eq_right h6c] at heq
          have htg := congrArg (fun t : LogUpTuple => t.1) heq
          dsimp only [enc4T] at htg; rw [h6] at htg; exact absurd htg (by decide)
      have hact0 : activeSlotMultSum actRow tup = 0 := by
        unfold activeSlotMultSum
        refine sumRange_zero_all fun r hr => ?_; rw [dite_eq_left hr]
        refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]
        have hrow : (⟨r, by omega⟩ : Fin 2048) = mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [mkRow]; omega
        rw [hrow]; dsimp only
        by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩)))
                                       (buildM2V2ActiveRow sk noteRand dirs sibs ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩) ⟨s, hs⟩).1 = 0
        · rw [hn0]; split <;> rfl
        · split
          · next heq =>
            exfalso
            have hval := activeSlot_xor_and_tag_valid (sk := sk) (noteRand := noteRand) (dirs := dirs) (sibs := sibs)
              ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ ⟨s, hs⟩ hn0
            obtain ⟨a, b, ha, hb, hEq⟩ := hval.1 (by rw [heq]; exact h6)
            exact hv ⟨a, b, ha, hb, heq.symm.trans hEq⟩
          · rfl
      rw [hact0, tableSlotMultSum_of_miss actRow hmiss, add_zero]
  · by_cases h7 : tup.1 = TAG_XOR7
    · by_cases hv : ∃ a b, a < 128 ∧ b < 128 ∧ tup = enc4T TAG_XOR7 (Fp.ofNat a) (Fp.ofNat b) (Fp.ofNat (Nat.xor a b))
      · obtain ⟨a, b, ha, hb, htEq⟩ := hv
        obtain ⟨c0, loc0, s0, hc0, hhit⟩ := tableSlotTuple_surj_xor7 ha hb
        rw [tableSlotMultSum_of_hit actRow hc0 (hhit.trans htEq.symm), add_neg_cancel]
      · have hmiss : ∀ (c : Fin 32) (loc : Fin 64) (s : Fin 32), 22 ≤ c.val → tableSlotTuple c loc s ≠ tup := by
          intro c loc s hc heq
          unfold tableSlotTuple at heq
          by_cases h6c : c.val = 22 ∨ c.val = 23
          · rw [ite_eq_left h6c] at heq
            have htg := congrArg (fun t : LogUpTuple => t.1) heq
            dsimp only [enc4T] at htg; rw [h7] at htg; exact absurd htg (by decide)
          · rw [ite_eq_right h6c] at heq
            exact hv ⟨((c.val - 24) * 64 + loc.val) / 4, s.val + 32 * (((c.val - 24) * 64 + loc.val) % 4),
                      by omega, by omega, heq.symm⟩
        have hact0 : activeSlotMultSum actRow tup = 0 := by
          unfold activeSlotMultSum
          refine sumRange_zero_all fun r hr => ?_; rw [dite_eq_left hr]
          refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]
          have hrow : (⟨r, by omega⟩ : Fin 2048) = mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [mkRow]; omega
          rw [hrow]; dsimp only
          by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩)))
                                         (buildM2V2ActiveRow sk noteRand dirs sibs ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩) ⟨s, hs⟩).1 = 0
          · rw [hn0]; split <;> rfl
          · split
            · next heq =>
              exfalso
              have hval := activeSlot_xor_and_tag_valid (sk := sk) (noteRand := noteRand) (dirs := dirs) (sibs := sibs)
                ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ ⟨s, hs⟩ hn0
              obtain ⟨a, b, ha, hb, hEq⟩ := hval.2.1 (by rw [heq]; exact h7)
              exact hv ⟨a, b, ha, hb, heq.symm.trans hEq⟩
            · rfl
        rw [hact0, tableSlotMultSum_of_miss actRow hmiss, add_zero]
    · -- Neither `TAG_XOR6` nor `TAG_XOR7`: table supply sum is `0`!
      have hmiss : ∀ (c : Fin 32) (loc : Fin 64) (s : Fin 32), 22 ≤ c.val → tableSlotTuple c loc s ≠ tup := by
        intro c loc s _ heq
        have htg := congrArg (fun t : LogUpTuple => t.1) heq
        unfold tableSlotTuple at htg
        by_cases h6c : c.val = 22 ∨ c.val = 23
        · rw [ite_eq_left h6c] at htg; exact h6 htg.symm
        · rw [ite_eq_right h6c] at htg; exact h7 htg.symm
      rw [tableSlotMultSum_of_miss actRow hmiss, add_zero]
      by_cases hS : tup.1 = TAG_STATE
      · -- `TAG_STATE`: split `1408 = 22 * 64` and apply `activeSlot_state_comp_zero`!
        unfold activeSlotMultSum
        have h1408 : ∀ f, sumRange 1408 f = sumRange 22 (fun c => sumRange 64 (fun loc => f (c * 64 + loc))) :=
          fun f => sumRange_mul 22 64 f
        rw [h1408]
        refine sumRange_zero_all fun c hc => ?_
        have hcongr : sumRange 64 (fun loc =>
            if hr : c * 64 + loc < 1408 then
              let c' : Fin 22 := ⟨(c * 64 + loc) / 64, by omega⟩
              let loc' : Fin 64 := ⟨(c * 64 + loc) % 64, Nat.mod_lt _ (by decide)⟩
              let rc := evalRowCoordsV2 (rowBits ⟨c * 64 + loc, by omega⟩)
              let col := actRow c' loc'
              sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot rc col ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0)
            else 0) =
            sumRange 64 (fun loc =>
              if hloc : loc < 64 then
                let rc := evalRowCoordsV2 (rowBits (mkRow ⟨c, by omega⟩ ⟨loc, hloc⟩))
                let col := actRow ⟨c, hc⟩ ⟨loc, hloc⟩
                sumRange 32 (fun s => if hs : s < 32 then let p := m2V2ActiveSlot rc col ⟨s, hs⟩; if p.2 = tup then p.1 else 0 else 0)
              else 0) :=
          sumRange_congr fun loc hloc => by
            rw [dite_eq_left (by omega : c * 64 + loc < 1408), dite_eq_left hloc]
            have hdiv : (c * 64 + loc) / 64 = c := by omega
            have hmod : (c * 64 + loc) % 64 = loc := by omega
            have hrow : (⟨c * 64 + loc, by omega⟩ : Fin 2048) = mkRow ⟨c, by omega⟩ ⟨loc, hloc⟩ := by ext; dsimp [mkRow]; omega
            simp only [hdiv, hmod, hrow]
        rw [hcongr]
        exact activeSlot_state_comp_zero ⟨c, hc⟩ tup hS
      · by_cases hM : tup.1 = TAG_MSG
        · exact activeSlot_msg_zero tup hM
        · -- Any other tag (including `TAG_BLIND = 5`): NO active slot emits it with nonzero multiplicity!
          unfold activeSlotMultSum
          refine sumRange_zero_all fun r hr => ?_; rw [dite_eq_left hr]
          refine sumRange_zero_all fun s hs => ?_; rw [dite_eq_left hs]
          have hrow : (⟨r, by omega⟩ : Fin 2048) = mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ := by ext; dsimp [mkRow]; omega
          rw [hrow]; dsimp only
          by_cases hn0 : (m2V2ActiveSlot (evalRowCoordsV2 (rowBits (mkRow ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩)))
                                         (buildM2V2ActiveRow sk noteRand dirs sibs ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩) ⟨s, hs⟩).1 = 0
          · rw [hn0]; split <;> rfl
          · split
            · next heq =>
              exfalso
              have hval := activeSlot_xor_and_tag_valid (sk := sk) (noteRand := noteRand) (dirs := dirs) (sibs := sibs)
                ⟨r / 64, by omega⟩ ⟨r % 64, Nat.mod_lt _ (by decide)⟩ ⟨s, hs⟩ hn0
              rw [heq] at hval
              rcases hval.2.2 with h | h | h | h
              · exact h6 h
              · exact h7 h
              · exact hS h
              · exact hM h
            · rfl

/-- **Main Layer-3 Completeness Theorem (`m2_v2_air_complete`):**
    Any valid `private-spend-blake3/M2` witness `(sk, noteRand, dirs, sibs)` satisfying
    `M2Relation pubRoot pubNf sk noteRand dirs sibs` produces an explicit 64 × 2,048 trace
    `buildM2V2Trace sk noteRand dirs sibs` satisfying ALL 29 AIR constraints on ALL 2,048 rows
    AND exact LogUp multiset conservation across all 32 slots (`M2V2AirSatisfied`)! -/
theorem m2_v2_air_complete {pubRoot pubNf sk noteRand : Fin 8 → Nat}
    {dirs : Fin 20 → Bool} {sibs : Fin 20 → Fin 8 → Nat}
    (hrel : M2Relation pubRoot pubNf sk noteRand dirs sibs) :
    M2V2AirSatisfied (buildM2V2Trace sk noteRand dirs sibs) pubRoot pubNf :=
  ⟨buildM2V2Trace_air_zero hrel, buildM2V2Trace_logup_balanced sk noteRand dirs sibs⟩

/-- **Specialization to Benchmark Tree `T0` (`m2_v2_air_complete_t0`):**
    Any valid `M2Valid ROOT_T0 pubNf` instance admits a satisfying `whir-m2-blake3-v2` trace. -/
theorem m2_v2_air_complete_t0 {pubNf : Fin 8 → Nat} (hval : M2Valid ROOT_T0 pubNf) :
    ∃ tr : Fin 2048 → Fin 64 → Fp, M2V2AirSatisfied tr ROOT_T0 pubNf := by
  obtain ⟨sk, noteRand, dirs, sibs, hrel⟩ := hval
  exact ⟨buildM2V2Trace sk noteRand dirs sibs, m2_v2_air_complete hrel⟩

end Air.PrivateSpendM2V2
