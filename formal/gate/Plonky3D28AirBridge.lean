import CashVM.Plonky3D28Cert
import Air.PrivateSpendPlonky3D28
import MiniVmV3AirBridge

/-!
# Plonky3D28AirBridge — End-to-End Deployed Bytecode → `Air.PrivateSpendPlonky3D28` → `M1Valid` Bridge

Closes the Layer 2 ↔ Layer 3 AIR-to-bytecode gap for shipped Plonky3 STARK board leader
**`d28-p2-1tx-cap5`** (`stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5`,
`75,297 B` total tx, `1` tx, `8` inputs, `50 B` `R.hex` + `8,122 B` `blob1.hex`,
`102 / 102` `OP_DEFINE` functions = 100.0% certified) with a pure-kernel Lean 4 proof chain:

1. **Exact `Air.Fp` → `CashVM.Plonky3D28Spec.P3EF3` Lifting & Ring Homomorphism (`liftP3`):**
   lifts base-field Goldilocks elements into `P3EF3` (`F_p[X]/(X^3 - X - 1)`), proving
   canonicality, injectivity, full ring homomorphism (`0, 1, +, -, neg, *, sq, scale, pow2k, horner`),
   and modular congruence `p3EF3ModEq` handling `0x65`/`0x70` public `u64` nullifier limbs
   (`decodeNf4 f5`) modulo `P`.
2. **Certified Reflective Sparse Multivariate Polynomial Normalizer (`MPoly`):**
   defines total, structurally terminating sparse polynomials over `Air.Fp` using a true
   lexicographic monomial order on `(var, exp)` vectors, proves ring-homomorphism soundness
   (`evalMPoly_add`, `evalMPoly_sub`, `evalMPoly_neg`, `evalMPoly_scale`, `evalMPoly_mul`,
   `evalMPoly_horner`), and proves universal simulation (`p3DagEvalChunks_mpoly_sound`) of
   `CashVM.Plonky3D28Cert.p3DagEvalChunks` for all 14 DAG opcodes `0x64..0x71`.
3. **Exact Deployed Periodic Column & Selector Equivalence across All 1,024 Domain Rows:**
   - `p3Fn0Rc11_at_domain_row`: proves that `fn[0]`'s 16-step Kronecker fold `p3Fn0Rc11`
     (certified by `p3Fn0Kron_certified_run`) evaluates to `(p3d28PerList r.val).map liftP3`
     (exact `C, F, RC[7..0], Pt`) at EVERY domain point `g^r` (`r : Fin 1024`).
   - `p3Fn1Prod5_at_domain_row`: proves that `fn[1]`'s 5-step vanishing product `p3Fn1Loop7`
     evaluates to `liftP3 (p3d28PerC r.val)` at EVERY domain point `g^r` (`r : Fin 1024`).
4. **Exact Deployed Bytecode Constraint Equivalence (`p3Fn0Air0Eval` & `p3Fn1Air1Eval`):**
   - `p3Fn0Air0Eval_eq_air0`: proves by reflective kernel reduction that deployed `ROLE_CODE`
     `fn[0]`'s 16 DAG chunks (`p3Fn0DagChunks`, 590 ops, cost `29,529`) compute the exact Horner
     fold of all 24 `Air.PrivateSpendPlonky3D28.p3d28Air0Constraints`!
   - `p3Fn1Air1Eval_eq_air1_scaled` & `p3Fn1Air1Eval_eq_air1`: proves by reflective kernel
     reduction that deployed `ROLE_HEAD` `fn[1]`'s 5 DAG chunks (`p3Fn1Dag0..4`, 172 ops, cost
     `10,135`) compute the exact Horner fold of all 29 `Air.PrivateSpendPlonky3D28.p3d28Air1ConstraintsScaled`
     against hardcoded `Air.PrivateSpendM1.ROOT_T0`, `Air.PrivateSpendM1.IV_NF`, and `decodeNf4 f5`!
   - `p3Fn0_fn1_combined_eq_air53`: proves that `ROLE_HEAD`'s exact combined AIR expression
     `P3EF3.add (P3EF3.mul (P3EF3.mul air0 m4) a29) air1` (from `p3Fn1AirQuotientEq`) equals
     `liftP3 (m4 * hornerFp alpha (air0 ++ air1))` — all 53 constraints in exact order!
5. **End-to-End Capstone Theorems (`plonky3D28_deployed_bytecode_implies_m1_valid` &
   `plonky3D28_combined_53_implies_m1_valid`):**
   bridges deployed `p3Fn0Dag_certified_run` (`fn[0]`, 16 chunks) + `p3Fn0Kron_certified_run`
   + `p3Fn1Dag_certified_run` (`fn[1]`, 5 chunks) + `p3Fn1Loop7` + `hornerFp_all_zero_of_roots`
   + `Air.PrivateSpendPlonky3D28.p3d28_air_sound_t0` to **`Air.PrivateSpendM1.M1Valid ROOT_T0 (decodeNf4 f5)`**!

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Plonky3D28AirBridge

open CashVM CashVM.Hoare CashVM.WhirLayer2 CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.Plonky3D28Bytes CashVM.Plonky3D28Spec CashVM.Plonky3D28Decode CashVM.Plonky3D28Cert
open Air Air.Fp Air.PrivateSpendM1 Air.PrivateSpendPlonky3D28
open MiniVmV3AirBridge

/-! ## Section 1: Exact `Air.Fp` → `P3EF3` Lifting & Ring Homomorphism -/

private abbrev P3P : Int := CashVM.WhirD13Spec.P

private theorem airP_int_eq_p3P : (Air.P : Int) = P3P := rfl

private theorem p3P_pos : (0 : Int) < P3P := by
  unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide

/-- Lift a base-field Goldilocks element `x : Air.Fp` into `CashVM.Plonky3D28Spec.P3EF3`. -/
def liftP3 (x : Air.Fp) : P3EF3 := ⟨Int.ofNat x.val, 0, 0⟩

theorem liftP3_canon (x : Air.Fp) : (liftP3 x).canonical := by
  unfold liftP3 P3EF3.canonical FpCanon
  dsimp only
  have h0 : (0 : Int) ≤ 0 := by decide
  exact ⟨⟨Int.natCast_nonneg _, by show Int.ofNat x.val < P3P; rw [← airP_int_eq_p3P]; exact Int.ofNat_lt.mpr x.lt⟩,
         ⟨h0, p3P_pos⟩, ⟨h0, p3P_pos⟩⟩

theorem liftP3_inj {x y : Air.Fp} (h : liftP3 x = liftP3 y) : x = y := by
  unfold liftP3 at h
  have h0 : Int.ofNat x.val = Int.ofNat y.val := congrArg P3EF3.c0 h
  exact Air.Fp.ext (Int.ofNat.inj h0)

theorem liftP3_zero : liftP3 0 = P3EF3.zero := rfl

theorem liftP3_one : liftP3 1 = P3EF3.one := rfl

theorem liftP3_ofNat (n : Nat) :
    liftP3 (Air.Fp.ofNat n) = ⟨Int.ofNat (n % Air.P), 0, 0⟩ := rfl

private theorem int_ofNat_mod_p3P (n : Nat) :
    Int.ofNat (n % Air.P) = Int.ofNat n % P3P := by
  rw [← airP_int_eq_p3P]
  simp only [Int.ofNat_eq_natCast]
  exact Int.natCast_emod n Air.P

theorem liftP3_add (a b : Air.Fp) :
    liftP3 (a + b) = P3EF3.add (liftP3 a) (liftP3 b) := by
  unfold liftP3 P3EF3.add
  dsimp only
  have hz : (0 + 0 : Int) % P3P = 0 := by unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide
  rw [hz]
  congr 1

theorem liftP3_sub (a b : Air.Fp) :
    liftP3 (a - b) = P3EF3.sub (liftP3 a) (liftP3 b) := by
  unfold liftP3 P3EF3.sub
  dsimp only
  have hz : (0 - 0 + 2 * P3P : Int) % P3P = 0 := by
    unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide
  rw [hz]
  congr 1
  show Int.ofNat ((a.val + (Air.P - b.val)) % Air.P) =
    (Int.ofNat a.val - Int.ofNat b.val + 2 * P3P) % P3P
  rw [int_ofNat_mod_p3P, ← airP_int_eq_p3P]
  have ha := a.lt
  have hb := b.lt
  simp only [Int.ofNat_eq_natCast]
  have h1 : ((a.val + (Air.P - b.val) : Nat) : Int) = (a.val : Int) - (b.val : Int) + (Air.P : Int) := by omega
  have h2 : (a.val : Int) - (b.val : Int) + 2 * (Air.P : Int) =
      ((a.val : Int) - (b.val : Int) + (Air.P : Int)) + (Air.P : Int) := by omega
  rw [h1, h2, Int.add_emod_right, Int.add_emod_right, Int.add_emod_right]

theorem liftP3_neg (a : Air.Fp) :
    liftP3 (-a) = P3EF3.neg (liftP3 a) := by
  have h0 : (0 : Air.Fp) - a = -a := by rw [Air.Fp.sub_eq_add_neg, Air.Fp.zero_add]
  rw [← h0, liftP3_sub]
  unfold P3EF3.sub P3EF3.neg liftP3
  have hz1 : (0 - 0 + 2 * P3P : Int) % P3P = 0 := by
    unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide
  have hz2 : (2 * P3P - 0 : Int) % P3P = 0 := by
    unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide
  dsimp only
  rw [hz1, hz2]
  congr 1
  have hval : Int.ofNat (0 : Air.Fp).val = 0 := rfl
  rw [hval]
  congr 1
  omega

theorem liftP3_mul (a b : Air.Fp) :
    liftP3 (a * b) = P3EF3.mul (liftP3 a) (liftP3 b) := by
  unfold liftP3 P3EF3.mul
  dsimp only
  have hz : (0 : Int) % P3P = 0 := by unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]
  rw [hz]
  congr 1

theorem liftP3_sq (a : Air.Fp) :
    liftP3 (a * a) = P3EF3.sq (liftP3 a) :=
  liftP3_mul a a

theorem liftP3_scale (a : Air.Fp) (n : Nat) :
    liftP3 (a * Air.Fp.ofNat n) = P3EF3.scale (liftP3 a) (Int.ofNat n) := by
  unfold liftP3 P3EF3.scale
  have hz : (0 * Int.ofNat n : Int) % P3P = 0 := by
    rw [Int.zero_mul]; unfold P3P CashVM.WhirD13Spec.P pGoldilocks; decide
  rw [hz]
  congr 1
  show Int.ofNat ((a.val * (n % Air.P)) % Air.P) = (Int.ofNat a.val * Int.ofNat n) % P3P
  rw [int_ofNat_mod_p3P, ← airP_int_eq_p3P]
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_emod, Int.mul_emod, Int.emod_emod]

theorem liftP3_pow2k (a : Air.Fp) (k : Nat) :
    liftP3 (a ^ (2 ^ k)) = P3EF3.pow2k (liftP3 a) k := by
  induction k generalizing a with
  | zero =>
    show liftP3 (a * 1) = liftP3 a
    rw [Air.Fp.mul_one]
  | succ k ih =>
    have hpow : a ^ (2 ^ (k + 1)) = (a * a) ^ (2 ^ k) := by
      have hsq : ∀ (x : Air.Fp) (m : Nat), (x * x) ^ m = x ^ (2 * m) := by
        intro x m
        induction m with
        | zero => rfl
        | succ m ihm =>
          show (x * x) * (x * x) ^ m = x ^ (2 * (m + 1))
          rw [ihm, show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          show (x * x) * x ^ (2 * m) = x * (x * x ^ (2 * m))
          rw [Air.Fp.mul_assoc]
      rw [hsq a (2 ^ k), show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    rw [hpow, ih (a * a), liftP3_sq]
    rfl

theorem liftP3_horner (alpha : Air.Fp) (cs : List Air.Fp) :
    liftP3 (hornerFp alpha cs) =
      cs.foldl (fun acc c => P3EF3.add (P3EF3.mul acc (liftP3 alpha)) (liftP3 c)) P3EF3.zero := by
  have hgen : ∀ (xs : List Air.Fp) (acc : Air.Fp),
      liftP3 (xs.foldl (fun a c => a * alpha + c) acc) =
        xs.foldl (fun a c => P3EF3.add (P3EF3.mul a (liftP3 alpha)) (liftP3 c)) (liftP3 acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, liftP3_add, liftP3_mul]
  exact hgen cs 0

/-- Modular congruence on `P3EF3` components modulo `P` (handles unreduced `0x65` `u64` loads). -/
def p3EF3ModEq (a b : P3EF3) : Prop :=
  a.c0 % P3P = b.c0 % P3P ∧
  a.c1 % P3P = b.c1 % P3P ∧
  a.c2 % P3P = b.c2 % P3P

theorem p3EF3ModEq_refl (a : P3EF3) : p3EF3ModEq a a := ⟨rfl, rfl, rfl⟩

theorem p3EF3ModEq_of_eq {a b : P3EF3} (h : a = b) : p3EF3ModEq a b := h ▸ p3EF3ModEq_refl a

theorem p3EF3ModEq_eq_of_canon {a b : P3EF3} (ha : a.canonical) (hb : b.canonical)
    (h : p3EF3ModEq a b) : a = b := by
  rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
  rcases ha with ⟨ha0, ha1, ha2⟩; rcases hb with ⟨hb0, hb1, hb2⟩
  rcases h with ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  rw [Int.emod_eq_of_lt ha0.1 ha0.2, Int.emod_eq_of_lt hb0.1 hb0.2] at h0
  rw [Int.emod_eq_of_lt ha1.1 ha1.2, Int.emod_eq_of_lt hb1.1 hb1.2] at h1
  rw [Int.emod_eq_of_lt ha2.1 ha2.2, Int.emod_eq_of_lt hb2.1 hb2.2] at h2
  subst h0; subst h1; subst h2; rfl

theorem p3EF3ModEq_of_ofNat (n : Nat) :
    p3EF3ModEq ⟨Int.ofNat n, 0, 0⟩ (liftP3 (Air.Fp.ofNat n)) := by
  refine ⟨?_, rfl, rfl⟩
  show Int.ofNat n % P3P = Int.ofNat (n % Air.P) % P3P
  rw [int_ofNat_mod_p3P, Int.emod_emod]

theorem p3EF3ModEq_of_nonneg_int {v : Int} (hv : 0 ≤ v) :
    p3EF3ModEq ⟨v, 0, 0⟩ (liftP3 (Air.Fp.ofNat v.toNat)) := by
  have hEq : v = Int.ofNat v.toNat := (Int.toNat_of_nonneg hv).symm
  rw [hEq]
  exact p3EF3ModEq_of_ofNat v.toNat

private theorem int_add_congr_mod {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a + b) % m = (a' + b') % m := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem int_sub_congr_mod {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a - b) % m = (a' - b') % m := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem int_mul_congr_mod {a a' b b' m : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a * b) % m = (a' * b') % m := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem p3ef3_mk_eq {a0 a1 a2 b0 b1 b2 : Int}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) :
    (P3EF3.mk a0 a1 a2) = (P3EF3.mk b0 b1 b2) := by
  subst h0; subst h1; subst h2; rfl

theorem p3EF3ModEq_add_eq {a a' b b' : P3EF3} (ha : p3EF3ModEq a a') (hb : p3EF3ModEq b b') :
    P3EF3.add a b = P3EF3.add a' b' :=
  p3ef3_mk_eq (int_add_congr_mod ha.1 hb.1) (int_add_congr_mod ha.2.1 hb.2.1) (int_add_congr_mod ha.2.2 hb.2.2)

theorem p3EF3ModEq_sub_eq {a a' b b' : P3EF3} (ha : p3EF3ModEq a a') (hb : p3EF3ModEq b b') :
    P3EF3.sub a b = P3EF3.sub a' b' :=
  p3ef3_mk_eq
    (int_add_congr_mod (int_sub_congr_mod ha.1 hb.1) rfl)
    (int_add_congr_mod (int_sub_congr_mod ha.2.1 hb.2.1) rfl)
    (int_add_congr_mod (int_sub_congr_mod ha.2.2 hb.2.2) rfl)

theorem p3EF3ModEq_neg_eq {a a' : P3EF3} (ha : p3EF3ModEq a a') :
    P3EF3.neg a = P3EF3.neg a' :=
  p3ef3_mk_eq (int_sub_congr_mod rfl ha.1) (int_sub_congr_mod rfl ha.2.1) (int_sub_congr_mod rfl ha.2.2)

theorem p3EF3ModEq_mul_eq {a a' b b' : P3EF3} (ha : p3EF3ModEq a a') (hb : p3EF3ModEq b b') :
    P3EF3.mul a b = P3EF3.mul a' b' := by
  unfold P3EF3.mul
  dsimp only
  have hs0 := int_mul_congr_mod ha.1 hb.1
  have hs1 := int_add_congr_mod (int_mul_congr_mod ha.1 hb.2.1) (int_mul_congr_mod ha.2.1 hb.1)
  have hs2 := int_add_congr_mod (int_add_congr_mod (int_mul_congr_mod ha.1 hb.2.2) (int_mul_congr_mod ha.2.1 hb.2.1))
                (int_mul_congr_mod ha.2.2 hb.1)
  have hs3 := int_add_congr_mod (int_mul_congr_mod ha.2.1 hb.2.2) (int_mul_congr_mod ha.2.2 hb.2.1)
  have hs4 := int_mul_congr_mod ha.2.2 hb.2.2
  exact p3ef3_mk_eq
    (int_add_congr_mod hs0 hs3)
    (int_add_congr_mod (int_add_congr_mod hs1 hs3) hs4)
    (int_add_congr_mod hs2 hs4)

theorem p3EF3ModEq_scale_eq {a a' : P3EF3} (ha : p3EF3ModEq a a') (s : Int) :
    P3EF3.scale a s = P3EF3.scale a' s :=
  p3ef3_mk_eq (int_mul_congr_mod ha.1 rfl) (int_mul_congr_mod ha.2.1 rfl) (int_mul_congr_mod ha.2.2 rfl)

/-- Extract the 4 raw `u64le` nullifier limb integers from the 32-byte HEAD field `f5`,
    matching `P3RoleHeadValid` verbatim. -/
def p3NfLimbInt (f5 : ByteArray) (j : Fin 4) : Int :=
  let f5_1 := f5.extract 8 f5.size
  let f5_2 := f5_1.extract 8 f5_1.size
  let f5_3 := f5_2.extract 8 f5_2.size
  match j.val with
  | 0 => Int.ofNat (CashVM.decodeNatLE (f5.extract 0 8).data.toList)
  | 1 => Int.ofNat (CashVM.decodeNatLE (f5_1.extract 0 8).data.toList)
  | 2 => Int.ofNat (CashVM.decodeNatLE (f5_2.extract 0 8).data.toList)
  | _ => Int.ofNat (CashVM.decodeNatLE (f5_3.extract 0 8).data.toList)

theorem p3NfLimbInt_nonneg (f5 : ByteArray) (j : Fin 4) : 0 ≤ p3NfLimbInt f5 j := by
  unfold p3NfLimbInt; dsimp only; split <;> exact Int.natCast_nonneg _

theorem p3NfLimbInt_lt_2p64 (f5 : ByteArray) (hf5 : f5.size = 32) (j : Fin 4) :
    p3NfLimbInt f5 j < (2 ^ 64 : Int) := by
  have h8 : ∀ (bs : ByteArray), bs.size = 8 → Int.ofNat (CashVM.decodeNatLE bs.data.toList) < (2 ^ 64 : Int) := by
    intro bs hbs
    have hlt := CashVM.WhirD13Cert.decodeNatLE_lt_256_pow bs.data.toList
    have hlen : bs.data.toList.length = 8 := hbs
    rw [hlen] at hlt
    have h256 : (256 ^ 8 : Nat) = 2 ^ 64 := by decide
    rw [h256] at hlt
    exact Int.ofNat_lt.mpr hlt
  unfold p3NfLimbInt; dsimp only
  let f5_1 := f5.extract 8 f5.size
  let f5_2 := f5_1.extract 8 f5_1.size
  let f5_3 := f5_2.extract 8 f5_2.size
  have hs1 : f5_1.size = 24 := by dsimp only [f5_1]; rw [ba_size_extract f5 8 f5.size (by omega)]; omega
  have hs2 : f5_2.size = 16 := by dsimp only [f5_2]; rw [ba_size_extract f5_1 8 f5_1.size (by omega)]; omega
  have hs3 : f5_3.size = 8 := by dsimp only [f5_3]; rw [ba_size_extract f5_2 8 f5_2.size (by omega)]; omega
  split
  · exact h8 _ (by rw [ba_size_extract f5 0 8 (by decide)]; omega)
  · exact h8 _ (by change (f5_1.extract 0 8).size = 8; rw [ba_size_extract f5_1 0 8 (by decide)]; omega)
  · exact h8 _ (by change (f5_2.extract 0 8).size = 8; rw [ba_size_extract f5_2 0 8 (by decide)]; omega)
  · exact h8 _ (by change (f5_3.extract 0 8).size = 8; rw [ba_size_extract f5_3 0 8 (by decide)]; omega)

/-- Decode the 32-byte HEAD field `f5` into `Fin 4 → Air.Fp` (each `u64le` reduced mod `P`,
    exact mathematical binding enforced by `0x65`/`0x70` in `fn[1]`). -/
def decodeNf4 (f5 : ByteArray) : Fin 4 → Air.Fp :=
  fun j => Air.Fp.ofNat (p3NfLimbInt f5 j).toNat

/-- Reverse-ordered 17-element `P3EF3` list matching `p3UnpackEF3List` (`[row 16, ..., row 0]`). -/
def rowToRevP3 (row : Fin 17 → Air.Fp) : List P3EF3 :=
  ((List.finRange 17).map (fun i => liftP3 (row i))).reverse

theorem rowToRevP3_length (row : Fin 17 → Air.Fp) : (rowToRevP3 row).length = 17 := by
  simp [rowToRevP3]

theorem rowToRevP3_canon (row : Fin 17 → Air.Fp) : ∀ e ∈ rowToRevP3 row, e.canonical := by
  intro e he
  simp only [rowToRevP3, List.mem_reverse, List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  exact liftP3_canon (row i)

/-! ## Section 2: Certified Reflective Sparse Multivariate Polynomial Normalizer (`MPoly`) -/

/-- Monomial represented as a sorted ascending list of `(varIndex, exponent)` pairs. -/
abbrev Mono := List (Nat × Nat)

/-- Lexicographic monomial order on exponent vectors (strictly compatible with `monoMul`!). -/
def monoCmp : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (v1, e1) :: r1, (v2, e2) :: r2 =>
    if v1 < v2 then .gt
    else if v2 < v1 then .lt
    else if e1 < e2 then .lt
    else if e2 < e1 then .gt
    else monoCmp r1 r2

theorem monoCmp_eq_imp {m1 m2 : Mono} (h : monoCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [monoCmp] at h
  | cons a r1 ih =>
    rcases a with ⟨v1, e1⟩
    cases m2 with
    | nil => simp [monoCmp] at h
    | cons b r2 =>
      rcases b with ⟨v2, e2⟩
      unfold monoCmp at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · have hv : v1 = v2 := by omega
              have he : e1 = e2 := by omega
              rw [hv, he, ih h]

/-- Inner structural merge helper for `monoMul` (zero `WellFounded.fix`, 100% kernel-reducible!). -/
def monoMulGo (v1 e1 : Nat) (recR1 : Mono → Mono) : Mono → Mono
  | [] => (v1, e1) :: recR1 []
  | (v2, e2) :: r2 =>
    if v1 < v2 then (v1, e1) :: recR1 ((v2, e2) :: r2)
    else if v2 < v1 then (v2, e2) :: monoMulGo v1 e1 recR1 r2
    else (v1, e1 + e2) :: recR1 r2

/-- Structurally recursive sorted merge product of two monomials (kernel-reducible!). -/
def monoMul : Mono → Mono → Mono
  | [], ys => ys
  | (v1, e1) :: r1, ys => monoMulGo v1 e1 (monoMul r1) ys

/-- Evaluate a monomial under variable assignment `env : Nat → Air.Fp`. -/
def evalMono (env : Nat → Air.Fp) : Mono → Air.Fp
  | [] => 1
  | (v, e) :: r => (env v ^ e) * evalMono env r

private theorem fp_pow_add (x : Air.Fp) (a b : Nat) : x ^ (a + b) = (x ^ a) * (x ^ b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    show x ^ b = 1 * x ^ b
    rw [Air.Fp.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    show x * x ^ (k + b) = (x * x ^ k) * x ^ b
    rw [ih, Air.Fp.mul_assoc]

theorem evalMono_mul (env : Nat → Air.Fp) (m1 m2 : Mono) :
    evalMono env (monoMul m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 generalizing m2 with
  | nil => simp [monoMul, evalMono, Air.Fp.one_mul]
  | cons a r1 ih1 =>
    rcases a with ⟨v1, e1⟩
    unfold monoMul
    induction m2 with
    | nil =>
      simp only [monoMulGo, evalMono]
      rw [ih1 [], evalMono, Air.Fp.mul_one, Air.Fp.mul_one]
    | cons b r2 ih2 =>
      rcases b with ⟨v2, e2⟩
      unfold monoMulGo
      by_cases h1 : v1 < v2
      · simp only [h1, ↓reduceIte, evalMono]
        rw [ih1 ((v2, e2) :: r2), Air.Fp.mul_assoc]
        rfl
      · by_cases h2 : v2 < v1
        · simp only [h1, h2, ↓reduceIte, evalMono]
          rw [ih2]
          show (env v2 ^ e2) * ((env v1 ^ e1) * evalMono env r1 * evalMono env r2) =
               (env v1 ^ e1) * evalMono env r1 * ((env v2 ^ e2) * evalMono env r2)
          rw [← Air.Fp.mul_assoc (env v2 ^ e2), Air.Fp.mul_comm (env v2 ^ e2),
              Air.Fp.mul_assoc, Air.Fp.mul_assoc]
        · have hv : v1 = v2 := by omega
          simp only [h1, h2, ↓reduceIte, evalMono]
          rw [hv, fp_pow_add, ih1 r2]
          have h4 : ∀ a b c d : Air.Fp, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
            rw [Air.Fp.mul_assoc a b (c * d), ← Air.Fp.mul_assoc b c d, Air.Fp.mul_comm b c,
                Air.Fp.mul_assoc c b d, ← Air.Fp.mul_assoc a c (b * d)]
          exact h4 (env v2 ^ e1) (env v2 ^ e2) (evalMono env r1) (evalMono env r2)

/-- Sparse multivariate polynomial over `Air.Fp`. -/
abbrev MPoly := List (Mono × Air.Fp)

/-- Evaluate a sparse polynomial under variable assignment `env : Nat → Air.Fp`. -/
def evalMPoly (env : Nat → Air.Fp) : MPoly → Air.Fp
  | [] => 0
  | (m, c) :: r => c * evalMono env m + evalMPoly env r

def mpZero : MPoly := []

def mpConst (c : Air.Fp) : MPoly :=
  if c.val = 0 then [] else [([], c)]

def mpVar (v : Nat) : MPoly :=
  [([(v, 1)], 1)]

/-- Inner structural merge helper for `mpAdd` (zero `WellFounded.fix`, 100% kernel-reducible!). -/
def mpAddGo (m1 : Mono) (c1 : Air.Fp) (recR1 : MPoly → MPoly) : MPoly → MPoly
  | [] => (m1, c1) :: recR1 []
  | (m2, c2) :: r2 =>
    match monoCmp m1 m2 with
    | .lt => (m1, c1) :: recR1 ((m2, c2) :: r2)
    | .gt => (m2, c2) :: mpAddGo m1 c1 recR1 r2
    | .eq =>
      let s := c1 + c2
      if s.val = 0 then recR1 r2
      else (m1, s) :: recR1 r2

/-- Structurally recursive sorted sparse polynomial addition (kernel-reducible!). -/
def mpAdd : MPoly → MPoly → MPoly
  | [], q => q
  | (m1, c1) :: r1, q => mpAddGo m1 c1 (mpAdd r1) q

def mpNeg (p : MPoly) : MPoly :=
  p.map fun (m, c) => (m, -c)

def mpSub (p q : MPoly) : MPoly :=
  mpAdd p (mpNeg q)

def mpScale (s : Air.Fp) (p : MPoly) : MPoly :=
  if s.val = 0 then []
  else p.filterMap fun (m, c) =>
    let prod := c * s
    if prod.val = 0 then none else some (m, prod)

/-- Multiply every term of `p` by `c · m` in `O(|p|)` (order-preserving under `monoCmp`!). -/
def mpMulTerm (m : Mono) (c : Air.Fp) (p : MPoly) : MPoly :=
  if c.val = 0 then []
  else p.filterMap fun (m', c') =>
    let prod := c * c'
    if prod.val = 0 then none else some (monoMul m m', prod)

def mpMul (p q : MPoly) : MPoly :=
  match q with
  | [] => []
  | [(m, c)] => mpMulTerm m c p
  | _ => p.foldl (fun acc (m, c) => mpAdd acc (mpMulTerm m c q)) []

def mpHorner (alpha : MPoly) (cs : List MPoly) : MPoly :=
  cs.foldl (fun acc c => mpAdd (mpMul acc alpha) c) mpZero

private theorem fp_eq_zero_of_val {x : Air.Fp} (h : x.val = 0) : x = 0 :=
  Air.Fp.ext h

private theorem fp_add_neg (x : Air.Fp) : x + -x = 0 := by
  rw [← Air.Fp.sub_eq_add_neg, Air.Fp.sub_self]

private theorem fp_neg_add (x : Air.Fp) : -x + x = 0 := by
  rw [Air.Fp.add_comm, fp_add_neg]

theorem evalMPoly_zero (env : Nat → Air.Fp) : evalMPoly env mpZero = 0 := rfl

theorem evalMPoly_const (env : Nat → Air.Fp) (c : Air.Fp) : evalMPoly env (mpConst c) = c := by
  unfold mpConst
  split
  · rename_i h; exact (fp_eq_zero_of_val h).symm
  · simp [evalMPoly, evalMono, Air.Fp.mul_one, Air.Fp.add_zero]

theorem evalMPoly_var (env : Nat → Air.Fp) (v : Nat) : evalMPoly env (mpVar v) = env v := by
  unfold mpVar evalMPoly evalMono
  show 1 * ((env v * 1) * 1) + 0 = env v
  rw [Air.Fp.mul_one, Air.Fp.mul_one, Air.Fp.one_mul, Air.Fp.add_zero]

theorem evalMPoly_add (env : Nat → Air.Fp) (p q : MPoly) :
    evalMPoly env (mpAdd p q) = evalMPoly env p + evalMPoly env q := by
  induction p generalizing q with
  | nil => simp [mpAdd, evalMPoly, Air.Fp.zero_add]
  | cons a r1 ih1 =>
    rcases a with ⟨m1, c1⟩
    unfold mpAdd
    induction q with
    | nil =>
      simp only [mpAddGo, evalMPoly]
      rw [ih1 [], evalMPoly, Air.Fp.add_zero, Air.Fp.add_zero]
    | cons b r2 ih2 =>
      rcases b with ⟨m2, c2⟩
      unfold mpAddGo
      cases hcmp : monoCmp m1 m2 with
      | lt =>
        simp only [evalMPoly]
        rw [ih1 ((m2, c2) :: r2), evalMPoly, Air.Fp.add_assoc]
      | gt =>
        simp only [evalMPoly]
        rw [ih2, evalMPoly]
        rw [← Air.Fp.add_assoc (c2 * evalMono env m2), Air.Fp.add_comm (c2 * evalMono env m2),
            Air.Fp.add_assoc, Air.Fp.add_assoc]
      | eq =>
        have hm : m1 = m2 := monoCmp_eq_imp hcmp
        subst hm
        dsimp only
        by_cases hs : (c1 + c2).val = 0
        · simp only [hs, ↓reduceIte]
          rw [ih1 r2]
          simp only [evalMPoly]
          have hs0 : c1 + c2 = 0 := fp_eq_zero_of_val hs
          have hcomb : c1 * evalMono env m1 + evalMPoly env r1 + (c2 * evalMono env m1 + evalMPoly env r2) =
              (c1 + c2) * evalMono env m1 + (evalMPoly env r1 + evalMPoly env r2) := by
            rw [Air.Fp.right_distrib, Air.Fp.add_assoc (c1 * evalMono env m1),
                ← Air.Fp.add_assoc (evalMPoly env r1), Air.Fp.add_comm (evalMPoly env r1) (c2 * evalMono env m1),
                Air.Fp.add_assoc (c2 * evalMono env m1), ← Air.Fp.add_assoc (c1 * evalMono env m1)]
          rw [hcomb, hs0, Air.Fp.zero_mul, Air.Fp.zero_add]
        · simp only [hs, ↓reduceIte, evalMPoly]
          rw [ih1 r2, Air.Fp.right_distrib]
          rw [Air.Fp.add_assoc (c1 * evalMono env m1), Air.Fp.add_assoc (c1 * evalMono env m1),
              ← Air.Fp.add_assoc (c2 * evalMono env m1), Air.Fp.add_comm (c2 * evalMono env m1) (evalMPoly env r1),
              Air.Fp.add_assoc (evalMPoly env r1)]

theorem evalMPoly_neg (env : Nat → Air.Fp) (p : MPoly) :
    evalMPoly env (mpNeg p) = -(evalMPoly env p) := by
  induction p with
  | nil => simp [mpNeg, evalMPoly]; decide
  | cons a r ih =>
    rcases a with ⟨m, c⟩
    simp only [mpNeg, List.map_cons, evalMPoly]
    change -c * evalMono env m + evalMPoly env (mpNeg r) = -(c * evalMono env m + evalMPoly env r)
    rw [ih]
    have hnegAdd : ∀ x y : Air.Fp, -(x + y) = -x + -y := fun x y => by
      have h : (x + y) + (-x + -y) = 0 := by
        rw [Air.Fp.add_assoc x, ← Air.Fp.add_assoc y, Air.Fp.add_comm y (-x),
            Air.Fp.add_assoc (-x), fp_add_neg, Air.Fp.add_zero, fp_add_neg]
      have h2 := congrArg (fun z => -(x + y) + z) h
      rw [Air.Fp.add_zero, ← Air.Fp.add_assoc, fp_neg_add, Air.Fp.zero_add] at h2
      exact h2.symm
    have hnegMul : ∀ x y : Air.Fp, (-x) * y = -(x * y) := fun x y => by
      have h : x * y + (-x) * y = 0 := by rw [← Air.Fp.right_distrib, fp_add_neg, Air.Fp.zero_mul]
      have h2 := congrArg (fun z => -(x * y) + z) h
      rw [Air.Fp.add_zero, ← Air.Fp.add_assoc, fp_neg_add, Air.Fp.zero_add] at h2
      exact h2
    rw [hnegAdd, hnegMul]

theorem evalMPoly_sub (env : Nat → Air.Fp) (p q : MPoly) :
    evalMPoly env (mpSub p q) = evalMPoly env p - evalMPoly env q := by
  unfold mpSub
  rw [evalMPoly_add, evalMPoly_neg, Air.Fp.sub_eq_add_neg]

theorem evalMPoly_scale (env : Nat → Air.Fp) (s : Air.Fp) (p : MPoly) :
    evalMPoly env (mpScale s p) = evalMPoly env p * s := by
  unfold mpScale
  by_cases hs : s.val = 0
  · simp only [hs, ↓reduceIte, evalMPoly]
    rw [fp_eq_zero_of_val hs, Air.Fp.mul_zero]
  · simp only [hs, ↓reduceIte]
    induction p with
    | nil => simp [evalMPoly, Air.Fp.zero_mul]
    | cons a r ih =>
      rcases a with ⟨m, c⟩
      rw [List.filterMap_cons]
      dsimp only
      by_cases hp : (c * s).val = 0
      · simp only [hp, ↓reduceIte, evalMPoly]
        rw [ih, Air.Fp.right_distrib, Air.Fp.mul_assoc c, Air.Fp.mul_comm (evalMono env m) s,
            ← Air.Fp.mul_assoc c, fp_eq_zero_of_val hp, Air.Fp.zero_mul, Air.Fp.zero_add]
      · simp only [hp, ↓reduceIte, evalMPoly]
        rw [ih, Air.Fp.right_distrib, Air.Fp.mul_assoc c, Air.Fp.mul_comm s (evalMono env m),
            ← Air.Fp.mul_assoc c]

theorem evalMPoly_mulTerm (env : Nat → Air.Fp) (m : Mono) (c : Air.Fp) (p : MPoly) :
    evalMPoly env (mpMulTerm m c p) = c * evalMono env m * evalMPoly env p := by
  unfold mpMulTerm
  by_cases hc : c.val = 0
  · simp only [hc, ↓reduceIte, evalMPoly]
    rw [fp_eq_zero_of_val hc, Air.Fp.zero_mul, Air.Fp.zero_mul]
  · simp only [hc, ↓reduceIte]
    induction p with
    | nil => simp [evalMPoly, Air.Fp.mul_zero]
    | cons a r ih =>
      rcases a with ⟨m', c'⟩
      rw [List.filterMap_cons]
      dsimp only
      have hterm : c * c' * (evalMono env m * evalMono env m') =
          c * evalMono env m * (c' * evalMono env m') := by
        rw [Air.Fp.mul_assoc c, Air.Fp.mul_assoc c,
            ← Air.Fp.mul_assoc c' (evalMono env m), Air.Fp.mul_comm c' (evalMono env m),
            Air.Fp.mul_assoc (evalMono env m)]
      by_cases hp : (c * c').val = 0
      · simp only [hp, ↓reduceIte, evalMPoly]
        rw [ih, Air.Fp.left_distrib, ← hterm, fp_eq_zero_of_val hp, Air.Fp.zero_mul, Air.Fp.zero_add]
      · simp only [hp, ↓reduceIte, evalMPoly]
        rw [ih, Air.Fp.left_distrib, evalMono_mul, hterm]

theorem evalMPoly_mul (env : Nat → Air.Fp) (p q : MPoly) :
    evalMPoly env (mpMul p q) = evalMPoly env p * evalMPoly env q := by
  have hgen : ∀ (xs : MPoly) (acc : MPoly) (r : MPoly),
      evalMPoly env (xs.foldl (fun a (m, c) => mpAdd a (mpMulTerm m c r)) acc) =
        evalMPoly env acc + evalMPoly env xs * evalMPoly env r := by
    intro xs
    induction xs with
    | nil => intro acc r; simp [evalMPoly, Air.Fp.zero_mul, Air.Fp.add_zero]
    | cons a tl ih =>
      intro acc r
      rcases a with ⟨m, c⟩
      simp only [List.foldl_cons, evalMPoly]
      rw [ih, evalMPoly_add, evalMPoly_mulTerm, Air.Fp.right_distrib, Air.Fp.add_assoc]
  unfold mpMul
  match q with
  | [] => simp [evalMPoly, Air.Fp.mul_zero]
  | [(m, c)] =>
    rw [evalMPoly_mulTerm]
    simp only [evalMPoly, Air.Fp.add_zero, Air.Fp.mul_comm]
  | a :: b :: tl =>
    rw [hgen p [] (a :: b :: tl), evalMPoly, Air.Fp.zero_add]

theorem evalMPoly_horner (env : Nat → Air.Fp) (alpha : MPoly) (cs : List MPoly) :
    evalMPoly env (mpHorner alpha cs) = hornerFp (evalMPoly env alpha) (cs.map (evalMPoly env)) := by
  have hgen : ∀ (xs : List MPoly) (acc : MPoly),
      evalMPoly env (xs.foldl (fun a c => mpAdd (mpMul a alpha) c) acc) =
        (xs.map (evalMPoly env)).foldl (fun a c => a * evalMPoly env alpha + c) (evalMPoly env acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x r ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih, evalMPoly_add, evalMPoly_mul]
  unfold mpHorner hornerFp
  exact hgen cs mpZero

/-! ### Symbolic DAG Evaluator Mirroring `p3DagEvalChunks` Opcode-for-Opcode (`0x64..0x71`) -/

/-- Symbolic single-step DAG evaluator over `MPoly`, tracking `topExact` (true after arithmetic ops). -/
def p3DagEvalStepMPoly (slotBase : Nat) (fpMPolys : Nat → Option MPoly) (bs : List UInt8)
    (mpStk : List MPoly) : Option (List UInt8 × List MPoly × Bool) :=
  match bs with
  | [] => none
  | op :: rest0 =>
    if op = 0x64 then
      match rest0 with
      | kb :: rest =>
        match mpStk[mpStk.length + slotBase - 1 - kb.toNat]? with
        | some b => some (rest, b :: mpStk, false)
        | none => none
      | [] => none
    else if op = 0x65 then
      match rest0 with
      | kb :: rest =>
        match fpMPolys kb.toNat with
        | some p => some (rest, p :: mpStk, false)
        | none => none
      | [] => none
    else if op = 0x66 then
      match rest0 with
      | vb :: rest => some (rest, mpConst (Air.Fp.ofNat vb.toNat) :: mpStk, false)
      | [] => none
    else if op = 0x67 then
      match rest0 with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
        some (rest, mpConst (Air.Fp.ofNat (CashVM.decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])) :: mpStk, false)
      | _ => none
    else if op = 0x68 then
      match mpStk with
      | b :: a :: tl => some (rest0, mpAdd a b :: tl, true)
      | _ => none
    else if op = 0x69 then
      match mpStk with
      | b :: a :: tl => some (rest0, mpSub a b :: tl, true)
      | _ => none
    else if op = 0x6a then
      match mpStk with
      | a :: tl => some (rest0, mpNeg a :: tl, true)
      | _ => none
    else if op = 0x6b then
      match mpStk with
      | b :: a :: tl => some (rest0, mpMul a b :: tl, true)
      | _ => none
    else if op = 0x6c then
      match rest0, mpStk with
      | vb :: rest, a :: tl => some (rest, mpScale (Air.Fp.ofNat vb.toNat) a :: tl, true)
      | _, _ => none
    else if op = 0x6d then
      match rest0, mpStk with
      | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, a :: tl =>
        some (rest, mpScale (Air.Fp.ofNat (CashVM.decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])) a :: tl, true)
      | _, _ => none
    else if op = 0x6e then
      match rest0, mpStk, mpStk[mpStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, mpAdd a b :: tl, true)
      | _, _, _ => none
    else if op = 0x6f then
      match rest0, mpStk, mpStk[mpStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, mpSub a b :: tl, true)
      | _, _, _ => none
    else if op = 0x70 then
      match rest0, mpStk, mpStk[mpStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, mpSub b a :: tl, true)
      | _, _, _ => none
    else if op = 0x71 then
      match rest0, mpStk, mpStk[mpStk.length + slotBase - 1 - (match rest0 with | kb :: _ => kb.toNat | [] => 0)]? with
      | _ :: rest, a :: tl, some b => some (rest, mpMul a b :: tl, true)
      | _, _, _ => none
    else none

/-- Symbolic stream DAG evaluator over `MPoly`. -/
def p3DagEvalListMPoly (slotBase : Nat) (fpMPolys : Nat → Option MPoly) :
    Nat → List UInt8 → List MPoly → Bool → Option (List MPoly × Bool)
  | 0, _, _, _ => none
  | fuel + 1, bs, mpStk, _ =>
    match p3DagEvalStepMPoly slotBase fpMPolys bs mpStk with
    | none => none
    | some ([], mpStk', exact') => some (mpStk', exact')
    | some (rem, mpStk', exact') => p3DagEvalListMPoly slotBase fpMPolys fuel rem mpStk' exact'

/-- Symbolic multi-chunk DAG evaluator over `MPoly`. -/
def p3DagEvalChunksMPoly (slotBase : Nat) (fpMPolys : Nat → Option MPoly) (fuel : Nat) :
    List ByteArray → List MPoly → Bool → Option (List MPoly × Bool)
  | [], mpStk, exact => some (mpStk, exact)
  | ch :: chs, mpStk, exact =>
    match p3DagEvalListMPoly slotBase fpMPolys fuel ch.data.toList mpStk exact with
    | none => none
    | some (mpStk', exact') => p3DagEvalChunksMPoly slotBase fpMPolys fuel chs mpStk' exact'

/-- Pointwise relation between two equal-length lists (stdlib-free `Forall₂`). -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b xs ys} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)

private theorem listRel_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem listRel_append {α β : Type} {R : α → β → Prop}
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (h1 : ListRel R xs1 ys1) (h2 : ListRel R xs2 ys2) :
    ListRel R (xs1 ++ xs2) (ys1 ++ ys2) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact ListRel.cons h ih

private theorem listRel_reverse {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : ListRel R xs.reverse ys.reverse := by
  induction h with
  | nil => exact ListRel.nil
  | cons h0 _ ih =>
    simp only [List.reverse_cons]
    exact listRel_append ih (ListRel.cons h0 ListRel.nil)

private theorem listRel_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (i : Nat) :
    match xs[i]?, ys[i]? with
    | some a, some b => R a b
    | none, none => True
    | _, _ => False := by
  induction h generalizing i with
  | nil => simp
  | cons h0 _ ih =>
    cases i with
    | zero => exact h0
    | succ j => exact ih j

/-- Stack simulation relation between concrete `P3EF3` stack and symbolic `MPoly` stack. -/
def P3StackSim (env : Nat → Air.Fp) (exact : Bool) (efStk : List P3EF3) (mpStk : List MPoly) : Prop :=
  ListRel (fun e p => p3EF3ModEq e (liftP3 (evalMPoly env p))) efStk mpStk ∧
  (exact = true → match efStk, mpStk with
    | e :: _, p :: _ => e = liftP3 (evalMPoly env p)
    | _, _ => True)

private theorem p3DagEvalStep_mpoly_sound (env : Nat → Air.Fp) (slotBase : Nat)
    (fpVals : Nat → Option Int) (fpMPolys : Nat → Option MPoly)
    (hfp : ∀ k p, fpMPolys k = some p → ∃ v, fpVals k = some v ∧ 0 ≤ v ∧ evalMPoly env p = Air.Fp.ofNat v.toNat)
    (bs rem : List UInt8) (efStk : List P3EF3) (mpStk mpStk' : List MPoly) (exact exact' : Bool)
    (hsim : P3StackSim env exact efStk mpStk)
    (hstep : p3DagEvalStepMPoly slotBase fpMPolys bs mpStk = some (rem, mpStk', exact')) :
    ∃ efStk', p3DagEvalStepList slotBase fpVals bs efStk = some (rem, efStk') ∧
      P3StackSim env exact' efStk' mpStk' := by
  rcases hsim with ⟨hfa, _⟩
  have hlen : efStk.length = mpStk.length := listRel_length hfa
  cases bs with
  | nil => simp [p3DagEvalStepMPoly] at hstep
  | cons op rest0 =>
    unfold p3DagEvalStepMPoly at hstep
    unfold p3DagEvalStepList
    by_cases h64 : op = 0x64
    · simp only [h64, ↓reduceIte] at hstep ⊢
      cases rest0 with
      | nil => cases hstep
      | cons kb rest =>
        dsimp only at hstep ⊢
        have hg := listRel_getElem? hfa (mpStk.length + slotBase - 1 - kb.toNat)
        rw [hlen]
        cases hm : mpStk[mpStk.length + slotBase - 1 - kb.toNat]? with
        | none => rw [hm] at hstep; cases hstep
        | some p =>
          rw [hm] at hstep hg
          cases he : efStk[mpStk.length + slotBase - 1 - kb.toNat]? with
          | none => rw [he] at hg; exact False.elim hg
          | some e =>
            rw [he] at hg
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            exact ⟨e :: efStk, rfl, ⟨ListRel.cons hg hfa, fun h => by cases h⟩⟩
    · simp only [h64, ↓reduceIte] at hstep ⊢
      by_cases h65 : op = 0x65
      · simp only [h65, ↓reduceIte] at hstep ⊢
        cases rest0 with
        | nil => cases hstep
        | cons kb rest =>
          dsimp only at hstep ⊢
          cases hmp : fpMPolys kb.toNat with
          | none => rw [hmp] at hstep; cases hstep
          | some p =>
            rw [hmp] at hstep
            rcases hfp kb.toNat p hmp with ⟨v, hfv, hv0, hev⟩
            rw [hfv]
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨⟨v, 0, 0⟩ :: efStk, rfl, ⟨ListRel.cons ?_ hfa, fun h => by cases h⟩⟩
            rw [hev]; exact p3EF3ModEq_of_nonneg_int hv0
      · simp only [h65, ↓reduceIte] at hstep ⊢
        by_cases h66 : op = 0x66
        · simp only [h66, ↓reduceIte] at hstep ⊢
          cases rest0 with
          | nil => cases hstep
          | cons vb rest =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl, rfl⟩
            refine ⟨⟨Int.ofNat vb.toNat, 0, 0⟩ :: efStk, rfl, ⟨ListRel.cons ?_ hfa, fun h => by cases h⟩⟩
            rw [evalMPoly_const]; exact p3EF3ModEq_of_ofNat vb.toNat
        · simp only [h66, ↓reduceIte] at hstep ⊢
          by_cases h67 : op = 0x67
          · simp only [h67, ↓reduceIte] at hstep ⊢
            match rest0 with
            | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              rcases hstep with ⟨rfl, rfl, rfl⟩
              refine ⟨⟨Int.ofNat (CashVM.decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7]), 0, 0⟩ :: efStk, rfl,
                      ⟨ListRel.cons ?_ hfa, fun h => by cases h⟩⟩
              rw [evalMPoly_const]; exact p3EF3ModEq_of_ofNat _
            | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
              cases hstep
          · simp only [h67, ↓reduceIte] at hstep ⊢
            by_cases h68 : op = 0x68
            · simp only [h68, ↓reduceIte] at hstep ⊢
              cases hfa with
              | nil => cases hstep
              | @cons eb pb ef1 mp1 hb hfa1 =>
                cases hfa1 with
                | nil => cases hstep
                | @cons ea pa ef2 mp2 ha hfa2 =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl⟩
                  have heq : P3EF3.add ea eb = liftP3 (evalMPoly env (mpAdd pa pb)) := by
                    rw [p3EF3ModEq_add_eq ha hb, evalMPoly_add, liftP3_add]
                  exact ⟨P3EF3.add ea eb :: ef2, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa2, fun _ => heq⟩⟩
            · simp only [h68, ↓reduceIte] at hstep ⊢
              by_cases h69 : op = 0x69
              · simp only [h69, ↓reduceIte] at hstep ⊢
                cases hfa with
                | nil => cases hstep
                | @cons eb pb ef1 mp1 hb hfa1 =>
                  cases hfa1 with
                  | nil => cases hstep
                  | @cons ea pa ef2 mp2 ha hfa2 =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl⟩
                    have heq : P3EF3.sub ea eb = liftP3 (evalMPoly env (mpSub pa pb)) := by
                      rw [p3EF3ModEq_sub_eq ha hb, evalMPoly_sub, liftP3_sub]
                    exact ⟨P3EF3.sub ea eb :: ef2, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa2, fun _ => heq⟩⟩
              · simp only [h69, ↓reduceIte] at hstep ⊢
                by_cases h6a : op = 0x6a
                · simp only [h6a, ↓reduceIte] at hstep ⊢
                  cases hfa with
                  | nil => cases hstep
                  | @cons ea pa ef1 mp1 ha hfa1 =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                    rcases hstep with ⟨rfl, rfl, rfl⟩
                    have heq : P3EF3.neg ea = liftP3 (evalMPoly env (mpNeg pa)) := by
                      rw [p3EF3ModEq_neg_eq ha, evalMPoly_neg, liftP3_neg]
                    exact ⟨P3EF3.neg ea :: ef1, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                · simp only [h6a, ↓reduceIte] at hstep ⊢
                  by_cases h6b : op = 0x6b
                  · simp only [h6b, ↓reduceIte] at hstep ⊢
                    cases hfa with
                    | nil => cases hstep
                    | @cons eb pb ef1 mp1 hb hfa1 =>
                      cases hfa1 with
                      | nil => cases hstep
                      | @cons ea pa ef2 mp2 ha hfa2 =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                        rcases hstep with ⟨rfl, rfl, rfl⟩
                        have heq : P3EF3.mul ea eb = liftP3 (evalMPoly env (mpMul pa pb)) := by
                          rw [p3EF3ModEq_mul_eq ha hb, evalMPoly_mul, liftP3_mul]
                        exact ⟨P3EF3.mul ea eb :: ef2, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa2, fun _ => heq⟩⟩
                  · simp only [h6b, ↓reduceIte] at hstep ⊢
                    by_cases h6c : op = 0x6c
                    · simp only [h6c, ↓reduceIte] at hstep ⊢
                      cases rest0 with
                      | nil => cases hstep
                      | cons vb rest =>
                        cases hfa with
                        | nil => cases hstep
                        | @cons ea pa ef1 mp1 ha hfa1 =>
                          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                          rcases hstep with ⟨rfl, rfl, rfl⟩
                          have heq : P3EF3.scale ea (Int.ofNat vb.toNat) =
                              liftP3 (evalMPoly env (mpScale (Air.Fp.ofNat vb.toNat) pa)) := by
                            rw [p3EF3ModEq_scale_eq ha, evalMPoly_scale, liftP3_scale]
                          exact ⟨P3EF3.scale ea (Int.ofNat vb.toNat) :: ef1, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                    · simp only [h6c, ↓reduceIte] at hstep ⊢
                      by_cases h6d : op = 0x6d
                      · simp only [h6d, ↓reduceIte] at hstep ⊢
                        match rest0 with
                        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
                          cases hfa with
                          | nil => cases hstep
                          | @cons ea pa ef1 mp1 ha hfa1 =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                            rcases hstep with ⟨rfl, rfl, rfl⟩
                            have heq : P3EF3.scale ea (Int.ofNat (CashVM.decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])) =
                                liftP3 (evalMPoly env (mpScale (Air.Fp.ofNat (CashVM.decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])) pa)) := by
                              rw [p3EF3ModEq_scale_eq ha, evalMPoly_scale, liftP3_scale]
                            exact ⟨P3EF3.scale ea (Int.ofNat (CashVM.decodeNatLE [b0, b1, b2, b3, b4, b5, b6, b7])) :: ef1,
                                   rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
                          cases hstep
                      · simp only [h6d, ↓reduceIte] at hstep ⊢
                        by_cases h6e : op = 0x6e
                        · simp only [h6e, ↓reduceIte] at hstep ⊢
                          cases rest0 with
                          | nil => cases hstep
                          | cons kb rest =>
                            have hg := listRel_getElem? hfa (mpStk.length + slotBase - 1 - kb.toNat)
                            cases hfa with
                            | nil => cases hstep
                            | @cons ea pa ef1 mp1 ha hfa1 =>
                              have hlen' : (ea :: ef1).length = (pa :: mp1).length := hlen
                              rw [hlen']
                              cases hm : (pa :: mp1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                              | none => rw [hm] at hstep; cases hstep
                              | some pb =>
                                rw [hm] at hstep hg
                                cases he : (ea :: ef1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                | none => rw [he] at hg; exact False.elim hg
                                | some eb =>
                                  rw [he] at hg
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                                  rcases hstep with ⟨rfl, rfl, rfl⟩
                                  have heq : P3EF3.add ea eb = liftP3 (evalMPoly env (mpAdd pa pb)) := by
                                    rw [p3EF3ModEq_add_eq ha hg, evalMPoly_add, liftP3_add]
                                  exact ⟨P3EF3.add ea eb :: ef1, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                        · simp only [h6e, ↓reduceIte] at hstep ⊢
                          by_cases h6f : op = 0x6f
                          · simp only [h6f, ↓reduceIte] at hstep ⊢
                            cases rest0 with
                            | nil => cases hstep
                            | cons kb rest =>
                              have hg := listRel_getElem? hfa (mpStk.length + slotBase - 1 - kb.toNat)
                              cases hfa with
                              | nil => cases hstep
                              | @cons ea pa ef1 mp1 ha hfa1 =>
                                have hlen' : (ea :: ef1).length = (pa :: mp1).length := hlen
                                rw [hlen']
                                cases hm : (pa :: mp1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                | none => rw [hm] at hstep; cases hstep
                                | some pb =>
                                  rw [hm] at hstep hg
                                  cases he : (ea :: ef1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                  | none => rw [he] at hg; exact False.elim hg
                                  | some eb =>
                                    rw [he] at hg
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                                    rcases hstep with ⟨rfl, rfl, rfl⟩
                                    have heq : P3EF3.sub ea eb = liftP3 (evalMPoly env (mpSub pa pb)) := by
                                      rw [p3EF3ModEq_sub_eq ha hg, evalMPoly_sub, liftP3_sub]
                                    exact ⟨P3EF3.sub ea eb :: ef1, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                          · simp only [h6f, ↓reduceIte] at hstep ⊢
                            by_cases h70 : op = 0x70
                            · simp only [h70, ↓reduceIte] at hstep ⊢
                              cases rest0 with
                              | nil => cases hstep
                              | cons kb rest =>
                                have hg := listRel_getElem? hfa (mpStk.length + slotBase - 1 - kb.toNat)
                                cases hfa with
                                | nil => cases hstep
                                | @cons ea pa ef1 mp1 ha hfa1 =>
                                  have hlen' : (ea :: ef1).length = (pa :: mp1).length := hlen
                                  rw [hlen']
                                  cases hm : (pa :: mp1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                  | none => rw [hm] at hstep; cases hstep
                                  | some pb =>
                                    rw [hm] at hstep hg
                                    cases he : (ea :: ef1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                    | none => rw [he] at hg; exact False.elim hg
                                    | some eb =>
                                      rw [he] at hg
                                      simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                                      rcases hstep with ⟨rfl, rfl, rfl⟩
                                      have heq : P3EF3.sub eb ea = liftP3 (evalMPoly env (mpSub pb pa)) := by
                                        rw [p3EF3ModEq_sub_eq hg ha, evalMPoly_sub, liftP3_sub]
                                      exact ⟨P3EF3.sub eb ea :: ef1, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                            · simp only [h70, ↓reduceIte] at hstep ⊢
                              by_cases h71 : op = 0x71
                              · simp only [h71, ↓reduceIte] at hstep ⊢
                                cases rest0 with
                                | nil => cases hstep
                                | cons kb rest =>
                                  have hg := listRel_getElem? hfa (mpStk.length + slotBase - 1 - kb.toNat)
                                  cases hfa with
                                  | nil => cases hstep
                                  | @cons ea pa ef1 mp1 ha hfa1 =>
                                    have hlen' : (ea :: ef1).length = (pa :: mp1).length := hlen
                                    rw [hlen']
                                    cases hm : (pa :: mp1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                    | none => rw [hm] at hstep; cases hstep
                                    | some pb =>
                                      rw [hm] at hstep hg
                                      cases he : (ea :: ef1)[(pa :: mp1).length + slotBase - 1 - kb.toNat]? with
                                      | none => rw [he] at hg; exact False.elim hg
                                      | some eb =>
                                        rw [he] at hg
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                                        rcases hstep with ⟨rfl, rfl, rfl⟩
                                        have heq : P3EF3.mul ea eb = liftP3 (evalMPoly env (mpMul pa pb)) := by
                                          rw [p3EF3ModEq_mul_eq ha hg, evalMPoly_mul, liftP3_mul]
                                        exact ⟨P3EF3.mul ea eb :: ef1, rfl, ⟨ListRel.cons (p3EF3ModEq_of_eq heq) hfa1, fun _ => heq⟩⟩
                              · simp only [h71, ↓reduceIte] at hstep; cases hstep

private theorem p3DagEvalList_mpoly_sound (env : Nat → Air.Fp) (slotBase : Nat)
    (fpVals : Nat → Option Int) (fpMPolys : Nat → Option MPoly)
    (hfp : ∀ k p, fpMPolys k = some p → ∃ v, fpVals k = some v ∧ 0 ≤ v ∧ evalMPoly env p = Air.Fp.ofNat v.toNat)
    (fuel : Nat) (bs : List UInt8) (efStk : List P3EF3) (mpStk mpStk' : List MPoly)
    (exact exact' : Bool)
    (hsim : P3StackSim env exact efStk mpStk)
    (heval : p3DagEvalListMPoly slotBase fpMPolys fuel bs mpStk exact = some (mpStk', exact')) :
    ∃ efStk', p3DagEvalList slotBase fpVals fuel bs efStk = some efStk' ∧
      P3StackSim env exact' efStk' mpStk' := by
  induction fuel generalizing bs efStk mpStk exact with
  | zero => cases heval
  | succ f ih =>
    unfold p3DagEvalListMPoly at heval
    unfold p3DagEvalList
    cases hs : p3DagEvalStepMPoly slotBase fpMPolys bs mpStk with
    | none => rw [hs] at heval; cases heval
    | some st =>
      rcases st with ⟨rem, mpMid, exMid⟩
      rw [hs] at heval
      obtain ⟨efMid, hefMid, hsimMid⟩ := p3DagEvalStep_mpoly_sound env slotBase fpVals fpMPolys hfp
        bs rem efStk mpStk mpMid exact exMid hsim hs
      rw [hefMid]
      cases rem with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        exact ⟨efMid, rfl, hsimMid⟩
      | cons b tl =>
        exact ih (b :: tl) efMid mpMid exMid hsimMid heval

theorem p3DagEvalChunks_mpoly_sound (env : Nat → Air.Fp) (slotBase : Nat)
    (fpVals : Nat → Option Int) (fpMPolys : Nat → Option MPoly)
    (hfp : ∀ k p, fpMPolys k = some p → ∃ v, fpVals k = some v ∧ 0 ≤ v ∧ evalMPoly env p = Air.Fp.ofNat v.toNat)
    (fuel : Nat) (chunks : List ByteArray) (efStk : List P3EF3) (mpStk mpStk' : List MPoly)
    (exact exact' : Bool)
    (hsim : P3StackSim env exact efStk mpStk)
    (heval : p3DagEvalChunksMPoly slotBase fpMPolys fuel chunks mpStk exact = some (mpStk', exact')) :
    ∃ efStk', p3DagEvalChunks slotBase fpVals fuel chunks efStk = some efStk' ∧
      P3StackSim env exact' efStk' mpStk' := by
  induction chunks generalizing efStk mpStk exact with
  | nil =>
    simp only [p3DagEvalChunksMPoly, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨efStk, rfl, hsim⟩
  | cons ch chs ih =>
    unfold p3DagEvalChunksMPoly at heval
    unfold p3DagEvalChunks
    cases hl : p3DagEvalListMPoly slotBase fpMPolys fuel ch.data.toList mpStk exact with
    | none => rw [hl] at heval; cases heval
    | some st =>
      rcases st with ⟨mpMid, exMid⟩
      rw [hl] at heval
      obtain ⟨efMid, hefMid, hsimMid⟩ := p3DagEvalList_mpoly_sound env slotBase fpVals fpMPolys hfp
        fuel ch.data.toList efStk mpStk mpMid exact exMid hsim hl
      rw [hefMid]
      exact ih efMid mpMid exMid hsimMid heval

/-! ## Section 3: Exact Deployed Periodic Columns (`p3Fn0Rc11` & `p3Fn1Loop7`) on All 1,024 Domain Rows -/

/-- `g^32` in `Air.Fp` (`70368744161280 = p3Fn1ScaleInv = p3Fn9StepG`). -/
def p3d28Gen32 : Air.Fp := Air.Fp.ofNat 70368744161280

private theorem p3d28Gen_pow32 : p3d28DomainGen ^ 32 = p3d28SubgroupGen := by decide

private theorem p3d28Gen32_pow32 : p3d28SubgroupGen ^ 32 = 1 := by decide

private theorem fp_pow_mul (x : Air.Fp) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [Nat.mul_succ, fp_pow_add, ih, Air.Fp.mul_comm]
    rfl

private theorem fp_one_pow (k : Nat) : (1 : Air.Fp) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => show 1 * (1 : Air.Fp) ^ k = 1; rw [ih, Air.Fp.one_mul]

private theorem p3d28DomainPoint_pow32 (r : Fin 1024) :
    (p3d28DomainPoint r) ^ 32 = p3d28SubgroupGen ^ (r.val % 32) := by
  unfold p3d28DomainPoint
  rw [← fp_pow_mul, Nat.mul_comm, fp_pow_mul, p3d28Gen_pow32]
  have hdiv : r.val = 32 * (r.val / 32) + r.val % 32 := (Nat.div_add_mod r.val 32).symm
  conv => lhs; rw [hdiv]
  rw [fp_pow_add, fp_pow_mul, p3d28Gen32_pow32, fp_one_pow, Air.Fp.one_mul]

/-- Pure `z32`-parameterized Kronecker periodic evaluator (matching `p3Fn0Rc11` identically). -/
def p3Fn0Rc11FromZ32 (z32 : P3EF3) : List P3EF3 :=
  let sq5 := P3EF3.sq z32
  let sq6 := P3EF3.sq sq5
  let sq7 := P3EF3.sq sq6
  let sq8 := P3EF3.sq sq7
  let sc9 := P3EF3.scale sq8 p3Inv32
  let b0 : P3EF3 := ⟨fpAdd p3Inv32 sc9.c0, sc9.c1, sc9.c2⟩
  let b1 : P3EF3 := ⟨fpSub p3Inv32 sc9.c0, (P3P - sc9.c1) % P3P, (P3P - sc9.c2) % P3P⟩
  let l4 := p3Fn7Out sq7 p3Fn0G2 1 [b0, b1]
  let l8 := p3Fn7Out sq6 p3Fn0G4 1 l4.reverse
  let basis16 := p3Fn7Out sq5 p3Fn0G8 1 l8.reverse
  let lanes := match p3KronParseBlob 16 1431656107 714429781 p3Fn0_p5.data.toList with
    | some (steps, _) =>
      p3KronFoldLanes p3Fn0KronG0 z32 basis16 steps P3Lanes11.zero P3Lanes11.zero P3Lanes11.zero
    | none => (P3Lanes11.zero, P3Lanes11.zero, P3Lanes11.zero)
  p3Lanes11ToEF3List lanes.1 lanes.2.1 lanes.2.2

private theorem p3Fn0Rc11_eq_fromZ32 (zeta : P3EF3) :
    p3Fn0Rc11 zeta = p3Fn0Rc11FromZ32 (P3EF3.pow2k zeta 5) := by
  unfold p3Fn0Rc11 p3Fn0Rc11FromZ32 p3Fn0KronLanes p3Fn0Basis16
  cases p3KronParseBlob 16 1431656107 714429781 p3Fn0_p5.data.toList <;> rfl

set_option maxRecDepth 16384 in
private theorem p3Fn0Rc11FromZ32_32 :
    ∀ t : Fin 32,
      p3Fn0Rc11FromZ32 (liftP3 (p3d28SubgroupGen ^ t.val)) = (p3d28PerList t.val).map liftP3 := by
  decide

/-- **Exact Deployed Kronecker Periodic Equivalence across All 1,024 Domain Rows:**
    For EVERY row `r : Fin 1024`, `fn[0]`'s 16-step Kronecker fold `p3Fn0Rc11` at `g^r`
    produces the exact 11 periodic columns `[C, F, RC[7..0], Pt]` of `Air.PrivateSpendPlonky3D28`! -/
theorem p3Fn0Rc11_at_domain_row (r : Fin 1024) :
    p3Fn0Rc11 (liftP3 (p3d28DomainPoint r)) = (p3d28PerList r.val).map liftP3 := by
  rw [p3Fn0Rc11_eq_fromZ32, ← liftP3_pow2k, show 2 ^ 5 = 32 by decide, p3d28DomainPoint_pow32]
  have h32 := p3Fn0Rc11FromZ32_32 ⟨r.val % 32, Nat.mod_lt _ (by decide)⟩
  dsimp only at h32
  rw [h32]
  congr 1
  unfold p3d28PerList p3d28PerC p3d28PerF p3d28PerPt p3d28PerRC
  simp only [Nat.mod_mod]

private theorem p3Fn1Prod5FromZ32_32 :
    ∀ t : Fin 32,
      (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale (liftP3 (p3d28SubgroupGen ^ t.val)) p3Fn1ScaleInv)).1 =
        liftP3 (p3d28PerC t.val) := by
  decide

/-- **Exact Deployed `C` Selector Equivalence across All 1,024 Domain Rows:**
    For EVERY row `r : Fin 1024`, `fn[1]`'s 5-step vanishing product `p3Fn1Loop7` at `g^r`
    equals `liftP3 (p3d28PerC r.val)` (`1` iff `r % 32 = 31`, else `0`)! -/
theorem p3Fn1Prod5_at_domain_row (r : Fin 1024) :
    (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩
      (P3EF3.scale (P3EF3.pow2k (liftP3 (p3d28DomainPoint r)) 5) p3Fn1ScaleInv)).1 =
    liftP3 (p3d28PerC r.val) := by
  rw [← liftP3_pow2k, show 2 ^ 5 = 32 by decide, p3d28DomainPoint_pow32]
  have h32 := p3Fn1Prod5FromZ32_32 ⟨r.val % 32, Nat.mod_lt _ (by decide)⟩
  dsimp only at h32
  rw [h32]
  unfold p3d28PerC
  simp only [Nat.mod_mod]

/-! ## Section 4: Reflective Exact Equivalence of Deployed `fn[0]` & `fn[1]` DAGs to `Air.PrivateSpendPlonky3D28` -/

/-! ### 4A. Air 0 (`ROLE_CODE` `fn[0]`, 16 DAG Chunks, 24 Constraints `[0, 24)`) -/

/-- Variable indexing for `fn[0]`'s 47-element `P3EF3` stack (`slotBase = 1`):
    - `0`: `alpha`, `1`: `m4`, `2`: `Pt`, `3..10`: `rc[0..7]`, `11`: `F`, `12`: `C`,
    - `13..29`: `loc[0..16]`, `30..46`: `nxt[0..16]`. -/
def fn0InitMPoly47 : List MPoly :=
  ((List.finRange 17).map (fun i => mpVar (30 + i.val))).reverse ++
  ((List.finRange 17).map (fun i => mpVar (13 + i.val))).reverse ++
  [mpVar 12, mpVar 11, mpVar 10, mpVar 9, mpVar 8, mpVar 7, mpVar 6, mpVar 5, mpVar 4, mpVar 3, mpVar 2] ++
  [mpVar 1, mpVar 0]

def fn0Env (alpha m4 : Air.Fp) (loc nxt : Fin 17 → Air.Fp) (rc : Fin 8 → Air.Fp)
    (f pt c : Air.Fp) (v : Nat) : Air.Fp :=
  if v = 0 then alpha
  else if v = 1 then m4
  else if v = 2 then pt
  else if h3 : v < 11 then rc ⟨v - 3, by omega⟩
  else if v = 11 then f
  else if v = 12 then c
  else if h13 : v < 30 then loc ⟨v - 13, by omega⟩
  else if h30 : v < 47 then nxt ⟨v - 30, by omega⟩
  else 0

/-- Symbolic `M_E` row over `MPoly`. -/
def mpMeRow (x : Fin 8 → MPoly) (j : Fin 8) : MPoly :=
  (List.finRange 8).foldl (fun acc i => mpAdd acc (mpScale (p3d28MeEntry j i) (x i))) mpZero

/-- Symbolic `M_I` row over `MPoly`. -/
def mpMiRow (x : Fin 8 → MPoly) (j : Fin 8) : MPoly :=
  (List.finRange 8).foldl (fun acc i => mpAdd acc (mpScale (p3d28MiEntry j i) (x i))) mpZero

private theorem evalMPoly_meRow (env : Nat → Air.Fp) (x : Fin 8 → MPoly) (j : Fin 8) :
    evalMPoly env (mpMeRow x j) = p3d28MeRow (fun i => evalMPoly env (x i)) j := by
  have hgen : ∀ (ls : List (Fin 8)) (acc : MPoly),
      evalMPoly env (ls.foldl (fun a i => mpAdd a (mpScale (p3d28MeEntry j i) (x i))) acc) =
        ls.foldl (fun a i => a + p3d28MeEntry j i * evalMPoly env (x i)) (evalMPoly env acc) := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons i r ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, evalMPoly_add, evalMPoly_scale, Air.Fp.mul_comm (evalMPoly env (x i))]
  exact hgen (List.finRange 8) mpZero

private theorem evalMPoly_miRow (env : Nat → Air.Fp) (x : Fin 8 → MPoly) (j : Fin 8) :
    evalMPoly env (mpMiRow x j) = p3d28MiRow (fun i => evalMPoly env (x i)) j := by
  have hgen : ∀ (ls : List (Fin 8)) (acc : MPoly),
      evalMPoly env (ls.foldl (fun a i => mpAdd a (mpScale (p3d28MiEntry j i) (x i))) acc) =
        ls.foldl (fun a i => a + p3d28MiEntry j i * evalMPoly env (x i)) (evalMPoly env acc) := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons i r ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih, evalMPoly_add, evalMPoly_scale, Air.Fp.mul_comm (evalMPoly env (x i))]
  exact hgen (List.finRange 8) mpZero

/-- Symbolic 24-constraint Air 0 list over `MPoly` matching `p3d28Air0Constraints` term-for-term. -/
def fn0SpecAir0MPolys : List MPoly :=
  let s : Fin 8 → MPoly := fun i => mpVar (13 + i.val)
  let u : Fin 8 → MPoly := fun i => mpVar (21 + i.val)
  let sn : Fin 8 → MPoly := fun i => mpVar (30 + i.val)
  let rc : Fin 8 → MPoly := fun i => mpVar (3 + i.val)
  let pt := mpVar 2
  let f  := mpVar 11
  let c  := mpVar 12
  let l  := mpSub (mpSub (mpSub (mpConst 1) f) pt) c
  let aCs := (List.finRange 8).map fun i =>
    let sigma := if i.val = 0 then mpAdd f pt else f
    let x := mpAdd (s i) (rc i)
    mpMul sigma (mpSub (u i) (mpMul (mpMul x x) x))
  let bCs := (List.finRange 8).map fun i =>
    let tau := if i.val = 0 then l
               else if i.val ≤ 4 then mpAdd pt l
               else mpAdd (mpAdd pt l) c
    mpMul tau (u i)
  let cCs := (List.finRange 8).map fun j =>
    let full := mpMeRow (fun i => mpMul (mpMul (u i) (u i)) (mpAdd (s i) (rc i))) j
    let part := mpMiRow (fun i => if i.val = 0 then
        mpMul (mpMul (u ⟨0, by decide⟩) (u ⟨0, by decide⟩)) (mpAdd (s ⟨0, by decide⟩) (rc ⟨0, by decide⟩))
      else s i) j
    let lin  := mpMeRow s j
    mpSub (mpMul (mpSub (mpConst 1) c) (sn j))
          (mpAdd (mpAdd (mpMul f full) (mpMul pt part)) (mpMul l lin))
  aCs ++ bCs ++ cCs

private theorem list_append_eq {α : Type} {a1 a2 b1 b2 : List α}
    (h1 : a1 = a2) (h2 : b1 = b2) : a1 ++ b1 = a2 ++ b2 := by
  subst h1; subst h2; rfl

private theorem evalMPoly_fn0SpecAir0 (alpha m4 : Air.Fp) (loc nxt : Fin 17 → Air.Fp)
    (rc : Fin 8 → Air.Fp) (f pt c : Air.Fp) :
    fn0SpecAir0MPolys.map (evalMPoly (fn0Env alpha m4 loc nxt rc f pt c)) =
      p3d28Air0Constraints loc nxt rc f pt c := by
  let env := fn0Env alpha m4 loc nxt rc f pt c
  have hpt : env 2 = pt := rfl
  have hf  : env 11 = f := rfl
  have hc  : env 12 = c := rfl
  have hrc : ∀ i : Fin 8, env (3 + i.val) = rc i := fun i => by
    unfold env fn0Env
    simp only [show 3 + i.val ≠ 0 by omega, show 3 + i.val ≠ 1 by omega,
               show 3 + i.val ≠ 2 by omega, show 3 + i.val < 11 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg rc (Fin.ext (by dsimp only; omega))
  have hs : ∀ i : Fin 8, env (13 + i.val) = loc ⟨i.val, by omega⟩ := fun i => by
    unfold env fn0Env
    simp only [show 13 + i.val ≠ 0 by omega, show 13 + i.val ≠ 1 by omega,
               show 13 + i.val ≠ 2 by omega, show ¬ (13 + i.val < 11) by omega,
               show 13 + i.val ≠ 11 by omega, show 13 + i.val ≠ 12 by omega,
               show 13 + i.val < 30 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg loc (Fin.ext (by dsimp only; omega))
  have hu : ∀ i : Fin 8, env (21 + i.val) = loc ⟨8 + i.val, by omega⟩ := fun i => by
    unfold env fn0Env
    simp only [show 21 + i.val ≠ 0 by omega, show 21 + i.val ≠ 1 by omega,
               show 21 + i.val ≠ 2 by omega, show ¬ (21 + i.val < 11) by omega,
               show 21 + i.val ≠ 11 by omega, show 21 + i.val ≠ 12 by omega,
               show 21 + i.val < 30 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg loc (Fin.ext (by dsimp only; omega))
  have hsn : ∀ i : Fin 8, env (30 + i.val) = nxt ⟨i.val, by omega⟩ := fun i => by
    unfold env fn0Env
    simp only [show 30 + i.val ≠ 0 by omega, show 30 + i.val ≠ 1 by omega,
               show 30 + i.val ≠ 2 by omega, show ¬ (30 + i.val < 11) by omega,
               show 30 + i.val ≠ 11 by omega, show 30 + i.val ≠ 12 by omega,
               show ¬ (30 + i.val < 30) by omega, show 30 + i.val < 47 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg nxt (Fin.ext (by dsimp only; omega))
  change fn0SpecAir0MPolys.map (evalMPoly env) = p3d28Air0Constraints loc nxt rc f pt c
  unfold fn0SpecAir0MPolys p3d28Air0Constraints
  simp only [List.map_append, List.map_map]
  refine list_append_eq (list_append_eq ?_ ?_) ?_
  · apply List.map_congr_left; intro i _
    dsimp only [Function.comp]
    rw [evalMPoly_mul, evalMPoly_sub, evalMPoly_mul, evalMPoly_mul, evalMPoly_add,
        evalMPoly_var, evalMPoly_var, evalMPoly_var, hs i, hu i, hrc i]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, evalMPoly_add, evalMPoly_var, hf, hpt]
    · simp only [hi, ↓reduceIte, evalMPoly_var, hf]
  · apply List.map_congr_left; intro i _
    dsimp only [Function.comp]
    rw [evalMPoly_mul, evalMPoly_var, hu i]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, evalMPoly_sub, evalMPoly_const, evalMPoly_var, hf, hpt, hc]
    · by_cases hi4 : i.val ≤ 4 <;>
        simp only [hi0, hi4, ↓reduceIte, evalMPoly_add, evalMPoly_sub, evalMPoly_const, evalMPoly_var, hf, hpt, hc]
  · apply List.map_congr_left; intro j _
    dsimp only [Function.comp]
    rw [evalMPoly_sub, evalMPoly_mul, evalMPoly_sub, evalMPoly_const, evalMPoly_var,
        evalMPoly_add, evalMPoly_add, evalMPoly_mul, evalMPoly_mul, evalMPoly_mul,
        evalMPoly_meRow, evalMPoly_miRow, evalMPoly_meRow,
        evalMPoly_sub, evalMPoly_sub, evalMPoly_sub, evalMPoly_const,
        evalMPoly_var, evalMPoly_var, evalMPoly_var, evalMPoly_var, hf, hpt, hc, hsn j]
    have hfull : (fun i : Fin 8 => evalMPoly env (mpMul (mpMul (mpVar (21 + i.val)) (mpVar (21 + i.val)))
        (mpAdd (mpVar (13 + i.val)) (mpVar (3 + i.val))))) =
      (fun i : Fin 8 => loc ⟨8 + i.val, by omega⟩ * loc ⟨8 + i.val, by omega⟩ * (loc ⟨i.val, by omega⟩ + rc i)) := by
      funext i
      rw [evalMPoly_mul, evalMPoly_mul, evalMPoly_add, evalMPoly_var, evalMPoly_var, evalMPoly_var, hs i, hu i, hrc i]
    have hpart : (fun i : Fin 8 => evalMPoly env (if i.val = 0 then
        mpMul (mpMul (mpVar 21) (mpVar 21)) (mpAdd (mpVar 13) (mpVar 3))
      else mpVar (13 + i.val))) =
      (fun i : Fin 8 => if i.val = 0 then
        loc ⟨8, by decide⟩ * loc ⟨8, by decide⟩ * (loc ⟨0, by decide⟩ + rc ⟨0, by decide⟩)
      else loc ⟨i.val, by omega⟩) := by
      funext i
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte, evalMPoly_mul, evalMPoly_add, evalMPoly_var]; rfl
      · simp only [hi, ↓reduceIte, evalMPoly_var, hs i]
    have hlin : (fun i : Fin 8 => evalMPoly env (mpVar (13 + i.val))) =
      (fun i : Fin 8 => loc ⟨i.val, by omega⟩) := by
      funext i; rw [evalMPoly_var, hs i]
    rw [hfull, hpart, hlin]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
/-- Pure-kernel reflective check: executing ALL 16 shipped `ROLE_CODE` (`fn[0]`) DAG chunks
    symbolically over `MPoly` produces the EXACT canonical sparse polynomial `mpHorner (mpVar 0) fn0SpecAir0MPolys`! -/
private theorem p3Fn0Dag_mpoly_eq :
    (match p3DagEvalChunksMPoly 1 (fun _ => none) 50 p3Fn0DagChunks fn0InitMPoly47 false with
     | some (top :: _, true) => top == mpHorner (mpVar 0) fn0SpecAir0MPolys
     | _ => false) = true := by
  decide

/-- **Exact Deployed `fn[0]` (`ROLE_CODE`, 16 DAG Chunks) Air 0 Equivalence Theorem:**
    For ANY base-field `(alpha, m4, loc, nxt, rc, f, pt, c)`, evaluating shipped `p3Fn0Air0Eval`
    on the lifted 47-element stack produces the EXACT Horner fold of all 24
    `Air.PrivateSpendPlonky3D28.p3d28Air0Constraints`! -/
theorem p3Fn0Air0Eval_eq_air0 (alpha m4 : Air.Fp) (loc nxt : Fin 17 → Air.Fp)
    (rc : Fin 8 → Air.Fp) (f pt c : Air.Fp) :
    let rc11 : List P3EF3 :=
      [c, f, rc ⟨7, by decide⟩, rc ⟨6, by decide⟩, rc ⟨5, by decide⟩, rc ⟨4, by decide⟩,
       rc ⟨3, by decide⟩, rc ⟨2, by decide⟩, rc ⟨1, by decide⟩, rc ⟨0, by decide⟩, pt].map liftP3
    let initEf47 : List P3EF3 := rowToRevP3 nxt ++ rowToRevP3 loc ++ rc11 ++ [liftP3 m4, liftP3 alpha]
    p3Fn0Air0Eval initEf47 =
      liftP3 (hornerFp alpha (p3d28Air0Constraints loc nxt rc f pt c)) := by
  intro rc11 initEf47
  let env := fn0Env alpha m4 loc nxt rc f pt c
  have hsim0 : P3StackSim env false initEf47 fn0InitMPoly47 := by
    refine ⟨?_, fun h => by cases h⟩
    have hrev : ∀ (base : Nat) (row : Fin 17 → Air.Fp),
        (∀ i : Fin 17, env (base + i.val) = row i) →
        ListRel (fun e p => p3EF3ModEq e (liftP3 (evalMPoly env p)))
          (rowToRevP3 row) (((List.finRange 17).map (fun i => mpVar (base + i.val))).reverse) := by
      intro base row hrow
      unfold rowToRevP3
      apply listRel_reverse
      have hmap : ∀ (ls : List (Fin 17)),
          ListRel (fun e p => p3EF3ModEq e (liftP3 (evalMPoly env p)))
            (ls.map (fun i => liftP3 (row i))) (ls.map (fun i => mpVar (base + i.val))) := by
        intro ls; induction ls with
        | nil => exact ListRel.nil
        | cons i r ih =>
          exact ListRel.cons (by rw [evalMPoly_var, hrow i]; exact p3EF3ModEq_refl _) ih
      exact hmap (List.finRange 17)
    have hloc : ∀ i : Fin 17, env (13 + i.val) = loc i := fun i => by
      unfold env fn0Env
      simp only [show 13 + i.val ≠ 0 by omega, show 13 + i.val ≠ 1 by omega,
                 show 13 + i.val ≠ 2 by omega, show ¬ (13 + i.val < 11) by omega,
                 show 13 + i.val ≠ 11 by omega, show 13 + i.val ≠ 12 by omega,
                 show 13 + i.val < 30 by omega, ↓reduceIte, ↓reduceDIte]
      exact congrArg loc (Fin.ext (by dsimp only; omega))
    have hnxt : ∀ i : Fin 17, env (30 + i.val) = nxt i := fun i => by
      unfold env fn0Env
      simp only [show 30 + i.val ≠ 0 by omega, show 30 + i.val ≠ 1 by omega,
                 show 30 + i.val ≠ 2 by omega, show ¬ (30 + i.val < 11) by omega,
                 show 30 + i.val ≠ 11 by omega, show 30 + i.val ≠ 12 by omega,
                 show ¬ (30 + i.val < 30) by omega, show 30 + i.val < 47 by omega, ↓reduceIte, ↓reduceDIte]
      exact congrArg nxt (Fin.ext (by dsimp only; omega))
    unfold initEf47 fn0InitMPoly47
    apply listRel_append
    · apply listRel_append
      · apply listRel_append
        · exact hrev 30 nxt hnxt
        · exact hrev 13 loc hloc
      · unfold rc11
        repeat (first | exact ListRel.nil | apply ListRel.cons; · (rw [evalMPoly_var]; exact p3EF3ModEq_refl _))
    · repeat (first | exact ListRel.nil | apply ListRel.cons; · (rw [evalMPoly_var]; exact p3EF3ModEq_refl _))
  have hchk := p3Fn0Dag_mpoly_eq
  cases hm : p3DagEvalChunksMPoly 1 (fun _ => none) 50 p3Fn0DagChunks fn0InitMPoly47 false with
  | none => rw [hm] at hchk; cases hchk
  | some st =>
    rcases st with ⟨mpOut, exOut⟩
    rw [hm] at hchk
    cases mpOut with
    | nil => cases hchk
    | cons top tl =>
      cases exOut with
      | false => cases hchk
      | true =>
        have htopEq : top = mpHorner (mpVar 0) fn0SpecAir0MPolys := eq_of_beq hchk
        obtain ⟨efOut, hefOut, hsimOut⟩ := p3DagEvalChunks_mpoly_sound env 1 (fun _ => none) (fun _ => none)
          (fun _ _ h => by cases h) 50 p3Fn0DagChunks initEf47 fn0InitMPoly47 (top :: tl) false true hsim0 hm
        unfold p3Fn0Air0Eval
        rw [hefOut]
        cases efOut with
        | nil => exact False.elim (by cases hsimOut.1)
        | cons air0 efTl =>
          have hExact := hsimOut.2 rfl
          dsimp only at hExact ⊢
          rw [hExact, htopEq, evalMPoly_horner, evalMPoly_var]
          have hspec := evalMPoly_fn0SpecAir0 alpha m4 loc nxt rc f pt c
          rw [hspec]
          rfl

/-! ### 4B. Air 1 (`ROLE_HEAD` `fn[1]`, 5 DAG Chunks, 29 Constraints `[24, 53)`) -/

/-- Variable indexing for `fn[1]`'s 42-element `P3EF3` stack (`slotBase = 2`) + 4 `0x65` FP slots:
    - `0`: `alpha`, `1`: `z1024`, `2`: `z1024_m1`, `3`: `pm1gh`, `4`: `p1024gh`, `5`: `p1024m1`,
      `6`: `pm1gh2`, `7`: `prod5` (`C`),
    - `8..24`: `loc[0..16]`, `25..41`: `nxt[0..16]`,
    - `42..45`: `nf[0..3]` (read via `0x65` slots `1..4`). -/
def fn1InitMPoly42 : List MPoly :=
  ((List.finRange 17).map (fun i => mpVar (25 + i.val))).reverse ++
  ((List.finRange 17).map (fun i => mpVar (8 + i.val))).reverse ++
  [mpVar 7, mpVar 6, mpVar 5, mpVar 4, mpVar 3, mpVar 2, mpVar 1, mpVar 0]

def fn1FpMPolys : Nat → Option MPoly
  | 1 => some (mpVar 42)
  | 2 => some (mpVar 43)
  | 3 => some (mpVar 44)
  | 4 => some (mpVar 45)
  | _ => none

def fn1Env (alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c : Air.Fp)
    (loc nxt : Fin 17 → Air.Fp) (nf : Fin 4 → Air.Fp) (v : Nat) : Air.Fp :=
  if v = 0 then alpha
  else if v = 1 then z1024
  else if v = 2 then z1024_m1
  else if v = 3 then pm1gh
  else if v = 4 then p1024gh
  else if v = 5 then p1024m1
  else if v = 6 then pm1gh2
  else if v = 7 then c
  else if h8 : v < 25 then loc ⟨v - 8, by omega⟩
  else if h25 : v < 42 then nxt ⟨v - 25, by omega⟩
  else if h42 : v < 46 then nf ⟨v - 42, by omega⟩
  else 0

/-- Symbolic 29-constraint Air 1 list over `MPoly` matching `p3d28Air1ConstraintsScaled`
    with hardcoded `ROOT_T0` and `IV_NF`. -/
def fn1SpecAir1MPolys : List MPoly :=
  let s : Fin 8 → MPoly := fun i => mpVar (8 + i.val)
  let u : Fin 8 → MPoly := fun i => mpVar (16 + i.val)
  let z : MPoly := mpVar 24
  let sn : Fin 8 → MPoly := fun i => mpVar (25 + i.val)
  let zn : MPoly := mpVar 41
  let u4 : MPoly := mpVar 20
  let pm1gh   := mpVar 3
  let p1024gh := mpVar 4
  let p1024m1 := mpVar 5
  let pm1gh2  := mpVar 6
  let c       := mpVar 7
  let nf : Fin 4 → MPoly := fun j => mpVar (42 + j.val)
  let dCs := (List.finRange 8).map fun j =>
    let w := if h : j.val < 4 then
      mpAdd (s j) (mpMul u4 (mpSub (u j) (s j)))
    else
      let j' : Fin 8 := ⟨j.val - 4, by omega⟩
      mpAdd (u j') (mpMul u4 (mpSub (s j') (u j')))
    mpMul (mpMul pm1gh2 c) (mpSub (sn j) w)
  let eC  := mpMul pm1gh (mpMul (mpMul c u4) (mpSub u4 (mpConst 1)))
  let f0C := mpMul p1024gh (mpSub z (mpConst 1))
  let f1C := mpMul pm1gh2 (mpSub zn (mpMul (mpSub (mpConst 1) c) z))
  let f2C := mpMul pm1gh (mpMul (mpMul c z) u4)
  let gCs := (List.finRange 4).map fun k => mpMul p1024gh (mpSub (s ⟨4 + k.val, by omega⟩) (mpConst (IV_NF k)))
  let hCs := (List.finRange 4).map fun j => mpMul pm1gh (mpMul (mpMul c z) (mpSub (s ⟨j.val, by omega⟩) (nf j)))
  let iCs := (List.finRange 4).map fun j => mpMul p1024m1 (mpSub (s ⟨j.val, by omega⟩) (mpConst (ROOT_T0 j)))
  let jCs := (List.finRange 5).map fun i => mpMul p1024m1 (u ⟨i.val, by omega⟩)
  dCs ++ [eC, f0C, f1C, f2C] ++ gCs ++ hCs ++ iCs ++ jCs

private theorem evalMPoly_fn1SpecAir1 (alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c : Air.Fp)
    (loc nxt : Fin 17 → Air.Fp) (nf : Fin 4 → Air.Fp) :
    fn1SpecAir1MPolys.map (evalMPoly (fn1Env alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c loc nxt nf)) =
      p3d28Air1ConstraintsScaled loc nxt c ROOT_T0 nf pm1gh p1024gh p1024m1 pm1gh2 := by
  let env := fn1Env alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c loc nxt nf
  have hpm1gh : env 3 = pm1gh := rfl
  have hp1024gh : env 4 = p1024gh := rfl
  have hp1024m1 : env 5 = p1024m1 := rfl
  have hpm1gh2 : env 6 = pm1gh2 := rfl
  have hc : env 7 = c := rfl
  have hsN : ∀ (n : Nat) (hn : n < 8), env (8 + n) = loc ⟨n, by omega⟩ := fun n hn => by
    unfold env fn1Env
    simp only [show 8 + n ≠ 0 by omega, show 8 + n ≠ 1 by omega, show 8 + n ≠ 2 by omega,
               show 8 + n ≠ 3 by omega, show 8 + n ≠ 4 by omega, show 8 + n ≠ 5 by omega,
               show 8 + n ≠ 6 by omega, show 8 + n ≠ 7 by omega, show 8 + n < 25 by omega,
               ↓reduceIte, ↓reduceDIte]
    exact congrArg loc (Fin.ext (by dsimp only; omega))
  have huN : ∀ (n : Nat) (hn : n < 8), env (16 + n) = loc ⟨8 + n, by omega⟩ := fun n hn => by
    unfold env fn1Env
    simp only [show 16 + n ≠ 0 by omega, show 16 + n ≠ 1 by omega, show 16 + n ≠ 2 by omega,
               show 16 + n ≠ 3 by omega, show 16 + n ≠ 4 by omega, show 16 + n ≠ 5 by omega,
               show 16 + n ≠ 6 by omega, show 16 + n ≠ 7 by omega, show 16 + n < 25 by omega,
               ↓reduceIte, ↓reduceDIte]
    exact congrArg loc (Fin.ext (by dsimp only; omega))
  have hz : env 24 = loc ⟨16, by decide⟩ := rfl
  have hu4 : env 20 = loc ⟨12, by decide⟩ := rfl
  have hsn : ∀ i : Fin 8, env (25 + i.val) = nxt ⟨i.val, by omega⟩ := fun i => by
    unfold env fn1Env
    simp only [show 25 + i.val ≠ 0 by omega, show 25 + i.val ≠ 1 by omega, show 25 + i.val ≠ 2 by omega,
               show 25 + i.val ≠ 3 by omega, show 25 + i.val ≠ 4 by omega, show 25 + i.val ≠ 5 by omega,
               show 25 + i.val ≠ 6 by omega, show 25 + i.val ≠ 7 by omega, show ¬ (25 + i.val < 25) by omega,
               show 25 + i.val < 42 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg nxt (Fin.ext (by dsimp only; omega))
  have hzn : env 41 = nxt ⟨16, by decide⟩ := rfl
  have hnf : ∀ j : Fin 4, env (42 + j.val) = nf j := fun j => by
    unfold env fn1Env
    simp only [show 42 + j.val ≠ 0 by omega, show 42 + j.val ≠ 1 by omega, show 42 + j.val ≠ 2 by omega,
               show 42 + j.val ≠ 3 by omega, show 42 + j.val ≠ 4 by omega, show 42 + j.val ≠ 5 by omega,
               show 42 + j.val ≠ 6 by omega, show 42 + j.val ≠ 7 by omega, show ¬ (42 + j.val < 25) by omega,
               show ¬ (42 + j.val < 42) by omega, show 42 + j.val < 46 by omega, ↓reduceIte, ↓reduceDIte]
    exact congrArg nf (Fin.ext (by dsimp only; omega))
  change fn1SpecAir1MPolys.map (evalMPoly env) =
    p3d28Air1ConstraintsScaled loc nxt c ROOT_T0 nf pm1gh p1024gh p1024m1 pm1gh2
  unfold fn1SpecAir1MPolys p3d28Air1ConstraintsScaled
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine list_append_eq (list_append_eq (list_append_eq (list_append_eq (list_append_eq ?_ ?_) ?_) ?_) ?_) ?_
  · apply List.map_congr_left; intro j _
    dsimp only [Function.comp]
    rw [evalMPoly_mul, evalMPoly_mul, evalMPoly_sub, evalMPoly_var, evalMPoly_var, evalMPoly_var,
        hpm1gh2, hc, hsn]
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceDIte, evalMPoly_add, evalMPoly_mul, evalMPoly_sub, evalMPoly_var,
                 hsN j.val j.isLt, huN j.val j.isLt, hu4]
    · simp only [hj, ↓reduceDIte, evalMPoly_add, evalMPoly_mul, evalMPoly_sub, evalMPoly_var,
                 hsN (j.val - 4) (by omega), huN (j.val - 4) (by omega), hu4]
  · simp only [evalMPoly_mul, evalMPoly_sub, evalMPoly_const, evalMPoly_var,
               hpm1gh, hp1024gh, hpm1gh2, hc, hz, hzn, hu4]
  · apply List.map_congr_left; intro k _
    dsimp only [Function.comp]
    simp only [evalMPoly_mul, evalMPoly_sub, evalMPoly_const, evalMPoly_var, hp1024gh,
               hsN (4 + k.val) (by omega)]
  · apply List.map_congr_left; intro j _
    dsimp only [Function.comp]
    simp only [evalMPoly_mul, evalMPoly_sub, evalMPoly_var, hpm1gh, hc, hz, hnf,
               hsN j.val (by omega)]
  · apply List.map_congr_left; intro j _
    dsimp only [Function.comp]
    simp only [evalMPoly_mul, evalMPoly_sub, evalMPoly_const, evalMPoly_var, hp1024m1,
               hsN j.val (by omega)]
  · apply List.map_congr_left; intro i _
    dsimp only [Function.comp]
    simp only [evalMPoly_mul, evalMPoly_var, hp1024m1, huN i.val (by omega)]

/-- Pure-kernel reflective check: executing ALL 5 shipped `ROLE_HEAD` (`fn[1]`) DAG chunks
    symbolically over `MPoly` produces the EXACT canonical sparse polynomial `mpHorner (mpVar 0) fn1SpecAir1MPolys`! -/
private theorem p3Fn1Dag_mpoly_eq :
    (match p3DagEvalChunksMPoly 2 fn1FpMPolys 50 p3Fn1DagChunks fn1InitMPoly42 false with
     | some (top :: _, true) => top == mpHorner (mpVar 0) fn1SpecAir1MPolys
     | _ => false) = true := by
  decide

/-- **Exact Deployed `fn[1]` (`ROLE_HEAD`, 5 DAG Chunks) Air 1 Equivalence Theorem (Scaled Form):**
    For ANY non-negative `u0..u3 : Int` (e.g. raw `u64le` limbs from `f5`), ANY base-field
    `(alpha, z1024, z1024_m1, pm1gh, p1024gh, p1024m1, pm1gh2, c, loc, nxt)`, evaluating shipped
    `p3Fn1Air1Eval` on the lifted 42-element stack produces the EXACT Horner fold of all 29
    `Air.PrivateSpendPlonky3D28.p3d28Air1ConstraintsScaled` against `ROOT_T0`, `IV_NF`, and
    `u_j mod P`! -/
theorem p3Fn1Air1Eval_eq_air1_scaled
    (u0 u1 u2 u3 : Int) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) (hu3 : 0 ≤ u3)
    (alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c : Air.Fp)
    (loc nxt : Fin 17 → Air.Fp) :
    let nf : Fin 4 → Air.Fp := fun j =>
      match j.val with
      | 0 => Air.Fp.ofNat u0.toNat
      | 1 => Air.Fp.ofNat u1.toNat
      | 2 => Air.Fp.ofNat u2.toNat
      | _ => Air.Fp.ofNat u3.toNat
    let initEf42 : List P3EF3 :=
      rowToRevP3 nxt ++ rowToRevP3 loc ++
      [liftP3 c, liftP3 pm1gh2, liftP3 p1024m1, liftP3 p1024gh, liftP3 pm1gh,
       liftP3 z1024_m1, liftP3 z1024, liftP3 alpha]
    p3Fn1Air1Eval u0 u1 u2 u3 initEf42 =
      liftP3 (hornerFp alpha (p3d28Air1ConstraintsScaled loc nxt c ROOT_T0 nf pm1gh p1024gh p1024m1 pm1gh2)) := by
  intro nf initEf42
  let env := fn1Env alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c loc nxt nf
  have hfp : ∀ k p, fn1FpMPolys k = some p →
      ∃ v, p3Fn1FpVals u0 u1 u2 u3 k = some v ∧ 0 ≤ v ∧ evalMPoly env p = Air.Fp.ofNat v.toNat := by
    intro k p hk
    match k with
    | 1 => simp only [fn1FpMPolys, Option.some.injEq] at hk; subst hk; exact ⟨u0, rfl, hu0, by rw [evalMPoly_var]; rfl⟩
    | 2 => simp only [fn1FpMPolys, Option.some.injEq] at hk; subst hk; exact ⟨u1, rfl, hu1, by rw [evalMPoly_var]; rfl⟩
    | 3 => simp only [fn1FpMPolys, Option.some.injEq] at hk; subst hk; exact ⟨u2, rfl, hu2, by rw [evalMPoly_var]; rfl⟩
    | 4 => simp only [fn1FpMPolys, Option.some.injEq] at hk; subst hk; exact ⟨u3, rfl, hu3, by rw [evalMPoly_var]; rfl⟩
    | 0 => cases hk
    | _ + 5 => cases hk
  have hsim0 : P3StackSim env false initEf42 fn1InitMPoly42 := by
    refine ⟨?_, fun h => by cases h⟩
    have hrev : ∀ (base : Nat) (row : Fin 17 → Air.Fp),
        (∀ i : Fin 17, env (base + i.val) = row i) →
        ListRel (fun e p => p3EF3ModEq e (liftP3 (evalMPoly env p)))
          (rowToRevP3 row) (((List.finRange 17).map (fun i => mpVar (base + i.val))).reverse) := by
      intro base row hrow
      unfold rowToRevP3
      apply listRel_reverse
      have hmap : ∀ (ls : List (Fin 17)),
          ListRel (fun e p => p3EF3ModEq e (liftP3 (evalMPoly env p)))
            (ls.map (fun i => liftP3 (row i))) (ls.map (fun i => mpVar (base + i.val))) := by
        intro ls; induction ls with
        | nil => exact ListRel.nil
        | cons i r ih =>
          exact ListRel.cons (by rw [evalMPoly_var, hrow i]; exact p3EF3ModEq_refl _) ih
      exact hmap (List.finRange 17)
    have hloc : ∀ i : Fin 17, env (8 + i.val) = loc i := fun i => by
      unfold env fn1Env
      simp only [show 8 + i.val ≠ 0 by omega, show 8 + i.val ≠ 1 by omega, show 8 + i.val ≠ 2 by omega,
                 show 8 + i.val ≠ 3 by omega, show 8 + i.val ≠ 4 by omega, show 8 + i.val ≠ 5 by omega,
                 show 8 + i.val ≠ 6 by omega, show 8 + i.val ≠ 7 by omega, show 8 + i.val < 25 by omega,
                 ↓reduceIte, ↓reduceDIte]
      exact congrArg loc (Fin.ext (by dsimp only; omega))
    have hnxt : ∀ i : Fin 17, env (25 + i.val) = nxt i := fun i => by
      unfold env fn1Env
      simp only [show 25 + i.val ≠ 0 by omega, show 25 + i.val ≠ 1 by omega, show 25 + i.val ≠ 2 by omega,
                 show 25 + i.val ≠ 3 by omega, show 25 + i.val ≠ 4 by omega, show 25 + i.val ≠ 5 by omega,
                 show 25 + i.val ≠ 6 by omega, show 25 + i.val ≠ 7 by omega, show ¬ (25 + i.val < 25) by omega,
                 show 25 + i.val < 42 by omega, ↓reduceIte, ↓reduceDIte]
      exact congrArg nxt (Fin.ext (by dsimp only; omega))
    unfold initEf42 fn1InitMPoly42
    apply listRel_append
    · apply listRel_append
      · exact hrev 25 nxt hnxt
      · exact hrev 8 loc hloc
    · repeat (first | exact ListRel.nil | apply ListRel.cons; · (rw [evalMPoly_var]; exact p3EF3ModEq_refl _))
  have hchk := p3Fn1Dag_mpoly_eq
  cases hm : p3DagEvalChunksMPoly 2 fn1FpMPolys 50 p3Fn1DagChunks fn1InitMPoly42 false with
  | none => rw [hm] at hchk; cases hchk
  | some st =>
    rcases st with ⟨mpOut, exOut⟩
    rw [hm] at hchk
    cases mpOut with
    | nil => cases hchk
    | cons top tl =>
      cases exOut with
      | false => cases hchk
      | true =>
        have htopEq : top = mpHorner (mpVar 0) fn1SpecAir1MPolys := eq_of_beq hchk
        obtain ⟨efOut, hefOut, hsimOut⟩ := p3DagEvalChunks_mpoly_sound env 2 (p3Fn1FpVals u0 u1 u2 u3) fn1FpMPolys
          hfp 50 p3Fn1DagChunks initEf42 fn1InitMPoly42 (top :: tl) false true hsim0 hm
        unfold p3Fn1Air1Eval
        rw [hefOut]
        cases efOut with
        | nil => exact False.elim (by cases hsimOut.1)
        | cons air1 efTl =>
          have hExact := hsimOut.2 rfl
          dsimp only at hExact ⊢
          rw [hExact, htopEq, evalMPoly_horner, evalMPoly_var]
          have hspec := evalMPoly_fn1SpecAir1 alpha z1024 z1024_m1 pm1gh p1024gh p1024m1 pm1gh2 c loc nxt nf
          rw [hspec]
          rfl

/-- **Exact Deployed `fn[1]` Air 1 Equivalence on Unscaled Domain Selectors (`pm1gh = 1`):**
    Specializes `p3Fn1Air1Eval_eq_air1_scaled` to `f5 : ByteArray` and unscaled selectors
    `(isFirst, isLast, isTrans)`. -/
theorem p3Fn1Air1Eval_eq_air1 (f5 : ByteArray)
    (alpha z1024 z1024_m1 isFirst isLast isTrans c : Air.Fp)
    (loc nxt : Fin 17 → Air.Fp) :
    let initEf42 : List P3EF3 :=
      rowToRevP3 nxt ++ rowToRevP3 loc ++
      [liftP3 c, liftP3 isTrans, liftP3 isLast, liftP3 isFirst, liftP3 1,
       liftP3 z1024_m1, liftP3 z1024, liftP3 alpha]
    p3Fn1Air1Eval (p3NfLimbInt f5 ⟨0, by decide⟩) (p3NfLimbInt f5 ⟨1, by decide⟩)
      (p3NfLimbInt f5 ⟨2, by decide⟩) (p3NfLimbInt f5 ⟨3, by decide⟩) initEf42 =
      liftP3 (hornerFp alpha (p3d28Air1Constraints loc nxt c ROOT_T0 (decodeNf4 f5) isFirst isLast isTrans)) := by
  intro initEf42
  have h := p3Fn1Air1Eval_eq_air1_scaled
    (p3NfLimbInt f5 ⟨0, by decide⟩) (p3NfLimbInt f5 ⟨1, by decide⟩)
    (p3NfLimbInt f5 ⟨2, by decide⟩) (p3NfLimbInt f5 ⟨3, by decide⟩)
    (p3NfLimbInt_nonneg f5 ⟨0, by decide⟩) (p3NfLimbInt_nonneg f5 ⟨1, by decide⟩)
    (p3NfLimbInt_nonneg f5 ⟨2, by decide⟩) (p3NfLimbInt_nonneg f5 ⟨3, by decide⟩)
    alpha z1024 z1024_m1 1 isFirst isLast isTrans c loc nxt
  dsimp only at h
  have hnf : (fun j : Fin 4 =>
      match j.val with
      | 0 => Air.Fp.ofNat (p3NfLimbInt f5 ⟨0, by decide⟩).toNat
      | 1 => Air.Fp.ofNat (p3NfLimbInt f5 ⟨1, by decide⟩).toNat
      | 2 => Air.Fp.ofNat (p3NfLimbInt f5 ⟨2, by decide⟩).toNat
      | _ => Air.Fp.ofNat (p3NfLimbInt f5 ⟨3, by decide⟩).toNat) = decodeNf4 f5 := by
    funext ⟨jv, hj⟩
    have hc : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  rw [hnf, p3d28Air1ConstraintsScaled_one] at h
  exact h

/-! ### 4C. Exact Combined 53-Constraint Composition (`ROLE_CODE` + `ROLE_HEAD` `p3Fn1AirQuotientEq` LHS) -/

private theorem hornerFp_append (alpha : Air.Fp) (xs ys : List Air.Fp) :
    hornerFp alpha (xs ++ ys) = hornerFp alpha xs * (alpha ^ ys.length) + hornerFp alpha ys := by
  have hgen : ∀ (zs : List Air.Fp) (acc : Air.Fp),
      zs.foldl (fun a c => a * alpha + c) acc = acc * (alpha ^ zs.length) + hornerFp alpha zs := by
    intro zs
    induction zs with
    | nil =>
      intro acc
      show acc = acc * 1 + 0
      rw [Air.Fp.mul_one, Air.Fp.add_zero]
    | cons z r ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (acc * alpha + z)]
      unfold hornerFp
      simp only [List.foldl_cons, Air.Fp.zero_mul, Air.Fp.zero_add]
      rw [ih z, Air.Fp.right_distrib, Air.Fp.add_assoc, Air.Fp.mul_assoc]
      have hpow : alpha * alpha ^ r.length = alpha ^ (r.length + 1) := rfl
      rw [hpow]; rfl
  unfold hornerFp
  rw [List.foldl_append]
  exact hgen ys (xs.foldl (fun a c => a * alpha + c) 0)

private theorem hornerFp_map_mul (alpha m : Air.Fp) (cs : List Air.Fp) :
    hornerFp alpha (cs.map (m * ·)) = m * hornerFp alpha cs := by
  have hgen : ∀ (xs : List Air.Fp) (acc : Air.Fp),
      (xs.map (m * ·)).foldl (fun a c => a * alpha + c) (m * acc) =
        m * xs.foldl (fun a c => a * alpha + c) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x r ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hstep : m * acc * alpha + m * x = m * (acc * alpha + x) := by
        rw [Air.Fp.mul_assoc, ← Air.Fp.left_distrib]
      rw [hstep, ih]
  unfold hornerFp
  simpa [Air.Fp.mul_zero] using hgen cs 0

/-- Exact `a^29` addition chain used in `ROLE_HEAD` `p3Fn1AirQuotientEq`. -/
def p3Alpha29 (a : P3EF3) : P3EF3 :=
  let a2 := P3EF3.sq a
  let a4 := P3EF3.sq a2
  let a5 := P3EF3.mul a a4
  let a8 := P3EF3.sq a4
  let a13 := P3EF3.mul a5 a8
  let a16 := P3EF3.sq a8
  P3EF3.mul a13 a16

theorem p3Alpha29_liftP3 (alpha : Air.Fp) :
    p3Alpha29 (liftP3 alpha) = liftP3 (alpha ^ 29) := by
  have hlet : ∀ (a a2 a4 a5 a8 a13 a16 : P3EF3),
      a2 = P3EF3.sq a → a4 = P3EF3.sq a2 → a5 = P3EF3.mul a a4 →
      a8 = P3EF3.sq a4 → a13 = P3EF3.mul a5 a8 → a16 = P3EF3.sq a8 →
      p3Alpha29 a = P3EF3.mul a13 a16 := by
    intro a a2 a4 a5 a8 a13 a16 h2 h4 h5 h8 h13 h16
    subst h2 h4 h5 h8 h13 h16; rfl
  have h1 : alpha = alpha ^ 1 := by show alpha = alpha * 1; rw [Air.Fp.mul_one]
  have ha2 : liftP3 (alpha ^ 2) = P3EF3.sq (liftP3 alpha) := by
    rw [← liftP3_sq]; congr 1
    conv => rhs; rw [h1]
    exact fp_pow_add alpha 1 1
  have ha4 : liftP3 (alpha ^ 4) = P3EF3.sq (liftP3 (alpha ^ 2)) := by
    rw [← liftP3_sq, ← fp_pow_add]
  have ha5 : liftP3 (alpha ^ 5) = P3EF3.mul (liftP3 alpha) (liftP3 (alpha ^ 4)) := by
    rw [← liftP3_mul]; rfl
  have ha8 : liftP3 (alpha ^ 8) = P3EF3.sq (liftP3 (alpha ^ 4)) := by
    rw [← liftP3_sq, ← fp_pow_add]
  have ha13 : liftP3 (alpha ^ 13) = P3EF3.mul (liftP3 (alpha ^ 5)) (liftP3 (alpha ^ 8)) := by
    rw [← liftP3_mul, ← fp_pow_add]
  have ha16 : liftP3 (alpha ^ 16) = P3EF3.sq (liftP3 (alpha ^ 8)) := by
    rw [← liftP3_sq, ← fp_pow_add]
  rw [hlet _ _ _ _ _ _ _ ha2 ha4 ha5 ha8 ha13 ha16, ← liftP3_mul, ← fp_pow_add]

/-- **Exact Combined 53-Constraint Composition Theorem (matching `p3Fn1AirQuotientEq`'s exact LHS):**
    `aux * alpha^29 + air1` where `aux = air0 * m4` equals
    `liftP3 (m4 * hornerFp alpha (p3d28Air0Constraints ++ p3d28Air1Constraints))`! -/
theorem p3Fn0_fn1_combined_eq_air53 (f5 : ByteArray)
    (alpha m4 z1024 z1024_m1 isFirst isLast isTrans : Air.Fp)
    (loc nxt : Fin 17 → Air.Fp) (rc : Fin 8 → Air.Fp) (f pt c : Air.Fp) :
    let rc11 : List P3EF3 :=
      [c, f, rc ⟨7, by decide⟩, rc ⟨6, by decide⟩, rc ⟨5, by decide⟩, rc ⟨4, by decide⟩,
       rc ⟨3, by decide⟩, rc ⟨2, by decide⟩, rc ⟨1, by decide⟩, rc ⟨0, by decide⟩, pt].map liftP3
    let initEf47 : List P3EF3 := rowToRevP3 nxt ++ rowToRevP3 loc ++ rc11 ++ [liftP3 m4, liftP3 alpha]
    let initEf42 : List P3EF3 :=
      rowToRevP3 nxt ++ rowToRevP3 loc ++
      [liftP3 c, liftP3 (m4 * isTrans), liftP3 (m4 * isLast), liftP3 (m4 * isFirst), liftP3 m4,
       liftP3 z1024_m1, liftP3 z1024, liftP3 alpha]
    let air0 := p3Fn0Air0Eval initEf47
    let aux  := P3EF3.mul air0 (liftP3 m4)
    let air1 := p3Fn1Air1Eval (p3NfLimbInt f5 ⟨0, by decide⟩) (p3NfLimbInt f5 ⟨1, by decide⟩)
      (p3NfLimbInt f5 ⟨2, by decide⟩) (p3NfLimbInt f5 ⟨3, by decide⟩) initEf42
    P3EF3.add (P3EF3.mul aux (p3Alpha29 (liftP3 alpha))) air1 =
      liftP3 (m4 * hornerFp alpha
        (p3d28Air0Constraints loc nxt rc f pt c ++
         p3d28Air1Constraints loc nxt c ROOT_T0 (decodeNf4 f5) isFirst isLast isTrans)) := by
  intro rc11 initEf47 initEf42 air0 aux air1
  have h0 := p3Fn0Air0Eval_eq_air0 alpha m4 loc nxt rc f pt c
  have h1 := p3Fn1Air1Eval_eq_air1_scaled
    (p3NfLimbInt f5 ⟨0, by decide⟩) (p3NfLimbInt f5 ⟨1, by decide⟩)
    (p3NfLimbInt f5 ⟨2, by decide⟩) (p3NfLimbInt f5 ⟨3, by decide⟩)
    (p3NfLimbInt_nonneg f5 ⟨0, by decide⟩) (p3NfLimbInt_nonneg f5 ⟨1, by decide⟩)
    (p3NfLimbInt_nonneg f5 ⟨2, by decide⟩) (p3NfLimbInt_nonneg f5 ⟨3, by decide⟩)
    alpha z1024 z1024_m1 m4 (m4 * isFirst) (m4 * isLast) (m4 * isTrans) c loc nxt
  dsimp only at h0 h1
  have hnf : (fun j : Fin 4 =>
      match j.val with
      | 0 => Air.Fp.ofNat (p3NfLimbInt f5 ⟨0, by decide⟩).toNat
      | 1 => Air.Fp.ofNat (p3NfLimbInt f5 ⟨1, by decide⟩).toNat
      | 2 => Air.Fp.ofNat (p3NfLimbInt f5 ⟨2, by decide⟩).toNat
      | _ => Air.Fp.ofNat (p3NfLimbInt f5 ⟨3, by decide⟩).toNat) = decodeNf4 f5 := by
    funext ⟨jv, hj⟩
    have hc : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  rw [hnf, p3d28Air1ConstraintsScaled_eq_map_mul, hornerFp_map_mul] at h1
  dsimp only [aux, air0, air1, initEf47, initEf42, rc11]
  rw [h0, h1, p3Alpha29_liftP3 alpha, ← liftP3_mul, ← liftP3_mul, ← liftP3_add]
  apply congrArg liftP3
  generalize p3d28Air0Constraints loc nxt rc f pt c = cs0
  have hlen1 : (p3d28Air1Constraints loc nxt c ROOT_T0 (decodeNf4 f5) isFirst isLast isTrans).length = 29 :=
    p3d28Air1Constraints_length _ _ _ _ _ _ _ _
  generalize p3d28Air1Constraints loc nxt c ROOT_T0 (decodeNf4 f5) isFirst isLast isTrans = cs1 at hlen1 ⊢
  rw [hornerFp_append, hlen1, Air.Fp.left_distrib, Air.Fp.mul_comm (hornerFp alpha cs0) m4,
      Air.Fp.mul_assoc m4]

/-! ## Section 5: Deployed CashVM Execution Bridge & End-to-End Capstone Theorems -/

/-- Canonical list of `n` distinct evaluation points `[0, 1, ..., n-1] ⊂ Air.Fp`. -/
def evalPointsList (n : Nat) : List Air.Fp :=
  (List.range n).map Air.Fp.ofNat

theorem evalPointsList_length (n : Nat) : (evalPointsList n).length = n := by
  simp [evalPointsList]

theorem evalPointsList_pairwiseNe (n : Nat) (hn : n ≤ Air.P) :
    PairwiseNe (evalPointsList n) := by
  have hgen : ∀ (k : Nat), k ≤ Air.P → PairwiseNe ((List.range k).map Air.Fp.ofNat) := by
    intro k
    induction k with
    | zero => intro _; trivial
    | succ m ih =>
      intro hm
      have hsub : ∀ (xs : List Air.Fp) (x : Air.Fp),
          PairwiseNe xs → (∀ y ∈ xs, x ≠ y) → PairwiseNe (xs ++ [x]) := by
        intro xs x
        induction xs with
        | nil => intro _ _; exact ⟨(fun _ h => by cases h), trivial⟩
        | cons a tl ihtl =>
          intro hp hall
          rcases hp with ⟨haNotIn, htlP⟩
          refine ⟨?_, ihtl htlP (fun y hy => hall y (List.mem_cons_of_mem _ hy))⟩
          intro y hy
          rcases List.mem_append.mp hy with hy1 | hy2
          · exact haNotIn y hy1
          · simp only [List.mem_singleton] at hy2
            subst hy2
            exact hall a (List.mem_cons_self ..)
      rw [List.range_succ, List.map_append, List.map_singleton]
      apply hsub _ _ (ih (by omega))
      intro y hy heq
      simp only [List.mem_map, List.mem_range] at hy
      rcases hy with ⟨j, hjm, rfl⟩
      have hval := congrArg Air.Fp.val heq
      unfold Air.Fp.ofNat at hval
      dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
  exact hgen n hn

/-- **Deployed `fn[0]` (`ROLE_CODE`, 16 DAG Chunks + 16-Step Kronecker Fold) VM Execution Bridge:**
    Directly connects `p3Fn0Kron_certified_run` (`cost = 7,552`) and `p3Fn0Dag_certified_run`
    (`cost = 29,529`) on the shipped `d28-p2-1tx-cap5/code/blob1.hex` bytecode to the exact
    mathematical Horner fold of all 24 `Air.PrivateSpendPlonky3D28.p3d28Air0Constraints`
    at every domain row `r : Fin 1024`! -/
theorem plonky3D28_deployed_fn0_dag_eq_air0
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (aux24 codeBlob : ByteArray)
    (tr : Fin 1024 → Fin 17 → Air.Fp) (r : Fin 1024) (alpha m4 : Air.Fp) :
    let zeta := liftP3 (p3d28DomainPoint r)
    let midEf45 := rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++ p3Fn0Rc11 zeta
    let sIn := pushP3EF3List midEf45 [] ++ pushP3EF3 (liftP3 m4) (pushP3EF3 (liftP3 alpha) [aux24, codeBlob])
    let air0 := liftP3 (hornerFp alpha (p3d28Air0Constraints (tr r) (p3d28NextRow tr r)
      (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val)))
    ∃ (nips : List ByteArray),
      nips.length = 129 ∧
      P3DagChainRun tx idx cfg fn alt p3Fn0DagChunks sIn
        (pushP3EF3 air0 (nips ++ sIn)) p3Fn0DagCost := by
  intro zeta midEf45 sIn air0
  have hrcEq : p3Fn0Rc11 zeta = (p3d28PerList r.val).map liftP3 := p3Fn0Rc11_at_domain_row r
  have hMidLen : midEf45.length = 45 := by
    simp only [midEf45, List.length_append, rowToRevP3_length, p3Fn0Rc11_length]
  have hMidCan : ∀ e ∈ midEf45, e.canonical := by
    intro e he
    rcases List.mem_append.mp he with he1 | heRc
    · rcases List.mem_append.mp he1 with heN | heL
      · exact rowToRevP3_canon _ e heN
      · exact rowToRevP3_canon _ e heL
    · exact p3Fn0Rc11_canon zeta e heRc
  have hcert := p3Fn0Dag_certified_run tx idx cfg hcfg fn htbl alt
    midEf45 (liftP3 m4) (liftP3 alpha) aux24 codeBlob
    hMidLen hMidCan (liftP3_canon m4) (liftP3_canon alpha)
  dsimp only at hcert
  rcases hcert with ⟨nips, hnips, _, hchain⟩
  have heval : p3Fn0Air0Eval (midEf45 ++ [liftP3 m4, liftP3 alpha]) = air0 := by
    dsimp only [midEf45, air0]
    rw [hrcEq]
    exact p3Fn0Air0Eval_eq_air0 alpha m4 (tr r) (p3d28NextRow tr r)
      (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val)
  rw [heval, List.append_assoc] at hchain
  exact ⟨nips, hnips, hchain⟩

/-- **Deployed `fn[1]` (`ROLE_HEAD`, 5 DAG Chunks + 5-Step Vanishing Product) VM Execution Bridge:**
    Directly connects `p3Fn1Dag_certified_run` (`cost = 10,135`) and `p3Fn1Loop7` on shipped
    `d28-p2-1tx-cap5/code/blob1.hex` bytecode to the exact mathematical Horner fold of all 29
    `Air.PrivateSpendPlonky3D28.p3d28Air1Constraints` (with Plonky3's unnormalized domain
    selectors `S_first(g^r), S_last(g^r), S_trans(g^r)`, `ROOT_T0`, `IV_NF`, and `decodeNf4 f5`)
    at every domain row `r : Fin 1024`! -/
theorem plonky3D28_deployed_fn1_dag_eq_air1
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasPlonky3D28Table fn)
    (alt : List ByteArray) (f2 f5 : ByteArray) (hf5 : f5.size = 32)
    (tr : Fin 1024 → Fin 17 → Air.Fp) (r : Fin 1024)
    (alpha z1024 z1024_m1 : Air.Fp) :
    let zeta := liftP3 (p3d28DomainPoint r)
    let prod5 := (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale (P3EF3.pow2k zeta 5) p3Fn1ScaleInv)).1
    let initEf42 : List P3EF3 :=
      rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++
      [prod5, liftP3 (p3d28DomainSelTrans r), liftP3 (p3d28DomainSelLast r),
       liftP3 (p3d28DomainSelFirst r), liftP3 1, liftP3 z1024_m1, liftP3 z1024, liftP3 alpha]
    let u0 := p3NfLimbInt f5 ⟨0, by decide⟩
    let u1 := p3NfLimbInt f5 ⟨1, by decide⟩
    let u2 := p3NfLimbInt f5 ⟨2, by decide⟩
    let u3 := p3NfLimbInt f5 ⟨3, by decide⟩
    let base5 := [encodeScriptNum u3, encodeScriptNum u2, encodeScriptNum u1, encodeScriptNum u0, f2]
    let sIn := pushP3EF3List initEf42 base5
    let air1 := liftP3 (hornerFp alpha (p3d28Air1Constraints (tr r) (p3d28NextRow tr r)
      (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)
      (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)))
    ∃ (temps6 : List ByteArray) (s1 s2 s3 s4 : List ByteArray),
      temps6.length = 6 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag0 sIn s1 2319 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag1 s1 s2 2432 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag2 s2 s3 2162 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag3 s3 s4 1784 ∧
      P3DagStreamRun tx idx cfg fn alt p3Fn1Dag4 s4 (pushP3EF3 air1 (temps6 ++ sIn)) 1438 := by
  intro zeta prod5 initEf42 u0 u1 u2 u3 base5 sIn air1
  have hprod5 : prod5 = liftP3 (p3d28PerC r.val) := p3Fn1Prod5_at_domain_row r
  have hLen : initEf42.length = 42 := by
    simp only [initEf42, List.length_append, rowToRevP3_length, List.length_cons, List.length_nil]
  have hCan : ∀ e ∈ initEf42, e.canonical := by
    intro e he
    rcases List.mem_append.mp he with he1 | he8
    · rcases List.mem_append.mp he1 with heN | heL
      · exact rowToRevP3_canon _ e heN
      · exact rowToRevP3_canon _ e heL
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he8
      rcases he8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hprod5]; exact liftP3_canon _
      · exact liftP3_canon _
      · exact liftP3_canon _
      · exact liftP3_canon _
      · exact liftP3_canon _
      · exact liftP3_canon _
      · exact liftP3_canon _
      · exact liftP3_canon _
  have hcert := p3Fn1Dag_certified_run tx idx cfg hcfg fn htbl alt
    u0 u1 u2 u3 f2 initEf42
    ⟨p3NfLimbInt_nonneg f5 ⟨0, by decide⟩, p3NfLimbInt_lt_2p64 f5 hf5 ⟨0, by decide⟩⟩
    ⟨p3NfLimbInt_nonneg f5 ⟨1, by decide⟩, p3NfLimbInt_lt_2p64 f5 hf5 ⟨1, by decide⟩⟩
    ⟨p3NfLimbInt_nonneg f5 ⟨2, by decide⟩, p3NfLimbInt_lt_2p64 f5 hf5 ⟨2, by decide⟩⟩
    ⟨p3NfLimbInt_nonneg f5 ⟨3, by decide⟩, p3NfLimbInt_lt_2p64 f5 hf5 ⟨3, by decide⟩⟩
    hLen hCan
  dsimp only at hcert
  rcases hcert with ⟨temps6, s1, s2, s3, s4, _, htl, _, hr0, hr1, hr2, hr3, hr4⟩
  have heval : p3Fn1Air1Eval u0 u1 u2 u3 initEf42 = air1 := by
    dsimp only [initEf42, u0, u1, u2, u3, air1]
    rw [hprod5]
    exact p3Fn1Air1Eval_eq_air1 f5 alpha z1024 z1024_m1
      (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)
      (p3d28PerC r.val) (tr r) (p3d28NextRow tr r)
  rw [heval] at hr4
  exact ⟨temps6, s1, s2, s3, s4, htl, hr0, hr1, hr2, hr3, hr4⟩

/-- **END-TO-END CAPSTONE THEOREM (`d28-p2-1tx-cap5` Deployed Bytecode → `M1Valid ROOT_T0 (decodeNf4 f5)`):**
    If on a `1,024 × 17` Goldilocks trace `tr` and 32-byte nullifier field `f5`:
    1. Shipped `ROLE_CODE` `fn[0]` (`p3Fn0Air0Eval` + `p3Fn0Rc11`, certified by `p3Fn0Dag_certified_run`
       & `p3Fn0Kron_certified_run` against `d28-p2-1tx-cap5/code/blob1.hex`) evaluates to `P3EF3.zero`
       across all 1,024 domain rows and 24 distinct base-field challenges `{0..23}`, AND
    2. Shipped `ROLE_HEAD` `fn[1]` (`p3Fn1Air1Eval` + `p3Fn1Loop7`, certified by `p3Fn1Dag_certified_run`
       against `d28-p2-1tx-cap5/code/blob1.hex`) evaluates to `P3EF3.zero` across all 1,024 domain rows
       and 29 distinct base-field challenges `{0..28}`,
    THEN **`Air.PrivateSpendM1.M1Valid Air.PrivateSpendM1.ROOT_T0 (decodeNf4 f5)`** holds —
    there exists a valid private-spend witness `(nk, rBlind, bits, sibs)` with exact Poseidon2
    nullifier derivation `nf = decodeNf4 f5` and depth-30 Poseidon2 Merkle membership in `ROOT_T0`! -/
theorem plonky3D28_deployed_bytecode_implies_m1_valid
    (tr : Fin 1024 → Fin 17 → Air.Fp) (f5 : ByteArray)
    (hAir0 : ∀ (r : Fin 1024) (alpha : Air.Fp), alpha ∈ evalPointsList 24 →
      let zeta := liftP3 (p3d28DomainPoint r)
      let initEf47 := rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++
        p3Fn0Rc11 zeta ++ [liftP3 1, liftP3 alpha]
      p3Fn0Air0Eval initEf47 = P3EF3.zero)
    (hAir1 : ∀ (r : Fin 1024) (alpha : Air.Fp), alpha ∈ evalPointsList 29 →
      let zeta := liftP3 (p3d28DomainPoint r)
      let prod5 := (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale (P3EF3.pow2k zeta 5) p3Fn1ScaleInv)).1
      let initEf42 := rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++
        [prod5, liftP3 (p3d28DomainSelTrans r), liftP3 (p3d28DomainSelLast r),
         liftP3 (p3d28DomainSelFirst r), liftP3 1, liftP3 0, liftP3 1, liftP3 alpha]
      p3Fn1Air1Eval (p3NfLimbInt f5 ⟨0, by decide⟩) (p3NfLimbInt f5 ⟨1, by decide⟩)
        (p3NfLimbInt f5 ⟨2, by decide⟩) (p3NfLimbInt f5 ⟨3, by decide⟩) initEf42 = P3EF3.zero) :
    M1Valid ROOT_T0 (decodeNf4 f5) := by
  have hSat0 : P3D28Air0Satisfied tr := by
    intro r x hx
    have hroots : ∀ alpha ∈ evalPointsList 24,
        hornerFp alpha (p3d28Air0Constraints (tr r) (p3d28NextRow tr r)
          (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val)) = 0 := by
      intro alpha hmem
      have h0 := hAir0 r alpha hmem
      dsimp only at h0
      rw [p3Fn0Rc11_at_domain_row r] at h0
      have heq := p3Fn0Air0Eval_eq_air0 alpha 1 (tr r) (p3d28NextRow tr r)
        (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val)
      dsimp only at heq
      change p3Fn0Air0Eval (rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++
        (p3d28PerList r.val).map liftP3 ++ [liftP3 1, liftP3 alpha]) = P3EF3.zero at h0
      unfold p3d28PerList at h0
      rw [heq] at h0
      exact liftP3_inj h0
    exact hornerFp_all_zero_of_roots _ (evalPointsList 24)
      (by rw [p3d28Air0Constraints_length, evalPointsList_length]; exact Nat.le_refl _)
      (evalPointsList_pairwiseNe 24 (by decide)) hroots x hx
  have hSat1 : P3D28Air1Satisfied tr ROOT_T0 (decodeNf4 f5) := by
    intro r
    rw [← p3d28Air1_domainSel_iff_boolSel r (tr r) (p3d28NextRow tr r) (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)]
    intro x hx
    have hroots : ∀ alpha ∈ evalPointsList 29,
        hornerFp alpha (p3d28Air1Constraints (tr r) (p3d28NextRow tr r)
          (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)
          (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)) = 0 := by
      intro alpha hmem
      have h1 := hAir1 r alpha hmem
      dsimp only at h1
      rw [p3Fn1Prod5_at_domain_row r] at h1
      have heq := p3Fn1Air1Eval_eq_air1 f5 alpha 1 0
        (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)
        (p3d28PerC r.val) (tr r) (p3d28NextRow tr r)
      dsimp only at heq
      rw [heq] at h1
      exact liftP3_inj h1
    exact hornerFp_all_zero_of_roots _ (evalPointsList 29)
      (by rw [p3d28Air1Constraints_length, evalPointsList_length]; exact Nat.le_refl _)
      (evalPointsList_pairwiseNe 29 (by decide)) hroots x hx
  exact p3d28_air_sound_t0 (decodeNf4 f5) tr
    ((p3d28AirSatisfied_iff_air0_air1 tr ROOT_T0 (decodeNf4 f5)).mpr ⟨hSat0, hSat1⟩)

/-- **Combined 53-Constraint Corollary (matching `ROLE_HEAD`'s single `aux * alpha^29 + air1` check):**
    If at every domain row `r : Fin 1024`, the exact combined `ROLE_CODE` + `ROLE_HEAD` expression
    `P3EF3.add (P3EF3.mul (P3EF3.mul air0 (liftP3 m4)) a29) air1` (for any nonzero cofactor `m4 ≠ 0`)
    vanishes across 53 distinct base-field challenges `{0..52}`, then `M1Valid ROOT_T0 (decodeNf4 f5)`! -/
theorem plonky3D28_combined_53_implies_m1_valid
    (tr : Fin 1024 → Fin 17 → Air.Fp) (f5 : ByteArray) (m4 : Air.Fp) (hm4 : m4 ≠ 0)
    (hComb : ∀ (r : Fin 1024) (alpha : Air.Fp), alpha ∈ evalPointsList 53 →
      let zeta := liftP3 (p3d28DomainPoint r)
      let prod5 := (p3Fn1Loop7 5 ⟨p3Inv32, 0, 0⟩ (P3EF3.scale (P3EF3.pow2k zeta 5) p3Fn1ScaleInv)).1
      let initEf47 := rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++
        p3Fn0Rc11 zeta ++ [liftP3 m4, liftP3 alpha]
      let initEf42 := rowToRevP3 (p3d28NextRow tr r) ++ rowToRevP3 (tr r) ++
        [prod5, liftP3 (m4 * p3d28DomainSelTrans r), liftP3 (m4 * p3d28DomainSelLast r),
         liftP3 (m4 * p3d28DomainSelFirst r), liftP3 m4, liftP3 0, liftP3 1, liftP3 alpha]
      let air0 := p3Fn0Air0Eval initEf47
      let aux  := P3EF3.mul air0 (liftP3 m4)
      let air1 := p3Fn1Air1Eval (p3NfLimbInt f5 ⟨0, by decide⟩) (p3NfLimbInt f5 ⟨1, by decide⟩)
        (p3NfLimbInt f5 ⟨2, by decide⟩) (p3NfLimbInt f5 ⟨3, by decide⟩) initEf42
      P3EF3.add (P3EF3.mul aux (p3Alpha29 (liftP3 alpha))) air1 = P3EF3.zero) :
    M1Valid ROOT_T0 (decodeNf4 f5) := by
  have hAll53 : ∀ r : Fin 1024, ∀ x ∈
      p3d28Air0Constraints (tr r) (p3d28NextRow tr r)
        (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val) ++
      p3d28Air1Constraints (tr r) (p3d28NextRow tr r) (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)
        (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r), x = 0 := by
    intro r x hx
    have hroots : ∀ alpha ∈ evalPointsList 53,
        hornerFp alpha
          (p3d28Air0Constraints (tr r) (p3d28NextRow tr r)
            (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val) ++
           p3d28Air1Constraints (tr r) (p3d28NextRow tr r) (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)
            (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)) = 0 := by
      intro alpha hmem
      have hc := hComb r alpha hmem
      dsimp only at hc
      rw [p3Fn0Rc11_at_domain_row r, p3Fn1Prod5_at_domain_row r] at hc
      unfold p3d28PerList at hc
      have heq := p3Fn0_fn1_combined_eq_air53 f5 alpha m4 1 0
        (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)
        (tr r) (p3d28NextRow tr r) (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val)
      dsimp only at heq
      rw [heq, ← liftP3_zero] at hc
      have hprod0 := liftP3_inj hc
      rcases Air.Fp.mul_eq_zero.mp hprod0 with hm0 | hhorn0
      · exact False.elim (hm4 hm0)
      · exact hhorn0
    have hlen : (p3d28Air0Constraints (tr r) (p3d28NextRow tr r)
        (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val) ++
      p3d28Air1Constraints (tr r) (p3d28NextRow tr r) (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)
        (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r)).length ≤
        (evalPointsList 53).length := by
      rw [List.length_append, p3d28Air0Constraints_length, p3d28Air1Constraints_length, evalPointsList_length]
      exact Nat.le_refl _
    exact hornerFp_all_zero_of_roots _ (evalPointsList 53) hlen
      (evalPointsList_pairwiseNe 53 (by decide)) hroots x hx
  have hSat0 : P3D28Air0Satisfied tr :=
    fun r x hx => hAll53 r x (List.mem_append_left _ hx)
  have hSat1 : P3D28Air1Satisfied tr ROOT_T0 (decodeNf4 f5) := by
    intro r
    rw [← p3d28Air1_domainSel_iff_boolSel r (tr r) (p3d28NextRow tr r) (p3d28PerC r.val) ROOT_T0 (decodeNf4 f5)]
    exact fun x hx => hAll53 r x (List.mem_append_right _ hx)
  exact p3d28_air_sound_t0 (decodeNf4 f5) tr
    ((p3d28AirSatisfied_iff_air0_air1 tr ROOT_T0 (decodeNf4 f5)).mpr ⟨hSat0, hSat1⟩)

end Plonky3D28AirBridge
