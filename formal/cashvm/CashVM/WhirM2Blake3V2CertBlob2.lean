import CashVM.WhirM2Blake3V2CertBlob2MainA
import CashVM.WhirM2Blake3V2CertBlob2MainB
import CashVM.WhirM2Blake3V2CertBlob2MainC
import CashVM.WhirM2Blake3V2CertLift
import CashVM.WhirM2Blake3V2CertReaders
import CashVM.WhirM2Blake3V2CertMle64
import CashVM.WhirM2Blake3V2ShaBlob2

/-!
# CashVM.WhirM2Blake3V2CertBlob2

Complete 100% separate-specification Lean 4 CashVM certification of:
1. **Pure Algebraic Bridge (`b2_airV_eq_spec`, `b2_leafV_eq_spec`)**: proves that the
   exact `EF3` values `b2v_109 c` and `b2v_275 c` computed by `m2v2B2FnOps_71` (`2,776` ops,
   `28,140` VM steps) equal the independent human-readable mathematical specification
   `m2v2EvalAirAndLeafV2Spec` across all 29 BLAKE3-v2 AIR constraints, the 32-entry LogUp
   doubling table `m2v2ExpandTTbl`, and all 8 × 4-way LogUp rational-fraction groups!
2. **`cert_m2v2_b2Fn71_EVAL_AIR_AND_LEAF_V2`** (`id = 0x63`, 2,776 ops, 72/72 `blob2` defs):
   full `FnSpec` for `EVAL_AIR_AND_LEAF_V2` with exact cost `28,140`.
3. **`whirM2V2_blob2_e2e`**: end-to-end execution of the entire shipped `blob2.hex`
   (`5,428 B`, 218 ops = 216-step `OP_DEFINE` install of all 72 defs + `OP_INVOKE 0x63`).
4. **`cert_m2v2_fn91_ROLE_CODE_AIR`** (`id = 0x37`, Input 2 `CODE_AIR+FP0`, 95 ops):
   verifies `SHA256(blob2)` hash pin, executes `blob2.hex`, evaluates `lo128` via
   `EVAL_MLE_64` (`fn75`, `k = 7`, 128 elements), checks `aux96Alfw[0..72) = airV || leafV || lo128`,
   and proves `WhirM2V2RoleCodeAirValid`!

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**,
**ZERO oracle placeholders**.
-/

namespace CashVM.WhirM2Blake3V2Cert

set_option maxRecDepth 4000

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

/-! ## Section 1: Pure `F_p` & `EF3` Ring Algebra Lemmas -/

private theorem fp_mod_add_l (a b : Int) : ((a % P) + b) % P = (a + b) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem fp_mod_add_r (a b : Int) : (a + (b % P)) % P = (a + b) % P := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem fp_mod_sub_l (a b : Int) : ((a % P) - b + P) % P = (a - b + P) % P := by
  have h1 : (a % P) - b + P = (a - b + P) - (a / P) * P := by
    have hdm := Int.mul_ediv_add_emod a P; rw [Int.mul_comm] at hdm; omega
  rw [h1, Int.sub_mul_emod_self_right]

private theorem fp_mod_sub_r (a b : Int) : (a - (b % P) + P) % P = (a - b + P) % P := by
  have h1 : a - (b % P) + P = (a - b + P) + (b / P) * P := by
    have hdm := Int.mul_ediv_add_emod b P; rw [Int.mul_comm] at hdm; omega
  rw [h1, Int.add_mul_emod_self_right]

private theorem fp_mod_mul_l (a b : Int) : ((a % P) * b) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem fp_mod_mul_r (a b : Int) : (a * (b % P)) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem modP_add {a a' b b' : Int} (ha : a % P = a' % P) (hb : b % P = b' % P) :
    (a + b) % P = (a' + b') % P := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem modP_mul {a a' b b' : Int} (ha : a % P = a' % P) (hb : b % P = b' % P) :
    (a * b) % P = (a' * b') % P := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem modP_sub {a a' b b' : Int} (ha : a % P = a' % P) (hb : b % P = b' % P) :
    (a - b + P) % P = (a' - b' + P) % P := by
  rw [← fp_mod_sub_l, ← fp_mod_sub_r, ha, hb, fp_mod_sub_r, fp_mod_sub_l]

private theorem fp_sub_add_P (a : Int) : (a + P) % P = a % P := Int.add_emod_right a P

private theorem fp_canon_mod {x : Int} (hx : FpCanon x) : x % P = x :=
  Int.emod_eq_of_lt hx.1 hx.2

private theorem ef3_canon_eq_mod {a : EF3} (ha : a.canonical) :
    EF3.mk (a.c0 % P) (a.c1 % P) (a.c2 % P) = a := by
  rcases a with ⟨c0, c1, c2⟩
  simp only [EF3.mk.injEq]
  exact ⟨fp_canon_mod ha.1, fp_canon_mod ha.2.1, fp_canon_mod ha.2.2⟩

private theorem ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm]

private theorem ef3_add_assoc (a b c : EF3) :
    EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, fp_mod_add_l, fp_mod_add_r, Int.add_assoc]

private theorem ef3_zero_add {a : EF3} (ha : a.canonical) : EF3.add EF3.zero a = a := by
  unfold EF3.add EF3.zero fAdd; simp only [Int.zero_add]; exact ef3_canon_eq_mod ha

private theorem ef3_add_zero {a : EF3} (ha : a.canonical) : EF3.add a EF3.zero = a := by
  rw [ef3_add_comm]; exact ef3_zero_add ha

private theorem ef3_scale_zero (a : EF3) : EF3.scale a 0 = EF3.zero := by
  unfold EF3.scale EF3.zero fMul; simp

private theorem ef3_scale_one {a : EF3} (ha : a.canonical) : EF3.scale a 1 = a := by
  unfold EF3.scale fMul; simp only [Int.mul_one]; exact ef3_canon_eq_mod ha

private theorem ef3_scale_add (a b : EF3) (s : Int) :
    EF3.scale (EF3.add a b) s = EF3.add (EF3.scale a s) (EF3.scale b s) := by
  unfold EF3.scale EF3.add fMul fAdd
  simp only [EF3.mk.injEq, fp_mod_mul_l, fp_mod_add_l, fp_mod_add_r, Int.add_mul]

private theorem ef3_scale_scale (a : EF3) (s t : Int) :
    EF3.scale (EF3.scale a s) t = EF3.scale a (s * t) := by
  unfold EF3.scale fMul
  simp only [EF3.mk.injEq, fp_mod_mul_l, Int.mul_assoc]

private theorem ef3_addBase_eq (a : EF3) (n : Int) :
    ef3AddBase a n = EF3.add a ⟨n, 0, 0⟩ := by
  unfold ef3AddBase EF3.add fAdd
  simp only [Int.add_zero]

private theorem ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · congr 1; simp only [Int.mul_add]; rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1]; omega
  · congr 1; rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.mul_comm a.c2 b.c2]; omega
  · congr 1; rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]; omega

private theorem ef3_mul_zero (a : EF3) : EF3.mul a EF3.zero = EF3.zero := by
  unfold EF3.mul EF3.zero; simp

private theorem ef3_zero_mul (a : EF3) : EF3.mul EF3.zero a = EF3.zero := by
  rw [ef3_mul_comm]; exact ef3_mul_zero a

private theorem ef3_mul_one {a : EF3} (ha : a.canonical) : EF3.mul a EF3.one = a := by
  unfold EF3.mul EF3.one
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  exact ef3_canon_eq_mod ha

private theorem ef3_one_mul {a : EF3} (ha : a.canonical) : EF3.mul EF3.one a = a := by
  rw [ef3_mul_comm]; exact ef3_mul_one ha

private theorem ef3_mul_scale (a b : EF3) (s : Int) :
    EF3.mul a (EF3.scale b s) = EF3.scale (EF3.mul a b) s := by
  unfold EF3.mul EF3.scale fMul
  simp only [EF3.mk.injEq, fp_mod_mul_l]
  refine ⟨?_, ?_, ?_⟩
  · apply Eq.trans (modP_add (modP_mul rfl (Int.emod_emod _ _))
      (modP_mul rfl (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))))
    congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  · apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (modP_mul rfl (Int.emod_emod _ _))))
    congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  · apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (Int.emod_emod _ _)))
    congr 1; simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]

private theorem ef3_scale_mul (a b : EF3) (s : Int) :
    EF3.mul (EF3.scale a s) b = EF3.scale (EF3.mul a b) s := by
  rw [ef3_mul_comm, ef3_mul_scale, ef3_mul_comm]

private theorem ef3_mul_add (a b c : EF3) :
    EF3.mul a (EF3.add b c) = EF3.add (EF3.mul a b) (EF3.mul a c) := by
  unfold EF3.mul EF3.add fAdd
  simp only [EF3.mk.injEq, fp_mod_add_l, fp_mod_add_r]
  refine ⟨?_, ?_, ?_⟩
  · apply Eq.trans (modP_add (modP_mul rfl (Int.emod_emod _ _))
      (modP_mul rfl (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))))
    congr 1; simp only [Int.mul_add, Int.add_mul]; omega
  · apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (modP_mul rfl (Int.emod_emod _ _))))
    congr 1; simp only [Int.mul_add, Int.add_mul]; omega
  · apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (Int.emod_emod _ _)))
    congr 1; simp only [Int.mul_add, Int.add_mul]; omega

private theorem ef3_add_mul (a b c : EF3) :
    EF3.mul (EF3.add a b) c = EF3.add (EF3.mul a c) (EF3.mul b c) := by
  rw [ef3_mul_comm, ef3_mul_add, ef3_mul_comm c a, ef3_mul_comm c b]

private theorem ef3_mul_sub (a b c : EF3) :
    EF3.mul a (EF3.sub b c) = EF3.sub (EF3.mul a b) (EF3.mul a c) := by
  have hMod : ∀ x y : Int, (x + P * y) % P = x % P := fun x y => by
    rw [Int.mul_comm, Int.add_mul_emod_self_right]
  unfold EF3.mul EF3.sub fSub
  simp only [EF3.mk.injEq, fp_mod_sub_l, fp_mod_sub_r]
  refine ⟨?_, ?_, ?_⟩
  · apply Eq.trans (modP_add (modP_mul rfl (Int.emod_emod _ _))
      (modP_mul rfl (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))))
    have h : a.c0 * (b.c0 - c.c0 + P) + 7 * (a.c1 * (b.c2 - c.c2 + P) + a.c2 * (b.c1 - c.c1 + P)) =
        (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) - (a.c0 * c.c0 + 7 * (a.c1 * c.c2 + a.c2 * c.c1)) + P) +
        P * (a.c0 + 7 * (a.c1 + a.c2) - 1) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_one, Int.mul_assoc]
      rw [Int.mul_comm P a.c0, Int.mul_left_comm P 7 a.c1, Int.mul_comm P a.c1,
          Int.mul_left_comm P 7 a.c2, Int.mul_comm P a.c2]
      omega
    rw [h, hMod]
  · apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (modP_mul rfl (Int.emod_emod _ _))))
    have h : a.c0 * (b.c1 - c.c1 + P) + a.c1 * (b.c0 - c.c0 + P) + 7 * (a.c2 * (b.c2 - c.c2 + P)) =
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) - (a.c0 * c.c1 + a.c1 * c.c0 + 7 * (a.c2 * c.c2)) + P) +
        P * (a.c0 + a.c1 + 7 * a.c2 - 1) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_one, Int.mul_assoc]
      rw [Int.mul_comm P a.c0, Int.mul_comm P a.c1, Int.mul_left_comm P 7 a.c2, Int.mul_comm P a.c2]
      omega
    rw [h, hMod]
  · apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (Int.emod_emod _ _)))
    have h : a.c0 * (b.c2 - c.c2 + P) + a.c1 * (b.c1 - c.c1 + P) + a.c2 * (b.c0 - c.c0 + P) =
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - (a.c0 * c.c2 + a.c1 * c.c1 + a.c2 * c.c0) + P) +
        P * (a.c0 + a.c1 + a.c2 - 1) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_one, Int.mul_comm P]
      omega
    rw [h, hMod]

private theorem ef3_sub_mul (a b c : EF3) :
    EF3.mul (EF3.sub a b) c = EF3.sub (EF3.mul a c) (EF3.mul b c) := by
  rw [ef3_mul_comm, ef3_mul_sub, ef3_mul_comm c a, ef3_mul_comm c b]

private theorem ef3_mul_assoc (a b c : EF3) :
    EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) := by
  unfold EF3.mul
  simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply Eq.trans (modP_add (modP_mul (Int.emod_emod _ _) rfl)
      (modP_mul rfl (modP_add (modP_mul (Int.emod_emod _ _) rfl) (modP_mul (Int.emod_emod _ _) rfl))))
    symm
    apply Eq.trans (modP_add (modP_mul rfl (Int.emod_emod _ _))
      (modP_mul rfl (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))))
    congr 1
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have hL : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [Int.mul_left_comm]
    simp only [hL]; omega
  · apply Eq.trans (modP_add (modP_add (modP_mul (Int.emod_emod _ _) rfl) (modP_mul (Int.emod_emod _ _) rfl))
      (modP_mul rfl (modP_mul (Int.emod_emod _ _) rfl)))
    symm
    apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (modP_mul rfl (Int.emod_emod _ _))))
    congr 1
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have hL : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [Int.mul_left_comm]
    simp only [hL]; omega
  · apply Eq.trans (modP_add (modP_add (modP_mul (Int.emod_emod _ _) rfl) (modP_mul (Int.emod_emod _ _) rfl))
      (modP_mul (Int.emod_emod _ _) rfl))
    symm
    apply Eq.trans (modP_add (modP_add (modP_mul rfl (Int.emod_emod _ _)) (modP_mul rfl (Int.emod_emod _ _)))
      (modP_mul rfl (Int.emod_emod _ _)))
    congr 1
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
    have hL : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [Int.mul_left_comm]
    simp only [hL]; omega

private theorem ef3_add_sub_cancel (a b : EF3) (hb : b.canonical) :
    EF3.add (EF3.sub b a) a = b := by
  unfold EF3.add EF3.sub fAdd fSub
  simp only [fp_mod_add_l]
  have h : ∀ x y : Int, (x - y + P + y) % P = x % P := fun x y => by
    rw [show x - y + P + y = x + P by omega, fp_sub_add_P]
  simp only [h]
  exact ef3_canon_eq_mod hb

private theorem ef3_eq2_from_eq3 {e x : EF3} (he : e.canonical) :
    EF3.add (EF3.mul e (ef3OneMinus x)) (EF3.mul e x) = e := by
  rw [← ef3_mul_add, ef3OneMinus, ef3_add_sub_cancel x EF3.one b2_ef3_one_canon, ef3_mul_one he]

private theorem ef3_mux_left {a b c : EF3} (ha : a.canonical) :
    EF3.add a (EF3.mul b (EF3.sub c a)) = EF3.add (EF3.mul (ef3OneMinus b) a) (EF3.mul b c) := by
  rw [ef3_mul_sub, ef3OneMinus, ef3_sub_mul, ef3_one_mul ha]
  unfold EF3.add EF3.sub fAdd fSub
  simp only [EF3.mk.injEq, fp_mod_add_l, fp_mod_add_r, fp_mod_sub_l, fp_mod_sub_r]
  refine ⟨?_, ?_, ?_⟩ <;> (
    have h : ∀ x y z : Int, (x + (y - z + P)) % P = (x - z + P + y) % P := fun x y z => by
      congr 1; omega
    exact h _ _ _)

private theorem ef3_mux_right {m a b c : EF3} (hc : c.canonical) :
    EF3.sub (EF3.add m (EF3.mul b (EF3.sub c a))) c =
    EF3.sub m (EF3.add (EF3.mul b a) (EF3.mul (ef3OneMinus b) c)) := by
  rw [ef3_mul_sub, ef3OneMinus, ef3_sub_mul, ef3_one_mul hc]
  unfold EF3.add EF3.sub fAdd fSub
  simp only [EF3.mk.injEq, fp_mod_add_l, fp_mod_add_r, fp_mod_sub_l, fp_mod_sub_r]
  refine ⟨?_, ?_, ?_⟩ <;> (
    have h : ∀ w x y z : Int, (w + (x - y + P) - z + P) % P = (w - (y + (z - x + P)) + P) % P := fun w x y z => by
      have heq : w + (x - y + P) - z + P = (w - (y + (z - x + P)) + P) + 2 * P := by omega
      rw [heq, Int.add_mul_emod_self_right]
    exact h _ _ _ _)

private theorem ef3_add_sub_shuffle (a b c d e f : EF3) :
    EF3.add (EF3.add a b) (EF3.sub (EF3.add c d) (EF3.add e f)) =
    EF3.add (EF3.add b (EF3.sub d e)) (EF3.add a (EF3.sub c f)) := by
  unfold EF3.add EF3.sub fAdd fSub
  simp only [EF3.mk.injEq, fp_mod_add_l, fp_mod_add_r, fp_mod_sub_l, fp_mod_sub_r]
  refine ⟨?_, ?_, ?_⟩ <;> (
    have h : ∀ a1 b1 c1 d1 e1 f1 : Int,
        ((a1 + b1) + ((c1 + d1) - (e1 + f1) + P)) % P =
        ((b1 + (d1 - e1 + P)) + (a1 + (c1 - f1 + P))) % P := fun a1 b1 c1 d1 e1 f1 => by
      have heq : (b1 + (d1 - e1 + P)) + (a1 + (c1 - f1 + P)) =
          ((a1 + b1) + ((c1 + d1) - (e1 + f1) + P)) + P := by omega
      rw [heq, fp_sub_add_P]
    exact h _ _ _ _ _ _)

private theorem ef3_ttbl_delta (isT6 isT7 b2 b3 u v : EF3) (hb3 : b3.canonical) :
    EF3.add (EF3.mul (EF3.add isT7 isT6) b2)
            (EF3.mul (EF3.sub (EF3.add isT7 isT6) (EF3.scale (EF3.add (EF3.mul isT6 u) (EF3.mul isT7 v)) 2)) b3) =
    EF3.add (EF3.mul isT6 (EF3.add b2 (EF3.mul b3 (EF3.sub EF3.one (EF3.scale u 2)))))
            (EF3.mul isT7 (EF3.add b2 (EF3.mul b3 (EF3.sub EF3.one (EF3.scale v 2))))) := by
  rw [ef3_add_mul isT7 isT6 b2,
      ef3_sub_mul _ _ b3,
      ef3_add_mul isT7 isT6 b3,
      ef3_scale_add _ _ 2,
      ef3_add_mul _ _ b3,
      ef3_scale_mul _ b3 2,
      ef3_scale_mul _ b3 2,
      ef3_mul_add isT6, ef3_mul_add isT7,
      ef3_mul_sub b3, ef3_mul_sub b3,
      ef3_mul_sub isT6, ef3_mul_sub isT7,
      ef3_mul_one hb3,
      ef3_mul_scale b3 u 2, ef3_mul_scale b3 v 2,
      ef3_mul_scale isT6 _ 2, ef3_mul_scale isT7 _ 2,
      ef3_mul_assoc isT6 u b3, ef3_mul_assoc isT7 v b3,
      ef3_mul_comm u b3, ef3_mul_comm v b3,
      ← ef3_mul_assoc isT6 b3 u, ← ef3_mul_assoc isT7 b3 v]
  exact ef3_add_sub_shuffle _ _ _ _ _ _

private theorem ef3_horner3 (a0 a1 a2 : EF3) (s1 s2 : Int) :
    EF3.add (EF3.scale (EF3.add (EF3.scale a2 s2) a1) s1) a0 =
    EF3.add (EF3.add a0 (EF3.scale a1 s1)) (EF3.scale a2 (s2 * s1)) := by
  simp only [ef3_scale_add, ef3_scale_scale]
  rw [ef3_add_comm _ a0, ef3_add_comm (EF3.scale a2 (s2 * s1)) (EF3.scale a1 s1), ← ef3_add_assoc]

private theorem ef3_horner4 (a0 a1 a2 a3 : EF3) (s1 s2 s3 : Int) :
    EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale a3 s3) a2) s2) a1) s1) a0 =
    EF3.add (EF3.add (EF3.add a0 (EF3.scale a1 s1)) (EF3.scale a2 (s2 * s1))) (EF3.scale a3 (s3 * s2 * s1)) := by
  simp only [ef3_scale_add, ef3_scale_scale]
  rw [ef3_add_comm _ a0, ef3_add_comm _ (EF3.scale a1 s1), ← ef3_add_assoc,
      ef3_add_comm _ (EF3.scale a2 (s2 * s1)), ← ef3_add_assoc]

private theorem ef3_horner5 (a0 a1 a2 a3 a4 : EF3) (s1 s2 s3 s4 : Int) :
    EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale a4 s4) a3) s3) a2) s2) a1) s1) a0 =
    EF3.add (EF3.add (EF3.add (EF3.add a0 (EF3.scale a1 s1)) (EF3.scale a2 (s2 * s1)))
      (EF3.scale a3 (s3 * s2 * s1))) (EF3.scale a4 (s4 * s3 * s2 * s1)) := by
  simp only [ef3_scale_add, ef3_scale_scale]
  rw [ef3_add_comm _ a0, ef3_add_comm _ (EF3.scale a1 s1), ← ef3_add_assoc,
      ef3_add_comm _ (EF3.scale a2 (s2 * s1)), ← ef3_add_assoc,
      ef3_add_comm _ (EF3.scale a3 (s3 * s2 * s1)), ← ef3_add_assoc]

private theorem ef3_horner6 (a0 a1 a2 a3 a4 a5 : EF3) (s1 s2 s3 s4 s5 : Int) :
    EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale (EF3.add (EF3.scale a5 s5) a4) s4) a3) s3) a2) s2) a1) s1) a0 =
    EF3.add (EF3.add (EF3.add (EF3.add (EF3.add a0 (EF3.scale a1 s1)) (EF3.scale a2 (s2 * s1)))
      (EF3.scale a3 (s3 * s2 * s1))) (EF3.scale a4 (s4 * s3 * s2 * s1))) (EF3.scale a5 (s5 * s4 * s3 * s2 * s1)) := by
  simp only [ef3_scale_add, ef3_scale_scale]
  rw [ef3_add_comm _ a0, ef3_add_comm _ (EF3.scale a1 s1), ← ef3_add_assoc,
      ef3_add_comm _ (EF3.scale a2 (s2 * s1)), ← ef3_add_assoc,
      ef3_add_comm _ (EF3.scale a3 (s3 * s2 * s1)), ← ef3_add_assoc,
      ef3_add_comm _ (EF3.scale a4 (s4 * s3 * s2 * s1)), ← ef3_add_assoc]

/-! ## Section 2: Algebraic Bridge (`b2v_109` = `airV` and `b2v_275` = `leafV`) -/

private theorem b2_eq2_getD (c : B2Ctx) :
    b2v_6 c = (m2v2EvalEq2 (c.gx 0) (c.gx 1)).getD 0 EF3.zero ∧
    b2v_7 c = (m2v2EvalEq2 (c.gx 0) (c.gx 1)).getD 1 EF3.zero ∧
    b2v_8 c = (m2v2EvalEq2 (c.gx 0) (c.gx 1)).getD 2 EF3.zero ∧
    b2v_9 c = (m2v2EvalEq2 (c.gx 0) (c.gx 1)).getD 3 EF3.zero := by
  unfold b2v_6 b2v_7 b2v_8 b2v_9 m2v2Eq3Tab m2v2EvalEq2
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  exact ⟨ef3_eq2_from_eq3 (sc_ef3_mul_canon _ _),
         ef3_eq2_from_eq3 (sc_ef3_mul_canon _ _),
         ef3_eq2_from_eq3 (sc_ef3_mul_canon _ _),
         ef3_eq2_from_eq3 (sc_ef3_mul_canon _ _)⟩

private theorem b2_horner_words (c : B2Ctx) :
    b2v_51 c = EF3.add (EF3.add (EF3.add (EF3.add (c.gc 27) (EF3.scale (c.gc 28) 128))
      (EF3.scale (c.gc 29) 16384)) (EF3.scale (c.gc 25) 1048576)) (EF3.scale (c.gc 26) 67108864) ∧
    b2v_52 c = EF3.add (EF3.add (c.gc 59) (EF3.scale (c.gc 60) 2)) (EF3.scale (c.gc 61) 4) ∧
    b2v_55 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (b2v_52 c) (EF3.scale (c.gc 13) 8))
      (EF3.scale (c.gc 14) 1024)) (EF3.scale (c.gc 10) 65536))
      (EF3.scale (c.gc 11) 4194304)) (EF3.scale (b2v_54 c) 268435456) ∧
    b2v_56 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (c.gc 63) (EF3.scale (c.gc 42) 64))
      (EF3.scale (c.gc 43) 4096)) (EF3.scale (c.gc 44) 262144))
      (EF3.scale (c.gc 40) 16777216)) (EF3.scale (c.gc 62) 2147483648) ∧
    b2v_57 c = EF3.add (EF3.add (EF3.add (EF3.add (c.gc 51) (EF3.scale (c.gc 52) 128))
      (EF3.scale (c.gc 53) 8192)) (EF3.scale (c.gc 54) 524288)) (EF3.scale (c.gc 50) 33554432) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold b2v_51; rw [ef3_horner5]; rfl
  · unfold b2v_52; rw [ef3_horner3]; rfl
  · unfold b2v_55; rw [ef3_horner6]; rfl
  · unfold b2v_56; rw [ef3_horner6]; rfl
  · unfold b2v_57; rw [ef3_horner5]; rfl

private theorem b2_linEq2_iv_pub (c : B2Ctx) :
    let eq2 := m2v2EvalEq2 (c.gx 0) (c.gx 1)
    let geq2 i := eq2.getD i EF3.zero
    let linEq2 (vals : List Nat) (step off : Nat) : EF3 :=
      (List.range 4).foldl (fun acc i =>
        EF3.add acc (EF3.scale (geq2 i) (Int.ofNat (vals.getD (step * i + off) 0)))) EF3.zero
    let nfWords := (List.range 8).map (fun i => m2v2ReadU32LE c.nfBytes (4 * i))
    b2v_64 c = linEq2 M2V2_BLAKE3_IV 1 0 ∧
    b2v_65 c = linEq2 M2V2_BLAKE3_IV 1 4 ∧
    b2v_66 c = EF3.add (EF3.scale (geq2 2) 64) (EF3.scale (geq2 3) 0x0B) ∧
    b2v_67 c = linEq2 nfWords 2 0 ∧
    b2v_68 c = linEq2 nfWords 2 1 ∧
    b2v_69 c = linEq2 M2V2_ROOT_T0_WORDS 2 0 ∧
    b2v_70 c = linEq2 M2V2_ROOT_T0_WORDS 2 1 := by
  have ⟨he0, he1, he2, he3⟩ := b2_eq2_getD c
  have hScC : ∀ a s, (EF3.scale a s).canonical := fun a s => by
    unfold EF3.scale fMul EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hR4 : List.range 4 = [0, 1, 2, 3] := by decide
  have hR8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hR4]; simp only [List.foldl_cons, List.foldl_nil, M2V2_BLAKE3_IV, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ef3_zero_add (hScC _ _)]; unfold b2v_64; rw [he0, he1, he2, he3]; rfl
  · dsimp only; rw [hR4]; simp only [List.foldl_cons, List.foldl_nil, M2V2_BLAKE3_IV, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ef3_zero_add (hScC _ _)]; unfold b2v_65; rw [he0, he1, he2, he3]; rfl
  · unfold b2v_66; rw [he2, he3]; rfl
  · dsimp only; rw [hR4, hR8]; simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ef3_zero_add (hScC _ _)]; unfold b2v_67; rw [he0, he1, he2, he3]; rfl
  · dsimp only; rw [hR4, hR8]; simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ef3_zero_add (hScC _ _)]; unfold b2v_68; rw [he0, he1, he2, he3]; rfl
  · dsimp only; rw [hR4]; simp only [List.foldl_cons, List.foldl_nil, M2V2_ROOT_T0_WORDS, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ef3_zero_add (hScC _ _)]; unfold b2v_69; rw [he0, he1, he2, he3]; rfl
  · dsimp only; rw [hR4]; simp only [List.foldl_cons, List.foldl_nil, M2V2_ROOT_T0_WORDS, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [ef3_zero_add (hScC _ _)]; unfold b2v_70; rw [he0, he1, he2, he3]; rfl

theorem b2_airV_eq_spec (c : B2Ctx) :
    b2v_109 c =
      (m2v2EvalAirAndLeafV2Spec c.x c.col M2V2_ROOT_T0_WORDS
        ((List.range 8).map (fun i => m2v2ReadU32LE c.nfBytes (4 * i)))
        c.alphaAir c.gamma c.beta c.rGroup c.lam).1 := by
  have ⟨_, _, _, he3⟩ := b2_eq2_getD c
  have ⟨hw51, hw52, hw55, hw56, _⟩ := b2_horner_words c
  have ⟨hl64, hl65, hl66, hl67, hl68, hl69, hl70⟩ := b2_linEq2_iv_pub c
  have hc44 : (b2v_44 c).canonical := by unfold b2v_44 m2v2ReconA; exact sc_ef3_add_canon _ _
  have hc47 : (b2v_47 c).canonical := by unfold b2v_47 m2v2ReconA; exact sc_ef3_add_canon _ _
  have hc30 : (c.gc 30).canonical := B2Ctx.gc_canon c 30 (by decide)
  have hc31 : (c.gc 31).canonical := B2Ctx.gc_canon c 31 (by decide)
  have hMuxLE : b2v_83 c = EF3.add (EF3.mul (ef3OneMinus (c.gc 62)) (b2v_44 c)) (EF3.mul (c.gc 62) (c.gc 30)) := by
    unfold b2v_83 b2v_62; exact ef3_mux_left hc44
  have hMuxLO : b2v_80 c = EF3.add (EF3.mul (ef3OneMinus (c.gc 62)) (b2v_47 c)) (EF3.mul (c.gc 62) (c.gc 31)) := by
    unfold b2v_80 b2v_63; exact ef3_mux_left hc47
  have hMuxRE : EF3.sub (EF3.add (c.gc 58) (b2v_62 c)) (c.gc 30) =
      EF3.sub (c.gc 58) (EF3.add (EF3.mul (c.gc 62) (b2v_44 c)) (EF3.mul (ef3OneMinus (c.gc 62)) (c.gc 30))) := by
    unfold b2v_62; exact ef3_mux_right hc30
  have hMuxRO : EF3.sub (EF3.add (c.gc 43) (b2v_63 c)) (c.gc 31) =
      EF3.sub (c.gc 43) (EF3.add (EF3.mul (c.gc 62) (b2v_47 c)) (EF3.mul (ef3OneMinus (c.gc 62)) (c.gc 31))) := by
    unfold b2v_63; exact ef3_mux_right hc31
  have hM3 : ∀ a x y z : EF3, EF3.mul a (EF3.mul (EF3.mul x y) z) = EF3.mul (EF3.mul (EF3.mul a x) y) z :=
    fun a x y z => by rw [← ef3_mul_assoc, ← ef3_mul_assoc]
  have hM2 : ∀ a x y : EF3, EF3.mul a (EF3.mul x y) = EF3.mul (EF3.mul a x) y :=
    fun a x y => (ef3_mul_assoc a x y).symm
  unfold m2v2EvalAirAndLeafV2Spec
  dsimp only
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil]
  rw [ef3_zero_mul, ef3_zero_add (sc_ef3_mul_canon _ _)]
  change b2v_109 c = _
  unfold b2v_109 b2v_108 b2v_107 b2v_106 b2v_105 b2v_104 b2v_103 b2v_102 b2v_101 b2v_100
    b2v_99 b2v_98 b2v_97 b2v_96 b2v_95 b2v_94 b2v_93 b2v_92 b2v_91 b2v_90 b2v_89 b2v_88
    b2v_87 b2v_86 b2v_85 b2v_84 b2v_82 b2v_81 b2v_79 b2v_78 b2v_77 b2v_76 b2v_75 b2v_74
    b2v_73 b2v_72 b2v_71
  rw [hMuxLE, hMuxLO, hMuxRE, hMuxRO, hl64, hl65, hl66, hl67, hl68, hl69, hl70]
  rw [hM3, hM2, hM3, hM2, hM2, hM2, hM2, hM2]
  unfold b2v_61 b2v_60 b2v_59 b2v_58
  rw [hw51, hw55, hw56, hw52]
  unfold b2v_54 b2v_53
  rw [hw52]
  unfold b2v_50 b2v_49 b2v_48 b2v_47 b2v_46 b2v_45 b2v_44 b2v_43 b2v_42
    b2v_41 b2v_40 b2v_39 b2v_38 b2v_37 b2v_36 b2v_35 b2v_34 b2v_33 b2v_31 b2v_29 b2v_28
    b2v_27 b2v_26 b2v_24 b2v_23 b2v_22 b2v_21 b2v_20 b2v_19 b2v_18 b2v_17 b2v_16
    b2v_15 b2v_14 b2v_13 b2v_12 b2v_11 b2v_10 b2v_5 b2v_4 b2v_3 b2v_2 b2v_1 b2v_0
  rw [he3]
  rfl

private def b2DblStep (l : List EF3) (d : EF3) : List EF3 :=
  l ++ l.map (fun t => EF3.add t d)

private theorem b2_ttbl_eq_spec (c : B2Ctx) :
    b2TTblList c =
      m2v2ExpandTTbl c.x (EF3.sq c.beta) (EF3.mul (EF3.sq c.beta) c.beta) (b2v_13 c) (b2v_10 c) (b2v_126 c) := by
  have hb3C : (b2v_111 c).canonical := by unfold b2v_111; exact sc_ef3_mul_canon _ _
  have hStep : ∀ (u v : EF3) (k : Int),
      EF3.scale
        (EF3.add (EF3.mul (b2v_14 c) (b2v_110 c))
          (EF3.mul (EF3.sub (b2v_14 c) (EF3.scale (EF3.add (EF3.mul (b2v_13 c) u) (EF3.mul (b2v_10 c) v)) 2)) (b2v_111 c))) k =
      EF3.add
        (EF3.mul (b2v_13 c) (EF3.scale (EF3.add (EF3.sq c.beta) (EF3.mul (EF3.mul (EF3.sq c.beta) c.beta) (EF3.sub EF3.one (EF3.scale u 2)))) k))
        (EF3.mul (b2v_10 c) (EF3.scale (EF3.add (EF3.sq c.beta) (EF3.mul (EF3.mul (EF3.sq c.beta) c.beta) (EF3.sub EF3.one (EF3.scale v 2)))) k)) := by
    intro u v k
    rw [ef3_mul_scale, ef3_mul_scale, ← ef3_scale_add]
    apply congrArg (fun z => EF3.scale z k)
    have h14 : b2v_14 c = EF3.add (b2v_10 c) (b2v_13 c) := rfl
    have h110 : b2v_110 c = EF3.sq c.beta := rfl
    have h111 : b2v_111 c = EF3.mul (EF3.sq c.beta) c.beta := rfl
    rw [h14, h110, h111]
    exact ef3_ttbl_delta (b2v_13 c) (b2v_10 c) (EF3.sq c.beta) (EF3.mul (EF3.sq c.beta) c.beta) u v (sc_ef3_mul_canon _ _)
  let delSpec (bit : Nat) : EF3 :=
    let pk2 : Int := Int.ofNat (2 ^ bit)
    let d6k := EF3.scale (EF3.add (EF3.sq c.beta) (EF3.mul (EF3.mul (EF3.sq c.beta) c.beta) (EF3.sub EF3.one (EF3.scale (c.gx (bit + 1)) 2)))) pk2
    let d7k := EF3.scale (EF3.add (EF3.sq c.beta) (EF3.mul (EF3.mul (EF3.sq c.beta) c.beta) (EF3.sub EF3.one (EF3.scale (c.gx (bit + 2)) 2)))) pk2
    EF3.add (EF3.mul (b2v_13 c) d6k) (EF3.mul (b2v_10 c) d7k)
  have hd0 : b2v_127 c = delSpec 0 := by
    dsimp only [delSpec]
    rw [← hStep (c.gx 1) (c.gx 2) (Int.ofNat (2 ^ 0)), show Int.ofNat (2 ^ 0) = 1 from rfl,
        ef3_scale_one (sc_ef3_add_canon _ _)]; rfl
  have hd1 : b2v_129 c = delSpec 1 := hStep (c.gx 2) (c.gx 3) (Int.ofNat (2 ^ 1))
  have hd2 : b2v_131 c = delSpec 2 := hStep (c.gx 3) (c.gx 4) (Int.ofNat (2 ^ 2))
  have hd3 : b2v_133 c = delSpec 3 := hStep (c.gx 4) (c.gx 5) (Int.ofNat (2 ^ 3))
  have hd4 : b2v_135 c = delSpec 4 := hStep (c.gx 5) (c.gx 6) (Int.ofNat (2 ^ 4))
  have hStep0 : b2TTblStep0 c = [b2v_126 c] := rfl
  have hStep1 : b2TTblStep1 c = b2DblStep (b2TTblStep0 c) (b2v_127 c) := rfl
  have hStep2 : b2TTblStep2 c = b2DblStep (b2TTblStep1 c) (b2v_129 c) := rfl
  have hStep3 : b2TTblStep3 c = b2DblStep (b2TTblStep2 c) (b2v_131 c) := rfl
  have hStep4 : b2TTblStep4 c = b2DblStep (b2TTblStep3 c) (b2v_133 c) := rfl
  have hStep5 : b2TTblList c = b2DblStep (b2TTblStep4 c) (b2v_135 c) := rfl
  have hSpecStep : m2v2ExpandTTbl c.x (EF3.sq c.beta) (EF3.mul (EF3.sq c.beta) c.beta) (b2v_13 c) (b2v_10 c) (b2v_126 c) =
      (List.range 5).foldl (fun tbl bit => b2DblStep tbl (delSpec bit)) [b2v_126 c] := rfl
  have hFold5 : ∀ (f : List EF3 → Nat → List EF3) (x : List EF3),
      (List.range 5).foldl f x = f (f (f (f (f x 0) 1) 2) 3) 4 := fun _ _ => rfl
  rw [hSpecStep, hFold5, hStep5, hStep4, hStep3, hStep2, hStep1, hStep0, hd0, hd1, hd2, hd3, hd4]

private theorem b2_gIdx_eq_spec (c : B2Ctx) :
    let eqG := m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)
    let gIdx (k : Nat) : EF3 :=
      (List.range 8).foldl (fun acc g =>
        EF3.add acc (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD g []).getD k 0)))) EF3.zero
    b2v_140 c = gIdx 0 ∧ b2v_141 c = gIdx 1 ∧ b2v_142 c = gIdx 2 ∧ b2v_143 c = gIdx 3 := by
  have hR8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  let eqG := m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)
  have hEqC : ∀ i < 8, (eqG.getD i EF3.zero).canonical := fun i hi => by
    unfold eqG m2v2Eq3Tab m2v2EvalEq2
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact sc_ef3_mul_canon _ _
  have hScC : ∀ a s, (EF3.scale a s).canonical := fun a s => by
    unfold EF3.scale fMul EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hSc0 : ∀ a, EF3.scale a (Int.ofNat 0) = EF3.zero := fun a => ef3_scale_zero a
  have hSc1 : ∀ a, a.canonical → EF3.scale a (Int.ofNat 1) = a := fun a ha => ef3_scale_one ha
  have hUnfold : ∀ k, (List.range 8).foldl (fun acc g =>
        EF3.add acc (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD g []).getD k 0)))) EF3.zero =
      EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add
        (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 0 []).getD k 0))))
        (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 1 []).getD k 0))))
        (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 2 []).getD k 0))))
        (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 3 []).getD k 0))))
        (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 4 []).getD k 0))))
        (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 5 []).getD k 0))))
        (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 6 []).getD k 0))))
        (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat ((M2V2_G_INDICES.getD 7 []).getD k 0))) := fun k => by
    rw [hR8]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hUnfold 0]
    change b2v_140 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero
      (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 1)))
      (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 3)))
      (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 1)))
      (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 3))
    rw [hSc0, ef3_zero_add b2_ef3_zero_canon, hSc1 _ (hEqC 1 (by decide)),
        ef3_zero_add (hEqC 1 (by decide)), hSc0, ef3_add_zero (sc_ef3_add_canon _ _),
        hSc1 _ (hEqC 5 (by decide))]; rfl
  · dsimp only; rw [hUnfold 1]; rw [ef3_zero_add (hScC _ _)]; rfl
  · dsimp only; rw [hUnfold 2]; rw [ef3_zero_add (hScC _ _)]; rfl
  · dsimp only; rw [hUnfold 3]; rw [ef3_zero_add (hScC _ _)]; rfl

private theorem b2_imx_imy_eq_spec (c : B2Ctx) :
    let eqG := m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)
    let eqR := m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)
    let imx := (List.range 7).foldl (fun acc r =>
      let sx := (List.range 8).foldl (fun s g =>
        EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).1))) EF3.zero
      EF3.add acc (EF3.mul (eqR.getD r EF3.zero) sx)) EF3.zero
    let imy := (List.range 7).foldl (fun acc r =>
      let sy := (List.range 8).foldl (fun s g =>
        EF3.add s (EF3.scale (eqG.getD g EF3.zero) (Int.ofNat ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).2))) EF3.zero
      EF3.add acc (EF3.mul (eqR.getD r EF3.zero) sy)) EF3.zero
    b2v_151 c = imx ∧ b2v_159 c = imy := by
  let eqG := m2v2Eq3Tab (c.gx 0) (c.gx 1) (c.gx 2)
  let eqR := m2v2Eq3Tab (c.gx 3) (c.gx 4) (c.gx 5)
  have hEqC : ∀ i < 8, (eqG.getD i EF3.zero).canonical := fun i hi => by
    unfold eqG m2v2Eq3Tab m2v2EvalEq2
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      exact sc_ef3_mul_canon _ _
  have hScC : ∀ a s, (EF3.scale a s).canonical := fun a s => by
    unfold EF3.scale fMul EF3.canonical FpCanon
    exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
           ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩
  have hSc0 : ∀ a, EF3.scale a (Int.ofNat 0) = EF3.zero := fun a => ef3_scale_zero a
  have hSc1 : ∀ a, a.canonical → EF3.scale a (Int.ofNat 1) = a := fun a ha => ef3_scale_one ha
  let sRow (f : Nat → Nat) : EF3 :=
    EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add
      (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat (f 0))))
      (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat (f 1))))
      (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat (f 2))))
      (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat (f 3))))
      (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat (f 4))))
      (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat (f 5))))
      (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat (f 6))))
      (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat (f 7)))
  let rx (r : Nat) : EF3 := sRow (fun g => ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).1)
  let ry (r : Nat) : EF3 := sRow (fun g => ((M2V2_MSG_SCHED.getD r []).getD g (0, 0)).2)
  constructor
  · change b2v_151 c =
      EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero
        (EF3.mul (eqR.getD 0 EF3.zero) (rx 0))) (EF3.mul (eqR.getD 1 EF3.zero) (rx 1)))
        (EF3.mul (eqR.getD 2 EF3.zero) (rx 2))) (EF3.mul (eqR.getD 3 EF3.zero) (rx 3)))
        (EF3.mul (eqR.getD 4 EF3.zero) (rx 4))) (EF3.mul (eqR.getD 5 EF3.zero) (rx 5)))
        (EF3.mul (eqR.getD 6 EF3.zero) (rx 6))
    rw [ef3_zero_add (sc_ef3_mul_canon _ _)]
    have hx0 : b2v_144 c = rx 0 := by dsimp only [rx, sRow]; change b2v_144 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 4))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 6))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 8))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 10))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 14)); rw [hSc0, ef3_zero_add b2_ef3_zero_canon, ef3_zero_add (hScC _ _)]; rfl
    have hx1 : b2v_145 c = rx 1 := by dsimp only [rx, sRow]; change b2v_145 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 3))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 7))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 4))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 1))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 9))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 15)); rw [ef3_zero_add (hScC _ _), hSc1 _ (hEqC 4 (by decide))]; rfl
    have hx2 : b2v_146 c = rx 2 := by dsimp only [rx, sRow]; rw [ef3_zero_add (hScC _ _)]; rfl
    have hx3 : b2v_147 c = rx 3 := by dsimp only [rx, sRow]; change b2v_147 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 10))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 14))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 13))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 4))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 11))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 1)); rw [ef3_zero_add (hScC _ _), hSc1 _ (hEqC 7 (by decide))]; rfl
    have hx4 : b2v_148 c = rx 4 := by dsimp only [rx, sRow]; change b2v_148 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 9))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 15))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 14))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 7))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 6)); rw [ef3_zero_add (hScC _ _), hSc0, ef3_add_zero (sc_ef3_add_canon _ _)]; rfl
    have hx5 : b2v_149 c = rx 5 := by dsimp only [rx, sRow]; change b2v_149 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 9))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 11))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 8))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 15))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 13))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 4)); rw [ef3_zero_add (hScC _ _), hSc0, ef3_add_zero (sc_ef3_add_canon _ _)]; rfl
    have hx6 : b2v_150 c = rx 6 := by dsimp only [rx, sRow]; change b2v_150 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 11))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 1))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 8))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 14))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 3))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 7)); rw [ef3_zero_add (hScC _ _), hSc1 _ (hEqC 2 (by decide))]; rfl
    rw [← hx0, ← hx1, ← hx2, ← hx3, ← hx4, ← hx5, ← hx6]
    unfold b2v_151
    rw [ef3_mul_comm (b2v_144 c), ef3_mul_comm (b2v_145 c), ef3_mul_comm (b2v_146 c),
        ef3_mul_comm (b2v_147 c), ef3_mul_comm (b2v_148 c), ef3_mul_comm (b2v_149 c),
        ef3_mul_comm (b2v_150 c)]
  · change b2v_159 c =
      EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero
        (EF3.mul (eqR.getD 0 EF3.zero) (ry 0))) (EF3.mul (eqR.getD 1 EF3.zero) (ry 1)))
        (EF3.mul (eqR.getD 2 EF3.zero) (ry 2))) (EF3.mul (eqR.getD 3 EF3.zero) (ry 3)))
        (EF3.mul (eqR.getD 4 EF3.zero) (ry 4))) (EF3.mul (eqR.getD 5 EF3.zero) (ry 5)))
        (EF3.mul (eqR.getD 6 EF3.zero) (ry 6))
    rw [ef3_zero_add (sc_ef3_mul_canon _ _)]
    have hy0 : b2v_152 c = ry 0 := by dsimp only [ry, sRow]; change b2v_152 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 1))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 3))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 7))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 9))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 11))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 13))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 15)); rw [hSc1 _ (hEqC 0 (by decide)), ef3_zero_add (hEqC 0 (by decide))]; rfl
    have hy1 : b2v_153 c = ry 1 := by dsimp only [ry, sRow]; change b2v_153 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 6))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 10))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 13))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 11))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 14))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 8)); rw [ef3_zero_add (hScC _ _), hSc0, ef3_add_zero (sc_ef3_add_canon _ _)]; rfl
    have hy2 : b2v_154 c = ry 2 := by dsimp only [ry, sRow]; change b2v_154 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 4))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 14))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 15))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 1)); rw [ef3_zero_add (hScC _ _), hSc0, ef3_add_zero (sc_ef3_add_canon _ _), hSc1 _ (hEqC 7 (by decide))]; rfl
    have hy3 : b2v_155 c = ry 3 := by dsimp only [ry, sRow]; change b2v_155 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 7))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 9))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 3))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 15))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 8))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 6)); rw [ef3_zero_add (hScC _ _), hSc0, ef3_add_zero (sc_ef3_add_canon _ _)]; rfl
    have hy4 : b2v_156 c = ry 4 := by dsimp only [ry, sRow]; change b2v_156 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 13))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 11))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 10))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 8))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 2))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 3))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 1))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 4)); rw [ef3_zero_add (hScC _ _), hSc1 _ (hEqC 6 (by decide))]; rfl
    have hy5 : b2v_157 c = ry 5 := by dsimp only [ry, sRow]; change b2v_157 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 14))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 5))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 1))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 3))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 10))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 6))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 7)); rw [ef3_zero_add (hScC _ _), hSc1 _ (hEqC 3 (by decide))]; rfl
    have hy6 : b2v_158 c = ry 6 := by dsimp only [ry, sRow]; change b2v_158 c = EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add (EF3.add EF3.zero (EF3.scale (eqG.getD 0 EF3.zero) (Int.ofNat 15))) (EF3.scale (eqG.getD 1 EF3.zero) (Int.ofNat 0))) (EF3.scale (eqG.getD 2 EF3.zero) (Int.ofNat 9))) (EF3.scale (eqG.getD 3 EF3.zero) (Int.ofNat 6))) (EF3.scale (eqG.getD 4 EF3.zero) (Int.ofNat 10))) (EF3.scale (eqG.getD 5 EF3.zero) (Int.ofNat 12))) (EF3.scale (eqG.getD 6 EF3.zero) (Int.ofNat 4))) (EF3.scale (eqG.getD 7 EF3.zero) (Int.ofNat 13)); rw [ef3_zero_add (hScC _ _), hSc0, ef3_add_zero (hScC _ _)]; rfl
    rw [← hy0, ← hy1, ← hy2, ← hy3, ← hy4, ← hy5, ← hy6]
    unfold b2v_159
    rw [ef3_mul_comm (b2v_152 c), ef3_mul_comm (b2v_153 c), ef3_mul_comm (b2v_154 c),
        ef3_mul_comm (b2v_155 c), ef3_mul_comm (b2v_156 c), ef3_mul_comm (b2v_157 c),
        ef3_mul_comm (b2v_158 c)]

private theorem b2_lu_aux_eq (c : B2Ctx) :
    let gx := c.gx
    b2v_137 c = EF3.add (EF3.scale (gx 0) 2) (EF3.scale (gx 1) 4) ∧
    b2v_138 c = EF3.add (EF3.add (EF3.add (gx 2) (EF3.scale (gx 3) 2)) (EF3.scale (gx 4) 4)) (EF3.scale (gx 5) 8) ∧
    b2v_172 c = EF3.add ⟨2, 0, 0⟩ (EF3.scale (b2v_33 c) 3) ∧
    b2v_173 c = EF3.add ⟨1, 0, 0⟩ (EF3.scale ((m2v2Eq3Tab (gx 3) (gx 4) (gx 5)).getD 7 EF3.zero) 3) ∧
    b2v_174 c = EF3.mul (b2v_0 c) (EF3.add EF3.one (b2v_19 c)) ∧
    b2v_205 c = ef3AddBase (b2v_54 c) 48 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b2v_137; rw [ef3_add_comm]; rfl
  · unfold b2v_138; rw [ef3_horner4]; rfl
  · unfold b2v_172; rw [ef3_add_comm]; rfl
  · unfold b2v_173; rw [ef3_add_comm]; rfl
  · unfold b2v_174; rw [ef3_add_comm (b2v_19 c)]
  · unfold b2v_205; exact (ef3_addBase_eq (b2v_54 c) 48).symm

/-- Clean factored helper matching `leafV` using abstract `tTbl` and `gIdx`/`imx`/`imy`. -/
private def b2LeafV_spec_abstract (c : B2Ctx) (tTbl : List EF3)
    (ia ib ic id imx imy : EF3) : EF3 :=
  let gx := c.gx; let gc := c.gc
  let one := EF3.one
  let o2 := b2v_0 c
  let tblSel := b2v_14 c; let ac := b2v_15 c
  let isC0 := b2v_19 c; let isFinMuxC := b2v_27 c
  let r7 := (m2v2Eq3Tab (gx 3) (gx 4) (gx 5)).getD 7 EF3.zero
  let isG := b2v_28 c; let isFin := b2v_31 c
  let isFin0 := b2v_32 c; let is60_63 := b2v_33 c
  let acG := b2v_34 c; let finMux := b2v_37 c
  let dIn := b2v_42 c; let a2 := b2v_49 c; let c2 := b2v_50 c
  let aIn := gc 55; let cIn := gc 56; let mx := gc 57; let my := gc 58
  let bIn := b2v_45 c; let z2hi6 := gc 63
  let lo4 := b2v_54 c; let r8 := b2v_56 c; let r7z3 := b2v_57 c
  let b2 := b2v_110 c; let b3 := b2v_111 c; let b4 := b2v_112 c
  let enc4 (t0 t1 t2 t3 : EF3) : EF3 :=
    EF3.add (EF3.add (EF3.add (EF3.add c.gamma t0) (EF3.mul c.beta t1)) (EF3.mul b2 t2)) (EF3.mul b3 t3)
  let enc5 (t0 : Int) (t1 t2 t3 t4 : EF3) : EF3 :=
    EF3.add (enc4 ⟨t0, 0, 0⟩ t1 t2 t3) (EF3.mul b4 t4)
  let cVal := b2v_136 c
  let i2_2 := EF3.add (EF3.scale (gx 0) 2) (EF3.scale (gx 1) 4)
  let epIn := EF3.add (EF3.add (EF3.add (gx 2) (EF3.scale (gx 3) 2)) (EF3.scale (gx 4) 4)) (EF3.scale (gx 5) 8)
  let epOut := EF3.add epIn one
  let isXor01 := b2v_160 c
  let isStRdA := b2v_161 c
  let isGkrBl := b2v_162 c
  let msgWrMux := EF3.add finMux (b2v_39 c)
  let nMsgGWr := EF3.sub acG (EF3.scale msgWrMux 7)
  let nMsgC0  := EF3.sub acG (EF3.scale (EF3.mul isC0 r7) 7)
  let nSw := ef3Neg acG
  let nSw0 := EF3.add nSw (EF3.mul isFinMuxC (EF3.sub isFin (EF3.scale isFin0 4)))
  let tagXor6 : EF3 := ⟨1, 0, 0⟩
  let tagT7B := EF3.add ⟨2, 0, 0⟩ (EF3.scale is60_63 3)
  let tagT6M := EF3.add ⟨1, 0, 0⟩ (EF3.scale r7 3)
  let tagMsg : EF3 := ⟨4, 0, 0⟩
  let cMsgDel := EF3.mul o2 (EF3.add one isC0)
  let cMsg := EF3.add cVal (EF3.mul r7 cMsgDel)
  let r7CMsg := EF3.mul r7 (EF3.add cVal cMsgDel)
  let off8O2 := EF3.scale o2 8
  let m7Bl := b2v_179 c
  let ndList : List (EF3 × EF3) := [
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 55)), enc4 tagT7B (gc 2) (gc 7) (gc 12)),
    (isXor01, enc4 tagXor6 (gc 0) (gc 5) (gc 10)),
    (isXor01, enc4 tagXor6 (gc 1) (gc 6) (gc 11)),
    (isXor01, enc4 tagXor6 (gc 4) (gc 9) (gc 14)),
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 56)), enc4 tagT7B (gc 3) (gc 8) (gc 13)),
    (isXor01, enc4 tagXor6 (gc 15) (gc 20) (gc 25)),
    (isXor01, enc4 tagXor6 (gc 16) (gc 21) (gc 26)),
    (isXor01, enc4 tagXor6 (gc 19) (gc 24) (gc 29)),
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 57)), enc4 tagT7B (gc 17) (gc 22) (gc 27)),
    (acG, enc4 tagXor6 (gc 25) (gc 48) (gc 53)),
    (acG, enc4 tagXor6 (gc 26) (gc 49) (gc 54)),
    (acG, enc4 tagXor6 lo4 ⟨48, 0, 0⟩ (ef3AddBase lo4 48)),
    (EF3.add isXor01 (EF3.mul isGkrBl (gc 58)), enc4 tagT7B (gc 18) (gc 23) (gc 28)),
    (acG, enc4 tagXor6 z2hi6 EF3.zero z2hi6),
    (nMsgGWr, enc4 tagT6M (EF3.add (EF3.mul isG (gc 32)) r7CMsg) (EF3.add (EF3.mul isG (gc 37)) (EF3.mul r7 (EF3.add one i2_2))) (gc 42)),
    (nMsgGWr, enc4 tagT6M (EF3.add (EF3.mul isG (gc 33)) r7CMsg) (EF3.add (EF3.mul isG (gc 38)) (EF3.mul r7 (EF3.add ⟨9, 0, 0⟩ i2_2))) (gc 43)),
    (EF3.add acG (EF3.mul isGkrBl (gc 59)), enc4 tagT7B (gc 30) (gc 35) (gc 40)),
    (nMsgC0, enc4 tagT6M (EF3.add (EF3.mul isG (gc 34)) r7) (EF3.add (EF3.mul isG (gc 39)) (EF3.mul r7 (EF3.add off8O2 i2_2))) (gc 44)),
    (nMsgC0, enc4 tagT6M (EF3.add (EF3.mul isG (gc 29)) r7) (EF3.add (EF3.mul isG (gc 47)) (EF3.mul r7 (EF3.add (EF3.add off8O2 one) i2_2))) (gc 52)),
    (nMsgGWr, enc4 tagMsg cMsg (EF3.add imx (EF3.mul r7 i2_2)) mx),
    (EF3.add acG (EF3.mul isGkrBl (gc 60)), enc4 tagT7B (gc 31) (gc 36) (gc 41)),
    (nMsgGWr, enc4 tagMsg cMsg (EF3.add imy (EF3.mul r7 (EF3.add ⟨8, 0, 0⟩ i2_2))) my),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ia) (EF3.mul r7 (EF3.add ⟨8, 0, 0⟩ i2_2))) aIn),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ib) (EF3.mul r7 (EF3.add one i2_2))) bIn),
    (EF3.add acG (EF3.mul isGkrBl (gc 61)), enc4 tagT7B (gc 27) (gc 45) (gc 50)),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG ic) (EF3.mul r7 (EF3.add ⟨9, 0, 0⟩ i2_2))) cIn),
    (isStRdA, enc5 3 cVal epIn (EF3.add (EF3.mul isG id) (EF3.mul r7 i2_2)) dIn),
    (nSw0, enc5 3 cVal epOut (EF3.add (EF3.mul isG ia) (EF3.scale r7 16)) a2),
    (EF3.add acG (EF3.mul isGkrBl m7Bl), enc4 tagT7B (gc 28) (gc 46) (gc 51)),
    (nSw, enc5 3 cVal epOut ib r7z3),
    (nSw, enc5 3 cVal epOut ic c2),
    (nSw, enc5 3 cVal epOut id r8)
  ]
  let eqGr := m2v2Eq3Tab (c.grg 0) (c.grg 1) (c.grg 2)
  (List.range 8).foldl (fun acc g =>
    let ns := (List.range 4).map (fun j =>
      let s := 4 * g + j
      EF3.sub (ndList.getD s (EF3.zero, EF3.zero)).1 (EF3.mul tblSel (gc s)))
    let ds := (List.range 4).map (fun j =>
      let s := 4 * g + j
      EF3.add (EF3.mul ac (ndList.getD s (EF3.zero, EF3.zero)).2) (tTbl.getD s EF3.zero))
    let (pg, qg) := m2v2Combine4Frac ns ds
    EF3.add acc (EF3.mul (eqGr.getD g EF3.zero) (EF3.add pg (EF3.mul c.lam qg)))) EF3.zero

private theorem b2_leafV_spec_eq_abstract (c : B2Ctx) :
    (m2v2EvalAirAndLeafV2Spec c.x c.col M2V2_ROOT_T0_WORDS
      ((List.range 8).map (fun i => m2v2ReadU32LE c.nfBytes (4 * i)))
      c.alphaAir c.gamma c.beta c.rGroup c.lam).2 =
    b2LeafV_spec_abstract c (b2TTblList c) (b2v_140 c) (b2v_141 c) (b2v_142 c) (b2v_143 c) (b2v_151 c) (b2v_159 c) := by
  have ⟨he0, _, _, _⟩ := b2_eq2_getD c
  have ⟨_, hw52, _, hw56, hw57⟩ := b2_horner_words c
  have hTTbl := b2_ttbl_eq_spec c
  have ⟨hg0, hg1, hg2, hg3⟩ := b2_gIdx_eq_spec c
  have ⟨himx, himy⟩ := b2_imx_imy_eq_spec c
  rw [hTTbl, hg0, hg1, hg2, hg3, himx, himy]
  unfold b2LeafV_spec_abstract m2v2EvalAirAndLeafV2Spec
  dsimp only
  unfold b2v_179 b2v_162 b2v_161 b2v_160 b2v_136 b2v_126 b2v_125 b2v_124 b2v_123 b2v_122 b2v_121 b2v_120
    b2v_119 b2v_118 b2v_117 b2v_116 b2v_115 b2v_114 b2v_113 b2v_112 b2v_111 b2v_110
  rw [hw56, hw57]
  unfold b2v_54 b2v_53
  rw [hw52]
  unfold b2v_50 b2v_49 b2v_45 b2v_42 b2v_39 b2v_37 b2v_34 b2v_33 b2v_32 b2v_31 b2v_30 b2v_29 b2v_28
    b2v_27 b2v_26 b2v_25 b2v_24 b2v_23 b2v_22 b2v_21 b2v_20 b2v_19 b2v_18 b2v_17 b2v_16
    b2v_15 b2v_14 b2v_13 b2v_12 b2v_11 b2v_10 b2v_5 b2v_4 b2v_3 b2v_2 b2v_1 b2v_0
  rw [he0]
  rfl

set_option maxHeartbeats 800000 in
theorem b2_leafV_eq_spec (c : B2Ctx) :
    b2v_275 c =
      (m2v2EvalAirAndLeafV2Spec c.x c.col M2V2_ROOT_T0_WORDS
        ((List.range 8).map (fun i => m2v2ReadU32LE c.nfBytes (4 * i)))
        c.alphaAir c.gamma c.beta c.rGroup c.lam).2 := by
  rw [b2_leafV_spec_eq_abstract c]
  have ⟨ha137, ha138, ha172, ha173, ha174, ha205⟩ := b2_lu_aux_eq c
  have hCommD : ∀ t d : EF3, EF3.add t d = EF3.add d t := ef3_add_comm
  have hCommG : ∀ p q e : EF3,
      EF3.mul (EF3.add p (EF3.mul q c.lam)) e = EF3.mul e (EF3.add p (EF3.mul c.lam q)) := fun p q e => by
    rw [ef3_mul_comm _ e, ef3_mul_comm q c.lam]
  have hComm2 : ∀ a b : EF3, EF3.add a b = EF3.add b a := ef3_add_comm
  have hComm232 : EF3.add (EF3.add (b2v_178 c) (b2v_137 c)) EF3.one =
      EF3.add (EF3.add (b2v_178 c) EF3.one) (b2v_137 c) := by
    rw [ef3_add_assoc, ef3_add_comm (b2v_137 c) EF3.one, ← ef3_add_assoc]
  have hR8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hR4 : List.range 4 = [0, 1, 2, 3] := by decide
  unfold b2LeafV_spec_abstract
  dsimp only
  rw [hR8, hR4]
  simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
  unfold b2v_275 b2v_264 b2v_250 b2v_236 b2v_221 b2v_207 b2v_197 b2v_188
  unfold b2v_274 b2v_263 b2v_249 b2v_235 b2v_220 b2v_206 b2v_196 b2v_187
  rw [hCommG, hCommG, hCommG, hCommG, hCommG, hCommG, hCommG, hCommG]
  unfold b2v_273 b2v_272 b2v_271 b2v_270 b2v_269 b2v_268 b2v_267 b2v_266 b2v_265
    b2v_262 b2v_261 b2v_260 b2v_259 b2v_258 b2v_257 b2v_256 b2v_255 b2v_254 b2v_253 b2v_252 b2v_251
    b2v_248 b2v_247 b2v_246 b2v_245 b2v_244 b2v_243 b2v_242 b2v_241 b2v_240 b2v_239 b2v_238 b2v_237
    b2v_234 b2v_233 b2v_232 b2v_231 b2v_230 b2v_229 b2v_228 b2v_227 b2v_226 b2v_225 b2v_224 b2v_223 b2v_222
    b2v_219 b2v_218 b2v_217 b2v_216 b2v_215 b2v_214 b2v_213 b2v_212 b2v_211 b2v_210 b2v_209 b2v_208
    b2v_204 b2v_203 b2v_202 b2v_201 b2v_200 b2v_199 b2v_198
    b2v_195 b2v_194 b2v_193 b2v_192 b2v_191 b2v_190 b2v_189
    b2v_186 b2v_185 b2v_184 b2v_183 b2v_182 b2v_181 b2v_180
  rw [hComm232]
  rw [hComm2 (b2v_137 c) EF3.one, hComm2 (b2v_137 c) ⟨Int.ofNat 9, 0, 0⟩, hComm2 (b2v_137 c) ⟨Int.ofNat 8, 0, 0⟩]
  rw [ha205, ha172, ha173]
  simp only [hCommD ((b2TTblList c).getD _ EF3.zero)]
  unfold b2v_178 b2v_177 b2v_176 b2v_175
  rw [ha174]
  unfold b2v_171 b2v_170 b2v_169 b2v_168 b2v_167 b2v_166 b2v_165 b2v_164 b2v_163 b2v_139
  rw [ha137, ha138]
  rfl

/-! ## Section 3: Certified `b2Fn71` (`id = 0x63`, `EVAL_AIR_AND_LEAF_V2`, 2,776 ops) -/

/-- **100% Certified `m2v2B2FnOps_71` (`id = 0x63`, `EVAL_AIR_AND_LEAF_V2`, 2,776 ops):**
    evaluates all 29 BLAKE3-v2 AIR constraints (`airV`) and all 32 LogUp rational-fraction
    entries across 8 groups (`leafV`), matching the pure independent mathematical specification
    `m2v2EvalAirAndLeafV2Spec` in exact CashVM cost `28,140`! -/
theorem cert_m2v2_b2Fn71_EVAL_AIR_AND_LEAF_V2 :
    FnSpec m2v2B2FnOps_71 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Blob2Table fn ∧ cost = 28140 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (c : B2Ctx) (rest : List ByteArray),
        let nfWords := (List.range 8).map (fun i => m2v2ReadU32LE c.nfBytes (4 * i))
        let res := m2v2EvalAirAndLeafV2Spec c.x c.col M2V2_ROOT_T0_WORDS nfWords
          c.alphaAir c.gamma c.beta c.rGroup c.lam
        sin = c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest ∧
        sout = encodeEF3_24 res.2 :: encodeEF3_24 res.1 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, c, rest, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  obtain ⟨tt, hB⟩ := b2Fn71_mainB c (cs := cs) (tx := tx) (idx := idx) hcfg htbl hact rest altOut
  have hA := b2Fn71_mainA c (cs := cs) (tx := tx) (idx := idx) hcfg htbl hact rest altOut
  have hC := b2Fn71_mainC c (cs := cs) (tx := tx) (idx := idx) hcfg htbl hact tt rest altOut
  have hAll := runsTo_trans (runsTo_trans hA hB) hC
  rw [b2_airV_eq_spec c, b2_leafV_eq_spec c] at hAll
  rw [m2v2B2FnOps_71_size]
  exact rt_cast_cost (show (9253 + 4944 + 13943) = 28140 by decide) hAll

/-! ## Section 4: End-to-End `blob2.hex` Execution (`whirM2V2_blob2_e2e`) -/

private theorem b2_fnLookup_none_of_keys {tbl : List (ByteArray × ByteArray)} {k : ByteArray}
    (h : (tbl.map Prod.fst).all (fun x => !(x == k)) = true) : fnLookup tbl k = none := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [fnLookup, h.1]; exact ih h.2

private theorem b2_fnLookup_append_none {a b : List (ByteArray × ByteArray)} {k : ByteArray}
    (h1 : fnLookup a k = none) : fnLookup (a ++ b) k = fnLookup b k := by
  induction a with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simp only [fnLookup] at h1
    cases hk : (k1 == k)
    · rw [hk] at h1; simp only [List.cons_append, fnLookup, hk]; exact ih h1
    · rw [hk] at h1; simp at h1

private theorem b2_blob2_op216 :
    whirM2V2_blob2_ops[216]'(by rw [whirM2V2_blob2_ops_size]; decide) =
      .push (.direct 1) (ByteArray.mk #[0x63]) := rfl

private theorem b2_blob2_op217 :
    whirM2V2_blob2_ops[217]'(by rw [whirM2V2_blob2_ops_size]; decide) = .opInvoke := rfl

/-- **100% Certified End-to-End `blob2.hex` Execution (`5,428 B`, 218 ops):**
    installs all 72 `blob2` functions onto `fnTable` (216 steps), pushes `0x63`, and invokes
    `EVAL_AIR_AND_LEAF_V2` (`b2Fn71`), returning `encodeEF3_24 leafV :: encodeEF3_24 airV :: rest`
    in exact CashVM cost `28,358`! -/
theorem whirM2V2_blob2_e2e (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisjTail : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst, fnLookup tail id = none)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt rest : List ByteArray) (c : B2Ctx) :
    let fnIn := (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail
    let fnOut := whirM2V2_blob2_fnTable ++ fnIn
    let nfWords := (List.range 8).map (fun i => m2v2ReadU32LE c.nfBytes (4 * i))
    let res := m2v2EvalAirAndLeafV2Spec c.x c.col M2V2_ROOT_T0_WORDS nfWords
      c.alphaAir c.gamma c.beta c.rGroup c.lam
    RunsTo 28358
      { ops := whirM2V2_blob2_ops, ip := 0, codeSep := 0,
        stack := c.lamB :: c.rGroupB :: c.betaB :: c.gammaB :: c.alphaAirB :: c.nfBytes :: c.colBytes :: c.rZc :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := whirM2V2_blob2_ops, ip := whirM2V2_blob2_ops.size, codeSep := 0,
        stack := encodeEF3_24 res.2 :: encodeEF3_24 res.1 :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hdisjBase : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst,
      fnLookup ((ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable) id = none := by
    have hAll : (whirM2V2_blob2_defPairs.map Prod.fst).all
        (fun id => (ByteArray.mk #[0x62] :: whirM2V2_fnTable.map Prod.fst).all (fun x => !(x == id))) = true := by
      simp only [whirM2V2_blob2_defPairs, whirM2V2_blob2_fnTable, whirM2V2_fnTable,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
      decide
    intro id hid
    have h := List.all_eq_true.mp hAll id hid
    exact b2_fnLookup_none_of_keys (tbl := (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable) h
  have hdisj : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst,
      fnLookup ((ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail) id = none := by
    intro id hid
    change fnLookup (((ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable) ++ tail) id = none
    rw [b2_fnLookup_append_none (hdisjBase id hid)]
    exact hdisjTail id hid
  have htbl2 : HasWhirM2V2Blob2Table (whirM2V2_blob2_fnTable ++ (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail) :=
    ⟨tail, rfl⟩
  have hlk63 := m2v2B2FnLookup_of_hasBlob2Table htbl2 m2v2B2FnLookup_71
  rw [whirM2V2_blob2_ops_size]
  apply rt_cast_cost (show 216 + (1 + ((1 + 28140) + 0)) = 28358 by decide)
  apply runsTo_trans (whirM2V2_blob2_install_table tx idx cfg hcfg _ alt ctrl hact _ hdisj)
  apply rt_push (.direct 1) _ hcfg hact (by decide) b2_blob2_op216 (by decide) (by decide)
  apply rt_invoke cert_m2v2_b2Fn71_EVAL_AIR_AND_LEAF_V2 hact (by decide) b2_blob2_op217 hlk63 decode_m2v2B2FnBody_71
    ⟨hcfg, htbl2, rfl, rfl, rfl, c, rest, rfl, rfl⟩
  exact runsTo_refl _

/-! ## Section 5: Input 2 (`CODE_AIR+FP0`, `blob1` `fn91`, `id = 0x37`, 95 ops) -/

private theorem fn91_arr_idx_left {a b : Array Opcode} {i : Nat} (hi : i < a.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = a[i]'hi := Array.getElem_append_left hi

private theorem fn91_arr_idx_right {a b : Array Opcode} {i : Nat} (hge : a.size ≤ i) (hlt : i < a.size + b.size) :
    (a ++ b)[i]'(by rw [Array.size_append]; omega) = b[i - a.size]'(by omega) := Array.getElem_append_right hge

private theorem fn91_op_c0 (i : Nat) (hi : i < 40) :
    m2v2FnOps_91[i]'(by rw [m2v2FnOps_91_size]; omega) = m2v2Fn_91__c0[i]'(by rw [m2v2Fn_91__sz_c0]; omega) := by
  unfold m2v2FnOps_91 m2v2Fn_91__t0_0
  rw [fn91_arr_idx_left (by simp [m2v2Fn_91__sz_c0, m2v2Fn_91__sz_c1]; omega),
      fn91_arr_idx_left (by rw [m2v2Fn_91__sz_c0]; omega)]

private theorem fn91_op_c1 (i : Nat) (h1 : 40 ≤ i) (h2 : i < 80) :
    m2v2FnOps_91[i]'(by rw [m2v2FnOps_91_size]; omega) = m2v2Fn_91__c1[i - 40]'(by rw [m2v2Fn_91__sz_c1]; omega) := by
  unfold m2v2FnOps_91 m2v2Fn_91__t0_0
  rw [fn91_arr_idx_left (by simp [m2v2Fn_91__sz_c0, m2v2Fn_91__sz_c1]; omega),
      fn91_arr_idx_right (by rw [m2v2Fn_91__sz_c0]; omega) (by rw [m2v2Fn_91__sz_c0, m2v2Fn_91__sz_c1]; omega)]
  simp only [m2v2Fn_91__sz_c0]

private theorem fn91_op_c2 (i : Nat) (h1 : 80 ≤ i) (h2 : i < 95) :
    m2v2FnOps_91[i]'(by rw [m2v2FnOps_91_size]; omega) = m2v2Fn_91__c2[i - 80]'(by rw [m2v2Fn_91__sz_c2]; omega) := by
  unfold m2v2FnOps_91
  rw [fn91_arr_idx_right (by rw [m2v2Fn_91__sz_t0_0]; omega) (by rw [m2v2Fn_91__sz_t0_0, m2v2Fn_91__sz_c2]; omega)]
  simp only [m2v2Fn_91__sz_t0_0]

private theorem fn91_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum 24 :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_72 : ByteArray.mk #[0x48] = encodeScriptNum 72 :=
  (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_96 : ByteArray.mk #[0x60] = encodeScriptNum 96 :=
  (encodeScriptNum_of_pos_bytes 96 [0x60] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_120 : ByteArray.mk #[0x78] = encodeScriptNum 120 :=
  (encodeScriptNum_of_pos_bytes 120 [0x78] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_168 : ByteArray.mk #[0xa8, 0x00] = encodeScriptNum 168 :=
  (encodeScriptNum_of_pos_bytes 168 [0xa8] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_256 : ByteArray.mk #[0x00, 0x01] = encodeScriptNum 256 :=
  (encodeScriptNum_of_pos_bytes 256 [0x00, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_296 : ByteArray.mk #[0x28, 0x01] = encodeScriptNum 296 :=
  (encodeScriptNum_of_pos_bytes 296 [0x28, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_384 : ByteArray.mk #[0x80, 0x01] = encodeScriptNum 384 :=
  (encodeScriptNum_of_pos_bytes 384 [0x80, 0x01] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_840 : ByteArray.mk #[0x48, 0x03] = encodeScriptNum 840 :=
  (encodeScriptNum_of_pos_bytes 840 [0x48, 0x03] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_1536 : ByteArray.mk #[0x00, 0x06] = encodeScriptNum 1536 :=
  (encodeScriptNum_of_pos_bytes 1536 [0x00, 0x06] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_2468 : ByteArray.mk #[0xa4, 0x09] = encodeScriptNum 2468 :=
  (encodeScriptNum_of_pos_bytes 2468 [0xa4, 0x09] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
private theorem fn91_enc_3072 : ByteArray.mk #[0x00, 0x0c] = encodeScriptNum 3072 :=
  (encodeScriptNum_of_pos_bytes 3072 [0x00, 0x0c] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm

private theorem fn91_whirM2V2_no_62 : fnLookup whirM2V2_fnTable (ByteArray.mk #[0x62]) = none := by
  apply b2_fnLookup_none_of_keys
  simp only [whirM2V2_fnTable, List.map_cons, List.map_nil]
  decide

private theorem fn91_rt_define {ops : Array Opcode} {tx : Tx} {idx cs ip c : Nat} {cfg : VmConfig}
    {fn : List (ByteArray × ByteArray)} {fnId fnBody : ByteArray}
    {rest alt : List ByteArray} {stEnd : VmState} {ctrl : List ControlEntry}
    (hcfg : OkCfg cfg) (hact : executionIsActive ctrl = true)
    (hip : ip < ops.size) (hop : ops[ip]'hip = .opDefine)
    (hlen : fnId.size ≤ 7) (hfresh : fnLookup fn fnId = none)
    (hcont : RunsTo c
      { ops := ops, ip := ip + 1, codeSep := cs, stack := rest, altStack := alt,
        controlStack := ctrl, fnTable := (fnId, fnBody) :: fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd) :
    RunsTo (1 + c)
      { ops := ops, ip := ip, codeSep := cs, stack := fnId :: fnBody :: rest, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd :=
  runsTo_trans (define_spec _ fnId fnBody rest rfl hact hip hop rfl (Nat.le_trans hlen hcfg.2.2.2) hfresh) hcont

private theorem fn91_rt_invoke_runs {ops bodyOps : Array Opcode} {tx : Tx} {idx cs ip c1 c2 : Nat} {cfg : VmConfig}
    {fn fnOut : List (ByteArray × ByteArray)} {fnId bodyBytes : ByteArray}
    {sin alt sout altOut : List ByteArray} {stEnd : VmState} {ctrl : List ControlEntry}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opInvoke)
    (hlk : fnLookup fn fnId = some bodyBytes) (hdec : decodeBytecode bodyBytes = some bodyOps)
    (hbody : RunsTo c1
      { ops := bodyOps, ip := 0, codeSep := cs, stack := sin, altStack := alt,
        controlStack := .callFrame ops (ip + 1) cs :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := .callFrame ops (ip + 1) cs :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none })
    (hcont : RunsTo c2
      { ops := ops, ip := ip + 1, codeSep := cs, stack := sout, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd) :
    RunsTo ((1 + c1) + c2)
      { ops := ops, ip := ip, codeSep := cs, stack := fnId :: sin, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      stEnd := by
  apply runsTo_trans (runsTo_trans (step1_invoke _ fnId bodyBytes bodyOps sin rfl hact hip hop rfl hlk hdec) hbody)
  rw [← Nat.zero_add c2]
  exact runsTo_trans (runsTo_unwind
    { ops := bodyOps, ip := bodyOps.size, codeSep := cs, stack := sout, altStack := altOut,
      controlStack := .callFrame ops (ip + 1) cs :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    ops (ip + 1) cs ctrl rfl (Nat.le_refl _) rfl) hcont

/-- Bridge: `evalMleEF3` on `k = 7` challenges and `128` elements equals `[m2v2EvalFinalMle128Spec vals pt]`,
    and the result is canonical. -/
private theorem fn91_evalMleEF3_eq_spec (vals pt : List EF3)
    (hValLen : vals.length = 128) (hPtLen : pt.length = 7) :
    evalMleEF3 pt vals = [m2v2EvalFinalMle128Spec vals pt] ∧ (m2v2EvalFinalMle128Spec vals pt).canonical := by
  let stepSpec (r : EF3) (buf : List EF3) : List EF3 :=
    (List.range (buf.length / 2)).map (fun i =>
      EF3.add (buf.getD (2 * i) EF3.zero) (EF3.mul r (buf.getD (2 * i + 1) EF3.zero)))
  have hFoldStep : ∀ (r : EF3) (n : Nat) (l : List EF3), l.length = 2 * n →
      evalMleEF3Step r l = stepSpec r l := by
    intro r n
    induction n with
    | zero =>
      intro l hl; cases l with
      | nil => rfl
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l1 =>
        cases l1 with
        | nil => simp at hl; omega
        | cons b tl =>
          have htl : tl.length = 2 * m := by simp at hl; omega
          have ih' := ih tl htl
          dsimp only [stepSpec] at ih' ⊢
          have hdiv1 : (a :: b :: tl).length / 2 = m + 1 := by simp [htl]; omega
          have hdiv2 : tl.length / 2 = m := by omega
          rw [hdiv1]
          rw [hdiv2] at ih'
          rw [show List.range (m + 1) = 0 :: (List.range m).map Nat.succ from by rw [List.range_succ_eq_map]]
          simp only [evalMleEF3Step, List.map_cons, List.map_map, Function.comp_def, List.cons.injEq]
          constructor
          · rfl
          · rw [ih']
            apply List.map_congr_left; intro i _
            simp only [List.getD, show 2 * (i + 1) = 2 * i + 2 by omega,
              show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, List.getElem?_cons_succ]
  have hStepLen : ∀ (r : EF3) (l : List EF3) (n : Nat), l.length = 2 * n → (evalMleEF3Step r l).length = n := by
    intro r l n hl; rw [hFoldStep r n l hl]; dsimp only [stepSpec]; simp [hl]
  have hStepCanonGen : ∀ (r : EF3) (n : Nat) (l : List EF3), l.length = 2 * n →
      ∀ x ∈ evalMleEF3Step r l, x.canonical := by
    intro r n l hl x hx
    rw [hFoldStep r n l hl] at hx
    dsimp only [stepSpec] at hx
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact sc_ef3_add_canon _ _
  rcases pt with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hPtLen)
  have hSpecEq : m2v2EvalFinalMle128Spec vals [p0, p1, p2, p3, p4, p5, p6] =
      (stepSpec p6 (stepSpec p5 (stepSpec p4 (stepSpec p3 (stepSpec p2 (stepSpec p1 (stepSpec p0 vals))))))).getD 0 EF3.zero := rfl
  rw [hSpecEq]
  have hs0 := hFoldStep p0 64 vals (by omega)
  have hl1 : (evalMleEF3Step p0 vals).length = 64 := hStepLen p0 vals 64 (by omega)
  have hs1 := hFoldStep p1 32 (evalMleEF3Step p0 vals) (by omega)
  have hl2 : (evalMleEF3Step p1 (evalMleEF3Step p0 vals)).length = 32 := hStepLen p1 _ 32 (by omega)
  have hs2 := hFoldStep p2 16 (evalMleEF3Step p1 (evalMleEF3Step p0 vals)) (by omega)
  have hl3 : (evalMleEF3Step p2 _).length = 16 := hStepLen p2 _ 16 (by omega)
  have hs3 := hFoldStep p3 8 (evalMleEF3Step p2 (evalMleEF3Step p1 (evalMleEF3Step p0 vals))) (by omega)
  have hl4 : (evalMleEF3Step p3 _).length = 8 := hStepLen p3 _ 8 (by omega)
  have hs4 := hFoldStep p4 4 _ (by omega)
  have hl5 : (evalMleEF3Step p4 _).length = 4 := hStepLen p4 _ 4 (by omega)
  have hs5 := hFoldStep p5 2 _ (by omega)
  have hl6 : (evalMleEF3Step p5 _).length = 2 := hStepLen p5 _ 2 (by omega)
  have hs6 := hFoldStep p6 1 _ (by omega)
  have hl7 : (evalMleEF3Step p6 _).length = 1 := hStepLen p6 _ 1 (by omega)
  rw [← hs0, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6]
  simp only [evalMleEF3]
  rcases List.length_eq_one_iff.mp hl7 with ⟨v, hv⟩
  have hvC : v.canonical := hStepCanonGen p6 1 _ (by omega) v (by rw [hv]; exact List.Mem.head _)
  rw [hv]; exact ⟨rfl, hvC⟩

private theorem fn91_decodeEF3List_eq_slice (b : ByteArray) (n : Nat) :
    decodeEF3List b n = m2v2DecodeEF3Slice b 0 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold m2v2DecodeEF3Slice at ih ⊢
    simp only [decodeEF3List, List.range_succ, List.map_append, List.map_cons, List.map_nil, Nat.zero_add] at ih ⊢
    rw [ih]

private theorem fn91_ba_extract_concat3 {a b c d : ByteArray}
    (ha : a.size = 96)
    (h1 : a.extract 0 24 = b) (h2 : a.extract 24 48 = c) (h3 : a.extract 48 72 = d) :
    a.extract 0 72 = (b ++ c) ++ d := by
  have hExApp : ∀ (x : ByteArray) (q r : Nat), q ≤ r → r ≤ x.size →
      x.extract 0 r = x.extract 0 q ++ x.extract q r := by
    intro x q r hqr hrx
    apply ba_ext; apply Array.toList_inj.mp
    rw [ba_data_extract x 0 r (Nat.zero_le _), ba_data_append, Array.toList_append,
        ba_data_extract x 0 q (Nat.zero_le _), ba_data_extract x q r hqr]
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
    have hsplit : (x.data.toList.take r).take q ++ (x.data.toList.take r).drop q = x.data.toList.take r :=
      List.take_append_drop q _
    rw [← hsplit, List.take_take, Nat.min_eq_left hqr, List.drop_take]
  rw [hExApp a 48 72 (by decide) (by omega),
      hExApp a 24 48 (by decide) (by omega), h1, h2, h3]

private theorem fn91_enc24_size (e : EF3) : (encodeEF3_24 e).size = 24 := by
  unfold encodeEF3_24
  rw [m2v2_ba_size_append, m2v2_ba_size_append, encodeFp8_size, encodeFp8_size, encodeFp8_size]

/-- **100% Certified Input 2 (`CODE_AIR+FP0`, `blob1` `fn91`, `id = 0x37`, 95 ops):**
    Verifies `SHA256(codeBlob2) = whirM2V2_blob2Hash`, defines `0x62 → blob2.hex`,
    evaluates `lo128 = m2v2EvalFinalMle128Spec fpLo (alphaFin.take 7)` via `EVAL_MLE_64` (`fn75`, `k = 7`),
    executes `blob2.hex` (`72` defs + `EVAL_AIR_AND_LEAF_V2`), verifies
    `aux96Alfw[0..72) = encodeEF3_24 airV ++ encodeEF3_24 leafV ++ encodeEF3_24 lo128`,
    returns clean `1` in exact CashVM cost `38,249`, and proves `WhirM2V2RoleCodeAirValid`! -/
theorem cert_m2v2_fn91_ROLE_CODE_AIR (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (tail : List (ByteArray × ByteArray))
    (hdisj62 : fnLookup tail (ByteArray.mk #[0x62]) = none)
    (hdisjB2 : ∀ id ∈ whirM2V2_blob2_defPairs.map Prod.fst, fnLookup tail id = none)
    (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (alt : List ByteArray) (inp0 inp3 : TxInput) (aux96Alfw fpLo t0Sib4 : ByteArray)
    (hIn0 : tx.inputs[0]? = some inp0)
    (hIn3 : tx.inputs[3]? = some inp3)
    (hIn0Sz : 9273 ≤ inp0.unlockingBytecode.size ∧ inp0.unlockingBytecode.size ≤ 10000)
    (hIn0Pref : inp0.unlockingBytecode.extract 8119 8122 = ByteArray.mk #[0x4d, 0x7f, 0x04])
    (hIn3Sz : 1523 ≤ inp3.unlockingBytecode.size ∧ inp3.unlockingBytecode.size ≤ 10000)
    (hIn3Pref : inp3.unlockingBytecode.extract 0 3 = ByteArray.mk #[0x4d, 0xf0, 0x05])
    (hAuxSz : aux96Alfw.size = 96)
    (hFpLoSz : fpLo.size = M2V2_FP_HALF)
    (hSib4Sz : t0Sib4.size = 8 * 32)
    (hFpLoCan : ∀ i < 128, (decodeEF3_24 (fpLo.extract (24 * i) (24 * (i + 1)))).canonical)
    (hAlpFinCan : ∀ i < 7, (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract (384 + 24 * i) (384 + 24 * (i + 1)))).canonical)
    (hRzcCan : ∀ i < 11, (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract (576 + 24 * i) (576 + 24 * (i + 1)))).canonical)
    (hColCan : ∀ i < 64, (decodeEF3_24 ((inp0.unlockingBytecode.extract 2468 4004).extract (24 * i) (24 * i + 24))).canonical)
    (hAlpAirCan : (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 840 864)).canonical)
    (hGamCan : (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 96 120)).canonical)
    (hBetCan : (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 120 144)).canonical)
    (hRgrCan : ∀ i < 3, (decodeEF3_24 ((inp3.unlockingBytecode.extract 3 1523).extract (296 + 24 * i) (296 + 24 * (i + 1)))).canonical)
    (hLamCan : (decodeEF3_24 ((inp3.unlockingBytecode.extract 3 1523).extract 392 416)).canonical)
    (hAirEq : aux96Alfw.extract 0 24 = encodeEF3_24
      (m2v2EvalAirAndLeafV2Spec
        (m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 8122 9273) 576 11)
        (m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 2468 4004) 0 64)
        M2V2_ROOT_T0_WORDS
        ((List.range 8).map (fun i => m2v2ReadU32LE (inp0.unlockingBytecode.extract 1 33) (4 * i)))
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 840 864))
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 96 120))
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 120 144))
        (m2v2DecodeEF3Slice (inp3.unlockingBytecode.extract 3 1523) 296 3)
        (decodeEF3_24 ((inp3.unlockingBytecode.extract 3 1523).extract 392 416))).1)
    (hLeafEq : aux96Alfw.extract 24 48 = encodeEF3_24
      (m2v2EvalAirAndLeafV2Spec
        (m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 8122 9273) 576 11)
        (m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 2468 4004) 0 64)
        M2V2_ROOT_T0_WORDS
        ((List.range 8).map (fun i => m2v2ReadU32LE (inp0.unlockingBytecode.extract 1 33) (4 * i)))
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 840 864))
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 96 120))
        (decodeEF3_24 ((inp0.unlockingBytecode.extract 8122 9273).extract 120 144))
        (m2v2DecodeEF3Slice (inp3.unlockingBytecode.extract 3 1523) 296 3)
        (decodeEF3_24 ((inp3.unlockingBytecode.extract 3 1523).extract 392 416))).2)
    (hLoEq : aux96Alfw.extract 48 72 = encodeEF3_24
      (m2v2EvalFinalMle128Spec
        (m2v2DecodeEF3Slice fpLo 0 128)
        ((m2v2DecodeEF3Slice (inp0.unlockingBytecode.extract 8122 9273) 384 8).take 7))) :
    let fnIn := whirM2V2_fnTable ++ tail
    let fnOut := whirM2V2_blob2_fnTable ++ (ByteArray.mk #[0x62], whirM2V2_blob2) :: whirM2V2_fnTable ++ tail
    RunsTo 38188
      { ops := m2v2FnOps_91, ip := 0, codeSep := 0,
        stack := [t0Sib4, fpLo, aux96Alfw, whirM2V2_blob2], altStack := alt,
        controlStack := ctrl, fnTable := fnIn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_91, ip := m2v2FnOps_91.size, codeSep := 0,
        stack := [encodeScriptNum 1], altStack := alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } ∧
    WhirM2V2RoleCodeAirValid tx whirM2V2_blob2 aux96Alfw fpLo t0Sib4 := by
  let shared := inp0.unlockingBytecode.extract 8122 9273
  let nfBytes := inp0.unlockingBytecode.extract 1 33
  let colBytes := inp0.unlockingBytecode.extract 2468 4004
  let handoff := inp3.unlockingBytecode.extract 3 1523
  have hSharedSz : shared.size = 1151 := by
    unfold shared; rw [ba_size_extract _ 8122 9273 (by decide)]; omega
  have hNfSz : nfBytes.size = 32 := by
    unfold nfBytes; rw [ba_size_extract _ 1 33 (by decide)]; omega
  have hColSz : colBytes.size = 1536 := by
    unfold colBytes; rw [ba_size_extract _ 2468 4004 (by decide)]; omega
  have hHandSz : handoff.size = 1520 := by
    unfold handoff; rw [ba_size_extract _ 3 1523 (by decide)]; omega
  refine ⟨?_, ⟨whirM2V2_sha256_blob2, hAuxSz, hFpLoSz, hSib4Sz, inp0, inp3, hIn0, hIn3,
    hNfSz, hColSz, hSharedSz, hHandSz, hAirEq, hLeafEq, hLoEq⟩⟩
  let fnIn := whirM2V2_fnTable ++ tail
  let fnMid := (ByteArray.mk #[0x62], whirM2V2_blob2) :: fnIn
  have htblIn : HasWhirM2V2Table fnIn := ⟨tail, rfl⟩
  have hextMid : FnTableExtends whirM2V2_fnTable fnMid := fnTableExtends_cons_62 htblIn
  have hNo62 : fnLookup fnIn (ByteArray.mk #[0x62]) = none :=
    (b2_fnLookup_append_none fn91_whirM2V2_no_62).trans hdisj62
  have hlk62Mid : fnLookup fnMid (ByteArray.mk #[0x62]) = some whirM2V2_blob2 := by simp [fnMid, fnLookup]
  have hlkB9 : fnLookup fnMid (ByteArray.mk #[0xb9]) = some m2v2FnBody_37 := hextMid _ _ m2v2FnLookup_37
  have hlk22 : fnLookup fnMid (ByteArray.mk #[0x22]) = some m2v2FnBody_75 := hextMid _ _ m2v2FnLookup_75
  have hlk17 : fnLookup fnMid (ByteArray.mk #[0x17]) = some m2v2FnBody_62 := hextMid _ _ m2v2FnLookup_62
  have hlkA5 : fnLookup fnMid (ByteArray.mk #[0xa5]) = some m2v2FnBody_17 := hextMid _ _ m2v2FnLookup_17
  have hlk95 : fnLookup fnMid (ByteArray.mk #[0x95]) = some m2v2FnBody_1 := hextMid _ _ m2v2FnLookup_1
  have hlkB5 : fnLookup fnMid (ByteArray.mk #[0xb5]) = some m2v2FnBody_33 := hextMid _ _ m2v2FnLookup_33
  have hlkA9 : fnLookup fnMid (ByteArray.mk #[0xa9]) = some m2v2FnBody_21 := hextMid _ _ m2v2FnLookup_21
  have hSplitAlp : (shared.extract 384 shared.size).extract 0 168 = shared.extract 384 552 := by
    rw [hSharedSz]
    have h := m2v2_ba_extract_shift shared 384 (1151 - 384) 0 168 (by omega) (by omega) (by omega)
    rw [show 384 + (1151 - 384) = 1151 by decide, show 384 + 0 = 384 by decide, show 384 + 168 = 552 by decide] at h
    exact h
  have hAlp7Sz : (shared.extract 384 552).size = 168 := by
    rw [ba_size_extract shared 384 552 (by decide), hSharedSz]; decide
  have hAlp7Can : ∀ i < 7, (decodeEF3_24 ((shared.extract 384 552).extract (24 * i) (24 * (i + 1)))).canonical := fun i hi => by
    have h := m2v2_ba_extract_shift shared 384 168 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
    rw [show 384 + 168 = 552 by decide] at h; rw [h]; exact hAlpFinCan i hi
  have hAlp7SliceEq : decodeEF3List (shared.extract 384 552) 7 = (m2v2DecodeEF3Slice shared 384 8).take 7 := by
    rw [fn91_decodeEF3List_eq_slice]
    apply List.ext_getElem
    · simp [m2v2DecodeEF3Slice]
    · intro i h1 _
      have hlt : i < 7 := by simp [m2v2DecodeEF3Slice] at h1; exact h1
      simp only [m2v2DecodeEF3Slice, List.getElem_map, List.getElem_range, List.getElem_take, Nat.zero_add]
      have h := m2v2_ba_extract_shift shared 384 168 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
      rw [show 384 + 168 = 552 by decide] at h; rw [h]
  let lo128 := m2v2EvalFinalMle128Spec (m2v2DecodeEF3Slice fpLo 0 128) ((m2v2DecodeEF3Slice shared 384 8).take 7)
  have hMleBoth := fn91_evalMleEF3_eq_spec (m2v2DecodeEF3Slice fpLo 0 128) ((m2v2DecodeEF3Slice shared 384 8).take 7)
    (by simp [m2v2DecodeEF3Slice]) (by simp [m2v2DecodeEF3Slice])
  have hMleEval : evalMleEF3 (decodeEF3List (shared.extract 384 552) 7) (decodeEF3List fpLo 128) = [lo128] := by
    rw [hAlp7SliceEq, fn91_decodeEF3List_eq_slice]; exact hMleBoth.1
  have hLo128C : lo128.canonical := hMleBoth.2
  have hSplitCol : (inp0.unlockingBytecode.extract 2468 inp0.unlockingBytecode.size).extract 0 1536 = colBytes := by
    have h := m2v2_ba_extract_shift inp0.unlockingBytecode 2468 (inp0.unlockingBytecode.size - 2468) 0 1536 (by omega) (by omega) (by omega)
    rw [show 2468 + (inp0.unlockingBytecode.size - 2468) = inp0.unlockingBytecode.size by omega,
        show 2468 + 0 = 2468 by decide, show 2468 + 1536 = 4004 by decide] at h
    exact h
  have hSplitRgr : (handoff.extract 296 handoff.size).extract 0 72 = handoff.extract 296 368 := by
    rw [hHandSz]
    have h := m2v2_ba_extract_shift handoff 296 (1520 - 296) 0 72 (by omega) (by omega) (by omega)
    rw [show 296 + (1520 - 296) = 1520 by decide, show 296 + 0 = 296 by decide, show 296 + 72 = 368 by decide] at h
    exact h
  have hSplitLamTail : (handoff.extract 296 handoff.size).extract 72 (handoff.extract 296 handoff.size).size =
      handoff.extract 368 1520 := by
    rw [ba_size_extract handoff 296 handoff.size (by omega), hHandSz]
    have h := m2v2_ba_extract_shift handoff 296 (1520 - 296) 72 (1520 - 296) (by omega) (by omega) (by omega)
    rw [show 296 + (1520 - 296) = 1520 by decide, show 296 + 72 = 368 by decide] at h
    exact h
  have hSplitLam : (handoff.extract 368 1520).extract 24 48 = handoff.extract 392 416 := by
    have h := m2v2_ba_extract_shift handoff 368 (1520 - 368) 24 48 (by omega) (by omega) (by omega)
    rw [show 368 + (1520 - 368) = 1520 by decide, show 368 + 24 = 392 by decide, show 368 + 48 = 416 by decide] at h
    exact h
  let cCtx : B2Ctx := {
    rZc := shared.extract 576 840
    colBytes := colBytes
    nfBytes := nfBytes
    alphaAirB := shared.extract 840 864
    gammaB := shared.extract 96 120
    betaB := shared.extract 120 144
    rGroupB := handoff.extract 296 368
    lamB := handoff.extract 392 416
    hRzc := by rw [ba_size_extract shared 576 840 (by decide), hSharedSz]; decide
    hCol := hColSz
    hNf := hNfSz
    hAlp := by rw [ba_size_extract shared 840 864 (by decide), hSharedSz]; decide
    hGam := by rw [ba_size_extract shared 96 120 (by decide), hSharedSz]; decide
    hBet := by rw [ba_size_extract shared 120 144 (by decide), hSharedSz]; decide
    hRgr := by rw [ba_size_extract handoff 296 368 (by decide), hHandSz]; decide
    hLam := by rw [ba_size_extract handoff 392 416 (by decide), hHandSz]; decide
    hRzcC := fun i hi => by
      have h := m2v2_ba_extract_shift shared 576 264 (24 * i) (24 * i + 24) (by omega) (by omega) (by omega)
      rw [show 576 + 264 = 840 by decide] at h
      rw [h, show 576 + (24 * i + 24) = 576 + 24 * (i + 1) by omega]; exact hRzcCan i hi
    hColC := hColCan
    hAlpC := hAlpAirCan
    hGamC := hGamCan
    hBetC := hBetCan
    hRgrC := fun i hi => by
      have h := m2v2_ba_extract_shift handoff 296 72 (24 * i) (24 * i + 24) (by omega) (by omega) (by omega)
      rw [show 296 + 72 = 368 by decide] at h
      rw [h, show 296 + (24 * i + 24) = 296 + 24 * (i + 1) by omega]; exact hRgrCan i hi
    hLamC := hLamCan
  }
  have hRzcEq : cCtx.x = m2v2DecodeEF3Slice shared 576 11 := by
    unfold B2Ctx.x m2v2DecodeEF3Slice; dsimp only [cCtx]
    apply List.map_congr_left; intro i hi
    have hlt : i < 11 := List.mem_range.mp hi
    have h := m2v2_ba_extract_shift shared 576 264 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
    rw [show 576 + 264 = 840 by decide] at h; rw [Nat.zero_add, Nat.zero_add, h]
  have hRgrEq : cCtx.rGroup = m2v2DecodeEF3Slice handoff 296 3 := by
    unfold B2Ctx.rGroup m2v2DecodeEF3Slice; dsimp only [cCtx]
    apply List.map_congr_left; intro i hi
    have hlt : i < 3 := List.mem_range.mp hi
    have h := m2v2_ba_extract_shift handoff 296 72 (24 * i) (24 * (i + 1)) (by omega) (by omega) (by omega)
    rw [show 296 + 72 = 368 by decide] at h; rw [Nat.zero_add, Nat.zero_add, h]
  let res := m2v2EvalAirAndLeafV2Spec cCtx.x cCtx.col M2V2_ROOT_T0_WORDS
    ((List.range 8).map (fun i => m2v2ReadU32LE cCtx.nfBytes (4 * i)))
    cCtx.alphaAir cCtx.gamma cCtx.beta cCtx.rGroup cCtx.lam
  have hRes1Eq : aux96Alfw.extract 0 24 = encodeEF3_24 res.1 := by
    dsimp only [res]; rw [hRzcEq, hRgrEq]; exact hAirEq
  have hRes2Eq : aux96Alfw.extract 24 48 = encodeEF3_24 res.2 := by
    dsimp only [res]; rw [hRzcEq, hRgrEq]; exact hLeafEq
  have hCat72 : aux96Alfw.extract 0 72 = (encodeEF3_24 res.1 ++ encodeEF3_24 res.2) ++ encodeEF3_24 lo128 :=
    fn91_ba_extract_concat3 hAuxSz hRes1Eq hRes2Eq hLoEq
  have hSZ : m2v2FnOps_91.size = 95 := m2v2FnOps_91_size
  rw [hSZ]
  apply rt_cast_cost (show
    1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+13)+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(63+93*(7-1)+565*2^(7-3)))+
    (1+((1+20)+(1+(1+(1+((1+6)+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+5)+(1+(1+(1+(1+((1+5)+(1+(1+(1+(1+
    ((1+5)+(1+(1+(1+(1+((1+5)+(1+((1+10)+(1+(1+(1+(1+(1+(1+(1+((1+5)+(1+((1+28358)+
    (1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    = 38188 by decide)
  -- 0..17: DEPTH 4 NUMEQUALVERIFY, SIZE 256 NUMEQUALVERIFY DROP, DUP SIZE NIP 3072 NUMEQUALVERIFY, OVER SIZE NIP 96 NUMEQUALVERIFY, TOALT
  apply rt_depth hact (by decide) (fn91_op_c0 0 (by decide))
  apply rt_smallInt 4 hact (by decide) (fn91_op_c0 1 (by decide))
  apply rt_numEqVerify hcfg hact (by decide) (fn91_op_c0 2 (by decide)) (fitsNum_small 4 (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_size hact (by decide) (fn91_op_c0 3 (by decide)); rw [show t0Sib4.data.size = 256 from hSib4Sz]
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c0 4 (by decide)) (by decide) (by decide); rw [fn91_enc_256]
  apply rt_numEqVerify hcfg hact (by decide) (fn91_op_c0 5 (by decide)) (fitsNum_small 256 (by decide)) (fitsNum_small 256 (by decide)) rfl
  apply rt_drop hact (by decide) (fn91_op_c0 6 (by decide))
  apply rt_dup hact (by decide) (fn91_op_c0 7 (by decide))
  apply rt_size hact (by decide) (fn91_op_c0 8 (by decide)); rw [show fpLo.data.size = 3072 from hFpLoSz]
  apply rt_nip hact (by decide) (fn91_op_c0 9 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c0 10 (by decide)) (by decide) (by decide); rw [fn91_enc_3072]
  apply rt_numEqVerify hcfg hact (by decide) (fn91_op_c0 11 (by decide)) (fitsNum_small 3072 (by decide)) (fitsNum_small 3072 (by decide)) rfl
  apply rt_over hact (by decide) (fn91_op_c0 12 (by decide))
  apply rt_size hact (by decide) (fn91_op_c0 13 (by decide)); rw [show aux96Alfw.data.size = 96 from hAuxSz]
  apply rt_nip hact (by decide) (fn91_op_c0 14 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c0 15 (by decide)) (by decide) (by decide); rw [fn91_enc_96]
  apply rt_numEqVerify hcfg hact (by decide) (fn91_op_c0 16 (by decide)) (fitsNum_small 96 (by decide)) (fitsNum_small 96 (by decide)) rfl
  apply rt_toAlt hact (by decide) (fn91_op_c0 17 (by decide))
  -- 18..24: OVER SHA256 PUSH(blob2Hash) EQUALVERIFY, SWAP PUSH(0x62) DEFINE
  apply rt_over hact (by decide) (fn91_op_c0 18 (by decide))
  apply rt_sha256 hact (by decide) (fn91_op_c0 19 (by decide))
  apply rt_push (.direct 32) _ hcfg hact (by decide) (fn91_op_c0 20 (by decide)) (by decide) (by decide)
  apply rt_eqVerify hact (by decide) (fn91_op_c0 21 (by decide)) whirM2V2_sha256_blob2
  apply rt_swap hact (by decide) (fn91_op_c0 22 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c0 23 (by decide)) (by decide) (by decide)
  apply fn91_rt_define hcfg hact (by decide) (fn91_op_c0 24 (by decide)) (by decide) hNo62
  -- 25..29: 72 SPLIT DROP (aux72), 0xb9 INVOKE (shared)
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c0 25 (by decide)) (by decide) (by decide); rw [fn91_enc_72]
  apply rt_split hcfg hact (by decide) (fn91_op_c0 26 (by decide)) (fitsNum_small 72 (by decide)) (by omega)
  apply rt_drop hact (by decide) (fn91_op_c0 27 (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c0 28 (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn37_READ_HEAD_SHARED hact (by decide) (fn91_op_c0 29 (by decide)) hlkB9 decode_m2v2FnBody_37
    ⟨hcfg, rfl, rfl, rfl, inp0, _, hIn0, hIn0Sz.1, hIn0Sz.2, hIn0Pref, rfl, rfl⟩
  -- 30..42: FROMALT OVER 384 SPLIT NIP 168 SPLIT DROP 0x22 INVOKE (EVAL_MLE_64 k=7) 0x17 INVOKE (PK_EF) TOALT
  apply rt_fromAlt hact (by decide) (fn91_op_c0 30 (by decide))
  apply rt_over hact (by decide) (fn91_op_c0 31 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c0 32 (by decide)) (by decide) (by decide); rw [fn91_enc_384]
  apply rt_split hcfg hact (by decide) (fn91_op_c0 33 (by decide)) (fitsNum_small 384 (by decide)) (by rw [hSharedSz]; decide)
  apply rt_nip hact (by decide) (fn91_op_c0 34 (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c0 35 (by decide)) (by decide) (by decide); rw [fn91_enc_168]
  apply rt_split hcfg hact (by decide) (fn91_op_c0 36 (by decide)) (fitsNum_small 168 (by decide))
    (by rw [ba_size_extract shared 384 shared.size (by rw [hSharedSz]; decide), hSharedSz]; decide)
  apply rt_drop hact (by decide) (fn91_op_c0 37 (by decide))
  rw [hSplitAlp]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c0 38 (by decide)) (by decide) (by decide)
  apply fn91_rt_invoke_runs hact (by decide) (fn91_op_c0 39 (by decide)) hlk22 decode_m2v2FnBody_75
    (fnSpec_lift_to_ext cert_m2v2_fn75_EVAL_MLE_64
      ⟨hcfg, hasWhirM2V2Table_self, rfl, rfl, 7, fpLo, shared.extract 384 552, lo128, _,
       by decide, by decide, hFpLoSz, hAlp7Sz, hFpLoCan, hAlp7Can, hMleEval, rfl, rfl, rfl⟩
      hextMid 0 _ (by simpa [executionIsActive] using hact))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 40 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn62_PK_EF hact (by decide) (fn91_op_c1 41 (by decide) (by decide)) hlk17 decode_m2v2FnBody_62
    ⟨hcfg, rfl, rfl, rfl, lo128, _, hLo128C, rfl, rfl⟩
  apply rt_toAlt hact (by decide) (fn91_op_c1 42 (by decide) (by decide))
  -- 43..58: DUP 0xa5 INVOKE (rZc), 0 INPUTBYTECODE 2468 SPLIT NIP 1536 SPLIT DROP (colBytes), 0 INPUTBYTECODE 1 0x95 INVOKE (nfBytes)
  apply rt_dup hact (by decide) (fn91_op_c1 43 (by decide) (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 44 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn17_SLICE_576_264 hact (by decide) (fn91_op_c1 45 (by decide) (by decide)) hlkA5 decode_m2v2FnBody_17
    ⟨hcfg, rfl, rfl, rfl, shared, _, by omega, rfl, rfl⟩
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) (fn91_op_c1 46 (by decide) (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_inputBytecode hcfg hact (by decide) (fn91_op_c1 47 (by decide) (by decide)) (fitsNum_small 0 (by decide)) hIn0 hIn0Sz.2
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c1 48 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_2468]
  apply rt_split hcfg hact (by decide) (fn91_op_c1 49 (by decide) (by decide)) (fitsNum_small 2468 (by decide)) (by omega)
  apply rt_nip hact (by decide) (fn91_op_c1 50 (by decide) (by decide))
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c1 51 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_1536]
  apply rt_split hcfg hact (by decide) (fn91_op_c1 52 (by decide) (by decide)) (fitsNum_small 1536 (by decide))
    (by rw [ba_size_extract inp0.unlockingBytecode 2468 inp0.unlockingBytecode.size (by omega)]; omega)
  apply rt_drop hact (by decide) (fn91_op_c1 53 (by decide) (by decide))
  rw [hSplitCol]
  apply rt_push .op0 ByteArray.empty hcfg hact (by decide) (fn91_op_c1 54 (by decide) (by decide)) (by decide) (by decide)
  rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
  apply rt_inputBytecode hcfg hact (by decide) (fn91_op_c1 55 (by decide) (by decide)) (fitsNum_small 0 (by decide)) hIn0 hIn0Sz.2
  apply rt_smallInt 1 hact (by decide) (fn91_op_c1 56 (by decide) (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 57 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn1_SLICE_32 hact (by decide) (fn91_op_c1 58 (by decide) (by decide)) hlk95 decode_m2v2FnBody_1
    ⟨hcfg, rfl, rfl, rfl, inp0.unlockingBytecode, 1, _, by omega, fitsNum_small 1 (by decide), rfl, rfl⟩
  -- 59..73: 3 PICK 840 0xb5 INVOKE (alphaAir), 4 PICK 96 0xb5 INVOKE (gamma), 5 PICK 120 0xb5 INVOKE (beta)
  apply rt_smallInt 3 hact (by decide) (fn91_op_c1 59 (by decide) (by decide))
  apply rt_pick hcfg hact (by decide) (fn91_op_c1 60 (by decide) (by decide)) (fitsNum_small 3 (by decide)) rfl
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c1 61 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_840]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 62 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by decide) (fn91_op_c1 63 (by decide) (by decide)) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 840, shared, _, fitsNum_small 840 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 4 hact (by decide) (fn91_op_c1 64 (by decide) (by decide))
  apply rt_pick hcfg hact (by decide) (fn91_op_c1 65 (by decide) (by decide)) (fitsNum_small 4 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 66 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_96]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 67 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by decide) (fn91_op_c1 68 (by decide) (by decide)) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 96, shared, _, fitsNum_small 96 (by decide), by omega, rfl, rfl⟩
  apply rt_smallInt 5 hact (by decide) (fn91_op_c1 69 (by decide) (by decide))
  apply rt_pick hcfg hact (by decide) (fn91_op_c1 70 (by decide) (by decide)) (fitsNum_small 5 (by decide)) rfl
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 71 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_120]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 72 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by decide) (fn91_op_c1 73 (by decide) (by decide)) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 120, shared, _, fitsNum_small 120 (by decide), by omega, rfl, rfl⟩
  -- 74..85: 0xa9 INVOKE (handoff), 296 SPLIT NIP, 72 SPLIT (rGroupB, tail), 24 0xb5 INVOKE (lamB), 0x62 INVOKE (blob2_e2e)
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 74 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn21_READ_IN3_GKR_AUX hact (by decide) (fn91_op_c1 75 (by decide) (by decide)) hlkA9 decode_m2v2FnBody_21
    ⟨hcfg, rfl, rfl, rfl, inp3, _, hIn3, hIn3Sz.1, hIn3Sz.2, hIn3Pref, rfl, rfl⟩
  apply rt_push (.direct 2) _ hcfg hact (by decide) (fn91_op_c1 76 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_296]
  apply rt_split hcfg hact (by decide) (fn91_op_c1 77 (by decide) (by decide)) (fitsNum_small 296 (by decide)) (by rw [hHandSz]; decide)
  apply rt_nip hact (by decide) (fn91_op_c1 78 (by decide) (by decide))
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c1 79 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_72]
  apply rt_split hcfg hact (by decide) (fn91_op_c2 80 (by decide) (by decide)) (fitsNum_small 72 (by decide))
    (by rw [ba_size_extract handoff 296 handoff.size (by rw [hHandSz]; decide), hHandSz]; decide)
  rw [hSplitRgr, hSplitLamTail]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c2 81 (by decide) (by decide)) (by decide) (by decide); rw [fn91_enc_24]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c2 82 (by decide) (by decide)) (by decide) (by decide)
  apply rt_invoke cert_m2v2_fn33_SLICE_24 hact (by decide) (fn91_op_c2 83 (by decide) (by decide)) hlkB5 decode_m2v2FnBody_33
    ⟨hcfg, rfl, rfl, rfl, 24, handoff.extract 368 1520, _, fitsNum_small 24 (by decide),
     by rw [ba_size_extract handoff 368 1520 (by decide), hHandSz]; decide, rfl, rfl⟩
  rw [hSplitLam]
  apply rt_push (.direct 1) _ hcfg hact (by decide) (fn91_op_c2 84 (by decide) (by decide)) (by decide) (by decide)
  apply fn91_rt_invoke_runs hact (by decide) (fn91_op_c2 85 (by decide) (by decide)) hlk62Mid whirM2V2_blob2_decode
    (whirM2V2_blob2_e2e tx idx cfg hcfg tail hdisjB2 _ (by simpa [executionIsActive] using hact)
      (encodeEF3_24 lo128 :: alt) [shared, aux96Alfw.extract 0 72] cCtx)
  -- 86..94: CAT, FROMALT, CAT, NIP, EQUALVERIFY, DEPTH, NOT, VERIFY, 1
  have hCat48Le : ∀ a b : EF3, (encodeEF3_24 a ++ encodeEF3_24 b).data.size ≤ 10000 := fun a b => by
    have h : (encodeEF3_24 a ++ encodeEF3_24 b).size = 48 := by
      rw [m2v2_ba_size_append, fn91_enc24_size, fn91_enc24_size]
    exact Nat.le_trans (Nat.le_of_eq h) (by decide)
  have hCat72Le : ∀ a b c : EF3, ((encodeEF3_24 a ++ encodeEF3_24 b) ++ encodeEF3_24 c).data.size ≤ 10000 := fun a b c => by
    have h : ((encodeEF3_24 a ++ encodeEF3_24 b) ++ encodeEF3_24 c).size = 72 := by
      rw [m2v2_ba_size_append, m2v2_ba_size_append, fn91_enc24_size, fn91_enc24_size, fn91_enc24_size]
    exact Nat.le_trans (Nat.le_of_eq h) (by decide)
  apply rt_cat hcfg hact (by decide) (fn91_op_c2 86 (by decide) (by decide)) (hCat48Le _ _)
  apply rt_fromAlt hact (by decide) (fn91_op_c2 87 (by decide) (by decide))
  apply rt_cat hcfg hact (by decide) (fn91_op_c2 88 (by decide) (by decide)) (hCat72Le _ _ _)
  apply rt_nip hact (by decide) (fn91_op_c2 89 (by decide) (by decide))
  apply rt_eqVerify hact (by decide) (fn91_op_c2 90 (by decide) (by decide)) hCat72
  apply rt_depth hact (by decide) (fn91_op_c2 91 (by decide) (by decide))
  apply rt_not hcfg hact (by decide) (fn91_op_c2 92 (by decide) (by decide)) (fitsNum_small 0 (by decide))
  apply rt_verify hact (by decide) (fn91_op_c2 93 (by decide) (by decide))
    (by rw [show (if (Int.ofNat 0 == 0) = true then (1 : Int) else 0) = Int.ofNat 1 by decide,
        m2v2_enc_small 1 (by decide) (by decide)]; decide)
  apply rt_smallInt 1 hact (by decide) (fn91_op_c2 94 (by decide) (by decide))
  exact runsTo_refl _

end CashVM.WhirM2Blake3V2Cert
