import CashVM.HoareStep
import CashVM.WhirD13V2Spec

/-!
# CashVM.WhirD13V2CertEqMle

Direct zero-`sorry` Lean 4 bytecode certification (Part 6) of:
- `51`  (`EXPAND_EQ`, 88 B, 77 ops) — multilinear equality tensor `eq(r, ·)` expansion in 17B Kronecker form
- Generalized `MUL_COL17_CANON` (`cert_v2_fn100_MUL_COL17_CANON_packed`) for unreduced 17B-slot Kronecker integers

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**.
-/

namespace CashVM.WhirD13V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Bytes
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes
open CashVM.WhirD13V2Spec

/-! ## Section 0: Packed 17B-Slot Kronecker Limb Bounds & Generalized `MUL_COL17_CANON` -/

def PNat : Nat := 18446744069414584321

def PackedBound (M : Nat) (v : Int) : Prop :=
  ∃ x0 x1 x2 : Nat,
    x0 < M ∧ x1 < M ∧ x2 < M ∧
    v = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))

theorem ofNat_toNat_eq {x : Int} (hx : 0 ≤ x) : Int.ofNat x.toNat = x := by
  simpa only [Int.ofNat_eq_natCast] using Int.toNat_of_nonneg hx

theorem fpCanon_toNat_lt {x : Int} (hx : FpCanon x) : x.toNat < PNat := by
  have h := ofNat_toNat_eq hx.1
  exact Int.ofNat_lt.mp (by change Int.ofNat x.toNat < P; rw [h]; exact hx.2)

theorem pack17_packedBound (a : EF3) (ha : a.canonical) : PackedBound PNat (pack17 a) := by
  refine ⟨a.c0.toNat, a.c1.toNat, a.c2.toNat, fpCanon_toNat_lt ha.1, fpCanon_toNat_lt ha.2.1, fpCanon_toNat_lt ha.2.2, ?_⟩
  unfold pack17
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  rw [← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1, hB1, hB2]
  change Int.ofNat (a.c0.toNat + a.c1.toNat * 256 ^ 17 + a.c2.toNat * (256 ^ 17 * 256 ^ 17)) =
         Int.ofNat (a.c0.toNat + 256 ^ 17 * (a.c1.toNat + 256 ^ 17 * a.c2.toNat))
  congr 1
  have c1 : a.c1.toNat * 256 ^ 17 = 256 ^ 17 * a.c1.toNat := Nat.mul_comm _ _
  have c2 : a.c2.toNat * (256 ^ 17 * 256 ^ 17) = 256 ^ 17 * (256 ^ 17 * a.c2.toNat) := by
    rw [Nat.mul_comm, Nat.mul_assoc]
  rw [Nat.mul_add, c1, c2]; omega

theorem packedBound_mono {M1 M2 : Nat} {v : Int} (hle : M1 ≤ M2) (h : PackedBound M1 v) :
    PackedBound M2 v := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, hv⟩
  exact ⟨x0, x1, x2, by omega, by omega, by omega, hv⟩

theorem packedBound_nonneg {M : Nat} {v : Int} (h : PackedBound M v) : 0 ≤ v := by
  rcases h with ⟨_, _, _, _, _, _, rfl⟩; exact Int.natCast_nonneg _

theorem packedBound_lt_256_51 {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    v < Int.ofNat (256 ^ 51) := by
  rcases h with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  apply Int.ofNat_lt.mpr
  have hlt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  have h1' : x1 + 256 ^ 17 * x2 < 256 ^ 34 := by
    have : 256 ^ 17 * x2 ≤ 256 ^ 17 * (256 ^ 17 - 1) := Nat.mul_le_mul_left _ (by omega)
    have hp : 256 ^ 17 + 256 ^ 17 * (256 ^ 17 - 1) = 256 ^ 34 := by decide
    omega
  have h2' : 256 ^ 17 * (x1 + 256 ^ 17 * x2) ≤ 256 ^ 17 * (256 ^ 34 - 1) := Nat.mul_le_mul_left _ (by omega)
  have hp2 : 256 ^ 17 + 256 ^ 17 * (256 ^ 34 - 1) = 256 ^ 51 := by decide
  omega

theorem packedBound_fitsNum {M : Nat} {v : Int} (hM : M ≤ 128 * 256 ^ 16) (h : PackedBound M v) :
    FitsNum v :=
  fitsNum_of_nonneg_lt (packedBound_nonneg h) (packedBound_lt_256_51 hM h) (by decide)

theorem unpack17_of_packed {x0 x1 x2 : Nat}
    (hx0 : x0 < 256 ^ 17) (hx1 : x1 < 256 ^ 17) (_hx2 : x2 < 256 ^ 17) :
    unpack17 (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) =
      ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
  unfold unpack17
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  simp only [hB1, hB2]
  have he0 : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) % Int.ofNat (256 ^ 17) = Int.ofNat x0 := by
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) % 256 ^ 17) = Int.ofNat x0
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
  have hd1 : Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) / Int.ofNat (256 ^ 17) =
      Int.ofNat (x1 + 256 ^ 17 * x2) := by
    change Int.ofNat ((x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) / 256 ^ 17) = Int.ofNat (x1 + 256 ^ 17 * x2)
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx0, Nat.zero_add]
  have he1 : Int.ofNat (x1 + 256 ^ 17 * x2) % Int.ofNat (256 ^ 17) = Int.ofNat x1 := by
    change Int.ofNat ((x1 + 256 ^ 17 * x2) % 256 ^ 17) = Int.ofNat x1
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
  have hd2 : Int.ofNat (x1 + 256 ^ 17 * x2) / Int.ofNat (256 ^ 17) = Int.ofNat x2 := by
    change Int.ofNat ((x1 + 256 ^ 17 * x2) / 256 ^ 17) = Int.ofNat x2
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx1, Nat.zero_add]
  rw [he0, hd1, he1, hd2]

private theorem pack17_sub_add_P_packed {M : Nat} {w : Int} {p : EF3}
    (hw : PackedBound M w) (hp : p.canonical) :
    PackedBound (M + PNat) (w - pack17 p + P_PACKED) := by
  rcases hw with ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hp0 := fpCanon_toNat_lt hp.1
  have hp1 := fpCanon_toNat_lt hp.2.1
  have hp2 := fpCanon_toNat_lt hp.2.2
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

private theorem one_sub_pack17_bound (r : EF3) (hr : r.canonical) :
    PackedBound (2 * PNat) (P_PACKED + 1 - pack17 r) := by
  have h1 : P_PACKED + 1 - pack17 r = pack17 EF3.one - pack17 r + P_PACKED := by
    unfold pack17 EF3.one; simp; omega
  rw [h1]
  have h := pack17_sub_add_P_packed (pack17_packedBound EF3.one (by unfold EF3.one EF3.canonical FpCanon P; decide)) hr
  exact packedBound_mono (by omega) h

private theorem hnat_colsk (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
    y2 * (u1 + u2 * B + a0 * (B * B)) + y1 * (u2 + a0 * B + a1 * (B * B)) + y0 * (a0 + a1 * B + a2 * (B * B)) =
    (y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0)) := by
  have h1 : ∀ a b c : Nat, a * (b * c) = c * (a * b) := fun a b c => by rw [← Nat.mul_assoc, Nat.mul_comm]
  have h2 : ∀ a b c : Nat, a * (b * (c * c)) = c * (c * (a * b)) := fun a b c => by
    rw [← Nat.mul_assoc, Nat.mul_comm _ (c * c), Nat.mul_assoc]
  simp only [Nat.mul_add]
  rw [h1 y2 u2 B, h2 y2 a0 B, h1 y1 a0 B, h2 y1 a1 B, h1 y0 a1 B, h2 y0 a2 B]
  generalize y0 * a0 = A0; generalize y1 * u2 = A1; generalize y2 * u1 = A2
  generalize B * (y0 * a1) = B0; generalize B * (y1 * a0) = B1; generalize B * (y2 * u2) = B2
  generalize B * (B * (y0 * a2)) = C0; generalize B * (B * (y1 * a1)) = C1; generalize B * (B * (y2 * a0)) = C2
  omega

private theorem hcast_colsk (B a0 a1 a2 u1 u2 y0 y1 y2 : Nat) :
    Int.ofNat y2 * (Int.ofNat u1 + Int.ofNat u2 * Int.ofNat B + Int.ofNat a0 * Int.ofNat (B * B)) +
    Int.ofNat y1 * (Int.ofNat u2 + Int.ofNat a0 * Int.ofNat B + Int.ofNat a1 * Int.ofNat (B * B)) +
    Int.ofNat y0 * (Int.ofNat a0 + Int.ofNat a1 * Int.ofNat B + Int.ofNat a2 * Int.ofNat (B * B)) =
    Int.ofNat ((y0 * a0 + y1 * u2 + y2 * u1) + B * ((y0 * a1 + y1 * a0 + y2 * u2) + B * (y0 * a2 + y1 * a1 + y2 * a0))) := by
  rw [← hnat_colsk B a0 a1 a2 u1 u2 y0 y1 y2]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]

/-- **Generalized `MUL_COL17_CANON` (`fn 100`):** works on ANY `PackedBound (42 * PNat) w`
    (not just canonical `< P`), producing `pack17 (EF3.mul a (unpack17 w))`! -/
theorem cert_v2_fn100_MUL_COL17_CANON_packed :
    FnSpec fnOps_75 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ cost = 44 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (a : EF3) (w : Int) (rest : List ByteArray),
        a.canonical ∧ PackedBound (42 * PNat) w ∧
        sin = encodeScriptNum w ::
              encodeScriptNum (colsk a).2.2 :: encodeScriptNum (colsk a).2.1 :: encodeScriptNum (colsk a).1 :: rest ∧
        sout = encodeScriptNum (pack17 (EF3.mul a (unpack17 w))) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut ⟨hcfg, hcost, halt, hfn, a, w, rest, ha, hw, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  rcases hw with ⟨x0, x1, x2, hx0, hx1, hx2, rfl⟩
  let R0 := (colsk a).1; let R1 := (colsk a).2.1; let R2 := (colsk a).2.2
  have h42lt : 42 * PNat < 128 * 256 ^ 16 := by decide
  have hx0' : x0 < 128 * 256 ^ 16 := by omega
  have hx1' : x1 < 128 * 256 ^ 16 := by omega
  have hx2' : x2 < 128 * 256 ^ 16 := by omega
  have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
  rw [unpack17_of_packed (by omega : x0 < 256 ^ 17) (by omega : x1 < 256 ^ 17) (by omega : x2 < 256 ^ 17)]
  let w1n := ((7 * a.c1) % P).toNat
  let w2n := ((7 * a.c2) % P).toNat
  have hw1 : FpCanon ((7 * a.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * a.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hRbd : ∀ u0 u1 u2 : Int, FpCanon u0 → FpCanon u1 → FpCanon u2 →
      0 ≤ pack17 ⟨u0, u1, u2⟩ ∧ pack17 ⟨u0, u1, u2⟩ < B136 * B272 := fun u0 u1 u2 hu0 hu1 hu2 => by
    unfold pack17; dsimp only
    have hb136 : (0 : Int) < B136 := by decide
    have hb272 : (0 : Int) < B272 := by decide
    have hp : P < B136 := by decide
    have m1 : u1 * B136 ≤ (B136 - 1) * B136 := Int.mul_le_mul_of_nonneg_right (by have := hu1.2; omega) (by omega)
    have m2 : u2 * B272 ≤ (B136 - 1) * B272 := Int.mul_le_mul_of_nonneg_right (by have := hu2.2; omega) (by omega)
    have heq : (B136 - 1) * B136 + (B136 - 1) * B272 + B136 = B136 * B272 := by
      have : B272 = B136 * B136 := by decide
      rw [this]; simp only [Int.sub_mul, Int.one_mul]; omega
    exact ⟨Int.add_nonneg (Int.add_nonneg hu0.1 (Int.mul_nonneg hu1.1 (by omega))) (Int.mul_nonneg hu2.1 (by omega)),
           by have := hu0.2; omega⟩
  have hR0b := hRbd a.c0 a.c1 a.c2 ha.1 ha.2.1 ha.2.2
  have hR1b := hRbd _ a.c0 a.c1 hw2 ha.1 ha.2.1
  have hR2b := hRbd _ _ a.c0 hw1 hw2 ha.1
  have hR0f : FitsNum R0 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR0b.1 hR0b.2 (by decide)
  have hR1f : FitsNum R1 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR1b.1 hR1b.2 (by decide)
  have hR2f : FitsNum R2 := fitsNum_of_nonneg_lt (bound := B136 * B272) hR2b.1 hR2b.2 (by decide)
  have hprodBd : ∀ (c : Nat) (r : Int), c < 42 * PNat → (0 ≤ r ∧ r < B136 * B272) →
      0 ≤ Int.ofNat c * r ∧ Int.ofNat c * r < (42 * P) * (B136 * B272) := fun c r hc hr =>
    ⟨Int.mul_nonneg (Int.natCast_nonneg c) hr.1, by
      have hcI : Int.ofNat c ≤ 42 * P := by change (c : Int) ≤ 42 * (PNat : Int); omega
      have h1 : Int.ofNat c * r ≤ (42 * P) * r := Int.mul_le_mul_of_nonneg_right hcI hr.1
      have h2 : (42 * P) * r < (42 * P) * (B136 * B272) := Int.mul_lt_mul_of_pos_left hr.2 (by decide)
      omega⟩
  have hp2 := hprodBd x2 R2 hx2 hR2b
  have hp1 := hprodBd x1 R1 hx1 hR1b
  have hp0 := hprodBd x0 R0 hx0 hR0b
  have hfp2 : FitsNum (Int.ofNat x2 * R2) := fitsNum_of_nonneg_lt (bound := (42 * P) * (B136 * B272)) hp2.1 hp2.2 (by decide)
  have hfp1 : FitsNum (Int.ofNat x1 * R1) := fitsNum_of_nonneg_lt (bound := (42 * P) * (B136 * B272)) hp1.1 hp1.2 (by decide)
  have hfp0 : FitsNum (Int.ofNat x0 * R0) := fitsNum_of_nonneg_lt (bound := (42 * P) * (B136 * B272)) hp0.1 hp0.2 (by decide)
  have hfs21 : FitsNum (Int.ofNat x2 * R2 + Int.ofNat x1 * R1) :=
    fitsNum_of_nonneg_lt (bound := 2 * ((42 * P) * (B136 * B272))) (Int.add_nonneg hp2.1 hp1.1) (by omega) (by decide)
  have hfs210 : FitsNum (Int.ofNat x2 * R2 + Int.ofNat x1 * R1 + Int.ofNat x0 * R0) :=
    fitsNum_of_nonneg_lt (bound := 3 * ((42 * P) * (B136 * B272))) (Int.add_nonneg (Int.add_nonneg hp2.1 hp1.1) hp0.1) (by omega) (by decide)
  let t0 := x0 * a.c0.toNat + x1 * w2n + x2 * w1n
  let t1 := x0 * a.c1.toNat + x1 * a.c0.toNat + x2 * w2n
  let t2 := x0 * a.c2.toNat + x1 * a.c1.toNat + x2 * a.c0.toNat
  have hml : ∀ u v : Nat, u < 42 * PNat → v < PNat → u * v < 42 * PNat * PNat := fun u v hu hv => by
    have h1 : u * v ≤ (42 * PNat - 1) * v := Nat.mul_le_mul_right v (by omega)
    have h2 : (42 * PNat - 1) * v ≤ (42 * PNat - 1) * (PNat - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (42 * PNat - 1) * (PNat - 1) < 42 * PNat * PNat := by decide
    omega
  have h3pp : 3 * (42 * PNat * PNat) < 128 * 256 ^ 16 := by decide
  have ht0 : t0 < 128 * 256 ^ 16 := by
    have h1 := hml _ _ hx0 (fpCanon_toNat_lt ha.1); have h2 := hml _ _ hx1 (fpCanon_toNat_lt hw2); have h3 := hml _ _ hx2 (fpCanon_toNat_lt hw1)
    dsimp only [t0, w1n, w2n]; omega
  have ht1 : t1 < 128 * 256 ^ 16 := by
    have h1 := hml _ _ hx0 (fpCanon_toNat_lt ha.2.1); have h2 := hml _ _ hx1 (fpCanon_toNat_lt ha.1); have h3 := hml _ _ hx2 (fpCanon_toNat_lt hw2)
    dsimp only [t1, w2n]; omega
  have ht2 : t2 < 128 * 256 ^ 16 := by
    have h1 := hml _ _ hx0 (fpCanon_toNat_lt ha.2.2); have h2 := hml _ _ hx1 (fpCanon_toNat_lt ha.2.1); have h3 := hml _ _ hx2 (fpCanon_toNat_lt ha.1)
    dsimp only [t2]; omega
  have hlinEq : Int.ofNat x2 * R2 + Int.ofNat x1 * R1 + Int.ofNat x0 * R0 =
      Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2)) := by
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    dsimp only [R0, R1, R2, colsk, pack17, t0, t1, t2, w1n, w2n]
    simp only [hB1, hB2]
    generalize (256 ^ 17 : Nat) = B
    have h := hcast_colsk B a.c0.toNat a.c1.toNat a.c2.toNat
      ((7 * a.c1) % P).toNat ((7 * a.c2) % P).toNat x0 x1 x2
    conv at h => lhs; rw [ofNat_toNat_eq hw1.1, ofNat_toNat_eq hw2.1,
      ofNat_toNat_eq ha.1.1, ofNat_toNat_eq ha.2.1.1, ofNat_toNat_eq ha.2.2.1]
    exact h
  have hmod7 : ∀ (u v : Int), (u * ((7 * v) % P)) % P = (7 * (v * (u % P))) % P := fun u v => by
    rw [Int.mul_emod u, Int.emod_emod, ← Int.mul_emod]
    conv => rhs; rw [Int.mul_emod 7, Int.mul_emod v, Int.emod_emod, ← Int.mul_emod v, ← Int.mul_emod 7]
    congr 1; rw [Int.mul_comm u, Int.mul_assoc]
  have hmod0 : Int.ofNat t0 % P = (EF3.mul a ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩).c0 := by
    unfold EF3.mul; dsimp only [t0, w1n, w2n]
    have heq : Int.ofNat (x0 * a.c0.toNat + x1 * ((7 * a.c2) % P).toNat + x2 * ((7 * a.c1) % P).toNat) =
        Int.ofNat x0 * a.c0 + Int.ofNat x1 * ((7 * a.c2) % P) + Int.ofNat x2 * ((7 * a.c1) % P) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      rw [Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1]
    rw [heq]
    have hA : (Int.ofNat x0 * a.c0) % P = (a.c0 * (Int.ofNat x0 % P)) % P := by
      rw [Int.mul_emod, Int.mul_emod a.c0, Int.emod_emod, Int.mul_comm]
    rw [Int.add_emod, Int.add_emod (Int.ofNat x0 * a.c0), hA, hmod7, hmod7]
    conv => rhs; rw [Int.mul_add, Int.add_emod, Int.add_emod (7 * _)]
    have h3 : ∀ u v w : Int, ((u + v) % P + w) % P = (u + (w + v) % P) % P := fun u v w => by
      rw [Int.add_emod (_ % P), Int.emod_emod, ← Int.add_emod, Int.add_emod u, Int.emod_emod, ← Int.add_emod]
      congr 1; omega
    exact h3 _ _ _
  have hmod1 : Int.ofNat t1 % P = (EF3.mul a ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩).c1 := by
    unfold EF3.mul; dsimp only [t1, w2n]
    have heq : Int.ofNat (x0 * a.c1.toNat + x1 * a.c0.toNat + x2 * ((7 * a.c2) % P).toNat) =
        Int.ofNat x0 * a.c1 + Int.ofNat x1 * a.c0 + Int.ofNat x2 * ((7 * a.c2) % P) := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      rw [Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg hw2.1]
    rw [heq, Int.add_emod, Int.add_emod (Int.ofNat x0 * a.c1)]
    conv => rhs; rw [Int.add_emod, Int.add_emod (a.c0 * _)]
    have hA : (Int.ofNat x0 * a.c1) % P = (a.c1 * (Int.ofNat x0 % P)) % P := by
      rw [Int.mul_emod, Int.mul_emod a.c1, Int.emod_emod, Int.mul_comm]
    have hB : (Int.ofNat x1 * a.c0) % P = (a.c0 * (Int.ofNat x1 % P)) % P := by
      rw [Int.mul_emod, Int.mul_emod a.c0, Int.emod_emod, Int.mul_comm]
    rw [hA, hB, hmod7, Int.add_comm ((a.c1 * (Int.ofNat x0 % P)) % P)]
  have hmod2 : Int.ofNat t2 % P = (EF3.mul a ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩).c2 := by
    unfold EF3.mul; dsimp only [t2]
    have heq : Int.ofNat (x0 * a.c2.toNat + x1 * a.c1.toNat + x2 * a.c0.toNat) =
        Int.ofNat x0 * a.c2 + Int.ofNat x1 * a.c1 + Int.ofNat x2 * a.c0 := by
      simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
      rw [Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg ha.2.2.1]
    rw [heq, Int.add_emod, Int.add_emod (Int.ofNat x0 * a.c2)]
    conv => rhs; rw [Int.add_emod, Int.add_emod (a.c0 * _)]
    have hA : (Int.ofNat x0 * a.c2) % P = (a.c2 * (Int.ofNat x0 % P)) % P := by
      rw [Int.mul_emod, Int.mul_emod a.c2, Int.emod_emod, Int.mul_comm]
    have hB : (Int.ofNat x1 * a.c1) % P = (a.c1 * (Int.ofNat x1 % P)) % P := by
      rw [Int.mul_emod, Int.mul_emod a.c1, Int.emod_emod, Int.mul_comm]
    have hC : (Int.ofNat x2 * a.c0) % P = (a.c0 * (Int.ofNat x2 % P)) % P := by
      rw [Int.mul_emod, Int.mul_emod a.c0, Int.emod_emod, Int.mul_comm]
    rw [hA, hB, hC, Int.add_emod (_ % P), Int.emod_emod, ← Int.add_emod]
    conv => rhs; rw [Int.add_emod (_ % P), Int.emod_emod, ← Int.add_emod]
    congr 1; omega
  let s0b := ByteArray.mk (encodeNatFixed 17 x0).toArray
  let s1b := ByteArray.mk (encodeNatFixed 17 x1).toArray
  let s2b := ByteArray.mk (encodeNatFixed 17 x2).toArray
  have hd0 : decodeScriptNum s0b = Int.ofNat x0 := slot17_decode x0 hx0'
  have hd1 : decodeScriptNum s1b = Int.ofNat x1 := slot17_decode x1 hx1'
  have hd2 : decodeScriptNum s2b = Int.ofNat x2 := slot17_decode x2 hx2'
  have hfx0 : FitsNum (Int.ofNat x0) := fitsNum_of_natAbs_lt _ 17 (by decide) (by change x0 < 256 ^ 17; omega)
  have hfx1 : FitsNum (Int.ofNat x1) := fitsNum_of_natAbs_lt _ 17 (by decide) (by change x1 < 256 ^ 17; omega)
  have hfx2 : FitsNum (Int.ofNat x2) := fitsNum_of_natAbs_lt _ 17 (by decide) (by change x2 < 256 ^ 17; omega)
  have hf3 := fitsNum_small 3 (by decide)
  let st0 : VmState := {
    ops := fnOps_75, ip := 0, codeSep := cs,
    stack := encodeScriptNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) ::
             encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
    altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
  have hPre := run_split51_prefix fnOps_75 0 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    st0 x0 x1 x2 (encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest)
    hx0' hx1' hx2' rfl hcfg hact rfl rfl rfl
  have hMid : RunsTo 15
      { ops := fnOps_75, ip := 6, codeSep := cs,
        stack := s2b :: s1b :: s0b :: encodeScriptNum R2 :: encodeScriptNum R1 :: encodeScriptNum R0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := fnOps_75, ip := 21, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2))) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [← hlinEq]
    have hs0le : s0b.size ≤ 10000 := by have := slot17_size x0; change s0b.size = 17 at this; omega
    have hs1le : s1b.size ≤ 10000 := by have := slot17_size x1; change s1b.size = 17 at this; omega
    have hs2le : s2b.size ≤ 10000 := by have := slot17_size x2; change s2b.size = 17 at this; omega
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))))))) (by decide)
    apply rt_bin2num hcfg hact (by decide) rfl hs2le (by rw [hd2]; exact hfx2); rw [hd2]
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl hf3 rfl
    apply rt_mul hcfg hact (by decide) rfl hfx2 hR2f hfp2
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl hs1le (by rw [hd1]; exact hfx1); rw [hd1]
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl hf3 rfl
    apply rt_mul hcfg hact (by decide) rfl hfx1 hR1f hfp1
    apply rt_add hcfg hact (by decide) rfl hfp2 hfp1 hfs21
    apply rt_swap hact (by decide) rfl
    apply rt_bin2num hcfg hact (by decide) rfl hs0le (by rw [hd0]; exact hfx0); rw [hd0]
    apply rt_rot hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hfx0 hR0f hfp0
    apply rt_add hcfg hact (by decide) rfl hfs21 hfp0 hfs210
    exact runsTo_refl _
  have hCan := run_canon17_block fnOps_75 21 (by decide)
    (fun k hk => by
      have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
                k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    { st0 with ip := 21, stack := encodeScriptNum (Int.ofNat (t0 + 256 ^ 17 * (t1 + 256 ^ 17 * t2))) :: rest }
    t0 t1 t2 rest ht0 ht1 ht2 rfl hcfg hact rfl rfl rfl
  have hefEq : (⟨Int.ofNat t0 % P, Int.ofNat t1 % P, Int.ofNat t2 % P⟩ : EF3) =
               EF3.mul a ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ := by
    cases h : EF3.mul a ⟨Int.ofNat x0 % P, Int.ofNat x1 % P, Int.ofNat x2 % P⟩ with
    | mk e0 e1 e2 => rw [h] at hmod0 hmod1 hmod2; dsimp only at hmod0 hmod1 hmod2; rw [hmod0, hmod1, hmod2]
  rw [hefEq] at hCan
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hPre hMid) hCan)

/-! ## Section 1: `v2FnBody_51` (`EXPAND_EQ`, 88 B, 77 ops) -/

def v2FnOps_51 : Array Opcode :=
  #[
    .opSmallInt 1, .opOver, .opSize, .opNip, .push (.direct 1) (ByteArray.mk #[0x18]), .opDiv,
    .opLShiftNum, .opToAltStack, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opToAltStack, .op1Negate,
    .opSwap, .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x3f]),
    .opInvoke, .push (.direct 1) (ByteArray.mk #[0x2f]), .opInvoke, .opAdd, .opDup, .push (.direct 1) (ByteArray.mk #[0x11]),
    .opInvoke, .op1Add, .opSwap, .opSub, .opSwap, .opBegin,
    .opFromAltStack, .push (.direct 1) (ByteArray.mk #[0x2c]), .opInvoke, .opToAltStack, .op1Negate, .opToAltStack,
    .opSmallInt 8, .opSplit, .opSmallInt 8, .opSplit, .push (.direct 1) (ByteArray.mk #[0x3f]), .opInvoke,
    .push (.direct 1) (ByteArray.mk #[0x17]), .opInvoke, .opBegin, .opSmallInt 3, .opRoll, .opSmallInt 3,
    .opPick, .opSmallInt 3, .opPick, .opSmallInt 3, .opPick, .opSmallInt 3,
    .opPick, .push (.direct 1) (ByteArray.mk #[0x64]), .opInvoke, .opDup, .opToAltStack, .opSub,
    .push (.direct 1) (ByteArray.mk #[0x11]), .opInvoke, .opAdd, .opToAltStack, .opSmallInt 3, .opPick,
    .push .op0 ByteArray.empty, .opLessThan, .opUntil, .push (.direct 1) (ByteArray.mk #[0x4a]), .opInvoke, .opUntil,
    .opFromAltStack, .opDrop, .opFromAltStack, .opRoll, .opDrop
  ]

theorem decode_v2FnBody_51 : decodeBytecode v2FnBody_51 = some v2FnOps_51 :=
  decode_of_list_eq v2FnBody_51 v2FnOps_51 (by decide) (CashVM.WhirD13Cert.array_all_of_list_all (by decide))
theorem v2FnLookup_51 : fnLookup whirD13v2_fnTable (ByteArray.mk #[0x33]) = some v2FnBody_51 := rfl

private theorem encodeScriptNum_neg1 : encodeScriptNum (-1) = ByteArray.mk #[0x81] := by
  have h1 : encodeNatLE 1 = [0x01] := by
    rw [encodeNatLE.eq_def]; simp; rw [encodeNatLE.eq_def]; simp
  change ByteArray.mk (attachSign true (encodeNatLE 1)).toArray = ByteArray.mk #[0x81]
  rw [h1]; rfl

private theorem expandEqStep_props (r : EF3) (M : Nat) (ws acc : List Int)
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
    have hpC : (EF3.mul r (unpack17 w)).canonical := EF3.mul_canonical _ _
    have hprodB : PackedBound (M + PNat) (pack17 (EF3.mul r (unpack17 w))) :=
      packedBound_mono (by omega) (pack17_packedBound _ hpC)
    have hcompB : PackedBound (M + PNat) (w - pack17 (EF3.mul r (unpack17 w)) + P_PACKED) :=
      pack17_sub_add_P_packed hw hpC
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

private theorem expandEqRounds_len (rs : List EF3) (ws : List Int) :
    (expandEqRounds rs ws).length = ws.length * 2 ^ rs.length := by
  induction rs generalizing ws with
  | nil => simp [expandEqRounds]
  | cons r tail ih =>
    simp only [expandEqRounds, List.length_cons, Nat.pow_succ]
    rw [ih]
    have hstepLen : ∀ l a, (expandEqStep r l a).length = 2 * l.length + a.length := by
      intro l; induction l with
      | nil => intro a; simp [expandEqStep]
      | cons _ _ ihl => intro a; simp [expandEqStep, ihl]; omega
    rw [hstepLen ws []]; simp only [List.length_nil, Nat.add_zero]
    rw [Nat.mul_comm 2 ws.length, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ tail.length)]

private theorem removeAt_append_exact (xs : List ByteArray) (item : ByteArray) (rest : List ByteArray) :
    removeAt xs.length (xs ++ item :: rest) = some (item, xs ++ rest) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.length_cons, List.cons_append, removeAt]
    rw [ih]

private theorem decodeEF3List_len (bs : ByteArray) (k : Nat) : (decodeEF3List bs k).length = k := by
  induction k with
  | zero => rfl
  | succ m ih => simp [decodeEF3List, ih]

private theorem decodeEF3List_extract_prefix (bs : ByteArray) (n k : Nat)
    (hkn : k ≤ n) (_hsz : 24 * n ≤ bs.size) :
    decodeEF3List (bs.extract 0 (24 * n)) k = decodeEF3List bs k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [decodeEF3List]
    rw [ih (by omega)]
    have h1 : (bs.extract 0 (24 * n)).extract (24 * m) (24 * (m + 1)) = bs.extract (24 * m) (24 * (m + 1)) := by
      have h := ba_extract_extract bs 0 (24 * n) (24 * m) 24 (by omega) (by omega)
      have ha1 : 24 * m + 24 = 24 * (m + 1) := by omega
      have ha2 : 0 + 24 * m = 24 * m := by omega
      rw [ha1, ha2] at h; exact h
    rw [h1]

private theorem fn51_unp24 (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs ip : Nat) (b : ByteArray)
    (rStk rAlt : List ByteArray) (ct : List ControlEntry)
    (hct : executionIsActive ct = true) (hbSz : b.size = 24)
    (hip : ip + 6 ≤ v2FnOps_51.size)
    (h0 : v2FnOps_51[ip]'(by omega) = .opSmallInt 8)
    (h1 : v2FnOps_51[ip + 1]'(by omega) = .opSplit)
    (h2 : v2FnOps_51[ip + 2]'(by omega) = .opSmallInt 8)
    (h3 : v2FnOps_51[ip + 3]'(by omega) = .opSplit)
    (h4 : v2FnOps_51[ip + 4]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x3f]))
    (h5 : v2FnOps_51[ip + 5]'(by omega) = .opInvoke) :
    RunsTo 25
      { ops := v2FnOps_51, ip := ip, codeSep := cs, stack := b :: rStk, altStack := rAlt,
        controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_51, ip := ip + 6, codeSep := cs,
        stack := encodeScriptNum (decodeEF3_24 b).c2 :: encodeScriptNum (decodeEF3_24 b).c1 ::
                 encodeScriptNum (decodeEF3_24 b).c0 :: rStk,
        altStack := rAlt, controlStack := ct, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk63 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x3f]) = some v2FnBody_63 from rfl)
  have hf8 := fitsNum_small 8 (by decide)
  let b0 := b.extract 0 8; let b12 := b.extract 8 24
  let b1 := b12.extract 0 8; let b2 := b12.extract 8 16
  have hb0Sz : b0.size = 8 := by rw [ba_size_extract b 0 8 (by omega), hbSz]; decide
  have hb12Sz : b12.size = 16 := by rw [ba_size_extract b 8 24 (by omega), hbSz]; decide
  have hb1Sz : b1.size = 8 := by rw [ba_size_extract b12 0 8 (by omega), hb12Sz]; decide
  have hb2Sz : b2.size = 8 := by rw [ba_size_extract b12 8 16 (by omega), hb12Sz]; decide
  have hb1Eq : b1 = b.extract 8 16 := ba_extract_extract b 8 24 0 8 (by decide) (by omega)
  have hb2Eq : b2 = b.extract 16 24 := ba_extract_extract b 8 24 8 8 (by decide) (by omega)
  apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 19 + 0)))))) (by decide)
  apply rt_smallInt 8 hct (by omega) h0
  apply rt_split hcfg hct (by omega) h1 hf8 (by omega)
  rw [hbSz]
  apply rt_smallInt 8 hct (by omega) h2
  apply rt_split hcfg hct (by omega) h3 hf8 (by change 8 ≤ b12.size; omega)
  rw [show (b.extract 8 24).size = 16 from hb12Sz]
  apply rt_push (.direct 1) (ByteArray.mk #[0x3f]) hcfg hct (by omega) h4 (by decide) (by decide)
  apply rt_invoke cert_v2_fn63_UNP_3X_U64_ALT hct (by omega) h5 hlk63 decode_v2FnBody_63
    ⟨hcfg, htbl, rfl, rfl, rfl, b2, b1, b0, rStk, by omega, by omega, by omega, rfl, rfl⟩
  unfold decodeEF3_24; dsimp only
  have hz : ByteArray.mk #[0x00] = zeroByte := rfl
  rw [hb1Eq, hb2Eq, hz, decodeScriptNum_append_zero, decodeScriptNum_append_zero, decodeScriptNum_append_zero]
  exact runsTo_refl _

private theorem fn51_inner (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest : List ByteArray)
    (r : EF3) (M : Nat) (ws altAcc : List Int) (rAlt : List ByteArray)
    (hrC : r.canonical) (hM : M ≤ 42 * PNat) (hwsLen : 1 ≤ ws.length)
    (hws : ∀ w ∈ ws, PackedBound M w) :
    RunsTo (69 * ws.length)
      { ops := v2FnOps_51, ip := 45, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
        altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 44 false :: .loop 29 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_51, ip := 69, codeSep := cs,
        stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                 ByteArray.mk #[0x81] :: rest,
        altStack := (expandEqStep r ws altAcc).reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
        controlStack := .loop 29 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk17 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  have hlk100 := v2FnLookup_of_hasTable htbl v2FnLookup_100
  have hact1 : executionIsActive (.loop 29 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hact2 : executionIsActive (.loop 44 false :: .loop 29 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hf3 := fitsNum_small 3 (by decide)
  induction ws generalizing altAcc with
  | nil => simp at hwsLen
  | cons w tail ih =>
    have hwB : PackedBound M w := hws w (List.Mem.head _)
    have hw42 : PackedBound (42 * PNat) w := packedBound_mono hM hwB
    let prod := pack17 (EF3.mul r (unpack17 w))
    let comp := w - prod + P_PACKED
    have hprodC : (EF3.mul r (unpack17 w)).canonical := EF3.mul_canonical _ _
    have hprodB : PackedBound PNat prod := pack17_packedBound _ hprodC
    have hcompB : PackedBound (M + PNat) comp := pack17_sub_add_P_packed hwB hprodC
    have hfw : FitsNum w := packedBound_fitsNum (by decide) hw42
    have hfp : FitsNum prod := packedBound_fitsNum (by decide) hprodB
    have hfsub : FitsNum (w - prod) := by
      have h1 := packedBound_nonneg hwB; have h2 := packedBound_nonneg hprodB
      have hlt1 := packedBound_lt_256_51 (by decide) hw42
      have hlt2 := packedBound_lt_256_51 (by decide) hprodB
      have hnatAbs : (w - prod).natAbs < 256 ^ 51 := by
        have : (Int.ofNat (256 ^ 51) : Int) = (256 ^ 51 : Nat) := rfl
        omega
      exact fitsNum_of_natAbs_lt _ 51 (by decide) hnatAbs
    have hfPP : FitsNum P_PACKED := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
    have hfcomp : FitsNum comp := packedBound_fitsNum (by decide) (packedBound_mono (by omega : M + PNat ≤ 43 * PNat) hcompB)
    have hStep : RunsTo 68
        { ops := v2FnOps_51, ip := 45, codeSep := cs,
          stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   encodeScriptNum w :: (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 44 false :: .loop 29 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_51, ip := 68, codeSep := cs,
          stack := encodeBool (decide ((match tail with | [] => (-1 : Int) | w' :: _ => w') < (0 : Int))) ::
                   encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                   (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := (comp :: prod :: altAcc).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
          controlStack := .loop 44 false :: .loop 29 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      let nextTop : Int := match tail with | [] => -1 | w' :: _ => w'
      have htopEq : (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest)[0]? = some (encodeScriptNum nextTop) := by
        cases tail with
        | nil => simp [nextTop, encodeScriptNum_neg1]
        | cons w' _ => simp [nextTop]
      have hfNext : FitsNum nextTop := by
        cases tail with
        | nil => dsimp [nextTop]; exact fitsNum_of_natAbs_lt _ 4 (by decide) (by decide)
        | cons w' _ =>
          dsimp [nextTop]
          exact packedBound_fitsNum (by decide) (packedBound_mono hM (hws w' (List.Mem.tail _ (List.Mem.head _))))
      have hA : RunsTo 56
          { ops := v2FnOps_51, ip := 45, codeSep := cs,
            stack := encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                     encodeScriptNum w :: (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
            controlStack := .loop 44 false :: .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_51, ip := 57, codeSep := cs,
            stack := encodeScriptNum prod :: encodeScriptNum w ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                     (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
            controlStack := .loop 44 false :: .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 44 + 0)))))))))))) (by decide)
        apply rt_smallInt 3 hact2 (by decide) rfl; apply rt_roll hcfg hact2 (by decide) rfl hf3 rfl
        apply rt_smallInt 3 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
        apply rt_smallInt 3 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
        apply rt_smallInt 3 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
        apply rt_smallInt 3 hact2 (by decide) rfl; apply rt_pick hcfg hact2 (by decide) rfl hf3 rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x64]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn100_MUL_COL17_CANON_packed hact2 (by decide) rfl hlk100 decode_v2FnBody_100
          ⟨hcfg, rfl, rfl, rfl, r, w, _, hrC, hw42, rfl, rfl⟩
        exact runsTo_refl _
      have hB : RunsTo 12
          { ops := v2FnOps_51, ip := 57, codeSep := cs,
            stack := encodeScriptNum prod :: encodeScriptNum w ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                     (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := altAcc.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
            controlStack := .loop 44 false :: .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_51, ip := 68, codeSep := cs,
            stack := encodeBool (decide (nextTop < 0)) ::
                     encodeScriptNum (colsk r).2.2 :: encodeScriptNum (colsk r).2.1 :: encodeScriptNum (colsk r).1 ::
                     (tail.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := (comp :: prod :: altAcc).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rAlt,
            controlStack := .loop 44 false :: .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))))) (by decide)
        apply rt_dup hact2 (by decide) rfl
        apply rt_toAlt hact2 (by decide) rfl
        apply rt_sub hcfg hact2 (by decide) rfl hfw hfp hfsub
        apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact2 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn17_P_PK hact2 (by decide) rfl hlk17 decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
        apply rt_add hcfg hact2 (by decide) rfl hfsub hfPP hfcomp
        apply rt_toAlt hact2 (by decide) rfl
        apply rt_smallInt 3 hact2 (by decide) rfl
        apply rt_pick hcfg hact2 (by decide) rfl hf3 (by simpa using htopEq)
        apply rt_push .op0 ByteArray.empty hcfg hact2 (by decide) rfl (by decide) (by decide)
        rw [show ByteArray.empty = encodeScriptNum 0 from rfl]
        apply rt_lt hcfg hact2 (by decide) rfl hfNext (fitsNum_small 0 (by decide))
        exact runsTo_refl _
      exact rt_cast_cost (by decide) (runsTo_trans hA hB)
    cases tail with
    | nil =>
      have hlt : decide ((-1 : Int) < 0) = true := by decide
      dsimp only at hStep; rw [hlt] at hStep
      simp only [expandEqStep, List.reverse_reverse, List.map_nil, List.nil_append]
      refine rt_cast_cost (c1 := 68 + 1) (by simp) (runsTo_trans hStep ?_)
      exact runsTo_until_exit _ 44 (.loop 29 false :: ctrl) (encodeBool true) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)
    | cons w2 tail2 =>
      have hw2nn : 0 ≤ w2 := packedBound_nonneg (hws w2 (List.Mem.tail _ (List.Mem.head _)))
      have hlt : decide (w2 < 0) = false := decide_eq_false (by omega)
      dsimp only at hStep; rw [hlt] at hStep
      have hrec := ih (comp :: prod :: altAcc) (by simp) (fun u hu => hws u (List.Mem.tail _ hu))
      simp only [expandEqStep]
      refine rt_cast_cost (c1 := 68 + 1 + 69 * (w2 :: tail2).length) (by simp; omega) (runsTo_trans (runsTo_trans hStep ?_) hrec)
      exact runsTo_until_continue _ 44 (.loop 29 false :: ctrl) (encodeBool false) _ rfl hact1 (by dsimp; decide) rfl rfl rfl (by decide)

set_option maxRecDepth 2000 in
private theorem fn51_outer (tx : Tx) (idx : Nat) (cfg : VmConfig) (fnOut : List (ByteArray × ByteArray))
    (hcfg : OkCfg cfg) (htbl : HasWhirD13V2Table fnOut) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (k : Nat) (hk16 : k ≤ 16)
    (rest altOut : List ByteArray) (j : Nat) (remBuf : ByteArray) (ws : List Int) (M : Nat)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hremSz : remBuf.size = 24 * j)
    (hremC : ∀ i < j, (decodeEF3_24 (remBuf.extract (24 * i) (24 * (i + 1)))).canonical)
    (hwsLen : 1 ≤ ws.length) (hwsB : ∀ w ∈ ws, PackedBound M w) (hM : M + (j - 1) * PNat ≤ 42 * PNat) :
    RunsTo (121 * j + 79 * (ws.length * (2 ^ j - 1)))
      { ops := v2FnOps_51, ip := 30, codeSep := cs,
        stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := .loop 29 false :: ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_51, ip := 72, codeSep := cs,
        stack := (expandEqRounds (decodeEF3List remBuf j).reverse ws).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl,
        fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk44 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2c]) = some v2FnBody_44 from rfl)
  have hlk23 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x17]) = some v2FnBody_23 from rfl)
  have hlk74 := v2FnLookup_of_hasTable htbl v2FnLookup_74
  have hact1 : executionIsActive (.loop 29 false :: ctrl) = true := by simp [executionIsActive, hact]
  induction j generalizing remBuf ws M with
  | zero => omega
  | succ m ih =>
    let rRem := remBuf.extract 0 (24 * m)
    let rCur := remBuf.extract (24 * m) (24 * (m + 1))
    let rEF := decodeEF3_24 rCur
    have hrRemSz : rRem.size = 24 * m := by rw [ba_size_extract remBuf 0 (24 * m) (by omega), hremSz]; omega
    have hrCurSz : rCur.size = 24 := by rw [ba_size_extract remBuf (24 * m) (24 * (m + 1)) (by omega), hremSz]; omega
    have hrEFC : rEF.canonical := hremC m (by omega)
    have hO1 : RunsTo 104
        { ops := v2FnOps_51, ip := 30, codeSep := cs,
          stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
          altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 29 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_51, ip := 45, codeSep := cs,
          stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                   (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 44 false :: .loop 29 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have ha : RunsTo 11
          { ops := v2FnOps_51, ip := 30, codeSep := cs,
            stack := ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
            altStack := remBuf :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
            controlStack := .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_51, ip := 36, codeSep := cs,
            stack := rCur :: (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
            controlStack := .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + 5 + (1 + (1 + (1 + 0)))))) (by decide)
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x2c]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn44_POP_TAIL_24 hact1 (by decide) rfl hlk44 decode_v2FnBody_44
          ⟨hcfg, rfl, rfl, rfl, remBuf, _, by omega, by omega, rfl, rfl⟩
        rw [show remBuf.size - 24 = 24 * m by omega, hremSz]
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_op1Negate hact1 (by decide) rfl
        apply rt_toAlt hact1 (by decide) rfl
        exact runsTo_refl _
      have hb := fn51_unp24 tx idx cfg fnOut hcfg htbl cs 36 rCur
        (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest)
        (ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut)
        (.loop 29 false :: ctrl) hact1 hrCurSz (by decide) rfl rfl rfl rfl rfl rfl
      have hc : RunsTo 68
          { ops := v2FnOps_51, ip := 42, codeSep := cs,
            stack := encodeScriptNum rEF.c2 :: encodeScriptNum rEF.c1 :: encodeScriptNum rEF.c0 ::
                     (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
            controlStack := .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := v2FnOps_51, ip := 45, codeSep := cs,
            stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                     (ws.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
            altStack := ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
            controlStack := .loop 44 false :: .loop 29 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + 65 + 1)) (by decide)
        apply rt_push (.direct 1) (ByteArray.mk #[0x17]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_v2_fn23_COLSK hact1 (by decide) rfl hlk23 decode_v2FnBody_23
          ⟨hcfg, htbl, rfl, rfl, rfl, rEF, _, hrEFC, rfl, rfl⟩
        exact runsTo_begin _ rfl hact1 (by dsimp; decide) rfl
      exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans ha hb) hc)
    let ws' := expandEqStep rEF ws []
    have ⟨hws'Len, hws'B⟩ := expandEqStep_props rEF M ws [] hwsB (by intro _ h; cases h)
    have hws'LenEq : ws'.length = 2 * ws.length := by simpa using hws'Len
    have hO2 := fn51_inner tx idx cfg fnOut hcfg htbl cs ctrl hact rest rEF M ws []
      (rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut) hrEFC (by omega) hwsLen hwsB
    have hO3 : RunsTo (11 + 5 * (ws'.length + 1))
        { ops := v2FnOps_51, ip := 69, codeSep := cs,
          stack := encodeScriptNum (colsk rEF).2.2 :: encodeScriptNum (colsk rEF).2.1 :: encodeScriptNum (colsk rEF).1 ::
                   ByteArray.mk #[0x81] :: rest,
          altStack := ws'.reverse.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 29 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_51, ip := 71, codeSep := cs,
          stack := encodeBool (rRem.size == 0) :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest),
          altStack := rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 29 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (9 + 5 * (ws'.reverse.length + 1)) + 0)) (by simp; omega)
      apply rt_push (.direct 1) (ByteArray.mk #[0x4a]) hcfg hact1 (by decide) rfl (by decide) (by decide)
      apply rt_invoke (sout := encodeBool (rRem.size == 0) :: (ws'.map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest))
        (altOut := rRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut)
        cert_v2_fn74_ALT_DRAIN_SENTINEL hact1 (by decide) rfl hlk74 decode_v2FnBody_74
        ⟨hcfg, rfl, encodeScriptNum (colsk rEF).2.2, encodeScriptNum (colsk rEF).2.1, encodeScriptNum (colsk rEF).1,
         rRem, ws'.reverse, -1, ByteArray.mk #[0x81] :: rest, encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
         fun u hu => ⟨packedBound_nonneg (hws'B u (List.mem_reverse.mp hu)),
           packedBound_fitsNum (by decide)
             (packedBound_mono (by omega : M + PNat ≤ 43 * PNat) (hws'B u (List.mem_reverse.mp hu)))⟩,
         by decide, fitsNum_of_natAbs_lt _ 4 (by decide) (by decide), by omega, rfl, rfl,
         by rw [encodeScriptNum_neg1], by simp, rfl⟩
      exact runsTo_refl _
    have hlistEq : (decodeEF3List remBuf (m + 1)).reverse = rEF :: (decodeEF3List rRem m).reverse := by
      simp only [decodeEF3List, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      congr 1
      dsimp [rRem]
      rw [decodeEF3List_extract_prefix remBuf m m (Nat.le_refl _) (by omega)]
    rw [hlistEq]; simp only [expandEqRounds]
    cases m with
    | zero =>
      have hrEmpty : rRem = ByteArray.empty := by
        apply ba_ext; apply Array.ext
        · change rRem.size = 0; rw [hrRemSz]
        · intro i hi; change i < rRem.size at hi; omega
      have hbeq : (rRem.size == 0) = true := by rw [hrRemSz]; rfl
      have htot := runsTo_trans (runsTo_trans hO1 hO2) hO3
      rw [hbeq, hrEmpty] at htot
      refine rt_cast_cost (c1 := 104 + 69 * ws.length + (11 + 5 * (ws'.length + 1)) + 1) (by rw [hws'LenEq]; simp; omega) (runsTo_trans htot ?_)
      exact runsTo_until_exit _ 29 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
    | succ m' =>
      have hbeq : (rRem.size == 0) = false := by rw [hrRemSz]; simp [BEq.beq]
      rw [hbeq] at hO3
      have hrRemC : ∀ i < m' + 1, (decodeEF3_24 (rRem.extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have hex : rRem.extract (24 * i) (24 * (i + 1)) = remBuf.extract (24 * i) (24 * (i + 1)) := by
          have h := ba_extract_extract remBuf 0 (24 * (m' + 1)) (24 * i) 24 (by omega) (by omega)
          have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
          have ha2 : 0 + 24 * i = 24 * i := by omega
          rw [ha1, ha2] at h; exact h
        rw [hex]; exact hremC i (by omega)
      have hM' : M + PNat + (m' + 1 - 1) * PNat ≤ 42 * PNat := by
        have hstep : (m' + 1 + 1 - 1) * PNat = PNat + (m' + 1 - 1) * PNat := by
          rw [show m' + 1 + 1 - 1 = 1 + (m' + 1 - 1) by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hrec := ih rRem ws' (M + PNat) (by omega) (by omega) hrRemSz hrRemC (by omega) hws'B hM'
      have htot := runsTo_trans (runsTo_trans hO1 hO2) hO3
      have hpow : ws.length * (2 ^ (m' + 1 + 1) - 1) = ws.length + ws'.length * (2 ^ (m' + 1) - 1) := by
        rw [hws'LenEq, Nat.pow_succ]
        have hge : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow _ _ (by decide)
        have h1 : 2 ^ (m' + 1) * 2 - 1 = 1 + 2 * (2 ^ (m' + 1) - 1) := by omega
        rw [h1, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 ws.length, Nat.mul_assoc]
      refine rt_cast_cost (c1 := 104 + 69 * ws.length + (11 + 5 * (ws'.length + 1)) + 1 + (121 * (m' + 1) + 79 * (ws'.length * (2 ^ (m' + 1) - 1))))
        (by generalize ws'.length * (2 ^ (m' + 1) - 1) = X at hpow ⊢; rw [hpow, hws'LenEq]; omega) (runsTo_trans (runsTo_trans htot ?_) hrec)
      exact runsTo_until_continue _ 29 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)

private theorem mem_pair_packedBound {M : Nat} {a b : Int}
    (ha : PackedBound M a) (hb : PackedBound M b) : ∀ u ∈ [a, b], PackedBound M u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ha
  · exact hb

set_option maxRecDepth 2000 in
/-- **Certified `v2FnBody_51` (`EXPAND_EQ`, 88 B, 77 ops):** expands `k` canonical `EF3`
    challenges (`2 ≤ k ≤ 16`, `24 * k` bytes) into the `2^k`-element equality tensor
    `expandEqSpec (decodeEF3List rBuf k)` in 17B-slot Kronecker form! -/
theorem cert_v2_fn51_EXPAND_EQ :
    FnSpec v2FnOps_51 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirD13V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (k : Nat) (rBuf : ByteArray) (rest : List ByteArray),
        2 ≤ k ∧ k ≤ 16 ∧ rBuf.size = 24 * k ∧
        (∀ i < k, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 69 + 121 * (k - 1) + 79 * (2 ^ k - 2) ∧
        sin = rBuf :: rest ∧
        sout = (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, k, rBuf, rest, hk2, hk16, hrSz, hrCanon, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk44 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2c]) = some v2FnBody_44 from rfl)
  have hlk47 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x2f]) = some v2FnBody_47 from rfl)
  have hlk17 := v2FnLookup_of_hasTable htbl (show fnLookup whirD13v2_fnTable (ByteArray.mk #[0x11]) = some v2FnBody_17 from rfl)
  have hf24 := fitsNum_small 24 (by decide)
  -- Prefix (0..30) + fn51_outer (k-1) + Suffix (72..77)
  let rInitRem := rBuf.extract 0 (24 * (k - 1))
  let rLast := rBuf.extract (24 * (k - 1)) (24 * k)
  let rLastEF := decodeEF3_24 rLast
  let v1 := pack17 rLastEF
  let v0 := P_PACKED + 1 - v1
  have hrInitSz : rInitRem.size = 24 * (k - 1) := by rw [ba_size_extract rBuf 0 (24 * (k - 1)) (by omega), hrSz]; omega
  have hrLastSz : rLast.size = 24 := by rw [ba_size_extract rBuf (24 * (k - 1)) (24 * k) (by omega), hrSz]; omega
  have hrLastC : rLastEF.canonical := by
    have h := hrCanon (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h; exact h
  have hv1B : PackedBound (2 * PNat) v1 := packedBound_mono (by omega) (pack17_packedBound rLastEF hrLastC)
  have hv0B : PackedBound (2 * PNat) v0 := one_sub_pack17_bound rLastEF hrLastC
  have hf2k : FitsNum (Int.ofNat (2 ^ k)) := fitsNum_small (2 ^ k) (by have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk16; omega)
  have hPre : RunsTo 64
      { ops := v2FnOps_51, ip := 0, codeSep := cs, stack := rBuf :: rest, altStack := altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_51, ip := 30, codeSep := cs,
        stack := [v1, v0].map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := .loop 29 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have hP1 : RunsTo 18
        { ops := v2FnOps_51, ip := 0, codeSep := cs, stack := rBuf :: rest, altStack := altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_51, ip := 13, codeSep := cs, stack := rLast :: ByteArray.mk #[0x81] :: rest,
          altStack := rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 5 + (1 + (1 + (1 + 0))))))))))))) (by decide)
      apply rt_smallInt 1 hact (by decide) rfl
      apply rt_over hact (by decide) rfl
      apply rt_size hact (by decide) rfl
      apply rt_nip hact (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide)
      rw [← encodeScriptNum_24]
      have hdiv : Int.tdiv (Int.ofNat rBuf.size) (Int.ofNat 24) = Int.ofNat k := by
        change Int.ofNat (rBuf.size / 24) = Int.ofNat k; rw [hrSz, Nat.mul_div_cancel_left _ (by decide)]
      apply rt_div hcfg hact (by decide) rfl (fitsNum_small rBuf.size (by omega)) hf24 (by decide) (by rw [hdiv]; exact fitsNum_small k (by omega))
      rw [hdiv]
      have h1mul : Int.ofNat 1 * Int.ofNat (2 ^ k) = Int.ofNat (2 ^ k) := Int.one_mul _
      apply rt_lshift hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (fitsNum_small k (by omega)) (by omega)
        (by rw [h1mul]; exact hf2k)
      rw [h1mul]
      apply rt_toAlt hact (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x2c]) hcfg hact (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_v2_fn44_POP_TAIL_24 hact (by decide) rfl hlk44 decode_v2FnBody_44
        ⟨hcfg, rfl, rfl, rfl, rBuf, rest, by omega, by omega, rfl, rfl⟩
      rw [show rBuf.size - 24 = 24 * (k - 1) by omega, hrSz]
      apply rt_toAlt hact (by decide) rfl
      apply rt_op1Negate hact (by decide) rfl
      apply rt_swap hact (by decide) rfl
      exact runsTo_refl _
    have hP2 := fn51_unp24 tx idx cfg fnOut hcfg htbl cs 13 rLast (ByteArray.mk #[0x81] :: rest)
      (rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut) ctrl hact hrLastSz (by decide) rfl rfl rfl rfl rfl rfl
    have hP3 : RunsTo 21
        { ops := v2FnOps_51, ip := 19, codeSep := cs,
          stack := encodeScriptNum rLastEF.c2 :: encodeScriptNum rLastEF.c1 :: encodeScriptNum rLastEF.c0 :: ByteArray.mk #[0x81] :: rest,
          altStack := rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := v2FnOps_51, ip := 30, codeSep := cs,
          stack := encodeScriptNum v1 :: encodeScriptNum v0 :: ByteArray.mk #[0x81] :: rest,
          altStack := rInitRem :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
          controlStack := .loop 29 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      have hf0 : FitsNum rLastEF.c0 := fitsNum_of_nonneg_lt (bound := P) hrLastC.1.1 hrLastC.1.2 (by decide)
      have hf1 : FitsNum rLastEF.c1 := fitsNum_of_nonneg_lt (bound := P) hrLastC.2.1.1 hrLastC.2.1.2 (by decide)
      have hf2 : FitsNum rLastEF.c2 := fitsNum_of_nonneg_lt (bound := P) hrLastC.2.2.1 hrLastC.2.2.2 (by decide)
      have hf2b : FitsNum (rLastEF.c2 * B136) :=
        fitsNum_of_nonneg_lt (bound := P * B136) (Int.mul_nonneg hrLastC.2.2.1 (by decide)) (Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide)) (by decide)
      have hf12 : FitsNum (rLastEF.c1 + rLastEF.c2 * B136) :=
        fitsNum_of_nonneg_lt (bound := P + P * B136) (Int.add_nonneg hrLastC.2.1.1 (Int.mul_nonneg hrLastC.2.2.1 (by decide)))
          (by have := Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide : (0 : Int) < B136); have := hrLastC.2.1.2; omega) (by decide)
      have hfhor : FitsNum ((rLastEF.c1 + rLastEF.c2 * B136) * B136) :=
        fitsNum_of_nonneg_lt (bound := (P + P * B136) * B136)
          (Int.mul_nonneg (Int.add_nonneg hrLastC.2.1.1 (Int.mul_nonneg hrLastC.2.2.1 (by decide))) (by decide))
          (Int.mul_lt_mul_of_pos_right (by have := Int.mul_lt_mul_of_pos_right hrLastC.2.2.2 (by decide : (0 : Int) < B136); have := hrLastC.2.1.2; omega) (by decide)) (by decide)
      have hv1Eq : rLastEF.c0 + (rLastEF.c1 + rLastEF.c2 * B136) * B136 = v1 := by
        dsimp [v1, pack17]; have hB2 : B136 * B136 = B272 := by decide
        rw [Int.add_mul, Int.mul_assoc, hB2]; omega
      have hfv1 : FitsNum v1 := packedBound_fitsNum (by decide) hv1B
      have hfv0 : FitsNum v0 := packedBound_fitsNum (by decide) hv0B
      have hfPP : FitsNum P_PACKED := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
      have hfPP1 : FitsNum (P_PACKED + 1) := fitsNum_of_natAbs_lt _ 51 (by decide) (by decide)
      apply rt_cast_cost (c1 := 1 + (1 + 9 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + 1)))))))))) (by decide)
      apply rt_push (.direct 1) (ByteArray.mk #[0x2f]) hcfg hact (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_v2_fn47_PACK17_HORNER_PART hact (by decide) rfl hlk47 decode_v2FnBody_47
        ⟨hcfg, htbl, rfl, rfl, rfl, rLastEF.c1, rLastEF.c2, _, hf1, hf2, hf2b, hf12, hfhor, rfl, rfl⟩
      apply rt_add hcfg hact (by decide) rfl hf0 hfhor (by rw [hv1Eq]; exact hfv1)
      rw [hv1Eq]
      apply rt_dup hact (by decide) rfl
      apply rt_push (.direct 1) (ByteArray.mk #[0x11]) hcfg hact (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_v2_fn17_P_PK hact (by decide) rfl hlk17 decode_v2FnBody_17 ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_1add hcfg hact (by decide) rfl hfPP hfPP1
      apply rt_swap hact (by decide) rfl
      apply rt_sub hcfg hact (by decide) rfl hfPP1 hfv1 hfv0
      apply rt_swap hact (by decide) rfl
      exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
    exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hP1 hP2) hP3)
  have hrInitC : ∀ i < k - 1, (decodeEF3_24 (rInitRem.extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have hex : rInitRem.extract (24 * i) (24 * (i + 1)) = rBuf.extract (24 * i) (24 * (i + 1)) := by
      have h := ba_extract_extract rBuf 0 (24 * (k - 1)) (24 * i) 24 (by omega) (by omega)
      have ha1 : 24 * i + 24 = 24 * (i + 1) := by omega
      have ha2 : 0 + 24 * i = 24 * i := by omega
      rw [ha1, ha2] at h; exact h
    rw [hex]; exact hrCanon i (by omega)
  have hMain := fn51_outer tx idx cfg fnOut hcfg htbl cs ctrl hact k hk16 rest altOut
    (k - 1) rInitRem [v1, v0] (2 * PNat) (by omega) (Nat.le_refl _) hrInitSz hrInitC
    (by simp) (mem_pair_packedBound hv1B hv0B)
    (by have : (k - 1 - 1) * PNat ≤ 40 * PNat := Nat.mul_le_mul_right PNat (by omega); omega)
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
        (decodeEF3List_extract_prefix rBuf (k - 1) (k - 1) (Nat.le_refl _) (by omega)).symm)
    rw [hsplit]
  have hOutLen : ((expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum).length = 2 ^ k := by
    rw [List.length_map, ← hSpecEq, expandEqRounds_len, List.length_reverse, decodeEF3List_len]
    change 2 * 2 ^ (k - 1) = 2 ^ k
    rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
  have hPost : RunsTo 5
      { ops := v2FnOps_51, ip := 72, codeSep := cs,
        stack := (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ ByteArray.mk #[0x81] :: rest,
        altStack := ByteArray.empty :: encodeScriptNum (Int.ofNat (2 ^ k)) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := v2FnOps_51, ip := 77, codeSep := cs,
        stack := (expandEqSpec (decodeEF3List rBuf k)).map encodeScriptNum ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + 0))))) (by decide)
    apply rt_fromAlt hact (by decide) rfl
    apply rt_drop hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl hf2k (by rw [← hOutLen]; exact removeAt_append_exact _ _ _)
    apply rt_drop hact (by decide) rfl
    exact runsTo_refl _
  rw [hSpecEq] at hMain
  have h2pow : 2 * (2 ^ (k - 1) - 1) = 2 ^ k - 2 := by
    have hge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    have hp : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← Nat.pow_succ', show (k - 1).succ = k by omega]
    omega
  exact rt_cast_cost (by simp only [List.length_cons, List.length_nil] at hMain ⊢; rw [h2pow] at hMain; omega)
    (runsTo_trans (runsTo_trans hPre hMain) hPost)

end CashVM.WhirD13V2Cert
