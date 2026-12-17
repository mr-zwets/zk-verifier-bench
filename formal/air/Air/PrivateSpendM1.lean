import Air.Goldilocks

/-!
# Air.PrivateSpendM1

Formal **Layer 3 `AIR ⇒ M1` semantic soundness, uniqueness, & completeness bridge** for the
109-constraint 32-S-box 3-phase compact Poseidon2-Goldilocks STARK verifier
**`whir-m1-d13-v2`** (`private-spend.open-system.bch-2026.128/whir-m1-d13-v2`):

- Exact Poseidon2-Gl-8 constants (`MATRIX_DIAG_8`, `RC_INIT`, `RC_INT`, `RC_FINAL`, `IV_NF`,
  `ROOT_T0`, `INV_105`) matching `stark/statements/private-spend/spec/poseidon2-gl8-constants.json`
  and `CashVM.WhirD13Spec` / `CashVM.WhirD13V2Spec`.
- Algebraic invertibility proofs `me_meInv` & `meInv_me` (`M_E · M_E⁻¹ = I = M_E⁻¹ · M_E` over `F_p`).
- Pure-kernel verification of Plonky3's normative Poseidon2-Gl-8 test vector `P(0..7)` (`decide`).
- Independent `private-spend/M1` relation specification (`M1Relation` / `M1Valid`: 30-level
  Poseidon2-Goldilocks Merkle path + nullifier derivation per `SPEC.md` §2 & `AIR-SPEC.md` §3.1).
- Exact 1-to-1 mirror of the 109 `whir-m1-d13-v2` `EVAL_AIR` constraints (49 Phase 0 + 32 Phase 1 +
  28 Phase 2, `length = 109`) and the 128-row 3+1-phase cyclic shift bijection `evalWhirShiftT`.
- **Unconditional Soundness (`air_satisfies_implies_m1_valid`, `air_satisfies_implies_m1_valid_t0`)**:
  ZERO under-constrained gaps — any trace satisfying all 109 constraints implies `M1Valid root nf`.
- **Zero-Free-Cells Uniqueness (`whir_m1_trace_uniquely_determined`)**: given the M1 witness
  `(nk, r, bits, sibs)`, all `96 × 32 = 3,072` active trace cells are uniquely determined by the AIR.
- **Completeness (`m1_witness_satisfies_air`)**: every valid M1 witness constructively yields a
  3×32×32 trace satisfying all 109 constraints across all 32 slots × 3 active phases.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Air.PrivateSpendM1

open Air Air.Fp

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-! ## 1. Exact Poseidon2-Gl-8 Constants (`poseidon2-gl8-constants.json`) -/

/-- Exact Poseidon2-Gl-8 internal matrix diagonal `MATRIX_DIAG_8`. -/
def MATRIX_DIAG_8 : Array Fp :=
  #[Fp.ofNat 18446744069414584319, Fp.ofNat 1, Fp.ofNat 2, Fp.ofNat 9223372034707292161,
    Fp.ofNat 3, Fp.ofNat 9223372034707292160, Fp.ofNat 18446744069414584318, Fp.ofNat 18446744069414584317]

/-- Exact hardcoded Merkle root `ROOT_T0` (`tree.json`, 4 Goldilocks elements). -/
def ROOT_T0 : Fin 4 → Fp
  | ⟨0, _⟩ => Fp.ofNat 3641507207672338212
  | ⟨1, _⟩ => Fp.ofNat 14608417632614513423
  | ⟨2, _⟩ => Fp.ofNat 15668533551871998608
  | ⟨3, _⟩ => Fp.ofNat 13199674436785279574

/-- Exact nullifier IV `IV_NF = (0, 0, 0, 0x76632E6E66763031)` (`"vc.nfv01"`). -/
def IV_NF : Fin 4 → Fp
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => Fp.ofNat 8530713170870153265

/-- Exact inverse of `105` in `F_p` (`CashVM.WhirD13V2Cert.inv105`). -/
def INV_105 : Fp := Fp.ofNat 5094815028695456622

theorem mul_105_inv105 : Fp.ofNat 105 * INV_105 = 1 := by decide

/-- Poseidon2 initial external round constants `RC_INIT` (4 × 8). -/
def RC_INIT : Array (Array Fp) := #[
  #[Fp.ofNat 15949291268843349465, Fp.ofNat 14644164809401934923, Fp.ofNat 18420360874837380316, Fp.ofNat 4756469047455716334,
    Fp.ofNat 8685499049481102115, Fp.ofNat 3799221349720045367, Fp.ofNat 13676397835037157930, Fp.ofNat 6566439050423619635],
  #[Fp.ofNat 17428268347612331188, Fp.ofNat 2833135872454503769, Fp.ofNat 4767009016213040191, Fp.ofNat 2797635963551733652,
    Fp.ofNat 5312339450141126694, Fp.ofNat 5356668452102813289, Fp.ofNat 1234059326449530173, Fp.ofNat 7724302552453704877],
  #[Fp.ofNat 14868588146468890290, Fp.ofNat 12825281145595371185, Fp.ofNat 13097885453579304196, Fp.ofNat 7905326782341128063,
    Fp.ofNat 14167525334039893569, Fp.ofNat 2082169701994688927, Fp.ofNat 12190787523818595537, Fp.ofNat 12602917751946636],
  #[Fp.ofNat 14890907856876319003, Fp.ofNat 16552240149997473409, Fp.ofNat 5634093690795187558, Fp.ofNat 4883714163685656967,
    Fp.ofNat 12440776365164557866, Fp.ofNat 3923800234666204307, Fp.ofNat 9858064884105950259, Fp.ofNat 16040043470428402038]
]

/-- Poseidon2 final external round constants `RC_FINAL` (4 × 8). -/
def RC_FINAL : Array (Array Fp) := #[
  #[Fp.ofNat 94277733998400326, Fp.ofNat 10891359798487446420, Fp.ofNat 18280773820738154043, Fp.ofNat 13714589910668449566,
    Fp.ofNat 10639034072771185213, Fp.ofNat 14148790895768484219, Fp.ofNat 18341268649720100165, Fp.ofNat 3096672942770686236],
  #[Fp.ofNat 12277596046563557393, Fp.ofNat 400461754528604020, Fp.ofNat 12955488253560265444, Fp.ofNat 11773677676764285572,
    Fp.ofNat 4833837465239476573, Fp.ofNat 17645852643693996619, Fp.ofNat 6605134696140007471, Fp.ofNat 588040525114200273],
  #[Fp.ofNat 11001741536026769411, Fp.ofNat 17917086578469406776, Fp.ofNat 14893530806420712543, Fp.ofNat 727997185253761138,
    Fp.ofNat 3443873847340254325, Fp.ofNat 13095911531247069692, Fp.ofNat 8330737046680948619, Fp.ofNat 6014364575875986011],
  #[Fp.ofNat 16851679856681761121, Fp.ofNat 17817965496543149594, Fp.ofNat 12823640325246269760, Fp.ofNat 13685256787930775147,
    Fp.ofNat 4682652317564502291, Fp.ofNat 4233879762155685988, Fp.ofNat 11097258179564187322, Fp.ofNat 10804761421745472094]
]

/-- Poseidon2 internal round constants `RC_INT` (22 scalars). -/
def RC_INT : Array Fp := #[
  Fp.ofNat 5226594323142090582, Fp.ofNat 1243120476974621208, Fp.ofNat 12100812801659301173, Fp.ofNat 11228203327983058121,
  Fp.ofNat 13891617888374767564, Fp.ofNat 5742893160230537107, Fp.ofNat 3763472116988983643, Fp.ofNat 2466655769425769160,
  Fp.ofNat 6254574254498162968, Fp.ofNat 14183251225809189357, Fp.ofNat 11565357354521717084, Fp.ofNat 17300657704266685688,
  Fp.ofNat 310485250821938281, Fp.ofNat 16853586468012618118, Fp.ofNat 1978800426240373849, Fp.ofNat 6948188224235462572,
  Fp.ofNat 1486402152218690509, Fp.ofNat 5669161690283398991, Fp.ofNat 17943970877073781734, Fp.ofNat 17926851897715769433,
  Fp.ofNat 13052837496695000666, Fp.ofNat 18138113741095562305
]

/-- Phase-indexed round-constant table `rcPhaseV2` (exact mirror of `CashVM.WhirD13V2Spec.rcPhaseV2`). -/
def rcPhaseV2 (phase col : Nat) : Fp :=
  match phase with
  | 0 => if col < 8 then (RC_INIT.getD 0 #[]).getD col 0
         else if col < 16 then (RC_INIT.getD 1 #[]).getD (col - 8) 0
         else if col < 24 then (RC_INIT.getD 2 #[]).getD (col - 16) 0
         else 0
  | 1 => if col < 8 then (RC_INIT.getD 3 #[]).getD col 0
         else if col < 30 then RC_INT.getD (col - 8) 0
         else 0
  | 2 => (RC_FINAL.getD (col / 8) #[]).getD (col % 8) 0
  | _ => 0

/-! ## 2. Poseidon2 Linear Layers (`M_4`, `M_E`, `M_E⁻¹`, `M_I`) & Algebraic Invertibility -/

/-- `M4 = circ(2, 3, 1, 1)` on 4 `Fp` lanes (exact mirror of `CashVM.WhirD13Spec.m4Spec`). -/
def m4 (x0 x1 x2 x3 : Fp) : Fp × Fp × Fp × Fp :=
  (x0 * Fp.ofNat 2 + x1 * Fp.ofNat 3 + (x2 + x3),
   x0 + x1 * Fp.ofNat 2 + (x2 * Fp.ofNat 3 + x3),
   x0 + x1 + (x2 * Fp.ofNat 2 + x3 * Fp.ofNat 3),
   x0 * Fp.ofNat 3 + x1 + (x2 + x3 * Fp.ofNat 2))

/-- Width-8 external matrix `M_E` (`[[2*M4, M4], [M4, 2*M4]]`, exact mirror of `CashVM.WhirD13Spec.meSpec`). -/
def me (x : Fin 8 → Fp) : Fin 8 → Fp :=
  let (a0, a1, a2, a3) := m4 (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩)
  let (b0, b1, b2, b3) := m4 (x ⟨4, by decide⟩) (x ⟨5, by decide⟩) (x ⟨6, by decide⟩) (x ⟨7, by decide⟩)
  let t0 := a0 + b0; let t1 := a1 + b1; let t2 := a2 + b2; let t3 := a3 + b3
  fun j => match j.val with
    | 0 => a0 + t0 | 1 => a1 + t1 | 2 => a2 + t2 | 3 => a3 + t3
    | 4 => b0 + t0 | 5 => b1 + t1 | 6 => b2 + t2 | _ => b3 + t3

/-- One cyclic row of `35 · M4⁻¹`: `17·d + 3·b - 4·a - 11·c` (exact mirror of `m4Inv35RowSpec`). -/
def m4Inv35Row (a b c d : Fp) : Fp :=
  (d * Fp.ofNat 17 + b * Fp.ofNat 3) - a * Fp.ofNat 4 - c * Fp.ofNat 11

/-- `35 · M4⁻¹` on 4 `Fp` lanes (exact mirror of `CashVM.WhirD13V2Spec.m4Inv35Spec`). -/
def m4Inv35 (x0 x1 x2 x3 : Fp) : Fp × Fp × Fp × Fp :=
  (m4Inv35Row x0 x1 x2 x3, m4Inv35Row x1 x2 x3 x0, m4Inv35Row x2 x3 x0 x1, m4Inv35Row x3 x0 x1 x2)

/-- Exact inverse external matrix `M_E⁻¹` (`CashVM.WhirD13V2Spec.meInvSpec`). -/
def meInv (c : Fin 8 → Fp) : Fin 8 → Fp :=
  let u0 := c ⟨0, by decide⟩ * Fp.ofNat 2 - c ⟨4, by decide⟩
  let u1 := c ⟨1, by decide⟩ * Fp.ofNat 2 - c ⟨5, by decide⟩
  let u2 := c ⟨2, by decide⟩ * Fp.ofNat 2 - c ⟨6, by decide⟩
  let u3 := c ⟨3, by decide⟩ * Fp.ofNat 2 - c ⟨7, by decide⟩
  let v0 := c ⟨4, by decide⟩ * Fp.ofNat 2 - c ⟨0, by decide⟩
  let v1 := c ⟨5, by decide⟩ * Fp.ofNat 2 - c ⟨1, by decide⟩
  let v2 := c ⟨6, by decide⟩ * Fp.ofNat 2 - c ⟨2, by decide⟩
  let v3 := c ⟨7, by decide⟩ * Fp.ofNat 2 - c ⟨3, by decide⟩
  let (ru0, ru1, ru2, ru3) := m4Inv35 u0 u1 u2 u3
  let (rv0, rv1, rv2, rv3) := m4Inv35 v0 v1 v2 v3
  fun j => match j.val with
    | 0 => ru0 * INV_105 | 1 => ru1 * INV_105 | 2 => ru2 * INV_105 | 3 => ru3 * INV_105
    | 4 => rv0 * INV_105 | 5 => rv1 * INV_105 | 6 => rv2 * INV_105 | _ => rv3 * INV_105

/-- Width-8 internal matrix `M_I`: `y_j = diag[j] · x_j + ∑_i x_i` (`CashVM.WhirD13Spec.miSpec`). -/
def mi (x : Fin 8 → Fp) : Fin 8 → Fp :=
  let sum := x ⟨0, by decide⟩ + x ⟨1, by decide⟩ + x ⟨2, by decide⟩ + x ⟨3, by decide⟩ +
             x ⟨4, by decide⟩ + x ⟨5, by decide⟩ + x ⟨6, by decide⟩ + x ⟨7, by decide⟩
  fun j => x j * MATRIX_DIAG_8.getD j.val 0 + sum

/-! ### `Int` Ring-Homomorphism Helpers for Exact Linear-Algebra Proofs -/

private theorem ofInt_ofNat (n : Nat) : Fp.ofInt (n : Int) = Fp.ofNat n := by
  ext; simp only [ofInt, ofNat]
  have hcast : ((n : Int) % (P : Int)) = ((n % P : Nat) : Int) := (Int.natCast_emod n P).symm
  rw [hcast]; rfl

private theorem ofInt_val (a : Fp) : Fp.ofInt (a.val : Int) = a := by
  rw [ofInt_ofNat, ofNat_val_eq]

private theorem ofInt_add (x y : Int) : Fp.ofInt (x + y) = Fp.ofInt x + Fp.ofInt y := by
  ext
  simp only [ofInt, add_val]
  have hp : (0 : Int) < (P : Int) := by decide
  have hpne : (P : Int) ≠ 0 := by decide
  have hx := Int.emod_nonneg x hpne
  have hy := Int.emod_nonneg y hpne
  have hxy := Int.emod_nonneg (x + y) hpne
  have h1 : (((x % (P : Int)).toNat + (y % (P : Int)).toNat) % P : Nat) =
      (((x % (P : Int) + y % (P : Int)) % (P : Int)).toNat) := by
    have hc : (((x % (P : Int)).toNat + (y % (P : Int)).toNat : Nat) : Int) = x % (P : Int) + y % (P : Int) := by
      omega
    have hm := Int.natCast_emod ((x % (P : Int)).toNat + (y % (P : Int)).toNat) P
    rw [hc] at hm
    have hnn := Int.emod_nonneg (x % (P : Int) + y % (P : Int)) hpne
    omega
  rw [h1, ← Int.add_emod]

private theorem ofInt_sub (x y : Int) : Fp.ofInt (x - y) = Fp.ofInt x - Fp.ofInt y := by
  ext
  simp only [ofInt, sub_val]
  have hp : (0 : Int) < (P : Int) := by decide
  have hpne : (P : Int) ≠ 0 := by decide
  have hx := Int.emod_nonneg x hpne
  have hy := Int.emod_nonneg y hpne
  have hylt := Int.emod_lt_of_pos y hp
  have hxy := Int.emod_nonneg (x - y) hpne
  have hc : (((x % (P : Int)).toNat + (P - (y % (P : Int)).toNat) : Nat) : Int) =
      x % (P : Int) - y % (P : Int) + (P : Int) := by omega
  have hm := Int.natCast_emod ((x % (P : Int)).toNat + (P - (y % (P : Int)).toNat)) P
  rw [hc, Int.add_emod_right, ← Int.sub_emod] at hm
  omega

private theorem ofInt_mul (x y : Int) : Fp.ofInt (x * y) = Fp.ofInt x * Fp.ofInt y := by
  ext
  simp only [ofInt, mul_val]
  have hpne : (P : Int) ≠ 0 := by decide
  have hx := Int.emod_nonneg x hpne
  have hy := Int.emod_nonneg y hpne
  have hxy := Int.emod_nonneg (x * y) hpne
  have hc : (((x % (P : Int)).toNat * (y % (P : Int)).toNat : Nat) : Int) =
      (x % (P : Int)) * (y % (P : Int)) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  have hm := Int.natCast_emod ((x % (P : Int)).toNat * (y % (P : Int)).toNat) P
  rw [hc, ← Int.mul_emod] at hm
  omega

/-- Algebraic identity: `m4 (m4Inv35 a b c d) = (35*a, 35*b, 35*c, 35*d)`. -/
theorem m4_m4Inv35 (a b c d : Fp) :
    m4 (m4Inv35 a b c d).1 (m4Inv35 a b c d).2.1 (m4Inv35 a b c d).2.2.1 (m4Inv35 a b c d).2.2.2 =
      (a * Fp.ofNat 35, b * Fp.ofNat 35, c * Fp.ofNat 35, d * Fp.ofNat 35) := by
  have ha := (ofInt_val a).symm
  have hb := (ofInt_val b).symm
  have hc := (ofInt_val c).symm
  have hd := (ofInt_val d).symm
  have h2 : Fp.ofNat 2 = Fp.ofInt 2 := (ofInt_ofNat 2).symm
  have h3 : Fp.ofNat 3 = Fp.ofInt 3 := (ofInt_ofNat 3).symm
  have h4 : Fp.ofNat 4 = Fp.ofInt 4 := (ofInt_ofNat 4).symm
  have h11 : Fp.ofNat 11 = Fp.ofInt 11 := (ofInt_ofNat 11).symm
  have h17 : Fp.ofNat 17 = Fp.ofInt 17 := (ofInt_ofNat 17).symm
  have h35 : Fp.ofNat 35 = Fp.ofInt 35 := (ofInt_ofNat 35).symm
  simp only [m4, m4Inv35, m4Inv35Row, Prod.mk.injEq]
  rw [ha, hb, hc, hd, h2, h3, h4, h11, h17, h35]
  simp only [← ofInt_mul, ← ofInt_add, ← ofInt_sub]
  refine ⟨congrArg ofInt (by omega), congrArg ofInt (by omega),
          congrArg ofInt (by omega), congrArg ofInt (by omega)⟩

/-- Algebraic identity: `m4Inv35 (m4 a b c d) = (35*a, 35*b, 35*c, 35*d)`. -/
theorem m4Inv35_m4 (a b c d : Fp) :
    m4Inv35 (m4 a b c d).1 (m4 a b c d).2.1 (m4 a b c d).2.2.1 (m4 a b c d).2.2.2 =
      (a * Fp.ofNat 35, b * Fp.ofNat 35, c * Fp.ofNat 35, d * Fp.ofNat 35) := by
  have ha := (ofInt_val a).symm
  have hb := (ofInt_val b).symm
  have hc := (ofInt_val c).symm
  have hd := (ofInt_val d).symm
  have h2 : Fp.ofNat 2 = Fp.ofInt 2 := (ofInt_ofNat 2).symm
  have h3 : Fp.ofNat 3 = Fp.ofInt 3 := (ofInt_ofNat 3).symm
  have h4 : Fp.ofNat 4 = Fp.ofInt 4 := (ofInt_ofNat 4).symm
  have h11 : Fp.ofNat 11 = Fp.ofInt 11 := (ofInt_ofNat 11).symm
  have h17 : Fp.ofNat 17 = Fp.ofInt 17 := (ofInt_ofNat 17).symm
  have h35 : Fp.ofNat 35 = Fp.ofInt 35 := (ofInt_ofNat 35).symm
  simp only [m4, m4Inv35, m4Inv35Row, Prod.mk.injEq]
  rw [ha, hb, hc, hd, h2, h3, h4, h11, h17, h35]
  simp only [← ofInt_mul, ← ofInt_add, ← ofInt_sub]
  refine ⟨congrArg ofInt (by omega), congrArg ofInt (by omega),
          congrArg ofInt (by omega), congrArg ofInt (by omega)⟩

/-- Exact right-inverse theorem: `M_E · (M_E⁻¹ · x) = x` for all `x : Fin 8 → Fp`! -/
theorem me_meInv (x : Fin 8 → Fp) : me (meInv x) = x := by
  funext j
  have hm4_scale : ∀ (a b c d s : Fp),
      m4 (a * s) (b * s) (c * s) (d * s) =
      ((m4 a b c d).1 * s, (m4 a b c d).2.1 * s, (m4 a b c d).2.2.1 * s, (m4 a b c d).2.2.2 * s) := fun a b c d s => by
    simp only [m4, right_distrib, mul_assoc, mul_comm s (Fp.ofNat 2), mul_comm s (Fp.ofNat 3)]
  have h105 : ∀ (p q : Fp),
      (p * Fp.ofNat 35 * INV_105) + ((p * Fp.ofNat 35 * INV_105) + (q * Fp.ofNat 35 * INV_105)) =
        (p * Fp.ofNat 2 + q) * (Fp.ofNat 35 * INV_105) := fun p q => by
    rw [← right_distrib, ← right_distrib, ← right_distrib, ← right_distrib]
    have h2p : p + (p + q) = p * Fp.ofNat 2 + q := by
      have hp := (ofInt_val p).symm; have hq := (ofInt_val q).symm
      have h2 : Fp.ofNat 2 = Fp.ofInt 2 := (ofInt_ofNat 2).symm
      rw [hp, hq, h2]; simp only [← ofInt_mul, ← ofInt_add]; exact congrArg ofInt (by omega)
    rw [← add_assoc, add_assoc p p q, h2p, mul_assoc]
  have hcomb : ∀ (a b : Fp),
      ((a * Fp.ofNat 2 - b) * Fp.ofNat 2 + (b * Fp.ofNat 2 - a)) * (Fp.ofNat 35 * INV_105) = a := fun a b => by
    have h3 : (a * Fp.ofNat 2 - b) * Fp.ofNat 2 + (b * Fp.ofNat 2 - a) = a * Fp.ofNat 3 := by
      have ha := (ofInt_val a).symm; have hb := (ofInt_val b).symm
      have h2 : Fp.ofNat 2 = Fp.ofInt 2 := (ofInt_ofNat 2).symm
      have h3' : Fp.ofNat 3 = Fp.ofInt 3 := (ofInt_ofNat 3).symm
      rw [ha, hb, h2, h3']; simp only [← ofInt_mul, ← ofInt_add, ← ofInt_sub]
      exact congrArg ofInt (by omega)
    rw [h3, mul_assoc, ← mul_assoc (Fp.ofNat 3), show Fp.ofNat 3 * Fp.ofNat 35 = Fp.ofNat 105 by decide,
        mul_105_inv105, mul_one]
  unfold me meInv
  dsimp only
  rw [hm4_scale, hm4_scale, m4_m4Inv35, m4_m4Inv35]
  dsimp only
  match j with
  | ⟨0, _⟩ => simp only [h105, hcomb]
  | ⟨1, _⟩ => simp only [h105, hcomb]
  | ⟨2, _⟩ => simp only [h105, hcomb]
  | ⟨3, _⟩ => simp only [h105, hcomb]
  | ⟨4, _⟩ =>
    rw [add_comm ((x ⟨0, by decide⟩ * Fp.ofNat 2 - x ⟨4, by decide⟩) * Fp.ofNat 35 * INV_105)
                 ((x ⟨4, by decide⟩ * Fp.ofNat 2 - x ⟨0, by decide⟩) * Fp.ofNat 35 * INV_105)]
    simp only [h105, hcomb]
  | ⟨5, _⟩ =>
    rw [add_comm ((x ⟨1, by decide⟩ * Fp.ofNat 2 - x ⟨5, by decide⟩) * Fp.ofNat 35 * INV_105)
                 ((x ⟨5, by decide⟩ * Fp.ofNat 2 - x ⟨1, by decide⟩) * Fp.ofNat 35 * INV_105)]
    simp only [h105, hcomb]
  | ⟨6, _⟩ =>
    rw [add_comm ((x ⟨2, by decide⟩ * Fp.ofNat 2 - x ⟨6, by decide⟩) * Fp.ofNat 35 * INV_105)
                 ((x ⟨6, by decide⟩ * Fp.ofNat 2 - x ⟨2, by decide⟩) * Fp.ofNat 35 * INV_105)]
    simp only [h105, hcomb]
  | ⟨7, _⟩ =>
    rw [add_comm ((x ⟨3, by decide⟩ * Fp.ofNat 2 - x ⟨7, by decide⟩) * Fp.ofNat 35 * INV_105)
                 ((x ⟨7, by decide⟩ * Fp.ofNat 2 - x ⟨3, by decide⟩) * Fp.ofNat 35 * INV_105)]
    simp only [h105, hcomb]

/-- Exact left-inverse theorem: `M_E⁻¹ · (M_E · x) = x` for all `x : Fin 8 → Fp`! -/
theorem meInv_me (x : Fin 8 → Fp) : meInv (me x) = x := by
  have hdiff : ∀ (a b : Fp), (a + (a + b)) * Fp.ofNat 2 - (b + (a + b)) = a * Fp.ofNat 3 := fun a b => by
    have ha := (ofInt_val a).symm; have hb := (ofInt_val b).symm
    have h2 : Fp.ofNat 2 = Fp.ofInt 2 := (ofInt_ofNat 2).symm
    have h3 : Fp.ofNat 3 = Fp.ofInt 3 := (ofInt_ofNat 3).symm
    rw [ha, hb, h2, h3]; simp only [← ofInt_mul, ← ofInt_add, ← ofInt_sub]
    exact congrArg ofInt (by omega)
  have hdiff' : ∀ (a b : Fp), (b + (a + b)) * Fp.ofNat 2 - (a + (a + b)) = b * Fp.ofNat 3 := fun a b => by
    rw [add_comm a b]; exact hdiff b a
  have hm4Inv_scale : ∀ (a b c d s : Fp),
      m4Inv35 (a * s) (b * s) (c * s) (d * s) =
      ((m4Inv35 a b c d).1 * s, (m4Inv35 a b c d).2.1 * s, (m4Inv35 a b c d).2.2.1 * s, (m4Inv35 a b c d).2.2.2 * s) := fun a b c d s => by
    have hrow : ∀ (u0 u1 u2 u3 : Fp),
        m4Inv35Row (u0 * s) (u1 * s) (u2 * s) (u3 * s) = m4Inv35Row u0 u1 u2 u3 * s := fun u0 u1 u2 u3 => by
      simp only [m4Inv35Row, sub_mul, right_distrib]
      simp only [mul_assoc, mul_comm s (Fp.ofNat 17), mul_comm s (Fp.ofNat 3),
                 mul_comm s (Fp.ofNat 4), mul_comm s (Fp.ofNat 11)]
    simp only [m4Inv35, hrow]
  funext j
  unfold meInv me
  dsimp only
  simp only [hdiff, hdiff']
  have hmul3 : ∀ a : Fp, a * Fp.ofNat 35 * Fp.ofNat 3 * INV_105 = a := fun a => by
    rw [mul_assoc, mul_assoc, ← mul_assoc (Fp.ofNat 35),
        show Fp.ofNat 35 * Fp.ofNat 3 = Fp.ofNat 105 by decide, mul_105_inv105, mul_one]
  match j with
  | ⟨0, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨1, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨2, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨3, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨4, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨5, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨6, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _
  | ⟨7, _⟩ => dsimp only; rw [hm4Inv_scale, m4Inv35_m4]; exact hmul3 _

/-! ## 3. Independent Poseidon2-Gl-8 Permutation & `M1` Statement Specification (`AIR-SPEC.md` §2–3.1) -/

/-- One full external round: `M_E · (x + rc)^7`. -/
def externalRound (rc : Array Fp) (x : Fin 8 → Fp) : Fin 8 → Fp :=
  me (fun i => sbox7 (x i + rc.getD i.val 0))

/-- One partial internal round: `x_0 ← (x_0 + rc)^7`, then `M_I · x`. -/
def internalRound (rc : Fp) (x : Fin 8 → Fp) : Fin 8 → Fp :=
  mi (fun i => if i.val = 0 then sbox7 (x ⟨0, by decide⟩ + rc) else x i)

/-- Apply all 22 internal rounds sequentially (`r = 0..21`). -/
def internalRounds22 (x : Fin 8 → Fp) : Fin 8 → Fp :=
  (List.range 22).foldl (fun st rIdx => internalRound (RC_INT.getD rIdx 0) st) x

/-- Complete Poseidon2-Gl-8 permutation `P : F_p^8 → F_p^8` (`AIR-SPEC.md` §2):
    1. Initial linear layer `M_E · x`
    2. 4 initial external rounds (`RC_INIT[0..3]`)
    3. 22 internal partial rounds (`RC_INT[0..21]`)
    4. 4 final external rounds (`RC_FINAL[0..3]`). -/
def poseidon2Perm (x : Fin 8 → Fp) : Fin 8 → Fp :=
  let s0 := me x
  let s1 := externalRound (RC_INIT.getD 0 #[]) s0
  let s2 := externalRound (RC_INIT.getD 1 #[]) s1
  let s3 := externalRound (RC_INIT.getD 2 #[]) s2
  let s4 := externalRound (RC_INIT.getD 3 #[]) s3
  let s5 := internalRounds22 s4
  let s6 := externalRound (RC_FINAL.getD 0 #[]) s5
  let s7 := externalRound (RC_FINAL.getD 1 #[]) s6
  let s8 := externalRound (RC_FINAL.getD 2 #[]) s7
  externalRound (RC_FINAL.getD 3 #[]) s8

/-- Truncation `T(x) = (x_0, x_1, x_2, x_3)`. -/
def trunc4 (x : Fin 8 → Fp) : Fin 4 → Fp :=
  fun i => x ⟨i.val, by omega⟩

/-- Concatenate two 4-lane vectors `a ‖ b : Fin 8 → Fp`. -/
def concat4 (a b : Fin 4 → Fp) : Fin 8 → Fp :=
  fun i => if h : i.val < 4 then a ⟨i.val, h⟩ else b ⟨i.val - 4, by omega⟩

/-- 2-to-1 Poseidon2 compression `H(a, b) = T(P(a ‖ b))`. -/
def compressH (a b : Fin 4 → Fp) : Fin 4 → Fp :=
  trunc4 (poseidon2Perm (concat4 a b))

set_option maxRecDepth 8000 in
/-- **Plonky3 Test Vector Kernel Verification (`poseidon2-gl8-constants.json`):**
    Confirms our independent `poseidon2Perm` reproduces `test_default_goldilocks_poseidon2_width_8`
    on `(0, 1, 2, 3, 4, 5, 6, 7)` bit-for-bit inside the Lean 4 kernel! -/
theorem poseidon2_plonky3_test_vector :
    let inp : Fin 8 → Fp := fun i => Fp.ofNat i.val
    let out := poseidon2Perm inp
    [out ⟨0, by decide⟩, out ⟨1, by decide⟩, out ⟨2, by decide⟩, out ⟨3, by decide⟩,
     out ⟨4, by decide⟩, out ⟨5, by decide⟩, out ⟨6, by decide⟩, out ⟨7, by decide⟩] =
    [Fp.ofNat 147757088869797140, Fp.ofNat 9575016380710448421,
     Fp.ofNat 1936818598401832023, Fp.ofNat 11876560440185116837,
     Fp.ofNat 933995228215617535, Fp.ofNat 8686652366030325867,
     Fp.ofNat 8297621998173199092, Fp.ofNat 17588152731440920923] := by decide

/-- Conditional swap `swap_b(node, sib)`: `(node, sib)` if `b = false`, `(sib, node)` if `b = true`. -/
def swap4 (b : Bool) (node sib : Fin 4 → Fp) : Fin 8 → Fp :=
  if b then concat4 sib node else concat4 node sib

/-- Compute the Merkle root after `k` steps (`k ≤ 30`) from `leaf` with path bits `bits` and siblings `sibs`. -/
def merkleClimb (leaf : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp) :
    (k : Nat) → k ≤ 30 → Fin 4 → Fp
  | 0, _ => leaf
  | k + 1, hk =>
    let prev := merkleClimb leaf bits sibs k (by omega)
    let idx : Fin 30 := ⟨k, hk⟩
    trunc4 (poseidon2Perm (swap4 (bits idx) prev (sibs idx)))

/-- Normative `private-spend/M1` relation (`SPEC.md` §2 & `AIR-SPEC.md` §3.1):
    `NF = T(P(nk ‖ IV_NF))`, `leaf = H(NF, r)`, and the 30-level Merkle path `(bits, sibs)` from `leaf` ends in `root`. -/
def M1Relation (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp) : Prop :=
  nf = trunc4 (poseidon2Perm (concat4 nk IV_NF)) ∧
  merkleClimb (compressH nf r) bits sibs 30 (Nat.le_refl 30) = root

/-- Existential `M1` statement validity predicate (`M1Valid root nf`). -/
def M1Valid (root nf : Fin 4 → Fp) : Prop :=
  ∃ (nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp),
    M1Relation root nf nk r bits sibs

/-! ## 4. Exact Mirror of the 109 `whir-m1-d13-v2` `EVAL_AIR` Constraints & `EVAL_SHIFT_T` -/

/-- Exact 128-row 3+1-phase cyclic shift bijection `EVAL_SHIFT_T` (`CashVM.WhirD13Spec.evalShiftTSpec`)
    over `Fp` on 7-bit boolean coordinates `(slot[0..4], phase[0..1])`. -/
def eqBitM1 (a b : Fp) : Fp := a * b + (1 - a) * (1 - b)

def evalWhirShiftT (x y : List Fp) : Fp :=
  let xLo := x.take 5
  let yLo := y.take 5
  let eqLo := (xLo.zip yLo).foldl (fun acc (xi, yi) => acc * eqBitM1 xi yi) 1
  let step := (xLo.zip yLo).foldl
    (fun (acc : Fp × Fp) (xi, yi) =>
      let (carry, noc) := acc
      let xy := xi * yi
      let xny := xi - xy
      let nxy := yi - xy
      let eq1 := ((xy + xy + 1) - xi) - yi
      (carry * xny, carry * nxy + noc * eq1))
    (1, 0)
  let incLo := step.1 + step.2
  let x5 := x.getD 5 0; let x6 := x.getD 6 0
  let y5 := y.getD 5 0; let y6 := y.getD 6 0
  let s0x := (1 - x5) * (1 - x6); let s1x := x5 * (1 - x6)
  let s2x := (1 - x5) * x6;       let s3x := x5 * x6
  let s0y := (1 - y5) * (1 - y6); let s1y := y5 * (1 - y6)
  let s2y := (1 - y5) * y6;       let s3y := y5 * y6
  (s0x * s1y + s1x * s2y) * eqLo + (s2x * s0y + s3x * s3y) * incLo

private theorem eq1_eq_eqBitM1 (a b : Fp) :
    ((a * b + a * b + 1) - a) - b = eqBitM1 a b := by
  have ha := (ofInt_val a).symm; have hb := (ofInt_val b).symm
  have h1 : (1 : Fp) = Fp.ofInt 1 := (ofInt_ofNat 1).symm
  unfold eqBitM1
  rw [ha, hb, h1]
  simp only [← ofInt_mul, ← ofInt_add, ← ofInt_sub]
  apply congrArg ofInt
  simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one]
  omega

private theorem whir_eqLo_bools :
    ∀ (xb yb : List Bool), xb.length = yb.length →
      ((xb.map ofBool).zip (yb.map ofBool)).foldl (fun acc (xi, yi) => acc * eqBitM1 xi yi) 1 =
        if boolsToNat xb = boolsToNat yb then 1 else 0 := by
  intro xb
  induction xb with
  | nil => intro yb h; cases yb <;> simp at h ⊢
  | cons x xs ih =>
    intro yb h
    cases yb with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, one_mul]
      have hfold_mul : ∀ (init : Fp) (ps : List (Fp × Fp)),
          ps.foldl (fun acc (xi, yi) => acc * eqBitM1 xi yi) init =
          init * ps.foldl (fun acc (xi, yi) => acc * eqBitM1 xi yi) 1 := by
        intro init ps
        induction ps generalizing init with
        | nil => simp [mul_one]
        | cons p ps ihp =>
          simp only [List.foldl_cons, one_mul]
          rw [ihp (init * eqBitM1 p.1 p.2), ihp (eqBitM1 p.1 p.2), mul_assoc]
      rw [hfold_mul, ih ys h]
      simp only [boolsToNat]
      cases x <;> cases y <;> simp [ofBool, eqBitM1, sub_self, sub_zero, zero_mul, mul_zero,
                                    one_mul, mul_one, zero_add, add_zero]
      · by_cases hEq : boolsToNat xs = boolsToNat ys
        · rw [if_pos hEq, if_pos (by omega)]
        · rw [if_neg hEq, if_neg (by omega)]
      · have hne : 2 * boolsToNat xs ≠ 1 + 2 * boolsToNat ys := by omega
        rw [if_neg hne]
      · have hne : 1 + 2 * boolsToNat xs ≠ 2 * boolsToNat ys := by omega
        rw [if_neg hne]
      · by_cases hEq : boolsToNat xs = boolsToNat ys
        · rw [if_pos hEq, if_pos (by omega)]
        · rw [if_neg hEq, if_neg (by omega)]

private theorem whir_incLo_bools :
    ∀ (xb yb : List Bool), xb.length = yb.length → ∀ (carry noc : Bool),
      ¬ (carry = true ∧ noc = true) →
      ((xb.map ofBool).zip (yb.map ofBool)).foldl
        (fun (acc : Fp × Fp) (xi, yi) =>
          let (c, n) := acc
          let xy := xi * yi
          (c * (xi - xy), c * (yi - xy) + n * (((xy + xy + 1) - xi) - yi)))
        (ofBool carry, ofBool noc) =
        (ofBool (carry && (boolsToNat xb == 2 ^ xb.length - 1) && (boolsToNat yb == 0)),
         ofBool ((noc && (boolsToNat yb == boolsToNat xb)) || (carry && (boolsToNat yb == boolsToNat xb + 1)))) := by
  intro xb
  induction xb with
  | nil =>
    intro yb h carry noc hdisj
    cases yb with
    | cons _ _ => simp at h
    | nil => cases carry <;> cases noc <;> simp [boolsToNat, ofBool] at hdisj ⊢
  | cons x xs ih =>
    intro yb h carry noc hdisj
    cases yb with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      have hstep :
          (ofBool carry * (ofBool x - ofBool x * ofBool y),
           ofBool carry * (ofBool y - ofBool x * ofBool y) +
             ofBool noc * (((ofBool x * ofBool y + ofBool x * ofBool y + 1) - ofBool x) - ofBool y)) =
          (ofBool (carry && x && !y),
           ofBool ((noc && (x == y)) || (carry && !x && y))) := by
        cases carry <;> cases noc <;> cases x <;> cases y <;>
          simp [ofBool, sub_self, sub_zero, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at hdisj ⊢
        -- Remaining case `carry=false, noc=true, x=true, y=true`: `(1 + 1 + 1) - 1 - 1 = 1`
        decide
      have hfst := congrArg Prod.fst hstep
      have hsnd := congrArg Prod.snd hstep
      dsimp only at hfst hsnd
      rw [hfst, hsnd]
      have hdisj' : ¬ ((carry && x && !y) = true ∧ ((noc && (x == y)) || (carry && !x && y)) = true) := by
        cases carry <;> cases noc <;> cases x <;> cases y <;> simp at hdisj ⊢
      rw [ih ys h _ _ hdisj']
      have hlt_x := boolsToNat_lt xs
      have hlt_y := boolsToNat_lt ys
      have hpow : 2 ^ (xs.length + 1) = 2 * 2 ^ xs.length := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow_pos : 1 ≤ 2 ^ xs.length := Nat.one_le_pow _ _ (by decide)
      simp only [List.length_cons, boolsToNat, hpow]
      cases carry <;> cases noc <;> cases x <;> cases y <;> simp at hdisj ⊢
      all_goals
        first
        | rfl
        | (constructor <;> (first | rfl | (congr 1; apply Bool.eq_iff_iff.mpr; simp; try omega) | (apply Bool.eq_iff_iff.mpr; simp; try omega)))
        | (congr 1; apply Bool.eq_iff_iff.mpr; simp; try omega)
        | (apply Bool.eq_iff_iff.mpr; simp; try omega)

/-- **Exact Boolean-Hypercube 3+1-Phase Shift Bijection Theorem for `whir-m1-d13-v2`**:
    For 5-bit slots `sx, sy < 32` and 2-bit phases `px, py < 4`:
    - `(sx, 0) ↦ (sx, 1)`
    - `(sx, 1) ↦ (sx, 2)`
    - `(sx, 2) ↦ ((sx + 1) % 32, 0)`
    - `(sx, 3) ↦ ((sx + 1) % 32, 3)`. -/
theorem evalWhirShiftT_bools (sx sy px py : Nat) (hsx : sx < 32) (hsy : sy < 32)
    (hpx : px < 4) (hpy : py < 4) :
    let xBits := (natToBools 5 sx ++ natToBools 2 px).map ofBool
    let yBits := (natToBools 5 sy ++ natToBools 2 py).map ofBool
    evalWhirShiftT xBits yBits =
      if (px = 0 ∧ py = 1 ∧ sy = sx) ∨
         (px = 1 ∧ py = 2 ∧ sy = sx) ∨
         (px = 2 ∧ py = 0 ∧ sy = (sx + 1) % 32) ∨
         (px = 3 ∧ py = 3 ∧ sy = (sx + 1) % 32)
      then 1 else 0 := by
  dsimp only
  unfold evalWhirShiftT
  have htakeX : ((natToBools 5 sx ++ natToBools 2 px).map ofBool).take 5 = (natToBools 5 sx).map ofBool := by
    rw [List.map_append, List.take_append_of_le_length (by simp [natToBools_length]),
        List.take_of_length_le (by simp [natToBools_length])]
  have htakeY : ((natToBools 5 sy ++ natToBools 2 py).map ofBool).take 5 = (natToBools 5 sy).map ofBool := by
    rw [List.map_append, List.take_append_of_le_length (by simp [natToBools_length]),
        List.take_of_length_le (by simp [natToBools_length])]
  have hx5 : ((natToBools 5 sx ++ natToBools 2 px).map ofBool).getD 5 0 = ofBool (px % 2 == 1) := by
    simp [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append, natToBools_length, natToBools]
  have hx6 : ((natToBools 5 sx ++ natToBools 2 px).map ofBool).getD 6 0 = ofBool ((px / 2) % 2 == 1) := by
    simp [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append, natToBools_length, natToBools]
  have hy5 : ((natToBools 5 sy ++ natToBools 2 py).map ofBool).getD 5 0 = ofBool (py % 2 == 1) := by
    simp [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append, natToBools_length, natToBools]
  have hy6 : ((natToBools 5 sy ++ natToBools 2 py).map ofBool).getD 6 0 = ofBool ((py / 2) % 2 == 1) := by
    simp [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append, natToBools_length, natToBools]
  rw [htakeX, htakeY, hx5, hx6, hy5, hy6]
  have heqLo := whir_eqLo_bools (natToBools 5 sx) (natToBools 5 sy) (by simp [natToBools_length])
  rw [boolsToNat_natToBools 5 sx hsx, boolsToNat_natToBools 5 sy hsy] at heqLo
  have hinc := whir_incLo_bools (natToBools 5 sx) (natToBools 5 sy) (by simp [natToBools_length]) true false (by simp)
  rw [boolsToNat_natToBools 5 sx hsx, boolsToNat_natToBools 5 sy hsy, natToBools_length] at hinc
  dsimp only
  rw [heqLo]
  have hincSum :
      ((((natToBools 5 sx).map ofBool).zip ((natToBools 5 sy).map ofBool)).foldl
        (fun (acc : Fp × Fp) (xi, yi) =>
          let (carry, noc) := acc
          let xy := xi * yi
          (carry * (xi - xy), carry * (yi - xy) + noc * (((xy + xy + 1) - xi) - yi)))
        (1, 0)).1 +
      ((((natToBools 5 sx).map ofBool).zip ((natToBools 5 sy).map ofBool)).foldl
        (fun (acc : Fp × Fp) (xi, yi) =>
          let (carry, noc) := acc
          let xy := xi * yi
          (carry * (xi - xy), carry * (yi - xy) + noc * (((xy + xy + 1) - xi) - yi)))
        (1, 0)).2 =
      if sy = (sx + 1) % 32 then 1 else 0 := by
    change ((((natToBools 5 sx).map ofBool).zip ((natToBools 5 sy).map ofBool)).foldl
        (fun (acc : Fp × Fp) (xi, yi) =>
          let (carry, noc) := acc
          let xy := xi * yi
          (carry * (xi - xy), carry * (yi - xy) + noc * (((xy + xy + 1) - xi) - yi)))
        (ofBool true, ofBool false)).1 +
      ((((natToBools 5 sx).map ofBool).zip ((natToBools 5 sy).map ofBool)).foldl
        (fun (acc : Fp × Fp) (xi, yi) =>
          let (carry, noc) := acc
          let xy := xi * yi
          (carry * (xi - xy), carry * (yi - xy) + noc * (((xy + xy + 1) - xi) - yi)))
        (ofBool true, ofBool false)).2 = _
    rw [hinc]
    simp only [Bool.true_and, Bool.false_and, Bool.false_or]
    have hcase : (sy = (sx + 1) % 32) ↔ (sy = sx + 1 ∨ (sx = 31 ∧ sy = 0)) := by omega
    by_cases hstep : sy = sx + 1
    · have hmod := hcase.mpr (Or.inl hstep)
      have hne31 : sx ≠ 31 := by omega
      rw [if_pos hmod]
      simp [hstep, hne31, ofBool, zero_add]
    · by_cases hwrap : sx = 31 ∧ sy = 0
      · have hmod := hcase.mpr (Or.inr hwrap)
        rw [if_pos hmod]
        simp [hstep, hwrap.1, hwrap.2, ofBool, add_zero]
      · have hmod : sy ≠ (sx + 1) % 32 := fun hm => (hcase.mp hm).elim hstep hwrap
        have hb : ((sx == 31) && (sy == 0)) = false := by
          cases h1' : (sx == 31) <;> cases h2' : (sy == 0) <;> simp at h1' h2' ⊢
          exact hwrap ⟨h1', h2'⟩
        simp only [if_neg hmod, show (sy == sx + 1) = false from beq_false_of_ne hstep, hb,
                   ofBool, Bool.false_eq_true, ite_false, add_zero]
  rw [hincSum]
  have hpx4 : px = 0 ∨ px = 1 ∨ px = 2 ∨ px = 3 := by omega
  have hpy4 : py = 0 ∨ py = 1 ∨ py = 2 ∨ py = 3 := by omega
  rcases hpx4 with rfl | rfl | rfl | rfl <;> rcases hpy4 with rfl | rfl | rfl | rfl <;>
    simp [ofBool, sub_self, sub_zero, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, eq_comm]

/-- Phase-0 constraints (`49` constraints, exact 1-to-1 mirror of `CashVM.WhirD13V2Spec.evalAirV2Spec` `p0Cs`). -/
def whirM1Phase0Constraints (slot : Fin 32) (col : Fin 32 → Fp) (nxt : Fin 12 → Fp)
    (root nf : Fin 4 → Fp) : List Fp :=
  let isSlot0 : Fp := if slot.val = 0 then 1 else 0
  let isSlot1 : Fp := if slot.val = 1 then 1 else 0
  let notSlot0 : Fp := 1 - isSlot0
  let y : Fin 32 → Fp := fun c => sbox7 (col c + rcPhaseV2 0 c.val)
  let sIn := meInv (fun i => col ⟨i.val, by omega⟩)
  let meY0 := me (fun i => y ⟨i.val, by omega⟩)
  let meY1 := me (fun i => y ⟨8 + i.val, by omega⟩)
  let meY2 := me (fun i => y ⟨16 + i.val, by omega⟩)
  let bit := col ⟨28, by decide⟩
  let g0 := notSlot0 * (1 - bit)
  let g1 := notSlot0 * bit
  ((List.finRange 8).map (fun j => col ⟨8 + j.val, by omega⟩ - meY0 j)) ++
  ((List.finRange 8).map (fun j => col ⟨16 + j.val, by omega⟩ - meY1 j)) ++
  ((List.finRange 8).map (fun j => nxt ⟨j.val, by omega⟩ - meY2 j)) ++
  ((List.finRange 4).map (fun j => g0 * (sIn ⟨j.val, by omega⟩ - col ⟨24 + j.val, by omega⟩))) ++
  ((List.finRange 4).map (fun j => g1 * (sIn ⟨4 + j.val, by omega⟩ - col ⟨24 + j.val, by omega⟩))) ++
  [ bit * (bit - 1),
    (isSlot0 + isSlot1) * bit ] ++
  ((List.finRange 4).map (fun k => isSlot0 * (sIn ⟨4 + k.val, by omega⟩ - IV_NF k))) ++
  ((List.finRange 4).map (fun j => isSlot0 * (col ⟨24 + j.val, by omega⟩ - root j))) ++
  ((List.finRange 4).map (fun j => isSlot1 * (col ⟨24 + j.val, by omega⟩ - nf j))) ++
  [ col ⟨29, by decide⟩, col ⟨30, by decide⟩, col ⟨31, by decide⟩ ]

/-- Single step of the Phase-1 22-round internal fold (total on `rIdx : Nat`, used for `rIdx < 22`). -/
def phase1Step (col : Fin 32 → Fp) (s : (Fin 8 → Fp) × List Fp) (rIdx : Nat) :
    (Fin 8 → Fp) × List Fp :=
  let cIdx : Fin 32 := ⟨(8 + rIdx) % 32, Nat.mod_lt _ (by decide)⟩
  let yVal := sbox7 (col cIdx + rcPhaseV2 1 cIdx.val)
  let st' := mi (fun i => if i.val = 0 then yVal else s.1 i)
  (st', (col cIdx - s.1 ⟨0, by decide⟩) :: s.2)

/-- Phase-1 constraints (`32` constraints, exact 1-to-1 mirror of `evalAirV2Spec` `p1`). -/
def whirM1Phase1Constraints (col : Fin 32 → Fp) (nxt : Fin 12 → Fp) : List Fp :=
  let y : Fin 32 → Fp := fun c => sbox7 (col c + rcPhaseV2 1 c.val)
  let st0 := me (fun i => y ⟨i.val, by omega⟩)
  let (stFin, p1MidRev) := (List.range 22).foldl (phase1Step col) (st0, [])
  p1MidRev.reverse ++
  ((List.finRange 8).map (fun j => nxt ⟨j.val, by omega⟩ - stFin j)) ++
  [ col ⟨30, by decide⟩, col ⟨31, by decide⟩ ]

/-- Phase-2 constraints (`28` constraints, exact 1-to-1 mirror of `evalAirV2Spec` `p2Cs`). -/
def whirM1Phase2Constraints (col : Fin 32 → Fp) (nxt : Fin 12 → Fp) : List Fp :=
  let y : Fin 32 → Fp := fun c => sbox7 (col c + rcPhaseV2 2 c.val)
  let mf0 := me (fun i => y ⟨i.val, by omega⟩)
  let mf1 := me (fun i => y ⟨8 + i.val, by omega⟩)
  let mf2 := me (fun i => y ⟨16 + i.val, by omega⟩)
  let mf3 := me (fun i => y ⟨24 + i.val, by omega⟩)
  ((List.finRange 8).map (fun j => col ⟨8 + j.val, by omega⟩ - mf0 j)) ++
  ((List.finRange 8).map (fun j => col ⟨16 + j.val, by omega⟩ - mf1 j)) ++
  ((List.finRange 8).map (fun j => col ⟨24 + j.val, by omega⟩ - mf2 j)) ++
  ((List.finRange 4).map (fun j => nxt ⟨8 + j.val, by omega⟩ - mf3 ⟨j.val, by omega⟩))

/-- Full 109-constraint list at `(slot, phase)` gated by `sel0, sel1, sel2`
    (exact 1-to-1 mirror of `CashVM.WhirD13V2Spec.evalAirV2Spec`). -/
def whirM1AirConstraints (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Fp) (nxt : Fin 12 → Fp)
    (root nf : Fin 4 → Fp) : List Fp :=
  let sel0 : Fp := if phase.val = 0 then 1 else 0
  let sel1 : Fp := if phase.val = 1 then 1 else 0
  let sel2 : Fp := if phase.val = 2 then 1 else 0
  (whirM1Phase0Constraints slot col nxt root nf).map (sel0 * ·) ++
  (whirM1Phase1Constraints col nxt).map (sel1 * ·) ++
  (whirM1Phase2Constraints col nxt).map (sel2 * ·)

theorem whirM1Phase0Constraints_length (slot : Fin 32) (col : Fin 32 → Fp) (nxt : Fin 12 → Fp)
    (root nf : Fin 4 → Fp) :
    (whirM1Phase0Constraints slot col nxt root nf).length = 49 := by
  simp [whirM1Phase0Constraints]

private theorem phase1Step_foldl_length (col : Fin 32 → Fp) :
    ∀ (l : List Nat) (st : Fin 8 → Fp) (acc : List Fp),
      (l.foldl (phase1Step col) (st, acc)).2.length = acc.length + l.length
  | [], _, _ => by simp
  | x :: xs, st, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [phase1Step_foldl_length col xs _ _]
    simp only [phase1Step, List.length_cons]; omega

theorem whirM1Phase1Constraints_length (col : Fin 32 → Fp) (nxt : Fin 12 → Fp) :
    (whirM1Phase1Constraints col nxt).length = 32 := by
  unfold whirM1Phase1Constraints
  simp only [List.length_append, List.length_reverse, List.length_map, List.length_finRange, List.length_cons, List.length_nil]
  rw [phase1Step_foldl_length]
  simp

theorem whirM1Phase2Constraints_length (col : Fin 32 → Fp) (nxt : Fin 12 → Fp) :
    (whirM1Phase2Constraints col nxt).length = 28 := by
  simp [whirM1Phase2Constraints]

/-- Exact total constraint count: `49 + 32 + 28 = 109` constraints. -/
theorem whirM1AirConstraints_length (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Fp)
    (nxt : Fin 12 → Fp) (root nf : Fin 4 → Fp) :
    (whirM1AirConstraints slot phase col nxt root nf).length = 109 := by
  unfold whirM1AirConstraints
  simp only [List.length_append, List.length_map,
             whirM1Phase0Constraints_length, whirM1Phase1Constraints_length, whirM1Phase2Constraints_length]

/-- Complete Horner `EVAL_AIR` evaluation on `(slot, phase)`. -/
def evalAirV2 (slot : Fin 32) (phase : Fin 3) (col : Fin 32 → Fp) (nxt : Fin 12 → Fp)
    (root nf : Fin 4 → Fp) (alpha : Fp) : Fp :=
  horner alpha (whirM1AirConstraints slot phase col nxt root nf)

/-- Next-row 12-column slice induced by `evalWhirShiftT` & `colWBeta` (`lo8 = cols 0..7`, `hi4 = cols 24..27`):
    - `(slot, 0) ↦ (slot, 1)`
    - `(slot, 1) ↦ (slot, 2)`
    - `(slot, 2) ↦ ((slot + 1) % 32, 0)`. -/
def m1NextRow (tr : Fin 3 → Fin 32 → Fin 32 → Fp) (phase : Fin 3) (slot : Fin 32) : Fin 12 → Fp :=
  let (nxtPh, nxtSl) : Fin 3 × Fin 32 :=
    match phase.val with
    | 0 => (⟨1, by decide⟩, slot)
    | 1 => (⟨2, by decide⟩, slot)
    | _ => (⟨0, by decide⟩, ⟨(slot.val + 1) % 32, Nat.mod_lt _ (by decide)⟩)
  fun i => if h : i.val < 8 then tr nxtPh nxtSl ⟨i.val, by omega⟩
           else tr nxtPh nxtSl ⟨16 + i.val, by omega⟩  -- `i ∈ 8..11 ↦ col ∈ 24..27`

/-- Full 109-constraint satisfaction across all 32 slots × 3 active phases (`96` active rows). -/
def WhirM1AirSatisfied (tr : Fin 3 → Fin 32 → Fin 32 → Fp) (root nf : Fin 4 → Fp) : Prop :=
  ∀ (slot : Fin 32) (phase : Fin 3),
    ∀ c ∈ whirM1AirConstraints slot phase (tr phase slot) (m1NextRow tr phase slot) root nf, c = 0

theorem evalAirV2_zero_of_satisfied (tr : Fin 3 → Fin 32 → Fin 32 → Fp) (root nf : Fin 4 → Fp)
    (hsat : WhirM1AirSatisfied tr root nf) (slot : Fin 32) (phase : Fin 3) (alpha : Fp) :
    evalAirV2 slot phase (tr phase slot) (m1NextRow tr phase slot) root nf alpha = 0 :=
  horner_all_zero alpha _ (hsat slot phase)

/-! ## 5. Unconditional Soundness Theorem (`AIR ⇒ M1`, Zero Gaps!) -/

/-- Extract phase-specific constraint satisfaction from `WhirM1AirSatisfied`. -/
private theorem phase0_zero_of_sat {tr : Fin 3 → Fin 32 → Fin 32 → Fp} {root nf : Fin 4 → Fp}
    (hsat : WhirM1AirSatisfied tr root nf) (slot : Fin 32) :
    ∀ c ∈ whirM1Phase0Constraints slot (tr ⟨0, by decide⟩ slot) (m1NextRow tr ⟨0, by decide⟩ slot) root nf, c = 0 := by
  intro c hc
  have h := hsat slot ⟨0, by decide⟩ (1 * c) (by
    unfold whirM1AirConstraints
    apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_map.mpr ⟨c, hc, rfl⟩)
  rwa [one_mul] at h

private theorem phase1_zero_of_sat {tr : Fin 3 → Fin 32 → Fin 32 → Fp} {root nf : Fin 4 → Fp}
    (hsat : WhirM1AirSatisfied tr root nf) (slot : Fin 32) :
    ∀ c ∈ whirM1Phase1Constraints (tr ⟨1, by decide⟩ slot) (m1NextRow tr ⟨1, by decide⟩ slot), c = 0 := by
  intro c hc
  have h := hsat slot ⟨1, by decide⟩ (1 * c) (by
    unfold whirM1AirConstraints
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨c, hc, rfl⟩)
  rwa [one_mul] at h

private theorem phase2_zero_of_sat {tr : Fin 3 → Fin 32 → Fin 32 → Fp} {root nf : Fin 4 → Fp}
    (hsat : WhirM1AirSatisfied tr root nf) (slot : Fin 32) :
    ∀ c ∈ whirM1Phase2Constraints (tr ⟨2, by decide⟩ slot) (m1NextRow tr ⟨2, by decide⟩ slot), c = 0 := by
  intro c hc
  have h := hsat slot ⟨2, by decide⟩ (1 * c) (by
    unfold whirM1AirConstraints
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨c, hc, rfl⟩)
  rwa [one_mul] at h

/-- Helper relating the 22-round Phase-1 fold to `internalRounds22`. -/
private theorem phase1_fold_eq_internalRounds :
    ∀ (k : Nat) (hk : k ≤ 22) (col : Fin 32 → Fp) (st : Fin 8 → Fp) (acc : List Fp),
      (∀ c ∈ ((List.range k).foldl (phase1Step col) (st, acc)).2, c = 0) →
      ((List.range k).foldl (phase1Step col) (st, acc)).1 =
        (List.range k).foldl (fun s rIdx => internalRound (RC_INT.getD rIdx 0) s) st ∧
      (∀ rIdx (hr : rIdx < k),
        col ⟨8 + rIdx, by omega⟩ =
          ((List.range rIdx).foldl (fun s j => internalRound (RC_INT.getD j 0) s) st) ⟨0, by decide⟩) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; exact ⟨rfl, fun _ hr => by omega⟩
  | succ k ih =>
    intro hk col st acc hzero
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hzero ⊢
    have hprevZero : ∀ c ∈ ((List.range k).foldl (phase1Step col) (st, acc)).2, c = 0 :=
      fun c hc => hzero c (List.mem_cons_of_mem _ hc)
    obtain ⟨hst_k, hcols_k⟩ := ih (by omega) col st acc hprevZero
    have hmod_k : (8 + k) % 32 = 8 + k := Nat.mod_eq_of_lt (by omega)
    have hfin_k : (⟨(8 + k) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨8 + k, by omega⟩ := Fin.ext hmod_k
    have hcur0 : col ⟨8 + k, by omega⟩ - ((List.range k).foldl (phase1Step col) (st, acc)).1 ⟨0, by decide⟩ = 0 := by
      have h := hzero _ (List.mem_cons_self ..)
      simpa only [phase1Step, hfin_k] using h
    have hcol_k : col ⟨8 + k, by omega⟩ =
        ((List.range k).foldl (fun s rIdx => internalRound (RC_INT.getD rIdx 0) s) st) ⟨0, by decide⟩ := by
      rw [← hst_k]; exact sub_eq_zero.mp hcur0
    have hrc_k : rcPhaseV2 1 (8 + k) = RC_INT.getD k 0 := by
      unfold rcPhaseV2
      simp only [show ¬ (8 + k < 8) by omega, show 8 + k < 30 by omega, ite_false, ite_true,
                 show 8 + k - 8 = k by omega]
    constructor
    · simp only [phase1Step, hfin_k, hmod_k]
      dsimp only
      rw [hst_k, hcol_k, hrc_k]; rfl
    · intro rIdx hr
      by_cases heq : rIdx = k
      · subst heq; exact hcol_k
      · exact hcols_k rIdx (by omega)

/-- **Per-Slot Poseidon2 Soundness Lemma:**
    For EVERY slot `s : Fin 32`, the Phase 0 + Phase 1 + Phase 2 constraints force the chained output
    `tr 0 ((s + 1) % 32)[24..27]` to equal `trunc4 (poseidon2Perm (meInv (tr 0 s)[0..7]))`! -/
theorem slot_computes_poseidon2
    (tr : Fin 3 → Fin 32 → Fin 32 → Fp) (root nf : Fin 4 → Fp)
    (hsat : WhirM1AirSatisfied tr root nf) (slot : Fin 32) :
    let sIn := meInv (fun i => tr ⟨0, by decide⟩ slot ⟨i.val, by omega⟩)
    let nxtSlot : Fin 32 := ⟨(slot.val + 1) % 32, Nat.mod_lt _ (by decide)⟩
    (fun j : Fin 4 => tr ⟨0, by decide⟩ nxtSlot ⟨24 + j.val, by omega⟩) =
      trunc4 (poseidon2Perm sIn) := by
  have hp0 := phase0_zero_of_sat hsat slot
  have hp1 := phase1_zero_of_sat hsat slot
  have hp2 := phase2_zero_of_sat hsat slot
  let sIn : Fin 8 → Fp := meInv (fun i => tr ⟨0, by decide⟩ slot ⟨i.val, by omega⟩)
  -- Phase 0: `col[0..7] = M_E · sIn` (by `me_meInv`!), then 3 initial external rounds
  have hs0 : (fun i : Fin 8 => tr ⟨0, by decide⟩ slot ⟨i.val, by omega⟩) = me sIn :=
    (me_meInv _).symm
  have hrc0_0 : ∀ i : Fin 8, rcPhaseV2 0 i.val = (RC_INIT.getD 0 #[]).getD i.val 0 := fun i => by
    simp [rcPhaseV2, i.isLt]
  have hrc0_1 : ∀ i : Fin 8, rcPhaseV2 0 (8 + i.val) = (RC_INIT.getD 1 #[]).getD i.val 0 := fun i => by
    unfold rcPhaseV2; simp [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega]
  have hrc0_2 : ∀ i : Fin 8, rcPhaseV2 0 (16 + i.val) = (RC_INIT.getD 2 #[]).getD i.val 0 := fun i => by
    unfold rcPhaseV2; simp [show ¬ (16 + i.val < 8) by omega, show ¬ (16 + i.val < 16) by omega,
                            show 16 + i.val < 24 by omega]
  have hs1 : (fun i : Fin 8 => tr ⟨0, by decide⟩ slot ⟨8 + i.val, by omega⟩) =
      externalRound (RC_INIT.getD 0 #[]) (me sIn) := by
    funext j
    have h := sub_eq_zero.mp (hp0 _ (by
      unfold whirM1Phase0Constraints
      repeat apply List.mem_append_left
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]; unfold externalRound
    exact congrArg (fun f => me f j) (funext fun i => by dsimp only; rw [hrc0_0 i, congrFun hs0 i])
  have hs2 : (fun i : Fin 8 => tr ⟨0, by decide⟩ slot ⟨16 + i.val, by omega⟩) =
      externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me sIn)) := by
    funext j
    have h := sub_eq_zero.mp (hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]
    exact congrArg (fun f => me f j) (funext fun i => by dsimp only; rw [hrc0_1 i, congrFun hs1 i])
  have hs3 : (fun i : Fin 8 => tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩) =
      externalRound (RC_INIT.getD 2 #[])
        (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me sIn))) := by
    funext j
    have h := sub_eq_zero.mp (hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    have hnxt : m1NextRow tr ⟨0, by decide⟩ slot ⟨j.val, by omega⟩ = tr ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ := by
      simp [m1NextRow, j.isLt]
    rw [← hnxt, h]
    exact congrArg (fun f => me f j) (funext fun i => by dsimp only; rw [hrc0_2 i, congrFun hs2 i])
  -- Phase 1: 4th initial external round + 22 internal partial rounds
  have hrc1_0 : ∀ i : Fin 8, rcPhaseV2 1 i.val = (RC_INIT.getD 3 #[]).getD i.val 0 := fun i => by
    simp [rcPhaseV2, i.isLt]
  have hst0_eq : me (fun i : Fin 8 => sbox7 (tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)) =
      externalRound (RC_INIT.getD 3 #[])
        (externalRound (RC_INIT.getD 2 #[])
          (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me sIn)))) := by
    unfold externalRound
    exact congrArg me (funext fun i => by rw [hrc1_0 i, congrFun hs3 i]; rfl)
  have hp1MidZero : ∀ c ∈ ((List.range 22).foldl (phase1Step (tr ⟨1, by decide⟩ slot))
      (me (fun i : Fin 8 => sbox7 (tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)), ([] : List Fp))).2,
      c = 0 := by
    intro c hc
    apply hp1; unfold whirM1Phase1Constraints
    apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_reverse.mpr hc
  have hfold1 := (phase1_fold_eq_internalRounds 22 (Nat.le_refl 22) (tr ⟨1, by decide⟩ slot) _ [] hp1MidZero).1
  have hs5 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨i.val, by omega⟩) =
      internalRounds22 (externalRound (RC_INIT.getD 3 #[])
        (externalRound (RC_INIT.getD 2 #[])
          (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me sIn))))) := by
    funext j
    have h := sub_eq_zero.mp (hp1 _ (by
      unfold whirM1Phase1Constraints
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    have h' : m1NextRow tr ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ =
        ((List.range 22).foldl (phase1Step (tr ⟨1, by decide⟩ slot))
          (me (fun i => sbox7 (tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)), ([] : List Fp))).1 j := h
    have hnxt : m1NextRow tr ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ = tr ⟨2, by decide⟩ slot ⟨j.val, by omega⟩ := by
      simp [m1NextRow, j.isLt]
    rw [← hnxt, h', hfold1, hst0_eq]; rfl
  -- Phase 2: 4 final external rounds + truncation into `nxt[8..11] = tr 0 ((slot + 1) % 32)[24..27]`
  have hrc2 : ∀ (r : Nat) (i : Fin 8), r < 4 →
      rcPhaseV2 2 (8 * r + i.val) = (RC_FINAL.getD r #[]).getD i.val 0 := fun r i _ => by
    unfold rcPhaseV2
    have hdiv : (8 * r + i.val) / 8 = r := by omega
    have hmod : (8 * r + i.val) % 8 = i.val := by omega
    rw [hdiv, hmod]
  have hs6 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩) =
      externalRound (RC_FINAL.getD 0 #[]) (fun i => tr ⟨2, by decide⟩ slot ⟨i.val, by omega⟩) := by
    funext j
    have h := sub_eq_zero.mp (hp2 _ (by
      unfold whirM1Phase2Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]; unfold externalRound
    exact congrArg (fun f => me f j) (funext fun i => by simpa using congrArg (fun x => sbox7 (tr ⟨2, by decide⟩ slot ⟨i.val, by omega⟩ + x)) (hrc2 0 i (by decide)))
  have hs7 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩) =
      externalRound (RC_FINAL.getD 1 #[]) (fun i => tr ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩) := by
    funext j
    have h := sub_eq_zero.mp (hp2 _ (by
      unfold whirM1Phase2Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]; unfold externalRound
    exact congrArg (fun f => me f j) (funext fun i => by simpa using congrArg (fun x => sbox7 (tr ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩ + x)) (hrc2 1 i (by decide)))
  have hs8 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨24 + i.val, by omega⟩) =
      externalRound (RC_FINAL.getD 2 #[]) (fun i => tr ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩) := by
    funext j
    have h := sub_eq_zero.mp (hp2 _ (by
      unfold whirM1Phase2Constraints
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]; unfold externalRound
    exact congrArg (fun f => me f j) (funext fun i => by simpa using congrArg (fun x => sbox7 (tr ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩ + x)) (hrc2 2 i (by decide)))
  funext j
  have h := sub_eq_zero.mp (hp2 _ (by
    unfold whirM1Phase2Constraints
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
  have hnxt : m1NextRow tr ⟨2, by decide⟩ slot ⟨8 + j.val, by omega⟩ =
      tr ⟨0, by decide⟩ ⟨(slot.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ ⟨24 + j.val, by omega⟩ := by
    simp only [m1NextRow, show ¬ (8 + j.val < 8) by omega, dite_false,
               show 16 + (8 + j.val) = 24 + j.val by omega]
  rw [← hnxt, h]
  unfold trunc4 poseidon2Perm
  rw [← hs5, ← hs6, ← hs7, ← hs8]
  unfold externalRound
  exact congrArg (fun f => me f ⟨j.val, by omega⟩) (funext fun i => by
    simpa using congrArg (fun x => sbox7 (tr ⟨2, by decide⟩ slot ⟨24 + i.val, by omega⟩ + x)) (hrc2 3 i (by decide)))

/-- **Unconditional Layer 3 Soundness Theorem for `whir-m1-d13-v2` (`AIR ⇒ M1`):**
    ANY 3×32×32 Goldilocks trace satisfying all 109 `whir-m1-d13-v2` AIR constraints for `(root, nf)`
    proves `M1Valid root nf` (explicitly extracting `nk`, `r`, 30 path bits `bits`, and 30 siblings `sibs`)!
    **ZERO extra hypotheses, ZERO under-constrained gaps!** -/
theorem air_satisfies_implies_m1_valid
    (root nf : Fin 4 → Fp)
    (tr : Fin 3 → Fin 32 → Fin 32 → Fp)
    (hsat : WhirM1AirSatisfied tr root nf) :
    M1Valid root nf := by
  let sIn : Fin 32 → Fin 8 → Fp := fun sl => meInv (fun i => tr ⟨0, by decide⟩ sl ⟨i.val, by omega⟩)
  -- Extract Phase-0 boundary and chaining facts for every slot
  have hBitBool : ∀ sl : Fin 32, tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 0 ∨ tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 1 := by
    intro sl
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right; exact List.mem_cons_self ..)
    exact (bool_constraint_iff _).mp h
  have hBit01 : ∀ sl : Fin 32, (sl.val = 0 ∨ sl.val = 1) → tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 0 := by
    intro sl hsl
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hsl with h0 | h1
    · simp only [h0, ite_true, show ¬ (0 = 1) by decide, ite_false, add_zero, one_mul] at h; exact h
    · simp only [h1, ite_true, show ¬ (1 = 0) by decide, ite_false, zero_add, one_mul] at h; exact h
  have hSlot0_iv : ∀ k : Fin 4, sIn ⟨0, by decide⟩ ⟨4 + k.val, by omega⟩ = IV_NF k := by
    intro k
    have hp0 := phase0_zero_of_sat hsat ⟨0, by decide⟩
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)
    simp only [ite_true, one_mul] at h; exact sub_eq_zero.mp h
  have hSlot0_root : ∀ j : Fin 4, tr ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨24 + j.val, by omega⟩ = root j := by
    intro j
    have hp0 := phase0_zero_of_sat hsat ⟨0, by decide⟩
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [ite_true, one_mul] at h; exact sub_eq_zero.mp h
  have hSlot1_nf : ∀ j : Fin 4, tr ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨24 + j.val, by omega⟩ = nf j := by
    intro j
    have hp0 := phase0_zero_of_sat hsat ⟨1, by decide⟩
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [ite_true, one_mul] at h; exact sub_eq_zero.mp h
  have hChain0 : ∀ (sl : Fin 32), sl.val ≠ 0 → tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 0 →
      ∀ j : Fin 4, sIn sl ⟨j.val, by omega⟩ = tr ⟨0, by decide⟩ sl ⟨24 + j.val, by omega⟩ := by
    intro sl hsl hbit j
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [hsl, ite_false, sub_zero, hbit, mul_one, one_mul] at h
    exact sub_eq_zero.mp h
  have hChain1 : ∀ (sl : Fin 32), sl.val ≠ 0 → tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 1 →
      ∀ j : Fin 4, sIn sl ⟨4 + j.val, by omega⟩ = tr ⟨0, by decide⟩ sl ⟨24 + j.val, by omega⟩ := by
    intro sl hsl hbit j
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [hsl, ite_false, sub_zero, hbit, mul_one, one_mul] at h
    exact sub_eq_zero.mp h
  -- Construct the explicit M1 witness `(nk, r, bits, sibs)` from `sIn` and `bit`!
  let nk : Fin 4 → Fp := fun j => sIn ⟨0, by decide⟩ ⟨j.val, by omega⟩
  let r  : Fin 4 → Fp := fun j => sIn ⟨1, by decide⟩ ⟨4 + j.val, by omega⟩
  let bits : Fin 30 → Bool := fun k => tr ⟨0, by decide⟩ ⟨k.val + 2, by omega⟩ ⟨28, by decide⟩ == 1
  let sibs : Fin 30 → Fin 4 → Fp := fun k j =>
    if bits k then sIn ⟨k.val + 2, by omega⟩ ⟨j.val, by omega⟩
    else sIn ⟨k.val + 2, by omega⟩ ⟨4 + j.val, by omega⟩
  refine ⟨nk, r, bits, sibs, ?_, ?_⟩
  · -- 1. `nf = trunc4 (poseidon2Perm (concat4 nk IV_NF))`
    have hsIn0 : sIn ⟨0, by decide⟩ = concat4 nk IV_NF := by
      funext i
      by_cases hi : i.val < 4
      · simp [concat4, hi, nk]
      · simp only [concat4, hi, dite_false]
        have hilt : i.val < 8 := i.isLt
        have heq : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h := hSlot0_iv ⟨i.val - 4, by omega⟩
        rwa [← heq] at h
    have hslot0 := slot_computes_poseidon2 tr root nf hsat ⟨0, by decide⟩
    funext j
    rw [← hSlot1_nf j, ← hsIn0]
    exact congrFun hslot0 j
  · -- 2. Induction on `k ≤ 30`: `merkleClimb (compressH nf r) bits sibs k = tr 0 ((k + 2) % 32)[24..27]`
    have hclimb : ∀ (k : Nat) (hk : k ≤ 30),
        merkleClimb (compressH nf r) bits sibs k hk =
          fun j : Fin 4 => tr ⟨0, by decide⟩ ⟨(k + 2) % 32, Nat.mod_lt _ (by decide)⟩ ⟨24 + j.val, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        have hsIn1 : sIn ⟨1, by decide⟩ = concat4 nf r := by
          funext i
          by_cases hi : i.val < 4
          · simp only [concat4, hi, dite_true]
            have hbit1 := hBit01 ⟨1, by decide⟩ (Or.inr rfl)
            have hc := hChain0 ⟨1, by decide⟩ (by decide) hbit1 ⟨i.val, hi⟩
            rw [hSlot1_nf ⟨i.val, hi⟩] at hc
            exact hc
          · simp only [concat4, hi, dite_false, r]
            have hilt : i.val < 8 := i.isLt
            congr 1; exact Fin.ext (by dsimp only; omega)
        have hslot1 := slot_computes_poseidon2 tr root nf hsat ⟨1, by decide⟩
        unfold merkleClimb compressH
        rw [← hsIn1]; exact hslot1.symm
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        let sl : Fin 32 := ⟨k + 2, by omega⟩
        have hmodPrev : (k + 2) % 32 = k + 2 := Nat.mod_eq_of_lt (by omega)
        have hprev' : merkleClimb (compressH nf r) bits sibs k (by omega) =
            fun j : Fin 4 => tr ⟨0, by decide⟩ sl ⟨24 + j.val, by omega⟩ := by
          rw [hprev]; funext j; simp [sl, hmodPrev]
        have hsIn_sl : sIn sl = swap4 (bits ⟨k, hk⟩) (merkleClimb (compressH nf r) bits sibs k (by omega)) (sibs ⟨k, hk⟩) := by
          rw [hprev']
          funext i
          have hilt : i.val < 8 := i.isLt
          rcases hBitBool sl with hb0 | hb1
          · have hbf : bits ⟨k, hk⟩ = false := by
              simp only [bits, sl, hb0]; decide
            simp only [swap4, hbf, Bool.false_eq_true, ite_false, concat4, sibs]
            by_cases hi : i.val < 4
            · simp only [hi, dite_true]
              exact hChain0 sl (by simp [sl]) hb0 ⟨i.val, hi⟩
            · simp only [hi, dite_false]
              dsimp only [sl]
              congr 1; exact Fin.ext (by dsimp only; omega)
          · have hbt : bits ⟨k, hk⟩ = true := by
              simp only [bits, sl, hb1]; decide
            simp only [swap4, hbt, ite_true, concat4, sibs]
            by_cases hi : i.val < 4
            · simp only [hi, dite_true, sl]
            · simp only [hi, dite_false]
              have heq : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by dsimp only; omega)
              have h := hChain1 sl (by simp [sl]) hb1 ⟨i.val - 4, by omega⟩
              rwa [← heq] at h
        have hslot_sl := slot_computes_poseidon2 tr root nf hsat sl
        simp only [merkleClimb]
        rw [← hsIn_sl]
        have hmodEq : (sl.val + 1) % 32 = (k + 1 + 2) % 32 := by simp [sl, Nat.add_assoc]
        funext j
        have h := (congrFun hslot_sl j).symm
        simpa only [hmodEq] using h
    have h30 := hclimb 30 (Nat.le_refl 30)
    rw [h30]
    funext j
    exact hSlot0_root j

/-- Specialization to shipped `whir-m1-d13-v2`'s hardcoded `ROOT_T0`. -/
theorem air_satisfies_implies_m1_valid_t0
    (nf : Fin 4 → Fp)
    (tr : Fin 3 → Fin 32 → Fin 32 → Fp)
    (hsat : WhirM1AirSatisfied tr ROOT_T0 nf) :
    M1Valid ROOT_T0 nf :=
  air_satisfies_implies_m1_valid ROOT_T0 nf tr hsat

/-! ## 6. Completeness (`M1 ⇒ AIR`) & Zero-Under-Constrained-Cells Uniqueness -/

/-- Deterministically compute the input 8-lane state `sIn` for slot `s ∈ {0..31}` from an M1 witness. -/
def slotInput (nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) : Fin 8 → Fp :=
  if slot.val = 0 then concat4 nk IV_NF
  else if slot.val = 1 then concat4 nf r
  else
    have hk : slot.val - 2 < 30 := by have := slot.isLt; omega
    swap4 (bits ⟨slot.val - 2, hk⟩) (merkleClimb (compressH nf r) bits sibs (slot.val - 2) (by omega)) (sibs ⟨slot.val - 2, hk⟩)

/-- Deterministically compute the previous-slot output `col[24..27]` at Phase 0 of slot `s`. -/
def slotPrevOut (root nf r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) : Fin 4 → Fp :=
  if slot.val = 0 then root
  else if slot.val = 1 then nf
  else
    have hk : slot.val - 2 ≤ 30 := by have := slot.isLt; omega
    merkleClimb (compressH nf r) bits sibs (slot.val - 2) hk

/-- Deterministically compute the bit `col[28]` at Phase 0 of slot `s`. -/
def slotBit (bits : Fin 30 → Bool) (slot : Fin 32) : Fp :=
  if slot.val = 0 then 0
  else if slot.val = 1 then 0
  else
    have hk : slot.val - 2 < 30 := by have := slot.isLt; omega
    ofBool (bits ⟨slot.val - 2, hk⟩)

/-- Deterministically construct the entire `3 × 32 × 32` (`3,072`-cell) active trace for `whir-m1-d13-v2`. -/
def buildM1Trace (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp) :
    Fin 3 → Fin 32 → Fin 32 → Fp := fun phase slot =>
  let sIn := slotInput nf nk r bits sibs slot
  let s0  := me sIn
  let s1  := externalRound (RC_INIT.getD 0 #[]) s0
  let s2  := externalRound (RC_INIT.getD 1 #[]) s1
  let s3  := externalRound (RC_INIT.getD 2 #[]) s2
  let s4  := externalRound (RC_INIT.getD 3 #[]) s3
  let s5  := internalRounds22 s4
  let s6  := externalRound (RC_FINAL.getD 0 #[]) s5
  let s7  := externalRound (RC_FINAL.getD 1 #[]) s6
  let s8  := externalRound (RC_FINAL.getD 2 #[]) s7
  let pOut := slotPrevOut root nf r bits sibs slot
  let bit := slotBit bits slot
  match phase.val with
  | 0 => fun c =>
    if h0 : c.val < 8 then s0 ⟨c.val, h0⟩
    else if h1 : c.val < 16 then s1 ⟨c.val - 8, by omega⟩
    else if h2 : c.val < 24 then s2 ⟨c.val - 16, by omega⟩
    else if h3 : c.val < 28 then pOut ⟨c.val - 24, by omega⟩
    else if c.val = 28 then bit
    else 0
  | 1 => fun c =>
    if h0 : c.val < 8 then s3 ⟨c.val, h0⟩
    else if h1 : c.val < 30 then
      let stR := (List.range (c.val - 8)).foldl (fun s j => internalRound (RC_INT.getD j 0) s) s4
      stR ⟨0, by decide⟩
    else 0
  | _ => fun c =>
    if h0 : c.val < 8 then s5 ⟨c.val, h0⟩
    else if h1 : c.val < 16 then s6 ⟨c.val - 8, by omega⟩
    else if h2 : c.val < 24 then s7 ⟨c.val - 16, by omega⟩
    else s8 ⟨c.val - 24, by omega⟩

/-- Helper: running the Phase-1 fold on `buildM1Trace` produces all 0 mid-constraints and `stFin = internalRounds22 s4`. -/
private theorem merkleClimb_congr_k (leaf : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    {k1 k2 : Nat} (h1 : k1 ≤ 30) (h2 : k2 ≤ 30) (heq : k1 = k2) :
    merkleClimb leaf bits sibs k1 h1 = merkleClimb leaf bits sibs k2 h2 := by
  subst heq; rfl

private theorem phase1_fold_complete (s4 : Fin 8 → Fp) (col : Fin 32 → Fp)
    (hcol : ∀ rIdx (hr : rIdx < 22),
      col ⟨8 + rIdx, by omega⟩ =
        ((List.range rIdx).foldl (fun s j => internalRound (RC_INT.getD j 0) s) s4) ⟨0, by decide⟩) :
    ∀ k, k ≤ 22 →
      ((List.range k).foldl (phase1Step col) (s4, ([] : List Fp))).1 =
        (List.range k).foldl (fun s j => internalRound (RC_INT.getD j 0) s) s4 ∧
      ∀ c ∈ ((List.range k).foldl (phase1Step col) (s4, ([] : List Fp))).2, c = 0 := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun _ hc => by simp at hc⟩
  | succ k ih =>
    intro hk
    obtain ⟨hst_k, hacc_k⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrc : rcPhaseV2 1 (8 + k) = RC_INT.getD k 0 := by
      unfold rcPhaseV2
      simp only [show ¬ (8 + k < 8) by omega, show 8 + k < 30 by omega, ite_false, ite_true,
                 show 8 + k - 8 = k by omega]
    have hmod_k : (8 + k) % 32 = 8 + k := Nat.mod_eq_of_lt (by omega)
    have hfin_k : (⟨(8 + k) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨8 + k, by omega⟩ :=
      Fin.ext hmod_k
    have hc_k := hcol k hk
    constructor
    · simp only [phase1Step, hfin_k, hmod_k]
      dsimp only
      rw [hst_k, hc_k, hrc]; rfl
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · simp only [phase1Step, hfin_k]
        rw [hst_k, hc_k, sub_self]
      · exact hacc_k c hmem

-- Clean 1-line projection lemmas for `buildM1Trace` so completeness never unfolds `poseidon2Perm`
private theorem buildM1_p0_0 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨i.val, by omega⟩ =
      me (slotInput nf nk r bits sibs slot) i := by
  unfold buildM1Trace; dsimp only; simp only [i.isLt, dite_true]

private theorem buildM1_p0_8 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨8 + i.val, by omega⟩ =
      externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)) i := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, dite_false, dite_true,
             show 8 + i.val - 8 = i.val by omega]

private theorem buildM1_p0_16 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨16 + i.val, by omega⟩ =
      externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot))) i := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (16 + i.val < 8) by omega, show ¬ (16 + i.val < 16) by omega, show 16 + i.val < 24 by omega,
             dite_false, dite_true, show 16 + i.val - 16 = i.val by omega]

private theorem buildM1_p0_24 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (j : Fin 4) :
    buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨24 + j.val, by omega⟩ =
      slotPrevOut root nf r bits sibs slot j := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (24 + j.val < 8) by omega, show ¬ (24 + j.val < 16) by omega,
             show ¬ (24 + j.val < 24) by omega, show 24 + j.val < 28 by omega,
             dite_false, dite_true, show 24 + j.val - 24 = j.val by omega]

private theorem buildM1_p0_28 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) :
    buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨28, by decide⟩ =
      slotBit bits slot := by
  unfold buildM1Trace; dsimp only; rfl

private theorem buildM1_p0_zero (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (c : Fin 32) (hc : 29 ≤ c.val) :
    buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot c = 0 := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (c.val < 8) by omega, show ¬ (c.val < 16) by omega, show ¬ (c.val < 24) by omega,
             show ¬ (c.val < 28) by omega, show c.val ≠ 28 by omega, dite_false, ite_false]

private theorem buildM1_p1_0 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ =
      externalRound (RC_INIT.getD 2 #[])
        (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)))) i := by
  unfold buildM1Trace; dsimp only; simp only [i.isLt, dite_true]

private theorem buildM1_p1_mid (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (rIdx : Nat) (hr : rIdx < 22) :
    buildM1Trace root nf nk r bits sibs ⟨1, by decide⟩ slot ⟨8 + rIdx, by omega⟩ =
      ((List.range rIdx).foldl (fun s j => internalRound (RC_INT.getD j 0) s)
        (externalRound (RC_INIT.getD 3 #[])
          (externalRound (RC_INIT.getD 2 #[])
            (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot))))))) ⟨0, by decide⟩ := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (8 + rIdx < 8) by omega, show 8 + rIdx < 30 by omega,
             dite_false, dite_true, show 8 + rIdx - 8 = rIdx by omega]

private theorem buildM1_p1_zero (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (c : Fin 32) (hc : 30 ≤ c.val) :
    buildM1Trace root nf nk r bits sibs ⟨1, by decide⟩ slot c = 0 := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (c.val < 8) by omega, show ¬ (c.val < 30) by omega, dite_false]

private theorem buildM1_p2_0 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨2, by decide⟩ slot ⟨i.val, by omega⟩ =
      internalRounds22 (externalRound (RC_INIT.getD 3 #[])
        (externalRound (RC_INIT.getD 2 #[])
          (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)))))) i := by
  unfold buildM1Trace; dsimp only; simp only [i.isLt, dite_true]

private theorem buildM1_p2_8 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩ =
      externalRound (RC_FINAL.getD 0 #[])
        (internalRounds22 (externalRound (RC_INIT.getD 3 #[])
          (externalRound (RC_INIT.getD 2 #[])
            (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot))))))) i := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, dite_false, dite_true,
             show 8 + i.val - 8 = i.val by omega]

private theorem buildM1_p2_16 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩ =
      externalRound (RC_FINAL.getD 1 #[])
        (externalRound (RC_FINAL.getD 0 #[])
          (internalRounds22 (externalRound (RC_INIT.getD 3 #[])
            (externalRound (RC_INIT.getD 2 #[])
              (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)))))))) i := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (16 + i.val < 8) by omega, show ¬ (16 + i.val < 16) by omega, show 16 + i.val < 24 by omega,
             dite_false, dite_true, show 16 + i.val - 16 = i.val by omega]

private theorem buildM1_p2_24 (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (slot : Fin 32) (i : Fin 8) :
    buildM1Trace root nf nk r bits sibs ⟨2, by decide⟩ slot ⟨24 + i.val, by omega⟩ =
      externalRound (RC_FINAL.getD 2 #[])
        (externalRound (RC_FINAL.getD 1 #[])
          (externalRound (RC_FINAL.getD 0 #[])
            (internalRounds22 (externalRound (RC_INIT.getD 3 #[])
              (externalRound (RC_INIT.getD 2 #[])
                (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot))))))))) i := by
  unfold buildM1Trace; dsimp only
  simp only [show ¬ (24 + i.val < 8) by omega, show ¬ (24 + i.val < 16) by omega, show ¬ (24 + i.val < 24) by omega,
             dite_false, show 24 + i.val - 24 = i.val by omega]

/-- **Completeness Theorem for `whir-m1-d13-v2` (`M1 ⇒ AIR`):**
    Every valid M1 witness `(nk, r, bits, sibs)` satisfying `M1Relation root nf nk r bits sibs`
    constructively yields `buildM1Trace root nf nk r bits sibs` satisfying ALL 109 `whir-m1-d13-v2`
    AIR constraints across all 32 slots × 3 active phases! -/
theorem m1_witness_satisfies_air
    (root nf nk r : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (hrel : M1Relation root nf nk r bits sibs) :
    WhirM1AirSatisfied (buildM1Trace root nf nk r bits sibs) root nf := by
  rcases hrel with ⟨hnf, hroot⟩
  intro slot phase c hc
  unfold whirM1AirConstraints at hc
  dsimp only at hc
  have hrc0_0 : ∀ i : Fin 8, rcPhaseV2 0 i.val = (RC_INIT.getD 0 #[]).getD i.val 0 := fun i => by simp [rcPhaseV2, i.isLt]
  have hrc0_1 : ∀ i : Fin 8, rcPhaseV2 0 (8 + i.val) = (RC_INIT.getD 1 #[]).getD i.val 0 := fun i => by
    unfold rcPhaseV2; simp [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega]
  have hrc0_2 : ∀ i : Fin 8, rcPhaseV2 0 (16 + i.val) = (RC_INIT.getD 2 #[]).getD i.val 0 := fun i => by
    unfold rcPhaseV2; simp [show ¬ (16 + i.val < 8) by omega, show ¬ (16 + i.val < 16) by omega, show 16 + i.val < 24 by omega]
  have hrc1_0 : ∀ i : Fin 8, rcPhaseV2 1 i.val = (RC_INIT.getD 3 #[]).getD i.val 0 := fun i => by simp [rcPhaseV2, i.isLt]
  have hrc2 : ∀ (rIdx : Nat) (i : Fin 8), rIdx < 4 →
      rcPhaseV2 2 (8 * rIdx + i.val) = (RC_FINAL.getD rIdx #[]).getD i.val 0 := fun rIdx i _ => by
    unfold rcPhaseV2
    rw [show (8 * rIdx + i.val) / 8 = rIdx by omega, show (8 * rIdx + i.val) % 8 = i.val by omega]
  rcases phase with ⟨p, hp⟩
  have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp3 with rfl | rfl | rfl
  · -- Phase 0
    simp only [ite_true, show ¬ (0 = 1) by decide, show ¬ (0 = 2) by decide, ite_false,
               List.mem_append, List.mem_map] at hc
    rcases hc with (⟨x, hx, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, _, rfl⟩
    · rw [one_mul]
      have hsIn_rec : meInv (fun i => buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨i.val, by omega⟩) =
          slotInput nf nk r bits sibs slot := by
        have h : (fun i : Fin 8 => buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ slot ⟨i.val, by omega⟩) =
            me (slotInput nf nk r bits sibs slot) := funext (buildM1_p0_0 root nf nk r bits sibs slot)
        rw [h, meInv_me]
      unfold whirM1Phase0Constraints at hx
      dsimp only at hx
      rw [hsIn_rec] at hx
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (((((((((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | (rfl | rfl)) | ⟨k, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | (rfl | rfl | rfl))
      · -- col[8+j] - meY0[j] = 0
        rw [buildM1_p0_8]
        apply sub_eq_zero.mpr
        exact congrArg (fun f => me f j) (funext fun i => by rw [buildM1_p0_0, hrc0_0 i])
      · -- col[16+j] - meY1[j] = 0
        rw [buildM1_p0_16]
        apply sub_eq_zero.mpr
        exact congrArg (fun f => me f j) (funext fun i => by rw [buildM1_p0_8, hrc0_1 i])
      · -- nxt[j] - meY2[j] = 0
        have hnxt : m1NextRow (buildM1Trace root nf nk r bits sibs) ⟨0, by decide⟩ slot ⟨j.val, by omega⟩ =
            buildM1Trace root nf nk r bits sibs ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ := by
          simp [m1NextRow, j.isLt]
        rw [hnxt, buildM1_p1_0]
        apply sub_eq_zero.mpr
        exact congrArg (fun f => me f j) (funext fun i => by rw [buildM1_p0_16, hrc0_2 i])
      · -- g0 * (sIn[j] - col[24+j]) = 0
        rw [buildM1_p0_24, buildM1_p0_28]
        have hsc : slot.val = 0 ∨ slot.val = 1 ∨ 2 ≤ slot.val := by omega
        rcases hsc with hs | hs | hs
        · simp [hs, sub_self, zero_mul]
        · simp only [hs, show ¬ (1 = 0) by decide, ite_false, ite_true, sub_zero,
                     slotInput, slotPrevOut, slotBit, concat4, j.isLt, dite_true, sub_self, mul_zero]
        · have hk : slot.val - 2 < 30 := by have := slot.isLt; omega
          have hne0 : slot.val ≠ 0 := by omega
          have hne1 : slot.val ≠ 1 := by omega
          cases hbk : bits ⟨slot.val - 2, hk⟩
          · simp only [hne0, hne1, ite_false, sub_zero, slotInput, slotPrevOut, slotBit, swap4, hbk,
                       Bool.false_eq_true, ofBool, concat4, j.isLt, dite_true, sub_self, mul_zero]
          · simp only [hne0, hne1, ite_false, slotBit, hbk, ofBool, ite_true, sub_self, mul_zero, zero_mul]
      · -- g1 * (sIn[4+j] - col[24+j]) = 0
        rw [buildM1_p0_24, buildM1_p0_28]
        have hsc : slot.val = 0 ∨ slot.val = 1 ∨ 2 ≤ slot.val := by omega
        rcases hsc with hs | hs | hs
        · simp [hs, sub_self, zero_mul]
        · simp [hs, slotBit, mul_zero, zero_mul]
        · have hk : slot.val - 2 < 30 := by have := slot.isLt; omega
          have hne0 : slot.val ≠ 0 := by omega
          have hne1 : slot.val ≠ 1 := by omega
          cases hbk : bits ⟨slot.val - 2, hk⟩
          · simp [hne0, hne1, slotBit, hbk, ofBool, mul_zero, zero_mul]
          · simp only [hne0, hne1, ite_false, sub_zero, slotInput, slotPrevOut, slotBit, swap4, hbk,
                       ite_true, ofBool, concat4, show ¬ (4 + j.val < 4) by omega, dite_false,
                       show 4 + j.val - 4 = j.val by omega, sub_self, mul_zero]
      · -- bit * (bit - 1) = 0
        rw [buildM1_p0_28]
        have hsc : slot.val = 0 ∨ slot.val = 1 ∨ 2 ≤ slot.val := by omega
        rcases hsc with hs | hs | hs
        · simp [hs, slotBit, zero_mul]
        · simp [hs, slotBit, zero_mul]
        · have hne0 : slot.val ≠ 0 := by omega
          have hne1 : slot.val ≠ 1 := by omega
          simp only [slotBit, hne0, hne1, ite_false]
          exact ofBool_bool _
      · -- (isSlot0 + isSlot1) * bit = 0
        rw [buildM1_p0_28]
        have hsc : slot.val = 0 ∨ slot.val = 1 ∨ 2 ≤ slot.val := by omega
        rcases hsc with hs | hs | hs
        · simp [hs, slotBit, mul_zero]
        · simp [hs, slotBit, mul_zero]
        · simp [show slot.val ≠ 0 by omega, show slot.val ≠ 1 by omega, add_zero, zero_mul]
      · -- isSlot0 * (sIn[4+k] - IV_NF[k]) = 0
        by_cases hs : slot.val = 0
        · simp [slotInput, hs, concat4, show ¬ (4 + k.val < 4) by omega, show 4 + k.val - 4 = k.val by omega, sub_self, mul_zero]
        · simp [hs, zero_mul]
      · -- isSlot0 * (col[24+j] - root[j]) = 0
        rw [buildM1_p0_24]
        by_cases hs : slot.val = 0
        · simp [hs, slotPrevOut, sub_self, mul_zero]
        · simp [hs, zero_mul]
      · -- isSlot1 * (col[24+j] - nf[j]) = 0
        rw [buildM1_p0_24]
        by_cases hs : slot.val = 1
        · simp [hs, slotPrevOut, sub_self, mul_zero]
        · simp [hs, zero_mul]
      · exact buildM1_p0_zero root nf nk r bits sibs slot ⟨29, by decide⟩ (by decide)
      · exact buildM1_p0_zero root nf nk r bits sibs slot ⟨30, by decide⟩ (by decide)
      · exact buildM1_p0_zero root nf nk r bits sibs slot ⟨31, by decide⟩ (by decide)
    · exact zero_mul _
    · exact zero_mul _
  · -- Phase 1
    simp only [ite_true, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ite_false,
               List.mem_append, List.mem_map] at hc
    rcases hc with (⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, _, rfl⟩
    · exact zero_mul _
    · rw [one_mul]
      let s4 := externalRound (RC_INIT.getD 3 #[])
                  (externalRound (RC_INIT.getD 2 #[])
                    (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)))))
      have hst0 : me (fun i : Fin 8 => sbox7 (buildM1Trace root nf nk r bits sibs ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)) = s4 :=
        congrArg me (funext fun i => by rw [buildM1_p1_0, hrc1_0 i])
      obtain ⟨hfin, hmid0⟩ := phase1_fold_complete s4 (buildM1Trace root nf nk r bits sibs ⟨1, by decide⟩ slot)
        (buildM1_p1_mid root nf nk r bits sibs slot) 22 (Nat.le_refl 22)
      unfold whirM1Phase1Constraints at hx
      dsimp only at hx
      rw [hst0] at hx
      simp only [List.mem_append, List.mem_reverse, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (hmid | ⟨j, _, rfl⟩) | (rfl | rfl)
      · exact hmid0 x hmid
      · rw [hfin]
        have hnxt : m1NextRow (buildM1Trace root nf nk r bits sibs) ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ =
            internalRounds22 s4 j := by
          have hm : m1NextRow (buildM1Trace root nf nk r bits sibs) ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ =
              buildM1Trace root nf nk r bits sibs ⟨2, by decide⟩ slot ⟨j.val, by omega⟩ := by
            simp [m1NextRow, j.isLt]
          rw [hm, buildM1_p2_0]
        rw [hnxt]; exact sub_self _
      · exact buildM1_p1_zero root nf nk r bits sibs slot ⟨30, by decide⟩ (by decide)
      · exact buildM1_p1_zero root nf nk r bits sibs slot ⟨31, by decide⟩ (by decide)
    · exact zero_mul _
  · -- Phase 2
    simp only [ite_true, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ite_false,
               List.mem_append, List.mem_map] at hc
    rcases hc with (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨x, hx, rfl⟩
    · exact zero_mul _
    · exact zero_mul _
    · rw [one_mul]
      let sIn := slotInput nf nk r bits sibs slot
      let s5 := internalRounds22 (externalRound (RC_INIT.getD 3 #[])
                  (externalRound (RC_INIT.getD 2 #[])
                    (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me sIn)))))
      let s6 := externalRound (RC_FINAL.getD 0 #[]) s5
      let s7 := externalRound (RC_FINAL.getD 1 #[]) s6
      let s8 := externalRound (RC_FINAL.getD 2 #[]) s7
      unfold whirM1Phase2Constraints at hx
      dsimp only at hx
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
      · -- col[8+j] - mf0[j] = 0
        rw [buildM1_p2_8]
        apply sub_eq_zero.mpr
        exact congrArg (fun f => me f j) (funext fun i => by
          rw [buildM1_p2_0]; simpa using congrArg (fun v => sbox7 (s5 i + v)) (hrc2 0 i (by decide)).symm)
      · -- col[16+j] - mf1[j] = 0
        rw [buildM1_p2_16]
        apply sub_eq_zero.mpr
        exact congrArg (fun f => me f j) (funext fun i => by
          rw [buildM1_p2_8]; simpa using congrArg (fun v => sbox7 (s6 i + v)) (hrc2 1 i (by decide)).symm)
      · -- col[24+j] - mf2[j] = 0
        rw [buildM1_p2_24]
        apply sub_eq_zero.mpr
        exact congrArg (fun f => me f j) (funext fun i => by
          rw [buildM1_p2_16]; simpa using congrArg (fun v => sbox7 (s7 i + v)) (hrc2 2 i (by decide)).symm)
      · -- nxt[8+j] - mf3[j] = 0
        have hmf3 : me (fun i : Fin 8 => sbox7 (buildM1Trace root nf nk r bits sibs ⟨2, by decide⟩ slot ⟨24 + i.val, by omega⟩ + rcPhaseV2 2 (24 + i.val))) =
            poseidon2Perm sIn := by
          have hStep : poseidon2Perm sIn = externalRound (RC_FINAL.getD 3 #[]) s8 := rfl
          rw [hStep]
          exact congrArg me (funext fun i => by
            rw [buildM1_p2_24]; simpa using congrArg (fun v => sbox7 (s8 i + v)) (hrc2 3 i (by decide)))
        rw [hmf3]
        have hnxt : m1NextRow (buildM1Trace root nf nk r bits sibs) ⟨2, by decide⟩ slot ⟨8 + j.val, by omega⟩ =
            slotPrevOut root nf r bits sibs ⟨(slot.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ j := by
          have hm : m1NextRow (buildM1Trace root nf nk r bits sibs) ⟨2, by decide⟩ slot ⟨8 + j.val, by omega⟩ =
              buildM1Trace root nf nk r bits sibs ⟨0, by decide⟩ ⟨(slot.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ ⟨24 + j.val, by omega⟩ := by
            simp only [m1NextRow, show ¬ (8 + j.val < 8) by omega, dite_false, show 16 + (8 + j.val) = 24 + j.val by omega]
          rw [hm, buildM1_p0_24]
        rw [hnxt]
        have hcases : slot.val = 0 ∨ slot.val = 1 ∨ (2 ≤ slot.val ∧ slot.val ≤ 30) ∨ slot.val = 31 := by omega
        rcases hcases with hs0 | hs1 | ⟨hs2, hs30⟩ | hs31
        · have hsIn0 : sIn = concat4 nk IV_NF := by simp [sIn, slotInput, hs0]
          have hmod1 : (slot.val + 1) % 32 = 1 := by omega
          simp only [slotPrevOut, hmod1, show ¬ (1 = 0) by decide, ite_false, ite_true, hsIn0]
          rw [hnf]; exact sub_self _
        · have hsIn1 : sIn = concat4 nf r := by simp [sIn, slotInput, hs1]
          have hmod2 : (slot.val + 1) % 32 = 2 := by omega
          simp only [slotPrevOut, hmod2, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ite_false,
                     hsIn1, merkleClimb, compressH, trunc4, sub_self]
        · let k := slot.val - 2
          have hne0 : slot.val ≠ 0 := by omega
          have hne1 : slot.val ≠ 1 := by omega
          have hmod_ne0 : (slot.val + 1) % 32 ≠ 0 := by omega
          have hmod_ne1 : (slot.val + 1) % 32 ≠ 1 := by omega
          have hsub : (slot.val + 1) % 32 - 2 = k + 1 := by omega
          have hsIn_k : sIn = swap4 (bits ⟨k, by omega⟩) (merkleClimb (compressH nf r) bits sibs k (by omega)) (sibs ⟨k, by omega⟩) := by
            simp [sIn, slotInput, hne0, hne1, k]
          simp only [slotPrevOut, hmod_ne0, hmod_ne1, ite_false, hsub, merkleClimb, hsIn_k, trunc4, sub_self]
        · have hmod0 : (slot.val + 1) % 32 = 0 := by omega
          have hsIn31 : sIn = swap4 (bits ⟨29, by decide⟩) (merkleClimb (compressH nf r) bits sibs 29 (by decide)) (sibs ⟨29, by decide⟩) := by
            simp only [sIn, slotInput, hs31, show ¬ (31 = 0) by decide, show ¬ (31 = 1) by decide, ite_false]
            rw [merkleClimb_congr_k (k1 := slot.val - 2) (k2 := 29) _ _ _ (by omega) (by decide) (by omega)]
          simp only [slotPrevOut, hmod0, ite_true, ← hroot, merkleClimb, hsIn31, trunc4, sub_self]

/-- **Zero-Under-Constrained-Cells Uniqueness Theorem for `whir-m1-d13-v2`:**
    Given ANY satisfying trace `tr` for `(root, nf)`, every single one of the `96 × 32 = 3,072`
    active cells is uniquely determined by the extracted M1 witness `(nk, r, bits, sibs)` —
    i.e., `tr = buildM1Trace root nf nk r bits sibs` identically!
    This formally proves ZERO free / under-constrained active cells exist in `whir-m1-d13-v2`! -/
theorem whir_m1_trace_uniquely_determined
    (root nf : Fin 4 → Fp)
    (tr : Fin 3 → Fin 32 → Fin 32 → Fp)
    (hsat : WhirM1AirSatisfied tr root nf) :
    let sIn : Fin 32 → Fin 8 → Fp := fun sl => meInv (fun i => tr ⟨0, by decide⟩ sl ⟨i.val, by omega⟩)
    let nk : Fin 4 → Fp := fun j => sIn ⟨0, by decide⟩ ⟨j.val, by omega⟩
    let r  : Fin 4 → Fp := fun j => sIn ⟨1, by decide⟩ ⟨4 + j.val, by omega⟩
    let bits : Fin 30 → Bool := fun k => tr ⟨0, by decide⟩ ⟨k.val + 2, by omega⟩ ⟨28, by decide⟩ == 1
    let sibs : Fin 30 → Fin 4 → Fp := fun k j =>
      if bits k then sIn ⟨k.val + 2, by omega⟩ ⟨j.val, by omega⟩
      else sIn ⟨k.val + 2, by omega⟩ ⟨4 + j.val, by omega⟩
    tr = buildM1Trace root nf nk r bits sibs := by
  intro sIn nk r bits sibs
  -- Every slot's `sIn`, `pOut`, and `bit` match `slotInput`, `slotPrevOut`, `slotBit`
  have hBitBool : ∀ sl : Fin 32, tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 0 ∨ tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 1 := fun sl => by
    have hp0 := phase0_zero_of_sat hsat sl
    exact (bool_constraint_iff _).mp (hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_cons_self ..))
  have hBit01 : ∀ sl : Fin 32, (sl.val = 0 ∨ sl.val = 1) → tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 0 := fun sl hsl => by
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases hsl with h0 | h1
    · simp only [h0, ite_true, show ¬ (0 = 1) by decide, ite_false, add_zero, one_mul] at h; exact h
    · simp only [h1, ite_true, show ¬ (1 = 0) by decide, ite_false, zero_add, one_mul] at h; exact h
  have hBitEq : ∀ sl : Fin 32, tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = slotBit bits sl := by
    intro sl
    have hsc : sl.val = 0 ∨ sl.val = 1 ∨ 2 ≤ sl.val := by omega
    rcases hsc with hs | hs | hs
    · simp only [slotBit, hs, ite_true]; exact hBit01 sl (Or.inl hs)
    · simp only [slotBit, hs, show ¬ (1 = 0) by decide, ite_false, ite_true]; exact hBit01 sl (Or.inr hs)
    · have hne0 : sl.val ≠ 0 := by omega
      have hne1 : sl.val ≠ 1 := by omega
      simp only [slotBit, hne0, hne1, ite_false, bits]
      have hfin : (⟨sl.val - 2 + 2, by have := sl.isLt; omega⟩ : Fin 32) = sl := Fin.ext (by dsimp only; omega)
      rw [hfin]
      rcases hBitBool sl with hb | hb <;> rw [hb] <;> decide
  have hSlot0_iv : ∀ k : Fin 4, sIn ⟨0, by decide⟩ ⟨4 + k.val, by omega⟩ = IV_NF k := fun k => by
    have hp0 := phase0_zero_of_sat hsat ⟨0, by decide⟩
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right; exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)
    simp only [ite_true, one_mul] at h; exact sub_eq_zero.mp h
  have hSlot0_root : ∀ j : Fin 4, tr ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨24 + j.val, by omega⟩ = root j := fun j => by
    have hp0 := phase0_zero_of_sat hsat ⟨0, by decide⟩
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [ite_true, one_mul] at h; exact sub_eq_zero.mp h
  have hSlot1_nf : ∀ j : Fin 4, tr ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨24 + j.val, by omega⟩ = nf j := fun j => by
    have hp0 := phase0_zero_of_sat hsat ⟨1, by decide⟩
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [ite_true, one_mul] at h; exact sub_eq_zero.mp h
  have hChain0 : ∀ (sl : Fin 32), sl.val ≠ 0 → tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 0 →
      ∀ j : Fin 4, sIn sl ⟨j.val, by omega⟩ = tr ⟨0, by decide⟩ sl ⟨24 + j.val, by omega⟩ := fun sl hsl hbit j => by
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_right; exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [hsl, ite_false, sub_zero, hbit, mul_one, one_mul] at h; exact sub_eq_zero.mp h
  have hChain1 : ∀ (sl : Fin 32), sl.val ≠ 0 → tr ⟨0, by decide⟩ sl ⟨28, by decide⟩ = 1 →
      ∀ j : Fin 4, sIn sl ⟨4 + j.val, by omega⟩ = tr ⟨0, by decide⟩ sl ⟨24 + j.val, by omega⟩ := fun sl hsl hbit j => by
    have hp0 := phase0_zero_of_sat hsat sl
    have h := hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)
    simp only [hsl, ite_false, sub_zero, hbit, mul_one, one_mul] at h; exact sub_eq_zero.mp h
  -- Prove `sIn sl = slotInput ... sl` and `tr 0 sl [24..27] = slotPrevOut ... sl` simultaneously by induction on `sl.val`
  have hSInPOut : ∀ (sl : Fin 32),
      sIn sl = slotInput nf nk r bits sibs sl ∧
      (fun j : Fin 4 => tr ⟨0, by decide⟩ sl ⟨24 + j.val, by omega⟩) = slotPrevOut root nf r bits sibs sl := by
    intro ⟨s, hs⟩
    induction s with
    | zero =>
      refine ⟨?_, funext hSlot0_root⟩
      funext i; unfold slotInput; simp only [ite_true]
      have hilt : i.val < 8 := i.isLt
      by_cases hi : i.val < 4
      · simp [concat4, hi, nk]
      · simp only [concat4, hi, dite_false]
        have heq : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h := hSlot0_iv ⟨i.val - 4, by omega⟩
        rwa [← heq] at h
    | succ s ih =>
      cases s with
      | zero =>
        refine ⟨?_, funext hSlot1_nf⟩
        funext i; unfold slotInput; simp only [show ¬ (1 = 0) by decide, ite_false, ite_true]
        have hilt : i.val < 8 := i.isLt
        by_cases hi : i.val < 4
        · simp only [concat4, hi, dite_true]
          have hc := hChain0 ⟨1, by decide⟩ (by decide) (hBit01 ⟨1, by decide⟩ (Or.inr rfl)) ⟨i.val, hi⟩
          rw [hSlot1_nf ⟨i.val, hi⟩] at hc; exact hc
        · simp only [concat4, hi, dite_false, r]; congr 1; exact Fin.ext (by dsimp only; omega)
      | succ k =>
        obtain ⟨hprevSIn, _⟩ := ih (by omega)
        have hslotPrev := slot_computes_poseidon2 tr root nf hsat ⟨k + 1, by omega⟩
        have hmod : (k + 1 + 1) % 32 = k + 2 := Nat.mod_eq_of_lt hs
        have hpOutEq : (fun j : Fin 4 => tr ⟨0, by decide⟩ ⟨k + 2, hs⟩ ⟨24 + j.val, by omega⟩) =
            slotPrevOut root nf r bits sibs ⟨k + 2, hs⟩ := by
          funext j
          have h := congrFun hslotPrev j
          dsimp only at h
          have hfin : (⟨(k + 1 + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k + 2, hs⟩ := Fin.ext hmod
          rw [hfin] at h
          dsimp only [sIn] at hprevSIn
          rw [h, hprevSIn]
          cases k with
          | zero => simp [slotInput, slotPrevOut, merkleClimb, compressH, trunc4]
          | succ k' =>
            unfold slotInput slotPrevOut; dsimp only
            simp only [show ¬ (k' + 1 + 2 = 0) by omega, show ¬ (k' + 1 + 2 = 1) by omega,
                       show ¬ (k' + 1 + 1 = 0) by omega, show ¬ (k' + 1 + 1 = 1) by omega,
                       ite_false, show k' + 1 + 2 - 2 = k' + 1 by omega,
                       show k' + 1 + 1 - 2 = k' by omega, merkleClimb, trunc4]
            rw [merkleClimb_congr_k (k1 := k' + 1 + 1 - 2) (k2 := k') _ _ _ (by omega) (by omega) (by omega)]
        refine ⟨?_, hpOutEq⟩
        funext i; unfold slotInput; dsimp only
        simp only [show ¬ (k + 2 = 0) by omega, show ¬ (k + 2 = 1) by omega, ite_false, show k + 2 - 2 = k by omega]
        have hilt : i.val < 8 := i.isLt
        rcases hBitBool ⟨k + 2, hs⟩ with hb0 | hb1
        · have hbf : bits ⟨k, by omega⟩ = false := by simp only [bits, hb0]; decide
          simp only [swap4, hbf, Bool.false_eq_true, ite_false, concat4, sibs]
          by_cases hi : i.val < 4
          · simp only [hi, dite_true]
            rw [hChain0 ⟨k + 2, hs⟩ (by dsimp only; omega) hb0 ⟨i.val, hi⟩]
            have h := congrFun hpOutEq ⟨i.val, hi⟩
            dsimp only at h
            unfold slotPrevOut at h; dsimp only at h
            simp only [show ¬ (k + 2 = 0) by omega, show ¬ (k + 2 = 1) by omega,
                       ite_false, show k + 2 - 2 = k by omega] at h
            exact h
          · simp only [hi, dite_false]; congr 1; exact Fin.ext (by dsimp only; omega)
        · have hbt : bits ⟨k, by omega⟩ = true := by simp only [bits, hb1]; decide
          simp only [swap4, hbt, ite_true, concat4, sibs]
          by_cases hi : i.val < 4
          · simp only [hi, dite_true]
          · simp only [hi, dite_false]
            have heq : i = ⟨4 + (i.val - 4), by omega⟩ := Fin.ext (by dsimp only; omega)
            have h1 := hChain1 ⟨k + 2, hs⟩ (by dsimp only; omega) hb1 ⟨i.val - 4, by omega⟩
            have h2 := congrFun hpOutEq ⟨i.val - 4, by omega⟩
            dsimp only at h2
            unfold slotPrevOut at h2; dsimp only at h2
            simp only [show ¬ (k + 2 = 0) by omega, show ¬ (k + 2 = 1) by omega,
                       ite_false, show k + 2 - 2 = k by omega] at h2
            rw [← heq] at h1
            rw [h1, h2]
            exact congrFun (merkleClimb_congr_k _ _ _ (by omega) (by omega) (by omega)) ⟨i.val - 4, by omega⟩
  -- Now prove cell-by-cell equality across all 3 phases × 32 slots × 32 columns!
  funext phase slot c
  have hp0 := phase0_zero_of_sat hsat slot
  have hp1 := phase1_zero_of_sat hsat slot
  have hp2 := phase2_zero_of_sat hsat slot
  obtain ⟨hSIn_sl, hPOut_sl⟩ := hSInPOut slot
  have hs0 : (fun i : Fin 8 => tr ⟨0, by decide⟩ slot ⟨i.val, by omega⟩) =
      me (slotInput nf nk r bits sibs slot) := by
    rw [← hSIn_sl]; exact (me_meInv _).symm
  have hrc0_0 : ∀ i : Fin 8, rcPhaseV2 0 i.val = (RC_INIT.getD 0 #[]).getD i.val 0 := fun i => by simp [rcPhaseV2, i.isLt]
  have hrc0_1 : ∀ i : Fin 8, rcPhaseV2 0 (8 + i.val) = (RC_INIT.getD 1 #[]).getD i.val 0 := fun i => by
    unfold rcPhaseV2; simp [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega]
  have hrc0_2 : ∀ i : Fin 8, rcPhaseV2 0 (16 + i.val) = (RC_INIT.getD 2 #[]).getD i.val 0 := fun i => by
    unfold rcPhaseV2; simp [show ¬ (16 + i.val < 8) by omega, show ¬ (16 + i.val < 16) by omega, show 16 + i.val < 24 by omega]
  have hrc1_0 : ∀ i : Fin 8, rcPhaseV2 1 i.val = (RC_INIT.getD 3 #[]).getD i.val 0 := fun i => by simp [rcPhaseV2, i.isLt]
  have hrc2 : ∀ (rIdx : Nat) (i : Fin 8), rIdx < 4 →
      rcPhaseV2 2 (8 * rIdx + i.val) = (RC_FINAL.getD rIdx #[]).getD i.val 0 := fun rIdx i _ => by
    unfold rcPhaseV2; rw [show (8 * rIdx + i.val) / 8 = rIdx by omega, show (8 * rIdx + i.val) % 8 = i.val by omega]
  have hs1 : (fun i : Fin 8 => tr ⟨0, by decide⟩ slot ⟨8 + i.val, by omega⟩) =
      externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)) := by
    funext j
    have h := sub_eq_zero.mp (hp0 _ (by
      unfold whirM1Phase0Constraints; repeat apply List.mem_append_left
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]; unfold externalRound
    exact congrArg (fun f => me f j) (funext fun i => by dsimp only; rw [hrc0_0 i, congrFun hs0 i])
  have hs2 : (fun i : Fin 8 => tr ⟨0, by decide⟩ slot ⟨16 + i.val, by omega⟩) =
      externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot))) := by
    funext j
    have h := sub_eq_zero.mp (hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    rw [h]
    exact congrArg (fun f => me f j) (funext fun i => by dsimp only; rw [hrc0_1 i, congrFun hs1 i])
  have hs3 : (fun i : Fin 8 => tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩) =
      externalRound (RC_INIT.getD 2 #[]) (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)))) := by
    funext j
    have h := sub_eq_zero.mp (hp0 _ (by
      unfold whirM1Phase0Constraints
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    have hnxt : m1NextRow tr ⟨0, by decide⟩ slot ⟨j.val, by omega⟩ = tr ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ := by
      simp [m1NextRow, j.isLt]
    rw [← hnxt, h]
    exact congrArg (fun f => me f j) (funext fun i => by dsimp only; rw [hrc0_2 i, congrFun hs2 i])
  have hp1MidZero : ∀ x ∈ ((List.range 22).foldl (phase1Step (tr ⟨1, by decide⟩ slot))
      (me (fun i : Fin 8 => sbox7 (tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)), ([] : List Fp))).2,
      x = 0 := fun x hx => hp1 _ (by
    unfold whirM1Phase1Constraints
    apply List.mem_append_left; apply List.mem_append_left; exact List.mem_reverse.mpr hx)
  obtain ⟨hfold1_fin, hfold1_cols⟩ := phase1_fold_eq_internalRounds 22 (Nat.le_refl 22) (tr ⟨1, by decide⟩ slot) _ [] hp1MidZero
  have hst0_eq : me (fun i : Fin 8 => sbox7 (tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)) =
      externalRound (RC_INIT.getD 3 #[])
        (externalRound (RC_INIT.getD 2 #[])
          (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot))))) :=
    congrArg me (funext fun i => by rw [hrc1_0 i, congrFun hs3 i])
  have hs5 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨i.val, by omega⟩) =
      internalRounds22 (externalRound (RC_INIT.getD 3 #[])
        (externalRound (RC_INIT.getD 2 #[])
          (externalRound (RC_INIT.getD 1 #[]) (externalRound (RC_INIT.getD 0 #[]) (me (slotInput nf nk r bits sibs slot)))))) := by
    funext j
    have h := sub_eq_zero.mp (hp1 _ (by
      unfold whirM1Phase1Constraints
      apply List.mem_append_left; apply List.mem_append_right
      exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
    have h' : m1NextRow tr ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ =
        ((List.range 22).foldl (phase1Step (tr ⟨1, by decide⟩ slot))
          (me (fun i => sbox7 (tr ⟨1, by decide⟩ slot ⟨i.val, by omega⟩ + rcPhaseV2 1 i.val)), ([] : List Fp))).1 j := h
    have hnxt : m1NextRow tr ⟨1, by decide⟩ slot ⟨j.val, by omega⟩ = tr ⟨2, by decide⟩ slot ⟨j.val, by omega⟩ := by
      simp [m1NextRow, j.isLt]
    rw [← hnxt, h', hfold1_fin, hst0_eq]; rfl
  have hclt : c.val < 32 := c.isLt
  match phase with
  | ⟨0, _⟩ =>
    unfold buildM1Trace; dsimp only
    by_cases h0 : c.val < 8
    · simp only [h0, dite_true]; exact congrFun hs0 ⟨c.val, h0⟩
    · by_cases h1 : c.val < 16
      · simp only [h0, h1, dite_false, dite_true]
        have hc : c = ⟨8 + (c.val - 8), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h := congrFun hs1 ⟨c.val - 8, by omega⟩; dsimp only at h; rwa [← hc] at h
      · by_cases h2 : c.val < 24
        · simp only [h0, h1, h2, dite_false, dite_true]
          have hc : c = ⟨16 + (c.val - 16), by omega⟩ := Fin.ext (by dsimp only; omega)
          have h := congrFun hs2 ⟨c.val - 16, by omega⟩; dsimp only at h; rwa [← hc] at h
        · by_cases h3 : c.val < 28
          · simp only [h0, h1, h2, h3, dite_false, dite_true]
            have hc : c = ⟨24 + (c.val - 24), by omega⟩ := Fin.ext (by dsimp only; omega)
            have h := congrFun hPOut_sl ⟨c.val - 24, by omega⟩; dsimp only at h; rwa [← hc] at h
          · by_cases h4 : c.val = 28
            · simp only [h0, h1, h2, h3, h4, dite_false, ite_true]
              have hc : c = ⟨28, by decide⟩ := Fin.ext h4
              conv => lhs; rw [hc]
              exact hBitEq slot
            · simp only [h0, h1, h2, h3, h4, dite_false, ite_false]
              have htail : c.val = 29 ∨ c.val = 30 ∨ c.val = 31 := by omega
              rcases htail with h29 | h30 | h31
              · have hc : c = ⟨29, by decide⟩ := Fin.ext h29; conv => lhs; rw [hc]
                exact hp0 _ (by unfold whirM1Phase0Constraints; apply List.mem_append_right; exact List.mem_cons_self ..)
              · have hc : c = ⟨30, by decide⟩ := Fin.ext h30; conv => lhs; rw [hc]
                exact hp0 _ (by unfold whirM1Phase0Constraints; apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              · have hc : c = ⟨31, by decide⟩ := Fin.ext h31; conv => lhs; rw [hc]
                exact hp0 _ (by unfold whirM1Phase0Constraints; apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | ⟨1, _⟩ =>
    unfold buildM1Trace; dsimp only
    by_cases h0 : c.val < 8
    · simp only [h0, dite_true]; exact congrFun hs3 ⟨c.val, h0⟩
    · by_cases h1 : c.val < 30
      · simp only [h0, h1, dite_false, dite_true]
        have hc : c = ⟨8 + (c.val - 8), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h := hfold1_cols (c.val - 8) (by omega)
        rw [hst0_eq] at h
        rwa [← hc] at h
      · simp only [h0, h1, dite_false]
        have htail : c.val = 30 ∨ c.val = 31 := by omega
        rcases htail with h30 | h31
        · have hc : c = ⟨30, by decide⟩ := Fin.ext h30; conv => lhs; rw [hc]
          exact hp1 _ (by unfold whirM1Phase1Constraints; apply List.mem_append_right; exact List.mem_cons_self ..)
        · have hc : c = ⟨31, by decide⟩ := Fin.ext h31; conv => lhs; rw [hc]
          exact hp1 _ (by unfold whirM1Phase1Constraints; apply List.mem_append_right; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | ⟨2, _⟩ =>
    have hs6 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩) =
        externalRound (RC_FINAL.getD 0 #[]) (fun i => tr ⟨2, by decide⟩ slot ⟨i.val, by omega⟩) := by
      funext j
      have h := sub_eq_zero.mp (hp2 _ (by
        unfold whirM1Phase2Constraints
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
      rw [h]; unfold externalRound
      exact congrArg (fun f => me f j) (funext fun i => by
        simpa using congrArg (fun v => sbox7 (tr ⟨2, by decide⟩ slot ⟨i.val, by omega⟩ + v)) (hrc2 0 i (by decide)))
    have hs7 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩) =
        externalRound (RC_FINAL.getD 1 #[]) (fun i => tr ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩) := by
      funext j
      have h := sub_eq_zero.mp (hp2 _ (by
        unfold whirM1Phase2Constraints
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
      rw [h]; unfold externalRound
      exact congrArg (fun f => me f j) (funext fun i => by
        simpa using congrArg (fun v => sbox7 (tr ⟨2, by decide⟩ slot ⟨8 + i.val, by omega⟩ + v)) (hrc2 1 i (by decide)))
    have hs8 : (fun i : Fin 8 => tr ⟨2, by decide⟩ slot ⟨24 + i.val, by omega⟩) =
        externalRound (RC_FINAL.getD 2 #[]) (fun i => tr ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩) := by
      funext j
      have h := sub_eq_zero.mp (hp2 _ (by
        unfold whirM1Phase2Constraints
        apply List.mem_append_left; apply List.mem_append_right
        exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩))
      rw [h]; unfold externalRound
      exact congrArg (fun f => me f j) (funext fun i => by
        simpa using congrArg (fun v => sbox7 (tr ⟨2, by decide⟩ slot ⟨16 + i.val, by omega⟩ + v)) (hrc2 2 i (by decide)))
    unfold buildM1Trace; dsimp only
    by_cases h0 : c.val < 8
    · simp only [h0, dite_true]; exact congrFun hs5 ⟨c.val, h0⟩
    · by_cases h1 : c.val < 16
      · simp only [h0, h1, dite_false, dite_true]
        have hc : c = ⟨8 + (c.val - 8), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h := congrFun hs6 ⟨c.val - 8, by omega⟩; dsimp only at h; rw [hs5] at h; rwa [← hc] at h
      · by_cases h2 : c.val < 24
        · simp only [h0, h1, h2, dite_false, dite_true]
          have hc : c = ⟨16 + (c.val - 16), by omega⟩ := Fin.ext (by dsimp only; omega)
          have h := congrFun hs7 ⟨c.val - 16, by omega⟩; dsimp only at h; rw [hs6, hs5] at h; rwa [← hc] at h
        · simp only [h0, h1, h2, dite_false]
          have hc : c = ⟨24 + (c.val - 24), by omega⟩ := Fin.ext (by dsimp only; omega)
          have h := congrFun hs8 ⟨c.val - 24, by omega⟩; dsimp only at h; rw [hs7, hs6, hs5] at h; rwa [← hc] at h

end Air.PrivateSpendM1
