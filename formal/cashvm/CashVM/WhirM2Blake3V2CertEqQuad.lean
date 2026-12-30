import CashVM.HoareStep
import CashVM.WhirM2Blake3V2CertFold

/-!
# CashVM.WhirM2Blake3V2CertEqQuad

100% separate-specification Lean 4 CashVM bytecode certification of all **4 equality-power &
quadratic-table functions** in `whir-m2-blake3-v2/code/blob1.hex`:

1. `fn76` (`0x27`, `EQ_POW_LOOP`, 43 ops, cost `60 + 165 * m`) — evaluates
   `∏_{i=0}^{m-1} eq(z_i, x^{2^i})` in `EF3` with `UNP_EF_PK17` canonical checks.
2. `fn77` (`0x28`, `EQ2_QUAD_TABLE`, 88 ops, cost `2 + 273 * m`) — precomputes the 4 packed
   degree-3 basis coefficients `(c0, c1, c2, c3)` of `eq(z0, u) · eq(z1, u^2)` for each 48B pair.
3. `fn78` (`0x2a`, `EQ2_QUAD_EVAL`, 44 ops, cost `67`) — evaluates `c0 + c1·u + c2·u^2 + c3·u^3`
   from the quadratic table at slot `k` and pushes `u^4 mod P` onto `altStack`.
4. `fn79` (`0x2c`, `EQ_POW_QUAD_LOOP`, 25 ops, cost `79 + 114 * (m - 1)`) — multiplies
   `EQ2_QUAD_EVAL` over `k = m..1` with `u → u^4 → u^16 → ...`, matching
   `∏_{i=0}^{2m-1} eq(z_i, u^{2^i})`.

**ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**, **ZERO warnings**.
-/

namespace CashVM.WhirM2Blake3V2Cert

open CashVM
open CashVM.Hoare
open CashVM.HoareStep
open CashVM.WhirLayer2
open CashVM.WhirD13Spec
open CashVM.WhirD13Cert
open CashVM.WhirD13V2Spec
open CashVM.WhirD13V2Cert
open CashVM.WhirM2Blake3V2Bytes
open CashVM.WhirM2Blake3V2Decode
open CashVM.WhirM2Blake3V2Spec

/-! ## Section 1: Pure Specifications & Shared Algebraic Lemmas -/

/-- Tail-recursive accumulator for `EQ_POW_LOOP` (`fn76`):
    `acc * ∏_{i=0}^{m-1} eq(z_i, x^{2^i})`. -/
def m2v2EqPowAcc : EF3 → EF3 → List EF3 → EF3
  | acc, _, [] => acc
  | acc, x, z :: rest =>
    m2v2EqPowAcc (EF3.mul acc (EF3.eqFactor z x)) (EF3.mul x x) rest

/-- Direct product specification of `EQ_POW_LOOP`: `∏_{i=0}^{m-1} eq(z_i, x^{2^i})`. -/
def m2v2EqPowSpec (x : EF3) (zs : List EF3) : EF3 :=
  m2v2EqPowAcc EF3.one x zs

/-- Packed 4-coefficient basis `(c0, c1, c2, c3)` of `eq(z0, u) · eq(z1, u^2)` as a degree-3
    polynomial `c0 + c1·u + c2·u^2 + c3·u^3` (`EQ2_QUAD_TABLE`, `fn77`). -/
def quadEqCoeffs (z0 z1 : EF3) : EF3 × EF3 × EF3 × EF3 :=
  let p := EF3.mul z0 z1
  let c0 : EF3 := ⟨(p.c0 + 1 + 2 * P - z0.c0 - z1.c0) % P,
                   (p.c1 + 2 * P - z0.c1 - z1.c1) % P,
                   (p.c2 + 2 * P - z0.c2 - z1.c2) % P⟩
  let c1 : EF3 := ⟨(2 * z0.c0 + z1.c0 + 3 * P - 1 - 2 * p.c0) % P,
                   (2 * z0.c1 + z1.c1 + 3 * P - 2 * p.c1) % P,
                   (2 * z0.c2 + z1.c2 + 3 * P - 2 * p.c2) % P⟩
  let c2 : EF3 := ⟨(2 * z1.c0 + z0.c0 + 3 * P - 1 - 2 * p.c0) % P,
                   (2 * z1.c1 + z0.c1 + 3 * P - 2 * p.c1) % P,
                   (2 * z1.c2 + z0.c2 + 3 * P - 2 * p.c2) % P⟩
  let c3 : EF3 := ⟨(4 * p.c0 + 1 + 4 * P - 2 * z0.c0 - 2 * z1.c0) % P,
                   (4 * p.c1 + 4 * P - 2 * z0.c1 - 2 * z1.c1) % P,
                   (4 * p.c2 + 4 * P - 2 * z0.c2 - 2 * z1.c2) % P⟩
  (c0, c1, c2, c3)

theorem quadEqCoeffs_canonical (z0 z1 : EF3) :
    let (c0, c1, c2, c3) := quadEqCoeffs z0 z1
    c0.canonical ∧ c1.canonical ∧ c2.canonical ∧ c3.canonical := by
  have hm : ∀ x : Int, FpCanon (x % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  exact ⟨⟨hm _, hm _, hm _⟩, ⟨hm _, hm _, hm _⟩, ⟨hm _, hm _, hm _⟩, ⟨hm _, hm _, hm _⟩⟩

/-- Evaluate a quadratic-table entry `(c0, c1, c2, c3)` at base-field point `u`:
    `c0 + c1·u + c2·u^2 + c3·u^3` in `EF3` (`EQ2_QUAD_EVAL`, `fn78`). -/
def quadEqEval (c : EF3 × EF3 × EF3 × EF3) (u : Int) : EF3 :=
  let u2 := (u * u) % P
  let u3 := (u * u2) % P
  let (c0, c1, c2, c3) := c
  ⟨(c3.c0 * u3 + c2.c0 * u2 + c1.c0 * u + c0.c0) % P,
   (c3.c1 * u3 + c2.c1 * u2 + c1.c1 * u + c0.c1) % P,
   (c3.c2 * u3 + c2.c2 * u2 + c1.c2 * u + c0.c2) % P⟩

theorem quadEqEval_canonical (c : EF3 × EF3 × EF3 × EF3) (u : Int) :
    (quadEqEval c u).canonical := by
  have hm : ∀ x : Int, FpCanon (x % P) := fun x =>
    ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  exact ⟨hm _, hm _, hm _⟩

/-- Stack representation of a quadratic-table list `entries` (`[e_{m-1}, ..., e_0]`):
    for each entry `(c0, c1, c2, c3)`, pushes `[pk(c3), pk(c2), pk(c1), pk(c0)]`. -/
def quadTableStack : List (EF3 × EF3 × EF3 × EF3) → List ByteArray
  | [] => []
  | (c0, c1, c2, c3) :: rest =>
    encodeScriptNum (pack17 c3) :: encodeScriptNum (pack17 c2) ::
    encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: quadTableStack rest

/-- Exact `quadTableStack` entries built from `pairsBuf` (`48 * m` bytes). -/
def quadTableEntries (pairsBuf : ByteArray) (m : Nat) : List (EF3 × EF3 × EF3 × EF3) :=
  ((List.range m).map (fun i =>
    let z0 := decodeEF3_24 (pairsBuf.extract (48 * i) (48 * i + 24))
    let z1 := decodeEF3_24 (pairsBuf.extract (48 * i + 24) (48 * i + 48))
    quadEqCoeffs z0 z1)).reverse

/-- Pure product specification of `EQ_POW_QUAD_LOOP` (`fn79`):
    evaluates `∏_{j=0}^{m-1} quadEqEval entries[m - 1 - j] (u^{4^j})`. -/
def m2v2EqPowQuadLoopAcc (entries : List (EF3 × EF3 × EF3 × EF3)) : Nat → Int → EF3 → EF3
  | 0, _, acc => acc
  | k + 1, u, acc =>
    let e := entries.getD k (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
    let u2 := (u * u) % P
    let u4 := (u2 * u2) % P
    m2v2EqPowQuadLoopAcc entries k u4 (EF3.mul acc (quadEqEval e u))

def m2v2EqPowQuadLoopSpec (entries : List (EF3 × EF3 × EF3 × EF3)) (m : Nat) (u : Int) : EF3 :=
  match m with
  | 0 => EF3.one
  | k + 1 =>
    let e := entries.getD k (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
    let u2 := (u * u) % P
    let u4 := (u2 * u2) % P
    m2v2EqPowQuadLoopAcc entries k u4 (quadEqEval e u)

private theorem eqq_ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> apply congrArg (· % P)
  · rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  · rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.mul_comm a.c2 b.c2, Int.add_comm (b.c1 * a.c0)]
  · rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]; omega

private theorem poly_bilin (a0 a1 b0 b1 u : Int) :
    (a0 + a1 * u) * (b0 + b1 * (u * u)) =
    a0 * b0 + a1 * b0 * u + a0 * b1 * (u * u) + a1 * b1 * (u * (u * u)) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : a1 * u * b0 = a1 * b0 * u := by rw [Int.mul_right_comm]
  have h2 : a0 * (b1 * (u * u)) = a0 * b1 * (u * u) := by rw [Int.mul_assoc]
  have h3 : a1 * u * (b1 * (u * u)) = a1 * b1 * (u * (u * u)) := by
    rw [Int.mul_assoc, Int.mul_left_comm u b1 (u * u), ← Int.mul_assoc a1 b1]
  rw [h1, h2, h3]; omega

/-- Pure algebraic equivalence: `quadEqEval (quadEqCoeffs z0 z1) u = eq(z0, u) · eq(z1, u^2)`! -/
theorem quadEqEval_eq_prod (z0 z1 : EF3) (u : Int) :
    quadEqEval (quadEqCoeffs z0 z1) u =
      EF3.mul (EF3.eqFactor z0 ⟨u % P, 0, 0⟩) (EF3.eqFactor z1 ⟨(u * u) % P, 0, 0⟩) := by
  have hEqF : ∀ (z : EF3) (x : Int),
      EF3.eqFactor z ⟨x % P, 0, 0⟩ =
      ⟨((1 - z.c0) + (2 * z.c0 - 1) * x) % P,
       ((-z.c1) + (2 * z.c1) * x) % P,
       ((-z.c2) + (2 * z.c2) * x) % P⟩ := fun z x => by
    unfold EF3.eqFactor EF3.add EF3.mul EF3.oneMinus EF3.sub EF3.one fAdd fSub
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.sub_zero, Int.emod_self, EF3.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ((z.c0 * (x % P)) % P + ((1 - z.c0 + P) % P * ((1 - x % P + P) % P)) % P) % P =
                (z.c0 * x + (1 - z.c0) * (1 - x)) % P := by
        simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
      rw [h1]; apply congrArg (· % P)
      have ha : (1 - z.c0) * (1 - x) = 1 - x - z.c0 + z.c0 * x := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
      have hb : (2 * z.c0 - 1) * x = 2 * (z.c0 * x) - x := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_assoc]
      rw [ha, hb]; omega
    · have h1 : ((z.c1 * (x % P)) % P + ((0 - z.c1 + P) % P * ((1 - x % P + P) % P)) % P) % P =
                (z.c1 * x + (-z.c1) * (1 - x)) % P := by
        simp only [Int.zero_sub, Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
      rw [h1]; apply congrArg (· % P)
      have ha : (-z.c1) * (1 - x) = -z.c1 + z.c1 * x := by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
      have hb : 2 * z.c1 * x = 2 * (z.c1 * x) := Int.mul_assoc 2 z.c1 x
      rw [ha, hb]; omega
    · have h1 : ((z.c2 * (x % P)) % P + ((0 - z.c2 + P) % P * ((1 - x % P + P) % P)) % P) % P =
                (z.c2 * x + (-z.c2) * (1 - x)) % P := by
        simp only [Int.zero_sub, Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
      rw [h1]; apply congrArg (· % P)
      have ha : (-z.c2) * (1 - x) = -z.c2 + z.c2 * x := by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
      have hb : 2 * z.c2 * x = 2 * (z.c2 * x) := Int.mul_assoc 2 z.c2 x
      rw [ha, hb]; omega
  rw [hEqF z0 u, hEqF z1 (u * u)]
  unfold quadEqEval quadEqCoeffs EF3.mul
  simp only [EF3.mk.injEq]
  have hStrip : ∀ (k0 k1 k2 k3 : Int),
      (k3 % P * ((u * ((u * u) % P)) % P) + k2 % P * ((u * u) % P) + k1 % P * u + k0 % P) % P =
      (k3 * (u * (u * u)) + k2 * (u * u) + k1 * u + k0) % P := fun k0 k1 k2 k3 => by
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hStripR : ∀ (a b c d e f : Int),
      (a % P * (b % P) + 7 * (c % P * (d % P) + e % P * (f % P))) % P =
      (a * b + 7 * (c * d + e * f)) % P := fun a b c d e f => by
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hStripR1 : ∀ (a b c d e f : Int),
      (a % P * (b % P) + c % P * (d % P) + 7 * (e % P * (f % P))) % P =
      (a * b + c * d + 7 * (e * f)) % P := fun a b c d e f => by
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hStripR2 : ∀ (a b c d e f : Int),
      (a % P * (b % P) + c % P * (d % P) + e % P * (f % P)) % P =
      (a * b + c * d + e * f) % P := fun a b c d e f => by
    simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
  have hStripP : ∀ (p0 x0 y0 : Int),
      ((4 * (p0 % P) + 1 + 4 * P - 2 * x0 - 2 * y0) * (u * (u * u)) +
       (2 * y0 + x0 + 3 * P - 1 - 2 * (p0 % P)) * (u * u) +
       (2 * x0 + y0 + 3 * P - 1 - 2 * (p0 % P)) * u +
       ((p0 % P) + 1 + 2 * P - x0 - y0)) % P =
      ((4 * p0 + 1 - 2 * x0 - 2 * y0) * (u * (u * u)) +
       (2 * y0 + x0 - 1 - 2 * p0) * (u * u) +
       (2 * x0 + y0 - 1 - 2 * p0) * u +
       (p0 + 1 - x0 - y0)) % P := fun p0 x0 y0 => by
    simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.mul_zero, Int.add_zero, Int.zero_emod]
  have hStripP12 : ∀ (p0 x0 y0 : Int),
      ((4 * (p0 % P) + 4 * P - 2 * x0 - 2 * y0) * (u * (u * u)) +
       (2 * y0 + x0 + 3 * P - 2 * (p0 % P)) * (u * u) +
       (2 * x0 + y0 + 3 * P - 2 * (p0 % P)) * u +
       ((p0 % P) + 2 * P - x0 - y0)) % P =
      ((4 * p0 - 2 * x0 - 2 * y0) * (u * (u * u)) +
       (2 * y0 + x0 - 2 * p0) * (u * u) +
       (2 * x0 + y0 - 2 * p0) * u +
       (p0 - x0 - y0)) % P := fun p0 x0 y0 => by
    simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.mul_zero, Int.add_zero, Int.zero_emod]
  have hMulNeg : ∀ a b : Int, (-a) * (-b) = a * b := Int.neg_mul_neg
  have h2a2b : ∀ a b : Int, (2 * a) * (2 * b) = 4 * (a * b) := fun a b => by
    rw [Int.mul_assoc 2 a, Int.mul_left_comm a 2 b, ← Int.mul_assoc 2 2]; rfl
  have h2aNb : ∀ a b : Int, (2 * a) * (-b) = -2 * (a * b) := fun a b => by
    rw [Int.mul_neg, Int.mul_assoc, Int.neg_mul]
  have hNa2b : ∀ a b : Int, (-a) * (2 * b) = -2 * (a * b) := fun a b => by
    rw [Int.neg_mul, Int.mul_left_comm a 2 b, Int.neg_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hStrip, hStripP, hStripR]
    apply congrArg (· % P)
    rw [poly_bilin, poly_bilin, poly_bilin]
    have h00 : (1 - z0.c0) * (1 - z1.c0) = z0.c0 * z1.c0 + 1 - z0.c0 - z1.c0 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
    have h10 : (2 * z0.c0 - 1) * (1 - z1.c0) = 2 * z0.c0 + z1.c0 - 1 - 2 * (z0.c0 * z1.c0) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one, Int.mul_assoc]; omega
    have h01 : (1 - z0.c0) * (2 * z1.c0 - 1) = 2 * z1.c0 + z0.c0 - 1 - 2 * (z0.c0 * z1.c0) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one, Int.mul_left_comm z0.c0 2 z1.c0]; omega
    have h11 : (2 * z0.c0 - 1) * (2 * z1.c0 - 1) = 4 * (z0.c0 * z1.c0) + 1 - 2 * z0.c0 - 2 * z1.c0 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one, h2a2b]; omega
    rw [h00, h10, h01, h11, hMulNeg, hMulNeg, h2a2b, h2a2b, h2aNb, h2aNb, hNa2b, hNa2b]
    generalize z0.c0 * z1.c0 = p0
    generalize z0.c1 * z1.c2 = p12
    generalize z0.c2 * z1.c1 = p21
    generalize u * u = u2
    generalize u * u2 = u3
    have hC1 : (4 * (p0 + 7 * (p12 + p21)) + 1 - 2 * z0.c0 - 2 * z1.c0) * u3 =
        (4 * p0 + 1 - 2 * z0.c0 - 2 * z1.c0) * u3 + 7 * (4 * p12 * u3 + 4 * p21 * u3) := by
      rw [show 4 * (p0 + 7 * (p12 + p21)) + 1 - 2 * z0.c0 - 2 * z1.c0 =
            (4 * p0 + 1 - 2 * z0.c0 - 2 * z1.c0) + 7 * (4 * p12 + 4 * p21) by omega,
          Int.add_mul, Int.mul_assoc 7, Int.add_mul]
    have hC2 : (2 * z1.c0 + z0.c0 - 1 - 2 * (p0 + 7 * (p12 + p21))) * u2 =
        (2 * z1.c0 + z0.c0 - 1 - 2 * p0) * u2 + 7 * (-2 * p12 * u2 + -2 * p21 * u2) := by
      rw [show 2 * z1.c0 + z0.c0 - 1 - 2 * (p0 + 7 * (p12 + p21)) =
            (2 * z1.c0 + z0.c0 - 1 - 2 * p0) + 7 * (-2 * p12 + -2 * p21) by omega,
          Int.add_mul, Int.mul_assoc 7, Int.add_mul]
    have hC3 : (2 * z0.c0 + z1.c0 - 1 - 2 * (p0 + 7 * (p12 + p21))) * u =
        (2 * z0.c0 + z1.c0 - 1 - 2 * p0) * u + 7 * (-2 * p12 * u + -2 * p21 * u) := by
      rw [show 2 * z0.c0 + z1.c0 - 1 - 2 * (p0 + 7 * (p12 + p21)) =
            (2 * z0.c0 + z1.c0 - 1 - 2 * p0) + 7 * (-2 * p12 + -2 * p21) by omega,
          Int.add_mul, Int.mul_assoc 7, Int.add_mul]
    rw [hC1, hC2, hC3]; omega
  · rw [hStrip, hStripP12, hStripR1]
    apply congrArg (· % P)
    rw [poly_bilin, poly_bilin, poly_bilin]
    have ha0 : (1 - z0.c0) * (-z1.c1) = z0.c0 * z1.c1 - z1.c1 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
    have ha1 : (2 * z0.c0 - 1) * (-z1.c1) = z1.c1 - 2 * (z0.c0 * z1.c1) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_neg, Int.mul_assoc]; omega
    have ha2 : (1 - z0.c0) * (2 * z1.c1) = 2 * z1.c1 - 2 * (z0.c0 * z1.c1) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_left_comm z0.c0 2 z1.c1]
    have ha3 : (2 * z0.c0 - 1) * (2 * z1.c1) = 4 * (z0.c0 * z1.c1) - 2 * z1.c1 := by
      rw [Int.sub_mul, Int.one_mul, h2a2b]
    have hb0 : (-z0.c1) * (1 - z1.c0) = z0.c1 * z1.c0 - z0.c1 := by
      rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
    have hb1 : (2 * z0.c1) * (1 - z1.c0) = 2 * z0.c1 - 2 * (z0.c1 * z1.c0) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
    have hb2 : (-z0.c1) * (2 * z1.c0 - 1) = z0.c1 - 2 * (z0.c1 * z1.c0) := by
      rw [Int.mul_sub, Int.mul_one, hNa2b]; omega
    have hb3 : (2 * z0.c1) * (2 * z1.c0 - 1) = 4 * (z0.c1 * z1.c0) - 2 * z0.c1 := by
      rw [Int.mul_sub, Int.mul_one, h2a2b]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hMulNeg, h2a2b, h2aNb, hNa2b]
    generalize z0.c0 * z1.c1 = p01
    generalize z0.c1 * z1.c0 = p10
    generalize z0.c2 * z1.c2 = p22
    generalize u * u = u2
    generalize u * u2 = u3
    have hC1 : (4 * (p01 + p10 + 7 * p22) - 2 * z0.c1 - 2 * z1.c1) * u3 =
        (4 * p01 - 2 * z1.c1) * u3 + (4 * p10 - 2 * z0.c1) * u3 + 7 * (4 * p22 * u3) := by
      rw [show 4 * (p01 + p10 + 7 * p22) - 2 * z0.c1 - 2 * z1.c1 =
            (4 * p01 - 2 * z1.c1) + (4 * p10 - 2 * z0.c1) + 7 * (4 * p22) by omega,
          Int.add_mul, Int.add_mul, Int.mul_assoc 7]
    have hC2 : (2 * z1.c1 + z0.c1 - 2 * (p01 + p10 + 7 * p22)) * u2 =
        (2 * z1.c1 - 2 * p01) * u2 + (z0.c1 - 2 * p10) * u2 + 7 * (-2 * p22 * u2) := by
      rw [show 2 * z1.c1 + z0.c1 - 2 * (p01 + p10 + 7 * p22) =
            (2 * z1.c1 - 2 * p01) + (z0.c1 - 2 * p10) + 7 * (-2 * p22) by omega,
          Int.add_mul, Int.add_mul, Int.mul_assoc 7]
    have hC3 : (2 * z0.c1 + z1.c1 - 2 * (p01 + p10 + 7 * p22)) * u =
        (z1.c1 - 2 * p01) * u + (2 * z0.c1 - 2 * p10) * u + 7 * (-2 * p22 * u) := by
      rw [show 2 * z0.c1 + z1.c1 - 2 * (p01 + p10 + 7 * p22) =
            (z1.c1 - 2 * p01) + (2 * z0.c1 - 2 * p10) + 7 * (-2 * p22) by omega,
          Int.add_mul, Int.add_mul, Int.mul_assoc 7]
    rw [hC1, hC2, hC3]; omega
  · rw [hStrip, hStripP12, hStripR2]
    apply congrArg (· % P)
    rw [poly_bilin, poly_bilin, poly_bilin]
    have ha0 : (1 - z0.c0) * (-z1.c2) = z0.c0 * z1.c2 - z1.c2 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_neg]; omega
    have ha1 : (2 * z0.c0 - 1) * (-z1.c2) = z1.c2 - 2 * (z0.c0 * z1.c2) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_neg, Int.mul_assoc]; omega
    have ha2 : (1 - z0.c0) * (2 * z1.c2) = 2 * z1.c2 - 2 * (z0.c0 * z1.c2) := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_left_comm z0.c0 2 z1.c2]
    have ha3 : (2 * z0.c0 - 1) * (2 * z1.c2) = 4 * (z0.c0 * z1.c2) - 2 * z1.c2 := by
      rw [Int.sub_mul, Int.one_mul, h2a2b]
    have hb0 : (-z0.c2) * (1 - z1.c0) = z0.c2 * z1.c0 - z0.c2 := by
      rw [Int.mul_sub, Int.mul_one, Int.neg_mul]; omega
    have hb1 : (2 * z0.c2) * (1 - z1.c0) = 2 * z0.c2 - 2 * (z0.c2 * z1.c0) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
    have hb2 : (-z0.c2) * (2 * z1.c0 - 1) = z0.c2 - 2 * (z0.c2 * z1.c0) := by
      rw [Int.mul_sub, Int.mul_one, hNa2b]; omega
    have hb3 : (2 * z0.c2) * (2 * z1.c0 - 1) = 4 * (z0.c2 * z1.c0) - 2 * z0.c2 := by
      rw [Int.mul_sub, Int.mul_one, h2a2b]
    rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hMulNeg, h2a2b, h2aNb, hNa2b]
    generalize z0.c0 * z1.c2 = p02
    generalize z0.c1 * z1.c1 = p11
    generalize z0.c2 * z1.c0 = p20
    generalize u * u = u2
    generalize u * u2 = u3
    have hC1 : (4 * (p02 + p11 + p20) - 2 * z0.c2 - 2 * z1.c2) * u3 =
        (4 * p02 - 2 * z1.c2) * u3 + 4 * p11 * u3 + (4 * p20 - 2 * z0.c2) * u3 := by
      rw [show 4 * (p02 + p11 + p20) - 2 * z0.c2 - 2 * z1.c2 =
            (4 * p02 - 2 * z1.c2) + 4 * p11 + (4 * p20 - 2 * z0.c2) by omega,
          Int.add_mul, Int.add_mul]
    have hC2 : (2 * z1.c2 + z0.c2 - 2 * (p02 + p11 + p20)) * u2 =
        (2 * z1.c2 - 2 * p02) * u2 + (-2 * p11) * u2 + (z0.c2 - 2 * p20) * u2 := by
      rw [show 2 * z1.c2 + z0.c2 - 2 * (p02 + p11 + p20) =
            (2 * z1.c2 - 2 * p02) + (-2 * p11) + (z0.c2 - 2 * p20) by omega,
          Int.add_mul, Int.add_mul]
    have hC3 : (2 * z0.c2 + z1.c2 - 2 * (p02 + p11 + p20)) * u =
        (z1.c2 - 2 * p02) * u + (-2 * p11) * u + (2 * z0.c2 - 2 * p20) * u := by
      rw [show 2 * z0.c2 + z1.c2 - 2 * (p02 + p11 + p20) =
            (z1.c2 - 2 * p02) + (-2 * p11) + (2 * z0.c2 - 2 * p20) by omega,
          Int.add_mul, Int.add_mul]
    rw [hC1, hC2, hC3]; omega

/-! ## Section 2: `fn76` (`EQ_POW_LOOP`, `id = 0x27`, 43 ops, cost `60 + 165 * m`) -/

private theorem eqq_notBool (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum (Int.ofNat 1) = ByteArray.mk #[0x01]
    exact encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact Nat.succ_ne_zero m (Int.ofNat.inj heq)
    have h2 : ((m + 1) == 0) = false := by
      rw [beq_eq_false_iff_ne]; exact Nat.succ_ne_zero m
    rw [h1, h2]; rfl

private theorem eqq_pack3_eq {B x0 x1 x2 y0 y1 y2 : Nat}
    (h0 : x0 = y0) (h1 : x1 = y1) (h2 : x2 = y2) :
    x0 + B * (x1 + B * x2) = y0 + B * (y1 + B * y2) := by
  rw [h0, h1, h2]

private theorem eqq_pack3_add (B x0 x1 x2 y0 y1 y2 : Nat) :
    (x0 + B * (x1 + B * x2)) + (y0 + B * (y1 + B * y2)) =
    (x0 + y0) + B * ((x1 + y1) + B * (x2 + y2)) := by
  simp only [Nat.mul_add]; omega

private theorem eqq_pack3_scale (B k x0 x1 x2 : Nat) :
    (x0 + B * (x1 + B * x2)) * k =
    x0 * k + B * (x1 * k + B * (x2 * k)) := by
  simp only [Nat.add_mul, Nat.mul_assoc]

private theorem eqq_eqFactor_packed (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    let ab := EF3.mul a b
    let t := (pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1
    FitsNum (pack17 ab + pack17 ab) ∧
    FitsNum ((pack17 ab + pack17 ab) - pack17 b) ∧
    FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a) ∧
    FitsNum (P_PACKED + P_PACKED) ∧
    FitsNum ((pack17 ab + pack17 ab) - pack17 b - pack17 a + (P_PACKED + P_PACKED)) ∧
    FitsNum t ∧
    PackedBound (4 * PNat) t ∧
    unpack17 t = EF3.eqFactor a b := by
  have hab : (EF3.mul a b).canonical := sc_ef3_mul_canon a b
  have h2PP : P_PACKED + P_PACKED = Int.ofNat (2 * PNat + 256 ^ 17 * (2 * PNat + 256 ^ 17 * (2 * PNat))) := by
    unfold P_PACKED PNat B136 B272; decide
  rcases pack17_packedBound (EF3.mul a b) hab with ⟨ab0, ab1, ab2, hab0, hab1, hab2, hAB⟩
  rcases pack17_packedBound a ha with ⟨a0, a1, a2, ha0, ha1, ha2, hA⟩
  rcases pack17_packedBound b hb with ⟨b0, b1, b2, hb0, hb1, hb2, hB⟩
  have hB17' : 4 * PNat < 256 ^ 17 := by unfold PNat; decide
  have hlt51 : ∀ n : Nat, n < 4 * PNat → n < 256 ^ 17 := fun n hn => Nat.lt_trans hn hB17'
  let r0 := 2 * ab0 + 2 * PNat + 1 - b0 - a0
  let r1 := 2 * ab1 + 2 * PNat - b1 - a1
  let r2 := 2 * ab2 + 2 * PNat - b2 - a2
  have hr0 : r0 < 4 * PNat := by dsimp [r0]; omega
  have hr1 : r1 < 4 * PNat := by dsimp [r1]; omega
  have hr2 : r2 < 4 * PNat := by dsimp [r2]; omega
  have hT_eq : (pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1 =
      Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    rw [hAB, hA, hB, h2PP]
    have hnat : (ab0 + 256 ^ 17 * (ab1 + 256 ^ 17 * ab2)) + (ab0 + 256 ^ 17 * (ab1 + 256 ^ 17 * ab2)) +
        (2 * PNat + 256 ^ 17 * (2 * PNat + 256 ^ 17 * (2 * PNat))) + 1 =
        (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) +
        (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) +
        (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) := by
      rw [eqq_pack3_add, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]
      have hs : ∀ x y z : Nat, (x + 256 ^ 17 * (y + 256 ^ 17 * z)) + 1 = (x + 1) + 256 ^ 17 * (y + 256 ^ 17 * z) := fun x y z => by omega
      rw [hs]
      exact eqq_pack3_eq (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega)
    have hi := congrArg Int.ofNat hnat
    simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi
    simp only [Int.ofNat_eq_natCast]
    omega
  have hPB : PackedBound (4 * PNat)
      ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) :=
    ⟨r0, r1, r2, hr0, hr1, hr2, hT_eq⟩
  have h4le : 4 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h2le : 2 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h3le : 3 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfit2AB : FitsNum (pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) :=
    packedBound_fitsNum (M := 2 * PNat) h2le (by
      have := sc_packedBound_add (pack17_packedBound _ hab) (pack17_packedBound _ hab)
      exact sc_packedBound_mono (by omega) this)
  have hfit2PP : FitsNum (P_PACKED + P_PACKED) :=
    packedBound_fitsNum (M := 3 * PNat) h3le ⟨2 * PNat, 2 * PNat, 2 * PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, h2PP⟩
  have h2abLt : (pack17 (EF3.mul a b) + pack17 (EF3.mul a b)).natAbs < 256 ^ 51 := by
    have hnn := packedBound_nonneg (sc_packedBound_add (pack17_packedBound _ hab) (pack17_packedBound _ hab))
    have hlt := packedBound_lt_256_51 (M := PNat + PNat) (by unfold PNat; decide) (sc_packedBound_add (pack17_packedBound _ hab) (pack17_packedBound _ hab))
    have h1 : ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)).natAbs : Int) = pack17 (EF3.mul a b) + pack17 (EF3.mul a b) := Int.natAbs_of_nonneg hnn
    exact Int.ofNat_lt.mp (by rw [h1]; exact hlt)
  have haLt : (pack17 a).natAbs < 256 ^ 51 := by
    have hnn := packedBound_nonneg (pack17_packedBound _ ha)
    have hlt := packedBound_lt_256_51 (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ ha)
    have h1 : ((pack17 a).natAbs : Int) = pack17 a := Int.natAbs_of_nonneg hnn
    exact Int.ofNat_lt.mp (by rw [h1]; exact hlt)
  have hbLt : (pack17 b).natAbs < 256 ^ 51 := by
    have hnn := packedBound_nonneg (pack17_packedBound _ hb)
    have hlt := packedBound_lt_256_51 (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ hb)
    have h1 : ((pack17 b).natAbs : Int) = pack17 b := Int.natAbs_of_nonneg hnn
    exact Int.ofNat_lt.mp (by rw [h1]; exact hlt)
  have hfitSub1 : FitsNum ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b) := by
    have h51 : 2 * 256 ^ 51 < 256 ^ 52 := by decide
    have hna : ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b).natAbs < 256 ^ 52 := by
      have h1 := Int.natAbs_sub_le (pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) (pack17 b); omega
    exact fitsNum_of_natAbs_lt _ 52 (by decide) hna
  have hfitSub2 : FitsNum ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a) := by
    have h52 : 3 * 256 ^ 51 < 256 ^ 52 := by decide
    have hna : ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a).natAbs < 256 ^ 52 := by
      have h1 := Int.natAbs_sub_le ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b) (pack17 a)
      have h2 := Int.natAbs_sub_le (pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) (pack17 b); omega
    exact fitsNum_of_natAbs_lt _ 52 (by decide) hna
  have hfitPre1 : FitsNum ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED)) := by
    have htLt := packedBound_lt_256_51 h4le hPB
    have htNn := packedBound_nonneg hPB
    have hna : ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED)).natAbs < 256 ^ 52 := by
      have h51 : 256 ^ 51 + 1 < 256 ^ 52 := by decide
      have h1 := Int.natAbs_sub_le ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) 1
      have h2 : ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1).natAbs < 256 ^ 51 := by
        have hnn := Int.natAbs_of_nonneg htNn
        exact Int.ofNat_lt.mp (by rw [hnn]; exact htLt)
      have heq : ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) - 1 =
          (pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) := by omega
      rw [heq] at h1; omega
    exact fitsNum_of_natAbs_lt _ 52 (by decide) hna
  have hfitT : FitsNum ((pack17 (EF3.mul a b) + pack17 (EF3.mul a b)) - pack17 b - pack17 a + (P_PACKED + P_PACKED) + 1) :=
    packedBound_fitsNum h4le hPB
  refine ⟨hfit2AB, hfitSub1, hfitSub2, hfit2PP, hfitPre1, hfitT, hPB, ?_⟩
  rw [hT_eq, unpack17_of_packed (hlt51 r0 hr0) (hlt51 r1 hr1) (hlt51 r2 hr2)]
  have hA' : Int.ofNat a0 = a.c0 ∧ Int.ofNat a1 = a.c1 ∧ Int.ofNat a2 = a.c2 := by
    have h1 := sc_unpack17_pack17 ha
    rw [hA, unpack17_of_packed (Nat.lt_trans ha0 (by unfold PNat; decide))
      (Nat.lt_trans ha1 (by unfold PNat; decide)) (Nat.lt_trans ha2 (by unfold PNat; decide))] at h1
    have hp : P = Int.ofNat PNat := rfl
    have he0 : Int.ofNat a0 % P = Int.ofNat a0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr ha0)
    have he1 : Int.ofNat a1 % P = Int.ofNat a1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr ha1)
    have he2 : Int.ofNat a2 % P = Int.ofNat a2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr ha2)
    rw [he0, he1, he2] at h1; cases a; simp only [EF3.mk.injEq] at h1; exact ⟨h1.1, h1.2.1, h1.2.2⟩
  have hB' : Int.ofNat b0 = b.c0 ∧ Int.ofNat b1 = b.c1 ∧ Int.ofNat b2 = b.c2 := by
    have h1 := sc_unpack17_pack17 hb
    rw [hB, unpack17_of_packed (Nat.lt_trans hb0 (by unfold PNat; decide))
      (Nat.lt_trans hb1 (by unfold PNat; decide)) (Nat.lt_trans hb2 (by unfold PNat; decide))] at h1
    have hp : P = Int.ofNat PNat := rfl
    have he0 : Int.ofNat b0 % P = Int.ofNat b0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr hb0)
    have he1 : Int.ofNat b1 % P = Int.ofNat b1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr hb1)
    have he2 : Int.ofNat b2 % P = Int.ofNat b2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr hb2)
    rw [he0, he1, he2] at h1; cases b; simp only [EF3.mk.injEq] at h1; exact ⟨h1.1, h1.2.1, h1.2.2⟩
  have hAB' : Int.ofNat ab0 = (EF3.mul a b).c0 ∧ Int.ofNat ab1 = (EF3.mul a b).c1 ∧ Int.ofNat ab2 = (EF3.mul a b).c2 := by
    have h1 := sc_unpack17_pack17 hab
    rw [hAB, unpack17_of_packed (Nat.lt_trans hab0 (by unfold PNat; decide))
      (Nat.lt_trans hab1 (by unfold PNat; decide)) (Nat.lt_trans hab2 (by unfold PNat; decide))] at h1
    have hp : P = Int.ofNat PNat := rfl
    have he0 : Int.ofNat ab0 % P = Int.ofNat ab0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr hab0)
    have he1 : Int.ofNat ab1 % P = Int.ofNat ab1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr hab1)
    have he2 : Int.ofNat ab2 % P = Int.ofNat ab2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hp]; exact Int.ofNat_lt.mpr hab2)
    rw [he0, he1, he2] at h1; cases hmul : EF3.mul a b; rw [hmul] at h1; simp only [EF3.mk.injEq] at h1; exact ⟨h1.1, h1.2.1, h1.2.2⟩
  have hr0Eq : Int.ofNat r0 = 2 * (EF3.mul a b).c0 + 2 * P + 1 - b.c0 - a.c0 := by
    have hp : P = Int.ofNat PNat := rfl
    dsimp only [r0]; rw [← hA'.1, ← hB'.1, ← hAB'.1, hp]; simp only [Int.ofNat_eq_natCast]
    have : 2 * ab0 + 2 * PNat + 1 ≥ b0 + a0 := by omega
    omega
  have hr1Eq : Int.ofNat r1 = 2 * (EF3.mul a b).c1 + 2 * P - b.c1 - a.c1 := by
    have hp : P = Int.ofNat PNat := rfl
    dsimp only [r1]; rw [← hA'.2.1, ← hB'.2.1, ← hAB'.2.1, hp]; simp only [Int.ofNat_eq_natCast]
    have : 2 * ab1 + 2 * PNat ≥ b1 + a1 := by omega
    omega
  have hr2Eq : Int.ofNat r2 = 2 * (EF3.mul a b).c2 + 2 * P - b.c2 - a.c2 := by
    have hp : P = Int.ofNat PNat := rfl
    dsimp only [r2]; rw [← hA'.2.2, ← hB'.2.2, ← hAB'.2.2, hp]; simp only [Int.ofNat_eq_natCast]
    have : 2 * ab2 + 2 * PNat ≥ b2 + a2 := by omega
    omega
  rw [hr0Eq, hr1Eq, hr2Eq]
  unfold EF3.eqFactor EF3.add EF3.mul EF3.oneMinus EF3.sub EF3.one fAdd fSub
  simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 * ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P) + 2 * P + 1 - b.c0 - a.c0) % P =
              (2 * (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) + 1 - b.c0 - a.c0) % P := by
      simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.mul_zero, Int.add_zero, Int.zero_emod]
    rw [h1]
    have halg : (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) +
        ((1 - a.c0) * (1 - b.c0) + 7 * ((0 - a.c1) * (0 - b.c2) + (0 - a.c2) * (0 - b.c1)))) =
        2 * (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) + 1 - b.c0 - a.c0 := by
      have h0 : (1 - a.c0) * (1 - b.c0) = 1 - b.c0 - a.c0 + a.c0 * b.c0 := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]; omega
      have h2 : (0 - a.c1) * (0 - b.c2) = a.c1 * b.c2 := by simp [Int.neg_mul_neg]
      have h3 : (0 - a.c2) * (0 - b.c1) = a.c2 * b.c1 := by simp [Int.neg_mul_neg]
      rw [h0, h2, h3]; omega
    have hR : ((a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P +
        ((1 - a.c0 + P) % P * ((1 - b.c0 + P) % P) +
          7 * ((0 - a.c1 + P) % P * ((0 - b.c2 + P) % P) + (0 - a.c2 + P) % P * ((0 - b.c1 + P) % P))) % P) % P =
        (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) +
        ((1 - a.c0) * (1 - b.c0) + 7 * ((0 - a.c1) * (0 - b.c2) + (0 - a.c2) * (0 - b.c1)))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero, Int.zero_emod]
    rw [hR, halg]
  · have h1 : (2 * ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P) + 2 * P - b.c1 - a.c1) % P =
              (2 * (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) - b.c1 - a.c1) % P := by
      simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.mul_zero, Int.add_zero, Int.zero_emod]
    rw [h1]
    have halg : (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) +
        ((1 - a.c0) * (0 - b.c1) + (0 - a.c1) * (1 - b.c0) + 7 * ((0 - a.c2) * (0 - b.c2)))) =
        2 * (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) - b.c1 - a.c1 := by
      have h0 : (1 - a.c0) * (0 - b.c1) = -b.c1 + a.c0 * b.c1 := by
        rw [Int.sub_mul, Int.one_mul, Int.zero_sub, Int.mul_neg]; omega
      have h2 : (0 - a.c1) * (1 - b.c0) = -a.c1 + a.c1 * b.c0 := by
        rw [Int.mul_sub, Int.mul_one, Int.zero_sub, Int.neg_mul]; omega
      have h3 : (0 - a.c2) * (0 - b.c2) = a.c2 * b.c2 := by simp [Int.neg_mul_neg]
      rw [h0, h2, h3]; omega
    have hR : ((a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P +
        ((1 - a.c0 + P) % P * ((0 - b.c1 + P) % P) + (0 - a.c1 + P) % P * ((1 - b.c0 + P) % P) +
          7 * ((0 - a.c2 + P) % P * ((0 - b.c2 + P) % P))) % P) % P =
        (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) +
        ((1 - a.c0) * (0 - b.c1) + (0 - a.c1) * (1 - b.c0) + 7 * ((0 - a.c2) * (0 - b.c2)))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero, Int.zero_emod]
    rw [hR, halg]
  · have h1 : (2 * ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P) + 2 * P - b.c2 - a.c2) % P =
              (2 * (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) - b.c2 - a.c2) % P := by
      simp only [Int.sub_emod, Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_self, Int.mul_zero, Int.add_zero, Int.zero_emod]
    rw [h1]
    have halg : (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 +
        ((1 - a.c0) * (0 - b.c2) + (0 - a.c1) * (0 - b.c1) + (0 - a.c2) * (1 - b.c0))) =
        2 * (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) - b.c2 - a.c2 := by
      have h0 : (1 - a.c0) * (0 - b.c2) = -b.c2 + a.c0 * b.c2 := by
        rw [Int.sub_mul, Int.one_mul, Int.zero_sub, Int.mul_neg]; omega
      have h2 : (0 - a.c1) * (0 - b.c1) = a.c1 * b.c1 := by simp [Int.neg_mul_neg]
      have h3 : (0 - a.c2) * (1 - b.c0) = -a.c2 + a.c2 * b.c0 := by
        rw [Int.mul_sub, Int.mul_one, Int.zero_sub, Int.neg_mul]; omega
      rw [h0, h2, h3]; omega
    have hR : ((a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P +
        ((1 - a.c0 + P) % P * ((0 - b.c2 + P) % P) + (0 - a.c1 + P) % P * ((0 - b.c1 + P) % P) +
          (0 - a.c2 + P) % P * ((1 - b.c0 + P) % P)) % P) % P =
        (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 +
        ((1 - a.c0) * (0 - b.c2) + (0 - a.c1) * (0 - b.c1) + (0 - a.c2) * (1 - b.c0))) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero, Int.zero_emod]
    rw [hR, halg]

private theorem eqq_enc_24 : ByteArray.mk #[0x18] = encodeScriptNum (Int.ofNat 24) :=
  (encodeScriptNum_of_pos_bytes 24 [0x18] (ByteArray.mk #[0x18]) (by decide) (by decide) rfl (by omega) rfl).symm

private theorem eqq_enc_48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) :=
  (encodeScriptNum_of_pos_bytes 48 [0x30] (ByteArray.mk #[0x30]) (by decide) (by decide) rfl (by omega) rfl).symm

private theorem eqq_fit_nat_small (n : Nat) (hn : n < 1000000) : FitsNum (Int.ofNat n) :=
  fitsNum_of_natAbs_lt (Int.ofNat n) 4 (by decide) (by change n < 256 ^ 4; omega)

private theorem fn76_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (rest alt : List ByteArray) :
    ∀ (m : Nat) (buf : ByteArray) (x acc : EF3),
      1 ≤ m → buf.size = 24 * m → buf.size ≤ 10000 →
      x.canonical → acc.canonical →
      (∀ i < m, (decodeEF3_24 (buf.extract (24 * i) (24 * (i + 1)))).canonical) →
      RunsTo (165 * m)
        { ops := m2v2FnOps_76, ip := 8, codeSep := cs,
          stack := buf :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 acc) :: rest,
          altStack := alt, controlStack := .loop 7 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_76, ip := 40, codeSep := cs,
          stack := buf.extract (24 * m) buf.size ::
                   encodeScriptNum (pack17 ((List.range m).foldl (fun cur _ => EF3.mul cur cur) x)) ::
                   encodeScriptNum (pack17 (m2v2EqPowAcc acc x (m2v2DecodeEF3Slice buf 0 m))) :: rest,
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 7 false :: ctrl) = true := by
    simpa [executionIsActive] using hact
  have hlk0 : fnLookup fn ByteArray.empty = some m2v2FnBody_46 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46
  have hlk2 : fnLookup fn (encodeScriptNum 2) = some m2v2FnBody_48 :=
    m2v2_lk_small htbl 2 0x02 m2v2FnBody_48
      (encodeScriptNum_of_pos_bytes 2 [0x02] (ByteArray.mk #[0x02]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_48
  have hlk4 : fnLookup fn (encodeScriptNum 4) = some m2v2FnBody_50 :=
    m2v2_lk_small htbl 4 0x04 m2v2FnBody_50
      (encodeScriptNum_of_pos_bytes 4 [0x04] (ByteArray.mk #[0x04]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_50
  intro m
  induction m with
  | zero => intro _ _ _ h1; omega
  | succ k ih =>
    intro buf x acc _ hsz hmax hx hacc hcan
    let z := decodeEF3_24 (buf.extract 0 24)
    have hz : z.canonical := by simpa [z] using hcan 0 (by omega)
    let x2 := EF3.mul x x
    have hx2 : x2.canonical := sc_ef3_mul_canon x x
    let acc1 := EF3.mul acc (EF3.eqFactor z x)
    have hacc1 : acc1.canonical := sc_ef3_mul_canon acc (EF3.eqFactor z x)
    have hEq := eqq_eqFactor_packed x z hx hz
    have hEqComm : EF3.eqFactor x z = EF3.eqFactor z x := by
      unfold EF3.eqFactor
      rw [eqq_ef3_mul_comm x z, eqq_ef3_mul_comm (EF3.oneMinus x) (EF3.oneMinus z)]
    have hfz : FitsNum (pack17 z) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound z hz)
    have hfx : FitsNum (pack17 x) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound x hx)
    have hfxz : FitsNum (pack17 (EF3.mul x z)) :=
      packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ (sc_ef3_mul_canon x z))
    have hfPP : FitsNum P_PACKED :=
      packedBound_fitsNum (M := 2 * PNat) (by unfold PNat; decide)
        ⟨PNat, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
    have htailSz : (buf.extract 24 buf.size).data.size = 24 * k := by
      change (buf.extract 24 buf.size).size = 24 * k
      rw [ba_size_extract _ 24 _ (by omega)]; omega
    have hStep : RunsTo 164
        { ops := m2v2FnOps_76, ip := 8, codeSep := cs,
          stack := buf :: encodeScriptNum (pack17 x) :: encodeScriptNum (pack17 acc) :: rest,
          altStack := alt, controlStack := .loop 7 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_76, ip := 39, codeSep := cs,
          stack := encodeBool (24 * k == 0) :: buf.extract 24 buf.size ::
                   encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 acc1) :: rest,
          altStack := alt, controlStack := .loop 7 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+30+(1+(1+(1+(1+34+(1+(1+(1+(1+34+(1+(1+(1+(1+(1+(1+(1+(1+1+(1+(1+(1+(1+(1+(1+34+(1+(1+(1+(1+0)))))))))))))))))))))))))))))) = 164)
      apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide)
      rw [eqq_enc_24]
      apply rt_split hcfg hactL (by decide) rfl (eqq_fit_nat_small 24 (by decide)) (by omega)
      apply rt_toAlt hactL (by decide) rfl
      apply rt_smallInt 4 hactL (by decide) rfl
      apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by decide) rfl hlk4 decode_m2v2FnBody_50
        ⟨hcfg, rfl, rfl, rfl, buf.extract 0 24, _, by rw [ba_size_extract _ 0 24 (by omega)]; omega, hz, rfl, rfl⟩
      apply rt_over hactL (by decide) rfl
      apply rt_dup hactL (by decide) rfl
      apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
        ⟨hcfg, rfl, rfl, rfl, x, x, _, hx, hx, rfl, rfl⟩
      apply rt_toAlt hactL (by decide) rfl
      apply rt_2dup hactL (by decide) rfl
      apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
        ⟨hcfg, rfl, rfl, rfl, x, z, _, hx, hz, rfl, rfl⟩
      apply rt_dup hactL (by decide) rfl
      apply rt_add hcfg hactL (by decide) rfl hfxz hfxz hEq.1
      apply rt_swap hactL (by decide) rfl
      apply rt_sub hcfg hactL (by decide) rfl hEq.1 hfz hEq.2.1
      apply rt_swap hactL (by decide) rfl
      apply rt_sub hcfg hactL (by decide) rfl hEq.2.1 hfx hEq.2.2.1
      apply rt_smallInt 2 hactL (by decide) rfl
      apply rt_invoke cert_m2v2_fn48_P_PK hactL (by decide) rfl hlk2 decode_m2v2FnBody_48
        ⟨hcfg, rfl, rfl, rfl, rfl⟩
      apply rt_dup hactL (by decide) rfl
      apply rt_add hcfg hactL (by decide) rfl hfPP hfPP hEq.2.2.2.1
      apply rt_add hcfg hactL (by decide) rfl hEq.2.2.1 hEq.2.2.2.1 hEq.2.2.2.2.1
      apply rt_1add hcfg hactL (by decide) rfl hEq.2.2.2.2.1 hEq.2.2.2.2.2.1
      apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK_unred_2x4 hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
        ⟨hcfg, rfl, rfl, rfl, pack17 acc, _, rest,
         sc_packedBound_mono (by omega) (pack17_packedBound acc hacc), hEq.2.2.2.2.2.2.1, rfl,
         by rw [sc_unpack17_pack17 hacc, hEq.2.2.2.2.2.2.2, hEqComm]⟩
      apply rt_fromAlt hactL (by decide) rfl
      apply rt_fromAlt hactL (by decide) rfl
      apply rt_size hactL (by decide) rfl
      rw [htailSz]
      apply rt_not hcfg hactL (by decide) rfl (eqq_fit_nat_small (24 * k) (by omega))
      rw [eqq_notBool (24 * k)]
      exact runsTo_refl _
    cases k with
    | zero =>
      have hExit := runsTo_until_exit
        { ops := m2v2FnOps_76, ip := 39, codeSep := cs,
          stack := encodeBool true :: buf.extract 24 buf.size ::
                   encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 acc1) :: rest,
          altStack := alt, controlStack := .loop 7 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        7 ctrl (encodeBool true) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
      have hAll := runsTo_trans hStep hExit
      have hSlice1 : m2v2DecodeEF3Slice buf 0 1 = [z] := by
        unfold m2v2DecodeEF3Slice
        rw [show List.range 1 = [0] from rfl]
        simp [z]
      have hFold1 : (List.range 1).foldl (fun cur _ => EF3.mul cur cur) x = x2 := by
        rw [show List.range 1 = [0] from rfl]; rfl
      rw [hSlice1, hFold1]
      exact rt_cast_cost (by omega) hAll
    | succ k' =>
      have hNE : (24 * (k' + 1) == 0) = false := by
        rw [beq_eq_false_iff_ne]; omega
      rw [hNE] at hStep
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_76, ip := 39, codeSep := cs,
          stack := encodeBool false :: buf.extract 24 buf.size ::
                   encodeScriptNum (pack17 x2) :: encodeScriptNum (pack17 acc1) :: rest,
          altStack := alt, controlStack := .loop 7 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        7 ctrl (encodeBool false) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
      have hSubCan : ∀ i < k' + 1, (decodeEF3_24 ((buf.extract 24 buf.size).extract (24 * i) (24 * (i + 1)))).canonical := by
        intro i hi
        have he := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
        have h1 : 24 * i + 24 = 24 * (i + 1) := by omega
        have h3 : 24 + 24 * i + 24 = 24 * (i + 1 + 1) := by omega
        have h2 : 24 + 24 * i = 24 * (i + 1) := by omega
        rw [h1, h3, h2] at he; rw [he]; exact hcan (i + 1) (by omega)
      have hts : (buf.extract 24 buf.size).size = 24 * (k' + 1) := htailSz
      have hRest := ih (buf.extract 24 buf.size) x2 acc1 (by omega) hts
        (by rw [hts]; omega) hx2 hacc1 hSubCan
      have hAll := runsTo_trans hStep (runsTo_trans hCont hRest)
      have hTailEq : (buf.extract 24 buf.size).extract (24 * (k' + 1)) (buf.extract 24 buf.size).size =
          buf.extract (24 * (k' + 2)) buf.size := by
        rw [hts]
        have he := ba_extract_extract buf 24 buf.size (24 * (k' + 1)) 0 (by omega) (by omega)
        have h1 : 24 * (k' + 1) + 0 = 24 * (k' + 1) := by omega
        have h2 : 24 + 24 * (k' + 1) = 24 * (k' + 2) := by omega
        have h3 : 24 * (k' + 2) = buf.size := by omega
        rw [h1, h2, h3] at he
        exact he.trans (by rw [h3, Nat.add_zero])
      have hSliceEq : m2v2DecodeEF3Slice buf 0 (k' + 2) = z :: m2v2DecodeEF3Slice (buf.extract 24 buf.size) 0 (k' + 1) := by
        unfold m2v2DecodeEF3Slice
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        have hz0 : decodeEF3_24 (buf.extract (0 + 24 * 0) (0 + 24 * (0 + 1))) = z := rfl
        rw [hz0]
        apply congrArg (z :: ·)
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        simp only [Function.comp]
        have he := ba_extract_extract buf 24 buf.size (24 * i) 24 (by omega) (by omega)
        have h1 : 24 * i + 24 = 24 * (i + 1) := by omega
        have h3 : 24 + 24 * i + 24 = 24 * (i + 1 + 1) := by omega
        have h2 : 24 + 24 * i = 24 * (i + 1) := by omega
        rw [h1, h3, h2] at he
        have h0a : 0 + 24 * (i + 1) = 24 * (i + 1) := by omega
        have h0b : 0 + 24 * (i + 1 + 1) = 24 * (i + 1 + 1) := by omega
        have h0c : 0 + 24 * i = 24 * i := by omega
        rw [h0a, h0b, h0c, ← he]
      have hFoldEq : (List.range (k' + 2)).foldl (fun cur _ => EF3.mul cur cur) x =
          (List.range (k' + 1)).foldl (fun cur _ => EF3.mul cur cur) x2 := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      rw [hTailEq, ← hFoldEq] at hAll
      rw [hSliceEq]
      exact rt_cast_cost (by omega) hAll

/-- **Certified `m2v2FnOps_76` (`id = 0x27`, `EQ_POW_LOOP`, 43 ops, cost `60 + 165 * m`):**
    Independently evaluates `∏_{i=0}^{m-1} eq(z_i, x^{2^i})` in `EF3` with full canonical
    validation of `x` and all `z_i`, returning `(c2, c1, c0)` on the stack. -/
theorem cert_m2v2_fn76_EQ_POW_LOOP :
    FnSpec m2v2FnOps_76 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m : Nat) (zsBuf xBytes : ByteArray) (rest : List ByteArray),
        1 ≤ m ∧ zsBuf.size = 24 * m ∧ zsBuf.size ≤ 10000 ∧
        xBytes.size = 24 ∧ (decodeEF3_24 xBytes).canonical ∧
        (∀ i < m, (decodeEF3_24 (zsBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        cost = 60 + 165 * m ∧
        sin = zsBuf :: xBytes :: rest ∧
        let res := m2v2EqPowSpec (decodeEF3_24 xBytes) (m2v2DecodeEF3Slice zsBuf 0 m)
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, m, zsBuf, xBytes, rest, hm, hsz, hmax, hxsz, hxcan, hzcan, hcost, hsin, hsout⟩
    cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk4 : fnLookup fnOut (encodeScriptNum 4) = some m2v2FnBody_50 :=
    m2v2_lk_small htbl 4 0x04 m2v2FnBody_50
      (encodeScriptNum_of_pos_bytes 4 [0x04] (ByteArray.mk #[0x04]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_50
  have hlk6 : fnLookup fnOut (encodeScriptNum 6) = some m2v2FnBody_52 :=
    m2v2_lk_small htbl 6 0x06 m2v2FnBody_52
      (encodeScriptNum_of_pos_bytes 6 [0x06] (ByteArray.mk #[0x06]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_52
  have hOnePk : pack17 EF3.one = Int.ofNat 1 := by unfold pack17 EF3.one; decide
  have hOneCan : EF3.one.canonical := ⟨⟨by decide, by unfold P; decide⟩, ⟨by decide, pGoldilocks_pos⟩, ⟨by decide, pGoldilocks_pos⟩⟩
  have hPre : RunsTo 38
      { ops := m2v2FnOps_76, ip := 0, codeSep := cs, stack := zsBuf :: xBytes :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_76, ip := 8, codeSep := cs,
        stack := zsBuf :: encodeScriptNum (pack17 (decodeEF3_24 xBytes)) :: encodeScriptNum (pack17 EF3.one) :: rest,
        altStack := altOut, controlStack := .loop 7 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+30+(1+(1+(1+(1+1)))))) = 38)
    apply rt_swap hact (by decide) rfl
    apply rt_smallInt 4 hact (by decide) rfl
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by decide) rfl hlk4 decode_m2v2FnBody_50
      ⟨hcfg, rfl, rfl, rfl, xBytes, zsBuf :: rest, hxsz, hxcan, rfl, rfl⟩
    apply rt_swap hact (by decide) rfl
    apply rt_smallInt 1 hact (by decide) rfl
    rw [← hOnePk]
    apply rt_rot hact (by decide) rfl
    apply rt_rot hact (by decide) rfl
    exact runsTo_begin _ rfl hact (by dsimp only; decide) (by dsimp only; rfl)
  have hLoop := fn76_loop tx idx cfg hcfg fnOut htbl cs ctrl hact rest altOut m zsBuf
    (decodeEF3_24 xBytes) EF3.one hm hsz hmax hxcan hOneCan hzcan
  let res := m2v2EqPowSpec (decodeEF3_24 xBytes) (m2v2DecodeEF3Slice zsBuf 0 m)
  have hResCan : res.canonical := by
    have hAccCan : ∀ (xs : List EF3) (a x : EF3), a.canonical → (m2v2EqPowAcc a x xs).canonical := by
      intro xs; induction xs with
      | nil => intro a x ha; exact ha
      | cons z tl ih => intro a x _; exact ih _ _ (sc_ef3_mul_canon _ _)
    exact hAccCan _ _ _ hOneCan
  have hPost : RunsTo 22
      { ops := m2v2FnOps_76, ip := 40, codeSep := cs,
        stack := zsBuf.extract (24 * m) zsBuf.size ::
                 encodeScriptNum (pack17 ((List.range m).foldl (fun cur _ => EF3.mul cur cur) (decodeEF3_24 xBytes))) ::
                 encodeScriptNum (pack17 res) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_76, ip := m2v2FnOps_76.size, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show m2v2FnOps_76.size = 43 by decide]
    apply rt_cast_cost (by decide : 1+(1+(1+19+0)) = 22)
    apply rt_2drop hact (by decide) rfl
    apply rt_smallInt 6 hact (by decide) rfl
    rcases pack17_packedBound res hResCan with ⟨r0, r1, r2, hr0, hr1, hr2, hResPk⟩
    have hhp : P = Int.ofNat PNat := rfl
    have hB16 : PNat < 128 * 256 ^ 16 := by unfold PNat; decide
    have hResL : Int.ofNat r0 % P = res.c0 ∧ Int.ofNat r1 % P = res.c1 ∧ Int.ofNat r2 % P = res.c2 := by
      have hu := sc_unpack17_pack17 hResCan
      rw [hResPk, unpack17_of_packed (Nat.lt_trans hr0 (by unfold PNat; decide))
        (Nat.lt_trans hr1 (by unfold PNat; decide)) (Nat.lt_trans hr2 (by unfold PNat; decide))] at hu
      exact ⟨congrArg EF3.c0 hu, congrArg EF3.c1 hu, congrArg EF3.c2 hu⟩
    apply rt_invoke cert_m2v2_fn52_UNPK_SK hact (by decide) rfl hlk6 decode_m2v2FnBody_52
      ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, by omega, by omega, by omega, by rw [hResPk],
       by rw [hResL.1, hResL.2.1, hResL.2.2]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans hPre (runsTo_trans hLoop hPost))

/-! ## Section 3: `fn77` (`EQ2_QUAD_TABLE`, `id = 0x28`, 88 ops, cost `2 + 273 * m`) -/

private theorem fn77_size : m2v2FnOps_77.size = 88 := by decide

private theorem fn77_op_of_get {i : Nat} (hi : i < 88) {op : Opcode}
    (h : m2v2FnOps_77[i]'(by rw [fn77_size]; exact hi) = op) :
    m2v2FnOps_77[i]'(by rw [fn77_size]; exact hi) = op := h

private theorem fn77_c3PP_bytes :
    ByteArray.mk #[0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02] =
      encodeScriptNum (3 * P_PACKED) := by
  have hVal : 3 * P_PACKED = Int.ofNat (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) := by
    unfold P_PACKED PNat B136 B272; decide
  rw [hVal]
  exact (encodeScriptNum_of_pos_bytes (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat)))
    [0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x03, 0x00, 0x00, 0x00, 0xfd, 0xff, 0xff, 0xff, 0x02] _
    (by decide) (by decide) (by decide) (by decide) rfl).symm

private theorem fn77_c4PP_bytes :
    ByteArray.mk #[0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
                   0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03] =
      encodeScriptNum (4 * P_PACKED) := by
  have hVal : 4 * P_PACKED = Int.ofNat (4 * PNat + 256 ^ 17 * (4 * PNat + 256 ^ 17 * (4 * PNat))) := by
    unfold P_PACKED PNat B136 B272; decide
  rw [hVal]
  exact (encodeScriptNum_of_pos_bytes (4 * PNat + 256 ^ 17 * (4 * PNat + 256 ^ 17 * (4 * PNat)))
    [0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
     0x04, 0x00, 0x00, 0x00, 0xfc, 0xff, 0xff, 0xff, 0x03] _
    (by decide) (by decide) (by decide) (by decide) rfl).symm

private theorem fn77_c0_pack (z0 z1 : EF3) (hz0 : z0.canonical) (hz1 : z1.canonical) :
    let p := EF3.mul z0 z1
    let c0 := (quadEqCoeffs z0 z1).1
    let w := (pack17 p + 1) + (P_PACKED + P_PACKED) - pack17 z0 - pack17 z1
    FitsNum (pack17 p + 1) ∧ FitsNum ((pack17 p + 1) + (P_PACKED + P_PACKED)) ∧
    FitsNum ((pack17 p + 1) + (P_PACKED + P_PACKED) - pack17 z0) ∧ FitsNum w ∧
    ∃ (w0 w1 w2 : Nat), w0 < 128 * 256 ^ 16 ∧ w1 < 128 * 256 ^ 16 ∧ w2 < 128 * 256 ^ 16 ∧
      w = Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) ∧
      Int.ofNat w0 % P = c0.c0 ∧ Int.ofNat w1 % P = c0.c1 ∧ Int.ofNat w2 % P = c0.c2 := by
  have hpC : (EF3.mul z0 z1).canonical := sc_ef3_mul_canon z0 z1
  have h2PP : P_PACKED + P_PACKED = Int.ofNat (2 * PNat + 256 ^ 17 * (2 * PNat + 256 ^ 17 * (2 * PNat))) := by
    unfold P_PACKED PNat B136 B272; decide
  have hB16 : 8 * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
  have hhp : P = Int.ofNat PNat := rfl
  rcases pack17_packedBound (EF3.mul z0 z1) hpC with ⟨p0, p1, p2, hp0, hp1, hp2, hP⟩
  rcases pack17_packedBound z0 hz0 with ⟨a0, a1, a2, ha0, ha1, ha2, hA⟩
  rcases pack17_packedBound z1 hz1 with ⟨b0, b1, b2, hb0, hb1, hb2, hB⟩
  have hEqLimb : ∀ (e : EF3) (e0 e1 e2 : Nat), e.canonical → e0 < PNat → e1 < PNat → e2 < PNat →
      pack17 e = Int.ofNat (e0 + 256 ^ 17 * (e1 + 256 ^ 17 * e2)) →
      Int.ofNat e0 = e.c0 ∧ Int.ofNat e1 = e.c1 ∧ Int.ofNat e2 = e.c2 := fun e e0 e1 e2 he h0 h1 h2 hpk => by
    have hu := sc_unpack17_pack17 he
    rw [hpk, unpack17_of_packed (Nat.lt_trans h0 (by unfold PNat; decide))
      (Nat.lt_trans h1 (by unfold PNat; decide)) (Nat.lt_trans h2 (by unfold PNat; decide))] at hu
    have he0 : Int.ofNat e0 % P = Int.ofNat e0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h0)
    have he1 : Int.ofNat e1 % P = Int.ofNat e1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h1)
    have he2 : Int.ofNat e2 % P = Int.ofNat e2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h2)
    rw [he0, he1, he2] at hu; cases e; simp only [EF3.mk.injEq] at hu; exact ⟨hu.1, hu.2.1, hu.2.2⟩
  have hP' := hEqLimb _ p0 p1 p2 hpC hp0 hp1 hp2 hP
  have hA' := hEqLimb _ a0 a1 a2 hz0 ha0 ha1 ha2 hA
  have hB' := hEqLimb _ b0 b1 b2 hz1 hb0 hb1 hb2 hB
  let w0 := p0 + 1 + 2 * PNat - a0 - b0
  let w1 := p1 + 2 * PNat - a1 - b1
  let w2 := p2 + 2 * PNat - a2 - b2
  have hw0 : w0 < 128 * 256 ^ 16 := by dsimp [w0]; omega
  have hw1 : w1 < 128 * 256 ^ 16 := by dsimp [w1]; omega
  have hw2 : w2 < 128 * 256 ^ 16 := by dsimp [w2]; omega
  have hW : (pack17 (EF3.mul z0 z1) + 1) + (P_PACKED + P_PACKED) - pack17 z0 - pack17 z1 =
      Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) := by
    rw [hP, hA, hB, h2PP]
    have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + 1 +
        (2 * PNat + 256 ^ 17 * (2 * PNat + 256 ^ 17 * (2 * PNat))) =
        (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) +
        (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
        (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) := by
      have hs : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + 1 = (p0 + 1) + 256 ^ 17 * (p1 + 256 ^ 17 * p2) := by omega
      rw [hs, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]
      exact eqq_pack3_eq (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega)
    have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; simp only [Int.ofNat_eq_natCast]; omega
  have hPB : ∀ (x0 x1 x2 : Nat), x0 < 8 * PNat → x1 < 8 * PNat → x2 < 8 * PNat →
      FitsNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) := fun x0 x1 x2 h0 h1 h2 =>
    packedBound_fitsNum (M := 8 * PNat) (by omega) ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  have hf1 : FitsNum (pack17 (EF3.mul z0 z1) + 1) := by
    have : pack17 (EF3.mul z0 z1) + 1 = Int.ofNat ((p0 + 1) + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) := by
      rw [hP]; simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf2 : FitsNum ((pack17 (EF3.mul z0 z1) + 1) + (P_PACKED + P_PACKED)) := by
    have : (pack17 (EF3.mul z0 z1) + 1) + (P_PACKED + P_PACKED) =
        Int.ofNat ((p0 + 1 + 2 * PNat) + 256 ^ 17 * ((p1 + 2 * PNat) + 256 ^ 17 * (p2 + 2 * PNat))) := by
      rw [hP, h2PP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + 1 +
          (2 * PNat + 256 ^ 17 * (2 * PNat + 256 ^ 17 * (2 * PNat))) =
          (p0 + 1 + 2 * PNat) + 256 ^ 17 * ((p1 + 2 * PNat) + 256 ^ 17 * (p2 + 2 * PNat)) := by
        have hs : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + 1 = (p0 + 1) + 256 ^ 17 * (p1 + 256 ^ 17 * p2) := by omega
        rw [hs, eqq_pack3_add]
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf3 : FitsNum ((pack17 (EF3.mul z0 z1) + 1) + (P_PACKED + P_PACKED) - pack17 z0) := by
    have : (pack17 (EF3.mul z0 z1) + 1) + (P_PACKED + P_PACKED) - pack17 z0 =
        Int.ofNat ((p0 + 1 + 2 * PNat - a0) + 256 ^ 17 * ((p1 + 2 * PNat - a1) + 256 ^ 17 * (p2 + 2 * PNat - a2))) := by
      rw [hP, hA, h2PP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + 1 +
          (2 * PNat + 256 ^ 17 * (2 * PNat + 256 ^ 17 * (2 * PNat))) =
          ((p0 + 1 + 2 * PNat - a0) + 256 ^ 17 * ((p1 + 2 * PNat - a1) + 256 ^ 17 * (p2 + 2 * PNat - a2))) +
          (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) := by
        have hs : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + 1 = (p0 + 1) + 256 ^ 17 * (p1 + 256 ^ 17 * p2) := by omega
        rw [hs, eqq_pack3_add, eqq_pack3_add]
        exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; simp only [Int.ofNat_eq_natCast]; omega
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf4 : FitsNum ((pack17 (EF3.mul z0 z1) + 1) + (P_PACKED + P_PACKED) - pack17 z0 - pack17 z1) := by
    rw [hW]; exact hPB _ _ _ (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega)
  refine ⟨hf1, hf2, hf3, hf4, w0, w1, w2, hw0, hw1, hw2, hW, ?_, ?_, ?_⟩
  · dsimp only [quadEqCoeffs, w0]; rw [← hP'.1, ← hA'.1, ← hB'.1, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [quadEqCoeffs, w1]; rw [← hP'.2.1, ← hA'.2.1, ← hB'.2.1, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [quadEqCoeffs, w2]; rw [← hP'.2.2, ← hA'.2.2, ← hB'.2.2, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega

private theorem fn77_c12_pack (a b p : EF3) (ha : a.canonical) (hb : b.canonical) (hp : p.canonical) :
    let w := (pack17 a + pack17 a + pack17 b + 3 * P_PACKED) - 1 - (pack17 p + pack17 p)
    FitsNum (pack17 a + pack17 a) ∧ FitsNum (pack17 a + pack17 a + pack17 b) ∧
    FitsNum (pack17 a + pack17 a + pack17 b + 3 * P_PACKED) ∧
    FitsNum (pack17 a + pack17 a + pack17 b + 3 * P_PACKED - 1) ∧
    FitsNum (pack17 p + pack17 p) ∧ FitsNum w ∧
    ∃ (w0 w1 w2 : Nat), w0 < 128 * 256 ^ 16 ∧ w1 < 128 * 256 ^ 16 ∧ w2 < 128 * 256 ^ 16 ∧
      w = Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) ∧
      Int.ofNat w0 % P = (2 * a.c0 + b.c0 + 3 * P - 1 - 2 * p.c0) % P ∧
      Int.ofNat w1 % P = (2 * a.c1 + b.c1 + 3 * P - 2 * p.c1) % P ∧
      Int.ofNat w2 % P = (2 * a.c2 + b.c2 + 3 * P - 2 * p.c2) % P := by
  have h3PP : 3 * P_PACKED = Int.ofNat (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) := by
    unfold P_PACKED PNat B136 B272; decide
  have hB16 : 8 * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
  have h1le : 1 ≤ 3 * PNat := by unfold PNat; decide
  have hhp : P = Int.ofNat PNat := rfl
  rcases pack17_packedBound a ha with ⟨a0, a1, a2, ha0, ha1, ha2, hA⟩
  rcases pack17_packedBound b hb with ⟨b0, b1, b2, hb0, hb1, hb2, hB⟩
  rcases pack17_packedBound p hp with ⟨p0, p1, p2, hp0, hp1, hp2, hP⟩
  have hEqLimb : ∀ (e : EF3) (e0 e1 e2 : Nat), e.canonical → e0 < PNat → e1 < PNat → e2 < PNat →
      pack17 e = Int.ofNat (e0 + 256 ^ 17 * (e1 + 256 ^ 17 * e2)) →
      Int.ofNat e0 = e.c0 ∧ Int.ofNat e1 = e.c1 ∧ Int.ofNat e2 = e.c2 := fun e e0 e1 e2 he h0 h1 h2 hpk => by
    have hu := sc_unpack17_pack17 he
    rw [hpk, unpack17_of_packed (Nat.lt_trans h0 (by unfold PNat; decide))
      (Nat.lt_trans h1 (by unfold PNat; decide)) (Nat.lt_trans h2 (by unfold PNat; decide))] at hu
    have he0 : Int.ofNat e0 % P = Int.ofNat e0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h0)
    have he1 : Int.ofNat e1 % P = Int.ofNat e1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h1)
    have he2 : Int.ofNat e2 % P = Int.ofNat e2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h2)
    rw [he0, he1, he2] at hu; cases e; simp only [EF3.mk.injEq] at hu; exact ⟨hu.1, hu.2.1, hu.2.2⟩
  have hA' := hEqLimb _ a0 a1 a2 ha ha0 ha1 ha2 hA
  have hB' := hEqLimb _ b0 b1 b2 hb hb0 hb1 hb2 hB
  have hP' := hEqLimb _ p0 p1 p2 hp hp0 hp1 hp2 hP
  have hPB : ∀ (x0 x1 x2 : Nat), x0 < 8 * PNat → x1 < 8 * PNat → x2 < 8 * PNat →
      FitsNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) := fun x0 x1 x2 h0 h1 h2 =>
    packedBound_fitsNum (M := 8 * PNat) (by omega) ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  let w0 := 2 * a0 + b0 + 3 * PNat - 1 - 2 * p0
  let w1 := 2 * a1 + b1 + 3 * PNat - 2 * p1
  let w2 := 2 * a2 + b2 + 3 * PNat - 2 * p2
  have hW : (pack17 a + pack17 a + pack17 b + 3 * P_PACKED) - 1 - (pack17 p + pack17 p) =
      Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) := by
    rw [hA, hB, hP, h3PP]
    have hnat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
        (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) +
        (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) =
        (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) + 1 +
        (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) := by
      have hs : (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) + 1 = (w0 + 1) + 256 ^ 17 * (w1 + 256 ^ 17 * w2) := by omega
      rw [hs, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]
      exact eqq_pack3_eq (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega)
    have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; simp only [Int.ofNat_eq_natCast]; omega
  have hf2a : FitsNum (pack17 a + pack17 a) := by
    have : pack17 a + pack17 a = Int.ofNat ((2 * a0) + 256 ^ 17 * ((2 * a1) + 256 ^ 17 * (2 * a2))) := by
      rw [hA]
      have hnat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) =
          2 * a0 + 256 ^ 17 * (2 * a1 + 256 ^ 17 * (2 * a2)) := by
        rw [eqq_pack3_add]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf2ab : FitsNum (pack17 a + pack17 a + pack17 b) := by
    have : pack17 a + pack17 a + pack17 b = Int.ofNat ((2 * a0 + b0) + 256 ^ 17 * ((2 * a1 + b1) + 256 ^ 17 * (2 * a2 + b2))) := by
      rw [hA, hB]
      have hnat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
          (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) =
          (2 * a0 + b0) + 256 ^ 17 * ((2 * a1 + b1) + 256 ^ 17 * (2 * a2 + b2)) := by
        rw [eqq_pack3_add, eqq_pack3_add]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf3p : FitsNum (pack17 a + pack17 a + pack17 b + 3 * P_PACKED) := by
    have : pack17 a + pack17 a + pack17 b + 3 * P_PACKED =
        Int.ofNat ((2 * a0 + b0 + 3 * PNat) + 256 ^ 17 * ((2 * a1 + b1 + 3 * PNat) + 256 ^ 17 * (2 * a2 + b2 + 3 * PNat))) := by
      rw [hA, hB, h3PP]
      have hnat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
          (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) +
          (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) =
          (2 * a0 + b0 + 3 * PNat) + 256 ^ 17 * ((2 * a1 + b1 + 3 * PNat) + 256 ^ 17 * (2 * a2 + b2 + 3 * PNat)) := by
        rw [eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf3p1 : FitsNum (pack17 a + pack17 a + pack17 b + 3 * P_PACKED - 1) := by
    have : pack17 a + pack17 a + pack17 b + 3 * P_PACKED - 1 =
        Int.ofNat ((2 * a0 + b0 + 3 * PNat - 1) + 256 ^ 17 * ((2 * a1 + b1 + 3 * PNat) + 256 ^ 17 * (2 * a2 + b2 + 3 * PNat))) := by
      rw [hA, hB, h3PP]
      have hnat : (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) +
          (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) +
          (3 * PNat + 256 ^ 17 * (3 * PNat + 256 ^ 17 * (3 * PNat))) =
          ((2 * a0 + b0 + 3 * PNat - 1) + 256 ^ 17 * ((2 * a1 + b1 + 3 * PNat) + 256 ^ 17 * (2 * a2 + b2 + 3 * PNat))) + 1 := by
        have hs : ((2 * a0 + b0 + 3 * PNat - 1) + 256 ^ 17 * ((2 * a1 + b1 + 3 * PNat) + 256 ^ 17 * (2 * a2 + b2 + 3 * PNat))) + 1 =
            ((2 * a0 + b0 + 3 * PNat - 1) + 1) + 256 ^ 17 * ((2 * a1 + b1 + 3 * PNat) + 256 ^ 17 * (2 * a2 + b2 + 3 * PNat)) := by omega
        rw [hs, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]
        exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; simp only [Int.ofNat_eq_natCast]; omega
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf2p : FitsNum (pack17 p + pack17 p) := by
    have : pack17 p + pack17 p = Int.ofNat ((2 * p0) + 256 ^ 17 * ((2 * p1) + 256 ^ 17 * (2 * p2))) := by
      rw [hP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) + (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) =
          2 * p0 + 256 ^ 17 * (2 * p1 + 256 ^ 17 * (2 * p2)) := by
        rw [eqq_pack3_add]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hfW : FitsNum ((pack17 a + pack17 a + pack17 b + 3 * P_PACKED) - 1 - (pack17 p + pack17 p)) := by
    rw [hW]; exact hPB _ _ _ (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega)
  refine ⟨hf2a, hf2ab, hf3p, hf3p1, hf2p, hfW, w0, w1, w2, by dsimp [w0]; omega, by dsimp [w1]; omega, by dsimp [w2]; omega, hW, ?_, ?_, ?_⟩
  · dsimp only [w0]; rw [← hA'.1, ← hB'.1, ← hP'.1, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [w1]; rw [← hA'.2.1, ← hB'.2.1, ← hP'.2.1, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [w2]; rw [← hA'.2.2, ← hB'.2.2, ← hP'.2.2, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega

private theorem fn77_c3_pack (z0 z1 : EF3) (hz0 : z0.canonical) (hz1 : z1.canonical) :
    let p := EF3.mul z0 z1
    let c3 := (quadEqCoeffs z0 z1).2.2.2
    let p4 := pack17 p * Int.ofNat (2 ^ 2)
    let w := (p4 + 1) + 4 * P_PACKED - (pack17 z1 + pack17 z1) - (pack17 z0 + pack17 z0)
    FitsNum p4 ∧ FitsNum (p4 + 1) ∧ FitsNum ((p4 + 1) + 4 * P_PACKED) ∧
    FitsNum ((p4 + 1) + 4 * P_PACKED - (pack17 z1 + pack17 z1)) ∧ FitsNum w ∧
    ∃ (w0 w1 w2 : Nat), w0 < 128 * 256 ^ 16 ∧ w1 < 128 * 256 ^ 16 ∧ w2 < 128 * 256 ^ 16 ∧
      w = Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) ∧
      Int.ofNat w0 % P = c3.c0 ∧ Int.ofNat w1 % P = c3.c1 ∧ Int.ofNat w2 % P = c3.c2 := by
  have hpC : (EF3.mul z0 z1).canonical := sc_ef3_mul_canon z0 z1
  have h4PP : 4 * P_PACKED = Int.ofNat (4 * PNat + 256 ^ 17 * (4 * PNat + 256 ^ 17 * (4 * PNat))) := by
    unfold P_PACKED PNat B136 B272; decide
  have hB16 : 9 * PNat < 128 * 256 ^ 16 := by unfold PNat; decide
  have hhp : P = Int.ofNat PNat := rfl
  rcases pack17_packedBound (EF3.mul z0 z1) hpC with ⟨p0, p1, p2, hp0, hp1, hp2, hP⟩
  rcases pack17_packedBound z0 hz0 with ⟨a0, a1, a2, ha0, ha1, ha2, hA⟩
  rcases pack17_packedBound z1 hz1 with ⟨b0, b1, b2, hb0, hb1, hb2, hB⟩
  have hEqLimb : ∀ (e : EF3) (e0 e1 e2 : Nat), e.canonical → e0 < PNat → e1 < PNat → e2 < PNat →
      pack17 e = Int.ofNat (e0 + 256 ^ 17 * (e1 + 256 ^ 17 * e2)) →
      Int.ofNat e0 = e.c0 ∧ Int.ofNat e1 = e.c1 ∧ Int.ofNat e2 = e.c2 := fun e e0 e1 e2 he h0 h1 h2 hpk => by
    have hu := sc_unpack17_pack17 he
    rw [hpk, unpack17_of_packed (Nat.lt_trans h0 (by unfold PNat; decide))
      (Nat.lt_trans h1 (by unfold PNat; decide)) (Nat.lt_trans h2 (by unfold PNat; decide))] at hu
    have he0 : Int.ofNat e0 % P = Int.ofNat e0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h0)
    have he1 : Int.ofNat e1 % P = Int.ofNat e1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h1)
    have he2 : Int.ofNat e2 % P = Int.ofNat e2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h2)
    rw [he0, he1, he2] at hu; cases e; simp only [EF3.mk.injEq] at hu; exact ⟨hu.1, hu.2.1, hu.2.2⟩
  have hP' := hEqLimb _ p0 p1 p2 hpC hp0 hp1 hp2 hP
  have hA' := hEqLimb _ a0 a1 a2 hz0 ha0 ha1 ha2 hA
  have hB' := hEqLimb _ b0 b1 b2 hz1 hb0 hb1 hb2 hB
  have hPB : ∀ (x0 x1 x2 : Nat), x0 < 9 * PNat → x1 < 9 * PNat → x2 < 9 * PNat →
      FitsNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) := fun x0 x1 x2 h0 h1 h2 =>
    packedBound_fitsNum (M := 9 * PNat) (by omega) ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  let w0 := 4 * p0 + 1 + 4 * PNat - 2 * b0 - 2 * a0
  let w1 := 4 * p1 + 4 * PNat - 2 * b1 - 2 * a1
  let w2 := 4 * p2 + 4 * PNat - 2 * b2 - 2 * a2
  have hW : (pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1) + 4 * P_PACKED - (pack17 z1 + pack17 z1) - (pack17 z0 + pack17 z0) =
      Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) := by
    rw [hP, hA, hB, h4PP]
    have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) * 4 + 1 +
        (4 * PNat + 256 ^ 17 * (4 * PNat + 256 ^ 17 * (4 * PNat))) =
        (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) +
        ((b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) +
        ((a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2)) + (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) := by
      rw [eqq_pack3_scale]
      have hs : (p0 * 4 + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4))) + 1 =
          (p0 * 4 + 1) + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4)) := by omega
      rw [hs, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]
      exact eqq_pack3_eq (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega)
    have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hi; simp only [Int.ofNat_eq_natCast]; omega
  have hf4p : FitsNum (pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2)) := by
    have : pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) = Int.ofNat ((4 * p0) + 256 ^ 17 * ((4 * p1) + 256 ^ 17 * (4 * p2))) := by
      rw [hP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) * 4 = 4 * p0 + 256 ^ 17 * (4 * p1 + 256 ^ 17 * (4 * p2)) := by
        rw [eqq_pack3_scale]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf4p1 : FitsNum (pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1) := by
    have : pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1 = Int.ofNat ((4 * p0 + 1) + 256 ^ 17 * ((4 * p1) + 256 ^ 17 * (4 * p2))) := by
      rw [hP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) * 4 + 1 = (4 * p0 + 1) + 256 ^ 17 * (4 * p1 + 256 ^ 17 * (4 * p2)) := by
        rw [eqq_pack3_scale]
        have hs : (p0 * 4 + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4))) + 1 =
            (p0 * 4 + 1) + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4)) := by omega
        rw [hs]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hf4p4P : FitsNum (pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1 + 4 * P_PACKED) := by
    have : pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1 + 4 * P_PACKED =
        Int.ofNat ((4 * p0 + 1 + 4 * PNat) + 256 ^ 17 * ((4 * p1 + 4 * PNat) + 256 ^ 17 * (4 * p2 + 4 * PNat))) := by
      rw [hP, h4PP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) * 4 + 1 +
          (4 * PNat + 256 ^ 17 * (4 * PNat + 256 ^ 17 * (4 * PNat))) =
          (4 * p0 + 1 + 4 * PNat) + 256 ^ 17 * ((4 * p1 + 4 * PNat) + 256 ^ 17 * (4 * p2 + 4 * PNat)) := by
        rw [eqq_pack3_scale]
        have hs : (p0 * 4 + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4))) + 1 =
            (p0 * 4 + 1) + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4)) := by omega
        rw [hs, eqq_pack3_add]; exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hi; exact hi
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hfSubB : FitsNum (pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1 + 4 * P_PACKED - (pack17 z1 + pack17 z1)) := by
    have : pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1 + 4 * P_PACKED - (pack17 z1 + pack17 z1) =
        Int.ofNat ((4 * p0 + 1 + 4 * PNat - 2 * b0) + 256 ^ 17 * ((4 * p1 + 4 * PNat - 2 * b1) + 256 ^ 17 * (4 * p2 + 4 * PNat - 2 * b2))) := by
      rw [hP, hB, h4PP]
      have hnat : (p0 + 256 ^ 17 * (p1 + 256 ^ 17 * p2)) * 4 + 1 +
          (4 * PNat + 256 ^ 17 * (4 * PNat + 256 ^ 17 * (4 * PNat))) =
          ((4 * p0 + 1 + 4 * PNat - 2 * b0) + 256 ^ 17 * ((4 * p1 + 4 * PNat - 2 * b1) + 256 ^ 17 * (4 * p2 + 4 * PNat - 2 * b2))) +
          ((b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2)) + (b0 + 256 ^ 17 * (b1 + 256 ^ 17 * b2))) := by
        rw [eqq_pack3_scale]
        have hs : (p0 * 4 + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4))) + 1 =
            (p0 * 4 + 1) + 256 ^ 17 * (p1 * 4 + 256 ^ 17 * (p2 * 4)) := by omega
        rw [hs, eqq_pack3_add, eqq_pack3_add, eqq_pack3_add]
        exact eqq_pack3_eq (by omega) (by omega) (by omega)
      have hi := congrArg Int.ofNat hnat; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hi; simp only [Int.ofNat_eq_natCast]; omega
    rw [this]; exact hPB _ _ _ (by omega) (by omega) (by omega)
  have hfW : FitsNum ((pack17 (EF3.mul z0 z1) * Int.ofNat (2 ^ 2) + 1) + 4 * P_PACKED - (pack17 z1 + pack17 z1) - (pack17 z0 + pack17 z0)) := by
    rw [hW]; exact hPB _ _ _ (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega)
  refine ⟨hf4p, hf4p1, hf4p4P, hfSubB, hfW, w0, w1, w2, by dsimp [w0]; omega, by dsimp [w1]; omega, by dsimp [w2]; omega, hW, ?_, ?_, ?_⟩
  · dsimp only [quadEqCoeffs, w0]; rw [← hP'.1, ← hA'.1, ← hB'.1, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [quadEqCoeffs, w1]; rw [← hP'.2.1, ← hA'.2.1, ← hB'.2.1, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega
  · dsimp only [quadEqCoeffs, w2]; rw [← hP'.2.2, ← hA'.2.2, ← hB'.2.2, hhp]; apply congrArg (· % Int.ofNat PNat); simp only [Int.ofNat_eq_natCast]; omega

private theorem fn77_iter (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (buf : ByteArray) (hbuf : 48 ≤ buf.size) (hmax : buf.size ≤ 10000)
    (hz0 : (decodeEF3_24 (buf.extract 0 24)).canonical)
    (hz1 : (decodeEF3_24 (buf.extract 24 48)).canonical)
    (stk alt : List ByteArray) :
    let (c0, c1, c2, c3) := quadEqCoeffs (decodeEF3_24 (buf.extract 0 24)) (decodeEF3_24 (buf.extract 24 48))
    RunsTo 272
      { ops := m2v2FnOps_77, ip := 1, codeSep := cs, stack := buf :: stk,
        altStack := alt, controlStack := .loop 0 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := 86, codeSep := cs,
        stack := encodeBool (buf.size - 48 == 0) :: buf.extract 48 buf.size ::
                 encodeScriptNum (pack17 c3) :: encodeScriptNum (pack17 c2) ::
                 encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: stk,
        altStack := alt, controlStack := .loop 0 false :: ctrl,
        fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 0 false :: ctrl) = true := by
    simpa [executionIsActive] using hact
  have hlk0 : fnLookup fn ByteArray.empty = some m2v2FnBody_46 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46
  have hlk1 : fnLookup fn (encodeScriptNum 1) = some m2v2FnBody_47 :=
    m2v2_lk_small htbl 1 0x01 m2v2FnBody_47
      (encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_47
  have hlk2 : fnLookup fn (encodeScriptNum 2) = some m2v2FnBody_48 :=
    m2v2_lk_small htbl 2 0x02 m2v2FnBody_48
      (encodeScriptNum_of_pos_bytes 2 [0x02] (ByteArray.mk #[0x02]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_48
  have hlk4 : fnLookup fn (encodeScriptNum 4) = some m2v2FnBody_50 :=
    m2v2_lk_small htbl 4 0x04 m2v2FnBody_50
      (encodeScriptNum_of_pos_bytes 4 [0x04] (ByteArray.mk #[0x04]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_50
  have h48sz : (buf.extract 0 48).size = 48 := by rw [ba_size_extract _ 0 48 (by omega)]; omega
  have he0 : (buf.extract 0 48).extract 0 24 = buf.extract 0 24 := by
    have := ba_extract_extract buf 0 48 0 24 (by omega) (by omega); simpa using this
  have he1 : (buf.extract 0 48).extract 24 (buf.extract 0 48).size = buf.extract 24 48 := by
    rw [h48sz]; have := ba_extract_extract buf 0 48 24 24 (by omega) (by omega); simpa using this
  let z0 := decodeEF3_24 (buf.extract 0 24)
  let z1 := decodeEF3_24 (buf.extract 24 48)
  let p := EF3.mul z0 z1
  have hpC : p.canonical := sc_ef3_mul_canon z0 z1
  let cc := quadEqCoeffs z0 z1
  let c0 := cc.1; let c1 := cc.2.1; let c2 := cc.2.2.1; let c3 := cc.2.2.2
  have hfz0 : FitsNum (pack17 z0) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound z0 hz0)
  have hfz1 : FitsNum (pack17 z1) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound z1 hz1)
  have hfp : FitsNum (pack17 p) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound p hpC)
  have hfPP : FitsNum P_PACKED :=
    packedBound_fitsNum (M := 2 * PNat) (by unfold PNat; decide)
      ⟨PNat, PNat, PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
  have hf2PP : FitsNum (P_PACKED + P_PACKED) :=
    packedBound_fitsNum (M := 3 * PNat) (by unfold PNat; decide)
      ⟨2 * PNat, 2 * PNat, 2 * PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
  have hf3PP : FitsNum (3 * P_PACKED) :=
    packedBound_fitsNum (M := 4 * PNat) (by unfold PNat; decide)
      ⟨3 * PNat, 3 * PNat, 3 * PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
  have hf4PP : FitsNum (4 * P_PACKED) :=
    packedBound_fitsNum (M := 5 * PNat) (by unfold PNat; decide)
      ⟨4 * PNat, 4 * PNat, 4 * PNat, by unfold PNat; decide, by unfold PNat; decide, by unfold PNat; decide, by unfold P_PACKED PNat B136 B272; decide⟩
  have hC0 := fn77_c0_pack z0 z1 hz0 hz1
  have hC1 := fn77_c12_pack z0 z1 p hz0 hz1 hpC
  have hC2 := fn77_c12_pack z1 z0 p hz1 hz0 hpC
  have hC3 := fn77_c3_pack z0 z1 hz0 hz1
  have hP1 : RunsTo 108
      { ops := m2v2FnOps_77, ip := 1, codeSep := cs, stack := buf :: stk,
        altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := 15, codeSep := cs,
        stack := encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h24_48 : 24 ≤ (buf.extract 0 48).size := by rw [h48sz]; decide
    have h24a : (buf.extract 24 48).size = 24 := by
      clear hC0 hC1 hC2 hC3; rw [ba_size_extract _ 24 48 (by omega)]; omega
    have h24b : (buf.extract 0 24).size = 24 := by
      clear hC0 hC1 hC2 hC3; rw [ba_size_extract _ 0 24 (by omega)]; omega
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+30+(1+(1+(1+30+(1+(1+(1+(1+34+0))))))))))))) = 108)
    apply rt_push (.direct 1) _ hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [eqq_enc_48]
    apply rt_split hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 48 (by decide)) hbuf
    apply rt_toAlt hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_push (.direct 1) _ hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [eqq_enc_24]
    apply rt_split hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 24 (by decide)) h24_48
    rw [he0, he1]
    apply rt_smallInt 4 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk4 decode_m2v2FnBody_50
      ⟨hcfg, rfl, rfl, rfl, buf.extract 24 48, _, h24a, hz1, rfl, rfl⟩
    apply rt_swap hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_smallInt 4 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk4 decode_m2v2FnBody_50
      ⟨hcfg, rfl, rfl, rfl, buf.extract 0 24, _, h24b, hz0, rfl, rfl⟩
    apply rt_swap hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_2dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_push .op0 ByteArray.empty hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk0 decode_m2v2FnBody_46
      ⟨hcfg, rfl, rfl, rfl, z0, z1, _, hz0, hz1, rfl, rfl⟩
    exact runsTo_refl _
  have hP2 : RunsTo 39
      { ops := m2v2FnOps_77, ip := 15, codeSep := cs,
        stack := encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := 30, codeSep := cs,
        stack := encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rcases hC0 with ⟨hf1, hf2, hf3, hf4, w0, w1, w2, hw0, hw1, hw2, hW, hc0, hc1, hc2⟩
    apply rt_cast_cost (rfl : 1+(1+(1+(1+1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+23+0)))))))))))))) = 39)
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_1add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfp hf1
    apply rt_smallInt 2 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn48_P_PK hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfPP hfPP hf2PP
    have hP0 := fn77_c3_pack z0 z1 hz0 hz1
    clear hP0
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf1 hf2PP hf2
    apply rt_smallInt 3 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf2 hfz0 hf3
    apply rt_smallInt 2 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 2 (by decide)) rfl
    apply rt_sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf3 hfz1 hf4
    apply rt_smallInt 1 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, w0, w1, w2, _, hw0, hw1, hw2, by rw [hW], by rw [hc0, hc1, hc2]⟩
    exact runsTo_refl _
  have hP3 : RunsTo 40
      { ops := m2v2FnOps_77, ip := 30, codeSep := cs,
        stack := encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := 47, codeSep := cs,
        stack := encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rcases hC1 with ⟨hf2a, hf2ab, hf3p, hf3p1, hf2p, hfW, w0, w1, w2, hw0, hw1, hw2, hW, hc0, hc1, hc2⟩
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+23+0)))))))))))))))) = 40)
    apply rt_smallInt 3 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfz0 hfz0 hf2a
    apply rt_smallInt 3 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf2a hfz1 hf2ab
    apply rt_push (.direct 43) _ hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [fn77_c3PP_bytes]
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf2ab hf3PP hf3p
    apply rt_1sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf3p hf3p1
    apply rt_smallInt 2 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 2 (by decide)) rfl
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfp hfp hf2p
    apply rt_sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf3p1 hf2p hfW
    apply rt_smallInt 1 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, w0, w1, w2, _, hw0, hw1, hw2, by rw [hW], by rw [hc0, hc1, hc2]⟩
    exact runsTo_refl _
  have hP4 : RunsTo 40
      { ops := m2v2FnOps_77, ip := 47, codeSep := cs,
        stack := encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := 64, codeSep := cs,
        stack := encodeScriptNum (pack17 c2) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rcases hC2 with ⟨hf2a, hf2ab, hf3p, hf3p1, hf2p, hfW, w0, w1, w2, hw0, hw1, hw2, hW, hc0, hc1, hc2⟩
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+23+0)))))))))))))))) = 40)
    apply rt_smallInt 3 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfz1 hfz1 hf2a
    apply rt_smallInt 5 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 5 (by decide)) rfl
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf2a hfz0 hf2ab
    apply rt_push (.direct 43) _ hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [fn77_c3PP_bytes]
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf2ab hf3PP hf3p
    apply rt_1sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf3p hf3p1
    apply rt_smallInt 3 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_pick hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfp hfp hf2p
    apply rt_sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf3p1 hf2p hfW
    apply rt_smallInt 1 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, w0, w1, w2, _, hw0, hw1, hw2, by rw [hW], by rw [hc0, hc1, hc2]⟩
    exact runsTo_refl _
  have hP5 : RunsTo 45
      { ops := m2v2FnOps_77, ip := 64, codeSep := cs,
        stack := encodeScriptNum (pack17 c2) :: encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: encodeScriptNum (pack17 p) :: encodeScriptNum (pack17 z1) :: encodeScriptNum (pack17 z0) :: stk,
        altStack := buf.extract 48 buf.size :: alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := 86, codeSep := cs,
        stack := encodeBool (buf.size - 48 == 0) :: buf.extract 48 buf.size ::
                 encodeScriptNum (pack17 c3) :: encodeScriptNum (pack17 c2) ::
                 encodeScriptNum (pack17 c1) :: encodeScriptNum (pack17 c0) :: stk,
        altStack := alt, controlStack := .loop 0 false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rcases hC3 with ⟨hf4p, hf4p1, hf4p4P, hfSubB, hfW, w0, w1, w2, hw0, hw1, hw2, hW, hc0, hc1, hc2⟩
    have hf2z0 := hC1.1
    have hf2z1 := hC2.1
    have hts : (buf.extract 48 buf.size).data.size = buf.size - 48 := by
      clear hC0 hC1 hC2 hW hw0 hw1 hw2 hc0 hc1 hc2
      change (buf.extract 48 buf.size).size = buf.size - 48
      rw [ba_size_extract _ 48 _ (by omega)]; omega
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+23+(1+(1+(1+0))))))))))))))))))))) = 45)
    apply rt_smallInt 3 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_roll hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_smallInt 2 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_lshift hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfp (eqq_fit_nat_small 2 (by decide)) (by decide) hf4p
    apply rt_1add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf4p hf4p1
    apply rt_push (.direct 43) _ hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (by decide) (by decide)
    rw [fn77_c4PP_bytes]
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf4p1 hf4PP hf4p4P
    apply rt_smallInt 4 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_roll hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 4 (by decide)) rfl
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfz1 hfz1 hf2z1
    apply rt_sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hf4p4P hf2z1 hfSubB
    apply rt_smallInt 4 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_roll hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small 4 (by decide)) rfl
    apply rt_dup hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_add hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfz0 hfz0 hf2z0
    apply rt_sub hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hfSubB hf2z0 hfW
    apply rt_smallInt 1 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_invoke cert_m2v2_fn47_CANON17 hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, w0, w1, w2, _, hw0, hw1, hw2, by rw [hW], by rw [hc0, hc1, hc2]⟩
    apply rt_fromAlt hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    apply rt_size hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    rw [hts]
    have hsubMax : buf.size - 48 < 1000000 := by clear hC0 hC1 hC2 hW hw0 hw1 hw2 hc0 hc1 hc2; omega
    apply rt_not hcfg hactL (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl) (eqq_fit_nat_small (buf.size - 48) hsubMax)
    rw [eqq_notBool]
    exact runsTo_refl _
  exact rt_cast_cost (rfl : 108 + (39 + (40 + (40 + 45))) = 272) (runsTo_trans hP1 (runsTo_trans hP2 (runsTo_trans hP3 (runsTo_trans hP4 hP5))))

private theorem quadTableStack_append (xs ys : List (EF3 × EF3 × EF3 × EF3)) :
    quadTableStack (xs ++ ys) = quadTableStack xs ++ quadTableStack ys := by
  induction xs with
  | nil => rfl
  | cons e tl ih =>
    rcases e with ⟨c0, c1, c2, c3⟩
    simp only [List.cons_append, quadTableStack, ih]

private theorem fn77_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true) (alt : List ByteArray) :
    ∀ (m : Nat) (buf : ByteArray) (stk : List ByteArray),
      1 ≤ m → buf.size = 48 * m → buf.size ≤ 10000 →
      (∀ i < m, (decodeEF3_24 (buf.extract (48 * i) (48 * i + 24))).canonical ∧
                (decodeEF3_24 (buf.extract (48 * i + 24) (48 * i + 48))).canonical) →
      RunsTo (273 * m)
        { ops := m2v2FnOps_77, ip := 1, codeSep := cs, stack := buf :: stk,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_77, ip := 87, codeSep := cs,
          stack := buf.extract (48 * m) buf.size :: (quadTableStack (quadTableEntries buf m) ++ stk),
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  intro m; induction m with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro buf stk _ hsz hmax hcan
    have h0 := hcan 0 (by omega)
    have hStep := fn77_iter tx idx cfg hcfg fn htbl cs ctrl hact buf (by omega) hmax
      (by simpa using h0.1) (by simpa using h0.2) stk alt
    rw [show buf.size - 48 = 48 * k by omega] at hStep
    let e0 := quadEqCoeffs (decodeEF3_24 (buf.extract 0 24)) (decodeEF3_24 (buf.extract 24 48))
    cases k with
    | zero =>
      have hExit := runsTo_until_exit
        { ops := m2v2FnOps_77, ip := 86, codeSep := cs,
          stack := encodeBool true :: buf.extract 48 buf.size ::
                   encodeScriptNum (pack17 e0.2.2.2) :: encodeScriptNum (pack17 e0.2.2.1) ::
                   encodeScriptNum (pack17 e0.2.1) :: encodeScriptNum (pack17 e0.1) :: stk,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl (encodeBool true) _ rfl hact (by dsimp only; rw [fn77_size]; omega) (by dsimp only; exact fn77_op_of_get (by decide) rfl) rfl rfl (by decide)
      have hAll := runsTo_trans hStep hExit
      have hQ1 : quadTableEntries buf 1 = [e0] := by
        unfold quadTableEntries
        rw [show List.range 1 = [0] from rfl]
        simp [e0]
      rw [hQ1]; exact rt_cast_cost (by omega) hAll
    | succ k' =>
      have hNE : (48 * (k' + 1) == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hNE] at hStep
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_77, ip := 86, codeSep := cs,
          stack := encodeBool false :: buf.extract 48 buf.size ::
                   encodeScriptNum (pack17 e0.2.2.2) :: encodeScriptNum (pack17 e0.2.2.1) ::
                   encodeScriptNum (pack17 e0.2.1) :: encodeScriptNum (pack17 e0.1) :: stk,
          altStack := alt, controlStack := .loop 0 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        0 ctrl (encodeBool false) _ rfl hact (by dsimp only; rw [fn77_size]; omega) (by dsimp only; exact fn77_op_of_get (by decide) rfl) rfl rfl (by decide)
      have htailSz : (buf.extract 48 buf.size).size = 48 * (k' + 1) := by
        rw [ba_size_extract _ 48 _ (by omega)]; omega
      have hSubCan : ∀ i < k' + 1,
          (decodeEF3_24 ((buf.extract 48 buf.size).extract (48 * i) (48 * i + 24))).canonical ∧
          (decodeEF3_24 ((buf.extract 48 buf.size).extract (48 * i + 24) (48 * i + 48))).canonical := by
        intro i hi
        have ha := ba_extract_extract buf 48 buf.size (48 * i) 24 (by omega) (by omega)
        have hb := ba_extract_extract buf 48 buf.size (48 * i + 24) 24 (by omega) (by omega)
        rw [show 48 + 48 * i = 48 * (i + 1) by omega] at ha
        rw [show 48 * i + 24 + 24 = 48 * i + 48 by omega, show 48 + (48 * i + 24) = 48 * (i + 1) + 24 by omega,
            show 48 * (i + 1) + 24 + 24 = 48 * (i + 1) + 48 by omega] at hb
        rw [ha, hb]; exact hcan (i + 1) (by omega)
      have hRest := ih (buf.extract 48 buf.size)
        (encodeScriptNum (pack17 e0.2.2.2) :: encodeScriptNum (pack17 e0.2.2.1) ::
         encodeScriptNum (pack17 e0.2.1) :: encodeScriptNum (pack17 e0.1) :: stk)
        (by omega) htailSz (by rw [htailSz]; omega) hSubCan
      have hAll := runsTo_trans hStep (runsTo_trans hCont hRest)
      have hTailEq : (buf.extract 48 buf.size).extract (48 * (k' + 1)) (buf.extract 48 buf.size).size =
          buf.extract (48 * (k' + 2)) buf.size := by
        rw [htailSz]
        have he := ba_extract_extract buf 48 buf.size (48 * (k' + 1)) 0 (by omega) (by omega)
        have h1 : 48 * (k' + 1) + 0 = 48 * (k' + 1) := by omega
        have h2 : 48 + 48 * (k' + 1) = 48 * (k' + 2) := by omega
        have h3 : 48 * (k' + 2) = buf.size := by omega
        rw [h1, h2, h3] at he
        exact he.trans (by rw [h3, Nat.add_zero])
      have hEntEq : quadTableEntries buf (k' + 2) = quadTableEntries (buf.extract 48 buf.size) (k' + 1) ++ [e0] := by
        unfold quadTableEntries
        rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.map_map]
        have h0 : quadEqCoeffs (decodeEF3_24 (buf.extract (48 * 0) (48 * 0 + 24)))
            (decodeEF3_24 (buf.extract (48 * 0 + 24) (48 * 0 + 48))) = e0 := rfl
        rw [h0]
        apply congrArg (· ++ [e0])
        apply congrArg List.reverse
        apply List.map_congr_left
        intro i hi; rw [List.mem_range] at hi; simp only [Function.comp]
        have ha := ba_extract_extract buf 48 buf.size (48 * i) 24 (by omega) (by omega)
        have hb := ba_extract_extract buf 48 buf.size (48 * i + 24) 24 (by omega) (by omega)
        rw [show 48 + 48 * i = 48 * (i + 1) by omega] at ha
        rw [show 48 * i + 24 + 24 = 48 * i + 48 by omega, show 48 + (48 * i + 24) = 48 * (i + 1) + 24 by omega,
            show 48 * (i + 1) + 24 + 24 = 48 * (i + 1) + 48 by omega] at hb
        rw [ha, hb]
      rw [hTailEq] at hAll
      rw [hEntEq, quadTableStack_append, List.append_assoc]
      exact rt_cast_cost (by omega) hAll

/-- **Certified `m2v2FnOps_77` (`id = 0x28`, `EQ2_QUAD_TABLE`, 88 ops, cost `2 + 273 * m`):**
    Precomputes the `4 * m` packed degree-3 coefficients of `eq(z_{2i}, u) · eq(z_{2i+1}, u^2)`
    for every 48B pair `(z_{2i}, z_{2i+1})` in `pairsBuf`. -/
theorem cert_m2v2_fn77_EQ2_QUAD_TABLE :
    FnSpec m2v2FnOps_77 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (m : Nat) (pairsBuf : ByteArray) (rest : List ByteArray),
        1 ≤ m ∧ pairsBuf.size = 48 * m ∧ pairsBuf.size ≤ 10000 ∧
        (∀ i < m, (decodeEF3_24 (pairsBuf.extract (48 * i) (48 * i + 24))).canonical ∧
                  (decodeEF3_24 (pairsBuf.extract (48 * i + 24) (48 * i + 48))).canonical) ∧
        cost = 2 + 273 * m ∧
        sin = pairsBuf :: rest ∧
        sout = quadTableStack (quadTableEntries pairsBuf m) ++ rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, m, pairsBuf, rest, hm, hsz, hmax, hcan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hBeg := runsTo_begin
    { ops := m2v2FnOps_77, ip := 0, codeSep := cs, stack := pairsBuf :: rest,
      altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
    rfl hact (by dsimp only; rw [fn77_size]; omega) (by dsimp only; exact fn77_op_of_get (by decide) rfl)
  have hLoop := fn77_loop tx idx cfg hcfg fnOut htbl cs ctrl hact altOut m pairsBuf rest hm hsz hmax hcan
  have hDrop : RunsTo 1
      { ops := m2v2FnOps_77, ip := 87, codeSep := cs,
        stack := pairsBuf.extract (48 * m) pairsBuf.size :: (quadTableStack (quadTableEntries pairsBuf m) ++ rest),
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_77, ip := m2v2FnOps_77.size, codeSep := cs,
        stack := quadTableStack (quadTableEntries pairsBuf m) ++ rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [fn77_size]
    apply rt_cast_cost (by decide : 1 + 0 = 1)
    apply rt_drop hact (by rw [fn77_size]; decide) (fn77_op_of_get (by decide) rfl)
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans hBeg (runsTo_trans hLoop hDrop))

/-! ## Section 4: `fn78` (`EQ2_QUAD_EVAL`, `id = 0x2a`, 44 ops, cost `67`) -/

private theorem quadTableStack_getElem? (entries : List (EF3 × EF3 × EF3 × EF3)) (k : Nat)
    (hk : k < entries.length) (rest : List ByteArray) :
    let e := entries.getD k (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
    (quadTableStack entries ++ rest)[4 * k]? = some (encodeScriptNum (pack17 e.2.2.2)) ∧
    (quadTableStack entries ++ rest)[4 * k + 1]? = some (encodeScriptNum (pack17 e.2.2.1)) ∧
    (quadTableStack entries ++ rest)[4 * k + 2]? = some (encodeScriptNum (pack17 e.2.1)) ∧
    (quadTableStack entries ++ rest)[4 * k + 3]? = some (encodeScriptNum (pack17 e.1)) := by
  induction entries generalizing k with
  | nil => simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨c0, c1, c2, c3⟩
    cases k with
    | zero => simp [quadTableStack]
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      have h := ih k' hk'
      simp only [quadTableStack, List.cons_append, List.getD_cons_succ]
      rw [show 4 * (k' + 1) = 4 * k' + 4 by omega,
          show 4 * k' + 4 + 1 = (4 * k' + 1) + 4 by omega,
          show 4 * k' + 4 + 2 = (4 * k' + 2) + 4 by omega,
          show 4 * k' + 4 + 3 = (4 * k' + 3) + 4 by omega]
      simpa using h

private theorem eqq_fpCanon_natAbs_lt {x : Int} (hx : FpCanon x) : x.natAbs < PNat := by
  have h1 : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hx.1
  have h2 : (PNat : Int) = P := rfl
  exact Int.ofNat_lt.mp (by rw [h1, h2]; exact hx.2)

private theorem fn78_eval_pack (c0 c1 c2 c3 : EF3) (hc0 : c0.canonical) (hc1 : c1.canonical)
    (hc2 : c2.canonical) (hc3 : c3.canonical) (u : Int) (hu : FpCanon u) :
    let u2 := (u * u) % P
    let u3 := (u * u2) % P
    let t3 := pack17 c3 * u3
    let t2 := pack17 c2 * u2
    let t1 := pack17 c1 * u
    let s2 := t3 + t2
    let s1 := s2 + t1
    let s0 := s1 + pack17 c0
    FitsNum t3 ∧ FitsNum t2 ∧ FitsNum s2 ∧ FitsNum t1 ∧ FitsNum s1 ∧ FitsNum s0 ∧
    ∃ (w0 w1 w2 : Nat), w0 < 128 * 256 ^ 16 ∧ w1 < 128 * 256 ^ 16 ∧ w2 < 128 * 256 ^ 16 ∧
      s0 = Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) ∧
      Int.ofNat w0 % P = (quadEqEval (c0, c1, c2, c3) u).c0 ∧
      Int.ofNat w1 % P = (quadEqEval (c0, c1, c2, c3) u).c1 ∧
      Int.ofNat w2 % P = (quadEqEval (c0, c1, c2, c3) u).c2 := by
  have hhp : P = Int.ofNat PNat := rfl
  have hu2 : FpCanon ((u * u) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hu3 : FpCanon ((u * ((u * u) % P)) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hB16 : 4 * PNat ^ 2 < 128 * 256 ^ 16 := by unfold PNat; decide
  have hPB : ∀ (x0 x1 x2 : Nat), x0 < 4 * PNat ^ 2 → x1 < 4 * PNat ^ 2 → x2 < 4 * PNat ^ 2 →
      FitsNum (Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2))) := fun x0 x1 x2 h0 h1 h2 =>
    packedBound_fitsNum (M := 4 * PNat ^ 2) (by omega) ⟨x0, x1, x2, h0, h1, h2, rfl⟩
  rcases pack17_packedBound c0 hc0 with ⟨a0, a1, a2, ha0, ha1, ha2, hA⟩
  rcases pack17_packedBound c1 hc1 with ⟨b0, b1, b2, hb0, hb1, hb2, hB⟩
  rcases pack17_packedBound c2 hc2 with ⟨d0, d1, d2, hd0, hd1, hd2, hD⟩
  rcases pack17_packedBound c3 hc3 with ⟨e0, e1, e2, he0, he1, he2, hE⟩
  have hEqLimb : ∀ (e : EF3) (x0 x1 x2 : Nat), e.canonical → x0 < PNat → x1 < PNat → x2 < PNat →
      pack17 e = Int.ofNat (x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2)) →
      Int.ofNat x0 = e.c0 ∧ Int.ofNat x1 = e.c1 ∧ Int.ofNat x2 = e.c2 := fun e x0 x1 x2 he h0 h1 h2 hpk => by
    have hu' := sc_unpack17_pack17 he
    rw [hpk, unpack17_of_packed (Nat.lt_trans h0 (by unfold PNat; decide))
      (Nat.lt_trans h1 (by unfold PNat; decide)) (Nat.lt_trans h2 (by unfold PNat; decide))] at hu'
    have h0' : Int.ofNat x0 % P = Int.ofNat x0 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h0)
    have h1' : Int.ofNat x1 % P = Int.ofNat x1 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h1)
    have h2' : Int.ofNat x2 % P = Int.ofNat x2 := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by rw [hhp]; exact Int.ofNat_lt.mpr h2)
    rw [h0', h1', h2'] at hu'; cases e; simp only [EF3.mk.injEq] at hu'; exact ⟨hu'.1, hu'.2.1, hu'.2.2⟩
  have hA' := hEqLimb _ a0 a1 a2 hc0 ha0 ha1 ha2 hA
  have hB' := hEqLimb _ b0 b1 b2 hc1 hb0 hb1 hb2 hB
  have hD' := hEqLimb _ d0 d1 d2 hc2 hd0 hd1 hd2 hD
  have hE' := hEqLimb _ e0 e1 e2 hc3 he0 he1 he2 hE
  let un1 := u.natAbs
  let un2 := ((u * u) % P).natAbs
  let un3 := ((u * ((u * u) % P)) % P).natAbs
  have hun1Eq : Int.ofNat un1 = u := Int.natAbs_of_nonneg hu.1
  have hun2Eq : Int.ofNat un2 = (u * u) % P := Int.natAbs_of_nonneg hu2.1
  have hun3Eq : Int.ofNat un3 = (u * ((u * u) % P)) % P := Int.natAbs_of_nonneg hu3.1
  have hun1 : un1 < PNat := eqq_fpCanon_natAbs_lt hu
  have hun2 : un2 < PNat := eqq_fpCanon_natAbs_lt hu2
  have hun3 : un3 < PNat := eqq_fpCanon_natAbs_lt hu3
  have hMulLimb : ∀ (x y : Nat), x < PNat → y < PNat → x * y < PNat ^ 2 := fun x y hx hy => by
    rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have hPN : PNat < PNat ^ 2 := by unfold PNat; decide
  have hT3 : pack17 c3 * ((u * ((u * u) % P)) % P) =
      Int.ofNat (e0 * un3 + 256 ^ 17 * (e1 * un3 + 256 ^ 17 * (e2 * un3))) := by
    rw [hE, ← hun3Eq]; simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul]
    congr 1; exact eqq_pack3_scale _ _ _ _ _
  have hT2 : pack17 c2 * ((u * u) % P) =
      Int.ofNat (d0 * un2 + 256 ^ 17 * (d1 * un2 + 256 ^ 17 * (d2 * un2))) := by
    rw [hD, ← hun2Eq]; simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul]
    congr 1; exact eqq_pack3_scale _ _ _ _ _
  have hT1 : pack17 c1 * u =
      Int.ofNat (b0 * un1 + 256 ^ 17 * (b1 * un1 + 256 ^ 17 * (b2 * un1))) := by
    rw [hB, ← hun1Eq]; simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul]
    congr 1; exact eqq_pack3_scale _ _ _ _ _
  have hS2 : pack17 c3 * ((u * ((u * u) % P)) % P) + pack17 c2 * ((u * u) % P) =
      Int.ofNat ((e0 * un3 + d0 * un2) + 256 ^ 17 * ((e1 * un3 + d1 * un2) + 256 ^ 17 * (e2 * un3 + d2 * un2))) := by
    rw [hT3, hT2]; simp only [Int.ofNat_eq_natCast, ← Int.natCast_add]; congr 1; exact eqq_pack3_add _ _ _ _ _ _ _
  have hS1 : pack17 c3 * ((u * ((u * u) % P)) % P) + pack17 c2 * ((u * u) % P) + pack17 c1 * u =
      Int.ofNat ((e0 * un3 + d0 * un2 + b0 * un1) + 256 ^ 17 * ((e1 * un3 + d1 * un2 + b1 * un1) + 256 ^ 17 * (e2 * un3 + d2 * un2 + b2 * un1))) := by
    rw [hS2, hT1]; simp only [Int.ofNat_eq_natCast, ← Int.natCast_add]; congr 1; exact eqq_pack3_add _ _ _ _ _ _ _
  let w0 := e0 * un3 + d0 * un2 + b0 * un1 + a0
  let w1 := e1 * un3 + d1 * un2 + b1 * un1 + a1
  let w2 := e2 * un3 + d2 * un2 + b2 * un1 + a2
  have hS0 : pack17 c3 * ((u * ((u * u) % P)) % P) + pack17 c2 * ((u * u) % P) + pack17 c1 * u + pack17 c0 =
      Int.ofNat (w0 + 256 ^ 17 * (w1 + 256 ^ 17 * w2)) := by
    rw [hS1, hA]; simp only [Int.ofNat_eq_natCast, ← Int.natCast_add]; congr 1; exact eqq_pack3_add _ _ _ _ _ _ _
  have he03 := hMulLimb e0 un3 he0 hun3; have he13 := hMulLimb e1 un3 he1 hun3; have he23 := hMulLimb e2 un3 he2 hun3
  have hd02 := hMulLimb d0 un2 hd0 hun2; have hd12 := hMulLimb d1 un2 hd1 hun2; have hd22 := hMulLimb d2 un2 hd2 hun2
  have hb01 := hMulLimb b0 un1 hb0 hun1; have hb11 := hMulLimb b1 un1 hb1 hun1; have hb21 := hMulLimb b2 un1 hb2 hun1
  refine ⟨by rw [hT3]; exact hPB _ _ _ (by omega) (by omega) (by omega),
          by rw [hT2]; exact hPB _ _ _ (by omega) (by omega) (by omega),
          by rw [hS2]; exact hPB _ _ _ (by omega) (by omega) (by omega),
          by rw [hT1]; exact hPB _ _ _ (by omega) (by omega) (by omega),
          by rw [hS1]; exact hPB _ _ _ (by omega) (by omega) (by omega),
          by rw [hS0]; exact hPB _ _ _ (by dsimp [w0]; omega) (by dsimp [w1]; omega) (by dsimp [w2]; omega),
          w0, w1, w2, by dsimp [w0]; omega, by dsimp [w1]; omega, by dsimp [w2]; omega, hS0, ?_, ?_, ?_⟩
  · dsimp only [quadEqEval, w0]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    have hE1 : (e0 : Int) = c3.c0 := hE'.1; have hD1 : (d0 : Int) = c2.c0 := hD'.1
    have hB1 : (b0 : Int) = c1.c0 := hB'.1; have hA1 : (a0 : Int) = c0.c0 := hA'.1
    have hu3' : (un3 : Int) = (u * ((u * u) % P)) % P := hun3Eq
    have hu2' : (un2 : Int) = (u * u) % P := hun2Eq
    have hu1' : (un1 : Int) = u := hun1Eq
    rw [hE1, hD1, hB1, hA1, hu3', hu2', hu1']
  · dsimp only [quadEqEval, w1]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    have hE1 : (e1 : Int) = c3.c1 := hE'.2.1; have hD1 : (d1 : Int) = c2.c1 := hD'.2.1
    have hB1 : (b1 : Int) = c1.c1 := hB'.2.1; have hA1 : (a1 : Int) = c0.c1 := hA'.2.1
    have hu3' : (un3 : Int) = (u * ((u * u) % P)) % P := hun3Eq
    have hu2' : (un2 : Int) = (u * u) % P := hun2Eq
    have hu1' : (un1 : Int) = u := hun1Eq
    rw [hE1, hD1, hB1, hA1, hu3', hu2', hu1']
  · dsimp only [quadEqEval, w2]; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]
    have hE1 : (e2 : Int) = c3.c2 := hE'.2.2; have hD1 : (d2 : Int) = c2.c2 := hD'.2.2
    have hB1 : (b2 : Int) = c1.c2 := hB'.2.2; have hA1 : (a2 : Int) = c0.c2 := hA'.2.2
    have hu3' : (un3 : Int) = (u * ((u * u) % P)) % P := hun3Eq
    have hu2' : (un2 : Int) = (u * u) % P := hun2Eq
    have hu1' : (un1 : Int) = u := hun1Eq
    rw [hE1, hD1, hB1, hA1, hu3', hu2', hu1']

private theorem fn78_fits_fp_mul {a b : Int} (ha : FpCanon a) (hb : FpCanon b) :
    FitsNum a ∧ FitsNum b ∧ FitsNum (a * b) ∧ FitsNum P ∧ Int.tmod (a * b) P = (a * b) % P := by
  have hP9 : PNat < 256 ^ 9 := by unfold PNat; decide
  have hP17 : PNat * PNat < 256 ^ 17 := by unfold PNat; decide
  have hhp : P = Int.ofNat PNat := rfl
  have han : a.natAbs < PNat := eqq_fpCanon_natAbs_lt ha
  have hbn : b.natAbs < PNat := eqq_fpCanon_natAbs_lt hb
  have hfa : FitsNum a := fitsNum_of_natAbs_lt a 9 (by decide) (Nat.lt_trans han hP9)
  have hfb : FitsNum b := fitsNum_of_natAbs_lt b 9 (by decide) (Nat.lt_trans hbn hP9)
  have hfab : FitsNum (a * b) := fitsNum_of_natAbs_lt (a * b) 17 (by decide) (by
    rw [Int.natAbs_mul]; exact Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt han hbn) hP17)
  have hfP : FitsNum P := fitsNum_of_natAbs_lt P 9 (by decide) hP9
  exact ⟨hfa, hfb, hfab, hfP, Int.tmod_eq_emod_of_nonneg (Int.mul_nonneg ha.1 hb.1)⟩

/-- **Certified `m2v2FnOps_78` (`id = 0x2a`, `EQ2_QUAD_EVAL`, 44 ops, cost `67`):**
    Evaluates `c0 + c1·u + c2·u^2 + c3·u^3` from slot `k - 1` of `quadTableStack entries`
    (with 1-element `acc` below `k`) and pushes `u^4 mod P` onto `altStack`. -/
theorem cert_m2v2_fn78_EQ2_QUAD_EVAL :
    FnSpec m2v2FnOps_78 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ cost = 67 ∧ fnOut = fn ∧
      ∃ (u : Int) (k : Nat) (accItem : ByteArray)
        (entries : List (EF3 × EF3 × EF3 × EF3)) (rest : List ByteArray),
        FpCanon u ∧ 1 ≤ k ∧ k ≤ entries.length ∧ entries.length ≤ 1000 ∧
        (∀ e ∈ entries, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical) ∧
        let e := entries.getD (k - 1) (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
        let u2 := (u * u) % P
        let u4 := (u2 * u2) % P
        sin = encodeScriptNum u :: encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest) ∧
        sout = encodeScriptNum (pack17 (quadEqEval e u)) :: encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest) ∧
        altOut = encodeScriptNum u4 :: alt) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, hfn, u, k, accItem, entries, rest, hu, hk1, hkle, hlen, hcan, hsin, hsout, halt⟩
    cs ctrl hact
  subst hcost; subst hfn; subst hsin; subst hsout; subst halt
  have hlk1 : fnLookup fnOut (encodeScriptNum 1) = some m2v2FnBody_47 :=
    m2v2_lk_small htbl 1 0x01 m2v2FnBody_47
      (encodeScriptNum_of_pos_bytes 1 [0x01] (ByteArray.mk #[0x01]) (by decide) (by decide) rfl (by omega) rfl)
      m2v2FnLookup_47
  have hu2C : FpCanon ((u * u) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hu3C : FpCanon ((u * ((u * u) % P)) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hM1 := fn78_fits_fp_mul hu hu
  have hM2 := fn78_fits_fp_mul hu2C hu2C
  have hM3 := fn78_fits_fp_mul hu hu2C
  have hPenc : ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x00] = encodeScriptNum P :=
    encodeScriptNum_pGoldilocks.symm
  let e := entries.getD (k - 1) (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
  have heMem : e ∈ entries := by
    have : entries[k - 1]? = some e := by
      simp only [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k - 1 < entries.length), Option.getD_some]
    exact List.mem_of_getElem? this
  have heC := hcan e heMem
  have hPick := quadTableStack_getElem? entries (k - 1) (by omega) rest
  have hEval := fn78_eval_pack e.1 e.2.1 e.2.2.1 e.2.2.2 heC.1 heC.2.1 heC.2.2.1 heC.2.2.2 u hu
  rcases hEval with ⟨hft3, hft2, hfs2, hft1, hfs1, hfs0, w0, w1, w2, hw0, hw1, hw2, hW, hwc0, hwc1, hwc2⟩
  have hfc0 : FitsNum (pack17 e.1) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ heC.1)
  have hfc1 : FitsNum (pack17 e.2.1) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ heC.2.1)
  have hfc2 : FitsNum (pack17 e.2.2.1) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ heC.2.2.1)
  have hfc3 : FitsNum (pack17 e.2.2.2) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ heC.2.2.2)
  have h4k : Int.ofNat k * Int.ofNat (2 ^ 2) = Int.ofNat (4 * k) := by simp only [Int.ofNat_eq_natCast, Int.natCast_mul]; omega
  have h4k2 : Int.ofNat k * Int.ofNat (2 ^ 2) + Int.ofNat 2 = Int.ofNat (4 * k + 2) := by
    rw [h4k]; simp only [Int.ofNat_eq_natCast, Int.natCast_add]
  have h4k3 : Int.ofNat (4 * k + 2) + 1 = Int.ofNat (4 * k + 3) := by simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
  have hP_c3 : (encodeScriptNum (Int.ofNat (4 * k + 2)) ::
      encodeScriptNum ((u * ((u * u) % P)) % P) :: encodeScriptNum ((u * u) % P) :: encodeScriptNum u ::
      encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest))[4 * k + 2]? =
      some (encodeScriptNum (pack17 e.2.2.2)) := by
    have hidx : 4 * k + 2 = (4 * (k - 1)) + 6 := by omega
    rw [hidx]; simpa [List.getElem?_cons_succ, e] using hPick.1
  have hP_c2 : (encodeScriptNum (pack17 e.2.2.2 * ((u * ((u * u) % P)) % P)) ::
      encodeScriptNum (Int.ofNat (4 * k + 2)) :: encodeScriptNum ((u * u) % P) :: encodeScriptNum u ::
      encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest))[4 * k + 3]? =
      some (encodeScriptNum (pack17 e.2.2.1)) := by
    have hidx : 4 * k + 3 = (4 * (k - 1) + 1) + 6 := by omega
    rw [hidx]; simpa [List.getElem?_cons_succ, e] using hPick.2.1
  have hP_c1 : (encodeScriptNum (pack17 e.2.2.2 * ((u * ((u * u) % P)) % P) + pack17 e.2.2.1 * ((u * u) % P)) ::
      encodeScriptNum (Int.ofNat (4 * k + 2)) :: encodeScriptNum u ::
      encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest))[4 * k + 3]? =
      some (encodeScriptNum (pack17 e.2.1)) := by
    have hidx : 4 * k + 3 = (4 * (k - 1) + 2) + 5 := by omega
    rw [hidx]; simpa [List.getElem?_cons_succ, e] using hPick.2.2.1
  have hP_c0 : (encodeScriptNum (pack17 e.2.2.2 * ((u * ((u * u) % P)) % P) + pack17 e.2.2.1 * ((u * u) % P) + pack17 e.2.1 * u) ::
      encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest))[4 * k + 2]? =
      some (encodeScriptNum (pack17 e.1)) := by
    have hidx : 4 * k + 2 = (4 * (k - 1) + 3) + 3 := by omega
    rw [hidx]; simpa [List.getElem?_cons_succ, e] using hPick.2.2.2
  have hS1 : RunsTo 15
      { ops := m2v2FnOps_78, ip := 0, codeSep := cs,
        stack := encodeScriptNum u :: encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest),
        altStack := alt, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_78, ip := 15, codeSep := cs,
        stack := encodeScriptNum ((u * ((u * u) % P)) % P) :: encodeScriptNum ((u * u) % P) :: encodeScriptNum u ::
                 encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest),
        altStack := encodeScriptNum (((u * u) % P * ((u * u) % P)) % P) :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (by decide : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))) = 15)
    apply rt_dup hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hM1.1 hM1.1 hM1.2.2.1
    apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [hPenc]
    apply rt_mod hcfg hact (by decide) rfl hM1.2.2.1 hM1.2.2.2.1 pGoldilocks_ne_zero (by rw [hM1.2.2.2.2]; exact hM2.1)
    rw [hM1.2.2.2.2]
    apply rt_dup hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hM2.1 hM2.1 hM2.2.2.1
    apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [hPenc]
    apply rt_mod hcfg hact (by decide) rfl hM2.2.2.1 hM2.2.2.2.1 pGoldilocks_ne_zero
      (by rw [hM2.2.2.2.2]; exact (fn78_fits_fp_mul ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩ hu).1)
    rw [hM2.2.2.2.2]
    apply rt_toAlt hact (by decide) rfl
    apply rt_2dup hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hM3.1 hM3.2.1 hM3.2.2.1
    apply rt_push (.direct 9) _ hcfg hact (by decide) rfl (by decide) (by decide)
    rw [hPenc]
    apply rt_mod hcfg hact (by decide) rfl hM3.2.2.1 hM3.2.2.2.1 pGoldilocks_ne_zero
      (by rw [hM3.2.2.2.2]; exact (fn78_fits_fp_mul hu3C hu).1)
    rw [hM3.2.2.2.2]
    exact runsTo_refl _
  have hS2 : RunsTo 52
      { ops := m2v2FnOps_78, ip := 15, codeSep := cs,
        stack := encodeScriptNum ((u * ((u * u) % P)) % P) :: encodeScriptNum ((u * u) % P) :: encodeScriptNum u ::
                 encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest),
        altStack := encodeScriptNum (((u * u) % P * ((u * u) % P)) % P) :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_78, ip := m2v2FnOps_78.size, codeSep := cs,
        stack := encodeScriptNum (pack17 (quadEqEval e u)) :: encodeScriptNum (Int.ofNat k) :: accItem :: (quadTableStack entries ++ rest),
        altStack := encodeScriptNum (((u * u) % P * ((u * u) % P)) % P) :: alt,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    rw [show m2v2FnOps_78.size = 44 by decide]
    have hfu3 : FitsNum ((u * ((u * u) % P)) % P) := (fn78_fits_fp_mul hu3C hu).1
    apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+23+0)))))))))))))))))))))))))))) = 52)
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_lshift hcfg hact (by decide) rfl (eqq_fit_nat_small k (by omega)) (eqq_fit_nat_small 2 (by decide)) (by decide)
      (by rw [h4k]; exact eqq_fit_nat_small (4 * k) (by omega))
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_add hcfg hact (by decide) rfl
      (by rw [h4k]; exact eqq_fit_nat_small (4 * k) (by omega)) (eqq_fit_nat_small 2 (by decide))
      (by rw [h4k2]; exact eqq_fit_nat_small (4 * k + 2) (by omega))
    rw [h4k2]
    apply rt_dup hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (eqq_fit_nat_small (4 * k + 2) (by omega)) hP_c3
    apply rt_rot hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl hfc3 hfu3 hft3
    apply rt_over hact (by decide) rfl
    apply rt_1add hcfg hact (by decide) rfl (eqq_fit_nat_small (4 * k + 2) (by omega))
      (by rw [h4k3]; exact eqq_fit_nat_small (4 * k + 3) (by omega))
    rw [h4k3]
    apply rt_pick hcfg hact (by decide) rfl (eqq_fit_nat_small (4 * k + 3) (by omega)) hP_c2
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_mul hcfg hact (by decide) rfl hfc2 hM2.1 hft2
    apply rt_add hcfg hact (by decide) rfl hft3 hft2 hfs2
    apply rt_over hact (by decide) rfl
    apply rt_1add hcfg hact (by decide) rfl (eqq_fit_nat_small (4 * k + 2) (by omega))
      (by rw [h4k3]; exact eqq_fit_nat_small (4 * k + 3) (by omega))
    rw [h4k3]
    apply rt_pick hcfg hact (by decide) rfl (eqq_fit_nat_small (4 * k + 3) (by omega)) hP_c1
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (eqq_fit_nat_small 3 (by decide)) rfl
    apply rt_mul hcfg hact (by decide) rfl hfc1 hM1.1 hft1
    apply rt_add hcfg hact (by decide) rfl hfs2 hft1 hfs1
    apply rt_swap hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (eqq_fit_nat_small (4 * k + 2) (by omega)) hP_c0
    apply rt_add hcfg hact (by decide) rfl hfs1 hfc0 hfs0
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_invoke cert_m2v2_fn47_CANON17 hact (by decide) rfl hlk1 decode_m2v2FnBody_47
      ⟨hcfg, rfl, rfl, rfl, w0, w1, w2, _, hw0, hw1, hw2, by rw [hW], by rw [hwc0, hwc1, hwc2]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans hS1 hS2)

/-! ## Section 5: `fn79` (`EQ_POW_QUAD_LOOP`, `id = 0x2c`, 25 ops, cost `79 + 114 * (m - 1)`) -/

private theorem fn79_loop (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (entries : List (EF3 × EF3 × EF3 × EF3)) (hlen : entries.length ≤ 1000)
    (hcan : ∀ e ∈ entries, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical)
    (rest alt : List ByteArray) :
    ∀ (k : Nat) (u : Int) (acc : EF3),
      1 ≤ k → k ≤ entries.length → FpCanon u → acc.canonical →
      ∃ uEnd : Int,
      RunsTo (114 * k)
        { ops := m2v2FnOps_79, ip := 11, codeSep := cs,
          stack := encodeScriptNum u :: encodeScriptNum (Int.ofNat k) :: encodeScriptNum (pack17 acc) ::
                   (quadTableStack entries ++ rest),
          altStack := alt, controlStack := .loop 10 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_79, ip := 24, codeSep := cs,
          stack := encodeScriptNum uEnd :: encodeScriptNum (Int.ofNat 0) ::
                   encodeScriptNum (pack17 (m2v2EqPowQuadLoopAcc entries k u acc)) ::
                   (quadTableStack entries ++ rest),
          altStack := alt, controlStack := ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hactL : executionIsActive (.loop 10 false :: ctrl) = true := by
    simpa [executionIsActive] using hact
  have hlk0 : fnLookup fn ByteArray.empty = some m2v2FnBody_46 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_46
  have hlk78 : fnLookup fn (ByteArray.mk #[0x2a]) = some m2v2FnBody_78 :=
    m2v2FnLookup_of_hasTable htbl m2v2FnLookup_78
  intro k; induction k with
  | zero => intro _ _ h1; omega
  | succ k' ih =>
    intro u acc _ hkle hu hacc
    let e := entries.getD k' (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
    let ev := quadEqEval e u
    have hevC : ev.canonical := quadEqEval_canonical e u
    let acc1 := EF3.mul acc ev
    have hacc1C : acc1.canonical := sc_ef3_mul_canon acc ev
    let u2 := (u * u) % P
    let u4 := (u2 * u2) % P
    have hu4C : FpCanon u4 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hsub1 : Int.ofNat (k' + 1) - 1 = Int.ofNat k' := by simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
    have hStep : RunsTo 113
        { ops := m2v2FnOps_79, ip := 11, codeSep := cs,
          stack := encodeScriptNum u :: encodeScriptNum (Int.ofNat (k' + 1)) :: encodeScriptNum (pack17 acc) ::
                   (quadTableStack entries ++ rest),
          altStack := alt, controlStack := .loop 10 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_79, ip := 23, codeSep := cs,
          stack := encodeBool (k' == 0) :: encodeScriptNum u4 :: encodeScriptNum (Int.ofNat k') ::
                   encodeScriptNum (pack17 acc1) :: (quadTableStack entries ++ rest),
          altStack := alt, controlStack := .loop 10 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1+(1+67+(1+(1+(1+34+(1+(1+(1+(1+(1+(1+(1+0))))))))))) = 113)
      apply rt_push (.direct 1) _ hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn78_EQ2_QUAD_EVAL hactL (by decide) rfl hlk78 decode_m2v2FnBody_78
        ⟨hcfg, htbl, rfl, rfl, u, k' + 1, encodeScriptNum (pack17 acc), entries, rest, hu, by omega, hkle, hlen, hcan, rfl, rfl, rfl⟩
      apply rt_rot hactL (by decide) rfl
      apply rt_push .op0 ByteArray.empty hcfg hactL (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK hactL (by decide) rfl hlk0 decode_m2v2FnBody_46
        ⟨hcfg, rfl, rfl, rfl, ev, acc, _, hevC, hacc, rfl, by rw [eqq_ef3_mul_comm]⟩
      apply rt_swap hactL (by decide) rfl
      apply rt_1sub hcfg hactL (by decide) rfl (eqq_fit_nat_small (k' + 1) (by omega))
        (by rw [hsub1]; exact eqq_fit_nat_small k' (by omega))
      rw [hsub1]
      apply rt_dup hactL (by decide) rfl
      apply rt_not hcfg hactL (by decide) rfl (eqq_fit_nat_small k' (by omega))
      rw [eqq_notBool k']
      apply rt_swap hactL (by decide) rfl
      apply rt_fromAlt hactL (by decide) rfl
      apply rt_rot hactL (by decide) rfl
      exact runsTo_refl _
    cases k' with
    | zero =>
      refine ⟨u4, ?_⟩
      have hExit := runsTo_until_exit
        { ops := m2v2FnOps_79, ip := 23, codeSep := cs,
          stack := encodeBool true :: encodeScriptNum u4 :: encodeScriptNum (Int.ofNat 0) ::
                   encodeScriptNum (pack17 acc1) :: (quadTableStack entries ++ rest),
          altStack := alt, controlStack := .loop 10 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        10 ctrl (encodeBool true) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
      exact rt_cast_cost (by omega) (runsTo_trans hStep hExit)
    | succ k'' =>
      have hNE : (k'' + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      rw [hNE] at hStep
      have hCont := runsTo_until_continue
        { ops := m2v2FnOps_79, ip := 23, codeSep := cs,
          stack := encodeBool false :: encodeScriptNum u4 :: encodeScriptNum (Int.ofNat (k'' + 1)) ::
                   encodeScriptNum (pack17 acc1) :: (quadTableStack entries ++ rest),
          altStack := alt, controlStack := .loop 10 false :: ctrl,
          fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        10 ctrl (encodeBool false) _ rfl hact (by dsimp only; decide) (by dsimp only; rfl) rfl rfl (by decide)
      rcases ih u4 acc1 (by omega) (by omega) hu4C hacc1C with ⟨uEnd, hRest⟩
      exact ⟨uEnd, rt_cast_cost (by omega) (runsTo_trans hStep (runsTo_trans hCont hRest))⟩

/-- **Certified `m2v2FnOps_79` (`id = 0x2c`, `EQ_POW_QUAD_LOOP`, 25 ops, cost `79 + 114 * (m - 1)`):**
    Multiplies `EQ2_QUAD_EVAL` over `k = m..1` with `u → u^4 → u^16 → ...` (for `2 ≤ m ≤ entries.length`),
    matching `m2v2EqPowQuadLoopSpec entries m u` while leaving `quadTableStack entries` intact. -/
theorem cert_m2v2_fn79_EQ_POW_QUAD_LOOP :
    FnSpec m2v2FnOps_79 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasWhirM2V2Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (u : Int) (m : Nat) (entries : List (EF3 × EF3 × EF3 × EF3)) (rest : List ByteArray),
        FpCanon u ∧ 2 ≤ m ∧ m ≤ entries.length ∧ entries.length ≤ 1000 ∧
        (∀ e ∈ entries, e.1.canonical ∧ e.2.1.canonical ∧ e.2.2.1.canonical ∧ e.2.2.2.canonical) ∧
        cost = 79 + 114 * (m - 1) ∧
        sin = encodeScriptNum u :: encodeScriptNum (Int.ofNat m) :: (quadTableStack entries ++ rest) ∧
        sout = encodeScriptNum (pack17 (m2v2EqPowQuadLoopSpec entries m u)) :: (quadTableStack entries ++ rest)) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, u, m, entries, rest, hu, hm2, hmle, hlen, hcan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk78 : fnLookup fnOut (ByteArray.mk #[0x2a]) = some m2v2FnBody_78 :=
    m2v2FnLookup_of_hasTable htbl m2v2FnLookup_78
  cases m with
  | zero => omega
  | succ k =>
    let e0 := entries.getD k (EF3.zero, EF3.zero, EF3.zero, EF3.zero)
    let ev0 := quadEqEval e0 u
    let u2 := (u * u) % P
    let u4 := (u2 * u2) % P
    have hu4C : FpCanon u4 := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
    have hev0C : ev0.canonical := quadEqEval_canonical e0 u
    have hsub1 : Int.ofNat (k + 1) - 1 = Int.ofNat k := by simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
    have hPre : RunsTo 78
        { ops := m2v2FnOps_79, ip := 0, codeSep := cs,
          stack := encodeScriptNum u :: encodeScriptNum (Int.ofNat (k + 1)) :: (quadTableStack entries ++ rest),
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_79, ip := 11, codeSep := cs,
          stack := encodeScriptNum u4 :: encodeScriptNum (Int.ofNat k) :: encodeScriptNum (pack17 ev0) ::
                   (quadTableStack entries ++ rest),
          altStack := altOut, controlStack := .loop 10 false :: ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (by omega : 1+(1+(1+(1+(1+67+(1+(1+(1+(1+(1+1))))))))) = 78)
      apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
      apply rt_rot hact (by decide) rfl
      apply rt_rot hact (by decide) rfl
      apply rt_push (.direct 1) _ hcfg hact (by decide) rfl (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn78_EQ2_QUAD_EVAL hact (by decide) rfl hlk78 decode_m2v2FnBody_78
        ⟨hcfg, htbl, rfl, rfl, u, k + 1, ByteArray.empty, entries, rest, hu, by omega, hmle, hlen, hcan, rfl, rfl, rfl⟩
      apply rt_rot hact (by decide) rfl
      apply rt_drop hact (by decide) rfl
      apply rt_swap hact (by decide) rfl
      apply rt_1sub hcfg hact (by decide) rfl (eqq_fit_nat_small (k + 1) (by omega))
        (by rw [hsub1]; exact eqq_fit_nat_small k (by omega))
      rw [hsub1]
      apply rt_fromAlt hact (by decide) rfl
      exact runsTo_begin _ rfl hact (by dsimp only; decide) (by dsimp only; rfl)
    rcases fn79_loop tx idx cfg hcfg fnOut htbl cs ctrl hact entries hlen hcan rest altOut k u4 ev0
      (by omega) (by omega) hu4C hev0C with ⟨uEnd, hLoop⟩
    have hPost : RunsTo 1
        { ops := m2v2FnOps_79, ip := 24, codeSep := cs,
          stack := encodeScriptNum uEnd :: encodeScriptNum (Int.ofNat 0) ::
                   encodeScriptNum (pack17 (m2v2EqPowQuadLoopAcc entries k u4 ev0)) ::
                   (quadTableStack entries ++ rest),
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_79, ip := m2v2FnOps_79.size, codeSep := cs,
          stack := encodeScriptNum (pack17 (m2v2EqPowQuadLoopAcc entries k u4 ev0)) :: (quadTableStack entries ++ rest),
          altStack := altOut, controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      rw [show m2v2FnOps_79.size = 25 by decide]
      apply rt_cast_cost (by decide : 1 + 0 = 1)
      apply rt_2drop hact (by decide) rfl
      exact runsTo_refl _
    exact rt_cast_cost (by omega) (runsTo_trans hPre (runsTo_trans hLoop hPost))

end CashVM.WhirM2Blake3V2Cert
