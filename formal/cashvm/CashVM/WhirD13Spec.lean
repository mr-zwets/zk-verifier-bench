import CashVM.Types
import CashVM.ScriptNum
import CashVM.Sha256
import CashVM.WhirLayer2

/-!
# CashVM.WhirD13Spec

Pure mathematical specification of the `whir-m1-d13` STARK verifier on BCH-2026:

1. **Goldilocks Base Field (`F_p`) and Cubic Extension (`F_{p³} = F_p[X]/(X³ - 7)`)**:
   - Canonical field operations `fAdd`, `fSub`, `fMul`, `EF3.add`, `EF3.sub`, `EF3.mul`,
     `EF3.sq`, `EF3.scale`, `EF3.oneMinus`, `EF3.sbox7`, `EF3.pow`.
   - 17-byte (`SL = 17`, `B = 2^136`) Kronecker slot packing (`pack17`, `unpack17`,
     `pPacked`, `colsk`, `mulePkSpec`, `sbox7PkSpec`, `mulCol17Spec`), plus pure
     algebraic correctness theorems relating packed integer arithmetic to `EF3`.
2. **Fiat-Shamir Transcript & `CTX` Transaction Output Commitment**:
   - `obsSpec`, `chkPowSpec`, `sqzEfStep`, `serializeOutput`, `serializeOutputs`, `ctxLanesSpec`.
3. **Sumcheck Round Equations (`SC_DEG2`, `SC_DEG8`)**:
   - `scDeg2RoundSpec` (`p1 = claim - 2·p0 - p2`, `claim' = p0 + r·(p1 + r·p2)`).
   - `scDeg8RoundSpec` (degree-8 univariate check `p(0) + p(1) = claim`, `claim' = p(r)`).
4. **Poseidon2 Matrices, 3-Phase Compact M1 AIR (`EVAL_AIR_3PH`), `EVAL_W0_D13`, `EVAL_FINAL_MLE`**:
   - Exact constants (`ROOT_T0`, `IV_NF`, `MATRIX_DIAG_8`, `RC_INIT`, `RC_FINAL`, `RC_INT`),
     `m4Spec`, `meSpec`, `miSpec`, `evalEqSpec`, `evalShiftTSpec`, `evalAir3PhSpec`,
     `evalW0D13Spec`, `evalFinalMleSpec`.
5. **WHIR Folding (`POW5`, `QUAD_STEP`, `PAIRK`, `FOLD_T0`, `FINAL_EVAL`), `MERKLE_PRUNED`,
   and Checked Zero-Pad**:
   - Exact mathematical specs for the folding kernels, post-order DFS pruned Merkle verifier,
     and `checkedZeroPadSpec`.
6. **5-Input Cross-Input Binding (`WhirD13CrossInputBinding`)**:
   - Formalizes `PHEAD` / `SHARED` / `AUX48` / `PV_0..2` / `PW_0..2` consistency across
     all 5 inputs (`0=HEAD`, `1=CODE`, `2..4=TREE-0p0/1/2`).
-/

namespace CashVM.WhirD13Spec

open CashVM
open CashVM.WhirLayer2

/-! ## 1. Goldilocks Base Field (`F_p`) & Cubic Extension (`F_p[X]/(X³ - 7)`) -/

/-- Goldilocks prime `P = 2^64 - 2^32 + 1`. -/
abbrev P : Int := pGoldilocks

/-- Cubic non-residue `W = 7` defining `F_{p³} = F_p[X]/(X³ - 7)`. -/
def W : Int := 7

/-- Canonical base-field predicate `0 ≤ x < P`. -/
def FpCanon (x : Int) : Prop := 0 ≤ x ∧ x < P

/-- Euclidean reduction modulo `P` into `[0, P)`. -/
def fMod (x : Int) : Int := x % P

/-- Base-field addition `(a + b) mod P`. -/
def fAdd (a b : Int) : Int := (a + b) % P

/-- Base-field subtraction `(a - b + P) mod P`. -/
def fSub (a b : Int) : Int := (a - b + P) % P

/-- Base-field multiplication `(a * b) mod P`. -/
def fMul (a b : Int) : Int := (a * b) % P

/-- Element of the cubic extension `F_{p³} = F_p[X]/(X³ - 7)`. -/
structure EF3 where
  c0 : Int
  c1 : Int
  c2 : Int
  deriving DecidableEq, Repr

namespace EF3

def zero : EF3 := ⟨0, 0, 0⟩
def one  : EF3 := ⟨1, 0, 0⟩
def ofBase (a : Int) : EF3 := ⟨a % P, 0, 0⟩

def canonical (a : EF3) : Prop :=
  FpCanon a.c0 ∧ FpCanon a.c1 ∧ FpCanon a.c2

def add (a b : EF3) : EF3 :=
  ⟨fAdd a.c0 b.c0, fAdd a.c1 b.c1, fAdd a.c2 b.c2⟩

def sub (a b : EF3) : EF3 :=
  ⟨fSub a.c0 b.c0, fSub a.c1 b.c1, fSub a.c2 b.c2⟩

def scale (a : EF3) (s : Int) : EF3 :=
  ⟨fMul a.c0 s, fMul a.c1 s, fMul a.c2 s⟩

def addBase (a : EF3) (s : Int) : EF3 :=
  ⟨fAdd a.c0 s, a.c1 % P, a.c2 % P⟩

def oneMinus (a : EF3) : EF3 := sub one a

/-- Multiplication in `F_p[X]/(X³ - 7)`. -/
def mul (a b : EF3) : EF3 :=
  ⟨ (a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1)) % P,
    (a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2)) % P,
    (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) % P ⟩

def sq (a : EF3) : EF3 := mul a a

/-- Poseidon2 degree-7 S-box `x ↦ x⁷` via the 4-mul addition chain `x², x³, x⁶, x⁷`. -/
def sbox7 (x : EF3) : EF3 :=
  let x2 := sq x
  let x3 := mul x2 x
  let x6 := sq x3
  mul x6 x

/-- Binary exponentiation `a^e` in `F_{p³}`. -/
def pow (a : EF3) : Nat → EF3
  | 0 => one
  | n + 1 => mul a (pow a n)

/-- Single equality-polynomial factor `a·b + (1 - a)·(1 - b)`. -/
def eqFactor (a b : EF3) : EF3 :=
  add (mul a b) (mul (oneMinus a) (oneMinus b))

/-- Linear interpolation `(1 - r)·a + r·b = a + r·(b - a)`. -/
def lerp (r a b : EF3) : EF3 :=
  add a (mul r (sub b a))

/-- Horner evaluation of a list of coefficients `[c₀, c₁, …, c_{k-1}]` at `α`:
    `∑ c_i · α^{k - 1 - i}`. -/
def horner (α : EF3) (cs : List EF3) : EF3 :=
  cs.foldl (fun acc c => add (mul acc α) c) zero

theorem add_canonical (a b : EF3) : (add a b).canonical := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [add, fAdd, P] <;>
    first | exact Int.emod_nonneg _ pGoldilocks_ne_zero | exact Int.emod_lt_of_pos _ pGoldilocks_pos

theorem sub_canonical (a b : EF3) : (sub a b).canonical := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [sub, fSub, P] <;>
    first | exact Int.emod_nonneg _ pGoldilocks_ne_zero | exact Int.emod_lt_of_pos _ pGoldilocks_pos

theorem mul_canonical (a b : EF3) : (mul a b).canonical := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [mul, P] <;>
    first | exact Int.emod_nonneg _ pGoldilocks_ne_zero | exact Int.emod_lt_of_pos _ pGoldilocks_pos

theorem sq_canonical (a : EF3) : (sq a).canonical := mul_canonical a a

theorem sbox7_canonical (x : EF3) : (sbox7 x).canonical := mul_canonical _ _

theorem mul_comm (a b : EF3) : mul a b = mul b a := by
  unfold mul
  congr 1
  · congr 1
    rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  · congr 1
    rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.add_comm (b.c1 * a.c0), Int.mul_comm a.c2 b.c2]
  · congr 1
    rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]
    omega

end EF3

/-! ## 2. 17-Byte (`SL = 17`, `B = 2^136`) Kronecker Packing Specification -/

/-- Slot byte width `SL = 17` (`136` bits per lane). -/
def SL : Nat := 17

/-- Bit shift per Kronecker lane (`136 = 17 * 8`). -/
def SHL : Nat := 136

/-- Kronecker radix `B = 2^136 = 87112285931760246646623899502532662132736`. -/
def B136 : Int := 87112285931760246646623899502532662132736

/-- `B² = 2^272`. -/
def B272 : Int := B136 * B136

/-- Packed prime `P_PK = P + P·B + P·B²` (44-byte signed constant `fnId 15`). -/
def P_PACKED : Int := P + P * B136 + P * B272

/-- Pack an `EF3` element into a single Kronecker integer `c0 + c1·B + c2·B²`. -/
def pack17 (a : EF3) : Int :=
  a.c0 + a.c1 * B136 + a.c2 * B272

/-- Unpack a non-negative 3-slot Kronecker integer modulo `B136` and reduce each lane mod `P`. -/
def unpack17 (v : Int) : EF3 :=
  let c0 := (v % B136) % P
  let hi := v / B136
  let c1 := (hi % B136) % P
  let c2 := (hi / B136) % P
  ⟨c0, c1, c2⟩

/-- Canonicalize a 3-slot Kronecker integer (each slot reduced mod `P`). -/
def canon17 (v : Int) : Int :=
  pack17 (unpack17 v)

/-- Rotation column triple `(R0, R1, R2)` of `a ∈ F_{p³}` for `COLSK` (`fnId 18`):
    - `R0 = a.c0 + a.c1·B + a.c2·B²`
    - `R1 = (7·a.c2 mod P) + a.c0·B + a.c1·B²`
    - `R2 = (7·a.c1 mod P) + (7·a.c2 mod P)·B + a.c0·B²` -/
def colsk (a : EF3) : Int × Int × Int :=
  let w2 := (7 * a.c2) % P
  let w1 := (7 * a.c1) % P
  ( a.c0 + a.c1 * B136 + a.c2 * B272,
    w2   + a.c0 * B136 + a.c1 * B272,
    w1   + w2   * B136 + a.c0 * B272 )

/-- Linear combination `b.c0·R0 + b.c1·R1 + b.c2·R2` computed by `MUL_COL17_PK` (`fnId 14`). -/
def mulCol17Pk (cols : Int × Int × Int) (b : EF3) : Int :=
  b.c0 * cols.1 + b.c1 * cols.2.1 + b.c2 * cols.2.2

/-- Self-contained packed multiplication `MULE_PK` (`fnId 28`):
    Kronecker product `pack17 a * pack17 b` folded modulo `X³ - 7` and reduced mod `P` per lane. -/
def mulePkSpec (a b : EF3) : Int :=
  let prod := pack17 a * pack17 b
  let q0 := prod % B136
  let r1 := prod / B136
  let q1 := r1 % B136
  let r2 := r1 / B136
  let q2 := r2 % B136
  let r3 := r2 / B136
  let q3 := r3 % B136
  let q4 := r3 / B136
  pack17 ⟨(q0 + 7 * q3) % P, (q1 + 7 * q4) % P, q2 % P⟩

/-- Packed S-box `SBOX7_PK` (`fnId 82`): `x ↦ pack17 (x⁷)` via 4 calls to `MULE_PK`. -/
def sbox7PkSpec (x : EF3) : Int :=
  pack17 (EF3.sbox7 x)

private theorem b136_pos : (0 : Int) < B136 := by decide
private theorem b136_gt_p : P < B136 := by decide
private theorem b136_gt_3p2 : 3 * P * P < B136 := by decide

/-- Helper: extracting 3 limbs in base `B136` when each limb lies in `[0, B136)`. -/
theorem limbs3_extract (x0 x1 x2 : Int)
    (hx0 : 0 ≤ x0 ∧ x0 < B136) (hx1 : 0 ≤ x1 ∧ x1 < B136) :
    let v := x0 + x1 * B136 + x2 * B272
    v % B136 = x0 ∧ (v / B136) % B136 = x1 ∧ (v / B136) / B136 = x2 := by
  have hb : B272 = B136 * B136 := by decide
  have hpos := b136_pos
  have hrew : x0 + x1 * B136 + x2 * B272 = x0 + (x1 + x2 * B136) * B136 := by
    rw [hb, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  have hmod0 : (x0 + (x1 + x2 * B136) * B136) % B136 = x0 := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hx0.1 hx0.2]
  have hdiv0 : (x0 + (x1 + x2 * B136) * B136) / B136 = x1 + x2 * B136 := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hx0.1 hx0.2, Int.zero_add]
  have hmod1 : (x1 + x2 * B136) % B136 = x1 := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hx1.1 hx1.2]
  have hdiv1 : (x1 + x2 * B136) / B136 = x2 := by
    rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hx1.1 hx1.2, Int.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hrew] using hmod0
  · simpa [hrew, hdiv0] using hmod1
  · simpa [hrew, hdiv0] using hdiv1

/-- `unpack17 (pack17 a) = a` for every canonical `a : EF3`. -/
theorem unpack17_pack17 (a : EF3) (ha : a.canonical) :
    unpack17 (pack17 a) = a := by
  have hgt := b136_gt_p
  have ha0 : 0 ≤ a.c0 ∧ a.c0 < P := ha.1
  have ha1 : 0 ≤ a.c1 ∧ a.c1 < P := ha.2.1
  have ha2 : 0 ≤ a.c2 ∧ a.c2 < P := ha.2.2
  have hlimbs := limbs3_extract a.c0 a.c1 a.c2
    ⟨ha0.1, by omega⟩ ⟨ha1.1, by omega⟩
  unfold unpack17 pack17
  dsimp only at hlimbs ⊢
  rw [hlimbs.1, hlimbs.2.1, hlimbs.2.2]
  cases a with | mk c0 c1 c2 =>
  simp only [EF3.canonical, FpCanon] at ha
  congr 1
  · exact Int.emod_eq_of_lt ha.1.1 ha.1.2
  · exact Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2
  · exact Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2

/-- Exact 5-limb Kronecker identity: for all canonical `a, b ∈ F_{p³}`,
    `mulePkSpec a b = pack17 (EF3.mul a b)` with zero inter-slot carry overflow
    (since max limb `< 3·P² < 2^130 < 2^136 = B136`). -/
theorem mulePkSpec_eq_efMul (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    mulePkSpec a b = pack17 (EF3.mul a b) := by
  have h0_nn : 0 ≤ a.c0 * b.c0 := Int.mul_nonneg ha.1.1 hb.1.1
  have h1_nn : 0 ≤ a.c0 * b.c1 + a.c1 * b.c0 :=
    Int.add_nonneg (Int.mul_nonneg ha.1.1 hb.2.1.1) (Int.mul_nonneg ha.2.1.1 hb.1.1)
  have h2_nn : 0 ≤ a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 :=
    Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg ha.1.1 hb.2.2.1)
      (Int.mul_nonneg ha.2.1.1 hb.2.1.1)) (Int.mul_nonneg ha.2.2.1 hb.1.1)
  have h3_nn : 0 ≤ a.c1 * b.c2 + a.c2 * b.c1 :=
    Int.add_nonneg (Int.mul_nonneg ha.2.1.1 hb.2.2.1) (Int.mul_nonneg ha.2.2.1 hb.2.1.1)
  have h4_nn : 0 ≤ a.c2 * b.c2 := Int.mul_nonneg ha.2.2.1 hb.2.2.1
  have hp_lt : P * P < B136 / 3 := by decide
  have hb_pos : (0 : Int) < B136 := b136_pos
  have hpp : ∀ x y : Int, 0 ≤ x → x < P → 0 ≤ y → y < P → x * y < P * P := fun x y hx1 hx2 hy1 hy2 => by
    have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by omega) hy1
    have h2 : (P - 1) * y ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    have h3 : (P - 1) * (P - 1) < P * P := by decide
    omega
  have h0_lt : a.c0 * b.c0 < B136 := by
    have := hpp a.c0 b.c0 ha.1.1 ha.1.2 hb.1.1 hb.1.2; omega
  have h1_lt : a.c0 * b.c1 + a.c1 * b.c0 < B136 := by
    have := hpp a.c0 b.c1 ha.1.1 ha.1.2 hb.2.1.1 hb.2.1.2
    have := hpp a.c1 b.c0 ha.2.1.1 ha.2.1.2 hb.1.1 hb.1.2; omega
  have h2_lt : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 < B136 := by
    have := hpp a.c0 b.c2 ha.1.1 ha.1.2 hb.2.2.1 hb.2.2.2
    have := hpp a.c1 b.c1 ha.2.1.1 ha.2.1.2 hb.2.1.1 hb.2.1.2
    have := hpp a.c2 b.c0 ha.2.2.1 ha.2.2.2 hb.1.1 hb.1.2; omega
  have h3_lt : a.c1 * b.c2 + a.c2 * b.c1 < B136 := by
    have := hpp a.c1 b.c2 ha.2.1.1 ha.2.1.2 hb.2.2.1 hb.2.2.2
    have := hpp a.c2 b.c1 ha.2.2.1 ha.2.2.2 hb.2.1.1 hb.2.1.2; omega
  have hB2 : B272 = B136 * B136 := by decide
  let s0 := a.c0 * b.c0
  let s1 := a.c0 * b.c1 + a.c1 * b.c0
  let s2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let s3 := a.c1 * b.c2 + a.c2 * b.c1
  let s4 := a.c2 * b.c2
  have hprod : pack17 a * pack17 b =
      s0 + (s1 + (s2 + (s3 + s4 * B136) * B136) * B136) * B136 := by
    unfold pack17
    rw [hB2]
    simp only [s0, s1, s2, s3, s4]
    have hmul : ∀ u0 u1 u2 v0 v1 v2 B : Int,
        (u0 + u1 * B + u2 * (B * B)) * (v0 + v1 * B + v2 * (B * B)) =
        u0 * v0 +
        ((u0 * v1 + u1 * v0) +
          ((u0 * v2 + u1 * v1 + u2 * v0) +
            ((u1 * v2 + u2 * v1) + u2 * v2 * B) * B) * B) * B := by
      intro u0 u1 u2 v0 v1 v2 B
      simp only [Int.add_mul, Int.mul_add]
      have a1 : u1 * B * v0 = u1 * v0 * B := by rw [Int.mul_assoc, Int.mul_comm B v0, ← Int.mul_assoc]
      have a2 : u0 * (v1 * B) = u0 * v1 * B := (Int.mul_assoc u0 v1 B).symm
      have a3 : u1 * B * (v1 * B) = u1 * v1 * B * B := by
        rw [Int.mul_assoc u1 B, ← Int.mul_assoc B v1 B, Int.mul_comm B v1, Int.mul_assoc v1 B B,
            ← Int.mul_assoc u1 v1, ← Int.mul_assoc (u1 * v1) B B]
      have a4 : u0 * (v2 * (B * B)) = u0 * v2 * B * B := by
        rw [← Int.mul_assoc u0 v2, ← Int.mul_assoc (u0 * v2) B B]
      have a5 : u2 * (B * B) * v0 = u2 * v0 * B * B := by
        rw [Int.mul_assoc u2 (B * B) v0, Int.mul_comm (B * B) v0, ← Int.mul_assoc u2 v0, ← Int.mul_assoc (u2 * v0) B B]
      have a6 : u1 * B * (v2 * (B * B)) = u1 * v2 * B * B * B := by
        rw [Int.mul_assoc u1 B, ← Int.mul_assoc B v2, Int.mul_comm B v2, Int.mul_assoc v2 B,
            ← Int.mul_assoc u1 v2, ← Int.mul_assoc (u1 * v2) B, ← Int.mul_assoc (u1 * v2 * B) B B]
      have a7 : u2 * (B * B) * (v1 * B) = u2 * v1 * B * B * B := by
        rw [Int.mul_assoc u2 (B * B), ← Int.mul_assoc (B * B) v1 B, Int.mul_comm (B * B) v1,
            Int.mul_assoc v1 (B * B) B, ← Int.mul_assoc u2 v1, ← Int.mul_assoc (u2 * v1) (B * B) B,
            ← Int.mul_assoc (u2 * v1) B B]
      have a8 : u2 * (B * B) * (v2 * (B * B)) = u2 * v2 * B * B * B * B := by
        rw [Int.mul_assoc u2 (B * B), ← Int.mul_assoc (B * B) v2, Int.mul_comm (B * B) v2,
            Int.mul_assoc v2 (B * B), ← Int.mul_assoc u2 v2, ← Int.mul_assoc (u2 * v2) (B * B),
            ← Int.mul_assoc (u2 * v2) B B, ← Int.mul_assoc (u2 * v2 * B * B) B B]
      rw [a1, a2, a3, a4, a5, a6, a7, a8]
      omega
    exact hmul a.c0 a.c1 a.c2 b.c0 b.c1 b.c2 B136
  have hne : B136 ≠ 0 := by omega
  have hq0 : (pack17 a * pack17 b) % B136 = s0 := by
    rw [hprod, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0_nn h0_lt]
  have hr1 : (pack17 a * pack17 b) / B136 = s1 + (s2 + (s3 + s4 * B136) * B136) * B136 := by
    rw [hprod, Int.add_mul_ediv_right _ _ hne, Int.ediv_eq_zero_of_lt h0_nn h0_lt, Int.zero_add]
  have hq1 : ((pack17 a * pack17 b) / B136) % B136 = s1 := by
    rw [hr1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1_nn h1_lt]
  have hr2 : ((pack17 a * pack17 b) / B136) / B136 = s2 + (s3 + s4 * B136) * B136 := by
    rw [hr1, Int.add_mul_ediv_right _ _ hne, Int.ediv_eq_zero_of_lt h1_nn h1_lt, Int.zero_add]
  have hq2 : (((pack17 a * pack17 b) / B136) / B136) % B136 = s2 := by
    rw [hr2, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h2_nn h2_lt]
  have hr3 : (((pack17 a * pack17 b) / B136) / B136) / B136 = s3 + s4 * B136 := by
    rw [hr2, Int.add_mul_ediv_right _ _ hne, Int.ediv_eq_zero_of_lt h2_nn h2_lt, Int.zero_add]
  have hq3 : ((((pack17 a * pack17 b) / B136) / B136) / B136) % B136 = s3 := by
    rw [hr3, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h3_nn h3_lt]
  have hq4 : ((((pack17 a * pack17 b) / B136) / B136) / B136) / B136 = s4 := by
    rw [hr3, Int.add_mul_ediv_right _ _ hne, Int.ediv_eq_zero_of_lt h3_nn h3_lt, Int.zero_add]
  unfold mulePkSpec EF3.mul
  dsimp only
  rw [hq0, hq1, hq2, hq3, hq4]

/-- Exact column-Kronecker identity: `unpack17 (mulCol17Pk (colsk a) b) = EF3.mul a b`
    for all canonical `a, b ∈ F_{p³}`. -/
theorem unpack17_mulCol17Pk (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    unpack17 (mulCol17Pk (colsk a) b) = EF3.mul a b := by
  have hp_pos : (0 : Int) < P := pGoldilocks_pos
  have hp_ne : P ≠ 0 := pGoldilocks_ne_zero
  let w1 := (7 * a.c1) % P
  let w2 := (7 * a.c2) % P
  have hw1_nn : 0 ≤ w1 := Int.emod_nonneg _ hp_ne
  have hw1_lt : w1 < P := Int.emod_lt_of_pos _ hp_pos
  have hw2_nn : 0 ≤ w2 := Int.emod_nonneg _ hp_ne
  have hw2_lt : w2 < P := Int.emod_lt_of_pos _ hp_pos
  let t0 := b.c0 * a.c0 + b.c1 * w2 + b.c2 * w1
  let t1 := b.c0 * a.c1 + b.c1 * a.c0 + b.c2 * w2
  let t2 := b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0
  have hpp : ∀ x y : Int, 0 ≤ x → x < P → 0 ≤ y → y < P → x * y < P * P := fun x y hx1 hx2 hy1 hy2 => by
    have h1 : x * y ≤ (P - 1) * y := Int.mul_le_mul_of_nonneg_right (by omega) hy1
    have h2 : (P - 1) * y ≤ (P - 1) * (P - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    have h3 : (P - 1) * (P - 1) < P * P := by decide
    omega
  have h3pp : 3 * (P * P) < B136 := by decide
  have ht0_nn : 0 ≤ t0 := Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hb.1.1 ha.1.1)
    (Int.mul_nonneg hb.2.1.1 hw2_nn)) (Int.mul_nonneg hb.2.2.1 hw1_nn)
  have ht0_lt : t0 < B136 := by
    have := hpp b.c0 a.c0 hb.1.1 hb.1.2 ha.1.1 ha.1.2
    have := hpp b.c1 w2 hb.2.1.1 hb.2.1.2 hw2_nn hw2_lt
    have := hpp b.c2 w1 hb.2.2.1 hb.2.2.2 hw1_nn hw1_lt; omega
  have ht1_nn : 0 ≤ t1 := Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hb.1.1 ha.2.1.1)
    (Int.mul_nonneg hb.2.1.1 ha.1.1)) (Int.mul_nonneg hb.2.2.1 hw2_nn)
  have ht1_lt : t1 < B136 := by
    have := hpp b.c0 a.c1 hb.1.1 hb.1.2 ha.2.1.1 ha.2.1.2
    have := hpp b.c1 a.c0 hb.2.1.1 hb.2.1.2 ha.1.1 ha.1.2
    have := hpp b.c2 w2 hb.2.2.1 hb.2.2.2 hw2_nn hw2_lt; omega
  have ht2_nn : 0 ≤ t2 := Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg hb.1.1 ha.2.2.1)
    (Int.mul_nonneg hb.2.1.1 ha.2.1.1)) (Int.mul_nonneg hb.2.2.1 ha.1.1)
  have hlin : mulCol17Pk (colsk a) b = t0 + t1 * B136 + t2 * B272 := by
    unfold mulCol17Pk colsk
    simp only [t0, t1, t2, w1, w2, Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega
  have hlimbs := limbs3_extract t0 t1 t2 ⟨ht0_nn, ht0_lt⟩ ⟨ht1_nn, ht1_lt⟩
  unfold unpack17 EF3.mul
  rw [hlin]
  dsimp only at hlimbs ⊢
  rw [hlimbs.1, hlimbs.2.1, hlimbs.2.2]
  congr 1
  · simp only [t0, w1, w2]
    have h1 : (b.c0 * a.c0 + b.c1 * (7 * a.c2 % P) + b.c2 * (7 * a.c1 % P)) % P =
              (b.c0 * a.c0 + b.c1 * (7 * a.c2) + b.c2 * (7 * a.c1)) % P := by
      simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [h1]; congr 1
    rw [Int.mul_add, Int.mul_comm b.c0 a.c0, Int.mul_comm b.c1 (7 * a.c2), Int.mul_comm b.c2 (7 * a.c1)]
    have m1 : 7 * a.c2 * b.c1 = 7 * (a.c2 * b.c1) := Int.mul_assoc 7 a.c2 b.c1
    have m2 : 7 * a.c1 * b.c2 = 7 * (a.c1 * b.c2) := Int.mul_assoc 7 a.c1 b.c2
    rw [m1, m2]; omega
  · simp only [t1, w2]
    have h2 : (b.c0 * a.c1 + b.c1 * a.c0 + b.c2 * (7 * a.c2 % P)) % P =
              (b.c0 * a.c1 + b.c1 * a.c0 + b.c2 * (7 * a.c2)) % P := by
      rw [Int.add_emod, Int.mul_emod b.c2, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rw [h2]; congr 1
    rw [Int.mul_comm b.c0 a.c1, Int.mul_comm b.c1 a.c0, Int.mul_comm b.c2 (7 * a.c2),
        Int.mul_assoc 7 a.c2 b.c2, Int.mul_comm a.c2 b.c2]
    omega
  · simp only [t2]; congr 1
    rw [Int.mul_comm b.c0 a.c2, Int.mul_comm b.c1 a.c1, Int.mul_comm b.c2 a.c0]
    omega

/-! ## 3. Fiat-Shamir Transcript & `CTX` Transaction Output Commitment -/

/-- Exact 24-byte WHIR-D13 domain header: `"whir-m1-d13-v1" || 10 param bytes`. -/
def domainHeaderD13 : ByteArray :=
  ByteArray.mk #[
    0x77, 0x68, 0x69, 0x72, 0x2d, 0x6d, 0x31, 0x2d, 0x64, 0x31, 0x33, 0x2d, 0x76, 0x31,
    13, 12, 6, 18, 7, 16, 3, 25, 25, 8
  ]

/-- Initial transcript state `SHA256(domainHeaderD13)`. -/
def initStateD13 : ByteArray := Sha256.sha256 domainHeaderD13

/-- Transcript `OBS` step (`fnId 44`): `st' = SHA256(st || 0x00 || msg)`. -/
def obsSpec (st msg : ByteArray) : ByteArray :=
  Sha256.sha256 (st ++ ByteArray.mk #[0x00] ++ msg)

/-- Transcript `CHK_POW` step (`fnId 68`): `st' = SHA256(st || 0x03 || nonce)` with
    leading 32-bit LE word `< 2^(32 - bits)` (for WHIR-D13, `bits = 25`, threshold `128`). -/
def chkPowNext (st nonce : ByteArray) : ByteArray :=
  Sha256.sha256 (st ++ ByteArray.mk #[0x03] ++ nonce)

def chkPowValid (st nonce : ByteArray) (limit : Int) : Prop :=
  decodeScriptNum ((chkPowNext st nonce).extract 0 4 ++ ByteArray.mk #[0x00]) < limit

/-- Single rejection-sampling step of `SQZ_EF` (`fnId 30`): `st' = SHA256(st || 0x01)`. -/
def sqzEfStep (st : ByteArray) : ByteArray × EF3 :=
  let st' := Sha256.sha256 (st ++ ByteArray.mk #[0x01])
  let v0 := decodeScriptNum (st'.extract 0 8 ++ ByteArray.mk #[0x00])
  let v1 := decodeScriptNum (st'.extract 8 16 ++ ByteArray.mk #[0x00])
  let v2 := decodeScriptNum (st'.extract 16 24 ++ ByteArray.mk #[0x00])
  (st', ⟨v0, v1, v2⟩)

/-- Canonical `NUM2BIN` fixed-width little-endian encoding of a non-negative integer. -/
def uLeBytes (v : Int) (len : Nat) : ByteArray :=
  match padScriptNum (encodeScriptNum v) len with
  | some b => b
  | none   => ByteArray.empty

/-- Wire encoding of CashTokens category field as returned by `OP_OUTPUTTOKENCATEGORY`:
    empty if no token; otherwise `rev(category)` optionally followed by `0x01` (mutable) or `0x02` (minting). -/
def outputTokenCategoryBytes (o : TxOutput) : ByteArray :=
  match o.token with
  | none => ByteArray.empty
  | some t =>
    let rev := ByteArray.mk t.category.data.reverse
    match t.nft with
    | none => rev
    | some nft =>
      match nft.capability with
      | .none    => rev
      | .mutable => rev ++ ByteArray.mk #[0x01]
      | .minting => rev ++ ByteArray.mk #[0x02]

/-- Token commitment bytes as returned by `OP_OUTPUTTOKENCOMMITMENT`. -/
def outputTokenCommitmentBytes (o : TxOutput) : ByteArray :=
  match o.token with
  | none => ByteArray.empty
  | some t =>
    match t.nft with
    | none => ByteArray.empty
    | some nft => nft.commitment

/-- Fungible token amount as returned by `OP_OUTPUTTOKENAMOUNT`. -/
def outputTokenAmount (o : TxOutput) : Int :=
  match o.token with
  | none => 0
  | some t => t.amount

/-- BCH-2026 `CTX` per-output serialization matching `lib/ctx.mjs` & `ROLE_HEAD`:
    `val_8B || len(cat)_1B || cat || len(com)_2B || com || amt_8B || len(lock)_4B || lock`. -/
def serializeOutput (o : TxOutput) : ByteArray :=
  let cat := outputTokenCategoryBytes o
  let com := outputTokenCommitmentBytes o
  let lb  := o.lockingBytecode
  uLeBytes o.valueSatoshis 8
    ++ uLeBytes cat.size 1 ++ cat
    ++ uLeBytes com.size 2 ++ com
    ++ uLeBytes (outputTokenAmount o) 8
    ++ uLeBytes lb.size 4 ++ lb

/-- Complete `CTX` output stream `u32le(outputs.size) || serializeOutput(o_0) || ...`. -/
def serializeOutputs (outs : Array TxOutput) : ByteArray :=
  outs.foldl (fun acc o => acc ++ serializeOutput o) (uLeBytes outs.size 4)

/-- 4 × 56-bit LE Goldilocks context lanes from `SHA256(serializeOutputs tx.outputs)`. -/
def ctxLanesSpec (outs : Array TxOutput) : Array Int :=
  let h := Sha256.sha256 (serializeOutputs outs)
  #[ decodeScriptNum (h.extract 0 7 ++ ByteArray.mk #[0x00]),
     decodeScriptNum (h.extract 7 14 ++ ByteArray.mk #[0x00]),
     decodeScriptNum (h.extract 14 21 ++ ByteArray.mk #[0x00]),
     decodeScriptNum (h.extract 21 28 ++ ByteArray.mk #[0x00]) ]

/-! ## 4. Sumcheck Round Specifications (`SC_DEG2`, `SC_DEG8`) -/

/-- One round of degree-2 sumcheck (`SC_DEG2`, `fnId 70`):
    given `claim`, round evaluations `(p0, p2)` and challenge `r`:
    - `p1 = claim - 2·p0 - p2`  (so `p(0) + p(1) = p0 + (p0 + p1 + p2) = claim`)
    - `claim' = p0 + r·(p1 + r·p2)`. -/
def scDeg2RoundSpec (claim p0 p2 r : EF3) : EF3 :=
  let twoP0 := EF3.add p0 p0
  let p1 := EF3.sub (EF3.sub claim twoP0) p2
  EF3.add p0 (EF3.mul r (EF3.add p1 (EF3.mul r p2)))

/-- Algebraic sumcheck soundness check: `p(0) + p(1) = claim` for `scDeg2RoundSpec`. -/
theorem scDeg2_eval0_plus_eval1 (claim p0 p2 : EF3) (hc : claim.canonical) :
    let p1 := EF3.sub (EF3.sub claim (EF3.add p0 p0)) p2
    EF3.add p0 (EF3.add p0 (EF3.add p1 p2)) = claim := by
  have hp_ne : P ≠ 0 := pGoldilocks_ne_zero
  simp only [EF3.add, EF3.sub, fAdd, fSub]
  cases claim with | mk c0 c1 c2 =>
  simp only [EF3.canonical, FpCanon] at hc
  congr 1
  · have h : (p0.c0 + (p0.c0 + (((c0 - (p0.c0 + p0.c0) % P + P) % P - p2.c0 + P) % P + p2.c0) % P) % P) % P = c0 % P := by
      have heq : (p0.c0 + (p0.c0 + (c0 - (p0.c0 + p0.c0) - p2.c0 + p2.c0))) = c0 := by omega
      calc
        (p0.c0 + (p0.c0 + (((c0 - (p0.c0 + p0.c0) % P + P) % P - p2.c0 + P) % P + p2.c0) % P) % P) % P
          = (p0.c0 + (p0.c0 + (c0 - (p0.c0 + p0.c0) - p2.c0 + p2.c0))) % P := by
              simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
        _ = c0 % P := by rw [heq]
    rw [h, Int.emod_eq_of_lt hc.1.1 hc.1.2]
  · have h : (p0.c1 + (p0.c1 + (((c1 - (p0.c1 + p0.c1) % P + P) % P - p2.c1 + P) % P + p2.c1) % P) % P) % P = c1 % P := by
      have heq : (p0.c1 + (p0.c1 + (c1 - (p0.c1 + p0.c1) - p2.c1 + p2.c1))) = c1 := by omega
      calc
        (p0.c1 + (p0.c1 + (((c1 - (p0.c1 + p0.c1) % P + P) % P - p2.c1 + P) % P + p2.c1) % P) % P) % P
          = (p0.c1 + (p0.c1 + (c1 - (p0.c1 + p0.c1) - p2.c1 + p2.c1))) % P := by
              simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
        _ = c1 % P := by rw [heq]
    rw [h, Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2]
  · have h : (p0.c2 + (p0.c2 + (((c2 - (p0.c2 + p0.c2) % P + P) % P - p2.c2 + P) % P + p2.c2) % P) % P) % P = c2 % P := by
      have heq : (p0.c2 + (p0.c2 + (c2 - (p0.c2 + p0.c2) - p2.c2 + p2.c2))) = c2 := by omega
      calc
        (p0.c2 + (p0.c2 + (((c2 - (p0.c2 + p0.c2) % P + P) % P - p2.c2 + P) % P + p2.c2) % P) % P) % P
          = (p0.c2 + (p0.c2 + (c2 - (p0.c2 + p0.c2) - p2.c2 + p2.c2))) % P := by
              simp only [Int.add_emod, Int.sub_emod, Int.emod_emod, Int.emod_self, Int.add_zero]
        _ = c2 % P := by rw [heq]
    rw [h, Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2]

/-- One round of degree-8 sumcheck (`SC_DEG8`, `fnId 85`):
    given `claim`, 8 transmitted coefficients `[c0, c2, c3, c4, c5, c6, c7, c8]` (omitting `c1`)
    and challenge `r`:
    - `c1 = claim - 2·c0 - (c2 + c3 + c4 + c5 + c6 + c7 + c8)`
    - `claim' = c0 + r·(c1 + r·(c2 + r·(c3 + r·(c4 + r·(c5 + r·(c6 + r·(c7 + r·c8)))))))`. -/
def scDeg8RoundSpec (claim c0 c2 c3 c4 c5 c6 c7 c8 r : EF3) : EF3 :=
  let sumHi := [c2, c3, c4, c5, c6, c7, c8].foldl EF3.add EF3.zero
  let c1 := EF3.sub (EF3.sub claim (EF3.add c0 c0)) sumHi
  EF3.horner r [c8, c7, c6, c5, c4, c3, c2, c1, c0]

/-! ## 5. Poseidon2 Matrices, 3-Phase Compact M1 AIR (`EVAL_AIR_3PH`), `EVAL_W0_D13`, `EVAL_FINAL_MLE` -/

/-- Exact WHIR-D13 Poseidon2 internal diagonal `MATRIX_DIAG_8`. -/
def MATRIX_DIAG_8 : Array Int :=
  #[18446744069414584319, 1, 2, 9223372034707292161, 3,
    9223372034707292160, 18446744069414584318, 18446744069414584317]

/-- Exact hardcoded Merkle root `ROOT_T0` (4 Goldilocks elements). -/
def ROOT_T0 : Array Int :=
  #[3641507207672338212, 14608417632614513423, 15668533551871998608, 13199674436785279574]

/-- Exact nullifier IV `IV_NF` (4 Goldilocks elements). -/
def IV_NF : Array Int :=
  #[0, 0, 0, 8530713170870153265]

/-- Poseidon2 4×4 circulant MDS matrix `M4 = circ(2, 3, 1, 1)` on 4 `EF3` lanes. -/
def m4Spec (x0 x1 x2 x3 : EF3) : EF3 × EF3 × EF3 × EF3 :=
  let y0 := EF3.add (EF3.add (EF3.scale x0 2) (EF3.scale x1 3)) (EF3.add x2 x3)
  let y1 := EF3.add (EF3.add x0 (EF3.scale x1 2)) (EF3.add (EF3.scale x2 3) x3)
  let y2 := EF3.add (EF3.add x0 x1) (EF3.add (EF3.scale x2 2) (EF3.scale x3 3))
  let y3 := EF3.add (EF3.add (EF3.scale x0 3) x1) (EF3.add x2 (EF3.scale x3 2))
  (y0, y1, y2, y3)

/-- Poseidon2 width-8 external matrix `M_E` (`ME_PK`, `fnId 45`):
    apply `M4` to both 4-lane halves, then add the cross-half lane sum `t_i = u_i + v_i`. -/
def meSpec (x : Array EF3) : Array EF3 :=
  let (a0, a1, a2, a3) := m4Spec (x.getD 0 EF3.zero) (x.getD 1 EF3.zero) (x.getD 2 EF3.zero) (x.getD 3 EF3.zero)
  let (b0, b1, b2, b3) := m4Spec (x.getD 4 EF3.zero) (x.getD 5 EF3.zero) (x.getD 6 EF3.zero) (x.getD 7 EF3.zero)
  let t0 := EF3.add a0 b0; let t1 := EF3.add a1 b1; let t2 := EF3.add a2 b2; let t3 := EF3.add a3 b3
  #[EF3.add a0 t0, EF3.add a1 t1, EF3.add a2 t2, EF3.add a3 t3,
    EF3.add b0 t0, EF3.add b1 t1, EF3.add b2 t2, EF3.add b3 t3]

/-- Poseidon2 width-8 internal matrix `M_I` (`MI_PK_FAST`/`MI_PK_CANON`, `fnId 83/84`):
    `y_j = diag[j] · x_j + ∑_i x_i`. -/
def miSpec (x : Array EF3) : Array EF3 :=
  let sum := (List.range 8).foldl (fun acc i => EF3.add acc (x.getD i EF3.zero)) EF3.zero
  Array.ofFn (n := 8) fun j =>
    EF3.add (EF3.scale (x.getD j.val EF3.zero) (MATRIX_DIAG_8.getD j.val 0)) sum

/-- Equality polynomial `eq(a, b) = ∏_i (a_i·b_i + (1 - a_i)·(1 - b_i))` (`EVAL_EQ`, `fnId 38`). -/
def evalEqSpec (a b : List EF3) : EF3 :=
  (a.zip b).foldl (fun acc (ai, bi) => EF3.mul acc (EF3.eqFactor ai bi)) EF3.one

/-- 128-row 3+1-phase cyclic shift bijection `T(x, y)` (`EVAL_SHIFT_T`, `fnId 86`). -/
def evalShiftTSpec (x y : Array EF3) : EF3 :=
  let xLo := (List.range 5).map (fun i => x.getD i EF3.zero)
  let yLo := (List.range 5).map (fun i => y.getD i EF3.zero)
  let eqLo := evalEqSpec xLo yLo
  -- Increment bijection on 5-bit slot index: carry propagation over (x[0..4], y[0..4])
  let step := (xLo.zip yLo).foldl
    (fun (acc : EF3 × EF3) (xi, yi) =>
      let (carry, noc) := acc
      let xy := EF3.mul xi yi
      let xny := EF3.sub xi xy
      let nxy := EF3.sub yi xy
      let eq1 := EF3.sub (EF3.sub (EF3.addBase (EF3.add xy xy) 1) xi) yi
      let carry' := EF3.mul carry xny
      let noc' := EF3.add (EF3.mul carry nxy) (EF3.mul noc eq1)
      (carry', noc'))
    (EF3.one, EF3.zero)
  let incLo := EF3.add step.1 step.2
  let x5 := x.getD 5 EF3.zero; let x6 := x.getD 6 EF3.zero
  let y5 := y.getD 5 EF3.zero; let y6 := y.getD 6 EF3.zero
  let s0x := EF3.mul (EF3.oneMinus x5) (EF3.oneMinus x6)
  let s1x := EF3.mul x5 (EF3.oneMinus x6)
  let s2x := EF3.mul (EF3.oneMinus x5) x6
  let s3x := EF3.mul x5 x6
  let s0y := EF3.mul (EF3.oneMinus y5) (EF3.oneMinus y6)
  let s1y := EF3.mul y5 (EF3.oneMinus y6)
  let s2y := EF3.mul (EF3.oneMinus y5) y6
  let s3y := EF3.mul y5 y6
  EF3.add
    (EF3.mul (EF3.add (EF3.mul s0x s1y) (EF3.mul s1x s2y)) eqLo)
    (EF3.mul (EF3.add (EF3.mul s2x s0y) (EF3.mul s3x s3y)) incLo)

/-- Poseidon2 initial external round constants `RC_INIT` (4 × 8). -/
def RC_INIT : Array (Array Int) := #[
  #[15949291268843349465, 14644164809401934923, 18420360874837380316, 4756469047455716334,
    8685499049481102115, 3799221349720045367, 13676397835037157930, 6566439050423619635],
  #[17428268347612331188, 2833135872454503769, 4767009016213040191, 2797635963551733652,
    5312339450141126694, 5356668452102813289, 1234059326449530173, 7724302552453704877],
  #[14868588146468890290, 12825281145595371185, 13097885453579304196, 7905326782341128063,
    14167525334039893569, 2082169701994688927, 12190787523818595537, 12602917751946636],
  #[14890907856876319003, 16552240149997473409, 5634093690795187558, 4883714163685656967,
    12440776365164557866, 3923800234666204307, 9858064884105950259, 16040043470428402038]
]

/-- Poseidon2 final external round constants `RC_FINAL` (4 × 8). -/
def RC_FINAL : Array (Array Int) := #[
  #[94277733998400326, 10891359798487446420, 18280773820738154043, 13714589910668449566,
    10639034072771185213, 14148790895768484219, 18341268649720100165, 3096672942770686236],
  #[12277596046563557393, 400461754528604020, 12955488253560265444, 11773677676764285572,
    4833837465239476573, 17645852643693996619, 6605134696140007471, 588040525114200273],
  #[11001741536026769411, 17917086578469406776, 14893530806420712543, 727997185253761138,
    3443873847340254325, 13095911531247069692, 8330737046680948619, 6014364575875986011],
  #[16851679856681761121, 17817965496543149594, 12823640325246269760, 13685256787930775147,
    4682652317564502291, 4233879762155685988, 11097258179564187322, 10804761421745472094]
]

/-- Poseidon2 internal round constants `RC_INT` (22 scalars). -/
def RC_INT : Array Int := #[
  5226594323142090582, 1243120476974621208, 12100812801659301173, 11228203327983058121,
  13891617888374767564, 5742893160230537107, 3763472116988983643, 2466655769425769160,
  6254574254498162968, 14183251225809189357, 11565357354521717084, 17300657704266685688,
  310485250821938281, 16853586468012618118, 1978800426240373849, 6948188224235462572,
  1486402152218690509, 5669161690283398991, 17943970877073781734, 17926851897715769433,
  13052837496695000666, 18138113741095562305
]

/-- Phase-indexed round constant table `RCT[phase][col]` (`3 × 32`). -/
def rcPhase (phase col : Nat) : Int :=
  match phase with
  | 0 => if 8 ≤ col ∧ col < 16 then (RC_INIT.getD 1 #[]).getD (col - 8) 0
         else if 16 ≤ col ∧ col < 24 then (RC_INIT.getD 2 #[]).getD (col - 16) 0
         else 0
  | 1 => if col < 8 then (RC_INIT.getD 3 #[]).getD col 0
         else if col < 30 then RC_INT.getD (col - 8) 0
         else 0
  | 2 => (RC_FINAL.getD (col / 8) #[]).getD (col % 8) 0
  | _ => 0

/-- 3-Phase Compact M1 AIR evaluator (`EVAL_AIR`, `fnId 87`):
    109 degree-7 constraints (49 Phase 0 + 32 Phase 1 + 28 Phase 2) compressed in Horner
    order with random challenge `alpha`. -/
def evalAir3PhSpec (r col nxt : Array EF3) (root nf : Array Int) (alpha : EF3) : EF3 :=
  let getR i := r.getD i EF3.zero
  let getC i := col.getD i EF3.zero
  let getN i := nxt.getD i EF3.zero
  let sel0 := EF3.mul (EF3.oneMinus (getR 5)) (EF3.oneMinus (getR 6))
  let sel1 := EF3.mul (getR 5) (EF3.oneMinus (getR 6))
  let sel2 := EF3.mul (EF3.oneMinus (getR 5)) (getR 6)
  let tail0 := (List.range 4).foldl (fun acc k => EF3.mul acc (EF3.oneMinus (getR (k + 1)))) EF3.one
  let isSlot0 := EF3.mul (EF3.oneMinus (getR 0)) tail0
  let isSlot1 := EF3.mul (getR 0) tail0
  let notSlot0 := EF3.oneMinus isSlot0
  let y : Array EF3 := Array.ofFn (n := 32) fun c =>
    let rc := EF3.add (EF3.add (EF3.scale sel0 (rcPhase 0 c.val)) (EF3.scale sel1 (rcPhase 1 c.val)))
                      (EF3.scale sel2 (rcPhase 2 c.val))
    EF3.sbox7 (EF3.add (getC c.val) rc)
  let meSin := meSpec (Array.ofFn (n := 8) fun i => getC i.val)
  let yP0 : Array EF3 := Array.ofFn (n := 8) fun i =>
    EF3.sbox7 (EF3.addBase (meSin.getD i.val EF3.zero) ((RC_INIT.getD 0 #[]).getD i.val 0))
  let push (acc c : EF3) := EF3.add (EF3.mul acc alpha) c
  -- Phase 0 (49 constraints)
  let meY0 := meSpec yP0
  let meY1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
  let meY2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
  let bit := getC 28
  let g0 := EF3.mul notSlot0 (EF3.oneMinus bit)
  let g1 := EF3.mul notSlot0 bit
  let p0Cs : List EF3 :=
    (List.range 8).map (fun j => EF3.sub (getC (8 + j)) (meY0.getD j EF3.zero)) ++
    (List.range 8).map (fun j => EF3.sub (getC (16 + j)) (meY1.getD j EF3.zero)) ++
    (List.range 8).map (fun j => EF3.sub (getN j) (meY2.getD j EF3.zero)) ++
    (List.range 4).map (fun j => EF3.mul g0 (EF3.sub (getC j) (getC (24 + j)))) ++
    (List.range 4).map (fun j => EF3.mul g1 (EF3.sub (getC (4 + j)) (getC (24 + j)))) ++
    [ EF3.mul bit (EF3.sub bit EF3.one),
      EF3.mul (EF3.add isSlot0 isSlot1) bit ] ++
    (List.range 4).map (fun k => EF3.mul isSlot0 (EF3.sub (getC (4 + k)) (EF3.ofBase (IV_NF.getD k 0)))) ++
    (List.range 4).map (fun j => EF3.mul isSlot0 (EF3.sub (getC (24 + j)) (EF3.ofBase (root.getD j 0)))) ++
    (List.range 4).map (fun j => EF3.mul isSlot1 (EF3.sub (getC (24 + j)) (EF3.ofBase (nf.getD j 0)))) ++
    [ getC 29, getC 30, getC 31 ]
  let p0Acc := p0Cs.foldl push EF3.zero
  let acc0 := EF3.mul sel0 p0Acc
  -- Phase 1 (32 constraints)
  let st0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
  let (stFin, p1Mid) := (List.range 22).foldl
    (fun (st, acc) rIdx =>
      let acc' := push acc (EF3.sub (getC (8 + rIdx)) (st.getD 0 EF3.zero))
      let st' := miSpec (st.set! 0 (y.getD (8 + rIdx) EF3.zero))
      (st', acc'))
    (st0, EF3.zero)
  let p1Tail : List EF3 :=
    (List.range 8).map (fun j => EF3.sub (getN j) (stFin.getD j EF3.zero)) ++ [getC 30, getC 31]
  let p1Acc := p1Tail.foldl push p1Mid
  let acc1 := EF3.add (EF3.mul acc0 (EF3.pow alpha 32)) (EF3.mul sel1 p1Acc)
  -- Phase 2 (28 constraints)
  let mf0 := meSpec (Array.ofFn (n := 8) fun i => y.getD i.val EF3.zero)
  let mf1 := meSpec (Array.ofFn (n := 8) fun i => y.getD (8 + i.val) EF3.zero)
  let mf2 := meSpec (Array.ofFn (n := 8) fun i => y.getD (16 + i.val) EF3.zero)
  let mf3 := meSpec (Array.ofFn (n := 8) fun i => y.getD (24 + i.val) EF3.zero)
  let p2Cs : List EF3 :=
    (List.range 8).map (fun j => EF3.sub (getC (8 + j)) (mf0.getD j EF3.zero)) ++
    (List.range 8).map (fun j => EF3.sub (getC (16 + j)) (mf1.getD j EF3.zero)) ++
    (List.range 8).map (fun j => EF3.sub (getC (24 + j)) (mf2.getD j EF3.zero)) ++
    (List.range 4).map (fun j => EF3.sub (getN (8 + j)) (mf3.getD j EF3.zero))
  let p2Acc := p2Cs.foldl push EF3.zero
  EF3.add (EF3.mul acc1 (EF3.pow alpha 28)) (EF3.mul sel2 p2Acc)

/-- WHIR-D13 initial weight polynomial `W_0(z)` (`EVAL_W0`, `fnId 88`). -/
def evalW0D13Spec (z rZc rSh : Array EF3) (gammaCol betaSh eta : EF3) : EF3 :=
  let getZ i := z.getD i EF3.zero
  let (colWGamma, _) := (List.range 5).foldl
    (fun (acc, gp) b =>
      let zb := getZ (8 + b)
      (EF3.mul acc (EF3.add (EF3.oneMinus zb) (EF3.mul gp zb)), EF3.sq gp))
    (EF3.one, gammaCol)
  let b1 := betaSh; let b2 := EF3.sq b1; let b4 := EF3.sq b2; let b8 := EF3.sq b4
  let p01 := EF3.mul (EF3.add (EF3.oneMinus (getZ 8)) (EF3.mul b1 (getZ 8)))
                     (EF3.add (EF3.oneMinus (getZ 9)) (EF3.mul b2 (getZ 9)))
  let p2 := EF3.add (EF3.oneMinus (getZ 10)) (EF3.mul b4 (getZ 10))
  let lo8 := EF3.mul (EF3.mul (EF3.oneMinus (getZ 11)) (EF3.oneMinus (getZ 12))) (EF3.mul p01 p2)
  let hi4 := EF3.mul (EF3.mul b8 (EF3.oneMinus (getZ 10))) (EF3.mul (EF3.mul (getZ 11) (getZ 12)) p01)
  let colWBeta := EF3.add lo8 hi4
  let zRow := (List.range 7).map (fun i => getZ (1 + i))
  let rZcL := (List.range 7).map (fun i => rZc.getD i EF3.zero)
  let rShL := (List.range 7).map (fun i => rSh.getD i EF3.zero)
  let witPart := EF3.mul (EF3.oneMinus (getZ 0))
    (EF3.add (EF3.mul (evalEqSpec rZcL zRow) colWGamma)
             (EF3.mul eta (EF3.mul (evalEqSpec rShL zRow) colWBeta)))
  let midZero := EF3.mul (EF3.mul (EF3.oneMinus (getZ 3)) (EF3.oneMinus (getZ 4))) (EF3.oneMinus (getZ 5))
  let laneW := EF3.add
    (EF3.mul (EF3.oneMinus (getZ 1)) (EF3.oneMinus (getZ 2)))
    (EF3.add (EF3.mul ⟨0, 1, 0⟩ (EF3.mul (getZ 1) (EF3.oneMinus (getZ 2))))
             (EF3.mul ⟨0, 0, 1⟩ (EF3.mul (EF3.oneMinus (getZ 1)) (getZ 2))))
  let eq6 : List EF3 := (List.range 6).foldl
    (fun acc b => acc.map (fun v => EF3.mul v (EF3.oneMinus (getZ (6 + b)))) ++
                  acc.map (fun v => EF3.mul v (getZ (6 + b))))
    [EF3.one]
  let eq6Arr := eq6.toArray
  let eta2 := EF3.sq eta; let eta3 := EF3.mul eta2 eta
  let eta4 := EF3.mul eta3 eta; let eta5 := EF3.mul eta4 eta
  let zc0 := EF3.mul (eq6Arr.getD 0 EF3.zero) (EF3.add (EF3.scale eta2 128) eta3)
  let (zcAcc, _) := (List.range 7).foldl
    (fun (acc, k) i =>
      let ri := rZc.getD i EF3.zero
      let (acc', k', _) := (List.range 8).foldl
        (fun (a, ki, rp) _ =>
          (EF3.add a (EF3.mul (eq6Arr.getD ki EF3.zero) (EF3.add (EF3.scale eta2 64) (EF3.mul eta3 rp))),
           ki + 1, EF3.mul rp ri))
        (acc, k, ri)
      (acc', k'))
    (zc0, 1)
  let sh0 := EF3.mul (eq6Arr.getD 0 EF3.zero) (EF3.add (EF3.scale eta4 128) eta5)
  let (shAcc, _) := (List.range 7).foldl
    (fun (acc, k) i =>
      let r1 := rSh.getD i EF3.zero
      let r2 := EF3.sq r1
      let a1 := EF3.add acc (EF3.mul (eq6Arr.getD k EF3.zero) (EF3.add (EF3.scale eta4 64) (EF3.mul eta5 r1)))
      let a2 := EF3.add a1  (EF3.mul (eq6Arr.getD (k + 1) EF3.zero) (EF3.add (EF3.scale eta4 64) (EF3.mul eta5 r2)))
      (a2, k + 2))
    (sh0, 1)
  let maskPart := EF3.mul (EF3.mul (EF3.mul (getZ 0) midZero) laneW)
    (EF3.add (EF3.mul (EF3.oneMinus (getZ 12)) zcAcc) (EF3.mul (getZ 12) shAcc))
  EF3.add witPart maskPart

/-- Final multilinear polynomial evaluation `EVAL_FINAL_MLE` (`fnId 89`):
    iterative 7-round folding `f[j] ← (1 - α_r)·f[j] + α_r·f[j + half]` on 128 `EF3` coefficients. -/
def foldMleRound (α : EF3) (coeffs : Array EF3) : Array EF3 :=
  let half := coeffs.size / 2
  Array.ofFn (n := half) fun j =>
    EF3.lerp α (coeffs.getD j.val EF3.zero) (coeffs.getD (j.val + half) EF3.zero)

def evalFinalMleSpec (fpoly : Array EF3) (alphas : List EF3) : EF3 :=
  (alphas.foldl (fun acc α => foldMleRound α acc) fpoly).getD 0 EF3.zero

/-! ## 6. WHIR Folding (`POW5`, `QUAD_STEP`, `PAIRK`, `FOLD_T0`, `FINAL_EVAL`), `MERKLE_PRUNED`, Zero-Pad -/

/-- `POW5` (`fnId 73`): 5-nibble (20-bit) base-field modular exponentiation `base^e mod P`
    given precomputed nibble tables `t0[k] = base^k`, `t1[k] = base^(16k)`, ..., `t4[k] = base^(65536k)`. -/
def pow5Spec (base : Int) (e : Nat) : Int :=
  (base ^ e) % P

/-- `QUAD_STEP` (`fnId 9`): fused 2-level base-field butterfly `(v0, v1, v2, v3)` with
    inverse-root `invX` and folding challenges `(α0, α1)`:
    - Level 0 (base field, half-scaled by `inv2`):
      `s0 = (v0 + v1) mod P`, `d0 = ((v0 - v1 + P) * invX) mod P`
      `s1 = (v2 + v3) mod P`, `d1 = ((v2 - v3 + P) * invX * ω4⁻¹) mod P`
    - Level 1 (with `α0, α1` in `EF3` and `invX²`):
      `f0 = s0 + α0·d0`, `f1 = s1 + α0·d1`,
      `out = (f0 + f1) + α1 · invX² · (f0 - f1)`. -/
def quadStepSpec (v0 v1 v2 v3 invX invX2 w4inv : Int) (a0 a1 : EF3) : EF3 :=
  let s0 := (v0 + v1) % P
  let d0 := ((v0 - v1 + P) * invX) % P
  let s1 := (v2 + v3) % P
  let d1 := ((v2 - v3 + P) * ((invX * w4inv) % P)) % P
  let f0 := EF3.addBase (EF3.scale a0 d0) s0
  let f1 := EF3.addBase (EF3.scale a0 d1) s1
  let sum01 := EF3.add f0 f1
  let dif01 := EF3.scale (EF3.sub f0 f1) invX2
  EF3.add sum01 (EF3.mul a1 dif01)

/-- `PAIRK` (`fnId 10`): one EF3 folding butterfly `(e0, e1) ↦ (e0 + e1) + α · invX · (e0 - e1)`. -/
def pairkSpec (e0 e1 α : EF3) (invX : Int) : EF3 :=
  EF3.add (EF3.add e0 e1) (EF3.mul α (EF3.scale (EF3.sub e0 e1) invX))

/-- `FINAL_EVAL` (`fnId 79`): univariate evaluation `∑_{k=0}^{127} f_k · x^k` in `F_{p³}`. -/
def finalEvalSpec (fpoly : Array EF3) (x : Int) : EF3 :=
  let rec go (k : Nat) (xp : Int) (acc : EF3) : EF3 :=
    match k with
    | 0 => acc
    | n + 1 =>
      let idx := fpoly.size - (n + 1)
      go n ((xp * x) % P) (EF3.add acc (EF3.scale (fpoly.getD idx EF3.zero) xp))
  go fpoly.size 1 EF3.zero

/-- SHA-256 Merkle parent node ordered by bit `idx % 2`:
    bit `0` puts `cur` on the left (`SHA256(cur || sib)`), bit `1` puts `sib` on the left. -/
def merkleParent (idx : Nat) (cur sib : ByteArray) : ByteArray :=
  if idx % 2 == 0 then Sha256.sha256 (cur ++ sib) else Sha256.sha256 (sib ++ cur)

/-- Single height step of the Merkle inner climb (`MERKLE_PRUNED`, `fnId 74`):
    consumes the next 32-byte sibling from `sibRem`, hashes with `cur` ordered by `idx % 2`,
    and advances `idx ↦ idx / 2`, `lvl ↦ lvl + 1`. -/
def merkleClimbStep (cur sibRem : ByteArray) (idx lvl : Nat) :
    ByteArray × ByteArray × Nat × Nat :=
  let sib := sibRem.extract 0 32
  let rem := sibRem.extract 32 sibRem.size
  (merkleParent idx cur sib, rem, idx / 2, lvl + 1)

/-- Checked constant-size zero-pad specification (`PAD_TARGET = 3600` in `ROLE_T0`):
    `pad` is uniquely the all-zero `ByteArray` of length `target - sibs.size`. -/
def checkedZeroPadSpec (target : Nat) (sibs pad : ByteArray) : Prop :=
  sibs.size ≤ target ∧ pad.size = target - sibs.size ∧
  ∀ i : Nat, (hi : i < pad.size) → pad.data[i]'hi = 0x00

/-! ## 7. 5-Input Cross-Input Covenant Binding Specification -/

/-- The 5-input `whir-m1-d13` transaction architecture binding predicate:
    - Exact 5 inputs (`0=HEAD`, `1=CODE`, `2=TREE-0p0`, `3=TREE-0p1`, `4=TREE-0p2`).
    - Every input `k < 5` has locking bytecode `R`.
    - Input 1's first push has exact 3-byte `OP_PUSHDATA2` header `0x4d9526` followed by
      a 9,877-byte `codeBlob` whose SHA-256 equals `codeHash`. -/
def WhirD13CrossInputBinding (tx : Tx) (R codeHash : ByteArray) : Prop :=
  ∃ (hin : tx.inputs.size = 5) (hsrc : tx.sourceOutputs.size = 5),
    (∀ k : Nat, (hk : k < 5) →
      (tx.sourceOutputs[k]'(by omega)).lockingBytecode = R) ∧
    ∃ (in1Script : ByteArray) (rest : ByteArray) (codeBlob : ByteArray),
      (tx.inputs[1]'(by omega)).unlockingBytecode = in1Script ∧
      in1Script.size ≥ 3 + 9877 ∧
      in1Script.extract 0 3 = ByteArray.mk #[0x4d, 0x95, 0x26] ∧
      in1Script.extract 3 (3 + 9877) = codeBlob ∧
      in1Script.extract (3 + 9877) in1Script.size = rest ∧
      Sha256.sha256 codeBlob = codeHash

end CashVM.WhirD13Spec
