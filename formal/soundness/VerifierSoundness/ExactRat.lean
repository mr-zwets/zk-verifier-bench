/-!
# Exact Positive Rational Arithmetic & Kernel-Verified Square-Root Bounds

Pure Lean 4 (zero external dependencies, zero `Float`, zero `sorry`).
All cryptographic error bounds are represented as exact positive rationals `num / den`
with `den > 0` (proven structurally inside the type). Inequalities and fractional-bit
security bounds (`r^q ≤ 2^{-p}`) are reduced to exact arbitrary-precision `Nat`
inequalities checked directly by the Lean 4 kernel.
-/

namespace VerifierSoundness

/-- Exact non-negative rational number `num / den` with kernel-enforced `den > 0`. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace PosRat

/-- Construct a `PosRat` from `num` and a positive `den` (auto-discharging `0 < den`). -/
abbrev mk' (n d : Nat) (h : 0 < d := by decide) : PosRat := ⟨n, d, h⟩

/-- Embed a natural number `n` as `n / 1`. -/
def ofNat (n : Nat) : PosRat := ⟨n, 1, Nat.zero_lt_one⟩

/-- Zero (`0 / 1`). -/
def zero : PosRat := ofNat 0

/-- One (`1 / 1`). -/
def one : PosRat := ofNat 1

/-- Exact power of two `2^k`. -/
def pow2 (k : Nat) : PosRat := ofNat (2 ^ k)

/-- Exact inverse power of two `2^{-k} = 1 / 2^k`. -/
def invPow2 (k : Nat) : PosRat :=
  ⟨1, 2 ^ k, Nat.two_pow_pos k⟩

/-- Normalize by `Nat.gcd` to keep numerators and denominators compact during sums/products. -/
def reduce (r : PosRat) : PosRat :=
  let g := Nat.gcd r.num r.den
  if hg : 0 < g then
    ⟨r.num / g, r.den / g, Nat.div_pos (Nat.le_of_dvd r.den_pos (Nat.gcd_dvd_right _ _)) hg⟩
  else
    r

/-- Exact cross-multiplication ordering: `a / b ≤ c / d ↔ a * d ≤ c * b`. -/
def le (x y : PosRat) : Prop :=
  x.num * y.den ≤ y.num * x.den

/-- Exact strict ordering: `a / b < c / d ↔ a * d < c * b`. -/
def lt (x y : PosRat) : Prop :=
  x.num * y.den < y.num * x.den

/-- Exact rational equality (equivalence of fractions): `a * d = c * b`. -/
def equiv (x y : PosRat) : Prop :=
  x.num * y.den = y.num * x.den

instance : DecidableRel PosRat.le := fun x y => inferInstanceAs (Decidable (x.num * y.den ≤ y.num * x.den))
instance : DecidableRel PosRat.lt := fun x y => inferInstanceAs (Decidable (x.num * y.den < y.num * x.den))
instance : DecidableRel PosRat.equiv := fun x y => inferInstanceAs (Decidable (x.num * y.den = y.num * x.den))

/-- Exact addition `(a * d + c * b) / (b * d)`. -/
def add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Exact addition followed by gcd reduction (algebraically equal to `add`). -/
def addRed (x y : PosRat) : PosRat :=
  (add x y).reduce

/-- Exact multiplication `(a * c) / (b * d)`. -/
def mul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Exact multiplication followed by gcd reduction (algebraically equal to `mul`). -/
def mulRed (x y : PosRat) : PosRat :=
  (mul x y).reduce

/-- Exact reciprocal `d / n` given `0 < n`. -/
def inv (x : PosRat) (hx : 0 < x.num) : PosRat :=
  ⟨x.den, x.num, hx⟩

/-- Exact division `x / y` given `0 < y.num`. -/
def div (x y : PosRat) (hy : 0 < y.num) : PosRat :=
  mul x (inv y hy)

/-- Exact natural-number power `(n^k) / (d^k)`. -/
def pow (x : PosRat) (k : Nat) : PosRat :=
  ⟨x.num ^ k, x.den ^ k, Nat.pow_pos x.den_pos⟩

/-- Exact division by `2^k`: `(n) / (d * 2^k)`. -/
def divPow2 (x : PosRat) (k : Nat) : PosRat :=
  ⟨x.num, x.den * 2 ^ k, Nat.mul_pos x.den_pos (Nat.two_pow_pos k)⟩

/-- Exact multiplication by a natural number `c * (n / d)`. -/
def scaleNat (c : Nat) (x : PosRat) : PosRat :=
  ⟨c * x.num, x.den, x.den_pos⟩

/-- Exact subtraction `x - y` when `y ≤ x` (returns `0` if `x < y`). -/
def sub (x y : PosRat) : PosRat :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Sum of a list of `PosRat` values (with gcd reduction at each step to keep terms small). -/
def sumList : List PosRat → PosRat
  | [] => zero
  | x :: xs => addRed x (sumList xs)

/-- Unreduced sum of a list of `PosRat` values. -/
def sumListRaw : List PosRat → PosRat
  | [] => zero
  | x :: xs => add x (sumListRaw xs)

/-- `reduce` preserves exact rational value (`equiv`). -/
theorem reduce_equiv (r : PosRat) : equiv r.reduce r := by
  unfold reduce equiv
  dsimp only
  split
  · rename_i hg
    dsimp only
    have h1 : r.num / Nat.gcd r.num r.den * Nat.gcd r.num r.den = r.num :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left r.num r.den)
    have h2 : r.den / Nat.gcd r.num r.den * Nat.gcd r.num r.den = r.den :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right r.num r.den)
    have hmul : (r.num / Nat.gcd r.num r.den * r.den) * Nat.gcd r.num r.den =
                (r.num * (r.den / Nat.gcd r.num r.den)) * Nat.gcd r.num r.den := by
      calc (r.num / Nat.gcd r.num r.den * r.den) * Nat.gcd r.num r.den
          = (r.num / Nat.gcd r.num r.den * Nat.gcd r.num r.den) * r.den := by
              rw [Nat.mul_right_comm]
        _ = r.num * r.den := by rw [h1]
        _ = r.num * (r.den / Nat.gcd r.num r.den * Nat.gcd r.num r.den) := by rw [h2]
        _ = (r.num * (r.den / Nat.gcd r.num r.den)) * Nat.gcd r.num r.den := by
              rw [Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_right hg hmul
  · rfl

theorem equiv_refl (x : PosRat) : equiv x x := rfl

theorem equiv_symm {x y : PosRat} (h : equiv x y) : equiv y x := h.symm

theorem equiv_trans {x y z : PosRat} (h1 : equiv x y) (h2 : equiv y z) : equiv x z := by
  unfold equiv at *
  have hmul : (x.num * z.den) * y.den = (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den
        = (x.num * y.den) * z.den := by rw [Nat.mul_right_comm]
      _ = (y.num * x.den) * z.den := by rw [h1]
      _ = (y.num * z.den) * x.den := by rw [Nat.mul_right_comm]
      _ = (z.num * y.den) * x.den := by rw [h2]
      _ = (z.num * x.den) * y.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right y.den_pos hmul

theorem le_refl (x : PosRat) : le x x := Nat.le_refl _

theorem le_trans {x y z : PosRat} (h1 : le x y) (h2 : le y z) : le x z := by
  unfold le at *
  have hmul : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den
        = (x.num * y.den) * z.den := by rw [Nat.mul_right_comm]
      _ ≤ (y.num * x.den) * z.den := Nat.mul_le_mul_right z.den h1
      _ = (y.num * z.den) * x.den := by rw [Nat.mul_right_comm]
      _ ≤ (z.num * y.den) * x.den := Nat.mul_le_mul_right x.den h2
      _ = (z.num * x.den) * y.den := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hmul y.den_pos

theorem le_of_equiv_left {x x' y : PosRat} (heq : equiv x x') (h : le x' y) : le x y := by
  have hx : le x x' := Nat.le_of_eq heq
  exact le_trans hx h

theorem le_of_equiv_right {x y y' : PosRat} (h : le x y) (heq : equiv y y') : le x y' := by
  have hy : le y y' := Nat.le_of_eq heq
  exact le_trans h hy

private theorem mul_rearrange1 (a b c d : Nat) :
    (a * b) * (c * d) = (a * d) * (b * c) := by
  rw [Nat.mul_assoc, Nat.mul_comm c d, Nat.mul_left_comm b d c, ← Nat.mul_assoc]

private theorem mul_rearrange2 (a b c d : Nat) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm b c d, ← Nat.mul_assoc]

theorem add_equiv_add {x x' y y' : PosRat} (hx : equiv x x') (hy : equiv y y') :
    equiv (add x y) (add x' y') := by
  unfold equiv add at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  congr 1
  · calc x.num * y.den * (x'.den * y'.den)
        = (x.num * x'.den) * (y.den * y'.den) := mul_rearrange2 _ _ _ _
      _ = (x'.num * x.den) * (y.den * y'.den) := by rw [hx]
      _ = (x'.num * y'.den) * (x.den * y.den) := mul_rearrange1 _ _ _ _
  · calc y.num * x.den * (x'.den * y'.den)
        = (y.num * y'.den) * (x.den * x'.den) := mul_rearrange1 _ _ _ _
      _ = (y'.num * y.den) * (x.den * x'.den) := by rw [hy]
      _ = (y'.num * x'.den) * (x.den * y.den) := by
            rw [mul_rearrange1, Nat.mul_comm y.den x.den]

/-- `sumList` (with gcd reduction) is algebraically equal to `sumListRaw`. -/
theorem sumList_equiv_raw (xs : List PosRat) : equiv (sumList xs) (sumListRaw xs) := by
  induction xs with
  | nil => exact equiv_refl zero
  | cons x xs ih =>
    unfold sumList sumListRaw addRed
    exact equiv_trans (reduce_equiv _) (add_equiv_add (equiv_refl x) ih)

theorem add_le_add {x x' y y' : PosRat} (hx : le x x') (hy : le y y') :
    le (add x y) (add x' y') := by
  unfold le add at *
  dsimp only
  have h1 : x.num * y.den * (x'.den * y'.den) ≤ x'.num * y'.den * (x.den * y.den) := by
    calc x.num * y.den * (x'.den * y'.den)
        = (x.num * x'.den) * (y.den * y'.den) := mul_rearrange2 _ _ _ _
      _ ≤ (x'.num * x.den) * (y.den * y'.den) := Nat.mul_le_mul_right _ hx
      _ = (x'.num * y'.den) * (x.den * y.den) := by
            rw [mul_rearrange1]
  have h2 : y.num * x.den * (x'.den * y'.den) ≤ y'.num * x'.den * (x.den * y.den) := by
    calc y.num * x.den * (x'.den * y'.den)
        = (y.num * y'.den) * (x.den * x'.den) := mul_rearrange1 _ _ _ _
      _ ≤ (y'.num * y.den) * (x.den * x'.den) := Nat.mul_le_mul_right _ hy
      _ = (y'.num * x'.den) * (x.den * y.den) := by
            rw [mul_rearrange1, Nat.mul_comm y.den x.den]
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

theorem mul_le_mul {x x' y y' : PosRat} (hx : le x x') (hy : le y y') :
    le (mul x y) (mul x' y') := by
  unfold le mul at *
  dsimp only
  calc (x.num * y.num) * (x'.den * y'.den)
      = (x.num * x'.den) * (y.num * y'.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm y.num x'.den y'.den, ← Nat.mul_assoc]
    _ ≤ (x'.num * x.den) * (y'.num * y.den) := Nat.mul_le_mul hx hy
    _ = (x'.num * y'.num) * (x.den * y.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm x.den y'.num y.den, ← Nat.mul_assoc]

theorem pow_le_pow {x y : PosRat} (h : le x y) : ∀ k : Nat, le (pow x k) (pow y k)
  | 0 => Nat.le_refl 1
  | k + 1 => by
      have ih := pow_le_pow h k
      unfold le pow at *
      dsimp only
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      calc (x.num ^ k * x.num) * (y.den ^ k * y.den)
          = (x.num ^ k * y.den ^ k) * (x.num * y.den) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm x.num (y.den ^ k) y.den, ← Nat.mul_assoc]
        _ ≤ (y.num ^ k * x.den ^ k) * (y.num * x.den) := Nat.mul_le_mul ih h
        _ = (y.num ^ k * y.num) * (x.den ^ k * x.den) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (x.den ^ k) y.num x.den, ← Nat.mul_assoc]

/-- Exact rational upper bound on `√x`: `u` certifies `√x ≤ u` via `x ≤ u²` (no `Float`!). -/
structure SqrtUpper (x : PosRat) where
  val : PosRat
  sq_ge : le x (mul val val)

/-- Exact square root of `2^{-2k}` is `2^{-k}` (`(2^{-k})² = 2^{-2k}`). -/
def sqrtUpperInvPow2Even (k : Nat) : SqrtUpper (invPow2 (2 * k)) where
  val := invPow2 k
  sq_ge := by
    unfold le invPow2 mul
    dsimp only
    rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_add, Nat.two_mul]
    exact Nat.le_refl _

/-- Exact square root of `2^{2k}` is `2^k` (`(2^k)² = 2^{2k}`). -/
def sqrtUpperPow2Even (k : Nat) : SqrtUpper (pow2 (2 * k)) where
  val := pow2 k
  sq_ge := by
    unfold le pow2 ofNat mul
    dsimp only
    rw [Nat.mul_one, Nat.mul_one, ← Nat.pow_add, Nat.two_mul]
    exact Nat.le_refl _

/-- General kernel-checked rational upper bound on `√x` from any candidate `u` with `x ≤ u²`. -/
def mkSqrtUpper (x u : PosRat) (h : le x (mul u u) := by decide) : SqrtUpper x :=
  ⟨u, h⟩

/-- Integer-bit security predicate: `r ≤ 2^{-bits}`. -/
def BitsAtLeast (r : PosRat) (bits : Nat) : Prop :=
  le r (invPow2 bits)

instance (r : PosRat) (bits : Nat) : Decidable (BitsAtLeast r bits) :=
  inferInstanceAs (Decidable (le r (invPow2 bits)))

/-- Exact fractional-bit security predicate: `r^den ≤ 2^{-num}`, equivalent to `-log₂(r) ≥ num / den`
with ZERO floating-point arithmetic. -/
def FractionalBitsAtLeast (r : PosRat) (num den : Nat) : Prop :=
  le (pow r den) (invPow2 num)

instance (r : PosRat) (num den : Nat) : Decidable (FractionalBitsAtLeast r num den) :=
  inferInstanceAs (Decidable (le (pow r den) (invPow2 num)))

/-- Monotonicity: if `r ≤ 2^{-b₂}` and `b₁ ≤ b₂`, then `r ≤ 2^{-b₁}`. -/
theorem bits_mono {r : PosRat} {b1 b2 : Nat} (hb : b1 ≤ b2) (hr : BitsAtLeast r b2) :
    BitsAtLeast r b1 := by
  apply le_trans hr
  unfold le invPow2
  dsimp only
  rw [Nat.one_mul, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) hb

/-- Algebraic factoring lemma for fractional-bit bounds:
proving `(r * 2^b)^d ≤ 2^{-rem}` proves `r^d ≤ 2^{-(b*d + rem)}` (`-log₂ r ≥ b + rem/d`)
while keeping every power-of-two exponent small (`≤ max(b, rem)`). -/
theorem fractionalBits_of_scaled {r : PosRat} {b rem d : Nat}
    (h : le (pow (mul r (pow2 b)) d) (invPow2 rem)) :
    FractionalBitsAtLeast r (b * d + rem) d := by
  unfold FractionalBitsAtLeast le pow mul pow2 ofNat invPow2 at *
  dsimp only at *
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mul_one] at h
  exact h

/-- Reverse factoring lemma: proving `r^d ≤ 2^{-num}` with `num ≥ b * d` implies `r ≤ 2^{-b}`
when `d > 0`? Even simpler: direct lower bound `2^{-b} < r` is `lt (invPow2 b) r`. -/
theorem bits_of_fractionalBits_int {r : PosRat} {b rem d : Nat} (hd : 0 < d)
    (h : FractionalBitsAtLeast r (b * d + rem) d) :
    BitsAtLeast r b := by
  unfold BitsAtLeast FractionalBitsAtLeast le pow invPow2 at *
  dsimp only at *
  rw [Nat.one_mul] at *
  have h1 : (r.num * 2 ^ b) ^ d ≤ r.den ^ d := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    have hle : 2 ^ (b * d) ≤ 2 ^ (b * d + rem) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hle) h
  by_cases hgt : r.num * 2 ^ b ≤ r.den
  · exact hgt
  · exfalso
    have hlt : r.den < r.num * 2 ^ b := Nat.lt_of_not_ge hgt
    have hpowlt : r.den ^ d < (r.num * 2 ^ b) ^ d := by
      clear h h1 hgt
      induction d with
      | zero => exact False.elim (Nat.lt_irrefl 0 hd)
      | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.one_mul]
          exact hlt
        | succ m =>
          have ih' := ih (Nat.succ_pos m)
          have hpos : 0 < (r.num * 2 ^ b) ^ (m + 1) :=
            Nat.pow_pos (Nat.lt_trans r.den_pos hlt)
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih' r.den_pos)
            (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
    exact Nat.not_le_of_gt hpowlt h1

/-- Every `PosRat` in a list satisfies `BitsAtLeast · b`. -/
def AllBitsAtLeast (rs : List PosRat) (bits : Nat) : Prop :=
  ∀ r ∈ rs, BitsAtLeast r bits

end PosRat
end VerifierSoundness
