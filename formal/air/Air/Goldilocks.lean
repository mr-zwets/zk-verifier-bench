/-!
# Air.Goldilocks

Zero-dependency Lean 4 formalization of the Goldilocks prime field
`F_p` with `p = 2^64 - 2^32 + 1 = 18446744069414584321`:

- Pure-kernel Pocklington primality proof for `P` (using `2^32 | P - 1`, `2^64 > P`,
  and generator witness `7^((P-1)/2) ≡ -1 (mod P)` — zero Mathlib, zero `native_decide`).
- Pure extended Euclidean algorithm (`egcd`) giving Bézout's identity, Euclid's lemma,
  and exact multiplicative inverses in `F_p`.
- Canonical field representation `Fp := { val : Nat // val < P }` with full commutative ring
  laws, exact multiplicative inverse, and integral domain property (`a * b = 0 ↔ a = 0 ∨ b = 0`).
- Degree-7 Poseidon2/MiniVM S-box `sbox7`, boolean & 4-element polynomial roots, and
  multilinear equality-tensor expansion (`expandEqBits`).

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Air

/-! ## 1. Extended Euclidean Algorithm & Coprimality Helpers -/

/-- Extended Euclidean algorithm returning `(x, y)` such that `a * x + b * y = Nat.gcd a b`. -/
def egcd (a b : Nat) : Int × Int :=
  match b with
  | 0 => (1, 0)
  | b' + 1 =>
    let (x1, y1) := egcd (b' + 1) (a % (b' + 1))
    (y1, x1 - Int.ofNat (a / (b' + 1)) * y1)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b')

/-- Bézout's identity for `egcd`: `(a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = Nat.gcd a b`. -/
theorem egcd_bezout (a b : Nat) :
    (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = (Nat.gcd a b : Int) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero => unfold egcd; simp
    | succ b' =>
      unfold egcd
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      have hrec := ih (a % (b' + 1)) hlt (b' + 1)
      dsimp only
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← hrec]
      have hdiv : (a : Int) = ((b' + 1 : Nat) : Int) * (a / (b' + 1) : Nat) + (a % (b' + 1) : Nat) := by
        have := (Nat.div_add_mod a (b' + 1)).symm
        omega
      let x1 := (egcd (b' + 1) (a % (b' + 1))).1
      let y1 := (egcd (b' + 1) (a % (b' + 1))).2
      show (a : Int) * y1 + ((b' + 1 : Nat) : Int) * (x1 - (a / (b' + 1) : Nat) * y1) =
           ((b' + 1 : Nat) : Int) * x1 + (a % (b' + 1) : Nat) * y1
      rw [hdiv, Int.add_mul, Int.mul_sub]
      have h1 : ((b' + 1 : Nat) : Int) * (a / (b' + 1) : Nat) * y1 =
                ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) * y1) := Int.mul_assoc _ _ _
      rw [h1]
      omega

/-- Euclid's coprime divisibility lemma: `Nat.gcd a b = 1 → a ∣ b * c → a ∣ c`. -/
theorem dvd_of_gcd_one_mul_left {a b c : Nat} (hg : Nat.gcd a b = 1) (hdvd : a ∣ b * c) : a ∣ c := by
  rcases hdvd with ⟨q, hq⟩
  have hbez := egcd_bezout a b
  rw [hg] at hbez
  let x := (egcd a b).1
  let y := (egcd a b).2
  have hc : (c : Int) = (a : Int) * (x * c + y * q) := by
    have hmul := congrArg (· * (c : Int)) hbez
    rw [Int.ofNat_one, Int.one_mul, Int.add_mul] at hmul
    have hbc : (b : Int) * y * c = (a : Int) * (y * q) := by
      have hqI : (b : Int) * c = (a : Int) * q := by
        have := congrArg Int.ofNat hq
        simpa [Int.natCast_mul] using this
      calc (b : Int) * y * c = y * ((b : Int) * c) := by
            rw [Int.mul_comm (b : Int) y, Int.mul_assoc]
        _ = y * ((a : Int) * q) := by rw [hqI]
        _ = (a : Int) * (y * q) := by rw [← Int.mul_assoc, Int.mul_comm y (a : Int), Int.mul_assoc]
    rw [Int.mul_assoc, hbc, ← Int.mul_add] at hmul
    exact hmul.symm
  have hmodI : ((c : Int) % (a : Int)) = 0 := by
    rw [hc, Int.mul_emod_right]
  have hmodN : c % a = 0 := by
    have hcast : ((c % a : Nat) : Int) = (c : Int) % (a : Int) := Int.natCast_emod c a
    omega
  exact Nat.dvd_of_mod_eq_zero hmodN

theorem gcd_one_mul_left {a b m : Nat} (ha : Nat.gcd a m = 1) (hb : Nat.gcd b m = 1) :
    Nat.gcd (a * b) m = 1 := by
  let g := Nat.gcd (a * b) m
  have hg_ab : g ∣ a * b := Nat.gcd_dvd_left (a * b) m
  have hg_m : g ∣ m := Nat.gcd_dvd_right (a * b) m
  have hga : Nat.gcd g a = 1 := by
    have hd1 : Nat.gcd g a ∣ a := Nat.gcd_dvd_right g a
    have hd2 : Nat.gcd g a ∣ m := Nat.dvd_trans (Nat.gcd_dvd_left g a) hg_m
    have hd3 : Nat.gcd g a ∣ Nat.gcd a m := Nat.dvd_gcd hd1 hd2
    rw [ha] at hd3
    exact Nat.eq_one_of_dvd_one hd3
  have hgb : g ∣ b := dvd_of_gcd_one_mul_left hga hg_ab
  have hd : g ∣ Nat.gcd b m := Nat.dvd_gcd hgb hg_m
  rw [hb] at hd
  exact Nat.eq_one_of_dvd_one hd

/-! ## 2. Goldilocks Prime `P = 2^64 - 2^32 + 1` & Pure-Kernel Primality Proof -/

/-- The Goldilocks prime `P = 2^64 - 2^32 + 1 = 18446744069414584321`. -/
def P : Nat := 18446744069414584321

theorem P_eq : P = 2 ^ 64 - 2 ^ 32 + 1 := rfl
theorem P_pos : 0 < P := by decide
theorem P_gt_one : 1 < P := by decide
theorem P_ne_zero : P ≠ 0 := by decide

/-- Structural-fuel binary modular exponentiation (reduces directly in the Lean kernel!). -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, base, exp, m =>
    if exp = 0 then 1 % m
    else
      let half := powModFuel fuel base (exp / 2) m
      let sq := (half * half) % m
      if exp % 2 = 0 then sq else (sq * base) % m

theorem powModFuel_eq_pow_mod :
    ∀ (fuel base exp m : Nat), exp < 2 ^ fuel → powModFuel fuel base exp m = base ^ exp % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro base exp m hexp
    have h0 : exp = 0 := by simp at hexp; omega
    subst h0; rfl
  | succ fuel ih =>
    intro base exp m hexp
    unfold powModFuel
    split
    · next h => subst h; simp
    · next h =>
      have hdiv : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hexp; omega
      rw [ih base (exp / 2) m hdiv]
      dsimp only
      have hsq : base ^ (exp / 2) % m * (base ^ (exp / 2) % m) % m = base ^ (2 * (exp / 2)) % m := by
        rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.pow_add, Nat.two_mul]
      split
      · next heven =>
        rw [hsq]
        have hn : 2 * (exp / 2) = exp := by omega
        rw [hn]
      · next hodd =>
        rw [hsq, Nat.mod_mul_mod, ← Nat.pow_succ]
        have hn : (2 * (exp / 2)).succ = exp := by omega
        rw [hn]

set_option maxRecDepth 2000 in
/-- Kernel-verified Pocklington witness: `7^((P-1)/2) ≡ P - 1 (mod P)`. -/
theorem powModFuel_seven_half_P : powModFuel 64 7 ((P - 1) / 2) P = P - 1 := by decide

theorem seven_pow_half_P_mod : 7 ^ ((P - 1) / 2) % P = P - 1 := by
  rw [← powModFuel_eq_pow_mod 64 7 ((P - 1) / 2) P (by decide)]
  exact powModFuel_seven_half_P

/-- Pigeonhole on `Fin n → Fin m` when `m < n`. -/
private theorem pigeonhole_fin :
    ∀ (n m : Nat) (f : Fin n → Fin m), m < n →
      ∃ i j : Fin n, i.val < j.val ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro m _ hm; omega
  | succ n ih =>
    intro m f hm
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      by_cases hex : ∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · rcases hex with ⟨i, hi⟩
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, i.isLt, hi⟩
      · have hne : ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ f last := by
          intro i heq; exact hex ⟨i, heq⟩
        let punch (x : Fin (m + 1)) (hx : x ≠ f last) : Fin m :=
          if hlt : x.val < (f last).val then ⟨x.val, by omega⟩
          else ⟨x.val - 1, by
            have hne' : x.val ≠ (f last).val := fun h => hx (Fin.ext h)
            omega⟩
        let g : Fin n → Fin m := fun i => punch (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne i)
        have hmn : m < n := by omega
        obtain ⟨i, j, hij, hg⟩ := ih m g hmn
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
        dsimp only [g, punch] at hg
        have hfi' : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val := fun h => hne i (Fin.ext h)
        have hfj' : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val := fun h => hne j (Fin.ext h)
        split at hg <;> split at hg
        · have hv := congrArg Fin.val hg; dsimp only at hv; exact Fin.ext hv
        · have hv := congrArg Fin.val hg; dsimp only at hv; omega
        · have hv := congrArg Fin.val hg; dsimp only at hv; omega
        · have hv := congrArg Fin.val hg; dsimp only at hv; exact Fin.ext (by omega)

/-- Minimal-order divisibility: if `r > 0` is minimal with `a^r % d = 1` (for `d > 1`),
    then `a^e % d = 1 → r ∣ e`. -/
private theorem dvd_of_pow_mod_eq_one_minimal {d a r : Nat}
    (hd1 : 1 < d) (hr_pos : 0 < r) (hr1 : a ^ r % d = 1)
    (hmin : ∀ k, 0 < k → k < r → a ^ k % d ≠ 1)
    {e : Nat} (he : a ^ e % d = 1) : r ∣ e := by
  have hmod : a ^ (e % r) % d = 1 := by
    have hdiv : e = r * (e / r) + e % r := (Nat.div_add_mod e r).symm
    have h1 : a ^ e % d = ((a ^ r) ^ (e / r) * a ^ (e % r)) % d := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← hdiv]
    have h2 : (a ^ r) ^ (e / r) % d = 1 := by
      induction (e / r) with
      | zero => simp [Nat.mod_eq_of_lt hd1]
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.mul_mod, ihk, hr1, Nat.one_mul, Nat.mod_eq_of_lt hd1]
    rw [h1, Nat.mul_mod, h2, Nat.one_mul, Nat.mod_mod] at he
    exact he
  by_cases h0 : e % r = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    exact hmin (e % r) (Nat.pos_of_ne_zero h0) (Nat.mod_lt e hr_pos) hmod

/-- Find the least `k ∈ [cur, cur + fuel]` satisfying a decidable predicate `Q`. -/
private def leastPosAux (Q : Nat → Prop) [DecidablePred Q] : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur => if Q cur then cur else leastPosAux Q fuel (cur + 1)

private theorem leastPosAux_spec (Q : Nat → Prop) [DecidablePred Q] :
    ∀ fuel cur, (∃ k, cur ≤ k ∧ k ≤ cur + fuel ∧ Q k) →
      cur ≤ leastPosAux Q fuel cur ∧
      Q (leastPosAux Q fuel cur) ∧
      ∀ j, cur ≤ j → j < leastPosAux Q fuel cur → ¬ Q j := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur ⟨k, hk1, hk2, hqk⟩
    have : k = cur := by omega
    subst this
    simp only [leastPosAux]
    exact ⟨Nat.le_refl _, hqk, fun j hj1 hj2 => by omega⟩
  | succ fuel ih =>
    intro cur ⟨k, hk1, hk2, hqk⟩
    unfold leastPosAux
    split
    · next hcur =>
      exact ⟨Nat.le_refl _, hcur, fun j hj1 hj2 => by omega⟩
    · next hncur =>
      have hk_gt : cur + 1 ≤ k := by
        have : k ≠ cur := fun h => hncur (h ▸ hqk)
        omega
      obtain ⟨hge, hq, hmin⟩ := ih (cur + 1) ⟨k, hk_gt, by omega, hqk⟩
      refine ⟨by omega, hq, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = cur
      · subst hjeq; exact hncur
      · exact hmin j (by omega) hj2

/-- Coprimality `Nat.gcd 7 d = 1` for every divisor `d ∣ P` (since `7` is prime and `7 ∤ P`). -/
private theorem gcd_seven_of_dvd_P {d : Nat} (hd : d ∣ P) : Nat.gcd 7 d = 1 := by
  have hg7 : Nat.gcd 7 d ∣ 7 := Nat.gcd_dvd_left 7 d
  have hgp : Nat.gcd 7 d ∣ P := Nat.dvd_trans (Nat.gcd_dvd_right 7 d) hd
  have hle : Nat.gcd 7 d ≤ 7 := Nat.le_of_dvd (by decide) hg7
  have hmod7 : 7 % Nat.gcd 7 d = 0 := Nat.mod_eq_zero_of_dvd hg7
  have hpos : 0 < Nat.gcd 7 d := Nat.pos_of_dvd_of_pos hg7 (by decide)
  have hcases : Nat.gcd 7 d = 1 ∨ Nat.gcd 7 d = 7 := by
    have : Nat.gcd 7 d = 1 ∨ Nat.gcd 7 d = 2 ∨ Nat.gcd 7 d = 3 ∨
           Nat.gcd 7 d = 4 ∨ Nat.gcd 7 d = 5 ∨ Nat.gcd 7 d = 6 ∨ Nat.gcd 7 d = 7 := by omega
    rcases this with h | h | h | h | h | h | h <;> rw [h] at hmod7
    · exact Or.inl h
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact Or.inr h
  rcases hcases with h1 | h7
  · exact h1
  · rw [h7] at hgp
    have : P % 7 = 0 := Nat.mod_eq_zero_of_dvd hgp
    have : P % 7 ≠ 0 := by decide
    contradiction

/-- Pure-kernel Pocklington primality proof: `P = 2^64 - 2^32 + 1` has no nontrivial divisor! -/
theorem P_prime_divisors : ∀ d : Nat, d ∣ P → d = 1 ∨ d = P := by
  intro d hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdp : d = P
  · exact Or.inr hdp
  exfalso
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd P_pos
  let m := if d * d ≤ P then d else P / d
  have hm_dvd : m ∣ P := by
    dsimp only [m]; split
    · exact hd
    · exact Nat.div_dvd_of_dvd hd
  have hm_gt1 : 1 < m := by
    dsimp only [m]; split
    · omega
    · rcases hd with ⟨q, hq⟩
      have hqeq : P / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd_pos]
      rw [hqeq]
      by_cases hq1 : q ≤ 1
      · have hq0 : q = 0 ∨ q = 1 := by omega
        rcases hq0 with rfl | rfl
        · simp at hq; exact absurd hq P_ne_zero
        · simp at hq; exact absurd hq.symm hdp
      · omega
  have hm_sq : m * m ≤ P := by
    dsimp only [m]; split
    · assumption
    · next hgt =>
      rcases hd with ⟨q, hq⟩
      have hqeq : P / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd_pos]
      rw [hqeq]
      have hqd : q < d := by
        cases Nat.lt_or_ge q d with
        | inl hlt => exact hlt
        | inr hge =>
          have h1 : d * d ≤ d * q := Nat.mul_le_mul_left d hge
          rw [← hq] at h1
          exact absurd h1 hgt
      have h2 : q * q ≤ d * q := Nat.mul_le_mul_right q (Nat.le_of_lt hqd)
      omega
  -- `7^((P-1)/2) ≡ m - 1 (mod m)` and `7^(P-1) ≡ 1 (mod m)`
  have hhalf_P : 7 ^ ((P - 1) / 2) % P = P - 1 := seven_pow_half_P_mod
  have hhalf_add : (7 ^ ((P - 1) / 2) + 1) % P = 0 := by
    rw [Nat.add_mod, hhalf_P, Nat.mod_eq_of_lt P_gt_one]
    have : P - 1 + 1 = P := by decide
    rw [this, Nat.mod_self]
  have hm_dvd_half_add : m ∣ 7 ^ ((P - 1) / 2) + 1 :=
    Nat.dvd_trans hm_dvd (Nat.dvd_of_mod_eq_zero hhalf_add)
  have hhalf_ne1 : 7 ^ ((P - 1) / 2) % m ≠ 1 := by
    intro h1
    have hmod0 : (7 ^ ((P - 1) / 2) + 1) % m = 0 := Nat.mod_eq_zero_of_dvd hm_dvd_half_add
    rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hm_gt1] at hmod0
    have hm2 : m ∣ 2 := Nat.dvd_of_mod_eq_zero hmod0
    have hle2 : m ≤ 2 := Nat.le_of_dvd (by decide) hm2
    have hm_eq2 : m = 2 := by omega
    rw [hm_eq2] at hm_dvd
    have : P % 2 = 0 := Nat.mod_eq_zero_of_dvd hm_dvd
    have : P % 2 = 1 := by decide
    omega
  have hfull_1 : 7 ^ (P - 1) % m = 1 := by
    have h2half : 2 * ((P - 1) / 2) = P - 1 := by decide
    have hmod_half : 7 ^ ((P - 1) / 2) % m = m - 1 := by
      have h0 : (7 ^ ((P - 1) / 2) + 1) % m = 0 := Nat.mod_eq_zero_of_dvd hm_dvd_half_add
      let x := 7 ^ ((P - 1) / 2) % m
      have hlt : x < m := Nat.mod_lt (7 ^ ((P - 1) / 2)) (by omega : 0 < m)
      have hx : (x + 1) % m = 0 := by
        simpa [x, Nat.add_mod, Nat.mod_eq_of_lt hm_gt1] using h0
      have hle : x + 1 ≤ m := by omega
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt1 => rw [Nat.mod_eq_of_lt hlt1] at hx; omega
      | inr heq1 => omega
    calc
      7 ^ (P - 1) % m = 7 ^ (2 * ((P - 1) / 2)) % m := by rw [h2half]
      _ = (7 ^ ((P - 1) / 2) * 7 ^ ((P - 1) / 2)) % m := by rw [Nat.two_mul, Nat.pow_add]
      _ = ((m - 1) * (m - 1)) % m := by rw [Nat.mul_mod, hmod_half]
      _ = (m * (m - 2) + 1) % m := by
          have heq : (m - 1) * (m - 1) = m * (m - 2) + 1 := by
            let k := m - 2
            have hk1 : m - 1 = k + 1 := by omega
            have hk2 : m = k + 2 := by omega
            rw [hk1, hk2, Nat.add_sub_cancel]
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            simp only [Nat.two_mul, Nat.add_mul]
            omega
          exact congrArg (· % m) heq
      _ = 1 % m := Nat.mul_add_mod m (m - 2) 1
      _ = 1 := Nat.mod_eq_of_lt hm_gt1
  -- Let `r` be the least positive exponent with `7^r % m = 1`.
  let Q : Nat → Prop := fun k => 7 ^ k % m = 1
  have hQex : ∃ k, 1 ≤ k ∧ k ≤ 1 + (P - 2) ∧ Q k :=
    ⟨P - 1, by decide, by decide, hfull_1⟩
  let r := leastPosAux Q (P - 2) 1
  obtain ⟨hr_ge1, hr_eq1, hr_min⟩ := leastPosAux_spec Q (P - 2) 1 hQex
  have hr_pos : 0 < r := by omega
  have hr_dvd : r ∣ P - 1 :=
    dvd_of_pow_mod_eq_one_minimal hm_gt1 hr_pos hr_eq1 (fun k hk1 hk2 => hr_min k hk1 hk2) hfull_1
  have hr_ndvd : ¬ (r ∣ (P - 1) / 2) := by
    intro ⟨q, hq⟩
    have hpow : 7 ^ ((P - 1) / 2) % m = 1 := by
      rw [hq, Nat.pow_mul]
      clear hq
      induction q with
      | zero => simp [Nat.mod_eq_of_lt hm_gt1]
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.mul_mod, ihk, hr_eq1, Nat.one_mul, Nat.mod_eq_of_lt hm_gt1]
    exact hhalf_ne1 hpow
  -- `r ∣ 2^32 * (2^32 - 1)` and `r ∤ 2^31 * (2^32 - 1)` implies `2^32 ∣ r`.
  have h2_32_dvd_r : 2 ^ 32 ∣ r := by
    have hp_fact : P - 1 = 2 ^ 32 * (2 ^ 32 - 1) := by decide
    have hhalf_fact : (P - 1) / 2 = 2 ^ 31 * (2 ^ 32 - 1) := by decide
    have hodd_c : (2 ^ 32 - 1) % 2 = 1 := by decide
    have h2_dvd_of_odd_mul : ∀ a b : Nat, a % 2 = 1 → 2 ∣ a * b → 2 ∣ b := by
      intro a b ha h2ab
      have hg : Nat.gcd 2 a = 1 := by
        have hd : Nat.gcd 2 a ∣ 2 := Nat.gcd_dvd_left 2 a
        have hda : Nat.gcd 2 a ∣ a := Nat.gcd_dvd_right 2 a
        have hpos : 0 < Nat.gcd 2 a := Nat.pos_of_dvd_of_pos hd (by decide)
        have hle : Nat.gcd 2 a ≤ 2 := Nat.le_of_dvd (by decide) hd
        have : Nat.gcd 2 a = 1 ∨ Nat.gcd 2 a = 2 := by omega
        rcases this with h1 | h2
        · exact h1
        · rw [h2] at hda; have := Nat.mod_eq_zero_of_dvd hda; omega
      exact dvd_of_gcd_one_mul_left hg h2ab
    have haux : ∀ k c r : Nat, c % 2 = 1 → r ∣ 2 ^ k * c → ¬ (r ∣ 2 ^ (k - 1) * c) → 1 ≤ k → 2 ^ k ∣ r := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ hk; omega
      | succ k ihk =>
        intro c r hc hdvd hndvd _
        cases k with
        | zero =>
          simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hdvd hndvd ⊢
          rcases hdvd with ⟨q, hq⟩
          by_cases h2r : r % 2 = 0
          · exact Nat.dvd_of_mod_eq_zero h2r
          · exfalso
            have hr_odd : r % 2 = 1 := by omega
            have h2rq : 2 ∣ r * q := ⟨c, hq.symm⟩
            rcases h2_dvd_of_odd_mul r q hr_odd h2rq with ⟨q', hq'⟩
            rw [hq', ← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc] at hq
            exact hndvd ⟨q', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq⟩
        | succ k' =>
          have h2r : 2 ∣ r := by
            rcases hdvd with ⟨q, hq⟩
            by_cases hmod : r % 2 = 0
            · exact Nat.dvd_of_mod_eq_zero hmod
            · exfalso
              have hr_odd : r % 2 = 1 := by omega
              have hpow : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hpow, Nat.mul_assoc] at hq
              have h2rq : 2 ∣ r * q := ⟨2 ^ (k' + 1) * c, hq.symm⟩
              rcases h2_dvd_of_odd_mul r q hr_odd h2rq with ⟨q', hq'⟩
              have hq2 : 2 * (2 ^ (k' + 1) * c) = 2 * (r * q') := by
                calc 2 * (2 ^ (k' + 1) * c) = r * q := hq
                  _ = r * (2 * q') := by rw [hq']
                  _ = 2 * (r * q') := by rw [← Nat.mul_assoc, Nat.mul_comm r 2, Nat.mul_assoc]
              have hdiv : 2 ^ (k' + 1) * c = r * q' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq2
              have hdvd_prev : r ∣ 2 ^ (k' + 1 + 1 - 1) * c := by
                rw [Nat.add_sub_cancel]
                exact ⟨q', hdiv⟩
              exact hndvd hdvd_prev
          rcases h2r with ⟨r', hr'⟩
          have hdvd' : r' ∣ 2 ^ (k' + 1) * c := by
            rcases hdvd with ⟨q, hq⟩
            have hpow : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow, Nat.mul_assoc, hr', Nat.mul_assoc] at hq
            exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hq⟩
          have hndvd' : ¬ (r' ∣ 2 ^ k' * c) := by
            intro ⟨q, hq⟩
            apply hndvd
            have hpow : 2 ^ (k' + 1 + 1 - 1) = 2 * 2 ^ k' := by
              simp only [Nat.add_sub_cancel]; rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow, Nat.mul_assoc, hq, hr', ← Nat.mul_assoc]
            exact ⟨q, rfl⟩
          have hih := ihk c r' hc hdvd' (by simpa [Nat.add_sub_cancel] using hndvd') (by omega)
          rcases hih with ⟨t, ht⟩
          have hpow2 : 2 ^ (k' + 1 + 1) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hr', ht, hpow2, ← Nat.mul_assoc]
          exact ⟨t, rfl⟩
    exact haux 32 (2 ^ 32 - 1) r hodd_c (hp_fact ▸ hr_dvd) (by simpa [hhalf_fact] using hr_ndvd) (by decide)
  have hr_ge : 2 ^ 32 ≤ r := Nat.le_of_dvd hr_pos h2_32_dvd_r
  -- Prove `r ≤ m - 1` by pigeonhole on `i ↦ 7^i % m`
  have hgcd7 : Nat.gcd 7 m = 1 := gcd_seven_of_dvd_P hm_dvd
  have hcop_pow : ∀ k, Nat.gcd (7 ^ k) m = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact gcd_one_mul_left ihk hgcd7
  have hr_le : r ≤ m - 1 := by
    by_cases hle : r ≤ m - 1
    · exact hle
    · exfalso
      have hm_lt_r : m - 1 < r := by omega
      have hnz : ∀ i : Fin r, 0 < 7 ^ i.val % m := by
        intro i
        cases Nat.eq_zero_or_pos (7 ^ i.val % m) with
        | inr hp => exact hp
        | inl h0 =>
          exfalso
          have hdiv : m ∣ 7 ^ i.val := Nat.dvd_of_mod_eq_zero h0
          have h1 : m ∣ Nat.gcd (7 ^ i.val) m := Nat.dvd_gcd hdiv (Nat.dvd_refl m)
          rw [hcop_pow i.val] at h1
          have : m ≤ 1 := Nat.le_of_dvd (by decide) h1
          omega
      let f : Fin r → Fin (m - 1) := fun i =>
        ⟨7 ^ i.val % m - 1, by
          have hlt := Nat.mod_lt (7 ^ i.val) (by omega : 0 < m)
          have hpos := hnz i
          omega⟩
      obtain ⟨i, j, hij, hfeq⟩ := pigeonhole_fin r (m - 1) f hm_lt_r
      have hveq : 7 ^ i.val % m = 7 ^ j.val % m := by
        have hv := congrArg Fin.val hfeq
        dsimp only [f] at hv
        have hpi := hnz i
        have hpj := hnz j
        omega
      have hpow_le : 7 ^ i.val ≤ 7 ^ j.val := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hij)
      have hsub_dvd : m ∣ 7 ^ j.val - 7 ^ i.val := by
        apply Nat.dvd_of_mod_eq_zero
        have h1 : 7 ^ j.val = m * (7 ^ j.val / m) + 7 ^ j.val % m := (Nat.div_add_mod _ _).symm
        have h2 : 7 ^ i.val = m * (7 ^ i.val / m) + 7 ^ i.val % m := (Nat.div_add_mod _ _).symm
        have hdiv_le : 7 ^ i.val / m ≤ 7 ^ j.val / m := Nat.div_le_div_right hpow_le
        have hdiff : 7 ^ j.val - 7 ^ i.val = m * (7 ^ j.val / m - 7 ^ i.val / m) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        rw [hdiff, Nat.mul_mod_right]
      have hfact : 7 ^ j.val - 7 ^ i.val = 7 ^ i.val * (7 ^ (j.val - i.val) - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
      rw [hfact] at hsub_dvd
      have hcop_i : Nat.gcd m (7 ^ i.val) = 1 := by rw [Nat.gcd_comm]; exact hcop_pow i.val
      have hdvd_diff : m ∣ 7 ^ (j.val - i.val) - 1 := dvd_of_gcd_one_mul_left hcop_i hsub_dvd
      have hmod_ji : 7 ^ (j.val - i.val) % m = 1 := by
        have hge1 : 1 ≤ 7 ^ (j.val - i.val) := Nat.one_le_pow _ _ (by decide)
        rcases hdvd_diff with ⟨q, hq⟩
        have heq : 7 ^ (j.val - i.val) = m * q + 1 := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_gt1]
      exact hr_min (j.val - i.val) (by omega) (by omega) hmod_ji
  -- Contradiction: `2^32 ≤ r ≤ m - 1 < m`, so `m^2 > 2^64 > P ≥ m^2`!
  have hm_gt : 2 ^ 32 < m := by omega
  have hpow64 : 2 ^ 32 * 2 ^ 32 > P := by decide
  have hmsq_gt : 2 ^ 32 * 2 ^ 32 < m * m := Nat.mul_lt_mul_of_lt_of_lt hm_gt hm_gt
  omega

/-- Prime divisibility (Euclid's lemma) for `P`: `P ∣ a * b → P ∣ a ∨ P ∣ b`. -/
theorem P_dvd_mul {a b : Nat} (h : P ∣ a * b) : P ∣ a ∨ P ∣ b := by
  have hg_dvd : Nat.gcd P a ∣ P := Nat.gcd_dvd_left P a
  rcases P_prime_divisors (Nat.gcd P a) hg_dvd with h1 | hp
  · exact Or.inr (dvd_of_gcd_one_mul_left h1 h)
  · exact Or.inl (hp ▸ Nat.gcd_dvd_right P a)

/-- Multiplicative inverse modulo `P` via `egcd`. -/
theorem egcd_inv_mod_P {a : Nat} (ha0 : 0 < a) (hap : a < P) :
    let inv := ((egcd a P).1 % (P : Int)).toNat
    inv < P ∧ (a * inv) % P = 1 := by
  have hg_dvd : Nat.gcd a P ∣ P := Nat.gcd_dvd_right a P
  have hcop : Nat.gcd a P = 1 := by
    rcases P_prime_divisors (Nat.gcd a P) hg_dvd with h1 | hp
    · exact h1
    · exfalso
      have ha_dvd : P ∣ a := hp ▸ Nat.gcd_dvd_left a P
      have : P ≤ a := Nat.le_of_dvd ha0 ha_dvd
      omega
  have hbez := egcd_bezout a P
  rw [hcop] at hbez
  let invI : Int := (egcd a P).1 % (P : Int)
  have hinv_nn : 0 ≤ invI := Int.emod_nonneg _ (by decide : (P : Int) ≠ 0)
  have hinv_lt : invI < (P : Int) := Int.emod_lt_of_pos _ (by decide : (0 : Int) < (P : Int))
  let inv : Nat := invI.toNat
  have hinv_cast : (inv : Int) = invI := Int.toNat_of_nonneg hinv_nn
  refine ⟨by omega, ?_⟩
  have hmodI : ((a : Int) * (inv : Int)) % (P : Int) = 1 := by
    rw [hinv_cast]
    dsimp only [invI]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a : Int) * (egcd a P).1 = 1 - (P : Int) * (egcd a P).2 := by omega
    rw [h1]
    have h2 : (1 - (P : Int) * (egcd a P).2) % (P : Int) =
              (1 + (-(egcd a P).2) * (P : Int)) % (P : Int) := by
      congr 1; rw [Int.neg_mul, Int.mul_comm (egcd a P).2 (P : Int)]; omega
    rw [h2, Int.add_mul_emod_self_right]
    decide
  have hcast : (((a * inv) % P : Nat) : Int) = ((a : Int) * (inv : Int)) % (P : Int) := by
    simp [Int.natCast_emod, Int.natCast_mul]
  have h1 : (((a * inv) % P : Nat) : Int) = (1 : Nat) := by rw [hcast, hmodI]; rfl
  exact Int.ofNat.inj h1

/-! ## 3. Goldilocks Base Field `Fp` -/

/-- Canonical element of the Goldilocks prime field `F_p` (`0 ≤ val < P`). -/
structure Fp where
  val : Nat
  lt : val < P
  deriving DecidableEq, Repr

namespace Fp

@[ext] theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact h

/-- Embed any `Nat` modulo `P`. -/
def ofNat (n : Nat) : Fp := ⟨n % P, Nat.mod_lt n P_pos⟩

/-- Embed any `Int` modulo `P` (Euclidean non-negative residue). -/
def ofInt (z : Int) : Fp :=
  ⟨(z % (P : Int)).toNat, by
    have hnn : 0 ≤ z % (P : Int) := Int.emod_nonneg _ (by decide : (P : Int) ≠ 0)
    have hlt : z % (P : Int) < (P : Int) := Int.emod_lt_of_pos _ (by decide : (0 : Int) < (P : Int))
    omega⟩

def zero : Fp := ⟨0, P_pos⟩
def one : Fp := ⟨1, P_gt_one⟩

def add (a b : Fp) : Fp := ofNat (a.val + b.val)
def mul (a b : Fp) : Fp := ofNat (a.val * b.val)
def neg (a : Fp) : Fp :=
  if h : a.val = 0 then zero else ⟨P - a.val, by have := a.lt; omega⟩
def sub (a b : Fp) : Fp := ofNat (a.val + (P - b.val))

instance : Zero Fp := ⟨zero⟩
instance : One Fp := ⟨one⟩
instance : Add Fp := ⟨add⟩
instance : Mul Fp := ⟨mul⟩
instance : Neg Fp := ⟨neg⟩
instance : Sub Fp := ⟨sub⟩
instance (n : Nat) : OfNat Fp n := ⟨ofNat n⟩

/-- Exponentiation `a^n` in `Fp`. -/
def pow (a : Fp) : Nat → Fp
  | 0 => 1
  | n + 1 => a * pow a n

instance : HPow Fp Nat Fp := ⟨pow⟩

/-- Exact multiplicative inverse via `egcd` (`0⁻¹ = 0`). -/
def inv (a : Fp) : Fp :=
  if a.val = 0 then 0
  else ofInt (egcd a.val P).1

/-- Degree-7 S-box `x ↦ x^7` matching `x^2 * x^3 * ...` addition chain. -/
def sbox7 (x : Fp) : Fp :=
  let x2 := x * x
  let x3 := x2 * x
  let x6 := x3 * x3
  x6 * x

@[simp] theorem zero_val : (0 : Fp).val = 0 := rfl
@[simp] theorem one_val : (1 : Fp).val = 1 := rfl
@[simp] theorem ofNat_val (n : Nat) : (ofNat n).val = n % P := rfl
@[simp] theorem add_val (a b : Fp) : (a + b).val = (a.val + b.val) % P := rfl
@[simp] theorem mul_val (a b : Fp) : (a * b).val = (a.val * b.val) % P := rfl
@[simp] theorem sub_val (a b : Fp) : (a - b).val = (a.val + (P - b.val)) % P := rfl

theorem ofNat_val_eq (a : Fp) : ofNat a.val = a := by
  ext; simp [Nat.mod_eq_of_lt a.lt]

theorem ofNat_eq_of_lt {n : Nat} (hn : n < P) : (ofNat n).val = n :=
  Nat.mod_eq_of_lt hn

theorem one_ne_zero : (1 : Fp) ≠ 0 := by
  intro h; have := congrArg Fp.val h; simp at this

/-! ### Field Ring Laws -/

theorem add_comm (a b : Fp) : a + b = b + a := by
  ext; simp [Nat.add_comm]

theorem add_assoc (a b c : Fp) : (a + b) + c = a + (b + c) := by
  ext; simp [Nat.add_assoc, Nat.mod_add_mod, Nat.add_mod_mod]

theorem zero_add (a : Fp) : 0 + a = a := by
  ext; simp [Nat.mod_eq_of_lt a.lt]

theorem add_zero (a : Fp) : a + 0 = a := by
  ext; simp [Nat.mod_eq_of_lt a.lt]

theorem mul_comm (a b : Fp) : a * b = b * a := by
  ext; simp [Nat.mul_comm]

theorem mul_assoc (a b c : Fp) : (a * b) * c = a * (b * c) := by
  ext; simp [Nat.mul_assoc, Nat.mod_mul_mod, Nat.mul_mod_mod]

theorem one_mul (a : Fp) : 1 * a = a := by
  ext; simp [Nat.mod_eq_of_lt a.lt]

theorem mul_one (a : Fp) : a * 1 = a := by
  ext; simp [Nat.mod_eq_of_lt a.lt]

theorem zero_mul (a : Fp) : 0 * a = 0 := by
  ext; simp

theorem mul_zero (a : Fp) : a * 0 = 0 := by
  ext; simp

theorem left_distrib (a b c : Fp) : a * (b + c) = a * b + a * c := by
  ext; simp only [mul_val, add_val]
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem right_distrib (a b c : Fp) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_self (a : Fp) : a - a = 0 := by
  ext; simp only [sub_val, zero_val]
  have hlt := a.lt
  have h : a.val + (P - a.val) = P := by omega
  rw [h, Nat.mod_self]

theorem sub_zero (a : Fp) : a - 0 = a := by
  ext; simp only [sub_val, zero_val, Nat.sub_zero]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.lt]

theorem add_sub_cancel (a b : Fp) : (a + b) - b = a := by
  ext; simp only [sub_val, add_val]
  have hlt := b.lt
  rw [Nat.mod_add_mod]
  have h : a.val + b.val + (P - b.val) = a.val + P := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt a.lt]

theorem sub_add_cancel (a b : Fp) : (a - b) + b = a := by
  ext; simp only [sub_val, add_val]
  have hlt := b.lt
  rw [Nat.mod_add_mod]
  have h : a.val + (P - b.val) + b.val = a.val + P := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt a.lt]

theorem sub_eq_zero {a b : Fp} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h2 : (a - b) + b = 0 + b := congrArg (· + b) h
    rw [sub_add_cancel, zero_add] at h2
    exact h2
  · intro h; subst h; exact sub_self a

theorem add_neg_cancel (a : Fp) : a + (-a) = 0 := by
  ext; simp only [add_val, zero_val, Neg.neg, neg]
  split
  · next h => simp [h, zero]
  · next h =>
    have hlt := a.lt
    have hsum : a.val + (P - a.val) = P := by omega
    rw [hsum, Nat.mod_self]

theorem sub_eq_add_neg (a b : Fp) : a - b = a + (-b) := by
  ext; simp only [sub_val, add_val, Neg.neg, neg]
  split
  · next h => simp [h, zero]
  · rfl

theorem mul_sub (a b c : Fp) : a * (b - c) = a * b - a * c := by
  have h1 : a * (b - c) + a * c = a * b := by
    rw [← left_distrib, sub_add_cancel]
  have h2 : (a * (b - c) + a * c) - a * c = a * b - a * c := congrArg (· - a * c) h1
  rw [add_sub_cancel] at h2
  exact h2

theorem sub_mul (a b c : Fp) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem sub_add_eq_add_sub (a b c : Fp) : (a - b) + c = (a + c) - b := by
  have h : (a - b) + c + b = a + c := by
    rw [add_assoc, add_comm c b, ← add_assoc, sub_add_cancel]
  have h2 : ((a - b) + c + b) - b = (a + c) - b := congrArg (· - b) h
  rw [add_sub_cancel] at h2
  exact h2

theorem sub_sub (a b c : Fp) : (a - b) - c = a - (b + c) := by
  have h : (a - b) - c + (b + c) = a := by
    calc (a - b) - c + (b + c)
        = (a - b) - c + (c + b) := by rw [add_comm b c]
      _ = ((a - b) - c + c) + b := by rw [← add_assoc]
      _ = (a - b) + b := by rw [sub_add_cancel]
      _ = a := sub_add_cancel a b
  have h2 : ((a - b) - c + (b + c)) - (b + c) = a - (b + c) := congrArg (· - (b + c)) h
  rw [add_sub_cancel] at h2
  exact h2

theorem neg_neg (a : Fp) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by
    rw [add_comm (-(-a)) (-a), add_neg_cancel, add_neg_cancel]
  have h2 : (-(-a) + (-a)) + a = (a + (-a)) + a := congrArg (· + a) h
  rw [add_assoc, add_assoc, add_comm (-a) a, add_neg_cancel, add_zero, add_zero] at h2
  exact h2

theorem mul_neg (a b : Fp) : a * (-b) = -(a * b) := by
  have h : a * (-b) + a * b = 0 := by
    rw [← left_distrib, add_comm (-b) b, add_neg_cancel, mul_zero]
  have h2 : (a * (-b) + a * b) + -(a * b) = 0 + -(a * b) := congrArg (· + -(a * b)) h
  rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
  exact h2

theorem neg_mul (a b : Fp) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  ext; simp [Nat.add_mod]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  ext; simp [Nat.mul_mod]

/-- Integral domain property of `Fp`: `a * b = 0 ↔ a = 0 ∨ b = 0`. -/
theorem mul_eq_zero {a b : Fp} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    have hv : (a.val * b.val) % P = 0 := congrArg Fp.val h
    have hdvd : P ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hv
    rcases P_dvd_mul hdvd with ha | hb
    · left; ext
      have := Nat.mod_eq_zero_of_dvd ha
      rw [Nat.mod_eq_of_lt a.lt] at this; exact this
    · right; ext
      have := Nat.mod_eq_zero_of_dvd hb
      rw [Nat.mod_eq_of_lt b.lt] at this; exact this
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul _
    · exact mul_zero _

/-- Exact multiplicative inverse identity: `a ≠ 0 → a * a.inv = 1`. -/
theorem mul_inv_cancel {a : Fp} (ha : a ≠ 0) : a * a.inv = 1 := by
  have ha_pos : 0 < a.val := by
    cases Nat.eq_zero_or_pos a.val with
    | inl h0 => exact absurd (ext h0) ha
    | inr hp => exact hp
  have hne : a.val ≠ 0 := by omega
  have hinv := egcd_inv_mod_P ha_pos a.lt
  ext
  simp only [mul_val, inv, hne, ite_false, ofInt, one_val]
  exact hinv.2

theorem inv_mul_cancel {a : Fp} (ha : a ≠ 0) : a.inv * a = 1 := by
  rw [mul_comm]; exact mul_inv_cancel ha

/-! ### Algebraic Root & S-box Lemmas -/

/-- `x * (x - 1) = 0 ↔ x = 0 ∨ x = 1` in `Fp`. -/
theorem bool_constraint_iff (x : Fp) : x * (x - 1) = 0 ↔ x = 0 ∨ x = 1 := by
  rw [mul_eq_zero, sub_eq_zero]

/-- `d * (d - 1) * (d - 2) * (d - 3) = 0 ↔ d ∈ {0, 1, 2, 3}` in `Fp`. -/
theorem shr2_rem_constraint_iff (d : Fp) :
    ((d * (d - 1)) * (d - 2)) * (d - 3) = 0 ↔ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

/-- S-box algebraic equivalence: `sbox7 x = x^7` and `(x^3)^2 * x = sbox7 x`. -/
theorem sbox7_eq_pow7 (x : Fp) : sbox7 x = x ^ 7 := by
  simp only [sbox7, HPow.hPow, pow, mul_one]
  repeat rw [mul_assoc]

theorem cube_sq_mul_eq_sbox7 (x : Fp) :
    let t3 := (x * x) * x
    (t3 * t3) * x = sbox7 x := rfl

/-! ### Multilinear Equality Tensor & Bit Decomposition -/

/-- One step of forward-order equality-tensor expansion matching `expandEqBitsEF3` / `expandEqBitsJS`. -/
def expandEqStep (r : Fp) (xs : List Fp) : List Fp :=
  let om := (1 : Fp) - r
  (xs.map (fun v => v * om)) ++ (xs.map (fun v => v * r))

/-- Forward-order multilinear equality tensor `expandEqBits [b_0, ..., b_{m-1}]` (`2^m` entries, LSB-first). -/
def expandEqBits (bits : List Fp) : List Fp :=
  bits.foldl (fun acc rb => expandEqStep rb acc) [1]

/-- Little-endian binary value of a list of booleans. -/
def boolsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * boolsToNat bs

theorem boolsToNat_lt : ∀ (bs : List Bool), boolsToNat bs < 2 ^ bs.length
  | [] => by simp [boolsToNat]
  | b :: bs => by
    have ih := boolsToNat_lt bs
    simp only [boolsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Convert `Bool` to `Fp` (`false ↦ 0`, `true ↦ 1`). -/
def ofBool (b : Bool) : Fp := if b then 1 else 0

theorem ofBool_bool (b : Bool) : ofBool b * (ofBool b - 1) = 0 := by
  cases b <;> simp [ofBool, sub_self, zero_mul, mul_zero]

theorem eq_ofBool_of_bool_chk {x : Fp} (h : x * (x - 1) = 0) :
    ∃ b : Bool, x = ofBool b := by
  rcases (bool_constraint_iff x).mp h with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- Extract `m` LSB-first bits of `n : Nat`. -/
def natToBools (m n : Nat) : List Bool :=
  (List.range m).map (fun i => (n / 2 ^ i) % 2 == 1)

theorem natToBools_length (m n : Nat) : (natToBools m n).length = m := by
  simp [natToBools]

theorem boolsToNat_natToBools : ∀ m n, n < 2 ^ m → boolsToNat (natToBools m n) = n := by
  intro m
  induction m with
  | zero => intro n hn; simp [natToBools, boolsToNat]; omega
  | succ m ih =>
    intro n hn
    have hdiv : n / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hn; omega
    have hmap : natToBools (m + 1) n = ((n % 2 == 1) :: natToBools m (n / 2)) := by
      unfold natToBools
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.pow_zero, Nat.div_one, Function.comp_def, Nat.pow_succ, Nat.mul_comm (2 ^ _) 2,
                 ← Nat.div_div_eq_div_mul]
    rw [hmap, boolsToNat, ih (n / 2) hdiv]
    by_cases hodd : n % 2 = 1
    · simp [hodd]; omega
    · have hev : n % 2 = 0 := by omega
      simp [hev]; omega

private theorem expandEqStep_length (r : Fp) (xs : List Fp) :
    (expandEqStep r xs).length = 2 * xs.length := by
  simp [expandEqStep, Nat.two_mul]

private theorem expandEqBits_foldl_length :
    ∀ (bits : List Fp) (acc : List Fp),
      (bits.foldl (fun a rb => expandEqStep rb a) acc).length = acc.length * 2 ^ bits.length
  | [], acc => by simp
  | b :: bs, acc => by
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    rw [expandEqBits_foldl_length bs (expandEqStep b acc), expandEqStep_length]
    rw [Nat.mul_comm (2 ^ bs.length) 2, ← Nat.mul_assoc, Nat.mul_comm acc.length 2]

theorem expandEqBits_length (bits : List Fp) : (expandEqBits bits).length = 2 ^ bits.length := by
  simpa [expandEqBits] using expandEqBits_foldl_length bits [1]

private theorem expandEqBits_foldl_getD :
    ∀ (bs : List Bool) (acc : List Fp) (L : Nat) (_hL : acc.length = L) (k : Nat) (_hk : k < L * 2 ^ bs.length),
      ((bs.map ofBool).foldl (fun a rb => expandEqStep rb a) acc).getD k 0 =
        if k / L = boolsToNat bs then acc.getD (k % L) 0 else 0 := by
  intro bs
  induction bs with
  | nil =>
    intro acc L hL k hk
    simp only [List.map_nil, List.foldl_nil, boolsToNat, List.length_nil, Nat.pow_zero, Nat.mul_one] at hk ⊢
    rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    simp
  | cons b bs ih =>
    intro acc L hL k hk
    simp only [List.map_cons, List.foldl_cons, List.length_cons, Nat.pow_succ] at hk ⊢
    have hL2 : (expandEqStep (ofBool b) acc).length = 2 * L := by
      rw [expandEqStep_length, hL]
    have hk' : k < (2 * L) * 2 ^ bs.length := by
      rw [Nat.mul_comm (2 ^ bs.length) 2, ← Nat.mul_assoc, Nat.mul_comm L 2] at hk
      exact hk
    rw [ih (expandEqStep (ofBool b) acc) (2 * L) hL2 k hk']
    have hposL : 0 < L := by
      cases Nat.eq_zero_or_pos L with
      | inr hp => exact hp
      | inl h0 => rw [h0, Nat.zero_mul] at hk; omega
    have hdiv2 : k / (2 * L) = (k / L) / 2 := by
      rw [Nat.mul_comm 2 L, Nat.div_div_eq_div_mul]
    have hmod2 : k % (2 * L) = k % L + L * ((k / L) % 2) := by
      have h1 := Nat.div_add_mod k L
      have h2 := Nat.div_add_mod (k / L) 2
      have h3 := Nat.div_add_mod k (2 * L)
      rw [hdiv2] at h3
      have hlt1 : k % L < L := Nat.mod_lt k hposL
      have hlt2 : (k / L) % 2 < 2 := Nat.mod_lt _ (by decide)
      have h4 : k % L + L * ((k / L) % 2) < 2 * L := by
        cases hq : (k / L) % 2 with
        | zero => omega
        | succ n =>
          have hn : n = 0 := by omega
          subst hn; omega
      have h5 : k = (2 * L) * ((k / L) / 2) + (k % L + L * ((k / L) % 2)) := by
        have hL2q : L * (k / L) = (2 * L) * ((k / L) / 2) + L * ((k / L) % 2) := by
          calc L * (k / L) = L * (2 * ((k / L) / 2) + (k / L) % 2) := congrArg (L * ·) h2.symm
            _ = L * (2 * ((k / L) / 2)) + L * ((k / L) % 2) := Nat.mul_add ..
            _ = (2 * L) * ((k / L) / 2) + L * ((k / L) % 2) := by
                rw [← Nat.mul_assoc, Nat.mul_comm L 2]
        omega
      omega
    have hgetStep : ∀ idx, idx < 2 * L →
        (expandEqStep (ofBool b) acc).getD idx 0 =
          if idx < L then acc.getD idx 0 * (1 - ofBool b)
          else acc.getD (idx - L) 0 * ofBool b := by
      intro idx hidx
      unfold expandEqStep
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
      have hlen1 : (acc.map (fun v => v * (1 - ofBool b))).length = L := by simp [hL]
      rw [hlen1]
      split
      · next hlt =>
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega : idx < acc.length)]
        simp [Option.map]
      · next hge =>
        have hlt2 : idx - L < acc.length := by omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt2]
        simp [Option.map]
    have hidx_lt : k % (2 * L) < 2 * L := Nat.mod_lt k (by omega)
    rw [hgetStep (k % (2 * L)) hidx_lt, hdiv2, hmod2]
    have hmodL_lt : k % L < L := Nat.mod_lt k hposL
    simp only [boolsToNat]
    cases b with
    | false =>
      simp only [ofBool, Bool.false_eq_true, ite_false, Nat.zero_add, sub_zero, mul_one, mul_zero]
      by_cases hpar : (k / L) % 2 = 0
      · simp only [hpar, Nat.mul_zero, Nat.add_zero, hmodL_lt, ite_true]
        by_cases heq : k / L / 2 = boolsToNat bs
        · have hkL : k / L = 2 * boolsToNat bs := by omega
          rw [ite_eq_left heq, ite_eq_left hkL]
        · have hkL : k / L ≠ 2 * boolsToNat bs := by omega
          rw [ite_eq_right heq, ite_eq_right hkL]
      · have hpar1 : (k / L) % 2 = 1 := by omega
        have hnlt : ¬ (k % L + L * 1 < L) := by omega
        have hkL : k / L ≠ 2 * boolsToNat bs := by omega
        rw [hpar1, ite_eq_right hnlt, ite_eq_right hkL]
        split <;> rfl
    | true =>
      simp only [ofBool, ite_true, sub_self, mul_one, mul_zero]
      by_cases hpar : (k / L) % 2 = 1
      · have hnlt : ¬ (k % L + L * 1 < L) := by omega
        have hsub : k % L + L * 1 - L = k % L := by omega
        rw [hpar, ite_eq_right hnlt, hsub]
        by_cases heq : k / L / 2 = boolsToNat bs
        · have hkL : k / L = 1 + 2 * boolsToNat bs := by omega
          rw [ite_eq_left heq, ite_eq_left hkL]
        · have hkL : k / L ≠ 1 + 2 * boolsToNat bs := by omega
          rw [ite_eq_right heq, ite_eq_right hkL]
      · have hpar0 : (k / L) % 2 = 0 := by omega
        have hkL : k / L ≠ 1 + 2 * boolsToNat bs := by omega
        rw [hpar0, Nat.mul_zero, Nat.add_zero, ite_eq_left hmodL_lt, ite_eq_right hkL]
        split <;> rfl

/-- Exact one-hot evaluation of `expandEqBits` on Boolean vectors:
    for `k < 2^bs.length`, `(expandEqBits (bs.map ofBool)).getD k 0 = if k = boolsToNat bs then 1 else 0`. -/
theorem expandEqBits_ofBool_getD (bs : List Bool) (k : Nat) (hk : k < 2 ^ bs.length) :
    (expandEqBits (bs.map ofBool)).getD k 0 = if k = boolsToNat bs then 1 else 0 := by
  have h := expandEqBits_foldl_getD bs [1] 1 rfl k (by simpa using hk)
  simp only [Nat.div_one, Nat.mod_one, List.getD_cons_zero] at h
  exact h

/-- Dot product of two `Fp` lists. -/
def dot : List Fp → List Fp → Fp
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

/-- Sum of `f k` over `k ∈ [0, n)` via `foldl` (exact match with `List.range n |>.foldl`). -/
def sumRange (n : Nat) (f : Nat → Fp) : Fp :=
  (List.range n).foldl (fun acc k => acc + f k) 0

private theorem foldl_add_shift (init : Fp) (l : List Nat) (f : Nat → Fp) :
    l.foldl (fun acc k => acc + f k) init = init + l.foldl (fun acc k => acc + f k) 0 := by
  induction l generalizing init with
  | nil => simp [add_zero]
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x), add_assoc]

theorem sumRange_succ (n : Nat) (f : Nat → Fp) :
    sumRange (n + 1) f = sumRange n f + f n := by
  simp [sumRange, List.range_succ]

theorem sumRange_zero_all {n : Nat} {f : Nat → Fp} (h : ∀ k < n, f k = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n), add_zero]

/-- Selecting a single term `j < n` from a one-hot `sumRange`. -/
theorem sumRange_indicator (n j : Nat) (hj : j < n) (g : Nat → Fp) :
    sumRange n (fun k => (if k = j then (1 : Fp) else 0) * g k) = g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    by_cases hjn : j = n
    · subst hjn
      have hzero : sumRange j (fun k => (if k = j then (1 : Fp) else 0) * g k) = 0 :=
        sumRange_zero_all fun k hk => by
          have : k ≠ j := by omega
          simp [this, zero_mul]
      rw [hzero, zero_add, ite_eq_left rfl, one_mul]
    · have hj' : j < n := by omega
      have hne : n ≠ j := fun h => hjn h.symm
      rw [ih hj', ite_eq_right hne, zero_mul, add_zero]

theorem sumRange_congr {n : Nat} {f g : Nat → Fp} (h : ∀ k < n, f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun k hk => h k (by omega)), h n (Nat.lt_succ_self n)]

/-- `dot` equals `sumRange` of pairwise products. -/
theorem dot_eq_sumRange :
    ∀ (xs ys : List Fp), xs.length = ys.length →
      dot xs ys = sumRange xs.length (fun k => xs.getD k 0 * ys.getD k 0) := by
  intro xs
  induction xs with
  | nil => intro ys hlen; cases ys <;> simp [dot, sumRange] at hlen ⊢
  | cons x xs ih =>
    intro ys hlen
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [dot, List.length_cons]
      rw [ih ys hlen]
      unfold sumRange
      rw [List.range_succ_eq_map, List.foldl_cons, zero_add]
      rw [foldl_add_shift ((x :: xs).getD 0 0 * (y :: ys).getD 0 0)]
      simp only [List.getD_cons_zero]
      congr 1
      have hmap : ∀ (l : List Nat) (init : Fp),
          (l.map Nat.succ).foldl (fun acc k => acc + (x :: xs).getD k 0 * (y :: ys).getD k 0) init =
          l.foldl (fun acc k => acc + xs.getD k 0 * ys.getD k 0) init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons k ks ihk =>
          intro init
          simp only [List.map_cons, List.foldl_cons, List.getD_cons_succ]
          exact ihk _
      exact (hmap (List.range xs.length) 0).symm

/-- Selecting from a table `vals` of length `2^bs.length` via `expandEqBits (bs.map ofBool)`. -/
theorem dot_expandEqBits_ofBool (bs : List Bool) (vals : List Fp) (hlen : vals.length = 2 ^ bs.length) :
    dot (expandEqBits (bs.map ofBool)) vals = vals.getD (boolsToNat bs) 0 := by
  have hl : (expandEqBits (bs.map ofBool)).length = vals.length := by
    rw [expandEqBits_length, List.length_map, hlen]
  rw [dot_eq_sumRange _ _ hl, expandEqBits_length, List.length_map]
  have hcongr : sumRange (2 ^ bs.length)
      (fun k => (expandEqBits (bs.map ofBool)).getD k 0 * vals.getD k 0) =
      sumRange (2 ^ bs.length)
      (fun k => (if k = boolsToNat bs then (1 : Fp) else 0) * vals.getD k 0) :=
    sumRange_congr fun k hk => by rw [expandEqBits_ofBool_getD bs k hk]
  rw [hcongr]
  exact sumRange_indicator (2 ^ bs.length) (boolsToNat bs) (boolsToNat_lt bs) (fun k => vals.getD k 0)

/-- Horner polynomial evaluation matching `ef3Horner` / `EF3.horner`. -/
def horner (alpha : Fp) (cs : List Fp) : Fp :=
  cs.foldl (fun acc c => acc * alpha + c) 0

theorem horner_all_zero (alpha : Fp) (cs : List Fp) (h : ∀ c ∈ cs, c = 0) :
    horner alpha cs = 0 := by
  unfold horner
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have hc : c = 0 := h c (List.mem_cons_self ..)
    rw [hc, zero_mul, add_zero]
    exact ih (fun x hx => h x (List.mem_cons_of_mem c hx))

/-- Little-endian `Nat` decoding of a byte list (matches `CashVM.decodeNatLE`). -/
def decodeNatLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeNatLE bs

/-- Read `u16le` at byte offset `off`. -/
def readU16LE (bs : ByteArray) (off : Nat) : Nat :=
  decodeNatLE (bs.extract off (off + 2)).data.toList

/-- Read `u64le` at byte offset `off`. -/
def readU64LE (bs : ByteArray) (off : Nat) : Nat :=
  decodeNatLE (bs.extract off (off + 8)).data.toList

end Fp

end Air
