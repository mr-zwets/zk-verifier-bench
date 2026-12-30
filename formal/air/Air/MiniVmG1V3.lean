import Air.MiniVmG1

/-!
# Air.MiniVmG1V3

`AIR ⇒ G1` and `G1 ⇒ AIR` for the 84 constraints of `minivm-v3`.

`minivm-v2` fixes `src - 4 * res` to `{0, 1, 2, 3}` modulo `P` only (`shr2_wraparound_counterexample`).
`minivm-v3` adds 22 digit columns and one link constraint. This file states the v3 constraints over the
base field, by hand from `EVAL_AIR` and the digit loop of the verifier, and proves:

- `shr2_v3_exact`: the `SHR2` constraints imply `res = floor(src / 4)`, for every `src`.
- `v3_air_implies_g1_run`: a trace that satisfies all 84 constraints on the 64 active rows is a `G1Run`
  (exact floor division), for every valid program. There is no hypothesis on the trace or on `SHR2`.
- `g1_run_satisfies_v3_air`: every `G1Run` has such a trace.

Scope: this file states and proves the algebraic `AIR ⇔ G1` equivalence on the 84 constraints below.
The end-to-end bridge connecting these exact 84 constraints to the deployed `minivm-v3` bytecode
(`R.hex` `70 B` + `blob1.hex` `8,967 B`: `mv3FnBody_83` `EVAL_AIR`, `mv3DigitLoop_bytes`, and
`mv3ProgCtlCheck_bytes`) is proved in `formal/gate/MiniVmV3AirBridge.lean`
(`minivmV3_deployed_evalAir_digitLoop_ef3_eq_airV3` and `minivmV3_deployed_bytecode_implies_g1_run`)
and audited in `formal/gate/CheckMiniVmV3.lean` (`miniVmV3_e2e_air_bridge`).
-/

namespace Air.MiniVmG1V3

open Air Air.Fp Air.MiniVmG1

/-! ## 1. Polynomial identities in `Fp`

`Fp` as a `Lean.Grind.CommRing`, only to use the normaliser of that library (`Expr.toPoly`, checked by
kernel evaluation). The `grind` tactic itself is not used. -/

instance : Lean.Grind.CommRing Fp where
  natCast := ⟨Fp.ofNat⟩
  intCast := ⟨fun z => match z with
    | .ofNat n => Fp.ofNat n
    | .negSucc n => -(Fp.ofNat (n + 1))⟩
  nsmul := ⟨fun n a => Fp.ofNat n * a⟩
  zsmul := ⟨fun z a => (match z with
    | .ofNat n => Fp.ofNat n
    | .negSucc n => -(Fp.ofNat (n + 1))) * a⟩
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  neg_add_cancel := fun a => by rw [add_comm]; exact add_neg_cancel a
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  left_distrib := left_distrib
  zero_mul := zero_mul
  sub_eq_add_neg := sub_eq_add_neg
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => mul_comm _ _
  ofNat_succ := fun a => Fp.ofNat_add a 1
  ofNat_eq_natCast := fun _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => by
    cases i with
    | ofNat n =>
      cases n with
      | zero => show Fp.ofNat 0 = -(Fp.ofNat 0); decide
      | succ n => rfl
    | negSucc n => show Fp.ofNat (n + 1) = - -(Fp.ofNat (n + 1)); rw [neg_neg]
  neg_zsmul := fun i a => by
    have hneg_mul : ∀ x y : Fp, (-x) * y = -(x * y) := fun x y => by
      have h : (-x) * y + x * y = 0 := by rw [← right_distrib, add_comm (-x), add_neg_cancel, zero_mul]
      have h2 := congrArg (· + -(x * y)) h
      rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h2
      exact h2
    cases i with
    | ofNat n =>
      cases n with
      | zero =>
        show Fp.ofNat 0 * a = -(Fp.ofNat 0 * a)
        rw [show Fp.ofNat 0 = 0 from rfl, zero_mul]; decide
      | succ n =>
        show -(Fp.ofNat (n + 1)) * a = -(Fp.ofNat (n + 1) * a)
        exact hneg_mul _ _
    | negSucc n =>
      show Fp.ofNat (n + 1) * a = -(-(Fp.ofNat (n + 1)) * a)
      rw [hneg_mul, neg_neg]

section Identities
open Lean.Grind.CommRing

private abbrev X : Expr := .var 0
private abbrev Y : Expr := .var 1
private abbrev Z : Expr := .var 2
private abbrev N (n : Int) : Expr := .num n

private theorem ident (ctx : Context Fp) (a b : Expr) (h : a.toPoly_k.beq' b.toPoly_k = true) :
    a.denote ctx = b.denote ctx := Expr.eq_of_toPoly_eq ctx a b h

private theorem digit_factor (x : Fp) :
    x * ((x * (x * x - 7)) * (x * (x * x - 7)) - 36) =
      x * (((x - 3) * ((x + 1) * (x + 2))) * ((x + 3) * ((x - 1) * (x - 2)))) :=
  ident (.leaf x)
    (.mul X (.sub (.mul (.mul X (.sub (.mul X X) (N 7))) (.mul X (.sub (.mul X X) (N 7)))) (N 36)))
    (.mul X (.mul (.mul (.sub X (N 3)) (.mul (.add X (N 1)) (.add X (N 2))))
      (.mul (.add X (N 3)) (.mul (.sub X (N 1)) (.sub X (N 2)))))) (by decide)

private theorem cube_factor (u : Fp) : u * (u * u - 1) = u * ((u - 1) * (u + 1)) :=
  ident (.leaf u) (.mul X (.sub (.mul X X) (N 1))) (.mul X (.mul (.sub X (N 1)) (.add X (N 1)))) (by decide)

private theorem horner_step (a x h : Fp) :
    (a * 7 + x) + (7 * h + 3) = (a + h) * 7 + (x + 3) :=
  ident (.branch 1 (.leaf a) (.branch 2 (.leaf x) (.leaf h)))
    (.add (.add (.mul X (N 7)) Y) (.add (.mul (N 7) Z) (N 3)))
    (.add (.mul (.add X Z) (N 7)) (.add Y (N 3))) (by decide)

private theorem aux_of_zero (a : Fp) : 6 * a + (0 - 2) * ((0 - 2) * (0 - 2) - 1) = 6 * (a - 1) :=
  ident (.leaf a)
    (.add (.mul (N 6) X) (.mul (.sub (N 0) (N 2)) (.sub (.mul (.sub (N 0) (N 2)) (.sub (N 0) (N 2))) (N 1))))
    (.mul (N 6) (.sub X (N 1))) (by decide)

private theorem shift_add (x c : Fp) (k : Fp) : x + (c + k) = (x + c) + k := (Fp.add_assoc x c k).symm

private theorem shift_sub (x c k : Fp) : x + k = (x - c) + (c + k) :=
  ident (.branch 1 (.leaf x) (.branch 2 (.leaf c) (.leaf k)))
    (.add X Z) (.add (.sub X Y) (.add Y Z)) (by decide)

end Identities

/-! ## 2. The v3 constraints -/

/-- `Q = (P - 1) / 4`. -/
def shrQ : Nat := 4611686017353646080

/-- Weight of the `is_zero` bit in the quotient: `Q - 7^22`. -/
def shrWB : Nat := 701864968770658031

theorem shrQ_eq : 4 * shrQ + 1 = P := by decide
theorem shrWB_eq : shrWB + 7 ^ 22 = shrQ := by decide

/-- Digit check `x * (y^2 - 36)` with `y = x * (x^2 - 7)`. -/
def digitChk (x : Fp) : Fp := x * ((x * (x * x - 7)) * (x * (x * x - 7)) - 36)

/-- Horner value `x_0 + 7 * (x_1 + 7 * (...))`. -/
def digitHorner (xs : List Fp) : Fp := xs.foldr (fun x acc => acc * 7 + x) 0

/-- The quotient value `sum 7^i * (x_i + 3) + is_zero * (aux + shrWB)`. -/
def shrQuot (dig : Fin 22 → Fp) (aux isZero : Fp) : Fp :=
  digitHorner ((List.finRange 22).map dig) + Fp.ofNat ((7 ^ 22 - 1) / 2) +
    isZero * (aux + Fp.ofNat shrWB)

/-- Group C of v3 (11 constraints). -/
def miniVmV3GrpC (col : Fin 32 → Fp) (dig : Fin 22 → Fp) : List Fp :=
  let colL : List Fp := (List.finRange 32).map col
  let isOp   := expandEqBits ((colL.drop 16).take 4)
  let halted := col ⟨10, by decide⟩
  let imm    := col ⟨26, by decide⟩
  let valDst := col ⟨27, by decide⟩
  let valSrc := col ⟨28, by decide⟩
  let res    := col ⟨29, by decide⟩
  let aux    := col ⟨30, by decide⟩
  let isZero := col ⟨31, by decide⟩
  let tMix := valDst + valSrc + imm
  let isKeep := isOp.getD 0 0 + isOp.getD 8 0 + isOp.getD 10 0
  let aluRes :=
    isKeep * (res - valDst) +
    isOp.getD 1 0 * ((res - valDst) - valSrc) +
    isOp.getD 2 0 * ((res - valDst) + valSrc) +
    isOp.getD 3 0 * (res - valDst * valSrc) +
    isOp.getD 4 0 * ((res - valDst) - imm) +
    isOp.getD 5 0 * (res - valSrc) +
    isOp.getD 6 0 * (res - imm) +
    isOp.getD 7 0 * (res - isZero) +
    isOp.getD 12 0 * ((res - (aux * aux) * tMix) - valDst)
  let isZop := isOp.getD 7 0 + isOp.getD 8 0
  let dShr  := valSrc - res * Fp.ofNat 4
  let uShr  := dShr - 2
  let t3    := (tMix * tMix) * tMix
  let usesAux := isZop + isOp.getD 11 0 + isOp.getD 12 0
  [ halted * (1 - isOp.getD 0 0),
    aluRes,
    (isZop * valSrc) * isZero,
    isZop * (valSrc * aux - (1 - isZero)),
    isOp.getD 10 0 * valSrc,
    isOp.getD 11 0 * (6 * aux + uShr * (uShr * uShr - 1)),
    (isOp.getD 11 0 * aux) * dShr,
    isOp.getD 12 0 * (aux - t3),
    (1 - usesAux) * aux,
    (1 - (isZop + isOp.getD 11 0)) * isZero,
    isOp.getD 11 0 * (res - shrQuot dig aux isZero) ]

/-- Group F (22 constraints): the digit checks, computed by input 0. -/
def miniVmV3GrpF (dig : Fin 22 → Fp) : List Fp := (List.finRange 22).map (fun i => digitChk (dig i))

/-- The v3 constraints on active row `t`: groups A, B, D, E of v2 and the groups C and F above. -/
def minivmV3AirConstraints (t : Fin 64) (col : Fin 32 → Fp) (dig : Fin 22 → Fp) (next : Fin 11 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp)
    (stateIn stateOut : Fin 4 → Fp) : List Fp :=
  miniVmGrpA col ++
  miniVmGrpB col progCtl progImm ++
  miniVmV3GrpC col dig ++
  miniVmGrpD t col next ++
  miniVmGrpE t col stateIn stateOut ++
  miniVmV3GrpF dig

theorem minivmV3AirConstraints_length (t : Fin 64) (col : Fin 32 → Fp) (dig : Fin 22 → Fp)
    (next : Fin 11 → Fp) (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp) (stateIn stateOut : Fin 4 → Fp) :
    (minivmV3AirConstraints t col dig next progCtl progImm stateIn stateOut).length = 84 := by
  simp [minivmV3AirConstraints, miniVmGrpA, miniVmGrpB, miniVmV3GrpC, miniVmGrpD, miniVmGrpE, miniVmV3GrpF]

/-- All 84 constraints vanish on all 64 active rows. -/
def MiniVmV3AirSatisfied (tr : Fin 64 → Fin 32 → Fp) (dig : Fin 64 → Fin 22 → Fp)
    (progCtl : Fin 32 → Nat) (progImm : Fin 32 → Fp) (stateIn stateOut : Fin 4 → Fp) : Prop :=
  ∀ t : Fin 64, ∀ c ∈ minivmV3AirConstraints t (tr t) (dig t) (nextRow tr t) progCtl progImm stateIn stateOut,
    c = 0

/-! ## 3. Digits -/

theorem digit_range {x : Fp} (h : digitChk x = 0) : ∃ n, n ≤ 6 ∧ x + 3 = Fp.ofNat n := by
  unfold digitChk at h
  rw [digit_factor] at h
  simp only [mul_eq_zero] at h
  rcases h with h | (h | h | h) | (h | h | h)
  · exact ⟨3, by decide, by rw [h]; decide⟩
  · exact ⟨6, by decide, by rw [shift_sub x 3 3, h]; decide⟩
  · exact ⟨2, by decide, by rw [show (3 : Fp) = 1 + 2 by decide, shift_add, h]; decide⟩
  · exact ⟨1, by decide, by rw [show (3 : Fp) = 2 + 1 by decide, shift_add, h]; decide⟩
  · exact ⟨0, by decide, by rw [h]; decide⟩
  · exact ⟨4, by decide, by rw [shift_sub x 1 3, h]; decide⟩
  · exact ⟨5, by decide, by rw [shift_sub x 2 3, h]; decide⟩

/-- `(7^k - 1) / 2 = 3 * (1 + 7 + ... + 7^(k-1))`. -/
def half7 : Nat → Nat
  | 0 => 0
  | k + 1 => 7 * half7 k + 3

theorem half7_22 : half7 22 = (7 ^ 22 - 1) / 2 := by decide

theorem digitHorner_range : ∀ xs : List Fp, (∀ x ∈ xs, digitChk x = 0) →
    ∃ n, n < 7 ^ xs.length ∧ digitHorner xs + Fp.ofNat (half7 xs.length) = Fp.ofNat n
  | [], _ => ⟨0, by decide, by decide⟩
  | x :: xs, h => by
    obtain ⟨n, hn, hs⟩ := digitHorner_range xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨m, hm, hx⟩ := digit_range (h x (List.mem_cons_self ..))
    refine ⟨n * 7 + m, ?_, ?_⟩
    · simp only [List.length_cons, Nat.pow_succ]; omega
    · simp only [List.length_cons, half7, ofNat_add, ofNat_mul]
      rw [← hs, ← hx]
      exact horner_step (digitHorner xs) x (Fp.ofNat (half7 xs.length))

/-- Base-7 digits of `n`, shifted by `-3`. -/
def digitsOf : Nat → Nat → List Fp
  | 0, _ => []
  | k + 1, n => (Fp.ofNat (n % 7) - 3) :: digitsOf k (n / 7)

theorem digitsOf_length : ∀ k n, (digitsOf k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [digitsOf, digitsOf_length k]

theorem digitsOf_chk : ∀ k n, ∀ x ∈ digitsOf k n, digitChk x = 0
  | 0, _, x, hx => by simp [digitsOf] at hx
  | k + 1, n, x, hx => by
    simp only [digitsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have h7 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
      rcases h7 with h | h | h | h | h | h | h <;> rw [h] <;> decide
    · exact digitsOf_chk k (n / 7) x hx

theorem digitsOf_horner : ∀ k n, n < 7 ^ k → digitHorner (digitsOf k n) + Fp.ofNat (half7 k) = Fp.ofNat n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this; decide
  | k + 1, n, h => by
    have ih := digitsOf_horner k (n / 7) (by rw [Nat.pow_succ] at h; omega)
    have hstep := horner_step (digitHorner (digitsOf k (n / 7))) (Fp.ofNat (n % 7) - 3) (Fp.ofNat (half7 k))
    have hrhs : Fp.ofNat n = Fp.ofNat (n / 7) * 7 + Fp.ofNat (n % 7) := by
      show _ = Fp.ofNat (n / 7) * Fp.ofNat 7 + _
      rw [← ofNat_mul, ← ofNat_add]; congr 1; omega
    simp only [half7, ofNat_add, ofNat_mul]
    rw [hrhs, ← ih]
    rw [sub_add_cancel] at hstep
    exact hstep

/-! ## 4. The `SHR2` constraints fix exact floor division -/

private theorem floor_of_nat {src res : Fp} (m e : Nat) (he : e < 4) (hlt : 4 * m + e < P)
    (hres : res = Fp.ofNat m) (hsrc : src = res * Fp.ofNat 4 + Fp.ofNat e) :
    res = Fp.ofNat (src.val / 4) := by
  have hv : src.val = 4 * m + e := by
    rw [hsrc, hres, ← ofNat_mul, ← ofNat_add, Nat.mul_comm m 4, ofNat_eq_of_lt hlt]
  rw [hres, hv]; congr 1; omega

/-- **Soundness of the v3 `SHR2` constraints**, for every `src`. -/
theorem shr2_v3_exact {src res aux isZero : Fp} {dig : Fin 22 → Fp}
    (hrem : 6 * aux + (src - res * Fp.ofNat 4 - 2) *
      ((src - res * Fp.ofNat 4 - 2) * (src - res * Fp.ofNat 4 - 2) - 1) = 0)
    (haux : aux * (src - res * Fp.ofNat 4) = 0)
    (hbit : isZero * (isZero - 1) = 0)
    (hdig : ∀ i, digitChk (dig i) = 0)
    (hlink : res - shrQuot dig aux isZero = 0) :
    res = Fp.ofNat (src.val / 4) := by
  have hsrc : src = res * Fp.ofNat 4 + (src - res * Fp.ofNat 4) := by rw [add_comm, sub_add_cancel]
  obtain ⟨n, hn, hs⟩ := digitHorner_range ((List.finRange 22).map dig) (by
    intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hdig i)
  have hlen : ((List.finRange 22).map dig).length = 22 := by simp
  rw [hlen] at hn hs
  rw [half7_22] at hs
  have hres := sub_eq_zero.mp hlink
  unfold shrQuot at hres
  rw [hs] at hres
  have hQ := shrQ_eq
  have hW := shrWB_eq
  obtain ⟨b, hb⟩ := eq_ofBool_of_bool_chk hbit
  -- with `aux = ofNat a`, `res` is a natural number `<= Q - 1 + a`
  have hnat : ∀ a : Nat, aux = Fp.ofNat a → ∃ m, m + 1 ≤ shrQ + a ∧ res = Fp.ofNat m := by
    intro a ha
    cases b with
    | false =>
      refine ⟨n, by omega, ?_⟩
      rw [hres, hb]; simp only [ofBool, Bool.false_eq_true, ite_false, zero_mul, add_zero]
    | true =>
      refine ⟨n + (a + shrWB), by omega, ?_⟩
      rw [hres, hb, ha]; simp only [ofBool, ite_true, one_mul, ofNat_add]
  rcases mul_eq_zero.mp haux with ha | hd
  · obtain ⟨m, hm, hr⟩ := hnat 0 ha
    rw [ha, mul_zero, zero_add, cube_factor] at hrem
    simp only [mul_eq_zero] at hrem
    have hback : ∀ k : Fp, src - res * Fp.ofNat 4 = (src - res * Fp.ofNat 4 - 2 - k) + (k + 2) := fun k => by
      rw [← add_assoc, sub_add_cancel, sub_add_cancel]
    rcases hrem with h | h | h
    · refine floor_of_nat m 2 (by decide) (by omega) hr ?_
      rw [sub_eq_zero.mp h] at hsrc; exact hsrc
    · refine floor_of_nat m 3 (by decide) (by omega) hr ?_
      rw [hback 1, h] at hsrc; exact hsrc
    · refine floor_of_nat m 1 (by decide) (by omega) hr ?_
      have h1 : src - res * Fp.ofNat 4 = (src - res * Fp.ofNat 4 - 2 + 1) + 1 := by
        rw [add_assoc, show (1 : Fp) + 1 = 2 by decide, sub_add_cancel]
      rw [h1, h] at hsrc; exact hsrc
  · rw [hd, aux_of_zero] at hrem
    have ha : aux = Fp.ofNat 1 := by
      rcases mul_eq_zero.mp hrem with h | h
      · exact absurd h (by decide)
      · exact sub_eq_zero.mp h
    obtain ⟨m, hm, hr⟩ := hnat 1 ha
    refine floor_of_nat m 0 (by decide) (by omega) hr ?_
    rw [hd] at hsrc; exact hsrc

/-- **Completeness of the v3 `SHR2` constraints**, for every `src`, including `src = P - 1`. -/
theorem shr2_v3_complete (src : Fp) :
    ∃ (aux isZero : Fp) (dig : Fin 22 → Fp),
      let res := Fp.ofNat (src.val / 4)
      6 * aux + (src - res * Fp.ofNat 4 - 2) *
        ((src - res * Fp.ofNat 4 - 2) * (src - res * Fp.ofNat 4 - 2) - 1) = 0 ∧
      aux * (src - res * Fp.ofNat 4) = 0 ∧
      isZero * (isZero - 1) = 0 ∧
      (∀ i, digitChk (dig i) = 0) ∧
      res - shrQuot dig aux isZero = 0 := by
  have hd : src - Fp.ofNat (src.val / 4) * Fp.ofNat 4 = Fp.ofNat (src.val % 4) := by
    have hadd : Fp.ofNat (src.val / 4) * Fp.ofNat 4 + Fp.ofNat (src.val % 4) = src := by
      rw [← ofNat_mul, ← ofNat_add, Nat.mul_comm, Nat.div_add_mod, ofNat_val_eq]
    have := congrArg (· - Fp.ofNat (src.val / 4) * Fp.ofNat 4) hadd
    rw [add_comm, add_sub_cancel] at this
    exact this.symm
  have hQ := shrQ_eq
  have hW := shrWB_eq
  have hW' : shrWB < 7 ^ 22 := by decide
  have hlt := src.lt
  -- digits of any `n < 7^22`
  have hdig : ∀ n, n < 7 ^ 22 → ∃ dig : Fin 22 → Fp, (∀ i, digitChk (dig i) = 0) ∧
      digitHorner ((List.finRange 22).map dig) + Fp.ofNat ((7 ^ 22 - 1) / 2) = Fp.ofNat n := by
    intro n hn
    have hl := digitsOf_length 22 n
    refine ⟨fun i => (digitsOf 22 n)[i.val]'(by rw [hl]; exact i.isLt), fun i => ?_, ?_⟩
    · exact digitsOf_chk 22 n _ (List.getElem_mem _)
    · have : (List.finRange 22).map (fun i : Fin 22 => (digitsOf 22 n)[i.val]'(by rw [hl]; exact i.isLt)) =
          digitsOf 22 n := by
        apply List.ext_getElem
        · simp [hl]
        · intro i h1 h2; simp
      rw [this, ← half7_22]; exact digitsOf_horner 22 n hn
  let a : Nat := if src.val % 4 = 0 then 1 else 0
  have hbound : src.val / 4 + 1 ≤ shrQ + a := by
    by_cases h : src.val % 4 = 0
    · simp only [a, ite_eq_left h]; omega
    · simp only [a, ite_eq_right h]; omega
  have ha1 : a ≤ 1 := by simp only [a]; split <;> decide
  have hrem : 6 * Fp.ofNat a + (Fp.ofNat (src.val % 4) - 2) *
      ((Fp.ofNat (src.val % 4) - 2) * (Fp.ofNat (src.val % 4) - 2) - 1) = 0 ∧
      Fp.ofNat a * Fp.ofNat (src.val % 4) = 0 := by
    have h4 : src.val % 4 = 0 ∨ src.val % 4 = 1 ∨ src.val % 4 = 2 ∨ src.val % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp only [a, h] <;> decide
  by_cases hc : src.val / 4 < 7 ^ 22
  · obtain ⟨dig, hchk, hsum⟩ := hdig _ hc
    refine ⟨Fp.ofNat a, 0, dig, ?_⟩
    dsimp only
    rw [hd]
    refine ⟨hrem.1, hrem.2, by decide, hchk, ?_⟩
    rw [shrQuot, hsum, zero_mul, add_zero, sub_self]
  · obtain ⟨dig, hchk, hsum⟩ := hdig (src.val / 4 - (a + shrWB)) (by omega)
    refine ⟨Fp.ofNat a, 1, dig, ?_⟩
    dsimp only
    rw [hd]
    refine ⟨hrem.1, hrem.2, by decide, hchk, ?_⟩
    rw [shrQuot, hsum, one_mul, ← ofNat_add, ← ofNat_add, Nat.sub_add_cancel (by omega), sub_self]

/-! ## 5. From v3 rows to v2 rows and back

Only `aux` (column 30) and `is_zero` (column 31) have another meaning in v3. `patch` replaces them. -/

/-- Row `col` with `aux := a` and `is_zero := z`. -/
def patch (col : Fin 32 → Fp) (a z : Fp) : Fin 32 → Fp :=
  fun c => if c.val = 30 then a else if c.val = 31 then z else col c

private theorem patch_lt (col : Fin 32 → Fp) (a z : Fp) (i : Nat) (h : i < 30) :
    patch col a z ⟨i, by omega⟩ = col ⟨i, by omega⟩ := by
  unfold patch; rw [ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega)]

private theorem patch_self (col : Fin 32 → Fp) :
    patch col (col ⟨30, by decide⟩) (col ⟨31, by decide⟩) = col := by
  funext c; unfold patch
  by_cases h : c.val = 30
  · rw [ite_eq_left h]; congr 1; exact Fin.ext h.symm
  · rw [ite_eq_right h]
    by_cases h' : c.val = 31
    · rw [ite_eq_left h']; congr 1; exact Fin.ext h'.symm
    · rw [ite_eq_right h']

private theorem opBits_patch (col : Fin 32 → Fp) (a z : Fp) :
    (((List.finRange 32).map (patch col a z)).drop 16).take 4 = (((List.finRange 32).map col).drop 16).take 4 := rfl

private theorem colL_getD (col : Fin 32 → Fp) (i : Nat) (hi : i < 32) :
    ((List.finRange 32).map col).getD i 0 = col ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp

private theorem grpA_patch (col : Fin 32 → Fp) (a z : Fp) (hz : z * (z - 1) = 0)
    (h : ∀ c ∈ miniVmGrpA col, c = 0) : ∀ c ∈ miniVmGrpA (patch col a z), c = 0 := by
  intro c hc
  have hsplit : ∀ q : Fin 32 → Fp, miniVmGrpA q =
      ([q ⟨10, by decide⟩ * (q ⟨10, by decide⟩ - 1)] ++
        (List.range 15).map (fun i => ((List.finRange 32).map q).getD (11 + i) 0 *
          (((List.finRange 32).map q).getD (11 + i) 0 - 1))) ++
      [q ⟨31, by decide⟩ * (q ⟨31, by decide⟩ - 1)] := fun _ => rfl
  rw [hsplit] at hc h
  have hmap : (List.range 15).map (fun i => ((List.finRange 32).map (patch col a z)).getD (11 + i) 0 *
        (((List.finRange 32).map (patch col a z)).getD (11 + i) 0 - 1)) =
      (List.range 15).map (fun i => ((List.finRange 32).map col).getD (11 + i) 0 *
        (((List.finRange 32).map col).getD (11 + i) 0 - 1)) :=
    List.map_congr_left (fun i hi => by
      have hi := List.mem_range.mp hi
      rw [colL_getD (patch col a z) (11 + i) (by omega), colL_getD col (11 + i) (by omega),
          patch_lt col a z (11 + i) (by omega)])
  rcases List.mem_append.mp hc with hc | hc
  · rw [hmap, patch_lt col a z 10 (by decide)] at hc; exact h c (List.mem_append_left _ hc)
  · rw [List.mem_singleton.mp hc]; exact hz

private theorem grpB_patch (col : Fin 32 → Fp) (a z : Fp) (ctl : Fin 32 → Nat) (imm : Fin 32 → Fp) :
    miniVmGrpB (patch col a z) ctl imm = miniVmGrpB col ctl imm := rfl

private theorem grpE_patch (t : Fin 64) (col : Fin 32 → Fp) (a z : Fp) (si so : Fin 4 → Fp) :
    miniVmGrpE t (patch col a z) si so = miniVmGrpE t col si so := rfl

/-- The opcode selectors of a row whose opcode bits are boolean: exactly one is 1. -/
private theorem selectors (col : Fin 32 → Fp) (h : ∀ c ∈ miniVmGrpA col, c = 0) :
    ∃ o : Nat, ∀ k < 16, (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD k 0 =
      if k = o then 1 else 0 := by
  have hb : ∀ (i : Nat) (_ : i < 4), ∃ b : Bool, col ⟨16 + i, by omega⟩ = ofBool b := by
    intro i hi
    apply eq_ofBool_of_bool_chk
    apply h; unfold miniVmGrpA
    apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_map.mpr ⟨5 + i, List.mem_range.mpr (by omega), ?_⟩
    have hg : ((List.finRange 32).map col).getD (11 + (5 + i)) 0 = col ⟨16 + i, by omega⟩ := by
      rw [colL_getD col (11 + (5 + i)) (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
    dsimp only; rw [hg]
  obtain ⟨b0, h0⟩ := hb 0 (by decide)
  obtain ⟨b1, h1⟩ := hb 1 (by decide)
  obtain ⟨b2, h2⟩ := hb 2 (by decide)
  obtain ⟨b3, h3⟩ := hb 3 (by decide)
  refine ⟨boolsToNat [b0, b1, b2, b3], fun k hk => ?_⟩
  have hl : (((List.finRange 32).map col).drop 16).take 4 = [b0, b1, b2, b3].map ofBool := by
    show [col ⟨16, _⟩, col ⟨17, _⟩, col ⟨18, _⟩, col ⟨19, _⟩] = _
    rw [show col ⟨16, by decide⟩ = ofBool b0 from h0, show col ⟨17, by decide⟩ = ofBool b1 from h1,
        show col ⟨18, by decide⟩ = ofBool b2 from h2, show col ⟨19, by decide⟩ = ofBool b3 from h3]
    rfl
  rw [hl]; exact expandEqBits_ofBool_getD _ k (by simpa using hk)

/-! ### Group C -/

private theorem rem_of_v3 {d aux : Fp} (hrem : 6 * aux + (d - 2) * ((d - 2) * (d - 2) - 1) = 0)
    (haux : aux * d = 0) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  rcases mul_eq_zero.mp haux with ha | hd
  · rw [ha, mul_zero, zero_add, cube_factor] at hrem
    simp only [mul_eq_zero] at hrem
    rcases hrem with h | h | h
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
    · refine Or.inr (Or.inr (Or.inr ?_))
      have h' := sub_eq_zero.mp (sub_sub d 2 1 ▸ h)
      rw [h']; decide
    · refine Or.inr (Or.inl ?_)
      have : d = (d - 2 + 1) + 1 := by rw [add_assoc, show (1 : Fp) + 1 = 2 by decide, sub_add_cancel]
      rw [this, h, zero_add]
  · exact Or.inl hd

/-- Group C of v2 on the patched row, from group C of v3. -/
private theorem grpC_v2_of_v3 (col : Fin 32 → Fp) (dig : Fin 22 → Fp) (o : Nat)
    (ho : ∀ k < 16, (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD k 0 = if k = o then 1 else 0)
    (hz01 : col ⟨31, by decide⟩ = 0 ∨ col ⟨31, by decide⟩ = 1)
    (h : ∀ c ∈ miniVmV3GrpC col dig, c = 0) :
    ∃ a z : Fp, z * (z - 1) = 0 ∧ (z = col ⟨31, by decide⟩ ∨ 11 = o) ∧
      ∀ c ∈ miniVmGrpC (patch col a z), c = 0 := by
  unfold miniVmV3GrpC at h
  simp only [ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide), ho 4 (by decide),
    ho 5 (by decide), ho 6 (by decide), ho 7 (by decide), ho 8 (by decide), ho 10 (by decide),
    ho 11 (by decide), ho 12 (by decide), List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, _⟩ := h
  have goalC : ∀ a z : Fp, _ → (∀ c ∈ miniVmGrpC (patch col a z), c = 0) := fun a z hg => by
    unfold miniVmGrpC
    simp only [opBits_patch, ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide),
      ho 4 (by decide), ho 5 (by decide), ho 6 (by decide), ho 7 (by decide), ho 8 (by decide),
      ho 10 (by decide), ho 11 (by decide), ho 12 (by decide), List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, patch_lt col a z 10 (by decide), patch_lt col a z 26 (by decide),
      patch_lt col a z 27 (by decide), patch_lt col a z 28 (by decide), patch_lt col a z 29 (by decide),
      show patch col a z ⟨30, by decide⟩ = a from rfl, show patch col a z ⟨31, by decide⟩ = z from rfl]
    exact hg
  by_cases h11 : 11 = o
  · -- SHR2 row: `aux := d * (d - 1)`, `is_zero := 0`
    subst h11
    simp only [Nat.reduceEqDiff, ite_true, ite_false, zero_mul, one_mul, add_zero] at c0 c1 c5 c6
    refine ⟨(col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4) *
      (col ⟨28, by decide⟩ - col ⟨29, by decide⟩ * Fp.ofNat 4 - 1), 0, by decide, Or.inr rfl, goalC _ _ ?_⟩
    have hd := (shr2_rem_constraint_iff _).mpr (rem_of_v3 c5 c6)
    simp only [Nat.reduceEqDiff, ite_true, ite_false, zero_mul, one_mul, zero_add, add_zero, mul_zero, sub_self,
      true_and, and_true]
    exact ⟨c0, hd⟩
  · rw [ite_eq_right h11] at c8 c9
    simp only [add_zero] at c8 c9
    rcases hz01 with hz | hz
    · -- `is_zero = 0`: the row is unchanged
      refine ⟨col ⟨30, by decide⟩, 0, by decide, Or.inl hz.symm, goalC _ _ ?_⟩
      rw [hz] at c1 c2 c3
      simp only [ite_eq_right h11, zero_mul, mul_zero, add_zero, true_and, and_true]
      simp only [mul_zero] at c2
      exact ⟨c0, c1, c3, c4, c7, c8⟩
    · -- `is_zero = 1`: opcode 7 or 8 and `src = 0`; `aux` is unused and set to 0
      rw [hz] at c1 c2 c3 c9
      have h78 : 7 = o ∨ 8 = o := by
        by_cases h7 : 7 = o
        · exact Or.inl h7
        · by_cases h8 : 8 = o
          · exact Or.inr h8
          · rw [ite_eq_right h7, ite_eq_right h8] at c9; exact absurd c9 (by decide)
      have h12 : 12 ≠ o := by omega
      refine ⟨0, 1, by decide, Or.inl hz.symm, goalC _ _ ?_⟩
      simp only [ite_eq_right h11, ite_eq_right h12, zero_mul, mul_zero, sub_self, add_zero, true_and, and_true] at c1 c2 c8 ⊢
      refine ⟨c0, c1, c2, c4, ?_⟩
      rcases h78 with rfl | rfl <;> decide

/-- Group C of v3 on a patched row, from group C of v2 and exact floor division on `SHR2` rows. -/
private theorem grpC_v3_of_v2 (col : Fin 32 → Fp) (o : Nat)
    (ho : ∀ k < 16, (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD k 0 = if k = o then 1 else 0)
    (hz01 : col ⟨31, by decide⟩ * (col ⟨31, by decide⟩ - 1) = 0)
    (hex : 11 = o → col ⟨29, by decide⟩ = Fp.ofNat ((col ⟨28, by decide⟩).val / 4))
    (h : ∀ c ∈ miniVmGrpC col, c = 0) :
    ∃ (a z : Fp) (dig : Fin 22 → Fp), z * (z - 1) = 0 ∧ (z = col ⟨31, by decide⟩ ∨ 11 = o) ∧
      (∀ i, digitChk (dig i) = 0) ∧ ∀ c ∈ miniVmV3GrpC (patch col a z) dig, c = 0 := by
  unfold miniVmGrpC at h
  simp only [ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide), ho 4 (by decide),
    ho 5 (by decide), ho 6 (by decide), ho 7 (by decide), ho 8 (by decide), ho 10 (by decide),
    ho 11 (by decide), ho 12 (by decide), List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨c0, c1, c2, c3, c4, _, _, c7, c8, c9, _⟩ := h
  have goalC : ∀ (a z : Fp) (dig : Fin 22 → Fp), _ → (∀ c ∈ miniVmV3GrpC (patch col a z) dig, c = 0) :=
    fun a z dig hg => by
      unfold miniVmV3GrpC
      simp only [opBits_patch, ho 0 (by decide), ho 1 (by decide), ho 2 (by decide), ho 3 (by decide),
        ho 4 (by decide), ho 5 (by decide), ho 6 (by decide), ho 7 (by decide), ho 8 (by decide),
        ho 10 (by decide), ho 11 (by decide), ho 12 (by decide), List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, patch_lt col a z 10 (by decide), patch_lt col a z 26 (by decide),
        patch_lt col a z 27 (by decide), patch_lt col a z 28 (by decide), patch_lt col a z 29 (by decide),
        show patch col a z ⟨30, by decide⟩ = a from rfl, show patch col a z ⟨31, by decide⟩ = z from rfl]
      exact hg
  by_cases h11 : 11 = o
  · obtain ⟨a, z, dig, h5, h6, hbit, hchk, hlink⟩ := shr2_v3_complete (col ⟨28, by decide⟩)
    have hres := hex h11
    subst h11
    simp only [Nat.reduceEqDiff, ite_false, zero_mul, add_zero] at c0 c1
    refine ⟨a, z, dig, hbit, Or.inr rfl, hchk, goalC _ _ _ ?_⟩
    rw [← hres] at h5 h6 hlink
    simp only [Nat.reduceEqDiff, ite_true, ite_false, zero_mul, one_mul, zero_add, add_zero, sub_self,
      true_and]
    exact ⟨c0, h5, h6, hlink⟩
  · refine ⟨col ⟨30, by decide⟩, col ⟨31, by decide⟩, fun _ => 0, hz01, Or.inl rfl,
      fun _ => (by decide : digitChk 0 = 0), goalC _ _ _ ?_⟩
    simp only [ite_eq_right h11, zero_mul, add_zero, true_and, and_true] at c8 ⊢
    exact ⟨c0, c1, c2, c3, c4, c7, c8, c9⟩

/-! ### Group D and the next row -/

/-- Group D reads `is_zero` only with the `JNZ` selector. -/
private theorem grpD_patch (t : Fin 64) (col : Fin 32 → Fp) (a z : Fp) (next : Fin 11 → Fp) (o : Nat)
    (ho : ∀ k < 16, (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD k 0 = if k = o then 1 else 0)
    (hz : z = col ⟨31, by decide⟩ ∨ 11 = o) :
    miniVmGrpD t (patch col a z) next = miniVmGrpD t col next := by
  have hsel : (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD 8 0 * (1 - z) =
      (expandEqBits ((((List.finRange 32).map col).drop 16).take 4)).getD 8 0 * (1 - col ⟨31, by decide⟩) := by
    rcases hz with rfl | rfl
    · rfl
    · rw [ho 8 (by decide), ite_eq_right (by decide), zero_mul, zero_mul]
  have hdst : (((List.finRange 32).map (patch col a z)).drop 20).take 3 =
      (((List.finRange 32).map col).drop 20).take 3 := rfl
  have hreg : ∀ k : Fin 8, patch col a z ⟨k.val, by omega⟩ = col ⟨k.val, by omega⟩ :=
    fun k => patch_lt col a z k.val (by omega)
  unfold miniVmGrpD
  simp only [opBits_patch, hdst, hreg, patch_lt col a z 8 (by decide), patch_lt col a z 9 (by decide),
    patch_lt col a z 26 (by decide), patch_lt col a z 29 (by decide),
    show patch col a z ⟨31, by decide⟩ = z from rfl, hsel]

private theorem nextRow_patch (tr : Fin 64 → Fin 32 → Fp) (a z : Fin 64 → Fp) (t : Fin 64) :
    nextRow (fun t => patch (tr t) (a t) (z t)) t = nextRow tr t := by
  funext k; unfold nextRow; exact patch_lt _ _ _ k.val (by omega)

private theorem bool31 (col : Fin 32 → Fp) (h : ∀ c ∈ miniVmGrpA col, c = 0) :
    col ⟨31, by decide⟩ * (col ⟨31, by decide⟩ - 1) = 0 := by
  apply h; unfold miniVmGrpA
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-! ## 6. Main theorems -/

/-- **Soundness for arbitrary programs.** If a trace with digit columns satisfies the 84 v3 constraints on
    all 64 active rows, then `prog` has a run from `stateIn` to `stateOut` in which every `SHR2` is exact
    floor division (`G1Run`, `SPEC.md` section 3). -/
theorem v3_air_implies_g1_run
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp)
    (tr : Fin 64 → Fin 32 → Fp) (dig : Fin 64 → Fin 22 → Fp)
    (hsat : MiniVmV3AirSatisfied tr dig (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut) :
    ∃ wits : List Fp, G1Run prog stateIn stateOut wits := by
  have hrow : ∀ t : Fin 64, ∃ a z : Fp,
      (∀ c ∈ minivmAirConstraints t (patch (tr t) a z) (nextRow tr t) (fun k => (prog k).ctlWord)
        (fun k => (prog k).imm) stateIn stateOut, c = 0) ∧
      ((expandEqBits ((((List.finRange 32).map (tr t)).drop 16).take 4)).getD 11 0 = 1 →
        tr t ⟨29, by decide⟩ = Fp.ofNat ((tr t ⟨28, by decide⟩).val / 4)) := by
    intro t
    have ht := hsat t
    simp only [minivmV3AirConstraints, List.mem_append, or_imp, forall_and] at ht
    obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩ := ht
    obtain ⟨o, ho⟩ := selectors (tr t) hA
    have hbit := bool31 (tr t) hA
    obtain ⟨a, z, hz, hzo, hC2⟩ := grpC_v2_of_v3 (tr t) (dig t) o ho ((bool_constraint_iff _).mp hbit) hC
    refine ⟨a, z, ?_, ?_⟩
    · simp only [minivmAirConstraints, List.mem_append, or_imp, forall_and]
      refine ⟨⟨⟨⟨grpA_patch (tr t) a z hz hA, ?_⟩, hC2⟩, ?_⟩, ?_⟩
      · rw [grpB_patch]; exact hB
      · rw [grpD_patch t (tr t) a z (nextRow tr t) o ho hzo]; exact hD
      · rw [grpE_patch]; exact hE
    · intro hsel
      have hdig : ∀ i, digitChk (dig t i) = 0 := fun i =>
        hF _ (List.mem_map.mpr ⟨i, List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp⟩, rfl⟩)
      unfold miniVmV3GrpC at hC
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hsel, one_mul] at hC
      obtain ⟨_, _, _, _, _, h5, h6, _, _, _, hlink⟩ := hC
      exact shr2_v3_exact h5 h6 hbit hdig hlink
  let a : Fin 64 → Fp := fun t => Classical.choose (hrow t)
  let z : Fin 64 → Fp := fun t => Classical.choose (Classical.choose_spec (hrow t))
  have hspec := fun t => Classical.choose_spec (Classical.choose_spec (hrow t))
  refine air_satisfies_implies_g1_valid_of_exact prog hprog stateIn stateOut
    (fun t => patch (tr t) (a t) (z t)) (fun t => ?_) (fun t _ _ hsel _ => ?_)
  · rw [nextRow_patch]; exact (hspec t).1
  · exact (hspec ⟨t.val, by omega⟩).2 hsel

/-- **Completeness.** Every run with exact floor division has a trace and digits that satisfy the 84 v3
    constraints on all 64 active rows. -/
theorem g1_run_satisfies_v3_air
    (prog : G1Prog) (hprog : G1ProgValid prog)
    (stateIn stateOut : Fin 4 → Fp) (wits : List Fp)
    (hrun : G1Run prog stateIn stateOut wits) :
    ∃ (tr : Fin 64 → Fin 32 → Fp) (dig : Fin 64 → Fin 22 → Fp),
      MiniVmV3AirSatisfied tr dig (fun k => (prog k).ctlWord) (fun k => (prog k).imm) stateIn stateOut := by
  obtain ⟨tr, htr⟩ := g1_exec_satisfies_air_exact prog hprog stateIn stateOut wits hrun
  have hrow : ∀ t : Fin 64, ∃ (a z : Fp) (dig : Fin 22 → Fp),
      ∀ c ∈ minivmV3AirConstraints t (patch (tr t) a z) dig (nextRow tr t) (fun k => (prog k).ctlWord)
        (fun k => (prog k).imm) stateIn stateOut, c = 0 := by
    intro t
    obtain ⟨ht, hex⟩ := htr t
    simp only [minivmAirConstraints, List.mem_append, or_imp, forall_and] at ht
    obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩ := ht
    obtain ⟨o, ho⟩ := selectors (tr t) hA
    obtain ⟨a, z, dig, hz, hzo, hchk, hC3⟩ := grpC_v3_of_v2 (tr t) o ho (bool31 (tr t) hA)
      (fun h => hex (by rw [ho 11 (by decide), ite_eq_left h])) hC
    refine ⟨a, z, dig, ?_⟩
    simp only [minivmV3AirConstraints, List.mem_append, or_imp, forall_and]
    refine ⟨⟨⟨⟨⟨grpA_patch (tr t) a z hz hA, ?_⟩, hC3⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [grpB_patch]; exact hB
    · rw [grpD_patch t (tr t) a z (nextRow tr t) o ho hzo]; exact hD
    · rw [grpE_patch]; exact hE
    · intro c hc; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; exact hchk i
  let a : Fin 64 → Fp := fun t => Classical.choose (hrow t)
  let z : Fin 64 → Fp := fun t => Classical.choose (Classical.choose_spec (hrow t))
  let dig : Fin 64 → Fin 22 → Fp := fun t => Classical.choose (Classical.choose_spec (Classical.choose_spec (hrow t)))
  refine ⟨fun t => patch (tr t) (a t) (z t), dig, fun t => ?_⟩
  rw [nextRow_patch]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow t)))

end Air.MiniVmG1V3
