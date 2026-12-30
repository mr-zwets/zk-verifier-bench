import Air.PrivateSpendM1

/-!
# Air.PrivateSpendPlonky3D28

Formal **Layer 3 `AIR ⇒ M1` semantic soundness, zero-free-cells uniqueness, & completeness**
for the shipped #1 fixed-prover Plonky3 Goldilocks STARK verifier **`d28-p2-1tx-cap5`**
(`stark/submission/private-spend.fixed-proof.bch-2026.128/d28-p2-1tx-cap5`, `75,297 B`,
1 tx, 8 inputs, `8,172 B` deployed bytecode: `50 B` `R.hex` + `8,122 B` `blob1.hex`).

## Architecture of the `d28-p2-1tx-cap5` AIR (`M1Air`, single `1,024 × 17` table)

Unlike M2 (`T_hash` + `T_ctl` with a LogUp bus), shipped `d28-p2-1tx-cap5` implements the
single-table `M1Air` (`1,024 = 32 × 32` rows × `17` columns, zero LogUp bus):
- **Columns (`0..16`):**
  - `s[0..7]` (`cols 0..7`): Poseidon2-Gl-8 state (width 8).
  - `u[0..7]` (`cols 8..15`): cubic S-box auxiliaries `u_i = (s_i + rc_i)^3` on active
    Poseidon2 rounds; on connector rows (`r % 32 = 31`), `u[0..3]` carries the sibling /
    blinding `r`, `u[4]` carries the direction bit `b`, and `u[5..7] = 0`.
  - `z` (`col 16`): slot-0 indicator (`z = 1` on slot 0 rows `0..31`, `z = 0` on slots `1..31`).
- **11 Periodic Columns (period 32, evaluated via `ROLE_CODE` Kronecker fold `p3Fn0Rc11`):**
  - `rc[0..7]`, `F`, `Pt`, `C`, with `L := 1 - F - Pt - C`.
  - Row `r % 32 = 0`: `L = 1` (initial linear layer `M_E`).
  - Row `r % 32 ∈ 1..4`: `F = 1`, `rc = RC_INIT[r%32 - 1]` (4 initial full rounds).
  - Row `r % 32 ∈ 5..26`: `Pt = 1`, `rc_0 = RC_INT[r%32 - 5]` (22 internal partial rounds).
  - Row `r % 32 ∈ 27..30`: `F = 1`, `rc = RC_FINAL[r%32 - 27]` (4 final full rounds).
  - Row `r % 32 = 31`: `C = 1` (slot connector / nullifier & root boundary row).
- **53 Algebraic Constraints Split Across Two Deployed Roles (Horner-folded in order `0..52`):**
  - **Air 0 (`p3d28Air0Constraints`, 24 constraints `[0, 24)`, evaluated by `ROLE_CODE` `fn[0]`):**
    - `0..7` (`A_0..A_7`): `σ_i · (u_i - (s_i + rc_i)^3)`
    - `8..15` (`B_0..B_7`): `τ_i · u_i`
    - `16..23` (`C_0..C_7`): `(1 - C) · s'_j - (F · full_j + Pt · part_j + L · lin_j)`
  - **Air 1 (`p3d28Air1Constraints`, 29 constraints `[24, 53)`, evaluated by `ROLE_HEAD` `fn[1]`):**
    - `24..31` (`D_0..D_7`): `is_transition · C · (s'_j - w_j)` (conditional swap via `u_4`)
    - `32` (`E`): `C · u_4 · (u_4 - 1)`
    - `33..35` (`F0, F1, F2`): `is_first · (z - 1)`, `is_trans · (z' - (1 - C) · z)`, `C · z · u_4`
    - `36..39` (`G_0..G_3`): `is_first · (s_{4+k} - IV_NF[k])`
    - `40..43` (`H_0..H_3`): `C · z · (s_j - NF[j])`
    - `44..47` (`I_0..I_3`): `is_last · (s_j - ROOT[j])` (hardcoded `ROOT_T0` in deployed `fn[1]`)
    - `48..52` (`J_0..J_4`): `is_last · u_i`

## Main Theorems

1. **Unconditional Soundness (`p3d28_air_sound`, `p3d28_air_sound_t0`)**:
   ZERO under-constrained gaps! Any `1,024 × 17` trace satisfying all 53 constraints
   implies `Air.PrivateSpendM1.M1Valid root nf` (valid depth-30 Poseidon2-Gl-8 Merkle
   membership + nullifier binding). Also proved equivalent under Plonky3's unnormalized
   domain selectors (`p3d28Air1_domainSel_iff_boolSel`).
2. **Completeness (`p3d28_air_complete`)**:
   Every valid M1 witness `(nk, r, bits, sibs)` constructively produces
   `buildP3D28Trace nk r bits sibs` satisfying all 53 constraints on all 1,024 rows.
3. **Zero-Free-Cells Uniqueness (`p3d28_trace_uniquely_determined`)**:
   Every single one of the `1,024 × 17 = 17,408` cells of any satisfying trace is uniquely
   determined by the extracted M1 witness `(nk, r, bits, sibs)`.

## Soundness Notes (Exact & Transparent)

- **Zero free cells:** All 17,408 trace cells are uniquely pinned by the 53 constraints.
- **`CTX` binding:** As specified in `AIR-SPEC.md` §3.1, `CTX` (the 4×7-byte SHA-256 digest
  of serialized transaction outputs) is bound via the Fiat-Shamir transcript (`fn[42]`)
  rather than by an AIR constraint.
- **Unnormalized domain selectors & vanishing cofactor `M4`:** Deployed `fn[0]` multiplies
  `air0` by `M4 = (ζ - 1)(ζ - g⁻¹)`, and `fn[1]` pre-multiplies `air1` by `M4` via
  `(pm1gh, p1024gh, p1024m1, pm1gh2)`. Over the trace domain `H = {g^r | r < 1024}`, the
  unnormalized selectors `S_first(g^r)`, `S_last(g^r)`, `S_trans(g^r)` are nonzero on
  active rows and zero elsewhere, hence algebraically equivalent to `{0, 1}` selectors.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace Air.PrivateSpendPlonky3D28

open Air Air.Fp Air.PrivateSpendM1

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

/-! ## 1. Multiplicative Trace Domain `H = ⟨g⟩` (`|H| = 1024`) & Periodic Columns -/

/-- Primitive 1024-th root of unity `g ∈ F_p` generating the `d28-p2-1tx-cap5` trace domain `H`
    (`g⁻¹ = p3ShiftGH = 4295002282146690441`). -/
def p3d28DomainGen : Fp := Fp.ofNat 11353340290879379826

/-- Exact inverse `g⁻¹ = g^1023 = p3ShiftGH` hardcoded in deployed `fn[0]` and `fn[1]`. -/
def p3d28DomainGenInv : Fp := Fp.ofNat 4295002282146690441

/-- Primitive 32-nd root of unity `ω = g^32 = p3Fn1ScaleInv = p3Fn9StepG`. -/
def p3d28SubgroupGen : Fp := Fp.ofNat 70368744161280

private theorem fp_pow_add (a : Fp) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction m with
  | zero => simp [show a ^ 0 = 1 from rfl, one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    change a * a ^ (m + n) = (a * a ^ m) * a ^ n
    rw [ih, mul_assoc]

private theorem fp_pow_mul (a : Fp) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [show a ^ 0 = 1 from rfl, show (a ^ m) ^ 0 = 1 from rfl]
  | succ n ih =>
    rw [Nat.mul_succ, fp_pow_add, ih]
    change (a ^ m) ^ n * a ^ m = a ^ m * (a ^ m) ^ n
    exact mul_comm _ _

private theorem fp_pow_eq_powModFuel (a : Fp) (n fuel : Nat) (hn : n < 2 ^ fuel) :
    a ^ n = Fp.ofNat (Air.powModFuel fuel a.val n Air.P) := by
  rw [Air.powModFuel_eq_pow_mod fuel a.val n Air.P hn]
  induction n with
  | zero => ext; change 1 = 1 % Air.P; decide
  | succ k ih =>
    change a * a ^ k = Fp.ofNat (a.val ^ (k + 1) % Air.P)
    rw [ih (by omega)]
    ext
    change (a.val * (a.val ^ k % Air.P % Air.P)) % Air.P = a.val ^ (k + 1) % Air.P % Air.P
    rw [Nat.mod_mod, Nat.mod_mod, Nat.mul_mod_mod, Nat.pow_succ, Nat.mul_comm]

theorem p3d28DomainGen_mul_inv : p3d28DomainGen * p3d28DomainGenInv = 1 := by decide
theorem p3d28DomainGen_pow32 : p3d28DomainGen ^ 32 = p3d28SubgroupGen := by decide
theorem p3d28DomainGen_pow512 : p3d28DomainGen ^ 512 = Fp.ofNat (Air.P - 1) := by
  rw [fp_pow_eq_powModFuel p3d28DomainGen 512 10 (by decide)]; decide
theorem p3d28DomainGen_pow1024 : p3d28DomainGen ^ 1024 = 1 := by
  rw [fp_pow_eq_powModFuel p3d28DomainGen 1024 11 (by decide)]; decide
theorem p3d28DomainGen_pow1023 : p3d28DomainGen ^ 1023 = p3d28DomainGenInv := by
  rw [fp_pow_eq_powModFuel p3d28DomainGen 1023 10 (by decide)]; decide

/-- The `r`-th trace domain point `g^r ∈ H ⊂ F_p` (`r : Fin 1024`). -/
def p3d28DomainPoint (r : Fin 1024) : Fp := p3d28DomainGen ^ r.val

/-- Unnormalized Plonky3 `is_first_row` domain selector `S_first(g^r) = ∑_{k<1024} (g^r)^k`:
    equals `1024` at `r = 0` and `0` at `r > 0`. -/
def p3d28DomainSelFirst (r : Fin 1024) : Fp :=
  if r.val = 0 then Fp.ofNat 1024 else 0

/-- Unnormalized Plonky3 `is_last_row` domain selector `S_last(g^r) = ∑_{k<1024} (g^r)^k (g⁻¹)^{1023-k}`:
    equals `1024 · g` at `r = 1023` and `0` at `r < 1023`. -/
def p3d28DomainSelLast (r : Fin 1024) : Fp :=
  if r.val = 1023 then Fp.ofNat 1024 * p3d28DomainGen else 0

/-- Unnormalized Plonky3 `is_transition` domain selector `S_trans(g^r) = g^r - g⁻¹`:
    equals `0` at `r = 1023` and is nonzero for all `r < 1023`. -/
def p3d28DomainSelTrans (r : Fin 1024) : Fp :=
  p3d28DomainPoint r - p3d28DomainGenInv

theorem p3d28_1024_ne_zero : Fp.ofNat 1024 ≠ 0 := by decide
theorem p3d28_1024g_ne_zero : Fp.ofNat 1024 * p3d28DomainGen ≠ 0 := by decide

/-- Tail-recursive checker for `g^k ≠ g⁻¹` across `k ∈ [start, start + steps)`. -/
private def checkPowNeInv : Nat → Fp → Bool
  | 0, _ => true
  | n + 1, cur => decide (cur - p3d28DomainGenInv ≠ 0) && checkPowNeInv n (cur * p3d28DomainGen)

private theorem checkPowNeInv_sound : ∀ (n : Nat) (cur : Fp),
    checkPowNeInv n cur = true →
    ∀ j < n, cur * p3d28DomainGen ^ j - p3d28DomainGenInv ≠ 0 := by
  intro n
  induction n with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro cur h j hj
    unfold checkPowNeInv at h
    have ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero =>
      have hpow0 : p3d28DomainGen ^ 0 = 1 := rfl
      rw [hpow0, mul_one]
      exact of_decide_eq_true h0
    | succ j' =>
      have hrec := ih (cur * p3d28DomainGen) hrest j' (by omega)
      have hpowS : p3d28DomainGen ^ (j' + 1) = p3d28DomainGen * p3d28DomainGen ^ j' := rfl
      rw [hpowS, ← mul_assoc]
      exact hrec

set_option maxRecDepth 4096 in
private theorem checkPowNeInv_1023 : checkPowNeInv 1023 1 = true := by decide

/-- Pure-kernel proof that `g^r ≠ g⁻¹` for every `r < 1023` (`S_trans(g^r) ≠ 0` on all transition rows). -/
theorem p3d28DomainSelTrans_ne_zero :
    ∀ r : Fin 1024, r.val ≠ 1023 → p3d28DomainSelTrans r ≠ 0 := by
  intro r hr
  have h := checkPowNeInv_sound 1023 1 checkPowNeInv_1023 r.val (by omega)
  rwa [one_mul] at h

theorem p3d28DomainSelTrans_last : p3d28DomainSelTrans ⟨1023, by decide⟩ = 0 := by
  unfold p3d28DomainSelTrans p3d28DomainPoint
  rw [p3d28DomainGen_pow1023, sub_self]

/-- Exact 8 periodic round-constant columns `rc[0..7]` at row index `t` (period 32). -/
def p3d28PerRC (t : Nat) : Fin 8 → Fp :=
  let r := t % 32
  if 1 ≤ r ∧ r ≤ 4 then fun i => (RC_INIT.getD (r - 1) #[]).getD i.val 0
  else if 5 ≤ r ∧ r ≤ 26 then fun i => if i.val = 0 then RC_INT.getD (r - 5) 0 else 0
  else if 27 ≤ r ∧ r ≤ 30 then fun i => (RC_FINAL.getD (r - 27) #[]).getD i.val 0
  else fun _ => 0

/-- Periodic full-round selector `F` (1 on `r % 32 ∈ {1..4, 27..30}`, else 0). -/
def p3d28PerF (t : Nat) : Fp :=
  let r := t % 32
  if (1 ≤ r ∧ r ≤ 4) ∨ (27 ≤ r ∧ r ≤ 30) then 1 else 0

/-- Periodic partial-round selector `Pt` (1 on `r % 32 ∈ {5..26}`, else 0). -/
def p3d28PerPt (t : Nat) : Fp :=
  let r := t % 32
  if 5 ≤ r ∧ r ≤ 26 then 1 else 0

/-- Periodic connector selector `C` (1 on `r % 32 = 31`, else 0). -/
def p3d28PerC (t : Nat) : Fp :=
  if t % 32 = 31 then 1 else 0

/-- Derived initial-linear selector `L = 1 - F - Pt - C` (1 on `r % 32 = 0`, else 0). -/
def p3d28PerL (t : Nat) : Fp :=
  1 - p3d28PerF t - p3d28PerPt t - p3d28PerC t

/-- Exact 11-element periodic column list `[C, F, rc7, rc6, rc5, rc4, rc3, rc2, rc1, rc0, Pt]`
    matching the stack order output by deployed `fn[0]`'s `p3Fn0Rc11`. -/
def p3d28PerList (t : Nat) : List Fp :=
  let rc := p3d28PerRC t
  [p3d28PerC t, p3d28PerF t,
   rc ⟨7, by decide⟩, rc ⟨6, by decide⟩, rc ⟨5, by decide⟩, rc ⟨4, by decide⟩,
   rc ⟨3, by decide⟩, rc ⟨2, by decide⟩, rc ⟨1, by decide⟩, rc ⟨0, by decide⟩,
   p3d28PerPt t]

/-! ## 2. Matrix Entries (`M_E`, `M_I`) & Algebraic Equivalence to `Air.PrivateSpendM1` -/

/-- Exact `(j, i)` entry of Poseidon2-Gl-8 external matrix `M_E` (`stmt.rs:me`). -/
def p3d28MeEntry (j i : Fin 8) : Fp :=
  let m4val : Nat :=
    match j.val % 4, i.val % 4 with
    | 0, 0 => 2 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 1
    | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 3
    | _, 0 => 3 | _, 1 => 1 | _, 2 => 1 | _, _ => 2
  let blk : Nat := if j.val / 4 = i.val / 4 then 2 else 1
  Fp.ofNat (m4val * blk)

/-- Exact `(j, i)` entry of Poseidon2-Gl-8 internal matrix `M_I = diag(DIAG8) + J` (`stmt.rs:mi`). -/
def p3d28MiEntry (j i : Fin 8) : Fp :=
  (if j.val = i.val then MATRIX_DIAG_8.getD j.val 0 else 0) + 1

/-- Linear combination `∑_{i<8} M_E[j, i] · x_i` in exact `stmt.rs` emission order. -/
def p3d28MeRow (x : Fin 8 → Fp) (j : Fin 8) : Fp :=
  (List.finRange 8).foldl (fun acc i => acc + p3d28MeEntry j i * x i) 0

/-- Linear combination `∑_{i<8} M_I[j, i] · x_i` in exact `stmt.rs` emission order. -/
def p3d28MiRow (x : Fin 8 → Fp) (j : Fin 8) : Fp :=
  (List.finRange 8).foldl (fun acc i => acc + p3d28MiEntry j i * x i) 0

-- Exact `Int` ring-homomorphism helpers for linear-algebra identities (mirroring `PrivateSpendM1.lean`)
private theorem ofInt_ofNat (n : Nat) : Fp.ofInt (n : Int) = Fp.ofNat n := by
  ext; simp only [ofInt, ofNat]
  have hcast : ((n : Int) % (Air.P : Int)) = ((n % Air.P : Nat) : Int) := (Int.natCast_emod n Air.P).symm
  rw [hcast]; rfl

private theorem ofInt_val (a : Fp) : Fp.ofInt (a.val : Int) = a := by
  rw [ofInt_ofNat, ofNat_val_eq]

private theorem ofInt_add (x y : Int) : Fp.ofInt (x + y) = Fp.ofInt x + Fp.ofInt y := by
  ext; simp only [ofInt, add_val]
  have hpne : (Air.P : Int) ≠ 0 := by decide
  have hx := Int.emod_nonneg x hpne
  have hy := Int.emod_nonneg y hpne
  have hxy := Int.emod_nonneg (x + y) hpne
  have hc : (((x % (Air.P : Int)).toNat + (y % (Air.P : Int)).toNat : Nat) : Int) =
      x % (Air.P : Int) + y % (Air.P : Int) := by omega
  have hm := Int.natCast_emod ((x % (Air.P : Int)).toNat + (y % (Air.P : Int)).toNat) Air.P
  rw [hc] at hm
  have hnn := Int.emod_nonneg (x % (Air.P : Int) + y % (Air.P : Int)) hpne
  have h1 : (((x % (Air.P : Int)).toNat + (y % (Air.P : Int)).toNat) % Air.P : Nat) =
      (((x % (Air.P : Int) + y % (Air.P : Int)) % (Air.P : Int)).toNat) := by omega
  rw [h1, ← Int.add_emod]

private theorem ofInt_mul (x y : Int) : Fp.ofInt (x * y) = Fp.ofInt x * Fp.ofInt y := by
  ext; simp only [ofInt, mul_val]
  have hpne : (Air.P : Int) ≠ 0 := by decide
  have hx := Int.emod_nonneg x hpne
  have hy := Int.emod_nonneg y hpne
  have hxy := Int.emod_nonneg (x * y) hpne
  have hc : (((x % (Air.P : Int)).toNat * (y % (Air.P : Int)).toNat : Nat) : Int) =
      (x % (Air.P : Int)) * (y % (Air.P : Int)) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
  have hm := Int.natCast_emod ((x % (Air.P : Int)).toNat * (y % (Air.P : Int)).toNat) Air.P
  rw [hc, ← Int.mul_emod] at hm
  omega

/-- Exact row-by-row equivalence `p3d28MeRow x j = Air.PrivateSpendM1.me x j`. -/
theorem p3d28MeRow_eq_me (x : Fin 8 → Fp) (j : Fin 8) : p3d28MeRow x j = me x j := by
  have hfr8 : List.finRange 8 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  have h0 := (ofInt_val (x ⟨0, by decide⟩)).symm
  have h1 := (ofInt_val (x ⟨1, by decide⟩)).symm
  have h2 := (ofInt_val (x ⟨2, by decide⟩)).symm
  have h3 := (ofInt_val (x ⟨3, by decide⟩)).symm
  have h4 := (ofInt_val (x ⟨4, by decide⟩)).symm
  have h5 := (ofInt_val (x ⟨5, by decide⟩)).symm
  have h6 := (ofInt_val (x ⟨6, by decide⟩)).symm
  have h7 := (ofInt_val (x ⟨7, by decide⟩)).symm
  have hc0 : (0 : Fp) = Fp.ofInt 0 := (ofInt_ofNat 0).symm
  rcases j with ⟨jv, hj⟩
  have hcases : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold p3d28MeRow me m4
    rw [hfr8]
    simp only [List.foldl_cons, List.foldl_nil, p3d28MeEntry]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hc0]
    simp only [Nat.reduceDiv, Nat.reduceMul, Nat.reduceEqDiff,
               ↓reduceIte, ← ofInt_ofNat, ← ofInt_mul, ← ofInt_add]
    exact congrArg ofInt (by omega)

/-- Exact row-by-row equivalence `p3d28MiRow x j = Air.PrivateSpendM1.mi x j`. -/
theorem p3d28MiRow_eq_mi (x : Fin 8 → Fp) (j : Fin 8) : p3d28MiRow x j = mi x j := by
  have hfr8 : List.finRange 8 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩] := by decide
  have h0 := (ofInt_val (x ⟨0, by decide⟩)).symm
  have h1 := (ofInt_val (x ⟨1, by decide⟩)).symm
  have h2 := (ofInt_val (x ⟨2, by decide⟩)).symm
  have h3 := (ofInt_val (x ⟨3, by decide⟩)).symm
  have h4 := (ofInt_val (x ⟨4, by decide⟩)).symm
  have h5 := (ofInt_val (x ⟨5, by decide⟩)).symm
  have h6 := (ofInt_val (x ⟨6, by decide⟩)).symm
  have h7 := (ofInt_val (x ⟨7, by decide⟩)).symm
  have hd := (ofInt_val (MATRIX_DIAG_8.getD j.val 0)).symm
  have hc0 : (0 : Fp) = Fp.ofInt 0 := (ofInt_ofNat 0).symm
  have hc1 : (1 : Fp) = Fp.ofInt 1 := (ofInt_ofNat 1).symm
  rcases j with ⟨jv, hj⟩
  have hcases : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold p3d28MiRow mi
    rw [hfr8]
    simp only [List.foldl_cons, List.foldl_nil, p3d28MiEntry]
    dsimp only at hd ⊢
    simp only [↓reduceIte, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide,
               show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide,
               show (0 : Nat) ≠ 6 by decide, show (0 : Nat) ≠ 7 by decide,
               show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide,
               show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 6 by decide,
               show (1 : Nat) ≠ 7 by decide,
               show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 3 by decide,
               show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 6 by decide,
               show (2 : Nat) ≠ 7 by decide,
               show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide,
               show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
               show (3 : Nat) ≠ 7 by decide,
               show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide,
               show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide,
               show (4 : Nat) ≠ 7 by decide,
               show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide,
               show (5 : Nat) ≠ 3 by decide, show (5 : Nat) ≠ 4 by decide, show (5 : Nat) ≠ 6 by decide,
               show (5 : Nat) ≠ 7 by decide,
               show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide,
               show (6 : Nat) ≠ 3 by decide, show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide,
               show (6 : Nat) ≠ 7 by decide,
               show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide,
               show (7 : Nat) ≠ 3 by decide, show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
               show (7 : Nat) ≠ 6 by decide,
               zero_add, one_mul, right_distrib]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, hd, hc0]
    simp only [← ofInt_mul, ← ofInt_add]
    apply congrArg ofInt
    rw [Int.mul_comm ((MATRIX_DIAG_8.getD _ (ofInt 0)).val : Int)]
    omega

/-! ## 3. Exact 53 Plonky3 `M1Air` Constraints (`24` Air 0 + `29` Air 1) -/

/-- **Air 0 constraints (`24` constraints `[0, 24)`, exact mirror of `ROLE_CODE` `fn[0]`):**
    - `0..7` (`A_i`): `σ_i · (u_i - (s_i + rc_i)^3)`
    - `8..15` (`B_i`): `τ_i · u_i`
    - `16..23` (`C_j`): `(1 - C) · s'_j - (F · full_j + Pt · part_j + L · lin_j)` -/
def p3d28Air0Constraints (loc nxt : Fin 17 → Fp) (rc : Fin 8 → Fp) (f pt c : Fp) : List Fp :=
  let s : Fin 8 → Fp := fun i => loc ⟨i.val, by omega⟩
  let u : Fin 8 → Fp := fun i => loc ⟨8 + i.val, by omega⟩
  let sn : Fin 8 → Fp := fun i => nxt ⟨i.val, by omega⟩
  let l : Fp := 1 - f - pt - c
  let aCs := (List.finRange 8).map fun i =>
    let sigma := if i.val = 0 then f + pt else f
    let x := s i + rc i
    sigma * (u i - x * x * x)
  let bCs := (List.finRange 8).map fun i =>
    let tau := if i.val = 0 then l
               else if i.val ≤ 4 then pt + l
               else pt + l + c
    tau * u i
  let cCs := (List.finRange 8).map fun j =>
    let full := p3d28MeRow (fun i => u i * u i * (s i + rc i)) j
    let part := p3d28MiRow (fun i => if i.val = 0 then u ⟨0, by decide⟩ * u ⟨0, by decide⟩ * (s ⟨0, by decide⟩ + rc ⟨0, by decide⟩) else s i) j
    let lin  := p3d28MeRow s j
    (1 - c) * sn j - (f * full + pt * part + l * lin)
  aCs ++ bCs ++ cCs

/-- **Air 1 constraints (`29` constraints `[24, 53)`, exact mirror of `ROLE_HEAD` `fn[1]`):**
    - `24..31` (`D_j`): `isTrans · C · (s'_j - w_j)`
    - `32` (`E`): `C · u_4 · (u_4 - 1)`
    - `33..35` (`F0, F1, F2`): `isFirst · (z - 1)`, `isTrans · (z' - (1 - C) · z)`, `C · z · u_4`
    - `36..39` (`G_k`): `isFirst · (s_{4+k} - IV_NF[k])`
    - `40..43` (`H_j`): `C · z · (s_j - NF[j])`
    - `44..47` (`I_j`): `isLast · (s_j - ROOT[j])`
    - `48..52` (`J_i`): `isLast · u_i` -/
def p3d28Air1Constraints (loc nxt : Fin 17 → Fp) (c : Fp) (root nf : Fin 4 → Fp)
    (isFirst isLast isTrans : Fp) : List Fp :=
  let s : Fin 8 → Fp := fun i => loc ⟨i.val, by omega⟩
  let u : Fin 8 → Fp := fun i => loc ⟨8 + i.val, by omega⟩
  let z : Fp := loc ⟨16, by decide⟩
  let sn : Fin 8 → Fp := fun i => nxt ⟨i.val, by omega⟩
  let zn : Fp := nxt ⟨16, by decide⟩
  let u4 : Fp := u ⟨4, by decide⟩
  let dCs := (List.finRange 8).map fun j =>
    let w := if h : j.val < 4 then
      s j + u4 * (u j - s j)
    else
      let j' : Fin 8 := ⟨j.val - 4, by omega⟩
      u j' + u4 * (s j' - u j')
    isTrans * c * (sn j - w)
  let eC  := c * u4 * (u4 - 1)
  let f0C := isFirst * (z - 1)
  let f1C := isTrans * (zn - (1 - c) * z)
  let f2C := c * z * u4
  let gCs := (List.finRange 4).map fun k => isFirst * (s ⟨4 + k.val, by omega⟩ - IV_NF k)
  let hCs := (List.finRange 4).map fun j => c * z * (s ⟨j.val, by omega⟩ - nf j)
  let iCs := (List.finRange 4).map fun j => isLast * (s ⟨j.val, by omega⟩ - root j)
  let jCs := (List.finRange 5).map fun i => isLast * u ⟨i.val, by omega⟩
  dCs ++ [eC, f0C, f1C, f2C] ++ gCs ++ hCs ++ iCs ++ jCs

/-- **Pre-scaled Air 1 constraints (`29` constraints `[24, 53)`, exact deployed `ROLE_HEAD` `fn[1]` form):**
    uses the 4 vanishing-cofactor-scaled basis values `(pm1gh, p1024gh, p1024m1, pm1gh2)` computed
    by `fn[1]` (`pm1gh = M4`, `p1024gh = M4 · isFirst`, `p1024m1 = M4 · isLast`, `pm1gh2 = M4 · isTrans`). -/
def p3d28Air1ConstraintsScaled (loc nxt : Fin 17 → Fp) (c : Fp) (root nf : Fin 4 → Fp)
    (pm1gh p1024gh p1024m1 pm1gh2 : Fp) : List Fp :=
  let s : Fin 8 → Fp := fun i => loc ⟨i.val, by omega⟩
  let u : Fin 8 → Fp := fun i => loc ⟨8 + i.val, by omega⟩
  let z : Fp := loc ⟨16, by decide⟩
  let sn : Fin 8 → Fp := fun i => nxt ⟨i.val, by omega⟩
  let zn : Fp := nxt ⟨16, by decide⟩
  let u4 : Fp := u ⟨4, by decide⟩
  let dCs := (List.finRange 8).map fun j =>
    let w := if h : j.val < 4 then
      s j + u4 * (u j - s j)
    else
      let j' : Fin 8 := ⟨j.val - 4, by omega⟩
      u j' + u4 * (s j' - u j')
    pm1gh2 * c * (sn j - w)
  let eC  := pm1gh * (c * u4 * (u4 - 1))
  let f0C := p1024gh * (z - 1)
  let f1C := pm1gh2 * (zn - (1 - c) * z)
  let f2C := pm1gh * (c * z * u4)
  let gCs := (List.finRange 4).map fun k => p1024gh * (s ⟨4 + k.val, by omega⟩ - IV_NF k)
  let hCs := (List.finRange 4).map fun j => pm1gh * (c * z * (s ⟨j.val, by omega⟩ - nf j))
  let iCs := (List.finRange 4).map fun j => p1024m1 * (s ⟨j.val, by omega⟩ - root j)
  let jCs := (List.finRange 5).map fun i => p1024m1 * u ⟨i.val, by omega⟩
  dCs ++ [eC, f0C, f1C, f2C] ++ gCs ++ hCs ++ iCs ++ jCs

theorem p3d28Air1ConstraintsScaled_eq_map_mul
    (loc nxt : Fin 17 → Fp) (c : Fp) (root nf : Fin 4 → Fp)
    (m4 isFirst isLast isTrans : Fp) :
    p3d28Air1ConstraintsScaled loc nxt c root nf m4 (m4 * isFirst) (m4 * isLast) (m4 * isTrans) =
      (p3d28Air1Constraints loc nxt c root nf isFirst isLast isTrans).map (m4 * ·) := by
  unfold p3d28Air1ConstraintsScaled p3d28Air1Constraints
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, mul_assoc]
  rfl

theorem p3d28Air1ConstraintsScaled_one
    (loc nxt : Fin 17 → Fp) (c : Fp) (root nf : Fin 4 → Fp)
    (isFirst isLast isTrans : Fp) :
    p3d28Air1ConstraintsScaled loc nxt c root nf 1 isFirst isLast isTrans =
      p3d28Air1Constraints loc nxt c root nf isFirst isLast isTrans := by
  have h := p3d28Air1ConstraintsScaled_eq_map_mul loc nxt c root nf 1 isFirst isLast isTrans
  rw [one_mul, one_mul, one_mul] at h
  rw [h]
  simp [one_mul]

theorem p3d28Air0Constraints_length (loc nxt : Fin 17 → Fp) (rc : Fin 8 → Fp) (f pt c : Fp) :
    (p3d28Air0Constraints loc nxt rc f pt c).length = 24 := by
  simp [p3d28Air0Constraints]

theorem p3d28Air1Constraints_length (loc nxt : Fin 17 → Fp) (c : Fp) (root nf : Fin 4 → Fp)
    (isFirst isLast isTrans : Fp) :
    (p3d28Air1Constraints loc nxt c root nf isFirst isLast isTrans).length = 29 := by
  simp [p3d28Air1Constraints]

theorem p3d28Air1ConstraintsScaled_length (loc nxt : Fin 17 → Fp) (c : Fp) (root nf : Fin 4 → Fp)
    (pm1gh p1024gh p1024m1 pm1gh2 : Fp) :
    (p3d28Air1ConstraintsScaled loc nxt c root nf pm1gh p1024gh p1024m1 pm1gh2).length = 29 := by
  simp [p3d28Air1ConstraintsScaled]

/-- Boolean row selectors for row `r : Fin 1024`. -/
def p3d28BoolFirst (r : Fin 1024) : Fp := if r.val = 0 then 1 else 0
def p3d28BoolLast  (r : Fin 1024) : Fp := if r.val = 1023 then 1 else 0
def p3d28BoolTrans (r : Fin 1024) : Fp := if r.val = 1023 then 0 else 1

/-- Complete 53-constraint list at row `r : Fin 1024` (`24` Air 0 ++ `29` Air 1). -/
def p3d28AirConstraints (r : Fin 1024) (loc nxt : Fin 17 → Fp) (root nf : Fin 4 → Fp) : List Fp :=
  p3d28Air0Constraints loc nxt (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val) ++
  p3d28Air1Constraints loc nxt (p3d28PerC r.val) root nf
    (p3d28BoolFirst r) (p3d28BoolLast r) (p3d28BoolTrans r)

theorem p3d28AirConstraints_length (r : Fin 1024) (loc nxt : Fin 17 → Fp) (root nf : Fin 4 → Fp) :
    (p3d28AirConstraints r loc nxt root nf).length = 53 := by
  unfold p3d28AirConstraints
  rw [List.length_append, p3d28Air0Constraints_length, p3d28Air1Constraints_length]

/-- Cyclic next-row shift `r ↦ (r + 1) mod 1024` induced by `ζ ↦ g · ζ` on `H = ⟨g⟩`. -/
def p3d28NextRow (tr : Fin 1024 → Fin 17 → Fp) (r : Fin 1024) : Fin 17 → Fp :=
  tr ⟨(r.val + 1) % 1024, Nat.mod_lt _ (by decide)⟩

/-- Air 0 (`ROLE_CODE`, 24 constraints) satisfaction across all 1,024 rows. -/
def P3D28Air0Satisfied (tr : Fin 1024 → Fin 17 → Fp) : Prop :=
  ∀ r : Fin 1024, ∀ x ∈ p3d28Air0Constraints (tr r) (p3d28NextRow tr r)
    (p3d28PerRC r.val) (p3d28PerF r.val) (p3d28PerPt r.val) (p3d28PerC r.val), x = 0

/-- Air 1 (`ROLE_HEAD`, 29 constraints) satisfaction across all 1,024 rows (boolean selectors). -/
def P3D28Air1Satisfied (tr : Fin 1024 → Fin 17 → Fp) (root nf : Fin 4 → Fp) : Prop :=
  ∀ r : Fin 1024, ∀ x ∈ p3d28Air1Constraints (tr r) (p3d28NextRow tr r) (p3d28PerC r.val) root nf
    (p3d28BoolFirst r) (p3d28BoolLast r) (p3d28BoolTrans r), x = 0

/-- Full 53-constraint satisfaction of `d28-p2-1tx-cap5` (`M1Air`) across all 1,024 rows. -/
def P3D28AirSatisfied (tr : Fin 1024 → Fin 17 → Fp) (root nf : Fin 4 → Fp) : Prop :=
  ∀ r : Fin 1024, ∀ x ∈ p3d28AirConstraints r (tr r) (p3d28NextRow tr r) root nf, x = 0

theorem p3d28AirSatisfied_iff_air0_air1 (tr : Fin 1024 → Fin 17 → Fp) (root nf : Fin 4 → Fp) :
    P3D28AirSatisfied tr root nf ↔ P3D28Air0Satisfied tr ∧ P3D28Air1Satisfied tr root nf := by
  constructor
  · intro h
    refine ⟨fun r x hx => h r x (List.mem_append_left _ hx),
            fun r x hx => h r x (List.mem_append_right _ hx)⟩
  · rintro ⟨h0, h1⟩ r x hx
    rcases List.mem_append.mp hx with hx0 | hx1
    · exact h0 r x hx0
    · exact h1 r x hx1

/-- Exact equivalence between Plonky3's unnormalized domain selectors
    `(S_first(g^r), S_last(g^r), S_trans(g^r))` and `{0, 1}` boolean selectors on every row `r : Fin 1024`. -/
theorem p3d28Air1_domainSel_iff_boolSel (r : Fin 1024) (loc nxt : Fin 17 → Fp) (c : Fp)
    (root nf : Fin 4 → Fp) :
    (∀ x ∈ p3d28Air1Constraints loc nxt c root nf
      (p3d28DomainSelFirst r) (p3d28DomainSelLast r) (p3d28DomainSelTrans r), x = 0) ↔
    (∀ x ∈ p3d28Air1Constraints loc nxt c root nf
      (p3d28BoolFirst r) (p3d28BoolLast r) (p3d28BoolTrans r), x = 0) := by
  have hscale : ∀ (s1 s2 v : Fp), (s1 = 0 ↔ s2 = 0) → (s1 * v = 0 ↔ s2 * v = 0) := by
    intro s1 s2 v hs
    simp only [mul_eq_zero, hs]
  have hF : p3d28DomainSelFirst r = 0 ↔ p3d28BoolFirst r = 0 := by
    unfold p3d28DomainSelFirst p3d28BoolFirst
    by_cases h0 : r.val = 0
    · simp [h0, p3d28_1024_ne_zero, one_ne_zero]
    · simp [h0]
  have hL : p3d28DomainSelLast r = 0 ↔ p3d28BoolLast r = 0 := by
    unfold p3d28DomainSelLast p3d28BoolLast
    by_cases hL' : r.val = 1023
    · simp [hL', p3d28_1024g_ne_zero, one_ne_zero]
    · simp [hL']
  have hT : p3d28DomainSelTrans r = 0 ↔ p3d28BoolTrans r = 0 := by
    unfold p3d28BoolTrans
    by_cases hL' : r.val = 1023
    · have hr : r = ⟨1023, by decide⟩ := Fin.ext hL'
      rw [hr, p3d28DomainSelTrans_last]; simp
    · simp [hL', p3d28DomainSelTrans_ne_zero r hL', one_ne_zero]
  have hmulAssoc : ∀ (a b d : Fp), a * b * d = a * (b * d) := fun a b d => mul_assoc a b d
  unfold p3d28Air1Constraints
  dsimp only
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> intro h x hx
  · rcases hx with (((((⟨j, hj, rfl⟩ | (rfl | rfl | rfl | rfl)) | ⟨k, hk, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, hi, rfl⟩)
    · rw [hmulAssoc]; exact (hscale _ _ _ hT).mp (by rw [← hmulAssoc]; exact h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩))))))
    · exact h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))
    · exact (hscale _ _ _ hF).mp (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact (hscale _ _ _ hT).mp (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · exact (hscale _ _ _ hF).mp (h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩)))))
    · exact h _ (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
    · exact (hscale _ _ _ hL).mp (h _ (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
    · exact (hscale _ _ _ hL).mp (h _ (Or.inr ⟨i, hi, rfl⟩))
  · rcases hx with (((((⟨j, hj, rfl⟩ | (rfl | rfl | rfl | rfl)) | ⟨k, hk, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨i, hi, rfl⟩)
    · rw [hmulAssoc]; exact (hscale _ _ _ hT).mpr (by rw [← hmulAssoc]; exact h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, hj, rfl⟩))))))
    · exact h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))
    · exact (hscale _ _ _ hF).mpr (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))))
    · exact (hscale _ _ _ hT).mpr (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    · exact h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    · exact (hscale _ _ _ hF).mpr (h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩)))))
    · exact h _ (Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
    · exact (hscale _ _ _ hL).mpr (h _ (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
    · exact (hscale _ _ _ hL).mpr (h _ (Or.inr ⟨i, hi, rfl⟩))

/-! ## 4. Unconditional Soundness (`AIR ⇒ M1Valid`, Zero Gaps!) -/

private def rowState (tr : Fin 1024 → Fin 17 → Fp) (r : Fin 1024) : Fin 8 → Fp :=
  fun i => tr r ⟨i.val, by omega⟩

private def rowAux (tr : Fin 1024 → Fin 17 → Fp) (r : Fin 1024) : Fin 8 → Fp :=
  fun i => tr r ⟨8 + i.val, by omega⟩

private theorem air0_A_zero {tr : Fin 1024 → Fin 17 → Fp} (h0 : P3D28Air0Satisfied tr)
    (r : Fin 1024) (i : Fin 8) :
    (if i.val = 0 then p3d28PerF r.val + p3d28PerPt r.val else p3d28PerF r.val) *
      (rowAux tr r i - (rowState tr r i + p3d28PerRC r.val i) * (rowState tr r i + p3d28PerRC r.val i) * (rowState tr r i + p3d28PerRC r.val i)) = 0 :=
  h0 r _ (by
    unfold p3d28Air0Constraints
    apply List.mem_append_left; apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩)

private theorem air0_B_zero {tr : Fin 1024 → Fin 17 → Fp} (h0 : P3D28Air0Satisfied tr)
    (r : Fin 1024) (i : Fin 8) :
    (if i.val = 0 then p3d28PerL r.val
     else if i.val ≤ 4 then p3d28PerPt r.val + p3d28PerL r.val
     else p3d28PerPt r.val + p3d28PerL r.val + p3d28PerC r.val) * rowAux tr r i = 0 :=
  h0 r _ (by
    unfold p3d28Air0Constraints
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩)

private theorem air0_C_zero {tr : Fin 1024 → Fin 17 → Fp} (h0 : P3D28Air0Satisfied tr)
    (r : Fin 1024) (j : Fin 8) :
    (1 - p3d28PerC r.val) * p3d28NextRow tr r ⟨j.val, by omega⟩ -
      (p3d28PerF r.val * p3d28MeRow (fun i => rowAux tr r i * rowAux tr r i * (rowState tr r i + p3d28PerRC r.val i)) j +
       p3d28PerPt r.val * p3d28MiRow (fun i => if i.val = 0 then rowAux tr r ⟨0, by decide⟩ * rowAux tr r ⟨0, by decide⟩ * (rowState tr r ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) else rowState tr r i) j +
       p3d28PerL r.val * p3d28MeRow (rowState tr r) j) = 0 :=
  h0 r _ (by
    unfold p3d28Air0Constraints
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)

/-- Helper: at row `32 * k + t` (`t < 31`), `p3d28NextRow` is simply row `32 * k + (t + 1)`. -/
private theorem nextRow_in_slot (tr : Fin 1024 → Fin 17 → Fp) (k : Fin 32) (t : Nat) (ht : t < 31) :
    p3d28NextRow tr ⟨32 * k.val + t, by omega⟩ = tr ⟨32 * k.val + (t + 1), by omega⟩ := by
  unfold p3d28NextRow
  congr 1; apply Fin.ext; dsimp only
  have hlt : 32 * k.val + t + 1 < 1024 := by omega
  rw [Nat.mod_eq_of_lt hlt]; omega

private theorem cube_mul_cube_mul_eq_sbox7 (x : Fp) :
    (x * x * x) * (x * x * x) * x = sbox7 x := by
  have h := cube_sq_mul_eq_sbox7 x
  simpa [mul_assoc] using h

/-- **Slot Poseidon2 Soundness Lemma:**
    For every slot `k : Fin 32`, Air 0 on rows `32*k .. 32*k + 30` forces row `32*k + 31`'s
    8-lane state to equal `poseidon2Perm (rowState tr (32*k))`! -/
theorem p3d28_slot_poseidon2 {tr : Fin 1024 → Fin 17 → Fp} (h0 : P3D28Air0Satisfied tr) (k : Fin 32) :
    rowState tr ⟨32 * k.val + 31, by omega⟩ = poseidon2Perm (rowState tr ⟨32 * k.val, by omega⟩) := by
  have hmod : ∀ t, t < 32 → (32 * k.val + t) % 32 = t := fun t ht => by omega
  -- Step 0 (t = 0): L = 1, F = Pt = C = 0 => s(1) = me (s(0))
  have hs1 : rowState tr ⟨32 * k.val + 1, by omega⟩ = me (rowState tr ⟨32 * k.val, by omega⟩) := by
    funext j
    have hC := air0_C_zero h0 ⟨32 * k.val, by omega⟩ j
    have hmod0 : (32 * k.val) % 32 = 0 := by omega
    have hF0 : p3d28PerF (32 * k.val) = 0 := by simp [p3d28PerF, hmod0]
    have hPt0 : p3d28PerPt (32 * k.val) = 0 := by simp [p3d28PerPt, hmod0]
    have hC0 : p3d28PerC (32 * k.val) = 0 := by simp [p3d28PerC, hmod0]
    have hL0 : p3d28PerL (32 * k.val) = 1 := by unfold p3d28PerL; rw [hF0, hPt0, hC0]; decide
    dsimp only at hC
    rw [hF0, hPt0, hC0, hL0, sub_zero, one_mul, zero_mul, zero_mul, zero_add, zero_add, one_mul] at hC
    have hnxt := nextRow_in_slot tr k 0 (by decide)
    simp only [Nat.add_zero] at hnxt
    rw [hnxt, p3d28MeRow_eq_me] at hC
    exact sub_eq_zero.mp hC
  -- Full-round step lemma for t ∈ 1..4 (RC_INIT[t-1]) and t ∈ 27..30 (RC_FINAL[t-27])
  have hFullStep : ∀ (t : Nat) (ht : (1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30)),
      rowState tr ⟨32 * k.val + (t + 1), by omega⟩ =
        externalRound (if 1 ≤ t ∧ t ≤ 4 then RC_INIT.getD (t - 1) #[] else RC_FINAL.getD (t - 27) #[])
          (rowState tr ⟨32 * k.val + t, by omega⟩) := by
    intro t ht
    have ht32 : t < 32 := by omega
    have hmt : (32 * k.val + t) % 32 = t := hmod t ht32
    have hFt : p3d28PerF (32 * k.val + t) = 1 := by simp [p3d28PerF, hmt, ht]
    have hPtt : p3d28PerPt (32 * k.val + t) = 0 := by
      unfold p3d28PerPt; rw [hmt]; simp [show ¬ (5 ≤ t ∧ t ≤ 26) by omega]
    have hCt : p3d28PerC (32 * k.val + t) = 0 := by
      unfold p3d28PerC; rw [hmt]; simp [show t ≠ 31 by omega]
    have hLt : p3d28PerL (32 * k.val + t) = 0 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
    have hu : ∀ i : Fin 8, rowAux tr ⟨32 * k.val + t, by omega⟩ i =
        (rowState tr ⟨32 * k.val + t, by omega⟩ i + p3d28PerRC (32 * k.val + t) i) *
        (rowState tr ⟨32 * k.val + t, by omega⟩ i + p3d28PerRC (32 * k.val + t) i) *
        (rowState tr ⟨32 * k.val + t, by omega⟩ i + p3d28PerRC (32 * k.val + t) i) := fun i => by
      have hA := air0_A_zero h0 ⟨32 * k.val + t, by omega⟩ i
      dsimp only at hA
      rw [hFt, hPtt, add_zero] at hA
      have hsig : (if i.val = 0 then (1 : Fp) else 1) = 1 := by split <;> rfl
      rw [hsig, one_mul] at hA
      exact sub_eq_zero.mp hA
    funext j
    have hC := air0_C_zero h0 ⟨32 * k.val + t, by omega⟩ j
    dsimp only at hC
    rw [hFt, hPtt, hCt, hLt, sub_zero, one_mul, one_mul, zero_mul, zero_mul, add_zero, add_zero,
        nextRow_in_slot tr k t (by omega), p3d28MeRow_eq_me] at hC
    have heq := sub_eq_zero.mp hC
    change tr ⟨32 * k.val + (t + 1), by omega⟩ ⟨j.val, by omega⟩ = _
    rw [heq]; unfold externalRound
    apply congrArg (fun f => me f j)
    funext i
    rw [hu i, cube_mul_cube_mul_eq_sbox7]
    congr 1; congr 1
    unfold p3d28PerRC; rw [hmt]
    rcases ht with h1 | h2
    · simp only [h1, and_self, ↓reduceIte]
    · simp only [show ¬ (1 ≤ t ∧ t ≤ 4) by omega, show ¬ (5 ≤ t ∧ t ≤ 26) by omega, h2, and_self, ↓reduceIte]
  -- Initial 4 full rounds: t = 1, 2, 3, 4
  have hs2 : rowState tr ⟨32 * k.val + 2, by omega⟩ =
      externalRound (RC_INIT.getD 0 #[]) (rowState tr ⟨32 * k.val + 1, by omega⟩) := by
    simpa using hFullStep 1 (Or.inl ⟨by decide, by decide⟩)
  have hs3 : rowState tr ⟨32 * k.val + 3, by omega⟩ =
      externalRound (RC_INIT.getD 1 #[]) (rowState tr ⟨32 * k.val + 2, by omega⟩) := by
    simpa using hFullStep 2 (Or.inl ⟨by decide, by decide⟩)
  have hs4 : rowState tr ⟨32 * k.val + 4, by omega⟩ =
      externalRound (RC_INIT.getD 2 #[]) (rowState tr ⟨32 * k.val + 3, by omega⟩) := by
    simpa using hFullStep 3 (Or.inl ⟨by decide, by decide⟩)
  have hs5 : rowState tr ⟨32 * k.val + 5, by omega⟩ =
      externalRound (RC_INIT.getD 3 #[]) (rowState tr ⟨32 * k.val + 4, by omega⟩) := by
    simpa using hFullStep 4 (Or.inl ⟨by decide, by decide⟩)
  -- Internal 22 partial rounds: t = 5 + m (m = 0..21)
  have hPartStep : ∀ (m : Nat) (hm : m < 22),
      rowState tr ⟨32 * k.val + (5 + m + 1), by omega⟩ =
        internalRound (RC_INT.getD m 0) (rowState tr ⟨32 * k.val + (5 + m), by omega⟩) := by
    intro m hm
    let t := 5 + m
    have hmt : (32 * k.val + t) % 32 = t := hmod t (by omega)
    have hFt : p3d28PerF (32 * k.val + t) = 0 := by
      unfold p3d28PerF; rw [hmt]; simp [show ¬ ((1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30)) by omega]
    have hPtt : p3d28PerPt (32 * k.val + t) = 1 := by
      unfold p3d28PerPt; rw [hmt]; simp [show 5 ≤ t ∧ t ≤ 26 by omega]
    have hCt : p3d28PerC (32 * k.val + t) = 0 := by
      unfold p3d28PerC; rw [hmt]; simp [show t ≠ 31 by omega]
    have hLt : p3d28PerL (32 * k.val + t) = 0 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
    have hrc0 : p3d28PerRC (32 * k.val + t) ⟨0, by decide⟩ = RC_INT.getD m 0 := by
      unfold p3d28PerRC; rw [hmt]
      simp only [show ¬ (1 ≤ t ∧ t ≤ 4) by omega, show 5 ≤ t ∧ t ≤ 26 by omega,
                 ↓reduceIte, show t - 5 = m by omega, and_self]
    have hu0 : rowAux tr ⟨32 * k.val + t, by omega⟩ ⟨0, by decide⟩ =
        (rowState tr ⟨32 * k.val + t, by omega⟩ ⟨0, by decide⟩ + RC_INT.getD m 0) *
        (rowState tr ⟨32 * k.val + t, by omega⟩ ⟨0, by decide⟩ + RC_INT.getD m 0) *
        (rowState tr ⟨32 * k.val + t, by omega⟩ ⟨0, by decide⟩ + RC_INT.getD m 0) := by
      have hA := air0_A_zero h0 ⟨32 * k.val + t, by omega⟩ ⟨0, by decide⟩
      dsimp only at hA
      simp only [hFt, hPtt, zero_add, ↓reduceIte, one_mul, hrc0] at hA
      exact sub_eq_zero.mp hA
    funext j
    have hC := air0_C_zero h0 ⟨32 * k.val + t, by omega⟩ j
    dsimp only at hC
    rw [hFt, hPtt, hCt, hLt, sub_zero, one_mul, zero_mul, one_mul, zero_mul, zero_add, add_zero,
        nextRow_in_slot tr k t (by omega), p3d28MiRow_eq_mi] at hC
    have heq := sub_eq_zero.mp hC
    change tr ⟨32 * k.val + (5 + m + 1), by omega⟩ ⟨j.val, by omega⟩ = _
    rw [heq]; unfold internalRound
    apply congrArg (fun f => mi f j)
    funext i
    split
    · rw [hu0, hrc0, cube_mul_cube_mul_eq_sbox7]
    · rfl
  have hIntFold : ∀ m (hm : m ≤ 22),
      rowState tr ⟨32 * k.val + (5 + m), by omega⟩ =
        (List.range m).foldl (fun st rIdx => internalRound (RC_INT.getD rIdx 0) st)
          (rowState tr ⟨32 * k.val + 5, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      exact hPartStep m (by omega)
  have hs27 : rowState tr ⟨32 * k.val + 27, by omega⟩ =
      internalRounds22 (rowState tr ⟨32 * k.val + 5, by omega⟩) :=
    hIntFold 22 (Nat.le_refl 22)
  -- Final 4 full rounds: t = 27, 28, 29, 30
  have hs28 : rowState tr ⟨32 * k.val + 28, by omega⟩ =
      externalRound (RC_FINAL.getD 0 #[]) (rowState tr ⟨32 * k.val + 27, by omega⟩) := by
    simpa using hFullStep 27 (Or.inr ⟨by decide, by decide⟩)
  have hs29 : rowState tr ⟨32 * k.val + 29, by omega⟩ =
      externalRound (RC_FINAL.getD 1 #[]) (rowState tr ⟨32 * k.val + 28, by omega⟩) := by
    simpa using hFullStep 28 (Or.inr ⟨by decide, by decide⟩)
  have hs30 : rowState tr ⟨32 * k.val + 30, by omega⟩ =
      externalRound (RC_FINAL.getD 2 #[]) (rowState tr ⟨32 * k.val + 29, by omega⟩) := by
    simpa using hFullStep 29 (Or.inr ⟨by decide, by decide⟩)
  have hs31 : rowState tr ⟨32 * k.val + 31, by omega⟩ =
      externalRound (RC_FINAL.getD 3 #[]) (rowState tr ⟨32 * k.val + 30, by omega⟩) := by
    simpa using hFullStep 30 (Or.inr ⟨by decide, by decide⟩)
  rw [hs31, hs30, hs29, hs28, hs27, hs5, hs4, hs3, hs2, hs1]
  rfl

-- Clean Air 1 constraint extractors
private theorem air1_D_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) (j : Fin 8) :
    p3d28BoolTrans r * p3d28PerC r.val *
      (p3d28NextRow tr r ⟨j.val, by omega⟩ -
        (if h : j.val < 4 then
           rowState tr r j + rowAux tr r ⟨4, by decide⟩ * (rowAux tr r j - rowState tr r j)
         else
           let j' : Fin 8 := ⟨j.val - 4, by omega⟩
           rowAux tr r j' + rowAux tr r ⟨4, by decide⟩ * (rowState tr r j' - rowAux tr r j'))) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    repeat apply List.mem_append_left
    exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)

private theorem air1_E_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) :
    p3d28PerC r.val * rowAux tr r ⟨4, by decide⟩ * (rowAux tr r ⟨4, by decide⟩ - 1) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_cons_self ..)

private theorem air1_F0_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) :
    p3d28BoolFirst r * (tr r ⟨16, by decide⟩ - 1) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..))

private theorem air1_F1_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) :
    p3d28BoolTrans r * (p3d28NextRow tr r ⟨16, by decide⟩ - (1 - p3d28PerC r.val) * tr r ⟨16, by decide⟩) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private theorem air1_F2_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) :
    p3d28PerC r.val * tr r ⟨16, by decide⟩ * rowAux tr r ⟨4, by decide⟩ = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

private theorem air1_G_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) (k : Fin 4) :
    p3d28BoolFirst r * (rowState tr r ⟨4 + k.val, by omega⟩ - IV_NF k) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨k, mem_finRange k, rfl⟩)

private theorem air1_H_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) (j : Fin 4) :
    p3d28PerC r.val * tr r ⟨16, by decide⟩ * (rowState tr r ⟨j.val, by omega⟩ - nf j) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)

private theorem air1_I_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) (j : Fin 4) :
    p3d28BoolLast r * (rowState tr r ⟨j.val, by omega⟩ - root j) = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩)

private theorem air1_J_zero {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) (i : Fin 5) :
    p3d28BoolLast r * rowAux tr r ⟨i.val, by omega⟩ = 0 :=
  h1 r _ (by
    unfold p3d28Air1Constraints
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩)

/-- **Slot-0 Indicator Uniqueness (`z = 1` iff `r < 32`, else `0`):** -/
theorem p3d28_z_eq {tr : Fin 1024 → Fin 17 → Fp} {root nf : Fin 4 → Fp}
    (h1 : P3D28Air1Satisfied tr root nf) (r : Fin 1024) :
    tr r ⟨16, by decide⟩ = if r.val < 32 then 1 else 0 := by
  rcases r with ⟨rv, hrv⟩
  induction rv with
  | zero =>
    have hf0 := air1_F0_zero h1 ⟨0, by decide⟩
    simp only [p3d28BoolFirst, ↓reduceIte, one_mul] at hf0
    exact sub_eq_zero.mp hf0
  | succ m ih =>
    have hprev := ih (by omega)
    have hf1 := air1_F1_zero h1 ⟨m, by omega⟩
    have hne : m ≠ 1023 := by omega
    have htr : p3d28BoolTrans ⟨m, by omega⟩ = 1 := by simp [p3d28BoolTrans, hne]
    have hnxt : p3d28NextRow tr ⟨m, by omega⟩ = tr ⟨m + 1, hrv⟩ := by
      unfold p3d28NextRow; congr 1; apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt hrv
    rw [htr, one_mul, hnxt] at hf1
    have heq := sub_eq_zero.mp hf1
    rw [heq, hprev]
    by_cases hm31 : m < 31
    · have hc : p3d28PerC m = 0 := by simp [p3d28PerC, show m % 32 ≠ 31 by omega]
      simp [hc, show m < 32 by omega, show m + 1 < 32 by omega, sub_zero, one_mul]
    · by_cases hmEq : m = 31
      · subst hmEq
        have hc : p3d28PerC 31 = 1 := by decide
        simp [hc, sub_self, zero_mul]
      · simp [show ¬ (m < 32) by omega, show ¬ (m + 1 < 32) by omega, mul_zero]

/-- **Unconditional Layer 3 Soundness Theorem for `d28-p2-1tx-cap5` (`AIR ⇒ M1Valid`):**
    Any `1,024 × 17` trace `tr` satisfying all 53 constraints of `d28-p2-1tx-cap5` for `(root, nf)`
    unconditionally implies `Air.PrivateSpendM1.M1Valid root nf` (valid depth-30 Poseidon2-Gl-8
    Merkle membership + nullifier binding)! -/
theorem p3d28_air_sound (root nf : Fin 4 → Fp) (tr : Fin 1024 → Fin 17 → Fp)
    (hsat : P3D28AirSatisfied tr root nf) :
    M1Valid root nf := by
  obtain ⟨h0, h1⟩ := (p3d28AirSatisfied_iff_air0_air1 tr root nf).mp hsat
  -- Extract witness (nk, rBlind, bits, sibs) directly from trace cells
  let nk : Fin 4 → Fp := fun j => rowState tr ⟨0, by decide⟩ ⟨j.val, by omega⟩
  let rBlind : Fin 4 → Fp := fun j => rowAux tr ⟨31, by decide⟩ ⟨j.val, by omega⟩
  let bits : Fin 30 → Bool := fun k => rowAux tr ⟨32 * (k.val + 1) + 31, by omega⟩ ⟨4, by decide⟩ == 1
  let sibs : Fin 30 → Fin 4 → Fp := fun k j => rowAux tr ⟨32 * (k.val + 1) + 31, by omega⟩ ⟨j.val, by omega⟩
  refine ⟨nk, rBlind, bits, sibs, ?_, ?_⟩
  · -- 1. Nullifier binding: `nf = trunc4 (poseidon2Perm (concat4 nk IV_NF))`
    have hs0 : rowState tr ⟨0, by decide⟩ = concat4 nk IV_NF := by
      funext i
      unfold concat4
      by_cases hi : i.val < 4
      · simp [hi, nk]
      · simp only [hi, dite_false]
        have hG := air1_G_zero h1 ⟨0, by decide⟩ ⟨i.val - 4, by omega⟩
        simp only [p3d28BoolFirst, ↓reduceIte, one_mul] at hG
        have heq := sub_eq_zero.mp hG
        have hfin : (⟨4 + (i.val - 4), by omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
        rwa [hfin] at heq
    have hp0 := p3d28_slot_poseidon2 h0 ⟨0, by decide⟩
    simp only [Nat.mul_zero, Nat.zero_add, hs0] at hp0
    funext j
    have hH := air1_H_zero h1 ⟨31, by decide⟩ j
    have hz31 := p3d28_z_eq h1 ⟨31, by decide⟩
    have hc31 : p3d28PerC 31 = 1 := by decide
    simp only [hc31, hz31, show (31 : Nat) < 32 by decide, ↓reduceIte, one_mul] at hH
    have heq := sub_eq_zero.mp hH
    unfold trunc4
    rw [← hp0]
    exact heq.symm
  · -- 2. Slot-to-slot connector transition for k = 0..30
    have hConn : ∀ (k : Nat) (hk : k < 31),
        let rC : Fin 1024 := ⟨32 * k + 31, by omega⟩
        let u4 := rowAux tr rC ⟨4, by decide⟩
        (u4 = 0 ∨ u4 = 1) ∧
        rowState tr ⟨32 * (k + 1), by omega⟩ =
          swap4 (u4 == 1) (trunc4 (rowState tr rC)) (fun j => rowAux tr rC ⟨j.val, by omega⟩) := by
      intro k hk
      let rC : Fin 1024 := ⟨32 * k + 31, by omega⟩
      have hC1 : p3d28PerC rC.val = 1 := by simp [p3d28PerC, rC, show (32 * k + 31) % 32 = 31 by omega]
      have hT1 : p3d28BoolTrans rC = 1 := by simp [p3d28BoolTrans, rC, show 32 * k + 31 ≠ 1023 by omega]
      have hE := air1_E_zero h1 rC
      rw [hC1, one_mul] at hE
      have hbool : rowAux tr rC ⟨4, by decide⟩ = 0 ∨ rowAux tr rC ⟨4, by decide⟩ = 1 :=
        (bool_constraint_iff _).mp hE
      refine ⟨hbool, ?_⟩
      funext j
      have hD := air1_D_zero h1 rC j
      have hnxt : p3d28NextRow tr rC = tr ⟨32 * (k + 1), by omega⟩ := by
        unfold p3d28NextRow
        congr 1; apply Fin.ext; dsimp only [rC]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hT1, hC1, one_mul, one_mul, hnxt] at hD
      have heq := sub_eq_zero.mp hD
      change tr ⟨32 * (k + 1), by omega⟩ ⟨j.val, by omega⟩ = _
      rw [heq]
      rcases hbool with hb0 | hb1
      · rw [hb0]
        have hbf : ((0 : Fp) == 1) = false := by decide
        simp only [hbf, swap4, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, concat4, trunc4]
        by_cases hj : j.val < 4 <;> simp [hj, rC]
      · rw [hb1]
        have hbt : ((1 : Fp) == 1) = true := by decide
        simp only [hbt, swap4, ↓reduceIte, one_mul, concat4, trunc4]
        by_cases hj : j.val < 4
        · simp only [hj, ↓reduceDIte]
          rw [add_comm, sub_add_cancel]
        · simp only [hj, ↓reduceDIte]
          rw [add_comm, sub_add_cancel]
    -- Slot 0 → Slot 1: u4(31) = 0, s(32) = concat4 nf rBlind, trunc4(s(63)) = compressH nf rBlind
    have hu4_31 : rowAux tr ⟨31, by decide⟩ ⟨4, by decide⟩ = 0 := by
      have hf2 := air1_F2_zero h1 ⟨31, by decide⟩
      have hz31 := p3d28_z_eq h1 ⟨31, by decide⟩
      have hc31 : p3d28PerC 31 = 1 := by decide
      simp only [hc31, hz31, show (31 : Nat) < 32 by decide, ↓reduceIte, one_mul] at hf2
      exact hf2
    have hnf_s31 : trunc4 (rowState tr ⟨31, by decide⟩) = nf := by
      funext j
      have hH := air1_H_zero h1 ⟨31, by decide⟩ j
      have hz31 := p3d28_z_eq h1 ⟨31, by decide⟩
      have hc31 : p3d28PerC 31 = 1 := by decide
      simp only [hc31, hz31, show (31 : Nat) < 32 by decide, ↓reduceIte, one_mul] at hH
      exact sub_eq_zero.mp hH
    have hs32 : rowState tr ⟨32, by decide⟩ = concat4 nf rBlind := by
      have hc0 := (hConn 0 (by decide)).2
      simp only [Nat.mul_zero, Nat.zero_add] at hc0
      rw [hu4_31, hnf_s31] at hc0
      have hbf : ((0 : Fp) == 1) = false := by decide
      rw [hbf] at hc0
      exact hc0
    -- Induction on Merkle depth m = 0..30: trunc4(rowState tr (32*(m+1) + 31)) = merkleClimb leaf bits sibs m
    have hClimb : ∀ (m : Nat) (hm : m ≤ 30),
        trunc4 (rowState tr ⟨32 * (m + 1) + 31, by omega⟩) =
          merkleClimb (compressH nf rBlind) bits sibs m hm := by
      intro m
      induction m with
      | zero =>
        intro _
        have hp1 := p3d28_slot_poseidon2 h0 ⟨1, by decide⟩
        simp only [Nat.mul_one] at hp1
        rw [hp1, hs32]; rfl
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hcm := (hConn (m + 1) (by omega)).2
        have hpm := p3d28_slot_poseidon2 h0 ⟨m + 2, by omega⟩
        dsimp only at hpm hcm
        rw [hpm, hcm, hprev]
        rfl
    have h30 := hClimb 30 (Nat.le_refl 30)
    rw [← h30]
    funext j
    have hI := air1_I_zero h1 ⟨1023, by decide⟩ j
    simp only [p3d28BoolLast, ↓reduceIte, one_mul] at hI
    exact sub_eq_zero.mp hI

/-- **Hardcoded-`ROOT_T0` Layer 3 Soundness Corollary for Shipped `d28-p2-1tx-cap5`:** -/
theorem p3d28_air_sound_t0 (nf : Fin 4 → Fp) (tr : Fin 1024 → Fin 17 → Fp)
    (hsat : P3D28AirSatisfied tr ROOT_T0 nf) :
    M1Valid ROOT_T0 nf :=
  p3d28_air_sound ROOT_T0 nf tr hsat

/-! ## 5. Completeness (`M1 ⇒ AIR`) & Zero-Free-Cells Uniqueness (`17,408` Cells) -/

/-- State sequence `s(t)` (`t = 0..31`) inside a single 32-row Poseidon2 slot starting from `sIn`. -/
def p3d28SlotState (sIn : Fin 8 → Fp) (t : Nat) : Fin 8 → Fp :=
  let s1 := me sIn
  let s2 := externalRound (RC_INIT.getD 0 #[]) s1
  let s3 := externalRound (RC_INIT.getD 1 #[]) s2
  let s4 := externalRound (RC_INIT.getD 2 #[]) s3
  let s5 := externalRound (RC_INIT.getD 3 #[]) s4
  if t = 0 then sIn
  else if t = 1 then s1
  else if t = 2 then s2
  else if t = 3 then s3
  else if t = 4 then s4
  else if t ≤ 27 then
    (List.range (t - 5)).foldl (fun st rIdx => internalRound (RC_INT.getD rIdx 0) st) s5
  else if t = 28 then externalRound (RC_FINAL.getD 0 #[]) (internalRounds22 s5)
  else if t = 29 then externalRound (RC_FINAL.getD 1 #[]) (externalRound (RC_FINAL.getD 0 #[]) (internalRounds22 s5))
  else if t = 30 then externalRound (RC_FINAL.getD 2 #[]) (externalRound (RC_FINAL.getD 1 #[]) (externalRound (RC_FINAL.getD 0 #[]) (internalRounds22 s5)))
  else poseidon2Perm sIn

/-- Input 8-lane state of slot `k : Fin 32` for an M1 witness `(nk, rBlind, bits, sibs)`. -/
def p3d28WitnessSlotIn (nk rBlind : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (k : Fin 32) : Fin 8 → Fp :=
  let nf := trunc4 (poseidon2Perm (concat4 nk IV_NF))
  if k.val = 0 then concat4 nk IV_NF
  else if k.val = 1 then concat4 nf rBlind
  else
    have hk : k.val - 2 < 30 := by have := k.isLt; omega
    swap4 (bits ⟨k.val - 2, hk⟩)
      (merkleClimb (compressH nf rBlind) bits sibs (k.val - 2) (by omega))
      (sibs ⟨k.val - 2, hk⟩)

/-- Connector row (`t = 31`) auxiliary columns `u[0..7]` for slot `k : Fin 32`. -/
def p3d28WitnessConnAux (rBlind : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp)
    (k : Fin 32) : Fin 8 → Fp :=
  if k.val = 0 then
    fun i => if h : i.val < 4 then rBlind ⟨i.val, h⟩ else 0
  else if hk : k.val ≤ 30 then
    fun i =>
      if h : i.val < 4 then sibs ⟨k.val - 1, by omega⟩ ⟨i.val, h⟩
      else if i.val = 4 then ofBool (bits ⟨k.val - 1, by omega⟩)
      else 0
  else fun _ => 0

/-- Constructive `1,024 × 17` (`17,408`-cell) trace builder for `d28-p2-1tx-cap5`. -/
def buildP3D28Trace (nk rBlind : Fin 4 → Fp) (bits : Fin 30 → Bool) (sibs : Fin 30 → Fin 4 → Fp) :
    Fin 1024 → Fin 17 → Fp := fun r c =>
  let k : Fin 32 := ⟨r.val / 32, by have := r.isLt; omega⟩
  let t : Nat := r.val % 32
  let sIn := p3d28WitnessSlotIn nk rBlind bits sibs k
  let st := p3d28SlotState sIn t
  let rc := p3d28PerRC t
  if h0 : c.val < 8 then
    st ⟨c.val, h0⟩
  else if h1 : c.val < 16 then
    let i : Fin 8 := ⟨c.val - 8, by omega⟩
    if (1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30) then
      let x := st i + rc i
      x * x * x
    else if 5 ≤ t ∧ t ≤ 26 then
      if i.val = 0 then
        let x := st ⟨0, by decide⟩ + rc ⟨0, by decide⟩
        x * x * x
      else 0
    else if t = 31 then
      p3d28WitnessConnAux rBlind bits sibs k i
    else 0
  else
    if k.val = 0 then 1 else 0

private theorem p3d28SlotState_step (sIn : Fin 8 → Fp) (t : Nat) (ht : t < 31) :
    p3d28SlotState sIn (t + 1) =
      if t = 0 then me (p3d28SlotState sIn 0)
      else if (1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30) then
        externalRound (if 1 ≤ t ∧ t ≤ 4 then RC_INIT.getD (t - 1) #[] else RC_FINAL.getD (t - 27) #[])
          (p3d28SlotState sIn t)
      else
        internalRound (RC_INT.getD (t - 5) 0) (p3d28SlotState sIn t) := by
  by_cases h0 : t = 0
  · subst h0; simp [p3d28SlotState]
  · by_cases h14 : 1 ≤ t ∧ t ≤ 4
    · have hc : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;> simp [p3d28SlotState]
    · by_cases h526 : 5 ≤ t ∧ t ≤ 26
      · simp only [h0, show ¬ ((1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30)) by omega, ↓reduceIte]
        unfold p3d28SlotState
        simp only [show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega,
                   show t ≠ 4 by omega, show t ≤ 27 by omega,
                   show t + 1 ≠ 0 by omega, show t + 1 ≠ 1 by omega, show t + 1 ≠ 2 by omega,
                   show t + 1 ≠ 3 by omega, show t + 1 ≠ 4 by omega, show t + 1 ≤ 27 by omega,
                   ↓reduceIte, show t + 1 - 5 = (t - 5) + 1 by omega,
                   List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      · have hc : t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · simp [p3d28SlotState, internalRounds22]
        · simp [p3d28SlotState]
        · simp [p3d28SlotState]
        · simp [p3d28SlotState, poseidon2Perm]

private theorem merkleClimb_congr {leaf : Fin 4 → Fp} {bits : Fin 30 → Bool} {sibs : Fin 30 → Fin 4 → Fp}
    {k1 k2 : Nat} (h1 : k1 ≤ 30) (h2 : k2 ≤ 30) (heq : k1 = k2) :
    merkleClimb leaf bits sibs k1 h1 = merkleClimb leaf bits sibs k2 h2 := by
  subst heq; rfl

/-- **Completeness Theorem for `d28-p2-1tx-cap5` (`M1 ⇒ AIR`):**
    Every valid M1 witness `(nk, rBlind, bits, sibs)` satisfying `M1Relation root nf nk rBlind bits sibs`
    constructively produces `buildP3D28Trace nk rBlind bits sibs` satisfying ALL 53 constraints
    across ALL 1,024 rows! -/
theorem p3d28_air_complete (root nf nk rBlind : Fin 4 → Fp) (bits : Fin 30 → Bool)
    (sibs : Fin 30 → Fin 4 → Fp) (hrel : M1Relation root nf nk rBlind bits sibs) :
    P3D28AirSatisfied (buildP3D28Trace nk rBlind bits sibs) root nf := by
  rcases hrel with ⟨hnf, hroot⟩
  let tr := buildP3D28Trace nk rBlind bits sibs
  change P3D28AirSatisfied tr root nf
  have hS : ∀ (r : Fin 1024) (i : Fin 8),
      tr r ⟨i.val, by omega⟩ =
        p3d28SlotState (p3d28WitnessSlotIn nk rBlind bits sibs ⟨r.val / 32, by omega⟩) (r.val % 32) i := by
    intro r i; unfold tr buildP3D28Trace; simp [i.isLt]
  have hZ : ∀ r : Fin 1024, tr r ⟨16, by decide⟩ = if r.val < 32 then 1 else 0 := by
    intro r; unfold tr buildP3D28Trace
    simp only [show ¬ ((16 : Nat) < 8) by decide, show ¬ ((16 : Nat) < 16) by decide, ↓reduceDIte]
    have hiff : r.val / 32 = 0 ↔ r.val < 32 := by omega
    by_cases h : r.val < 32
    · simp [h, hiff.mpr h]
    · simp [h, show r.val / 32 ≠ 0 by omega]
  rw [p3d28AirSatisfied_iff_air0_air1]
  constructor
  · -- Air 0 completeness
    intro r x hx
    let k : Fin 32 := ⟨r.val / 32, by omega⟩
    let t : Nat := r.val % 32
    let sIn := p3d28WitnessSlotIn nk rBlind bits sibs k
    have ht32 : t < 32 := Nat.mod_lt _ (by decide)
    have hrcMod : p3d28PerRC (r.val % 32) = p3d28PerRC r.val := by
      unfold p3d28PerRC; simp only [Nat.mod_mod]
    unfold p3d28Air0Constraints at hx
    dsimp only at hx
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩
    · -- A_i
      by_cases hFull : (1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) ∨ (27 ≤ r.val % 32 ∧ r.val % 32 ≤ 30)
      · have hU : tr r ⟨8 + i.val, by omega⟩ =
            (p3d28SlotState sIn t i + p3d28PerRC r.val i) *
            (p3d28SlotState sIn t i + p3d28PerRC r.val i) *
            (p3d28SlotState sIn t i + p3d28PerRC r.val i) := by
          unfold tr buildP3D28Trace
          simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                     hFull, ↓reduceIte, hrcMod]
          have hiFin : (⟨8 + i.val - 8, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
          rw [hiFin]
        rw [hU, hS r i, sub_self, mul_zero]
      · by_cases hPt : 5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26
        · have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
          by_cases hi0 : i.val = 0
          · have hiEq : i = ⟨0, by decide⟩ := Fin.ext hi0
            subst hiEq
            have hU : tr r ⟨8, by decide⟩ =
                (p3d28SlotState sIn t ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) *
                (p3d28SlotState sIn t ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) *
                (p3d28SlotState sIn t ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) := by
              unfold tr buildP3D28Trace
              simp only [show ¬ ((8 : Nat) < 8) by decide, show (8 : Nat) < 16 by decide, ↓reduceDIte,
                         hFull, hPt, and_self, ↓reduceIte, hrcMod]; rfl
            have h8 : (⟨8 + (⟨0, by decide⟩ : Fin 8).val, by decide⟩ : Fin 17) = ⟨8, by decide⟩ := rfl
            rw [h8, hU, hS r ⟨0, by decide⟩, sub_self, mul_zero]
          · simp [hi0, hFt, zero_mul]
        · have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
          have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [hPt]
          simp [hFt, hPtt, zero_add, zero_mul]
    · -- B_i
      by_cases h0 : r.val % 32 = 0
      · have hU : tr r ⟨8 + i.val, by omega⟩ = 0 := by
          unfold tr buildP3D28Trace
          simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                     show ¬ ((1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) ∨ (27 ≤ r.val % 32 ∧ r.val % 32 ≤ 30)) by omega,
                     show ¬ (5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26) by omega,
                     show r.val % 32 ≠ 31 by omega, ↓reduceIte]
        rw [hU, mul_zero]
      · by_cases hFull : (1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) ∨ (27 ≤ r.val % 32 ∧ r.val % 32 ≤ 30)
        · have hFt : p3d28PerF r.val = 1 := by unfold p3d28PerF; simp [hFull]
          have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [show ¬ (5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26) by omega]
          have hCt : p3d28PerC r.val = 0 := by unfold p3d28PerC; simp [show r.val % 32 ≠ 31 by omega]
          have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 0 := by rw [hFt, hPtt, hCt]; decide
          rw [hLt, hPtt, hCt]; simp [add_zero, zero_mul]
        · by_cases hPt : 5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26
          · have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
            have hPtt : p3d28PerPt r.val = 1 := by unfold p3d28PerPt; simp [hPt]
            have hCt : p3d28PerC r.val = 0 := by unfold p3d28PerC; simp [show r.val % 32 ≠ 31 by omega]
            have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 0 := by rw [hFt, hPtt, hCt]; decide
            by_cases hi0 : i.val = 0
            · simp [hi0, hLt, zero_mul]
            · have hU : tr r ⟨8 + i.val, by omega⟩ = 0 := by
                unfold tr buildP3D28Trace
                simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                           hFull, hPt, and_self, show 8 + i.val - 8 ≠ 0 by omega, ↓reduceIte]
              rw [hU, mul_zero]
          · have ht31 : r.val % 32 = 31 := by omega
            have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
            have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [hPt]
            have hCt : p3d28PerC r.val = 1 := by unfold p3d28PerC; simp [ht31]
            have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 0 := by rw [hFt, hPtt, hCt]; decide
            by_cases hi4 : i.val ≤ 4
            · by_cases hi0 : i.val = 0
              · rw [hLt]; simp [hi0, zero_mul]
              · rw [hLt, hPtt]; simp [hi0, hi4, add_zero, zero_mul]
            · have hU : tr r ⟨8 + i.val, by omega⟩ = 0 := by
                unfold tr buildP3D28Trace
                simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                           ht31, show ¬ ((1 ≤ 31 ∧ 31 ≤ 4) ∨ (27 ≤ 31 ∧ 31 ≤ 30)) by decide,
                           show ¬ (5 ≤ 31 ∧ 31 ≤ 26) by decide, ↓reduceIte]
                have hiFin : (⟨8 + i.val - 8, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
                rw [hiFin]
                unfold p3d28WitnessConnAux
                by_cases hk0 : r.val / 32 = 0
                · simp [hk0, show ¬ (i.val < 4) by omega]
                · by_cases hk30 : r.val / 32 ≤ 30
                  · simp [hk0, hk30, show ¬ (i.val < 4) by omega, show i.val ≠ 4 by omega]
                  · simp [hk0, hk30]
              rw [hU, mul_zero]
    · -- C_j
      by_cases ht31 : r.val % 32 = 31
      · have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [show ¬ ((1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) ∨ (27 ≤ r.val % 32 ∧ r.val % 32 ≤ 30)) by omega]
        have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [show ¬ (5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26) by omega]
        have hCt : p3d28PerC r.val = 1 := by unfold p3d28PerC; simp [ht31]
        have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 0 := by rw [hFt, hPtt, hCt]; decide
        rw [hLt, hFt, hPtt, hCt, sub_self, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero, sub_self]
      · have htLt : t < 31 := by dsimp only [t]; omega
        have hCt : p3d28PerC r.val = 0 := by unfold p3d28PerC; simp [ht31]
        have hNxt : p3d28NextRow tr r ⟨j.val, by omega⟩ = p3d28SlotState sIn (t + 1) j := by
          unfold p3d28NextRow
          rw [hS]
          have hlt1024 : r.val + 1 < 1024 := by
            have := r.isLt; omega
          have hdiv : (r.val + 1) % 1024 / 32 = r.val / 32 := by rw [Nat.mod_eq_of_lt hlt1024]; omega
          have hmod : (r.val + 1) % 1024 % 32 = t + 1 := by rw [Nat.mod_eq_of_lt hlt1024]; omega
          simp only [hdiv, hmod]; rfl
        rw [hNxt, p3d28SlotState_step sIn t htLt, p3d28MeRow_eq_me, p3d28MiRow_eq_mi, p3d28MeRow_eq_me]
        by_cases h0 : r.val % 32 = 0
        · have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [h0]
          have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [h0]
          have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 1 := by rw [hFt, hPtt, hCt]; decide
          rw [hLt, hCt, hFt, hPtt, sub_zero, one_mul, zero_mul, zero_mul, zero_add, zero_add, one_mul]
          simp only [show t = 0 from h0, ↓reduceIte]
          apply sub_eq_zero.mpr
          exact congrArg (fun f => me f j) (funext fun i => by rw [hS r i]; simp [sIn, k, h0])
        · by_cases hFull : (1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) ∨ (27 ≤ r.val % 32 ∧ r.val % 32 ≤ 30)
          · have hFt : p3d28PerF r.val = 1 := by unfold p3d28PerF; simp [hFull]
            have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [show ¬ (5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26) by omega]
            have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 0 := by rw [hFt, hPtt, hCt]; decide
            rw [hLt, hCt, hFt, hPtt, sub_zero, one_mul, one_mul, zero_mul, zero_mul, add_zero, add_zero]
            simp only [show t ≠ 0 from h0, show (1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30) from hFull, ↓reduceIte]
            apply sub_eq_zero.mpr
            unfold externalRound
            apply congrArg (fun f => me f j)
            funext i
            have hU : tr r ⟨8 + i.val, by omega⟩ =
                (p3d28SlotState sIn t i + p3d28PerRC r.val i) *
                (p3d28SlotState sIn t i + p3d28PerRC r.val i) *
                (p3d28SlotState sIn t i + p3d28PerRC r.val i) := by
              unfold tr buildP3D28Trace
              simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                         hFull, ↓reduceIte, hrcMod]
              have hiFin : (⟨8 + i.val - 8, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
              rw [hiFin]
            rw [hU, hS r i, cube_mul_cube_mul_eq_sbox7]
            congr 1; congr 1
            unfold p3d28PerRC
            rcases hFull with h1 | h2
            · dsimp only [t]; simp only [h1, and_self, ↓reduceIte]
            · dsimp only [t]
              simp only [show ¬ (1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) by omega,
                         show ¬ (5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26) by omega,
                         h2, and_self, ↓reduceIte]
          · have hPt : 5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26 := by omega
            have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
            have hPtt : p3d28PerPt r.val = 1 := by unfold p3d28PerPt; simp [hPt]
            have hLt : 1 - p3d28PerF r.val - p3d28PerPt r.val - p3d28PerC r.val = 0 := by rw [hFt, hPtt, hCt]; decide
            rw [hLt, hCt, hFt, hPtt, sub_zero, one_mul, zero_mul, one_mul, zero_mul, zero_add, add_zero]
            simp only [show t ≠ 0 from h0, show ¬ ((1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30)) from hFull, ↓reduceIte]
            apply sub_eq_zero.mpr
            unfold internalRound
            apply congrArg (fun f => mi f j)
            funext i
            split
            · have hU : tr r ⟨8, by decide⟩ =
                  (p3d28SlotState sIn t ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) *
                  (p3d28SlotState sIn t ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) *
                  (p3d28SlotState sIn t ⟨0, by decide⟩ + p3d28PerRC r.val ⟨0, by decide⟩) := by
                unfold tr buildP3D28Trace
                simp only [show ¬ ((8 : Nat) < 8) by decide, show (8 : Nat) < 16 by decide, ↓reduceDIte,
                           hFull, hPt, and_self, ↓reduceIte, hrcMod]; rfl
              have h8 : (⟨8 + (⟨0, by decide⟩ : Fin 8).val, by decide⟩ : Fin 17) = ⟨8, by decide⟩ := rfl
              rw [h8, hU, hS r ⟨0, by decide⟩, cube_mul_cube_mul_eq_sbox7]
              congr 1; congr 1
              unfold p3d28PerRC; dsimp only [t]
              simp only [show ¬ (1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) by omega, hPt, and_self, ↓reduceIte]
            · rw [hS r i]
  · -- Air 1 completeness
    intro r x hx
    let k : Fin 32 := ⟨r.val / 32, by omega⟩
    let t : Nat := r.val % 32
    unfold p3d28Air1Constraints at hx
    dsimp only at hx
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (((((⟨j, _, rfl⟩ | (rfl | rfl | rfl | rfl)) | ⟨i, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨i, _, rfl⟩)
    · -- D_j: isTrans * C * (sn[j] - w[j])
      by_cases hct : r.val % 32 = 31 ∧ r.val ≠ 1023
      · rcases hct with ⟨ht31, hne1023⟩
        have hkLt : k.val < 31 := by
          have := r.isLt; dsimp only [k]; omega
        have hNxt : p3d28NextRow tr r ⟨j.val, by omega⟩ =
            p3d28WitnessSlotIn nk rBlind bits sibs ⟨k.val + 1, by omega⟩ j := by
          unfold p3d28NextRow; rw [hS]
          have hlt : r.val + 1 < 1024 := by have := r.isLt; omega
          have hdiv : (r.val + 1) % 1024 / 32 = k.val + 1 := by
            rw [Nat.mod_eq_of_lt hlt]; dsimp only [k]; omega
          have hmod : (r.val + 1) % 1024 % 32 = 0 := by
            rw [Nat.mod_eq_of_lt hlt]; omega
          simp only [hdiv, hmod, p3d28SlotState, ↓reduceIte]
        have hCurS : ∀ i : Fin 8, tr r ⟨i.val, by omega⟩ =
            poseidon2Perm (p3d28WitnessSlotIn nk rBlind bits sibs k) i := fun i => by
          rw [hS]; simp only [ht31, p3d28SlotState]; rfl
        have hCurU : ∀ i : Fin 8, tr r ⟨8 + i.val, by omega⟩ = p3d28WitnessConnAux rBlind bits sibs k i := fun i => by
          unfold tr buildP3D28Trace
          simp only [show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                     ht31, show ¬ ((1 ≤ 31 ∧ 31 ≤ 4) ∨ (27 ≤ 31 ∧ 31 ≤ 30)) by decide,
                     show ¬ (5 ≤ 31 ∧ 31 ≤ 26) by decide, ↓reduceIte]
          have hiFin : (⟨8 + i.val - 8, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
          rw [hiFin]
        rw [hNxt, hCurU ⟨4, by decide⟩]
        by_cases hk0 : k.val = 0
        · have hu4 : p3d28WitnessConnAux rBlind bits sibs k ⟨4, by decide⟩ = 0 := by
            simp [p3d28WitnessConnAux, hk0]
          rw [hu4]
          have hwin : p3d28WitnessSlotIn nk rBlind bits sibs ⟨k.val + 1, by omega⟩ j =
              concat4 (trunc4 (poseidon2Perm (concat4 nk IV_NF))) rBlind j := by
            unfold p3d28WitnessSlotIn; simp [hk0]
          rw [hwin]
          by_cases hj : j.val < 4
          · simp only [hj, ↓reduceDIte, zero_mul, add_zero, concat4, trunc4]
            rw [hCurS j]; simp [p3d28WitnessSlotIn, hk0, sub_self, mul_zero]
          · simp only [hj, ↓reduceDIte, zero_mul, add_zero, concat4]
            rw [hCurU ⟨j.val - 4, by omega⟩]
            simp [p3d28WitnessConnAux, hk0, show j.val - 4 < 4 by omega, sub_self, mul_zero]
        · have hk130 : 1 ≤ k.val ∧ k.val ≤ 30 := by omega
          have hu4 : p3d28WitnessConnAux rBlind bits sibs k ⟨4, by decide⟩ =
              ofBool (bits ⟨k.val - 1, by omega⟩) := by
            unfold p3d28WitnessConnAux
            simp [hk0, hk130.2]
          rw [hu4]
          have hOutK : trunc4 (poseidon2Perm (p3d28WitnessSlotIn nk rBlind bits sibs k)) =
              merkleClimb (compressH nf rBlind) bits sibs (k.val - 1) (by omega) := by
            by_cases hk1 : k.val = 1
            · rw [merkleClimb_congr (k1 := k.val - 1) (k2 := 0) _ (by decide) (by omega)]
              simp only [p3d28WitnessSlotIn, hk1, ↓reduceIte, hnf, merkleClimb, compressH]
              rfl
            · unfold p3d28WitnessSlotIn
              simp only [hk0, hk1, ↓reduceIte, hnf]
              have hsub : k.val - 1 = (k.val - 2) + 1 := by omega
              rw [merkleClimb_congr (k1 := k.val - 1) (k2 := (k.val - 2) + 1) _ (by omega) hsub]
              rfl
          have hNextIn : p3d28WitnessSlotIn nk rBlind bits sibs ⟨k.val + 1, by omega⟩ =
              swap4 (bits ⟨k.val - 1, by omega⟩)
                (trunc4 (poseidon2Perm (p3d28WitnessSlotIn nk rBlind bits sibs k)))
                (sibs ⟨k.val - 1, by omega⟩) := by
            rw [hOutK]
            unfold p3d28WitnessSlotIn
            simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≠ 1 by omega, ↓reduceIte,
                       show k.val + 1 - 2 = k.val - 1 by omega, hnf]
            congr 1
          rw [hNextIn]
          cases hbk : bits ⟨k.val - 1, by omega⟩
          · by_cases hj : j.val < 4
            · simp only [hj, ↓reduceDIte, ofBool, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, swap4, concat4, trunc4]
              rw [hCurS j, sub_self, mul_zero]
            · simp only [hj, ↓reduceDIte, ofBool, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, swap4, concat4]
              rw [hCurU ⟨j.val - 4, by omega⟩]
              simp [p3d28WitnessConnAux, hk0, hk130.2, show j.val - 4 < 4 by omega, sub_self, mul_zero]
          · by_cases hj : j.val < 4
            · simp only [hj, ↓reduceDIte, ofBool, ↓reduceIte, one_mul, swap4, concat4]
              rw [hCurU j, add_comm (tr r ⟨j.val, by omega⟩), sub_add_cancel]
              simp [p3d28WitnessConnAux, hk0, hk130.2, hj, sub_self, mul_zero]
            · simp only [hj, ↓reduceDIte, ofBool, ↓reduceIte, one_mul, swap4, concat4, trunc4]
              rw [hCurS ⟨j.val - 4, by omega⟩, add_comm (tr r ⟨8 + (j.val - 4), by omega⟩), sub_add_cancel, sub_self, mul_zero]
      · by_cases h1023 : r.val = 1023
        · simp [p3d28BoolTrans, h1023, zero_mul]
        · have htne : r.val % 32 ≠ 31 := fun h => hct ⟨h, h1023⟩
          simp [p3d28PerC, htne, mul_zero, zero_mul]
    · -- E: C * u4 * (u4 - 1)
      by_cases ht31 : r.val % 32 = 31
      · have hU4 : tr r ⟨8 + (⟨4, by decide⟩ : Fin 8).val, by decide⟩ =
            p3d28WitnessConnAux rBlind bits sibs k ⟨4, by decide⟩ := by
          unfold tr buildP3D28Trace
          simp only [show ¬ ((12 : Nat) < 8) by decide, show (12 : Nat) < 16 by decide, ↓reduceDIte,
                     ht31, show ¬ ((1 ≤ 31 ∧ 31 ≤ 4) ∨ (27 ≤ 31 ∧ 31 ≤ 30)) by decide,
                     show ¬ (5 ≤ 31 ∧ 31 ≤ 26) by decide, ↓reduceIte]; rfl
        rw [hU4, mul_assoc]
        unfold p3d28WitnessConnAux
        by_cases hk0 : k.val = 0
        · simp [hk0, zero_mul, mul_zero]
        · by_cases hk30 : k.val ≤ 30
          · simp [hk0, hk30, ofBool_bool, mul_zero]
          · simp [hk0, hk30, zero_mul, mul_zero]
      · simp [p3d28PerC, ht31, zero_mul]
    · -- F0: isFirst * (z - 1)
      by_cases h0 : r.val = 0
      · rw [hZ]; simp [p3d28BoolFirst, h0, sub_self, mul_zero]
      · simp [p3d28BoolFirst, h0, zero_mul]
    · -- F1: isTrans * (zn - (1 - C) * z)
      by_cases h1023 : r.val = 1023
      · simp [p3d28BoolTrans, h1023, zero_mul]
      · have hlt : r.val + 1 < 1024 := by have := r.isLt; omega
        have hNxtZ : p3d28NextRow tr r ⟨16, by decide⟩ = if r.val + 1 < 32 then 1 else 0 := by
          unfold p3d28NextRow; rw [hZ]; simp [Nat.mod_eq_of_lt hlt]
        rw [hNxtZ, hZ]
        by_cases h31 : r.val < 31
        · have hc : p3d28PerC r.val = 0 := by simp [p3d28PerC, show r.val % 32 ≠ 31 by omega]
          simp [hc, show r.val < 32 by omega, show r.val + 1 < 32 by omega, sub_zero, one_mul, sub_self, mul_zero]
        · by_cases hEq31 : r.val = 31
          · have hc : p3d28PerC r.val = 1 := by simp [p3d28PerC, hEq31]
            rw [hc]; simp [hEq31, sub_self, zero_mul, mul_zero]
          · simp [show ¬ (r.val < 32) by omega, show ¬ (r.val + 1 < 32) by omega, mul_zero, sub_self]
    · -- F2: C * z * u4
      by_cases hr31 : r.val = 31
      · have hU4 : tr r ⟨8 + (⟨4, by decide⟩ : Fin 8).val, by decide⟩ = 0 := by
          unfold tr buildP3D28Trace
          simp only [hr31, show ¬ ((12 : Nat) < 8) by decide, show (12 : Nat) < 16 by decide, ↓reduceDIte,
                     show ¬ ((1 ≤ 31 % 32 ∧ 31 % 32 ≤ 4) ∨ (27 ≤ 31 % 32 ∧ 31 % 32 ≤ 30)) by decide,
                     show ¬ (5 ≤ 31 % 32 ∧ 31 % 32 ≤ 26) by decide,
                     show 31 % 32 = 31 by decide, ↓reduceIte, p3d28WitnessConnAux]
          simp
        rw [hU4, mul_zero]
      · rw [hZ]
        by_cases h32 : r.val < 32
        · have hc : p3d28PerC r.val = 0 := by simp [p3d28PerC, show r.val % 32 ≠ 31 by omega]
          simp [hc, zero_mul]
        · simp [h32, mul_zero, zero_mul]
    · -- G_k: isFirst * (s[4+k] - IV_NF[k])
      by_cases h0 : r.val = 0
      · rw [hS r ⟨4 + i.val, by omega⟩]
        simp [h0, p3d28SlotState, p3d28WitnessSlotIn, concat4, show ¬ (4 + i.val < 4) by omega,
              show 4 + i.val - 4 = i.val by omega, sub_self, mul_zero]
      · simp [p3d28BoolFirst, h0, zero_mul]
    · -- H_j: C * z * (s[j] - nf[j])
      by_cases hr31 : r.val = 31
      · rw [hS r ⟨j.val, by omega⟩]
        have hdiv : r.val / 32 = 0 := by omega
        have hmod : r.val % 32 = 31 := by omega
        have hs31 : p3d28SlotState (p3d28WitnessSlotIn nk rBlind bits sibs ⟨0, by decide⟩) 31 ⟨j.val, by omega⟩ =
            nf j := by
          rw [hnf]; rfl
        simp only [hdiv, hmod]
        rw [hs31, sub_self, mul_zero]
      · rw [hZ]
        by_cases h32 : r.val < 32
        · have hc : p3d28PerC r.val = 0 := by simp [p3d28PerC, show r.val % 32 ≠ 31 by omega]
          simp [hc, zero_mul]
        · simp [h32, mul_zero, zero_mul]
    · -- I_j: isLast * (s[j] - root[j])
      by_cases h1023 : r.val = 1023
      · rw [hS r ⟨j.val, by omega⟩]
        have hdiv : r.val / 32 = 31 := by omega
        have hmod : r.val % 32 = 31 := by omega
        have hs31 : p3d28SlotState (p3d28WitnessSlotIn nk rBlind bits sibs ⟨31, by decide⟩) 31 ⟨j.val, by omega⟩ =
            merkleClimb (compressH nf rBlind) bits sibs 30 (Nat.le_refl 30) j := by
          rw [hnf]; rfl
        simp only [hdiv, hmod]
        rw [hs31, hroot, sub_self, mul_zero]
      · simp [p3d28BoolLast, h1023, zero_mul]
    · -- J_i: isLast * u[i]
      by_cases h1023 : r.val = 1023
      · have hU : tr r ⟨8 + i.val, by omega⟩ = 0 := by
          unfold tr buildP3D28Trace
          simp only [h1023, show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 16 by omega, ↓reduceDIte,
                     show ¬ ((1 ≤ 1023 % 32 ∧ 1023 % 32 ≤ 4) ∨ (27 ≤ 1023 % 32 ∧ 1023 % 32 ≤ 30)) by decide,
                     show ¬ (5 ≤ 1023 % 32 ∧ 1023 % 32 ≤ 26) by decide,
                     show 1023 % 32 = 31 by decide, ↓reduceIte, p3d28WitnessConnAux]
          simp
        rw [hU, mul_zero]
      · simp [p3d28BoolLast, h1023, zero_mul]

/-- **Zero-Free-Cells Uniqueness Theorem for `d28-p2-1tx-cap5` (`17,408` Cells):**
    Given ANY satisfying trace `tr` for `(root, nf)`, EVERY SINGLE ONE of its `1,024 × 17 = 17,408`
    cells is uniquely determined by the extracted M1 witness `(nk, rBlind, bits, sibs)`! -/
theorem p3d28_trace_uniquely_determined (root nf : Fin 4 → Fp) (tr : Fin 1024 → Fin 17 → Fp)
    (hsat : P3D28AirSatisfied tr root nf) :
    let nk : Fin 4 → Fp := fun j => tr ⟨0, by decide⟩ ⟨j.val, by omega⟩
    let rBlind : Fin 4 → Fp := fun j => tr ⟨31, by decide⟩ ⟨8 + j.val, by omega⟩
    let bits : Fin 30 → Bool := fun k => tr ⟨32 * (k.val + 1) + 31, by omega⟩ ⟨12, by decide⟩ == 1
    let sibs : Fin 30 → Fin 4 → Fp := fun k j => tr ⟨32 * (k.val + 1) + 31, by omega⟩ ⟨8 + j.val, by omega⟩
    tr = buildP3D28Trace nk rBlind bits sibs := by
  intro nk rBlind bits sibs
  obtain ⟨h0, h1⟩ := (p3d28AirSatisfied_iff_air0_air1 tr root nf).mp hsat
  -- 1. Slot states inside every slot k match `p3d28SlotState (rowState tr (32*k)) t`
  have hInSlot : ∀ (k : Fin 32) (t : Nat) (ht : t < 32),
      rowState tr ⟨32 * k.val + t, by omega⟩ =
        p3d28SlotState (rowState tr ⟨32 * k.val, by omega⟩) t := by
    intro k t ht
    induction t with
    | zero => simp [p3d28SlotState]
    | succ t ih =>
      have hprev := ih (by omega)
      have hstep := p3d28SlotState_step (rowState tr ⟨32 * k.val, by omega⟩) t (by omega)
      rw [hstep, ← hprev]
      have hmt : (32 * k.val + t) % 32 = t := by omega
      have hCt : p3d28PerC (32 * k.val + t) = 0 := by unfold p3d28PerC; rw [hmt]; simp [show t ≠ 31 by omega]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte]
        funext j
        have hC := air0_C_zero h0 ⟨32 * k.val, by omega⟩ j
        have hF0 : p3d28PerF (32 * k.val) = 0 := by simp [p3d28PerF, show (32 * k.val) % 32 = 0 by omega]
        have hPt0 : p3d28PerPt (32 * k.val) = 0 := by simp [p3d28PerPt, show (32 * k.val) % 32 = 0 by omega]
        have hL0 : p3d28PerL (32 * k.val) = 1 := by unfold p3d28PerL; rw [hF0, hPt0, show p3d28PerC (32 * k.val) = 0 from hCt]; decide
        dsimp only at hC
        rw [hF0, hPt0, show p3d28PerC (32 * k.val) = 0 from hCt, hL0, sub_zero, one_mul, zero_mul, zero_mul, zero_add, zero_add, one_mul,
            show p3d28NextRow tr ⟨32 * k.val, by omega⟩ = tr ⟨32 * k.val + 1, by omega⟩ from by
              simpa using nextRow_in_slot tr k 0 (by decide), p3d28MeRow_eq_me] at hC
        exact sub_eq_zero.mp hC
      · by_cases hFull : (1 ≤ t ∧ t ≤ 4) ∨ (27 ≤ t ∧ t ≤ 30)
        · simp only [ht0, hFull, ↓reduceIte]
          have hFt : p3d28PerF (32 * k.val + t) = 1 := by simp [p3d28PerF, hmt, hFull]
          have hPtt : p3d28PerPt (32 * k.val + t) = 0 := by unfold p3d28PerPt; rw [hmt]; simp [show ¬ (5 ≤ t ∧ t ≤ 26) by omega]
          have hLt : p3d28PerL (32 * k.val + t) = 0 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
          funext j
          have hC := air0_C_zero h0 ⟨32 * k.val + t, by omega⟩ j
          dsimp only at hC
          rw [hFt, hPtt, hCt, hLt, sub_zero, one_mul, one_mul, zero_mul, zero_mul, add_zero, add_zero,
              nextRow_in_slot tr k t (by omega), p3d28MeRow_eq_me] at hC
          change tr ⟨32 * k.val + (t + 1), by omega⟩ ⟨j.val, by omega⟩ = _
          rw [sub_eq_zero.mp hC]; unfold externalRound
          apply congrArg (fun f => me f j)
          funext i
          have hA := air0_A_zero h0 ⟨32 * k.val + t, by omega⟩ i
          dsimp only at hA
          rw [hFt, hPtt, add_zero, show (if i.val = 0 then (1 : Fp) else 1) = 1 from by split <;> rfl, one_mul] at hA
          rw [sub_eq_zero.mp hA, cube_mul_cube_mul_eq_sbox7]
          congr 1; congr 1
          unfold p3d28PerRC; rw [hmt]
          rcases hFull with h1' | h2'
          · simp only [h1', and_self, ↓reduceIte]
          · simp only [show ¬ (1 ≤ t ∧ t ≤ 4) by omega, show ¬ (5 ≤ t ∧ t ≤ 26) by omega, h2', and_self, ↓reduceIte]
        · have hPt : 5 ≤ t ∧ t ≤ 26 := by omega
          simp only [ht0, hFull, ↓reduceIte]
          have hFt : p3d28PerF (32 * k.val + t) = 0 := by unfold p3d28PerF; rw [hmt]; simp [hFull]
          have hPtt : p3d28PerPt (32 * k.val + t) = 1 := by unfold p3d28PerPt; rw [hmt]; simp [hPt]
          have hLt : p3d28PerL (32 * k.val + t) = 0 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
          funext j
          have hC := air0_C_zero h0 ⟨32 * k.val + t, by omega⟩ j
          dsimp only at hC
          rw [hFt, hPtt, hCt, hLt, sub_zero, one_mul, zero_mul, one_mul, zero_mul, zero_add, add_zero,
              nextRow_in_slot tr k t (by omega), p3d28MiRow_eq_mi] at hC
          change tr ⟨32 * k.val + (t + 1), by omega⟩ ⟨j.val, by omega⟩ = _
          rw [sub_eq_zero.mp hC]; unfold internalRound
          apply congrArg (fun f => mi f j)
          funext i
          split
          · have hA := air0_A_zero h0 ⟨32 * k.val + t, by omega⟩ ⟨0, by decide⟩
            dsimp only at hA
            simp only [hFt, hPtt, zero_add, ↓reduceIte, one_mul] at hA
            rw [sub_eq_zero.mp hA, cube_mul_cube_mul_eq_sbox7]
            congr 1; congr 1
            unfold p3d28PerRC; rw [hmt]
            simp only [show ¬ (1 ≤ t ∧ t ≤ 4) by omega, hPt, and_self, ↓reduceIte]
          · rfl
  -- 2. Slot input `rowState tr (32*k)` equals `p3d28WitnessSlotIn ... k` for every k : Fin 32
  have hSlotIn : ∀ k : Fin 32,
      rowState tr ⟨32 * k.val, by omega⟩ = p3d28WitnessSlotIn nk rBlind bits sibs k := by
    intro ⟨kv, hkv⟩
    induction kv with
    | zero =>
      funext i
      unfold p3d28WitnessSlotIn concat4
      simp only [↓reduceIte]
      by_cases hi : i.val < 4
      · simp [hi, nk, rowState]
      · simp only [hi, dite_false]
        have hG := air1_G_zero h1 ⟨0, by decide⟩ ⟨i.val - 4, by omega⟩
        simp only [p3d28BoolFirst, ↓reduceIte, one_mul] at hG
        have heq := sub_eq_zero.mp hG
        have hfin : (⟨4 + (i.val - 4), by omega⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
        rwa [hfin] at heq
    | succ k ih =>
      have hprev := ih (by omega)
      have hp := p3d28_slot_poseidon2 h0 ⟨k, by omega⟩
      rw [hprev] at hp
      let rC : Fin 1024 := ⟨32 * k + 31, by omega⟩
      have hC1 : p3d28PerC rC.val = 1 := by simp [p3d28PerC, rC, show (32 * k + 31) % 32 = 31 by omega]
      have hT1 : p3d28BoolTrans rC = 1 := by simp [p3d28BoolTrans, rC, show 32 * k + 31 ≠ 1023 by omega]
      have hE := air1_E_zero h1 rC
      rw [hC1, one_mul] at hE
      have hbool := (bool_constraint_iff _).mp hE
      have hStep : rowState tr ⟨32 * (k + 1), by omega⟩ =
          swap4 (rowAux tr rC ⟨4, by decide⟩ == 1) (trunc4 (rowState tr rC))
            (fun j => rowAux tr rC ⟨j.val, by omega⟩) := by
        funext j
        have hD := air1_D_zero h1 rC j
        have hnxt : p3d28NextRow tr rC = tr ⟨32 * (k + 1), by omega⟩ := by
          unfold p3d28NextRow; congr 1; apply Fin.ext; dsimp only [rC]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hT1, hC1, one_mul, one_mul, hnxt] at hD
        change tr ⟨32 * (k + 1), by omega⟩ ⟨j.val, by omega⟩ = _
        rw [sub_eq_zero.mp hD]
        rcases hbool with hb0 | hb1
        · rw [hb0]; have hbf : ((0 : Fp) == 1) = false := by decide
          simp only [hbf, swap4, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, concat4, trunc4]
        · rw [hb1]; have hbt : ((1 : Fp) == 1) = true := by decide
          simp only [hbt, swap4, ↓reduceIte, one_mul, concat4, trunc4]
          by_cases hj : j.val < 4
          · simp only [hj, ↓reduceDIte]; rw [add_comm, sub_add_cancel]
          · simp only [hj, ↓reduceDIte]; rw [add_comm, sub_add_cancel]
      rw [hStep]
      change swap4 _ (trunc4 (rowState tr ⟨32 * k + 31, by omega⟩)) _ = _
      rw [hp]
      cases k with
      | zero =>
        have hf2 := air1_F2_zero h1 ⟨31, by decide⟩
        have hz31 := p3d28_z_eq h1 ⟨31, by decide⟩
        have hc31 : p3d28PerC 31 = 1 := by decide
        simp only [hc31, hz31, show (31 : Nat) < 32 by decide, ↓reduceIte, one_mul] at hf2
        have hbf : ((0 : Fp) == 1) = false := by decide
        simp only [Nat.mul_zero, Nat.zero_add, p3d28WitnessSlotIn, show (1 : Nat) ≠ 0 by decide,
                   ↓reduceIte, rC]
        rw [hf2, hbf]
        rfl
      | succ m =>
        have hClimbK : trunc4 (poseidon2Perm (p3d28WitnessSlotIn nk rBlind bits sibs ⟨m + 1, by omega⟩)) =
            merkleClimb (compressH (trunc4 (poseidon2Perm (concat4 nk IV_NF))) rBlind) bits sibs m (by omega) := by
          cases m with
          | zero => simp [p3d28WitnessSlotIn, merkleClimb, compressH]
          | succ m' =>
            unfold p3d28WitnessSlotIn
            simp only [show m' + 1 + 1 ≠ 0 by omega, show m' + 1 + 1 ≠ 1 by omega, ↓reduceIte,
                       show m' + 1 + 1 - 2 = m' by omega]
            rfl
        rw [hClimbK]
        unfold p3d28WitnessSlotIn
        simp only [show m + 1 + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 1 by omega, ↓reduceIte,
                   show m + 1 + 1 - 2 = m by omega]
        rfl
  -- 3. Cell-by-cell equality across all 1,024 rows × 17 columns
  funext r c
  let k : Fin 32 := ⟨r.val / 32, by omega⟩
  let t : Nat := r.val % 32
  have hrEq : r = ⟨32 * k.val + t, by omega⟩ := Fin.ext (by dsimp only [k, t]; omega)
  have hStateRow : rowState tr r = p3d28SlotState (p3d28WitnessSlotIn nk rBlind bits sibs k) t := by
    rw [hrEq, hInSlot k t (Nat.mod_lt _ (by decide)), hSlotIn k]
  unfold buildP3D28Trace
  dsimp only
  by_cases hc0 : c.val < 8
  · simp only [hc0, ↓reduceDIte]
    exact congrFun hStateRow ⟨c.val, hc0⟩
  · by_cases hc1 : c.val < 16
    · simp only [hc0, hc1, ↓reduceDIte]
      let i : Fin 8 := ⟨c.val - 8, by omega⟩
      have hcEq : c = ⟨8 + i.val, by omega⟩ := Fin.ext (by dsimp only [i]; omega)
      have hrcMod : p3d28PerRC (r.val % 32) = p3d28PerRC r.val := by
        unfold p3d28PerRC; simp only [Nat.mod_mod]
      conv => lhs; rw [hcEq]
      change rowAux tr r i = _
      by_cases hFull : (1 ≤ r.val % 32 ∧ r.val % 32 ≤ 4) ∨ (27 ≤ r.val % 32 ∧ r.val % 32 ≤ 30)
      · simp only [hFull, ↓reduceIte, hrcMod]
        have hA := air0_A_zero h0 r i
        have hFt : p3d28PerF r.val = 1 := by unfold p3d28PerF; simp [hFull]
        have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [show ¬ (5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26) by omega]
        rw [hFt, hPtt, add_zero, show (if i.val = 0 then (1 : Fp) else 1) = 1 from by split <;> rfl, one_mul] at hA
        rw [sub_eq_zero.mp hA, hStateRow]
      · by_cases hPt : 5 ≤ r.val % 32 ∧ r.val % 32 ≤ 26
        · simp only [hFull, hPt, and_self, ↓reduceIte, hrcMod]
          have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
          have hPtt : p3d28PerPt r.val = 1 := by unfold p3d28PerPt; simp [hPt]
          have hCt : p3d28PerC r.val = 0 := by unfold p3d28PerC; simp [show r.val % 32 ≠ 31 by omega]
          have hLt : p3d28PerL r.val = 0 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
          by_cases hi0 : i.val = 0
          · have hc8 : c.val - 8 = 0 := hi0
            simp only [hc8, ↓reduceIte]
            have hiEq : i = ⟨0, by decide⟩ := Fin.ext hi0
            rw [hiEq]
            have hA := air0_A_zero h0 r ⟨0, by decide⟩
            simp only [hFt, hPtt, zero_add, ↓reduceIte, one_mul] at hA
            rw [sub_eq_zero.mp hA, hStateRow]
          · have hc8 : c.val - 8 ≠ 0 := hi0
            simp only [hc8, ↓reduceIte]
            have hB := air0_B_zero h0 r i
            rw [hPtt, hLt, hCt, add_zero, add_zero] at hB
            have htau : (if i.val = 0 then (0 : Fp) else if i.val ≤ 4 then 1 else 1) = 1 := by
              simp [hi0]
            rw [htau, one_mul] at hB
            exact hB
        · by_cases ht31 : r.val % 32 = 31
          · simp only [ht31, show ¬ ((1 ≤ 31 ∧ 31 ≤ 4) ∨ (27 ≤ 31 ∧ 31 ≤ 30)) by decide,
                       show ¬ (5 ≤ 31 ∧ 31 ≤ 26) by decide, ↓reduceIte]
            have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [hFull]
            have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [hPt]
            have hCt : p3d28PerC r.val = 1 := by unfold p3d28PerC; simp [ht31]
            have hLt : p3d28PerL r.val = 0 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
            by_cases hi5 : 5 ≤ i.val
            · have hB := air0_B_zero h0 r i
              rw [hPtt, hLt, hCt, add_zero, zero_add] at hB
              simp only [show i.val ≠ 0 by omega, show ¬ (i.val ≤ 4) by omega, ↓reduceIte, one_mul] at hB
              rw [hB]
              unfold p3d28WitnessConnAux
              by_cases hk0 : r.val / 32 = 0
              · simp [hk0, show ¬ (c.val - 8 < 4) by dsimp only [i] at hi5; omega]
              · by_cases hk30 : r.val / 32 ≤ 30
                · simp [hk0, hk30, show ¬ (c.val - 8 < 4) by dsimp only [i] at hi5; omega,
                        show c.val - 8 ≠ 4 by dsimp only [i] at hi5; omega]
                · simp [hk0, hk30]
            · unfold p3d28WitnessConnAux
              by_cases hk0 : r.val / 32 = 0
              · have hr31 : r = ⟨31, by decide⟩ := Fin.ext (by dsimp only; omega)
                simp only [hk0, ↓reduceIte]
                conv => lhs; rw [hr31]
                by_cases hi4 : i.val < 4
                · simp [show c.val - 8 < 4 from hi4, rBlind, rowAux, i]
                · have hiEq : i = ⟨4, by decide⟩ := Fin.ext (by dsimp only; omega)
                  rw [hiEq]; simp only [show ¬ (c.val - 8 < 4) by dsimp only [i] at hi4; omega, ↓reduceDIte]
                  have hf2 := air1_F2_zero h1 ⟨31, by decide⟩
                  have hz31 := p3d28_z_eq h1 ⟨31, by decide⟩
                  have hc31 : p3d28PerC 31 = 1 := by decide
                  simp only [hc31, hz31, show (31 : Nat) < 32 by decide, ↓reduceIte, one_mul] at hf2
                  exact hf2
              · by_cases hk30 : r.val / 32 ≤ 30
                · simp only [hk0, hk30, ↓reduceIte]
                  have hrK : r = ⟨32 * (r.val / 32 - 1 + 1) + 31, by omega⟩ := Fin.ext (by dsimp only; omega)
                  by_cases hi4 : i.val < 4
                  · simp only [show c.val - 8 < 4 from hi4, ↓reduceDIte, sibs, rowAux]
                    conv => lhs; rw [hrK]
                  · have hiEq : i = ⟨4, by decide⟩ := Fin.ext (by dsimp only; omega)
                    have hc4 : c.val - 8 = 4 := by dsimp only [i] at hi4 hi5; omega
                    rw [hiEq]
                    simp only [hc4, ↓reduceDIte, ↓reduceIte, bits]
                    conv => lhs; rw [hrK]
                    have hE := air1_E_zero h1 ⟨32 * (r.val / 32 - 1 + 1) + 31, by omega⟩
                    have hc1' : p3d28PerC (32 * (r.val / 32 - 1 + 1) + 31) = 1 := by
                      simp [p3d28PerC, show (32 * (r.val / 32 - 1 + 1) + 31) % 32 = 31 by omega]
                    rw [hc1', one_mul] at hE
                    rcases (bool_constraint_iff _).mp hE with hb0 | hb1
                    · change rowAux tr ⟨32 * (r.val / 32 - 1 + 1) + 31, by omega⟩ ⟨4, by decide⟩ = _
                      rw [hb0]; change 0 = ofBool (rowAux tr _ ⟨4, by decide⟩ == 1); rw [hb0]; decide
                    · change rowAux tr ⟨32 * (r.val / 32 - 1 + 1) + 31, by omega⟩ ⟨4, by decide⟩ = _
                      rw [hb1]; change 1 = ofBool (rowAux tr _ ⟨4, by decide⟩ == 1); rw [hb1]; decide
                · have hr1023 : r = ⟨1023, by decide⟩ := Fin.ext (by have := r.isLt; dsimp only; omega)
                  simp only [hk0, hk30, ↓reduceIte]
                  conv => lhs; rw [hr1023]
                  have hJ := air1_J_zero h1 ⟨1023, by decide⟩ ⟨i.val, by omega⟩
                  simp only [p3d28BoolLast, ↓reduceIte, one_mul] at hJ
                  exact hJ
          · have ht0 : r.val % 32 = 0 := by omega
            simp only [hFull, hPt, ht31, ↓reduceIte]
            have hFt : p3d28PerF r.val = 0 := by unfold p3d28PerF; simp [ht0]
            have hPtt : p3d28PerPt r.val = 0 := by unfold p3d28PerPt; simp [ht0]
            have hCt : p3d28PerC r.val = 0 := by unfold p3d28PerC; simp [ht0]
            have hLt : p3d28PerL r.val = 1 := by unfold p3d28PerL; rw [hFt, hPtt, hCt]; decide
            have hB := air0_B_zero h0 r i
            rw [hPtt, hLt, hCt, zero_add, add_zero] at hB
            have htau : (if i.val = 0 then (1 : Fp) else if i.val ≤ 4 then 1 else 1) = 1 := by
              by_cases h1' : i.val = 0
              · simp [h1']
              · simp [h1']
            rw [htau, one_mul] at hB
            exact hB
    · simp only [hc0, hc1, ↓reduceDIte]
      have hc16 : c = ⟨16, by decide⟩ := Fin.ext (by have := c.isLt; dsimp only; omega)
      conv => lhs; rw [hc16]
      rw [p3d28_z_eq h1 r]
      have hiff : r.val / 32 = 0 ↔ r.val < 32 := by omega
      by_cases h : r.val < 32
      · simp [h, hiff.mpr h]
      · simp [h, show r.val / 32 ≠ 0 by omega]

end Air.PrivateSpendPlonky3D28
