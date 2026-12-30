import CashVM.WhirM2Blake3V2CertW0Part1

/-!
# CashVM.WhirM2Blake3V2CertW0Part2

Part 2 of the 100% separate-specification Lean 4 CashVM bytecode certification of
shipped **`m2v2FnBody_88`** (`id = 0x21`, `EVAL_W0_MASK`, 668 ops):

1. Pure `EF3` ring axioms + exact `unpack17` semantics of `m2v2EvalShiftSpec` and
   `m2v2ShiftLoopSpec`.
2. **`fn88_phase0`** (`ip = 0..116`, exact cost `10,973`): `prefix = z_0 · midZero · laneW`,
   `eqHi = eq2(z_16, z_17)`, `eta`, `betaLu`, and `EXPAND_EQ` (`z[9..16)`) with top-8 drop.
3. **`fn88_phase1`** (`ip = 116..277`, exact cost `1,291`): 7× `pack51` loops + block buffer
   concatenations producing `P[0..100)`, `P[55..120)`, `P[75..120)`, `P[40..75)`, `P[0..55)`,
   `P[0..48)`, `P[15..40)`, `P[0..15)`.
4. **`fn88_phase2`** (`ip = 277..363`, exact cost `6,672`): Block 0 (`blk0` = outer deg-9
   zerocheck Libra mask), `eta^2`, `eta^3`, and `handoff` (`1,520 B`) slicing into `(sAll, rAll, muAll)`.

**ZERO `sorry`**, **ZERO `admit`**, **ZERO `native_decide`**, **ZERO custom axioms**.
-/

namespace CashVM.WhirM2Blake3V2Cert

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

/-! ## Section 1: Pure `EF3` Ring Axioms & `ShiftLoop` Algebraic Bridge -/

theorem m2v2_ef3_add_comm (a b : EF3) : EF3.add a b = EF3.add b a := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq, Int.add_comm]

theorem m2v2_ef3_add_assoc (a b c : EF3) : EF3.add (EF3.add a b) c = EF3.add a (EF3.add b c) := by
  unfold EF3.add fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    conv => rhs; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    rw [Int.add_assoc]

theorem m2v2_ef3_zero_add {a : EF3} (ha : a.canonical) : EF3.add EF3.zero a = a := by
  unfold EF3.add EF3.zero fAdd; cases a; simp only [EF3.mk.injEq, Int.zero_add]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

theorem m2v2_ef3_add_zero {a : EF3} (ha : a.canonical) : EF3.add a EF3.zero = a := by
  rw [m2v2_ef3_add_comm]; exact m2v2_ef3_zero_add ha

theorem m2v2_ef3_mul_add (a b c : EF3) : EF3.mul a (EF3.add b c) = EF3.add (EF3.mul a b) (EF3.mul a c) := by
  have hmR : ∀ x y : Int, x * (y % P) % P = (x * y) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have haddMod : ∀ {x y z w : Int}, x % P = z % P → y % P = w % P → (x + y) % P = (z + w) % P := by
    intro x y z w hx hy; rw [Int.add_emod, hx, hy, ← Int.add_emod]
  have h7Mod : ∀ {x y : Int}, x % P = y % P → (7 * x) % P = (7 * y) % P := by
    intro x y h; rw [Int.mul_emod, h, ← Int.mul_emod]
  have hModAdd : ∀ x y : Int, (x % P + y % P) % P = (x + y) % P := fun x y => by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  unfold EF3.mul EF3.add fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans (haddMod (hmR _ _) (h7Mod (haddMod (hmR _ _) (hmR _ _)))) ?_
    rw [hModAdd]; apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega
  · refine Eq.trans (haddMod (haddMod (hmR _ _) (hmR _ _)) (h7Mod (hmR _ _))) ?_
    rw [hModAdd]; apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega
  · refine Eq.trans (haddMod (haddMod (hmR _ _) (hmR _ _)) (hmR _ _)) ?_
    rw [hModAdd]; apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul]; omega

theorem m2v2_ef3_add_mul (a b c : EF3) : EF3.mul (EF3.add a b) c = EF3.add (EF3.mul a c) (EF3.mul b c) := by
  rw [m2v2_ef3_mul_comm, m2v2_ef3_mul_add, m2v2_ef3_mul_comm c a, m2v2_ef3_mul_comm c b]

theorem m2v2_ef3_scale_add (a b : EF3) (k : Int) :
    EF3.scale (EF3.add a b) k = EF3.add (EF3.scale a k) (EF3.scale b k) := by
  unfold EF3.scale fMul EF3.add fAdd; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    conv => rhs; rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    rw [Int.add_mul]

theorem m2v2_ef3_mul_scale_left (a b : EF3) (k : Int) :
    EF3.mul (EF3.scale a k) b = EF3.scale (EF3.mul a b) k := by
  have hmL : ∀ x y : Int, (x % P) * y % P = (x * y) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have haddMod : ∀ {x y z w : Int}, x % P = z % P → y % P = w % P → (x + y) % P = (z + w) % P := by
    intro x y z w hx hy; rw [Int.add_emod, hx, hy, ← Int.add_emod]
  have h7Mod : ∀ {x y : Int}, x % P = y % P → (7 * x) % P = (7 * y) % P := by
    intro x y h; rw [Int.mul_emod, h, ← Int.mul_emod]
  have hkc : ∀ x y : Int, (x * k) * y = (x * y) * k := fun x y => by rw [Int.mul_assoc, Int.mul_comm k y, ← Int.mul_assoc]
  have h7k : ∀ x : Int, 7 * (x * k) = (7 * x) * k := fun x => by rw [Int.mul_assoc]
  unfold EF3.mul EF3.scale fMul; simp only [EF3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans (haddMod (hmL _ _) (h7Mod (haddMod (hmL _ _) (hmL _ _)))) ?_
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, hkc, h7k]
  · refine Eq.trans (haddMod (haddMod (hmL _ _) (hmL _ _)) (h7Mod (hmL _ _))) ?_
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, hkc, h7k]
  · refine Eq.trans (haddMod (haddMod (hmL _ _) (hmL _ _)) (hmL _ _)) ?_
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    apply congrArg (· % P); simp only [Int.add_mul, Int.mul_add, hkc, h7k]

theorem m2v2_ef3_scale_canon (a : EF3) (k : Int) : (EF3.scale a k).canonical := by
  unfold EF3.scale fMul EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem m2v2_ef3_neg_eq (a : EF3) (ha : a.canonical) : ef3Neg a = EF3.sub EF3.zero a := by
  have hsub : ∀ x : Int, 0 ≤ x → x < P → (P - x % P) % P = (0 - x + P) % P := fun x h0 hP => by
    rw [Int.emod_eq_of_lt h0 hP]; apply congrArg (· % P); omega
  unfold ef3Neg EF3.sub EF3.zero fSub; simp only [EF3.mk.injEq]
  exact ⟨hsub a.c0 ha.1.1 ha.1.2, hsub a.c1 ha.2.1.1 ha.2.1.2, hsub a.c2 ha.2.2.1 ha.2.2.2⟩

theorem m2v2_ef3_oneMinus_eq (a : EF3) : ef3OneMinus a = EF3.oneMinus a := rfl

theorem m2v2_ef3_oneMinus_canon (a : EF3) : (EF3.oneMinus a).canonical := by
  unfold EF3.oneMinus EF3.sub EF3.one fSub EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

theorem m2v2_ef3_sub_canon (a b : EF3) : (EF3.sub a b).canonical := by
  unfold EF3.sub fSub EF3.canonical FpCanon
  exact ⟨⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩,
         ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩⟩

/-- Unpack identity for `mulCol17Pk (colsk r) e`: equals `EF3.mul e r`. -/
theorem m2v2_unpack17_mulCol17Pk (r e : EF3) (hr : r.canonical) (he : e.canonical) :
    unpack17 (mulCol17Pk (colsk r) e) = EF3.mul e r := by
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hw1 : FpCanon ((7 * r.c1) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hw2 : FpCanon ((7 * r.c2) % P) := ⟨Int.emod_nonneg _ pGoldilocks_ne_zero, Int.emod_lt_of_pos _ pGoldilocks_pos⟩
  have hml : ∀ u v : Nat, u < PNat → v < PNat → u * v < PNat ^ 2 := fun u v hu hv => by
    rw [Nat.pow_two]; exact Nat.mul_lt_mul_of_lt_of_lt hu hv
  let r0 := r.c0.toNat; let r1 := r.c1.toNat; let r2 := r.c2.toNat
  let u1 := ((7 * r.c1) % P).toNat; let u2 := ((7 * r.c2) % P).toNat
  let e0 := e.c0.toNat; let e1 := e.c1.toNat; let e2 := e.c2.toNat
  have hr0 := fpCanon_toNat_lt hr.1; have hr1 := fpCanon_toNat_lt hr.2.1; have hr2 := fpCanon_toNat_lt hr.2.2
  have hu1 := fpCanon_toNat_lt hw1; have hu2 := fpCanon_toNat_lt hw2
  have he0 := fpCanon_toNat_lt he.1; have he1 := fpCanon_toNat_lt he.2.1; have he2 := fpCanon_toNat_lt he.2.2
  have h3P2 : 3 * PNat ^ 2 < 256 ^ 17 := by unfold PNat; decide
  have h0lt : e0 * r0 + e1 * u2 + e2 * u1 < 256 ^ 17 := by
    have := hml e0 r0 he0 hr0; have := hml e1 u2 he1 hu2; have := hml e2 u1 he2 hu1; omega
  have h1lt : e0 * r1 + e1 * r0 + e2 * u2 < 256 ^ 17 := by
    have := hml e0 r1 he0 hr1; have := hml e1 r0 he1 hr0; have := hml e2 u2 he2 hu2; omega
  have h2lt : e0 * r2 + e1 * r1 + e2 * r0 < 256 ^ 17 := by
    have := hml e0 r2 he0 hr2; have := hml e1 r1 he1 hr1; have := hml e2 r0 he2 hr0; omega
  have hEq : mulCol17Pk (colsk r) e =
      Int.ofNat ((e0 * r0 + e1 * u2 + e2 * u1) + 256 ^ 17 * ((e0 * r1 + e1 * r0 + e2 * u2) + 256 ^ 17 * (e0 * r2 + e1 * r1 + e2 * r0))) := by
    unfold mulCol17Pk colsk; dsimp only; rw [hB1, hB2]
    have hnat : ∀ (B : Nat),
        e0 * (r0 + r1 * B + r2 * (B * B)) + e1 * (u2 + r0 * B + r1 * (B * B)) + e2 * (u1 + u2 * B + r0 * (B * B)) =
        (e0 * r0 + e1 * u2 + e2 * u1) + B * ((e0 * r1 + e1 * r0 + e2 * u2) + B * (e0 * r2 + e1 * r1 + e2 * r0)) := by
      intro B
      have h1 : ∀ x y z : Nat, x * (y * z) = z * (x * y) := fun x y z => by rw [← Nat.mul_assoc, Nat.mul_comm]
      have h2 : ∀ x y z : Nat, x * (y * (z * z)) = z * (z * (x * y)) := fun x y z => by
        rw [← Nat.mul_assoc, Nat.mul_comm _ (z * z), Nat.mul_assoc]
      simp only [Nat.mul_add]
      rw [h1 e2 u2 B, h2 e2 r0 B, h1 e1 r0 B, h2 e1 r1 B, h1 e0 r1 B, h2 e0 r2 B]
      generalize e0 * r0 = A0; generalize e1 * u2 = A1; generalize e2 * u1 = A2
      generalize B * (e0 * r1) = B0; generalize B * (e1 * r0) = B1; generalize B * (e2 * u2) = B2
      generalize B * (B * (e0 * r2)) = C0; generalize B * (B * (e1 * r1)) = C1; generalize B * (B * (e2 * r0)) = C2
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17))
    simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] at hcast
    dsimp only [r0, r1, r2, u1, u2, e0, e1, e2] at hcast
    conv at hcast => lhs; rw [Int.toNat_of_nonneg hr.1.1, Int.toNat_of_nonneg hr.2.1.1, Int.toNat_of_nonneg hr.2.2.1,
        Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
        Int.toNat_of_nonneg he.1.1, Int.toNat_of_nonneg he.2.1.1, Int.toNat_of_nonneg he.2.2.1]
    simpa only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul] using hcast
  rw [hEq, unpack17_of_packed h0lt h1lt h2lt]
  unfold EF3.mul; simp only [EF3.mk.injEq]
  have hmR : ∀ x y : Int, x * (y % P) % P = (x * y) % P := fun x y => by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have haddMod : ∀ {x y z w : Int}, x % P = z % P → y % P = w % P → (x + y) % P = (z + w) % P := by
    intro x y z w hx hy; rw [Int.add_emod, hx, hy, ← Int.add_emod]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, r0, r1, r2, u1, u2, e0, e1, e2,
    Int.toNat_of_nonneg hr.1.1, Int.toNat_of_nonneg hr.2.1.1, Int.toNat_of_nonneg hr.2.2.1,
    Int.toNat_of_nonneg hw1.1, Int.toNat_of_nonneg hw2.1,
    Int.toNat_of_nonneg he.1.1, Int.toNat_of_nonneg he.2.1.1, Int.toNat_of_nonneg he.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans (haddMod (haddMod rfl (hmR _ _)) (hmR _ _)) ?_
    apply congrArg (· % P)
    have h7 : ∀ x y : Int, x * (7 * y) = 7 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm x 7, Int.mul_assoc]
    rw [h7, h7, Int.mul_add, Int.add_assoc]
  · refine Eq.trans (haddMod rfl (hmR _ _)) ?_
    apply congrArg (· % P)
    rw [← Int.mul_assoc, Int.mul_comm e.c2 7, Int.mul_assoc]
  · trivial

/-- Exact algebraic meaning of `m2v2ShiftHornerAcc r revCs h s` under `unpack17`. -/
def m2v2PowSumEF3 (r : EF3) (cs : List EF3) (pw : EF3) : EF3 :=
  match cs with
  | [] => EF3.zero
  | c :: tl => EF3.add (EF3.mul c pw) (m2v2PowSumEF3 r tl (EF3.mul pw r))

theorem m2v2PowSumEF3_canon (r : EF3) (cs : List EF3) (pw : EF3) : (m2v2PowSumEF3 r cs pw).canonical := by
  cases cs with
  | nil => unfold m2v2PowSumEF3 EF3.zero EF3.canonical FpCanon; exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  | cons _ _ => exact sc_ef3_add_canon _ _

theorem m2v2PowSumEF3_mul_r (r : EF3) (cs : List EF3) (pw : EF3) :
    EF3.mul (m2v2PowSumEF3 r cs pw) r = m2v2PowSumEF3 r cs (EF3.mul pw r) := by
  induction cs generalizing pw with
  | nil =>
    simp only [m2v2PowSumEF3]
    unfold EF3.mul EF3.zero; simp only [Int.zero_mul, Int.add_zero, Int.mul_zero, Int.zero_emod]
  | cons c tl ih =>
    simp only [m2v2PowSumEF3, m2v2_ef3_add_mul, m2v2_ef3_mul_assoc, ih]

theorem m2v2EvalShiftSpec_unpack {r : EF3} (hr : r.canonical)
    {cs : List Int} (hne : cs ≠ []) (hcsB : ∀ w ∈ cs, PackedBound (8 * PNat) w)
    {Mv Ms : Nat} {vAcc sAcc : Int}
    (hvB : PackedBound Mv vAcc) (hMv : Mv + 3 * PNat ^ 2 ≤ 128 * 256 ^ 16)
    (hsB : PackedBound Ms sAcc) (hMs : Ms + cs.length * (8 * PNat) ≤ 128 * 256 ^ 16) :
    let res := m2v2EvalShiftSpec r cs vAcc sAcc
    unpack17 res.1 = EF3.add (unpack17 vAcc) (m2v2PowSumEF3 r (cs.map unpack17) r) ∧
    unpack17 res.2 = (cs.map unpack17).foldl EF3.add (unpack17 sAcc) := by
  have h128 : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have h3p8 : 3 * PNat ^ 2 + 8 * PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
  have h4lt : 4 * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h8le4 : 8 * PNat ≤ 4 * PNat ^ 2 := by unfold PNat; decide
  -- Auxiliary lemma for m2v2ShiftHornerAcc
  have hAux : ∀ (ls : List Int) (h s : Int) (M0 : Nat),
      PackedBound (4 * PNat ^ 2) h → PackedBound M0 s →
      M0 + ls.length * (8 * PNat) ≤ 128 * 256 ^ 16 →
      (∀ w ∈ ls, PackedBound (8 * PNat) w) →
      let out := m2v2ShiftHornerAcc r ls h s
      unpack17 out.1 = EF3.add (m2v2PowSumEF3 r (ls.reverse.map unpack17) EF3.one)
                        (EF3.mul (unpack17 h) (Nat.rec EF3.one (fun _ p => EF3.mul p r) ls.length)) ∧
      unpack17 out.2 = (ls.map unpack17).foldl EF3.add (unpack17 s) := by
    intro ls; induction ls with
    | nil =>
      intro h s M0 _ _ _ _
      simp only [m2v2ShiftHornerAcc, List.reverse_nil, List.map_nil, m2v2PowSumEF3, List.length_nil, List.foldl_nil]
      refine ⟨?_, trivial⟩
      rw [m2v2_ef3_zero_add (sc_ef3_mul_canon _ _)]
      have h1 : EF3.mul (unpack17 h) EF3.one = unpack17 h := by
        have hc := m2v2_unpack17_canon h
        cases hu : unpack17 h with | mk c0 c1 c2 =>
          rw [hu] at hc
          unfold EF3.mul EF3.one
          simp only [EF3.mk.injEq, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
          exact ⟨(Int.emod_eq_of_lt hc.1.1 hc.1.2), (Int.emod_eq_of_lt hc.2.1.1 hc.2.1.2), (Int.emod_eq_of_lt hc.2.2.1 hc.2.2.2)⟩
      exact h1.symm
    | cons x tl ih =>
      intro h s M0 hh hs hM0 hls
      have hx := hls x (by simp)
      have hprodB := m2v2_mulCol17Pk_packedBound r (unpack17 h) hr (m2v2_unpack17_canon h)
      have hh' := packedBound_mono h3p8 (sc_packedBound_add hprodB hx)
      have hs' := sc_packedBound_add hs hx
      have hM0' : M0 + 8 * PNat + tl.length * (8 * PNat) ≤ 128 * 256 ^ 16 := by
        simp only [List.length_cons] at hM0
        have : (tl.length + 1) * (8 * PNat) = 8 * PNat + tl.length * (8 * PNat) := by
          rw [show tl.length + 1 = 1 + tl.length by omega, Nat.add_mul, Nat.one_mul]
        omega
      have ⟨ih1, ih2⟩ := ih _ _ (M0 + 8 * PNat) hh' hs' hM0' (fun y hy => hls y (by simp [hy]))
      simp only [m2v2ShiftHornerAcc]
      refine ⟨?_, ?_⟩
      · rw [ih1]
        have huH' : unpack17 (mulCol17Pk (colsk r) (unpack17 h) + x) =
            EF3.add (EF3.mul (unpack17 h) r) (unpack17 x) := by
          rw [m2v2_unpack17_add hprodB hx (by omega), m2v2_unpack17_mulCol17Pk r _ hr (m2v2_unpack17_canon h)]
        rw [huH', m2v2_ef3_add_mul]
        have hPowApp : ∀ (xs : List EF3) (y : EF3) (pw : EF3),
            m2v2PowSumEF3 r (xs ++ [y]) pw =
              EF3.add (m2v2PowSumEF3 r xs pw) (EF3.mul y (Nat.rec pw (fun _ p => EF3.mul p r) xs.length)) := by
          intro xs; induction xs with
          | nil =>
            intro y pw; simp only [List.nil_append, m2v2PowSumEF3, List.length_nil]
            rw [m2v2_ef3_add_zero (sc_ef3_mul_canon _ _), m2v2_ef3_zero_add (sc_ef3_mul_canon _ _)]; rfl
          | cons a at' iha =>
            intro y pw; simp only [List.cons_append, m2v2PowSumEF3, List.length_cons, iha]
            rw [m2v2_ef3_add_assoc]
            apply congrArg (EF3.add _); apply congrArg (EF3.add _); apply congrArg (EF3.mul y)
            have hrecR : ∀ (k : Nat) (p : EF3),
                Nat.rec (EF3.mul p r) (fun _ q => EF3.mul q r) k = EF3.mul (Nat.rec p (fun _ q => EF3.mul q r) k) r := by
              intro k; induction k with
              | zero => intro p; rfl
              | succ k' ihk => intro p; simp only [ihk]
            exact hrecR at'.length pw
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.length_cons]
        rw [hPowApp (tl.reverse.map unpack17) (unpack17 x) EF3.one]
        simp only [List.length_map, List.length_reverse]
        rw [m2v2_ef3_add_assoc, m2v2_ef3_add_comm (EF3.mul (EF3.mul (unpack17 h) r) _)]
        apply congrArg (EF3.add _); apply congrArg (EF3.add _)
        have hrecShift : ∀ (k : Nat) (p : EF3),
            EF3.mul (EF3.mul p r) (Nat.rec EF3.one (fun _ q => EF3.mul q r) k) =
            EF3.mul p (EF3.mul (Nat.rec EF3.one (fun _ q => EF3.mul q r) k) r) := by
          intro k p; rw [m2v2_ef3_mul_assoc, m2v2_ef3_mul_comm r, ← m2v2_ef3_mul_assoc, m2v2_ef3_mul_assoc]
        exact hrecShift tl.length (unpack17 h)
      · rw [ih2, m2v2_unpack17_add hs hx (by omega)]; rfl
  -- Now unfold m2v2EvalShiftSpec on cs.reverse = cL :: rr
  cases hrev : cs.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
  | cons cL rr =>
    unfold m2v2EvalShiftSpec; rw [hrev]; dsimp only
    have hcLB : PackedBound (8 * PNat) cL := hcsB cL (by rw [← List.mem_reverse, hrev]; simp)
    have hrrB : ∀ w ∈ rr, PackedBound (8 * PNat) w := fun w hw => hcsB w (by rw [← List.mem_reverse, hrev]; simp [hw])
    have hcsEq : cs = rr.reverse ++ [cL] := by
      have h1 := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_cons] at h1; exact h1
    have hLen : rr.length + 1 = cs.length := by
      have := congrArg List.length hrev; simp at this; omega
    have hMs1 : Ms + 8 * PNat + rr.length * (8 * PNat) ≤ 128 * 256 ^ 16 := by
      have : cs.length * (8 * PNat) = 8 * PNat + rr.length * (8 * PNat) := by
        rw [← hLen, show rr.length + 1 = 1 + rr.length by omega, Nat.add_mul, Nat.one_mul]
      omega
    have ⟨ha1, ha2⟩ := hAux rr cL (sAcc + cL) (Ms + 8 * PNat) (packedBound_mono h8le4 hcLB)
      (sc_packedBound_add hsB hcLB) hMs1 hrrB
    have hmulB := m2v2_mulCol17Pk_packedBound r (unpack17 (m2v2ShiftHornerAcc r rr cL (sAcc + cL)).1) hr (m2v2_unpack17_canon _)
    refine ⟨?_, ?_⟩
    · rw [m2v2_unpack17_add hvB hmulB (by omega), m2v2_unpack17_mulCol17Pk r _ hr (m2v2_unpack17_canon _), ha1]
      rw [m2v2_ef3_add_mul, m2v2PowSumEF3_mul_r]
      have hOneR : EF3.mul EF3.one r = r := by
        unfold EF3.mul EF3.one; cases r with | mk c0 c1 c2 =>
          simp only [EF3.mk.injEq, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_zero]
          exact ⟨Int.emod_eq_of_lt hr.1.1 hr.1.2, Int.emod_eq_of_lt hr.2.1.1 hr.2.1.2, Int.emod_eq_of_lt hr.2.2.1 hr.2.2.2⟩
      rw [hOneR]
      have hPowApp : ∀ (xs : List EF3) (y : EF3) (pw : EF3),
          m2v2PowSumEF3 r (xs ++ [y]) pw =
            EF3.add (m2v2PowSumEF3 r xs pw) (EF3.mul y (Nat.rec pw (fun _ p => EF3.mul p r) xs.length)) := by
        intro xs; induction xs with
        | nil =>
          intro y pw; simp only [List.nil_append, m2v2PowSumEF3, List.length_nil]
          rw [m2v2_ef3_add_zero (sc_ef3_mul_canon _ _), m2v2_ef3_zero_add (sc_ef3_mul_canon _ _)]; rfl
        | cons a at' iha =>
          intro y pw; simp only [List.cons_append, m2v2PowSumEF3, List.length_cons, iha]
          rw [m2v2_ef3_add_assoc]
          apply congrArg (EF3.add _); apply congrArg (EF3.add _); apply congrArg (EF3.mul y)
          have hrecR : ∀ (k : Nat) (p : EF3),
              Nat.rec (EF3.mul p r) (fun _ q => EF3.mul q r) k = EF3.mul (Nat.rec p (fun _ q => EF3.mul q r) k) r := by
            intro k; induction k with
            | zero => intro p; rfl
            | succ k' ihk => intro p; simp only [ihk]
          exact hrecR at'.length pw
      rw [hcsEq, List.map_append, List.map_cons, List.map_nil, hPowApp]
      simp only [List.length_map, List.length_reverse]
      apply congrArg (EF3.add _); apply congrArg (EF3.add _)
      rw [m2v2_ef3_mul_assoc]; apply congrArg (EF3.mul _)
      have hrecR2 : ∀ (k : Nat),
          EF3.mul (Nat.rec EF3.one (fun _ q => EF3.mul q r) k) r =
          Nat.rec r (fun _ q => EF3.mul q r) k := by
        intro k; induction k with
        | zero => exact hOneR
        | succ k' ihk => simp only [← ihk]
      exact hrecR2 rr.length
    · rw [ha2, m2v2_unpack17_add hsB hcLB (by omega)]
      have hFoldRev : ∀ (xs : List EF3) (acc : EF3), acc.canonical →
          xs.foldl EF3.add acc = xs.reverse.foldl EF3.add acc := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons a at' iha =>
          intro acc hacc
          simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
          rw [iha (EF3.add acc a) (sc_ef3_add_canon _ _)]
          have hShift : ∀ (ys : List EF3) (u v : EF3),
              ys.foldl EF3.add (EF3.add u v) = EF3.add (ys.foldl EF3.add u) v := by
            intro ys; induction ys with
            | nil => intro _ _; rfl
            | cons b bt ihb =>
              intro u v; simp only [List.foldl_cons]
              rw [m2v2_ef3_add_assoc, m2v2_ef3_add_comm v b, ← m2v2_ef3_add_assoc, ihb]
          exact hShift at'.reverse acc a
      rw [hcsEq, List.map_append, List.map_cons, List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hFoldRev (rr.map unpack17) _ (sc_ef3_add_canon _ _)]
      rw [← List.map_reverse]
      have hShift : ∀ (ys : List EF3) (u v : EF3),
          ys.foldl EF3.add (EF3.add u v) = EF3.add (ys.foldl EF3.add u) v := by
        intro ys; induction ys with
        | nil => intro _ _; rfl
        | cons b bt ihb =>
          intro u v; simp only [List.foldl_cons]
          rw [m2v2_ef3_add_assoc, m2v2_ef3_add_comm v b, ← m2v2_ef3_add_assoc, ihb]
      exact hShift (rr.reverse.map unpack17) (unpack17 sAcc) (unpack17 cL)

/-! ## Section 2: `fn88_phase0` (`ip = 0..116`, exact cost `10,973`) -/

private theorem w0_lk_n {fn : List (ByteArray × ByteArray)} (htbl : HasWhirM2V2Table fn)
    (n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) (body : ByteArray)
    (hlk : fnLookup whirM2V2_fnTable (ByteArray.mk #[UInt8.ofNat n]) = some body) :
    fnLookup fn (encodeScriptNum (Int.ofNat n)) = some body := by
  rw [m2v2_enc_small n h1 h16]; exact m2v2FnLookup_of_hasTable htbl hlk

/-- Exact pure specification of `fn88_phase0`: computes `pref = z_0 · midZero · laneW`
    and `eqHi = [w0, w1, w2, w3]` on `altStack`, unpacks `eta` and `betaLu`, and leaves
    the 120 ascending-indexed `eq7` weights (reversed) on the stack! -/
theorem fn88_phase0
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (z rZc etaBytes betaBytes handoff : ByteArray) (rest alt : List ByteArray)
    (hzSz : z.size = 432) (hetaSz : etaBytes.size = 24) (hbetaSz : betaBytes.size = 24)
    (hzCan : ∀ i < 18, (decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))).canonical)
    (hetaCan : (decodeEF3_24 etaBytes).canonical)
    (hbetaCan : (decodeEF3_24 betaBytes).canonical) :
    let zs := fun i => decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))
    let midZero := EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.mul (EF3.mul (zs 0) (EF3.oneMinus (zs 3)))
      (EF3.oneMinus (zs 4))) (EF3.oneMinus (zs 5))) (EF3.oneMinus (zs 6))) (EF3.oneMinus (zs 7))) (EF3.oneMinus (zs 8))
    let laneW := EF3.add (EF3.add (EF3.mul (EF3.oneMinus (zs 1)) (EF3.oneMinus (zs 2)))
      (EF3.mul (EF3.mul (zs 1) (EF3.oneMinus (zs 2))) ⟨0, 1, 0⟩))
      (EF3.mul (EF3.mul (EF3.oneMinus (zs 1)) (zs 2)) ⟨0, 0, 1⟩)
    let pref := EF3.mul midZero laneW
    let w0 := EF3.mul (EF3.oneMinus (zs 16)) (EF3.oneMinus (zs 17))
    let w1 := EF3.mul (zs 16) (EF3.oneMinus (zs 17))
    let w2 := EF3.mul (EF3.oneMinus (zs 16)) (zs 17)
    let w3 := EF3.mul (zs 16) (zs 17)
    let eq7Rev := (m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)).drop 8
    RunsTo 10973
      { ops := m2v2FnOps_88, ip := 0, codeSep := cs,
        stack := handoff :: betaBytes :: etaBytes :: rZc :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 116, codeSep := cs,
        stack := eq7Rev.map encodeScriptNum ++
                 encodeScriptNum (pack17 (decodeEF3_24 betaBytes)) ::
                 encodeScriptNum (pack17 (decodeEF3_24 etaBytes)) ::
                 handoff :: rZc :: rest,
        altStack := encodeScriptNum (pack17 w3) :: encodeScriptNum (pack17 w2) ::
                    encodeScriptNum (pack17 w1) :: encodeScriptNum (pack17 w0) ::
                    encodeScriptNum (pack17 pref) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := w0_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk2 := w0_lk_n htbl 2 (by decide) (by decide) m2v2FnBody_48 m2v2FnLookup_48
  have hlk3 := w0_lk_n htbl 3 (by decide) (by decide) m2v2FnBody_49 m2v2FnLookup_49
  have hlk4 := w0_lk_n htbl 4 (by decide) (by decide) m2v2FnBody_50 m2v2FnLookup_50
  have hlk8 := w0_lk_n htbl 8 (by decide) (by decide) m2v2FnBody_54 m2v2FnLookup_54
  have hlk5 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_5
  have hlk28 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_28
  have hlk34 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_34
  have hlk86 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_86
  let zs := fun i => decodeEF3_24 (z.extract (24 * i) (24 * (i + 1)))
  have hzsC : ∀ i < 18, (zs i).canonical := hzCan
  let m3 := EF3.mul (zs 0) (EF3.oneMinus (zs 3))
  let m4 := EF3.mul m3 (EF3.oneMinus (zs 4))
  let m5 := EF3.mul m4 (EF3.oneMinus (zs 5))
  let m6 := EF3.mul m5 (EF3.oneMinus (zs 6))
  let m7 := EF3.mul m6 (EF3.oneMinus (zs 7))
  let midZero := EF3.mul m7 (EF3.oneMinus (zs 8))
  -- Part 0a: ip = 0..41 (z0, midZero, z1, z2, 1-z1, 1-z2)
  have h0a : RunsTo 751
      { ops := m2v2FnOps_88, ip := 0, codeSep := cs,
        stack := handoff :: betaBytes :: etaBytes :: rZc :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 41, codeSep := cs,
        stack := encodeScriptNum (pack17 (EF3.oneMinus (zs 2))) ::
                 encodeScriptNum (pack17 (EF3.oneMinus (zs 1))) ::
                 encodeScriptNum (pack17 (zs 2)) ::
                 encodeScriptNum (pack17 (zs 1)) ::
                 encodeScriptNum (pack17 midZero) ::
                 handoff :: betaBytes :: etaBytes :: rZc :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+22)+(1+(1+(1+(1+((1+97)+(1+(1+((1+97)+(1+(1+((1+97)+(1+(1+((1+97)+(1+(1+((1+97)+(1+(1+((1+97)+(1+(1+((1+22)+(1+(1+(1+(1+((1+22)+(1+(1+(1+((1+31)+(1+(1+(1+((1+31)+0)))))))))))))))))))))))))))))))))))))))) = 751)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 0 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 1 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 2 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 3 (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 4 (by decide))
      hlk8 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, z, 0, _, by omega, fitsNum_small 0 (by decide), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 5 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 6 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 7 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_72]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 8 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn34_EQ0_STEP hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 9 (by decide))
      hlk34 decode_m2v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, z, 72, zs 0, handoff, betaBytes, etaBytes, rZc, z, rest,
        by omega, fitsNum_small 72 (by decide), hzsC 3 (by decide), hzsC 0 (by decide), rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 10 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_96]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 11 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn34_EQ0_STEP hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 12 (by decide))
      hlk34 decode_m2v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, z, 96, m3, handoff, betaBytes, etaBytes, rZc, z, rest,
        by omega, fitsNum_small 96 (by decide), hzsC 4 (by decide), sc_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 13 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_120]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 14 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn34_EQ0_STEP hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 15 (by decide))
      hlk34 decode_m2v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, z, 120, m4, handoff, betaBytes, etaBytes, rZc, z, rest,
        by omega, fitsNum_small 120 (by decide), hzsC 5 (by decide), sc_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 16 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_144]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 17 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn34_EQ0_STEP hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 18 (by decide))
      hlk34 decode_m2v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, z, 144, m5, handoff, betaBytes, etaBytes, rZc, z, rest,
        by omega, fitsNum_small 144 (by decide), hzsC 6 (by decide), sc_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 19 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_168]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 20 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn34_EQ0_STEP hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 21 (by decide))
      hlk34 decode_m2v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, z, 168, m6, handoff, betaBytes, etaBytes, rZc, z, rest,
        by omega, fitsNum_small 168 (by decide), hzsC 7 (by decide), sc_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 22 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_192]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 23 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn34_EQ0_STEP hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 24 (by decide))
      hlk34 decode_m2v2FnBody_34 ⟨hcfg, htbl, rfl, rfl, rfl, z, 192, m7, handoff, betaBytes, etaBytes, rZc, z, rest,
        by omega, fitsNum_small 192 (by decide), hzsC 8 (by decide), sc_ef3_mul_canon _ _, rfl, rfl⟩
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 25 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 26 (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 27 (by decide))
      hlk8 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, z, 24, _, by omega, fitsNum_small 24 (by decide), rfl, rfl⟩
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 28 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 29 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 30 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_48]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 31 (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 32 (by decide))
      hlk8 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, z, 48, _, by omega, fitsNum_small 48 (by decide), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 33 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 34 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 35 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 36 (by decide))
      hlk5 decode_m2v2FnBody_5 ⟨hcfg, htbl, rfl, rfl, rfl, zs 1, _, hzsC 1 (by decide), rfl, rfl⟩
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 37 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 38 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c0 39 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn5_ONE_MINUS_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 0 (by decide))
      hlk5 decode_m2v2FnBody_5 ⟨hcfg, htbl, rfl, rfl, rfl, zs 2, _, hzsC 2 (by decide), rfl, rfl⟩
    exact runsTo_refl _
  -- Part 0b: ip = 41..75 (laneW, prefix -> altStack)
  let om1 := EF3.oneMinus (zs 1); let om2 := EF3.oneMinus (zs 2)
  have hom1C : om1.canonical := m2v2_ef3_oneMinus_canon _
  have hom2C : om2.canonical := m2v2_ef3_oneMinus_canon _
  have hw1C : (⟨0, 1, 0⟩ : EF3).canonical := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have hw2C : (⟨0, 0, 1⟩ : EF3).canonical := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  let u0 := m2v2MulUnredPk (pack17 om1) (pack17 om2)
  let u1 := m2v2MulUnredPk (pack17 (EF3.mul (zs 1) om2)) (pack17 ⟨0, 1, 0⟩)
  let u2 := m2v2MulUnredPk (pack17 (EF3.mul om1 (zs 2))) (pack17 ⟨0, 0, 1⟩)
  have ⟨hu0B, hu0U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound om1 hom1C) ((Nat.one_mul PNat).symm ▸ pack17_packedBound om2 hom2C)
  have ⟨hu1B, hu1U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound (EF3.mul (zs 1) om2) (sc_ef3_mul_canon _ _)) ((Nat.one_mul PNat).symm ▸ pack17_packedBound ⟨0, 1, 0⟩ hw1C)
  have ⟨hu2B, hu2U⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound (EF3.mul om1 (zs 2)) (sc_ef3_mul_canon _ _)) ((Nat.one_mul PNat).symm ▸ pack17_packedBound ⟨0, 0, 1⟩ hw2C)
  have h15le : 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h30le : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h45le : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have hfu0 : FitsNum u0 := packedBound_fitsNum h15le hu0B
  have hfu1 : FitsNum u1 := packedBound_fitsNum h15le hu1B
  have hfu2 : FitsNum u2 := packedBound_fitsNum h15le hu2B
  have hfu01 : FitsNum (u0 + u1) := packedBound_fitsNum h30le (sc_packedBound_add hu0B hu1B)
  have hfu012 : FitsNum (u0 + u1 + u2) := packedBound_fitsNum h45le (sc_packedBound_add (sc_packedBound_add hu0B hu1B) hu2B)
  have huLane : unpack17 (u0 + u1 + u2) =
      EF3.add (EF3.add (EF3.mul om1 om2) (EF3.mul (EF3.mul (zs 1) om2) ⟨0, 1, 0⟩))
              (EF3.mul (EF3.mul om1 (zs 2)) ⟨0, 0, 1⟩) := by
    rw [m2v2_unpack17_add (sc_packedBound_add hu0B hu1B) hu2B (Nat.le_trans h45le h128lt),
        m2v2_unpack17_add hu0B hu1B (Nat.le_trans h30le h128lt),
        hu0U, hu1U, hu2U,
        sc_unpack17_pack17 hom1C, sc_unpack17_pack17 hom2C,
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 hw1C,
        sc_unpack17_pack17 (sc_ef3_mul_canon _ _), sc_unpack17_pack17 hw2C]
  let laneW := EF3.add (EF3.add (EF3.mul om1 om2) (EF3.mul (EF3.mul (zs 1) om2) ⟨0, 1, 0⟩))
                       (EF3.mul (EF3.mul om1 (zs 2)) ⟨0, 0, 1⟩)
  let pref := EF3.mul midZero laneW
  have h0b : RunsTo 192
      { ops := m2v2FnOps_88, ip := 41, codeSep := cs,
        stack := encodeScriptNum (pack17 om2) :: encodeScriptNum (pack17 om1) ::
                 encodeScriptNum (pack17 (zs 2)) :: encodeScriptNum (pack17 (zs 1)) ::
                 encodeScriptNum (pack17 midZero) :: handoff :: betaBytes :: etaBytes :: rZc :: z :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 75, codeSep := cs,
        stack := handoff :: betaBytes :: etaBytes :: rZc :: z :: rest,
        altStack := encodeScriptNum (pack17 pref) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+((1+11)+(1+(1+(1+(1+((1+34)+(1+(1+((1+11)+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+((1+11)+(1+(1+(1+(1+((1+23)+(1+(1+(1+((1+34)+(1+0))))))))))))))))))))))))))))))))) = 192)
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 1 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 2 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 3 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 4 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 5 (by decide))
    apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 6 (by decide))
      hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 om1, pack17 om2, _, by decide, by decide, by decide,
        (Nat.one_mul PNat).symm ▸ pack17_packedBound om1 hom1C, (Nat.one_mul PNat).symm ▸ pack17_packedBound om2 hom2C, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 7 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 8 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 9 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 10 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 11 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, zs 1, om2, _, hzsC 1 (by decide), hom2C, rfl, rfl⟩
    apply rt_push (.direct 18) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 12 (by decide)) (by decide) (by decide)
    rw [m2v2_w0_enc_w1]
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 13 (by decide))
    apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 14 (by decide))
      hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (EF3.mul (zs 1) om2), pack17 ⟨0, 1, 0⟩, _,
        by decide, by decide, by decide, (Nat.one_mul PNat).symm ▸ pack17_packedBound _ (sc_ef3_mul_canon _ _),
        (Nat.one_mul PNat).symm ▸ pack17_packedBound _ hw1C, rfl, rfl⟩
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 15 (by decide))
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 16 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 17 (by decide)) hfu0 hfu1 hfu01
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 18 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 19 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 20 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 21 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, om1, zs 2, _, hom1C, hzsC 2 (by decide), rfl, rfl⟩
    apply rt_push (.direct 35) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 22 (by decide)) (by decide) (by decide)
    rw [m2v2_w0_enc_w2]
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 23 (by decide))
    apply rt_invoke cert_m2v2_fn49_MULE_UNRED_PK_gen hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 24 (by decide))
      hlk3 decode_m2v2FnBody_49 ⟨hcfg, rfl, rfl, rfl, 1, 1, pack17 (EF3.mul om1 (zs 2)), pack17 ⟨0, 0, 1⟩, _,
        by decide, by decide, by decide, (Nat.one_mul PNat).symm ▸ pack17_packedBound _ (sc_ef3_mul_canon _ _),
        (Nat.one_mul PNat).symm ▸ pack17_packedBound _ hw2C, rfl, rfl⟩
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 25 (by decide))
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 26 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 27 (by decide)) hfu01 hfu2 hfu012
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 28 (by decide))
    apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 29 (by decide))
      hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, u0 + u1 + u2, _, packedBound_mono h45le (sc_packedBound_add (sc_packedBound_add hu0B hu1B) hu2B), rfl, rfl⟩
    rw [huLane]
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 30 (by decide))
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 31 (by decide))
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 32 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 33 (by decide))
      hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, midZero, laneW, _, sc_ef3_mul_canon _ _, sc_ef3_add_canon _ _, rfl, rfl⟩
    apply rt_toAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 34 (by decide))
    exact runsTo_refl _
  -- Part 0c: ip = 75..116 (eqHi -> altStack, unpack eta & betaLu, EXPAND_EQ z[9..16), drop 8)
  have h2le : 2 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfPP : FitsNum P_PACKED := packedBound_fitsNum h2le m2v2_pb_P_PACKED
  have hfPP1 : FitsNum (P_PACKED + 1) := packedBound_fitsNum h2le m2v2_pb_P_PACKED_add1
  have ⟨hom16B, hom16U⟩ := m2v2_pb_oneMinus_unred (zs 16) (hzsC 16 (by decide))
  have hf16 : FitsNum (pack17 (zs 16)) := packedBound_fitsNum (M := PNat) (by unfold PNat; decide) (pack17_packedBound _ (hzsC 16 (by decide)))
  have hfom16 : FitsNum (P_PACKED + 1 - pack17 (zs 16)) := packedBound_fitsNum h2le hom16B
  have hzRemSz : (z.extract 216 z.size).size = 216 := by rw [ba_size_extract z 216 z.size (by omega)]; omega
  have hz216 : (z.extract 216 z.size).extract 0 168 = z.extract 216 384 := by
    have := ba_extract_extract z 216 z.size 0 168 (by omega) (by omega); simpa using this
  have hzSubSz : (z.extract 216 384).size = 24 * 7 := by rw [ba_size_extract z 216 384 (by decide)]; omega
  have hzSubCan : ∀ i < 7, (decodeEF3_24 ((z.extract 216 384).extract (24 * i) (24 * (i + 1)))).canonical := by
    intro i hi
    have he := ba_extract_extract z 216 384 (24 * i) 24 (by omega) (by omega)
    rw [show 24 * i + 24 = 24 * (i + 1) by omega, show 216 + 24 * i = 24 * (9 + i) by omega,
        show 24 * (9 + i) + 24 = 24 * (9 + i + 1) by omega] at he
    rw [he]; exact hzCan (9 + i) (by omega)
  let eqFull := m2v2ExpandEqSpec (decodeEF3List (z.extract 216 384) 7)
  have heqLen : eqFull.length = 128 := by
    dsimp [eqFull]; rw [m2v2ExpandEqSpec_length]; simp [decodeEF3List]
  have hDrop8 : ∀ (xs : List ByteArray) (r : List ByteArray), xs.length = 128 →
      ∃ a0 a1 a2 a3 a4 a5 a6 a7, xs ++ r = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: (xs.drop 8 ++ r) := by
    intro xs r hlen
    rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, tl⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen)
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  have h0c : RunsTo 10030
      { ops := m2v2FnOps_88, ip := 75, codeSep := cs,
        stack := handoff :: betaBytes :: etaBytes :: rZc :: z :: rest,
        altStack := encodeScriptNum (pack17 pref) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 116, codeSep := cs,
        stack := (eqFull.drop 8).map encodeScriptNum ++
                 encodeScriptNum (pack17 (decodeEF3_24 betaBytes)) ::
                 encodeScriptNum (pack17 (decodeEF3_24 etaBytes)) ::
                 handoff :: rZc :: rest,
        altStack := encodeScriptNum (pack17 (EF3.mul (zs 16) (zs 17))) ::
                    encodeScriptNum (pack17 (EF3.mul (EF3.oneMinus (zs 16)) (zs 17))) ::
                    encodeScriptNum (pack17 (EF3.mul (zs 16) (EF3.oneMinus (zs 17)))) ::
                    encodeScriptNum (pack17 (EF3.mul (EF3.oneMinus (zs 16)) (EF3.oneMinus (zs 17)))) ::
                    encodeScriptNum (pack17 pref) :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+((1+22)+(1+(1+(1+(1+((1+22)+(1+(1+(1+(1+((1+1)+(1+(1+(1+(1+((1+212)+(1+(1+(1+((1+30)+(1+(1+((1+30)+(1+(1+(1+(1+(1+(1+(1+(1+(1+((1+(11+92*7+71*(2^7-1)))+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))))))))) = 10030)
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 35 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 36 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 37 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_384]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 38 (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c1 39 (by decide))
      hlk8 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, z, 384, _, by omega, fitsNum_small 384 (by decide), rfl, rfl⟩
    apply rt_smallInt 5 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 0 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 1 (by decide)) (fitsNum_small 5 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 2 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_408]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 3 (by decide))
    apply rt_invoke cert_m2v2_fn54_SLICE24_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 4 (by decide))
      hlk8 decode_m2v2FnBody_54 ⟨hcfg, rfl, rfl, rfl, z, 408, _, by omega, fitsNum_small 408 (by decide), rfl, rfl⟩
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 5 (by decide))
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 6 (by decide))
    apply rt_over hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 7 (by decide))
    apply rt_smallInt 2 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 8 (by decide))
    apply rt_invoke cert_m2v2_fn48_P_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 9 (by decide))
      hlk2 decode_m2v2FnBody_48 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 10 (by decide)) hfPP hfPP1
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 11 (by decide))
    apply rt_sub hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 12 (by decide)) hfPP1 hf16 hfom16
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 13 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn28_EQ2_EXPAND_TOALT hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 14 (by decide))
      hlk28 decode_m2v2FnBody_28 ⟨hcfg, htbl, rfl, rfl, P_PACKED + 1 - pack17 (zs 16), zs 17, zs 16, _,
        packedBound_mono h2le hom16B, hzsC 17 (by decide), hzsC 16 (by decide), rfl, rfl, rfl⟩
    rw [hom16U]
    apply rt_toAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 15 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 16 (by decide))
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 17 (by decide))
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 18 (by decide))
      hlk4 decode_m2v2FnBody_50 ⟨hcfg, rfl, rfl, rfl, etaBytes, _, hetaSz, hetaCan, rfl, rfl⟩
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 19 (by decide))
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 20 (by decide))
    apply rt_invoke cert_m2v2_fn50_UNP_EF_PK17 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 21 (by decide))
      hlk4 decode_m2v2FnBody_50 ⟨hcfg, rfl, rfl, rfl, betaBytes, _, hbetaSz, hbetaCan, rfl, rfl⟩
    apply rt_smallInt 4 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 22 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 23 (by decide)) (fitsNum_small 4 (by decide)) rfl
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 24 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_216]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 25 (by decide)) (fitsNum_small 216 (by decide)) (by omega)
    apply rt_nip hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 26 (by decide))
    apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 27 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_168]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 28 (by decide)) (fitsNum_small 168 (by decide)) (by rw [hzRemSz]; decide)
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 29 (by decide))
    rw [hz216]
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 30 (by decide)) (by decide) (by decide)
    apply rt_invoke cert_m2v2_fn86_EXPAND_EQ hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 31 (by decide))
      hlk86 decode_m2v2FnBody_86 ⟨hcfg, htbl, rfl, rfl, 7, z.extract 216 384, _, by decide, by decide, hzSubSz, hzSubCan, rfl, rfl, rfl⟩
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hEq8⟩ := hDrop8 (eqFull.map encodeScriptNum) _ (by rw [List.length_map, heqLen])
    rw [hEq8]
    apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 32 (by decide))
    apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 33 (by decide))
    apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 34 (by decide))
    apply rt_2drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c2 35 (by decide))
    rw [← List.map_drop]
    exact runsTo_refl _
  exact rt_cast_cost (rfl : 751 + 192 + 10030 = 10973) (runsTo_trans (runsTo_trans h0a h0b) h0c)

/-! ## Section 3: `fn88_phase1` (`ip = 116..277`, exact cost `1,291`) -/

private theorem m2v2_slice_append {α : Type} (xs : List α) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take (c - b) = (xs.drop a).take (c - a) := by
  have h1 : xs.drop b = (xs.drop a).drop (b - a) := by rw [List.drop_drop, show a + (b - a) = b by omega]
  rw [h1]
  have hgen : ∀ (ys : List α) (m n : Nat), ys.take m ++ (ys.drop m).take n = ys.take (m + n) := by
    intro ys; induction ys with
    | nil => intro m n; simp
    | cons y yt ih =>
      intro m n; cases m with
      | zero => simp
      | succ m' => simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add, ih]
  rw [hgen, show b - a + (c - b) = c - a by omega]

/-- Helper wrapping one complete `pack51` block (`OP_0; PUSH n; OP_BEGIN ... OP_UNTIL; OP_DROP; OP_TOALTSTACK`,
    15 ops, exact cost `10 * n + 5`). -/
private theorem fn88_pack51_block {ip0 : Nat}
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (n : Nat) (hn1 : 1 ≤ n) (hnMax : n ≤ 100)
    (hip : ip0 + 15 ≤ m2v2FnOps_88.size)
    (hPush : m2v2FnOps_88[ip0 + 1]'(by omega) =
      if n ≤ 16 then .opSmallInt n else .push (.direct 1) (encodeScriptNum (Int.ofNat n)))
    (h0 : m2v2FnOps_88[ip0]'(by omega) = .push .op0 ByteArray.empty)
    (h2 : m2v2FnOps_88[ip0 + 2]'(by omega) = .opBegin)
    (h3 : m2v2FnOps_88[ip0 + 3]'(by omega) = .opRot)
    (h4 : m2v2FnOps_88[ip0 + 4]'(by omega) = .push (.direct 1) (ByteArray.mk #[0x33]))
    (h5 : m2v2FnOps_88[ip0 + 5]'(by omega) = .opNum2Bin)
    (h6 : m2v2FnOps_88[ip0 + 6]'(by omega) = .opRot)
    (h7 : m2v2FnOps_88[ip0 + 7]'(by omega) = .opCat)
    (h8 : m2v2FnOps_88[ip0 + 8]'(by omega) = .opSwap)
    (h9 : m2v2FnOps_88[ip0 + 9]'(by omega) = .op1Sub)
    (h10 : m2v2FnOps_88[ip0 + 10]'(by omega) = .opDup)
    (h11 : m2v2FnOps_88[ip0 + 11]'(by omega) = .opNot)
    (h12 : m2v2FnOps_88[ip0 + 12]'(by omega) = .opUntil)
    (h13 : m2v2FnOps_88[ip0 + 13]'(by omega) = .opDrop)
    (h14 : m2v2FnOps_88[ip0 + 14]'(by omega) = .opToAltStack)
    (hMin : n > 16 → isMinimalPush (.direct 1) (encodeScriptNum (Int.ofNat n)) = true ∧
                     (encodeScriptNum (Int.ofNat n)).data.size ≤ 10000)
    (ws : List Int) (hwLen : ws.length = n) (hwB : ∀ w ∈ ws, PackedBound (8 * PNat) w)
    (rest alt : List ByteArray) :
    RunsTo (10 * n + 5)
      { ops := m2v2FnOps_88, ip := ip0, codeSep := cs,
        stack := ws.reverse.map encodeScriptNum ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := ip0 + 15, codeSep := cs,
        stack := rest,
        altStack := m2v2Pack51Asc ws :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hPre : RunsTo 3
      { ops := m2v2FnOps_88, ip := ip0, codeSep := cs,
        stack := ws.reverse.map encodeScriptNum ++ rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := ip0 + 3, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat n) :: ByteArray.empty :: (ws.reverse.map encodeScriptNum ++ rest),
        altStack := alt, controlStack := .loop (ip0 + 2) false :: ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1 + (1 + 1) = 3)
    apply rt_push .op0 ByteArray.empty hcfg hact (by omega) h0 (by decide) (by decide)
    by_cases hle : n ≤ 16
    · rw [ite_eq_left hle] at hPush
      apply rt_smallInt n hact (by omega) hPush
      exact runsTo_begin _ rfl hact (by change ip0 + 2 < m2v2FnOps_88.size; omega) h2
    · rw [ite_eq_right hle] at hPush
      have ⟨hm, hs⟩ := hMin (by omega)
      apply rt_push (.direct 1) _ hcfg hact (by omega) hPush hm hs
      exact runsTo_begin _ rfl hact (by change ip0 + 2 < m2v2FnOps_88.size; omega) h2
  have hCore := fn88_pack51_loop_core (ops := m2v2FnOps_88) (ip0 := ip0 + 2) tx idx cfg hcfg fn cs ctrl hact
    (by omega) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 n hn1 hnMax ws hwLen hwB ByteArray.empty (by change 0 + 51 * n ≤ 10000; omega) rest alt
  have hnil : m2v2Pack51Asc ws ++ ByteArray.empty = m2v2Pack51Asc ws := by
    apply ba_ext; simp only [ba_data_append]; exact Array.append_empty
  rw [hnil] at hCore
  have hPost : RunsTo 2
      { ops := m2v2FnOps_88, ip := ip0 + 13, codeSep := cs,
        stack := encodeScriptNum (Int.ofNat 0) :: m2v2Pack51Asc ws :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := ip0 + 15, codeSep := cs,
        stack := rest,
        altStack := m2v2Pack51Asc ws :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1 + (1 + 0) = 2)
    apply rt_drop hact (by omega) h13
    apply rt_toAlt hact (by omega) h14
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hPre hCore) hPost)

theorem fn88_phase1
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (cs : Nat) (ctrl : List ControlEntry)
    (hact : executionIsActive ctrl = true)
    (eq7Asc : List Int) (heqLen : eq7Asc.length = 128)
    (heqB : ∀ w ∈ eq7Asc, PackedBound (8 * PNat) w)
    (betaPk etaPk handoff rZc : ByteArray) (rest alt : List ByteArray) :
    let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
    RunsTo 1291
      { ops := m2v2FnOps_88, ip := 116, codeSep := cs,
        stack := ((eq7Asc.take 120).reverse).map encodeScriptNum ++
                 betaPk :: etaPk :: handoff :: rZc :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 277, codeSep := cs,
        stack := sl 0 100 :: sl 55 120 :: sl 75 120 :: sl 40 75 ::
                 sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: etaPk :: handoff :: rZc :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  let w0 := (eq7Asc.drop 0).take 15
  let w1 := (eq7Asc.drop 15).take 25
  let w2 := (eq7Asc.drop 40).take 8
  let w3 := (eq7Asc.drop 48).take 7
  let w4 := (eq7Asc.drop 55).take 20
  let w5 := (eq7Asc.drop 75).take 25
  let w6 := (eq7Asc.drop 100).take 20
  have hwB : ∀ a b, ∀ w ∈ (eq7Asc.drop a).take b, PackedBound (8 * PNat) w := fun a b w hw =>
    heqB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  have hPart : eq7Asc.take 120 = w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 := by
    have h01 := m2v2_slice_append eq7Asc 0 15 40 (by decide) (by decide)
    have h02 := m2v2_slice_append eq7Asc 0 40 48 (by decide) (by decide)
    have h03 := m2v2_slice_append eq7Asc 0 48 55 (by decide) (by decide)
    have h04 := m2v2_slice_append eq7Asc 0 55 75 (by decide) (by decide)
    have h05 := m2v2_slice_append eq7Asc 0 75 100 (by decide) (by decide)
    have h06 := m2v2_slice_append eq7Asc 0 100 120 (by decide) (by decide)
    change (eq7Asc.drop 0).take (120 - 0) = _
    rw [← h06, ← h05, ← h04, ← h03, ← h02, ← h01]
  have hRevSplit : ((eq7Asc.take 120).reverse).map encodeScriptNum ++ (betaPk :: etaPk :: handoff :: rZc :: rest) =
      w6.reverse.map encodeScriptNum ++ (w5.reverse.map encodeScriptNum ++ (w4.reverse.map encodeScriptNum ++
      (w3.reverse.map encodeScriptNum ++ (w2.reverse.map encodeScriptNum ++ (w1.reverse.map encodeScriptNum ++
      (w0.reverse.map encodeScriptNum ++ (betaPk :: etaPk :: handoff :: rZc :: rest))))))) := by
    rw [hPart]; simp only [List.reverse_append, List.map_append, List.append_assoc]
  rw [hRevSplit]
  let r0 := betaPk :: etaPk :: handoff :: rZc :: rest
  let r1 := w0.reverse.map encodeScriptNum ++ r0
  let r2 := w1.reverse.map encodeScriptNum ++ r1
  let r3 := w2.reverse.map encodeScriptNum ++ r2
  let r4 := w3.reverse.map encodeScriptNum ++ r3
  let r5 := w4.reverse.map encodeScriptNum ++ r4
  let r6 := w5.reverse.map encodeScriptNum ++ r5
  let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
  have hL6 := fn88_pack51_block (ip0 := 116) tx idx cfg hcfg fn cs ctrl hact 20 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c2 37 (by decide), ite_eq_right (by decide), ← m2v2_w0_enc_20]; rfl)
    (fn88_op_c2 36 (by decide)) (fn88_op_c2 38 (by decide)) (fn88_op_c2 39 (by decide))
    (fn88_op_c3 0 (by decide)) (fn88_op_c3 1 (by decide)) (fn88_op_c3 2 (by decide))
    (fn88_op_c3 3 (by decide)) (fn88_op_c3 4 (by decide)) (fn88_op_c3 5 (by decide))
    (fn88_op_c3 6 (by decide)) (fn88_op_c3 7 (by decide)) (fn88_op_c3 8 (by decide))
    (fn88_op_c3 9 (by decide)) (fn88_op_c3 10 (by decide))
    (fun _ => by rw [← m2v2_w0_enc_20]; exact ⟨by decide, by decide⟩)
    w6 (by dsimp [w6]; simp [List.length_take, List.length_drop, heqLen]) (hwB 100 20) r6 alt
  have hL5 := fn88_pack51_block (ip0 := 131) tx idx cfg hcfg fn cs ctrl hact 25 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c3 12 (by decide), ite_eq_right (by decide), ← m2v2_w0_enc_25]; rfl)
    (fn88_op_c3 11 (by decide)) (fn88_op_c3 13 (by decide)) (fn88_op_c3 14 (by decide))
    (fn88_op_c3 15 (by decide)) (fn88_op_c3 16 (by decide)) (fn88_op_c3 17 (by decide))
    (fn88_op_c3 18 (by decide)) (fn88_op_c3 19 (by decide)) (fn88_op_c3 20 (by decide))
    (fn88_op_c3 21 (by decide)) (fn88_op_c3 22 (by decide)) (fn88_op_c3 23 (by decide))
    (fn88_op_c3 24 (by decide)) (fn88_op_c3 25 (by decide))
    (fun _ => by rw [← m2v2_w0_enc_25]; exact ⟨by decide, by decide⟩)
    w5 (by dsimp [w5]; simp [List.length_take, List.length_drop, heqLen]) (hwB 75 25) r5 (sl 100 120 :: alt)
  have hL4 := fn88_pack51_block (ip0 := 146) tx idx cfg hcfg fn cs ctrl hact 20 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c3 27 (by decide), ite_eq_right (by decide), ← m2v2_w0_enc_20]; rfl)
    (fn88_op_c3 26 (by decide)) (fn88_op_c3 28 (by decide)) (fn88_op_c3 29 (by decide))
    (fn88_op_c3 30 (by decide)) (fn88_op_c3 31 (by decide)) (fn88_op_c3 32 (by decide))
    (fn88_op_c3 33 (by decide)) (fn88_op_c3 34 (by decide)) (fn88_op_c3 35 (by decide))
    (fn88_op_c3 36 (by decide)) (fn88_op_c3 37 (by decide)) (fn88_op_c3 38 (by decide))
    (fn88_op_c3 39 (by decide)) (fn88_op_c4 0 (by decide))
    (fun _ => by rw [← m2v2_w0_enc_20]; exact ⟨by decide, by decide⟩)
    w4 (by dsimp [w4]; simp [List.length_take, List.length_drop, heqLen]) (hwB 55 20) r4 (sl 75 100 :: sl 100 120 :: alt)
  have hL3 := fn88_pack51_block (ip0 := 161) tx idx cfg hcfg fn cs ctrl hact 7 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c4 2 (by decide), ite_eq_left (by decide)]; rfl)
    (fn88_op_c4 1 (by decide)) (fn88_op_c4 3 (by decide)) (fn88_op_c4 4 (by decide))
    (fn88_op_c4 5 (by decide)) (fn88_op_c4 6 (by decide)) (fn88_op_c4 7 (by decide))
    (fn88_op_c4 8 (by decide)) (fn88_op_c4 9 (by decide)) (fn88_op_c4 10 (by decide))
    (fn88_op_c4 11 (by decide)) (fn88_op_c4 12 (by decide)) (fn88_op_c4 13 (by decide))
    (fn88_op_c4 14 (by decide)) (fn88_op_c4 15 (by decide))
    (fun h => by omega)
    w3 (by dsimp [w3]; simp [List.length_take, List.length_drop, heqLen]) (hwB 48 7) r3 (sl 55 75 :: sl 75 100 :: sl 100 120 :: alt)
  have hL2 := fn88_pack51_block (ip0 := 176) tx idx cfg hcfg fn cs ctrl hact 8 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c4 17 (by decide), ite_eq_left (by decide)]; rfl)
    (fn88_op_c4 16 (by decide)) (fn88_op_c4 18 (by decide)) (fn88_op_c4 19 (by decide))
    (fn88_op_c4 20 (by decide)) (fn88_op_c4 21 (by decide)) (fn88_op_c4 22 (by decide))
    (fn88_op_c4 23 (by decide)) (fn88_op_c4 24 (by decide)) (fn88_op_c4 25 (by decide))
    (fn88_op_c4 26 (by decide)) (fn88_op_c4 27 (by decide)) (fn88_op_c4 28 (by decide))
    (fn88_op_c4 29 (by decide)) (fn88_op_c4 30 (by decide))
    (fun h => by omega)
    w2 (by dsimp [w2]; simp [List.length_take, List.length_drop, heqLen]) (hwB 40 8) r2 (sl 48 55 :: sl 55 75 :: sl 75 100 :: sl 100 120 :: alt)
  have hL1 := fn88_pack51_block (ip0 := 191) tx idx cfg hcfg fn cs ctrl hact 25 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c4 32 (by decide), ite_eq_right (by decide), ← m2v2_w0_enc_25]; rfl)
    (fn88_op_c4 31 (by decide)) (fn88_op_c4 33 (by decide)) (fn88_op_c4 34 (by decide))
    (fn88_op_c4 35 (by decide)) (fn88_op_c4 36 (by decide)) (fn88_op_c4 37 (by decide))
    (fn88_op_c4 38 (by decide)) (fn88_op_c4 39 (by decide)) (fn88_op_c5 0 (by decide))
    (fn88_op_c5 1 (by decide)) (fn88_op_c5 2 (by decide)) (fn88_op_c5 3 (by decide))
    (fn88_op_c5 4 (by decide)) (fn88_op_c5 5 (by decide))
    (fun _ => by rw [← m2v2_w0_enc_25]; exact ⟨by decide, by decide⟩)
    w1 (by dsimp [w1]; simp [List.length_take, List.length_drop, heqLen]) (hwB 15 25) r1 (sl 40 48 :: sl 48 55 :: sl 55 75 :: sl 75 100 :: sl 100 120 :: alt)
  have hL0 := fn88_pack51_block (ip0 := 206) tx idx cfg hcfg fn cs ctrl hact 15 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (by rw [fn88_op_c5 7 (by decide), ite_eq_left (by decide)]; rfl)
    (fn88_op_c5 6 (by decide)) (fn88_op_c5 8 (by decide)) (fn88_op_c5 9 (by decide))
    (fn88_op_c5 10 (by decide)) (fn88_op_c5 11 (by decide)) (fn88_op_c5 12 (by decide))
    (fn88_op_c5 13 (by decide)) (fn88_op_c5 14 (by decide)) (fn88_op_c5 15 (by decide))
    (fn88_op_c5 16 (by decide)) (fn88_op_c5 17 (by decide)) (fn88_op_c5 18 (by decide))
    (fn88_op_c5 19 (by decide)) (fn88_op_c5 20 (by decide))
    (fun h => by omega)
    w0 (by dsimp [w0]; simp [List.length_take, List.length_drop, heqLen]) (hwB 0 15) r0 (sl 15 40 :: sl 40 48 :: sl 48 55 :: sl 55 75 :: sl 75 100 :: sl 100 120 :: alt)
  have hslCat : ∀ a b c : Nat, a ≤ b → b ≤ c → sl a b ++ sl b c = sl a c := fun a b c hab hbc => by
    dsimp [sl]; rw [← m2v2Pack51Asc_append, m2v2_slice_append eq7Asc a b c hab hbc]
  have hslSz : ∀ a b : Nat, a ≤ b → b ≤ 128 → (sl a b).size = 51 * (b - a) := fun a b hab hb => by
    dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, List.length_drop, heqLen]; omega
  have hCatSz : ∀ a b c : Nat, a ≤ b → b ≤ c → c ≤ 128 → (sl a b ++ sl b c).data.size ≤ 10000 := fun a b c hab hbc hc => by
    change (sl a b ++ sl b c).size ≤ 10000; rw [hslCat a b c hab hbc, hslSz a c (by omega) hc]; omega
  -- Ops 221..277 (56 ops: 7 FROMALT + slice assembly)
  have hGlue : RunsTo 56
      { ops := m2v2FnOps_88, ip := 221, codeSep := cs,
        stack := betaPk :: etaPk :: handoff :: rZc :: rest,
        altStack := sl 0 15 :: sl 15 40 :: sl 40 48 :: sl 48 55 :: sl 55 75 :: sl 75 100 :: sl 100 120 :: alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 277, codeSep := cs,
        stack := sl 0 100 :: sl 55 120 :: sl 75 120 :: sl 40 75 ::
                 sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: etaPk :: handoff :: rZc :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 56)
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 21 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 22 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 23 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 24 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 25 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 26 (by decide))
    apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 27 (by decide))
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 28 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 29 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 30 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 31 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 32 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 33 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 34 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 35 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 36 (by decide)) (hCatSz 0 15 40 (by decide) (by decide) (by decide))
    rw [hslCat 0 15 40 (by decide) (by decide)]
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 37 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 38 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c5 39 (by decide)) (hCatSz 0 40 48 (by decide) (by decide) (by decide))
    rw [hslCat 0 40 48 (by decide) (by decide)]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 0 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 1 (by decide)) (fitsNum_small 0 (by decide)) rfl
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 2 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 3 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 4 (by decide)) (hCatSz 0 48 55 (by decide) (by decide) (by decide))
    rw [hslCat 0 48 55 (by decide) (by decide)]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 5 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 6 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 7 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 8 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 9 (by decide)) (hCatSz 40 48 55 (by decide) (by decide) (by decide))
    rw [hslCat 40 48 55 (by decide) (by decide)]
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 10 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 11 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 12 (by decide)) (hCatSz 40 55 75 (by decide) (by decide) (by decide))
    rw [hslCat 40 55 75 (by decide) (by decide)]
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 13 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 14 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_smallInt 6 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 15 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 16 (by decide)) (fitsNum_small 6 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 17 (by decide)) (hCatSz 75 100 120 (by decide) (by decide) (by decide))
    rw [hslCat 75 100 120 (by decide) (by decide)]
    apply rt_smallInt 7 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 18 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 19 (by decide)) (fitsNum_small 7 (by decide)) rfl
    apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 20 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 21 (by decide)) (fitsNum_small 1 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 22 (by decide)) (hCatSz 55 75 120 (by decide) (by decide) (by decide))
    rw [hslCat 55 75 120 (by decide) (by decide)]
    apply rt_smallInt 3 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 23 (by decide))
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 24 (by decide)) (fitsNum_small 3 (by decide)) rfl
    apply rt_smallInt 9 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 25 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 26 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 27 (by decide)) (hCatSz 0 55 75 (by decide) (by decide) (by decide))
    rw [hslCat 0 55 75 (by decide) (by decide)]
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 28 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 29 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 30 (by decide)) (hCatSz 0 75 100 (by decide) (by decide) (by decide))
    rw [hslCat 0 75 100 (by decide) (by decide)]
    apply rt_smallInt 9 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 31 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 32 (by decide)) (fitsNum_small 9 (by decide)) rfl
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 33 (by decide))
    apply rt_smallInt 8 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 34 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 35 (by decide)) (fitsNum_small 8 (by decide)) rfl
    apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 36 (by decide))
    exact runsTo_refl _
  exact rt_cast_cost (rfl : (10*20+5)+(10*25+5)+(10*20+5)+(10*7+5)+(10*8+5)+(10*25+5)+(10*15+5)+56 = 1291)
    (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans (runsTo_trans hL6 hL5) hL4) hL3) hL2) hL1) hL0) hGlue)

/-! ## Section 4: `fn88_phase2` (`ip = 277..363`, exact cost `6,672`) -/

theorem fn88_phase2
    (tx : Tx) (idx : Nat) (cfg : VmConfig) (hcfg : OkCfg cfg)
    (fn : List (ByteArray × ByteArray)) (htbl : HasWhirM2V2Table fn)
    (cs : Nat) (ctrl : List ControlEntry) (hact : executionIsActive ctrl = true)
    (eq7Asc : List Int) (heqLen : eq7Asc.length = 128)
    (heqB : ∀ w ∈ eq7Asc, PackedBound (8 * PNat) w)
    (eta : EF3) (heta : eta.canonical)
    (betaPk handoff rZc : ByteArray) (rest alt : List ByteArray)
    (hrZcSz : rZc.size = 264)
    (hrZcCan : ∀ j < 11, (decodeEF3_24 (rZc.extract (24 * j) (24 * (j + 1)))).canonical)
    (hhSz : handoff.size = 1520) :
    let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
    let c0 := eq7Asc.getD 0 0
    let sh0 := m2v2ShiftLoopSpec 9 (m2v2DecodeEF3Slice rZc 0 11) ((eq7Asc.drop 1).take 99) c0 (c0 + c0)
    let ep2 := EF3.mul eta eta
    let ep3 := EF3.mul ep2 eta
    let blk0 := EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2)
    let rAll := handoff.extract 440 1160 ++ handoff.extract 80 368
    let sAll := handoff.extract 1160 1400 ++ handoff.extract 32 80
    let muAll := handoff.extract 1400 1520 ++ handoff.extract 392 416
    RunsTo 6672
      { ops := m2v2FnOps_88, ip := 277, codeSep := cs,
        stack := sl 0 100 :: sl 55 120 :: sl 75 120 :: sl 40 75 ::
                 sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rZc :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 363, codeSep := cs,
        stack := sAll :: rAll :: muAll :: encodeScriptNum (pack17 ep3) :: encodeScriptNum (pack17 blk0) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
  have hlk0 := m2v2_lk_0 htbl
  have hlk1 := w0_lk_n htbl 1 (by decide) (by decide) m2v2FnBody_47 m2v2FnLookup_47
  have hlk22 := m2v2FnLookup_of_hasTable htbl m2v2FnLookup_22
  let sl := fun a b => m2v2Pack51Asc ((eq7Asc.drop a).take (b - a))
  let w0100 := (eq7Asc.drop 0).take 100
  let w199 := (eq7Asc.drop 1).take 99
  let c0 := eq7Asc.getD 0 0
  have hw0100Len : w0100.length = 100 := by dsimp [w0100]; simp [List.length_take, heqLen]
  have hw199Len : w199.length = 99 := by dsimp [w199]; simp [List.length_take, List.length_drop, heqLen]
  have hc0B : PackedBound (8 * PNat) c0 := by
    have hgi : c0 = eq7Asc[0]'(by omega) := by dsimp [c0]; unfold List.getD; rw [List.getElem?_eq_getElem (by omega)]; rfl
    rw [hgi]; exact heqB _ (List.getElem_mem _)
  have h8le : 8 * PNat ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have hfc0 : FitsNum c0 := packedBound_fitsNum h8le hc0B
  have hc2B : PackedBound (16 * PNat) (c0 + c0) :=
    (show 8 * PNat + 8 * PNat = 16 * PNat by omega) ▸ sc_packedBound_add hc0B hc0B
  have hfc2 : FitsNum (c0 + c0) := packedBound_fitsNum (M := 16 * PNat) (by unfold PNat; decide) hc2B
  have hSplit0 : (sl 0 100).extract 0 51 = m2v2Pack51 c0 := by
    have h := m2v2Pack51Asc_extract_chunk w0100 0 (by omega)
    have hget : w0100.getD 0 0 = c0 := by
      dsimp [w0100, c0]; unfold List.getD; rw [List.getElem?_take_of_lt (by decide)]; rfl
    rw [hget] at h; simpa [sl, w0100] using h
  have hSplit1 : (sl 0 100).extract 51 (sl 0 100).size = m2v2Pack51Asc w199 := by
    have h := m2v2Pack51Asc_extract_drop w0100 1 (by omega)
    have hdrop : w0100.drop 1 = w199 := by
      dsimp [w0100, w199]; rw [List.drop_take]; rfl
    rw [hdrop] at h
    have hsz : (sl 0 100).size = 51 * w0100.length := m2v2Pack51Asc_size w0100
    rw [hsz]; exact h
  -- 2a: ip = 277..291 (14 ops)
  have h2a : RunsTo 14
      { ops := m2v2FnOps_88, ip := 277, codeSep := cs,
        stack := sl 0 100 :: sl 55 120 :: sl 75 120 :: sl 40 75 ::
                 sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rZc :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 291, codeSep := cs,
        stack := rZc :: encodeScriptNum c0 :: encodeScriptNum (c0 + c0) :: m2v2Pack51Asc w199 ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0))))))))))))) = 14)
    apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 37 (by decide)) (by decide) (by decide); rw [m2v2_enc_51]
    apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 38 (by decide)) (fitsNum_small 51 (by decide))
      (by dsimp [sl]; rw [m2v2Pack51Asc_size]; simp [List.length_take, heqLen])
    rw [hSplit0, hSplit1]
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c6 39 (by decide))
    apply rt_bin2num hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 0 (by decide))
      (by change (m2v2Pack51 c0).size ≤ 10000; rw [m2v2Pack51_size]; decide)
      (by rw [m2v2Pack51_decode hc0B]; exact hfc0)
    rw [m2v2Pack51_decode hc0B]
    apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 1 (by decide)) (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 2 (by decide)) (fitsNum_small 0 (by decide)) rfl
    apply rt_dup hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 3 (by decide))
    apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 4 (by decide)) hfc0 hfc0 hfc2
    apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 5 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 6 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 7 (by decide))
    apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 8 (by decide))
    apply rt_smallInt 13 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 9 (by decide))
    apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 10 (by decide)) (fitsNum_small 13 (by decide)) rfl
    exact runsTo_refl _
  -- 2b: ip = 291..302 (shift loop: 11 × 9 = 99 chunks, cost = 6403)
  have h2b := fn88_shift_loop (ops := m2v2FnOps_88) (ip0 := 291) tx idx cfg hcfg fn htbl cs ctrl hact
    9 (by decide) (ByteArray.mk #[0xcb, 0x01]) m2v2_w0_enc_459 (by decide) (by decide)
    (by rw [m2v2FnOps_88_size]; decide)
    (fn88_op_c7 11 (by decide)) (fn88_op_c7 12 (by decide)) (fn88_op_c7 13 (by decide))
    (fn88_op_c7 14 (by decide)) (fn88_op_c7 15 (by decide)) (fn88_op_c7 16 (by decide))
    (fn88_op_c7 17 (by decide)) (fn88_op_c7 18 (by decide)) (fn88_op_c7 19 (by decide))
    (fn88_op_c7 20 (by decide)) (fn88_op_c7 21 (by decide))
    11 (8 * PNat) (16 * PNat) (by decide) (by decide) rZc hrZcSz hrZcCan
    w199 (by rw [hw199Len]; decide) (by rw [hw199Len]; decide)
    (fun w hw => heqB w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    c0 (c0 + c0) hc0B (by unfold PNat; decide) hc2B (by unfold PNat; decide)
    (sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
     betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rest) alt
  -- Bounds on sh0.1 and sh0.2 after 11 iterations of shift_loop
  let sh0 := m2v2ShiftLoopSpec 9 (m2v2DecodeEF3Slice rZc 0 11) w199 c0 (c0 + c0)
  have hShBounds : ∀ (k : Nat) (rs : List EF3) (ws : List Int) (v s : Int) (Mv Ms : Nat),
      2 ≤ k → (∀ r ∈ rs, r.canonical) → k * rs.length ≤ ws.length → (∀ w ∈ ws, PackedBound (8 * PNat) w) →
      PackedBound Mv v → PackedBound Ms s →
      let res := m2v2ShiftLoopSpec k rs ws v s
      PackedBound (Mv + rs.length * (3 * PNat ^ 2)) res.1 ∧
      PackedBound (Ms + rs.length * (k * (8 * PNat))) res.2 := by
    intro k rs; induction rs with
    | nil => intro ws v s Mv Ms _ _ _ _ hv hs; simpa [m2v2ShiftLoopSpec] using And.intro hv hs
    | cons r tl ih =>
      intro ws v s Mv Ms hk hrc hlen hws hv hs
      simp only [m2v2ShiftLoopSpec, List.length_cons]
      simp only [List.length_cons] at hlen
      have htakeLen : (ws.take k).length = k := by simp [List.length_take]; have : k * 1 ≤ k * (tl.length + 1) := Nat.mul_le_mul_left k (by omega); omega
      have hStepB : PackedBound (Mv + 3 * PNat ^ 2) (m2v2EvalShiftSpec r (ws.take k) v s).1 ∧
                    PackedBound (Ms + k * (8 * PNat)) (m2v2EvalShiftSpec r (ws.take k) v s).2 := by
        cases hrev : (ws.take k).reverse with
        | nil => have := congrArg List.length hrev; simp [htakeLen] at this; omega
        | cons cL rr =>
          unfold m2v2EvalShiftSpec; rw [hrev]; dsimp only
          have hsumAccB : ∀ (ls : List Int) (h0 s0 : Int) (M0 : Nat),
              PackedBound M0 s0 → (∀ w ∈ ls, PackedBound (8 * PNat) w) →
              PackedBound (M0 + ls.length * (8 * PNat)) (m2v2ShiftHornerAcc r ls h0 s0).2 := by
            intro ls; induction ls with
            | nil => intro _ _ _ h0 _; simpa [m2v2ShiftHornerAcc] using h0
            | cons x xt ihx =>
              intro h0 s0 M0 hs0 hls
              simp only [m2v2ShiftHornerAcc, List.length_cons]
              have hrec := ihx (mulCol17Pk (colsk r) (unpack17 h0) + x) (s0 + x) (M0 + 8 * PNat)
                (sc_packedBound_add hs0 (hls x (by simp))) (fun y hy => hls y (by simp [hy]))
              have hEq : M0 + 8 * PNat + xt.length * (8 * PNat) = M0 + (xt.length + 1) * (8 * PNat) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              rw [hEq] at hrec; exact hrec
          have hcLB : PackedBound (8 * PNat) cL := hws cL (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp))
          have hrrB : ∀ w ∈ rr, PackedBound (8 * PNat) w := fun w hw => hws w (List.mem_of_mem_take (by rw [← List.mem_reverse, hrev]; simp [hw]))
          have hrrLen : rr.length + 1 = k := by have := congrArg List.length hrev; simp [htakeLen] at this; omega
          have hsOut := hsumAccB rr cL (s + cL) (Ms + 8 * PNat) (sc_packedBound_add hs hcLB) hrrB
          rw [show Ms + 8 * PNat + rr.length * (8 * PNat) = Ms + k * (8 * PNat) by rw [← hrrLen, Nat.add_mul, Nat.one_mul]; omega] at hsOut
          exact ⟨sc_packedBound_add hv (m2v2_mulCol17Pk_packedBound r _ (hrc r (by simp)) (m2v2_unpack17_canon _)), hsOut⟩
      have ⟨ih1, ih2⟩ := ih (ws.drop k) _ _ (Mv + 3 * PNat ^ 2) (Ms + k * (8 * PNat)) hk
        (fun r' hr' => hrc r' (by simp [hr']))
        (by rw [List.length_drop]; have hkd : k * (tl.length + 1) = k + k * tl.length := by { rw [show tl.length + 1 = 1 + tl.length by omega, Nat.mul_add, Nat.mul_one] }; omega)
        (fun w hw => hws w (List.mem_of_mem_drop hw)) hStepB.1 hStepB.2
      have h1 : Mv + 3 * PNat ^ 2 + tl.length * (3 * PNat ^ 2) = Mv + (tl.length + 1) * (3 * PNat ^ 2) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : Ms + k * (8 * PNat) + tl.length * (k * (8 * PNat)) = Ms + (tl.length + 1) * (k * (8 * PNat)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1] at ih1; rw [h2] at ih2; exact ⟨ih1, ih2⟩
  have hSh0B := hShBounds 9 (m2v2DecodeEF3Slice rZc 0 11) w199 c0 (c0 + c0) (8 * PNat) (16 * PNat) (by decide)
    (by intro r hr; unfold m2v2DecodeEF3Slice at hr; rw [List.mem_map] at hr; rcases hr with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj; simpa using hrZcCan j hj)
    (by unfold m2v2DecodeEF3Slice; simp [hw199Len])
    (fun w hw => heqB w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) hc0B hc2B
  have hsh0Len : (m2v2DecodeEF3Slice rZc 0 11).length = 11 := by unfold m2v2DecodeEF3Slice; simp
  rw [hsh0Len] at hSh0B
  have hsh0VB : PackedBound (128 * 256 ^ 16) sh0.1 := packedBound_mono (by unfold PNat; decide) hSh0B.1
  have hsh0SB : PackedBound (128 * 256 ^ 16) sh0.2 := packedBound_mono (by unfold PNat; decide) hSh0B.2
  -- 2c: ip = 302..363 (blk0, ep3, handoff slicing, exact cost = 255)
  let ep2 := EF3.mul eta eta
  let ep3 := EF3.mul ep2 eta
  let pA := m2v2MulUnredPk (pack17 (unpack17 sh0.2)) (pack17 (EF3.scale eta 1024))
  let pB := m2v2MulUnredPk (pack17 (unpack17 sh0.1)) (pack17 ep2)
  have ⟨hpAB, hpAU⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_unpack17_canon sh0.2))
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_ef3_scale_canon eta 1024))
  have ⟨hpBB, hpBU⟩ := m2v2MulUnredPk_props (ma := 1) (mb := 1) (by decide) (by decide) (by decide)
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound _ (m2v2_unpack17_canon sh0.1))
    ((Nat.one_mul PNat).symm ▸ pack17_packedBound ep2 (sc_ef3_mul_canon _ _))
  have h15le : 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h30le : 15 * (1 * 1) * PNat ^ 2 + 15 * (1 * 1) * PNat ^ 2 ≤ 128 * 256 ^ 16 := by unfold PNat; decide
  have h128lt : 128 * 256 ^ 16 ≤ 256 ^ 17 := by decide
  have huBlk0 : unpack17 (pA + pB) =
      EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2) := by
    rw [m2v2_unpack17_add hpAB hpBB (Nat.le_trans h30le h128lt), hpAU, hpBU,
        sc_unpack17_pack17 (m2v2_ef3_scale_canon _ _), sc_unpack17_pack17 (m2v2_unpack17_canon _),
        sc_unpack17_pack17 (m2v2_unpack17_canon _), sc_unpack17_pack17 (sc_ef3_mul_canon _ _),
        m2v2_ef3_mul_comm (unpack17 sh0.2) (EF3.scale eta 1024)]
  -- Handoff slicing identities
  have hex : ∀ a b c d : Nat, a ≤ b → b ≤ 1520 → c ≤ d → d ≤ b - a →
      (handoff.extract a b).extract c d = handoff.extract (a + c) (a + d) := fun a b c d hab hb hcd hd => by
    have h := ba_extract_extract handoff a b c (d - c) (by omega) (by omega)
    rw [show c + (d - c) = d by omega, show a + c + (d - c) = a + d by omega] at h; exact h
  have hszE : ∀ a b : Nat, a ≤ b → b ≤ 1520 → (handoff.extract a b).size = b - a := fun a b hab hb => by
    rw [ba_size_extract handoff a b hab]; omega
  have h2c : RunsTo 255
      { ops := m2v2FnOps_88, ip := 302, codeSep := cs,
        stack := ByteArray.empty :: encodeScriptNum sh0.1 :: encodeScriptNum sh0.2 :: m2v2Pack51Asc (w199.drop (9 * 11)) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := m2v2FnOps_88, ip := 363, codeSep := cs,
        stack := (handoff.extract 1160 1400 ++ handoff.extract 32 80) ::
                 (handoff.extract 440 1160 ++ handoff.extract 80 368) ::
                 (handoff.extract 1400 1520 ++ handoff.extract 392 416) ::
                 encodeScriptNum (pack17 ep3) ::
                 encodeScriptNum (pack17 (EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2))) ::
                 sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                 betaPk :: encodeScriptNum (pack17 eta) :: rest,
        altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    have h2c1 : RunsTo 220
        { ops := m2v2FnOps_88, ip := 302, codeSep := cs,
          stack := ByteArray.empty :: encodeScriptNum sh0.1 :: encodeScriptNum sh0.2 :: m2v2Pack51Asc (w199.drop (9 * 11)) ::
                   sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                   betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_88, ip := 328, codeSep := cs,
          stack := encodeScriptNum (pack17 ep3) ::
                   encodeScriptNum (pack17 (EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2))) ::
                   sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                   betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+((1+34)+(1+(1+((1+23)+(1+(1+(1+(1+((1+80)+(1+(1+(1+(1+((1+23)+(1+(1+(1+(1+((1+34)+0))))))))))))))))))))))))) = 220)
      apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 22 (by decide))
      apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 23 (by decide))
      apply rt_drop hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 24 (by decide))
      apply rt_smallInt 10 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 25 (by decide))
      apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 26 (by decide)) (fitsNum_small 10 (by decide)) rfl
      apply rt_dup hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 27 (by decide))
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 28 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 29 (by decide))
        hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, eta, eta, _, heta, heta, rfl, rfl⟩
      apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 30 (by decide))
      apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 31 (by decide))
      apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 32 (by decide))
        hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, sh0.2, _, hsh0SB, rfl, rfl⟩
      apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 33 (by decide))
      apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 34 (by decide)) (fitsNum_small 11 (by decide)) rfl
      apply rt_smallInt 10 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 35 (by decide))
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 36 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn22_LSHIFT_CANON_MULEU_PAIR hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 37 (by decide))
        hlk22 decode_m2v2FnBody_22 ⟨hcfg, htbl, rfl, rfl, rfl, 10, PNat, pack17 eta, sh0.1, unpack17 sh0.2, ep2, _,
          by decide, pack17_packedBound eta heta, by unfold PNat; decide, m2v2_unpack17_canon _, sc_ef3_mul_canon _ _, hsh0VB, rfl, rfl⟩
      rw [sc_unpack17_pack17 heta]
      apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 38 (by decide))
      apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c7 39 (by decide))
      apply rt_add hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 0 (by decide))
        (packedBound_fitsNum h15le hpAB) (packedBound_fitsNum h15le hpBB) (packedBound_fitsNum h30le (sc_packedBound_add hpAB hpBB))
      apply rt_smallInt 1 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 1 (by decide))
      apply rt_invoke cert_m2v2_fn47_CANON17_pb hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 2 (by decide))
        hlk1 decode_m2v2FnBody_47 ⟨hcfg, rfl, rfl, rfl, pA + pB, _, packedBound_mono h30le (sc_packedBound_add hpAB hpBB), rfl, rfl⟩
      rw [huBlk0]
      apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 3 (by decide))
      apply rt_smallInt 10 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 4 (by decide))
      apply rt_pick hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 5 (by decide)) (fitsNum_small 10 (by decide)) rfl
      apply rt_push .op0 ByteArray.empty hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 6 (by decide)) (by decide) (by decide)
      apply rt_invoke cert_m2v2_fn46_MULE_PK hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 7 (by decide))
        hlk0 decode_m2v2FnBody_46 ⟨hcfg, rfl, rfl, rfl, ep2, eta, _, sc_ef3_mul_canon _ _, heta, rfl, rfl⟩
      exact runsTo_refl _
    have h2c2 : RunsTo 35
        { ops := m2v2FnOps_88, ip := 328, codeSep := cs,
          stack := encodeScriptNum (pack17 ep3) ::
                   encodeScriptNum (pack17 (EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2))) ::
                   sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                   betaPk :: encodeScriptNum (pack17 eta) :: handoff :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := m2v2FnOps_88, ip := 363, codeSep := cs,
          stack := (handoff.extract 1160 1400 ++ handoff.extract 32 80) ::
                   (handoff.extract 440 1160 ++ handoff.extract 80 368) ::
                   (handoff.extract 1400 1520 ++ handoff.extract 392 416) ::
                   encodeScriptNum (pack17 ep3) ::
                   encodeScriptNum (pack17 (EF3.add (EF3.mul (EF3.scale eta 1024) (unpack17 sh0.2)) (EF3.mul (unpack17 sh0.1) ep2))) ::
                   sl 55 120 :: sl 75 120 :: sl 40 75 :: sl 0 55 :: sl 0 48 :: sl 15 40 :: sl 0 15 ::
                   betaPk :: encodeScriptNum (pack17 eta) :: rest,
          altStack := alt, controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
      apply rt_cast_cost (rfl : 1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+(1+0)))))))))))))))))))))))))))))))))) = 35)
      apply rt_smallInt 11 hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 8 (by decide))
      apply rt_roll hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 9 (by decide)) (fitsNum_small 11 (by decide)) rfl
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 10 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_32]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 11 (by decide)) (fitsNum_small 32 (by decide)) (by omega)
      apply rt_nip hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 12 (by decide)); rw [hhSz]
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 13 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_48]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 14 (by decide)) (fitsNum_small 48 (by decide)) (by rw [hszE 32 1520 (by decide) (by decide)]; decide)
      rw [hszE 32 1520 (by decide) (by decide), hex 32 1520 0 48 (by decide) (by decide) (by decide) (by decide), hex 32 1520 48 1488 (by decide) (by decide) (by decide) (by decide)]
      apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 15 (by decide))
      apply rt_toAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 16 (by decide))
      apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 17 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_288]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 18 (by decide)) (fitsNum_small 288 (by decide)) (by rw [hszE 80 1520 (by decide) (by decide)]; decide)
      rw [hszE 80 1520 (by decide) (by decide), hex 80 1520 0 288 (by decide) (by decide) (by decide) (by decide), hex 80 1520 288 1440 (by decide) (by decide) (by decide) (by decide)]
      apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 19 (by decide))
      apply rt_toAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 20 (by decide))
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 21 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 22 (by decide)) (fitsNum_small 24 (by decide)) (by rw [hszE 368 1520 (by decide) (by decide)]; decide)
      apply rt_nip hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 23 (by decide))
      rw [hszE 368 1520 (by decide) (by decide), hex 368 1520 24 1152 (by decide) (by decide) (by decide) (by decide)]
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 24 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 25 (by decide)) (fitsNum_small 24 (by decide)) (by rw [hszE 392 1520 (by decide) (by decide)]; decide)
      rw [hszE 392 1520 (by decide) (by decide), hex 392 1520 0 24 (by decide) (by decide) (by decide) (by decide), hex 392 1520 24 1128 (by decide) (by decide) (by decide) (by decide)]
      apply rt_swap hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 26 (by decide))
      apply rt_toAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 27 (by decide))
      apply rt_push (.direct 1) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 28 (by decide)) (by decide) (by decide); rw [m2v2_enc_24]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 29 (by decide)) (fitsNum_small 24 (by decide)) (by rw [hszE 416 1520 (by decide) (by decide)]; decide)
      apply rt_nip hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 30 (by decide))
      rw [hszE 416 1520 (by decide) (by decide), hex 416 1520 24 1104 (by decide) (by decide) (by decide) (by decide)]
      apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 31 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_720]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 32 (by decide)) (fitsNum_small 720 (by decide)) (by rw [hszE 440 1520 (by decide) (by decide)]; decide)
      rw [hszE 440 1520 (by decide) (by decide), hex 440 1520 0 720 (by decide) (by decide) (by decide) (by decide), hex 440 1520 720 1080 (by decide) (by decide) (by decide) (by decide)]
      apply rt_push (.direct 2) _ hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 33 (by decide)) (by decide) (by decide); rw [m2v2_w0_enc_240]
      apply rt_split hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 34 (by decide)) (fitsNum_small 240 (by decide)) (by rw [hszE 1160 1520 (by decide) (by decide)]; decide)
      rw [hszE 1160 1520 (by decide) (by decide), hex 1160 1520 0 240 (by decide) (by decide) (by decide) (by decide), hex 1160 1520 240 360 (by decide) (by decide) (by decide) (by decide)]
      apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 35 (by decide))
      apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 36 (by decide))
        (by change (handoff.extract 1400 1520 ++ handoff.extract 392 416).size ≤ 10000
            rw [m2v2_ba_size_append, hszE 1400 1520 (by decide) (by decide), hszE 392 416 (by decide) (by decide)]; decide)
      apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 37 (by decide))
      apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 38 (by decide))
      apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c8 39 (by decide))
        (by change (handoff.extract 440 1160 ++ handoff.extract 80 368).size ≤ 10000
            rw [m2v2_ba_size_append, hszE 440 1160 (by decide) (by decide), hszE 80 368 (by decide) (by decide)]; decide)
      apply rt_rot hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 0 (by decide))
      apply rt_fromAlt hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 1 (by decide))
      apply rt_cat hcfg hact (by rw [m2v2FnOps_88_size]; decide) (fn88_op_c9 2 (by decide))
        (by change (handoff.extract 1160 1400 ++ handoff.extract 32 80).size ≤ 10000
            rw [m2v2_ba_size_append, hszE 1160 1400 (by decide) (by decide), hszE 32 80 (by decide) (by decide)]; decide)
      exact runsTo_refl _
    exact rt_cast_cost (rfl : 220 + 35 = 255) (runsTo_trans h2c1 h2c2)
  exact rt_cast_cost (rfl : 14 + (1 + 11 * (142 + 55 * (9 - 1))) + 255 = 6672) (runsTo_trans (runsTo_trans h2a h2b) h2c)

end CashVM.WhirM2Blake3V2Cert
