import CashVM.MiniVmV3CertHelpers

/-!
# CashVM.MiniVmV3CertEqShift

Certifies **3 core equality, cyclic-shift, and column-weight `OP_DEFINE` functions**
of shipped `minivm-v3/code/blob1.hex`, advancing separate-spec certification from
`80 / 90` to **`83 / 90`** with **ZERO `sorry`**, **ZERO `native_decide`**,
and **ZERO custom axioms**:
- `fn81` (`id=0x33`, `EQ_FOLD_LOOP_V3`, 33 ops): packed-17B equality-product fold over two `24*n`-byte `EF3` vectors
- `fn82` (`id=0x56`, `EVAL_SHIFT_T`, 80 ops): 6-bit cyclic shift bijection × `eq(r[6], y[6])` matching `evalMinivmShiftTSpec`
- `fn84` (`id=0x49`, `EVAL_COLW_BETA11`, 99 ops): `N_NEXT = 11` shift column-weight polynomial `lo8 + hi3` (without `1 - z_12`)
-/

namespace CashVM.MiniVmV3Cert

open CashVM CashVM.Hoare CashVM.HoareStep CashVM.WhirLayer2
open CashVM.WhirD13Bytes CashVM.WhirD13Spec CashVM.WhirD13Cert
open CashVM.WhirD13V2Bytes CashVM.WhirD13V2Spec CashVM.WhirD13V2Cert
open CashVM.MiniVmV2Bytes CashVM.MiniVmV2Spec CashVM.MiniVmV2Cert
open CashVM.MiniVmV3Bytes CashVM.MiniVmV3Decode

/-! ## Section 0: Shared Algebraic & `ByteArray` Helpers -/

theorem mv3_ef3_mul_comm (a b : EF3) : EF3.mul a b = EF3.mul b a := by
  unfold EF3.mul
  have h0 : a.c0 * b.c0 + 7 * (a.c1 * b.c2 + a.c2 * b.c1) = b.c0 * a.c0 + 7 * (b.c1 * a.c2 + b.c2 * a.c1) := by
    rw [Int.mul_comm a.c0 b.c0, Int.mul_comm a.c1 b.c2, Int.mul_comm a.c2 b.c1, Int.add_comm (b.c2 * a.c1)]
  have h1 : a.c0 * b.c1 + a.c1 * b.c0 + 7 * (a.c2 * b.c2) = b.c0 * a.c1 + b.c1 * a.c0 + 7 * (b.c2 * a.c2) := by
    rw [Int.mul_comm a.c0 b.c1, Int.mul_comm a.c1 b.c0, Int.add_comm (b.c1 * a.c0), Int.mul_comm a.c2 b.c2]
  have h2 : a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 = b.c0 * a.c2 + b.c1 * a.c1 + b.c2 * a.c0 := by
    rw [Int.mul_comm a.c0 b.c2, Int.mul_comm a.c1 b.c1, Int.mul_comm a.c2 b.c0]; omega
  rw [h0, h1, h2]

theorem mv3_ef3_eqFactor_comm (a b : EF3) : EF3.eqFactor a b = EF3.eqFactor b a := by
  unfold EF3.eqFactor
  rw [mv3_ef3_mul_comm a b, mv3_ef3_mul_comm a.oneMinus b.oneMinus]

theorem mv3_ef3_eqBit_eq_eqFactor (a b : EF3) : ef3EqBit a b = EF3.eqFactor a b := rfl

theorem mv3_ef3_one_canon : EF3.one.canonical :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem mv3_pack17_zero : pack17 EF3.zero = 0 := by unfold pack17 EF3.zero; simp
theorem mv3_pack17_one : pack17 EF3.one = 1 := by unfold pack17 EF3.one; simp

theorem mv3_ef3_mul_one_right (a : EF3) (ha : a.canonical) : EF3.mul a EF3.one = a := by
  unfold EF3.mul EF3.one
  simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  rcases a with ⟨c0, c1, c2⟩
  dsimp only [EF3.canonical, FpCanon] at ha ⊢
  simp only [EF3.mk.injEq]
  exact ⟨Int.emod_eq_of_lt ha.1.1 ha.1.2, Int.emod_eq_of_lt ha.2.1.1 ha.2.1.2, Int.emod_eq_of_lt ha.2.2.1 ha.2.2.2⟩

private theorem rt_tuck {ops ip cs a b sk alt ctrl fn tx idx cfg c stEnd}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .opTuck)
    (hrest : RunsTo c
      { ops := ops, ip := ip + 1, codeSep := cs, stack := a :: b :: a :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + c)
      { ops := ops, ip := ip, codeSep := cs, stack := a :: b :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have h1 : RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := a :: b :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := a :: b :: a :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .opTuck rfl hip hop
    unfold stepOne stepActive; simp [hact]
  exact runsTo_trans h1 hrest

private theorem rt_2swap {ops ip cs a b c' d sk alt ctrl fn tx idx cfg k stEnd}
    (hact : executionIsActive ctrl = true) (hip : ip < ops.size) (hop : ops[ip]'hip = .op2Swap)
    (hrest : RunsTo k
      { ops := ops, ip := ip + 1, codeSep := cs, stack := c' :: d :: a :: b :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd) :
    RunsTo (1 + k)
      { ops := ops, ip := ip, codeSep := cs, stack := a :: b :: c' :: d :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } stEnd := by
  have h1 : RunsTo 1
      { ops := ops, ip := ip, codeSep := cs, stack := a :: b :: c' :: d :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := ops, ip := ip + 1, codeSep := cs, stack := c' :: d :: a :: b :: sk, altStack := alt,
        controlStack := ctrl, fnTable := fn, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply runsTo_step_eq _ _ .op2Swap rfl hip hop
    unfold stepOne stepActive; simp [hact]
  exact runsTo_trans h1 hrest

private theorem mv3_int_add_mod_congr {a1 a2 b1 b2 : Int}
    (ha : a1 % P = a2 % P) (hb : b1 % P = b2 % P) : (a1 + b1) % P = (a2 + b2) % P := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem mv3_int_mul_mod_l (a b : Int) : ((a % P) * b) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mv3_int_mul_mod_r (a b : Int) : (a * (b % P)) % P = (a * b) % P := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem mv3_int_mul7_mod_congr {a b : Int} (h : a % P = b % P) : (7 * a) % P = (7 * b) % P := by
  rw [Int.mul_emod 7 a P, h, ← Int.mul_emod 7 b P]

private theorem mv3_ef3_mul_add (u v w : EF3) :
    EF3.mul u (EF3.add v w) = EF3.add (EF3.mul u v) (EF3.mul u w) := by
  cases u with | mk u0 u1 u2 =>
  cases v with | mk v0 v1 v2 =>
  cases w with | mk w0 w1 w2 =>
  unfold EF3.mul EF3.add fAdd
  congr 1
  · refine (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _)
      (mv3_int_mul7_mod_congr (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _) (mv3_int_mul_mod_r _ _)))).trans ?_
    rw [← Int.add_emod]; apply congrArg (· % P); simp only [Int.mul_add]; omega
  · refine (mv3_int_add_mod_congr
      (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _) (mv3_int_mul_mod_r _ _))
      (mv3_int_mul7_mod_congr (mv3_int_mul_mod_r _ _))).trans ?_
    rw [← Int.add_emod]; apply congrArg (· % P); simp only [Int.mul_add]; omega
  · refine (mv3_int_add_mod_congr
      (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _) (mv3_int_mul_mod_r _ _))
      (mv3_int_mul_mod_r _ _)).trans ?_
    rw [← Int.add_emod]; apply congrArg (· % P); simp only [Int.mul_add]; omega

private theorem mv3_extract24_tail (bs : ByteArray) (i : Nat) (h : 24 * (i + 2) ≤ bs.size) :
    (bs.extract 24 bs.size).extract (24 * i) (24 * (i + 1)) =
      bs.extract (24 * (i + 1)) (24 * (i + 2)) := by
  have he1 : 24 * (i + 1) = 24 * i + 24 := by omega
  have he2 : 24 + 24 * i = 24 * (i + 1) := by omega
  have he3 : 24 + 24 * i + 24 = 24 * (i + 2) := by omega
  calc (bs.extract 24 bs.size).extract (24 * i) (24 * (i + 1))
      = (bs.extract 24 bs.size).extract (24 * i) (24 * i + 24) := by rw [he1]
    _ = bs.extract (24 + 24 * i) (24 + 24 * i + 24) :=
          ba_extract_extract bs 24 bs.size (24 * i) 24 (by omega) (by omega)
    _ = bs.extract (24 * (i + 1)) (24 * (i + 2)) := by rw [he3, he2]

private theorem mv3_decodeEF3List_cons (bs : ByteArray) (k : Nat) (hsz : 24 * (k + 1) ≤ bs.size) :
    decodeEF3List bs (k + 1) =
      decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 bs.size) k := by
  induction k with
  | zero => simp [decodeEF3List]
  | succ j ihj =>
    have hstep : decodeEF3List bs (j + 1 + 1) =
        decodeEF3List bs (j + 1) ++ [decodeEF3_24 (bs.extract (24 * (j + 1)) (24 * (j + 1 + 1)))] := rfl
    have hrhs : decodeEF3List (bs.extract 24 bs.size) (j + 1) =
        decodeEF3List (bs.extract 24 bs.size) j ++
          [decodeEF3_24 ((bs.extract 24 bs.size).extract (24 * j) (24 * (j + 1)))] := rfl
    rw [hstep, ihj (by omega), hrhs, List.cons_append, mv3_extract24_tail bs j (by omega)]

theorem mv3_ef3_mul_assoc (a b c : EF3) : EF3.mul (EF3.mul a b) c = EF3.mul a (EF3.mul b c) := by
  cases a with | mk a0 a1 a2 =>
  cases b with | mk b0 b1 b2 =>
  cases c with | mk c0 c1 c2 =>
  unfold EF3.mul
  have hc7 : ∀ u v : Int, u * (7 * v) = 7 * (u * v) := fun u v => by
    rw [← Int.mul_assoc, Int.mul_comm u 7, Int.mul_assoc]
  have hc7' : ∀ u v : Int, (7 * u) * v = 7 * (u * v) := fun u v => Int.mul_assoc 7 u v
  congr 1
  · refine (mv3_int_add_mod_congr (mv3_int_mul_mod_l _ _)
      (mv3_int_mul7_mod_congr (mv3_int_add_mod_congr (mv3_int_mul_mod_l _ _) (mv3_int_mul_mod_l _ _)))).trans ?_
    refine Eq.trans ?_ (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _)
      (mv3_int_mul7_mod_congr (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _) (mv3_int_mul_mod_r _ _)))).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega
  · refine (mv3_int_add_mod_congr
      (mv3_int_add_mod_congr (mv3_int_mul_mod_l _ _) (mv3_int_mul_mod_l _ _))
      (mv3_int_mul7_mod_congr (mv3_int_mul_mod_l _ _))).trans ?_
    refine Eq.trans ?_ (mv3_int_add_mod_congr
      (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _) (mv3_int_mul_mod_r _ _))
      (mv3_int_mul7_mod_congr (mv3_int_mul_mod_r _ _))).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega
  · refine (mv3_int_add_mod_congr
      (mv3_int_add_mod_congr (mv3_int_mul_mod_l _ _) (mv3_int_mul_mod_l _ _))
      (mv3_int_mul_mod_l _ _)).trans ?_
    refine Eq.trans ?_ (mv3_int_add_mod_congr
      (mv3_int_add_mod_congr (mv3_int_mul_mod_r _ _) (mv3_int_mul_mod_r _ _))
      (mv3_int_mul_mod_r _ _)).symm
    apply congrArg (· % P); simp only [Int.mul_add, Int.add_mul, hc7, hc7', Int.mul_assoc]; omega

private theorem mv3_evalEqList_foldl_mul (ps : List (EF3 × EF3)) (acc1 acc2 : EF3) :
    ps.foldl (fun acc p => EF3.mul acc (EF3.eqFactor p.1 p.2)) (EF3.mul acc1 acc2) =
    EF3.mul acc1 (ps.foldl (fun acc p => EF3.mul acc (EF3.eqFactor p.1 p.2)) acc2) := by
  induction ps generalizing acc2 with
  | nil => rfl
  | cons p ps' ih =>
    simp only [List.foldl_cons, mv3_ef3_mul_assoc]
    exact ih (EF3.mul acc2 (EF3.eqFactor p.1 p.2))

theorem mv3_evalEqList_cons (a b : EF3) (as bs : List EF3) :
    as.length = bs.length →
    evalEqListEF3 (a :: as) (b :: bs) = EF3.mul (EF3.eqFactor a b) (evalEqListEF3 as bs) := by
  cases as with
  | nil =>
    cases bs with
    | nil => intro _; simp only [evalEqListEF3, List.zip_nil_left, List.foldl_nil]
             exact (mv3_ef3_mul_one_right _ (by unfold EF3.eqFactor; exact mv2_ef3_add_canon _ _)).symm
    | cons _ _ => intro h; simp at h
  | cons a' as' =>
    cases bs with
    | nil => intro h; simp at h
    | cons b' bs' =>
      intro _
      simp only [evalEqListEF3, List.zip_cons_cons, List.foldl_cons]
      exact mv3_evalEqList_foldl_mul (as'.zip bs') (EF3.eqFactor a b) (EF3.eqFactor a' b')

theorem mv3_evalEqList_canon (as bs : List EF3) : (evalEqListEF3 as bs).canonical := by
  cases as with
  | nil => exact mv3_ef3_one_canon
  | cons a as' =>
    cases bs with
    | nil => exact mv3_ef3_one_canon
    | cons b bs' =>
      have hgen : ∀ (ps : List (EF3 × EF3)) (acc : EF3), acc.canonical →
          (ps.foldl (fun x p => EF3.mul x (EF3.eqFactor p.1 p.2)) acc).canonical := by
        intro ps; induction ps with
        | nil => intro acc hacc; exact hacc
        | cons p ps' ih => intro acc _; exact ih _ (mv2_ef3_mul_canon _ _)
      exact hgen _ _ (by unfold EF3.eqFactor; exact mv2_ef3_add_canon _ _)

theorem mv3_P_PACKED_bound : PackedBound (2 * PNat) P_PACKED := by
  refine ⟨PNat, PNat, PNat, by decide, by decide, by decide, ?_⟩
  unfold P_PACKED
  have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
  have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
  have hPeq : P = Int.ofNat PNat := by decide
  rw [hB1, hB2, hPeq]
  change _ = Int.ofNat (PNat + 256 ^ 17 * (PNat + 256 ^ 17 * PNat))
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]
  have h1 : (PNat : Int) * (256 ^ 17 : Nat) = (256 ^ 17 : Nat) * PNat := Int.mul_comm _ _
  have h2 : (PNat : Int) * ((256 ^ 17 : Nat) * (256 ^ 17 : Nat)) = (256 ^ 17 : Nat) * ((256 ^ 17 : Nat) * PNat) := by
    rw [Int.mul_comm, Int.mul_assoc]
  omega

theorem mv3_oneMinus_pack17_props (z : EF3) (hz : z.canonical) :
    PackedBound (2 * PNat) (P_PACKED + 1 - pack17 z) ∧
    unpack17 (P_PACKED + 1 - pack17 z) = EF3.oneMinus z := by
  have hz0 := fpCanon_toNat_lt hz.1; have hz1 := fpCanon_toNat_lt hz.2.1; have hz2 := fpCanon_toNat_lt hz.2.2
  have hPpos : 2 ≤ PNat := by decide
  let r0 := PNat + 1 - z.c0.toNat
  let r1 := PNat - z.c1.toNat
  let r2 := PNat - z.c2.toNat
  have hEq : P_PACKED + 1 - pack17 z = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    unfold pack17 P_PACKED
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hPeq : P = Int.ofNat PNat := by decide
    rw [hB1, hB2, hPeq, ← ofNat_toNat_eq hz.1.1, ← ofNat_toNat_eq hz.2.1.1, ← ofNat_toNat_eq hz.2.2.1]
    have hnat : ∀ (B b0 b1 b2 q : Nat), b0 < q → b1 < q → b2 < q →
        (q + 1 - b0) + B * ((q - b1) + B * (q - b2)) + (b0 + b1 * B + b2 * (B * B)) =
        (q + q * B + q * (B * B)) + 1 := by
      intro B b0 b1 b2 q hb0 hb1 hb2
      have e0 : q + 1 - b0 + b0 = q + 1 := by omega
      have e1 : q - b1 + b1 = q := by omega
      have e2 : q - b2 + b2 = q := by omega
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have s1 : B * (q - b1) = (q - b1) * B := Nat.mul_comm _ _
      have s2 : B * (B * (q - b2)) = (q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      rw [s1, s2]
      have g1 : (q - b1) * B + b1 * B = q * B := by rw [← Nat.add_mul, e1]
      have g2 : (q - b2) * (B * B) + b2 * (B * B) = q * (B * B) := by rw [← Nat.add_mul, e2]
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17) z.c0.toNat z.c1.toNat z.c2.toNat PNat hz0 hz1 hz2)
    dsimp only [r0, r1, r2]
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at hcast ⊢
    exact Int.sub_eq_iff_eq_add.mpr hcast.symm
  refine ⟨⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, hEq⟩, ?_⟩
  have h2Plt : 2 * PNat < 256 ^ 17 := by decide
  rw [hEq, unpack17_of_packed (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega)]
  unfold EF3.oneMinus EF3.sub EF3.one fSub
  simp only [EF3.mk.injEq]
  have hPeq : P = (PNat : Int) := by decide
  have h0e : Int.ofNat r0 = 1 - z.c0 + P := by
    dsimp [r0]
    have hsub := Int.natCast_sub (by omega : z.c0.toNat ≤ PNat + 1)
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [hsub, Int.natCast_add, Int.toNat_of_nonneg hz.1.1, ← hPeq]; omega
  have h1e : Int.ofNat r1 = 0 - z.c1 + P := by
    dsimp [r1]
    have hsub := Int.natCast_sub (by omega : z.c1.toNat ≤ PNat)
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [hsub, Int.toNat_of_nonneg hz.2.1.1, ← hPeq]; omega
  have h2e : Int.ofNat r2 = 0 - z.c2 + P := by
    dsimp [r2]
    have hsub := Int.natCast_sub (by omega : z.c2.toNat ≤ PNat)
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [hsub, Int.toNat_of_nonneg hz.2.2.1, ← hPeq]; omega
  rw [h0e, h1e, h2e]; exact ⟨rfl, rfl, rfl⟩

theorem mv3_sub_add_P_props (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    PackedBound (2 * PNat) (pack17 a - pack17 b + P_PACKED) ∧
    unpack17 (pack17 a - pack17 b + P_PACKED) = EF3.sub a b := by
  have ha0 := fpCanon_toNat_lt ha.1; have ha1 := fpCanon_toNat_lt ha.2.1; have ha2 := fpCanon_toNat_lt ha.2.2
  have hb0 := fpCanon_toNat_lt hb.1; have hb1 := fpCanon_toNat_lt hb.2.1; have hb2 := fpCanon_toNat_lt hb.2.2
  let r0 := a.c0.toNat + PNat - b.c0.toNat
  let r1 := a.c1.toNat + PNat - b.c1.toNat
  let r2 := a.c2.toNat + PNat - b.c2.toNat
  have hEq : pack17 a - pack17 b + P_PACKED = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
    unfold pack17 P_PACKED
    have hB1 : B136 = Int.ofNat (256 ^ 17) := by decide
    have hB2 : B272 = Int.ofNat (256 ^ 17 * 256 ^ 17) := by decide
    have hPeq : P = Int.ofNat PNat := by decide
    rw [hB1, hB2, hPeq,
        ← ofNat_toNat_eq ha.1.1, ← ofNat_toNat_eq ha.2.1.1, ← ofNat_toNat_eq ha.2.2.1,
        ← ofNat_toNat_eq hb.1.1, ← ofNat_toNat_eq hb.2.1.1, ← ofNat_toNat_eq hb.2.2.1]
    have hnat : ∀ (B a0 a1 a2 b0 b1 b2 q : Nat), b0 < q → b1 < q → b2 < q →
        (a0 + q - b0) + B * ((a1 + q - b1) + B * (a2 + q - b2)) + (b0 + b1 * B + b2 * (B * B)) =
        (a0 + a1 * B + a2 * (B * B)) + (q + q * B + q * (B * B)) := by
      intro B a0 a1 a2 b0 b1 b2 q hb0' hb1' hb2'
      have e0 : a0 + q - b0 + b0 = a0 + q := by omega
      have e1 : a1 + q - b1 + b1 = a1 + q := by omega
      have e2 : a2 + q - b2 + b2 = a2 + q := by omega
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have s1 : B * (a1 + q - b1) = (a1 + q - b1) * B := Nat.mul_comm _ _
      have s2 : B * (B * (a2 + q - b2)) = (a2 + q - b2) * (B * B) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      rw [s1, s2]
      have g1 : (a1 + q - b1) * B + b1 * B = a1 * B + q * B := by rw [← Nat.add_mul, e1, Nat.add_mul]
      have g2 : (a2 + q - b2) * (B * B) + b2 * (B * B) = a2 * (B * B) + q * (B * B) := by rw [← Nat.add_mul, e2, Nat.add_mul]
      omega
    have hcast := congrArg Int.ofNat (hnat (256 ^ 17) a.c0.toNat a.c1.toNat a.c2.toNat
      b.c0.toNat b.c1.toNat b.c2.toNat PNat hb0 hb1 hb2)
    simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul] at hcast ⊢
    omega
  refine ⟨⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, hEq⟩, ?_⟩
  have h2Plt : 2 * PNat < 256 ^ 17 := by decide
  rw [hEq, unpack17_of_packed (by dsimp [r0]; omega) (by dsimp [r1]; omega) (by dsimp [r2]; omega)]
  unfold EF3.sub fSub; simp only [EF3.mk.injEq]
  have hPeq : P = (PNat : Int) := by decide
  have h0e : Int.ofNat r0 = a.c0 - b.c0 + P := by
    dsimp [r0]
    have hsub := Int.natCast_sub (by omega : b.c0.toNat ≤ a.c0.toNat + PNat)
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [hsub, Int.natCast_add, Int.toNat_of_nonneg ha.1.1, Int.toNat_of_nonneg hb.1.1, ← hPeq]; omega
  have h1e : Int.ofNat r1 = a.c1 - b.c1 + P := by
    dsimp [r1]
    have hsub := Int.natCast_sub (by omega : b.c1.toNat ≤ a.c1.toNat + PNat)
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [hsub, Int.natCast_add, Int.toNat_of_nonneg ha.2.1.1, Int.toNat_of_nonneg hb.2.1.1, ← hPeq]; omega
  have h2e : Int.ofNat r2 = a.c2 - b.c2 + P := by
    dsimp [r2]
    have hsub := Int.natCast_sub (by omega : b.c2.toNat ≤ a.c2.toNat + PNat)
    simp only [Int.ofNat_eq_coe] at hsub ⊢
    rw [hsub, Int.natCast_add, Int.toNat_of_nonneg ha.2.2.1, Int.toNat_of_nonneg hb.2.2.1, ← hPeq]; omega
  rw [h0e, h1e, h2e]; exact ⟨rfl, rfl, rfl⟩

private theorem mv3_fitsNum_sub_canon (a b : EF3) (ha : a.canonical) (hb : b.canonical) :
    FitsNum (pack17 a - pack17 b) := by
  rcases pack17_packedBound a ha with ⟨g0, g1, g2, hg0, hg1, hg2, haE⟩
  rcases pack17_packedBound b hb with ⟨z0, z1, z2, hz0, hz1, hz2, hbE⟩
  have hlt51 : ∀ x0 x1 x2 : Nat, x0 < PNat → x1 < PNat → x2 < PNat →
      x0 + 256 ^ 17 * (x1 + 256 ^ 17 * x2) < 256 ^ 51 := fun x0 x1 x2 hx0 hx1 hx2 => by
    have hPlt : PNat < 256 ^ 17 := by decide
    have hpow : 256 ^ 51 = 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := by rw [← Nat.pow_add, ← Nat.pow_add]
    rw [hpow]
    have h1' : x1 + 256 ^ 17 * x2 + 1 ≤ 256 ^ 17 * 256 ^ 17 := by
      have := Nat.mul_le_mul_left (256 ^ 17) (Nat.lt_trans hx2 hPlt); rw [Nat.mul_succ] at this; omega
    have h2' : 256 ^ 17 * (x1 + 256 ^ 17 * x2 + 1) ≤ 256 ^ 17 * (256 ^ 17 * 256 ^ 17) := Nat.mul_le_mul_left _ h1'
    rw [Nat.mul_succ] at h2'; omega
  have hsubNat : ∀ (u v M : Nat), u < M → v < M → (Int.ofNat u - Int.ofNat v).natAbs < M := by
    intro u v M hu hv
    by_cases hle : v ≤ u
    · have : Int.ofNat u - Int.ofNat v = Int.ofNat (u - v) := by
        simp only [Int.ofNat_eq_coe]; exact (Int.natCast_sub hle).symm
      rw [this]; change u - v < M; omega
    · have hle2 : u ≤ v := Nat.le_of_not_le hle
      have : Int.ofNat u - Int.ofNat v = -Int.ofNat (v - u) := by
        have h := Int.natCast_sub hle2; simp only [Int.ofNat_eq_coe] at h ⊢; omega
      rw [this, Int.natAbs_neg]; change v - u < M; omega
  have hlt : (pack17 a - pack17 b).natAbs < 256 ^ 51 := by
    rw [haE, hbE]; exact hsubNat _ _ (256 ^ 51) (hlt51 _ _ _ hg0 hg1 hg2) (hlt51 _ _ _ hz0 hz1 hz2)
  exact fitsNum_of_natAbs_lt _ 51 (by decide) hlt

private theorem mv3_encodeNotInt_nat' (n : Nat) :
    encodeScriptNum (if (Int.ofNat n == 0) = true then 1 else 0) = encodeBool (n == 0) := by
  cases n with
  | zero =>
    change encodeScriptNum 1 = ByteArray.mk #[1]
    exact encodeScriptNum_of_pos_bytes 1 [1] (ByteArray.mk #[1]) (by decide) (by decide) (by decide) (by decide) (by decide)
  | succ m =>
    have h1 : (Int.ofNat (m + 1) == 0) = false := by simp [BEq.beq]; omega
    have h2 : (m + 1 == 0) = false := by simp [BEq.beq]
    rw [h1, h2]; rfl

/-! ## Section 1: `mv3FnBody_81` (`EQ_FOLD_LOOP_V3`, 33 ops) -/

/-- **Certified `mv3FnBody_81` (`EQ_FOLD_LOOP_V3`, 33 ops):**
    Computes `∏_{i < n} eq(a_i, b_i)` in packed-17B arithmetic and returns the unpacked `EF3`! -/
theorem cert_mv3_fn81_EQ_FOLD_LOOP :
    FnSpec mv3FnOps_81 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (n : Nat) (aBuf bBuf : ByteArray) (rest : List ByteArray),
        1 ≤ n ∧ aBuf.size = 24 * n ∧ bBuf.size = 24 * n ∧ 24 * n ≤ 10000 ∧
        (∀ i < n, (decodeEF3_24 (aBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < n, (decodeEF3_24 (bBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let res := evalEqListEF3 (decodeEF3List aBuf n) (decodeEF3List bBuf n)
        cost = 25 + 142 * n ∧
        sin = bBuf :: aBuf :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, halt, hfn, n, aBuf, bBuf, rest, hn1, haSz, hbSz, hle, haCan, hbCan, hcost, hsin, hsout⟩ cs ctrl hact
  subst halt; subst hfn; subst hcost; subst hsin; subst hsout
  have hlk67 := mv3FnLookup_of_hasTable htbl mv3FnLookup_67
  have hlk71 := mv3FnLookup_of_hasTable htbl mv3FnLookup_71
  have hlk70 := mv3FnLookup_of_hasTable htbl mv3FnLookup_70
  have hlk54 := mv3FnLookup_of_hasTable htbl mv3FnLookup_54
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hact1 : executionIsActive (.loop 1 false :: ctrl) = true := by simp [executionIsActive, hact]
  have hMulCommFold : ∀ (acc : EF3) (eqVal : Int) (e : EF3),
      acc.canonical → PackedBound (4 * PNat) eqVal → unpack17 eqVal = e →
      ∃ lo hi r0 r1 r2 : Nat,
        lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
        r0 < 128 * 256 ^ 16 ∧ r1 < 128 * 256 ^ 16 ∧ r2 < 128 * 256 ^ 16 ∧
        FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) ∧
        FitsNum (Int.ofNat lo + Int.ofNat hi * 7) ∧
        pack17 acc * eqVal = Int.ofNat (lo + 256 ^ 51 * hi) ∧
        Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
        (⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ : EF3) = EF3.mul acc e := by
    intro acc eqVal e hacc heqBd heqU
    rcases heqBd with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
    rcases pack17_packedBound acc hacc with ⟨b0, b1, b2, hb0, hb1, hb2, haccE⟩
    have ⟨hlo, hhi, hr0, hr1, hr2, hprod, hfold, hc0, hc1, hc2⟩ :=
      mule_fold85_algebra_4P1P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    have h60lt : 60 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h4Plt : 4 * PNat < 256 ^ 17 := by decide
    have hPlt : PNat < 256 ^ 17 := by decide
    have huA : unpack17 (Int.ofNat (a0 + 256 ^ 17 * (a1 + 256 ^ 17 * a2))) =
        ⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ :=
      unpack17_of_packed (by omega) (by omega) (by omega)
    have huB : unpack17 (pack17 acc) = ⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ := by
      rw [haccE]; exact unpack17_of_packed (by omega) (by omega) (by omega)
    have heEq : (⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ : EF3) = e := huA.symm.trans heqU
    have haEq : (⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ : EF3) = acc := huB.symm.trans (unpack17_pack17 acc hacc)
    have hloF : FitsNum (Int.ofNat ((a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
        256 ^ 51 * ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2)))) := by
      have hlt : (a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0))) +
          256 ^ 51 * ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2)) < 256 ^ 85 := by
        have h1 : a0 * b0 + 256 ^ 17 * ((a0 * b1 + a1 * b0) + 256 ^ 17 * (a0 * b2 + a1 * b1 + a2 * b0)) < 256 ^ 51 :=
          Nat.lt_trans hlo (by rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
                               exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
        have h2 : ((a1 * b2 + a2 * b1) + 256 ^ 17 * (a2 * b2)) + 1 ≤ 128 * 256 ^ 33 := by omega
        have hm := Nat.mul_le_mul_left (256 ^ 51) h2
        have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, show 256 ^ 85 = 256 * 256 ^ 84 by rw [Nat.pow_succ, Nat.mul_comm]]
          exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      exact fitsNum_of_natAbs_lt _ 85 (by decide) hlt
    refine ⟨_, _, _, _, _, hlo, hhi, by omega, by omega, by omega, hloF,
            by rw [hfold]; exact mv3_fitsNum_packedBound (M := 60 * PNat ^ 2) h60lt ⟨_, _, _, hr0, hr1, hr2, rfl⟩,
            by rw [haccE, Int.mul_comm]; exact hprod, hfold, ?_⟩
    rw [hc0, hc1, hc2, heEq, haEq, mv3_ef3_mul_comm]
  -- Loop invariant: `k ≥ 1` pairs remaining on `(acc, bB, aB)`
  have hLoop : ∀ (k : Nat) (acc : EF3) (aB bB : ByteArray),
      1 ≤ k → acc.canonical → aB.size = 24 * k → bB.size = 24 * k → 24 * k ≤ 10000 →
      (∀ i < k, (decodeEF3_24 (aB.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k, (decodeEF3_24 (bB.extract (24 * i) (24 * (i + 1)))).canonical) →
      ∃ remA remB : ByteArray,
      RunsTo (142 * k)
        { ops := mv3FnOps_81, ip := 2, codeSep := cs,
          stack := encodeScriptNum (pack17 acc) :: bB :: aB :: rest,
          altStack := altOut, controlStack := .loop 1 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_81, ip := 29, codeSep := cs,
          stack := encodeScriptNum (pack17 (EF3.mul acc (evalEqListEF3 (decodeEF3List aB k) (decodeEF3List bB k)))) ::
                   remA :: remB :: rest,
          altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ hk; omega
    | succ m ih =>
      intro acc aB bB _ hacc haB hbB hkLe haC hbC
      let a0B := aB.extract 0 24; let aTail := aB.extract 24 aB.size
      let b0B := bB.extract 0 24; let bTail := bB.extract 24 bB.size
      let a0 := decodeEF3_24 a0B; let b0 := decodeEF3_24 b0B
      have ha0Sz : a0B.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
      have hb0Sz : b0B.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
      have haTSz : aTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega)]; omega
      have hbTSz : bTail.size = 24 * m := by rw [ba_size_extract _ 24 _ (by omega)]; omega
      have ha0C : a0.canonical := by simpa [a0, a0B] using haC 0 (by omega)
      have hb0C : b0.canonical := by simpa [b0, b0B] using hbC 0 (by omega)
      have ⟨heqBd, heqU⟩ := eqStepPkVal_props a0 b0 ha0C hb0C
      have ⟨lo, hi, r0, r1, r2, hlo, hhi, hr0, hr1, hr2, hprodF, hfoldF, hprodE, hfoldE, hresE⟩ :=
        hMulCommFold acc (eqStepPkVal a0 b0) (EF3.eqFactor a0 b0) hacc heqBd heqU
      let acc' := EF3.mul acc (EF3.eqFactor a0 b0)
      have hacc'C : acc'.canonical := mv2_ef3_mul_canon _ _
      have h1P : PNat < 128 * 256 ^ 16 := by decide
      have h4P : 4 * PNat < 128 * 256 ^ 16 := by decide
      have hStep : RunsTo 141
          { ops := mv3FnOps_81, ip := 2, codeSep := cs,
            stack := encodeScriptNum (pack17 acc) :: bB :: aB :: rest,
            altStack := altOut, controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_81, ip := 28, codeSep := cs,
            stack := encodeBool (aTail.size == 0) :: encodeScriptNum (pack17 acc') :: aTail :: bTail :: rest,
            altStack := altOut, controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + 17 + (1 + (1 + (1 + (1 + (1 + (1 + 17 + (1 + (1 + 48 + (1 + (1 + (1 + 10 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0))))))))))))))))))))))))))) (by decide)
        apply rt_rot hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        rw [mv3_enc_24]
        apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact1 (by decide) rfl hlk67 decode_mv3FnBody_67
          ⟨hcfg, rfl, rfl, rfl, a0B, encodeScriptNum (pack17 acc) :: bB :: rest, ha0Sz, rfl, rfl⟩
        apply rt_rot hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        rw [mv3_enc_24]
        apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact1 (by decide) rfl hlk67 decode_mv3FnBody_67
          ⟨hcfg, rfl, rfl, rfl, b0B, encodeScriptNum (pack17 a0) :: encodeScriptNum (pack17 acc) :: rest, hb0Sz, rfl, rfl⟩
        apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact1 (by decide) rfl hlk71 decode_mv3FnBody_71
          ⟨hcfg, htbl, rfl, rfl, rfl, a0, b0, encodeScriptNum (pack17 acc) :: rest, ha0C, hb0C, rfl, rfl⟩
        apply rt_mul hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h1P (pack17_packedBound acc hacc))
          (mv3_fitsNum_packedBound h4P heqBd)
          (by rw [hprodE]; exact hprodF)
        rw [hprodE]
        apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn70_FOLD17 hact1 (by decide) rfl hlk70 decode_mv3FnBody_70
          ⟨hcfg, rfl, rfl, rfl, lo, hi, rest, hlo, hhi, hfoldF, rfl, rfl⟩
        rw [hfoldE]
        apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn54_CANON17 hact1 (by decide) rfl hlk54 decode_mv3FnBody_54
          ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, hr0, hr1, hr2, rfl, by rw [hresE]⟩
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_rot hact1 (by decide) rfl
        apply rt_over hact1 (by decide) rfl
        apply rt_size hact1 (by decide) rfl
        apply rt_nip hact1 (by decide) rfl
        apply rt_not hcfg hact1 (by decide) rfl (fitsNum_small aTail.size (by omega))
        rw [mv3_encodeNotInt_nat' aTail.size]
        exact runsTo_refl _
      -- Relate `evalEqListEF3` on `m + 1` to `EF3.mul (EF3.eqFactor a0 b0) (evalEqListEF3 tail)`
      have hDecCons : ∀ (bs : ByteArray), bs.size = 24 * (m + 1) →
          decodeEF3List bs (m + 1) =
            decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 bs.size) m :=
        fun bs hbs => mv3_decodeEF3List_cons bs m (by omega)
      cases m with
      | zero =>
        have hSz0 : (aTail.size == 0) = true := by rw [haTSz]; rfl
        rw [hSz0] at hStep
        have hunt := runsTo_until_exit
          { ops := mv3FnOps_81, ip := 28, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum (pack17 acc') :: aTail :: bTail :: rest,
            altStack := altOut, controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        refine ⟨aTail, bTail, ?_⟩
        have hEq1 : evalEqListEF3 (decodeEF3List aB 1) (decodeEF3List bB 1) = EF3.eqFactor a0 b0 := by
          rw [hDecCons aB haB, hDecCons bB hbB]
          simp [decodeEF3List, evalEqListEF3, a0, a0B, b0, b0B]
        rw [hEq1]
        exact rt_cast_cost (by omega) (runsTo_trans hStep hunt)
      | succ m' =>
        have hSzNe : (aTail.size == 0) = false := by rw [haTSz]; simp [BEq.beq]; omega
        rw [hSzNe] at hStep
        have hunt := runsTo_until_continue
          { ops := mv3FnOps_81, ip := 28, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum (pack17 acc') :: aTail :: bTail :: rest,
            altStack := altOut, controlStack := .loop 1 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          1 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        -- Notice `bTail` and `aTail` swapped; invoke `ih` on `(acc', bTail, aTail)`!
        have haTC : ∀ i < m' + 1, (decodeEF3_24 (aTail.extract (24 * i) (24 * (i + 1)))).canonical := by
          intro i hi
          rw [show aTail.extract (24 * i) (24 * (i + 1)) = aB.extract (24 * (i + 1)) (24 * (i + 2)) from
                mv3_extract24_tail aB i (by omega)]
          exact haC (i + 1) (by omega)
        have hbTC : ∀ i < m' + 1, (decodeEF3_24 (bTail.extract (24 * i) (24 * (i + 1)))).canonical := by
          intro i hi
          rw [show bTail.extract (24 * i) (24 * (i + 1)) = bB.extract (24 * (i + 1)) (24 * (i + 2)) from
                mv3_extract24_tail bB i (by omega)]
          exact hbC (i + 1) (by omega)
        obtain ⟨remA, remB, hrec⟩ := ih acc' bTail aTail (by omega) hacc'C hbTSz haTSz (by omega) hbTC haTC
        refine ⟨remA, remB, ?_⟩
        have hEqComm : ∀ xs ys : List EF3, xs.length = ys.length → evalEqListEF3 xs ys = evalEqListEF3 ys xs := by
          intro xs
          induction xs with
          | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => simp at h
          | cons x xs' ihx =>
            intro ys h; cases ys with
            | nil => simp at h
            | cons y ys' =>
              have hl : xs'.length = ys'.length := by simp at h; omega
              rw [mv3_evalEqList_cons x y xs' ys' hl, mv3_evalEqList_cons y x ys' xs' hl.symm,
                  mv3_ef3_eqFactor_comm x y, ihx ys' hl]
        have hDecLen : ∀ (bs : ByteArray) (k : Nat), (decodeEF3List bs k).length = k := by
          intro bs k; induction k with | zero => rfl | succ j ihj => simp [decodeEF3List, ihj]
        have hAssoc : EF3.mul (EF3.mul acc (EF3.eqFactor a0 b0))
            (evalEqListEF3 (decodeEF3List bTail (m' + 1)) (decodeEF3List aTail (m' + 1))) =
            EF3.mul acc (evalEqListEF3 (decodeEF3List aB (m' + 2)) (decodeEF3List bB (m' + 2))) := by
          rw [hDecCons aB haB, hDecCons bB hbB,
              hEqComm (decodeEF3List bTail _) (decodeEF3List aTail _) (by rw [hDecLen, hDecLen]),
              mv3_evalEqList_cons a0 b0 _ _ (by rw [hDecLen, hDecLen])]
          exact mv3_ef3_mul_assoc acc (EF3.eqFactor a0 b0) _
        rw [hAssoc] at hrec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hStep hunt) hrec)
  have hInit : RunsTo 2
      { ops := mv3FnOps_81, ip := 0, codeSep := cs,
        stack := bBuf :: aBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_81, ip := 2, codeSep := cs,
        stack := encodeScriptNum (pack17 EF3.one) :: bBuf :: aBuf :: rest,
        altStack := altOut, controlStack := .loop 1 false :: ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + 1) (by decide)
    apply rt_smallInt 1 hact (by decide) rfl
    rw [show Int.ofNat 1 = pack17 EF3.one from mv3_pack17_one.symm]
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  obtain ⟨remA, remB, hMid⟩ := hLoop n EF3.one aBuf bBuf hn1 mv3_ef3_one_canon haSz hbSz hle haCan hbCan
  have hResC : (evalEqListEF3 (decodeEF3List aBuf n) (decodeEF3List bBuf n)).canonical :=
    mv3_evalEqList_canon _ _
  have hOneMul : EF3.mul EF3.one (evalEqListEF3 (decodeEF3List aBuf n) (decodeEF3List bBuf n)) =
      evalEqListEF3 (decodeEF3List aBuf n) (decodeEF3List bBuf n) := by
    rw [mv3_ef3_mul_comm]
    exact mv3_ef3_mul_one_right _ hResC
  rw [hOneMul] at hMid
  let res := evalEqListEF3 (decodeEF3List aBuf n) (decodeEF3List bBuf n)
  rcases pack17_packedBound res hResC with ⟨r0, r1, r2, hr0, hr1, hr2, hrEq⟩
  have hPlt128 : PNat < 128 * 256 ^ 16 := by decide
  have hTail : RunsTo 23
      { ops := mv3FnOps_81, ip := 29, codeSep := cs,
        stack := encodeScriptNum (pack17 res) :: remA :: remB :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_81, ip := mv3FnOps_81.size, codeSep := cs,
        stack := encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+(1+(1+19+0)))) (by decide)
    apply rt_nip hact (by decide) rfl
    apply rt_nip hact (by decide) rfl
    apply rt_smallInt 7 hact (by decide) rfl
    have hPlt : PNat < 256 ^ 17 := by decide
    have huR : (⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ : EF3) = res := by
      have h1 := unpack17_of_packed (Nat.lt_trans hr0 hPlt) (Nat.lt_trans hr1 hPlt) (Nat.lt_trans hr2 hPlt)
      rw [← hrEq] at h1; exact h1.symm.trans (unpack17_pack17 res hResC)
    apply rt_invoke cert_mv3_fn58_UNPK_SK hact (by decide) rfl hlk58 decode_mv3FnBody_58
      ⟨hcfg, rfl, rfl, rfl, r0, r1, r2, rest, Nat.lt_trans hr0 hPlt128, Nat.lt_trans hr1 hPlt128, Nat.lt_trans hr2 hPlt128,
       by rw [hrEq],
       by rw [show Int.ofNat r2 % P = res.c2 from congrArg EF3.c2 huR,
              show Int.ofNat r1 % P = res.c1 from congrArg EF3.c1 huR,
              show Int.ofNat r0 % P = res.c0 from congrArg EF3.c0 huR]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hInit hMid) hTail)

/-! ## Section 2: `mv3FnBody_84` (`EVAL_COLW_BETA11`, 99 ops) -/

/-- Pure `EF3` `N_NEXT = 11` shift column-weight polynomial without the outer `(1 - z_12)` factor:
    `lo8 + hi3` over `(z_0, z_1, z_2, z_3) = (z_8, z_9, z_10, z_11)`. -/
def colWBeta11CoreEF3 (beta z0 z1 z2 z3 : EF3) : EF3 × EF3 :=
  let cB1 := colwStepEF3 EF3.one beta z0; let b2 := EF3.sq beta
  let cB2 := colwStepEF3 cB1 b2 z1;       let b4 := EF3.sq b2
  let lo8 := EF3.mul (colwStepEF3 cB2 b4 z2) (EF3.oneMinus z3)
  let b3z01 := EF3.mul (EF3.mul (EF3.mul b2 beta) z0) z1
  let b8 := EF3.sq b4
  let hi3 := EF3.mul (EF3.mul (EF3.mul b8 (EF3.sub cB2 b3z01)) (EF3.oneMinus z2)) z3
  (lo8, hi3)

/-- **Certified `mv3FnBody_84` (`EVAL_COLW_BETA11`, 99 ops):**
    Computes packed `pack17 lo8 + pack17 hi3` (with `PackedBound (2 * PNat)` and
    `unpack17 = EF3.add lo8 hi3`) for `N_NEXT = 11` shift columns! -/
theorem cert_mv3_fn84_EVAL_COLW_BETA11 :
    FnSpec mv3FnOps_84 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 880 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (beta : EF3) (zBuf : ByteArray) (rest : List ByteArray),
        beta.canonical ∧ 96 ≤ zBuf.size ∧
        let z0 := decodeEF3_24 (zBuf.extract 0 24)
        let z1 := decodeEF3_24 (zBuf.extract 24 48)
        let z2 := decodeEF3_24 (zBuf.extract 48 72)
        let z3 := decodeEF3_24 (zBuf.extract 72 96)
        z0.canonical ∧ z1.canonical ∧ z2.canonical ∧ z3.canonical ∧
        let (lo8, hi3) := colWBeta11CoreEF3 beta z0 z1 z2 z3
        sin = encodeScriptNum (pack17 beta) :: zBuf :: rest ∧
        sout = encodeScriptNum (pack17 lo8 + pack17 hi3) :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, beta, zBuf, rest, hbeta, hzSz, hz0, hz1, hz2, hz3, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  let z0 := decodeEF3_24 (zBuf.extract 0 24)
  let z1 := decodeEF3_24 (zBuf.extract 24 48)
  let z2 := decodeEF3_24 (zBuf.extract 48 72)
  let z3 := decodeEF3_24 (zBuf.extract 72 96)
  have hlk69 := mv3_lk_small htbl 5 0x05 mv3FnBody_69 (mv3_enc_small 5 (by decide) (by decide)) mv3FnLookup_69
  have hlk72 := mv3FnLookup_of_hasTable htbl mv3FnLookup_72
  have hlk36 := mv3_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk56 := mv3_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  have hstepEq : ∀ a g z : EF3, EF3.mul (EF3.add (ef3OneMinus z) (EF3.mul g z)) a = colwStepEF3 a g z := fun a g z => by
    unfold colwStepEF3
    congr 1
    unfold ef3OneMinus EF3.addBase EF3.add EF3.sub EF3.one EF3.mul fAdd fSub
    simp only [EF3.mk.injEq]
    have hmodEq : ∀ x y : Int, (x - y) % P = 0 → x % P = y % P := fun x y h => by
      have h0 := Int.emod_add_ediv (x - y) P; rw [h, Int.zero_add] at h0
      have hx : x = y + P * ((x - y) / P) := by omega
      rw [hx, Int.add_mul_emod_self_left]
    have haddP : ∀ x : Int, (x + P) % P = x % P := fun x => by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    have hmulP : ∀ u v : Int, (u * ((v + P) % P)) % P = (u * v) % P := fun u v => by
      rw [Int.mul_emod, Int.emod_emod, haddP, ← Int.mul_emod]
    have haddL : ∀ x y : Int, ((x + P) % P + y % P) % P = (x + y) % P := fun x y => by
      rw [Int.add_emod, Int.emod_emod, haddP, Int.emod_emod, ← Int.add_emod]
    have hadd1 : ∀ x : Int, (x % P + 1) % P = (x + 1) % P := fun x => by
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    refine ⟨?_, ?_, ?_⟩
    · apply hmodEq
      have hinner : (z.c1 * ((g.c2 - 0 + P) % P) + z.c2 * ((g.c1 - 0 + P) % P)) % P =
          (z.c1 * g.c2 + z.c2 * g.c1) % P := by
        rw [Int.add_emod, hmulP, hmulP, Int.sub_zero, Int.sub_zero, ← Int.add_emod]
      have h1 : (z.c0 * ((g.c0 - 1 + P) % P) + 7 * (z.c1 * ((g.c2 - 0 + P) % P) + z.c2 * ((g.c1 - 0 + P) % P))) % P =
          (z.c0 * (g.c0 - 1) + 7 * (z.c1 * g.c2 + z.c2 * g.c1)) % P := by
        rw [Int.add_emod, hmulP, Int.mul_emod 7 _ P, hinner, ← Int.mul_emod 7 _ P, ← Int.add_emod]
      rw [Int.sub_emod, haddL, h1, hadd1, ← Int.sub_emod]
      have : (1 - z.c0) + (g.c0 * z.c0 + 7 * (g.c1 * z.c2 + g.c2 * z.c1)) -
             ((z.c0 * (g.c0 - 1) + 7 * (z.c1 * g.c2 + z.c2 * g.c1)) + 1) = 0 := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_comm z.c0 g.c0, Int.mul_comm z.c1 g.c2, Int.mul_comm z.c2 g.c1]; omega
      rw [this, Int.zero_emod]
    · apply hmodEq
      have h1 : (z.c0 * ((g.c1 - 0 + P) % P) + z.c1 * ((g.c0 - 1 + P) % P) + 7 * (z.c2 * ((g.c2 - 0 + P) % P))) % P =
          (z.c0 * g.c1 + z.c1 * (g.c0 - 1) + 7 * (z.c2 * g.c2)) % P := by
        have ha : (z.c0 * ((g.c1 - 0 + P) % P) + z.c1 * ((g.c0 - 1 + P) % P)) % P =
            (z.c0 * g.c1 + z.c1 * (g.c0 - 1)) % P := by
          rw [Int.add_emod, hmulP, hmulP, Int.sub_zero, ← Int.add_emod]
        rw [Int.add_emod, ha, Int.mul_emod 7 _ P, hmulP, Int.sub_zero, ← Int.mul_emod 7 _ P, ← Int.add_emod]
      rw [Int.sub_emod, haddL, Int.emod_emod, h1, ← Int.sub_emod]
      have : (0 - z.c1) + (g.c0 * z.c1 + g.c1 * z.c0 + 7 * (g.c2 * z.c2)) -
             (z.c0 * g.c1 + z.c1 * (g.c0 - 1) + 7 * (z.c2 * g.c2)) = 0 := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_comm z.c0 g.c1, Int.mul_comm z.c1 g.c0, Int.mul_comm z.c2 g.c2]; omega
      rw [this, Int.zero_emod]
    · apply hmodEq
      have h1 : (z.c0 * ((g.c2 - 0 + P) % P) + z.c1 * ((g.c1 - 0 + P) % P) + z.c2 * ((g.c0 - 1 + P) % P)) % P =
          (z.c0 * g.c2 + z.c1 * g.c1 + z.c2 * (g.c0 - 1)) % P := by
        have ha : (z.c0 * ((g.c2 - 0 + P) % P) + z.c1 * ((g.c1 - 0 + P) % P)) % P =
            (z.c0 * g.c2 + z.c1 * g.c1) % P := by
          rw [Int.add_emod, hmulP, hmulP, Int.sub_zero, Int.sub_zero, ← Int.add_emod]
        rw [Int.add_emod, ha, hmulP, ← Int.add_emod]
      rw [Int.sub_emod, haddL, Int.emod_emod, h1, ← Int.sub_emod]
      have : (0 - z.c2) + (g.c0 * z.c2 + g.c1 * z.c1 + g.c2 * z.c0) -
             (z.c0 * g.c2 + z.c1 * g.c1 + z.c2 * (g.c0 - 1)) = 0 := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_comm z.c0 g.c2, Int.mul_comm z.c1 g.c1, Int.mul_comm z.c2 g.c0]; omega
      rw [this, Int.zero_emod]
  let cB1 := colwStepEF3 EF3.one beta z0
  let b2 := EF3.mul beta beta
  let cB2 := colwStepEF3 cB1 b2 z1
  let b3 := EF3.mul b2 beta
  let b3z0 := EF3.mul b3 z0
  let b3z01 := EF3.mul b3z0 z1
  let diff := EF3.sub cB2 b3z01
  let b4 := EF3.mul b2 b2
  let b8 := EF3.mul b4 b4
  let lo8a := colwStepEF3 cB2 b4 z2
  let lo8 := EF3.mul lo8a (EF3.oneMinus z3)
  let hi1 := EF3.mul b8 diff
  let hi2 := EF3.mul hi1 (EF3.oneMinus z2)
  let hi3 := EF3.mul hi2 z3
  have hcB1 : cB1.canonical := mv2_ef3_mul_canon _ _
  have hb2C : b2.canonical := mv2_ef3_mul_canon _ _
  have hcB2 : cB2.canonical := mv2_ef3_mul_canon _ _
  have hb3C : b3.canonical := mv2_ef3_mul_canon _ _
  have hb3z0C : b3z0.canonical := mv2_ef3_mul_canon _ _
  have hb3z01C : b3z01.canonical := mv2_ef3_mul_canon _ _
  have hdiffC : diff.canonical := mv2_ef3_sub_canon _ _
  have hb4C : b4.canonical := mv2_ef3_mul_canon _ _
  have hb8C : b8.canonical := mv2_ef3_mul_canon _ _
  have hlo8aC : lo8a.canonical := mv2_ef3_mul_canon _ _
  have hlo8C : lo8.canonical := mv2_ef3_mul_canon _ _
  have hhi1C : hi1.canonical := mv2_ef3_mul_canon _ _
  have hhi2C : hi2.canonical := mv2_ef3_mul_canon _ _
  have hhi3C : hi3.canonical := mv2_ef3_mul_canon _ _
  have h1P : PNat < 128 * 256 ^ 16 := by decide
  have h2P : 2 * PNat < 128 * 256 ^ 16 := by decide
  have h3P : 3 * PNat < 128 * 256 ^ 16 := by decide
  have hPpk1 : PackedBound (3 * PNat) (P_PACKED + 1) :=
    packedBound_mono (by decide)
      (mv2_packedBound_add mv3_P_PACKED_bound (⟨1, 0, 0, by decide, by decide, by decide, by simp⟩ : PackedBound PNat 1))
  have ⟨hDiffBd, hDiffU⟩ := mv3_sub_add_P_props cB2 b3z01 hcB2 hb3z01C
  have ⟨hOm3Bd, hOm3U⟩ := mv3_oneMinus_pack17_props z3 hz3
  have ⟨hOm2Bd, hOm2U⟩ := mv3_oneMinus_pack17_props z2 hz2
  have hEnc48 : ByteArray.mk #[0x30] = encodeScriptNum (Int.ofNat 48) := mv3_enc_48
  have hEnc72 : ByteArray.mk #[0x48] = encodeScriptNum (Int.ofNat 72) :=
    (encodeScriptNum_of_pos_bytes 72 [0x48] _ (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  -- Chunk 1: ips 0..45 (compute `cB1`, `b2`, `cB2`, `b3z01`, push `cB2 - b3z01 + P_PK` to alt)
  have hC1 : RunsTo 443
      { ops := mv3FnOps_84, ip := 0, codeSep := cs,
        stack := encodeScriptNum (pack17 beta) :: zBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_84, ip := 46, codeSep := cs,
        stack := encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 cB2) :: zBuf :: rest,
        altStack := encodeScriptNum (pack17 cB2 - pack17 b3z01 + P_PACKED) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 82 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 82 + (1 + (1 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (0))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_smallInt 1 hact (by decide) rfl
    rw [show Int.ofNat 1 = pack17 EF3.one from mv3_pack17_one.symm]
    apply rt_over hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by decide) rfl hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, EF3.one, beta, z0, _, mv3_ef3_one_canon, hbeta, hz0, rfl, by rw [hstepEq]⟩
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, beta, beta, _, hbeta, hbeta, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_24]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 24, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by decide) rfl hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, cB1, b2, z1, _, hcB1, hb2C, hz1, rfl, by rw [hstepEq]⟩
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_roll hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, b2, beta, _, hb2C, hbeta, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (Int.ofNat 0) from rfl]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 0, _, fitsNum_small 0 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, b3, z0, _, hb3C, hz0, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact (by decide) rfl (by decide) (by decide); rw [mv3_enc_24]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 24, _, fitsNum_small 24 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, b3z0, z1, _, hb3z0C, hz1, rfl, rfl⟩
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (n := 2) rfl
    apply rt_swap hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h1P (pack17_packedBound cB2 hcB2))
      (mv3_fitsNum_packedBound h1P (pack17_packedBound b3z01 hb3z01C))
      (mv3_fitsNum_sub_canon cB2 b3z01 hcB2 hb3z01C)
    apply rt_smallInt 14 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn56_P_PK hact (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_add hcfg hact (by decide) rfl
      (mv3_fitsNum_sub_canon cB2 b3z01 hcB2 hb3z01C)
      (mv3_fitsNum_packedBound h2P mv3_P_PACKED_bound)
      (mv3_fitsNum_packedBound h2P hDiffBd)
    apply rt_toAlt hact (by decide) rfl
    exact runsTo_refl _
  -- Chunk 2: ips 46..98 (compute `b4`, `b8`, `lo8`, `hi3`, add & nip `zBuf`)
  have hC2 : RunsTo 437
      { ops := mv3FnOps_84, ip := 46, codeSep := cs,
        stack := encodeScriptNum (pack17 b2) :: encodeScriptNum (pack17 cB2) :: zBuf :: rest,
        altStack := encodeScriptNum (pack17 cB2 - pack17 b3z01 + P_PACKED) :: altOut,
        controlStack := ctrl, fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_84, ip := mv3FnOps_84.size, codeSep := cs,
        stack := encodeScriptNum (pack17 lo8 + pack17 hi3) :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 82 + (1 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + 24 + (1 + (1 + 34 + (1 + (1 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, b2, b2, _, hb2C, hb2C, rfl, rfl⟩
    apply rt_dup hact (by decide) rfl
    apply rt_dup hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, b4, b4, _, hb4C, hb4C, rfl, rfl⟩
    apply rt_toAlt hact (by decide) rfl
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (n := 2) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by decide) rfl (by decide) (by decide); rw [hEnc48]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 48, _, fitsNum_small 48 (by decide), by omega, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x14]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn72_EQ_PART_PK hact (by decide) rfl hlk72 decode_mv3FnBody_72
      ⟨hcfg, htbl, rfl, rfl, rfl, cB2, b4, z2, _, hcB2, hb4C, hz2, rfl, by rw [hstepEq]⟩
    apply rt_drop hact (by decide) rfl
    apply rt_smallInt 1 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 1 (by decide)) (n := 1) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by decide) rfl (by decide) (by decide); rw [hEnc72]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 72, _, fitsNum_small 72 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 14 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn56_P_PK hact (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h2P mv3_P_PACKED_bound) (mv3_fitsNum_packedBound h3P hPpk1)
    apply rt_swap hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h3P hPpk1) (mv3_fitsNum_packedBound h1P (pack17_packedBound z3 hz3))
      (mv3_fitsNum_packedBound h2P hOm3Bd)
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 lo8a, P_PACKED + 1 - pack17 z3, zBuf :: rest,
       packedBound_mono (by omega) (pack17_packedBound lo8a hlo8aC), hOm3Bd, rfl,
       by rw [unpack17_pack17 lo8a hlo8aC, hOm3U]⟩
    apply rt_fromAlt hact (by decide) rfl
    apply rt_fromAlt hact (by decide) rfl
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 b8, pack17 cB2 - pack17 b3z01 + P_PACKED,
       encodeScriptNum (pack17 lo8) :: zBuf :: rest,
       packedBound_mono (by omega) (pack17_packedBound b8 hb8C), hDiffBd, rfl,
       by rw [unpack17_pack17 b8 hb8C, hDiffU]⟩
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (n := 2) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x30]) hcfg hact (by decide) rfl (by decide) (by decide); rw [hEnc48]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 48, _, fitsNum_small 48 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 14 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn56_P_PK hact (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
    apply rt_1add hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h2P mv3_P_PACKED_bound) (mv3_fitsNum_packedBound h3P hPpk1)
    apply rt_swap hact (by decide) rfl
    apply rt_sub hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h3P hPpk1) (mv3_fitsNum_packedBound h1P (pack17_packedBound z2 hz2))
      (mv3_fitsNum_packedBound h2P hOm2Bd)
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, pack17 hi1, P_PACKED + 1 - pack17 z2,
       encodeScriptNum (pack17 lo8) :: zBuf :: rest,
       packedBound_mono (by omega) (pack17_packedBound hi1 hhi1C), hOm2Bd, rfl,
       by rw [unpack17_pack17 hi1 hhi1C, hOm2U]⟩
    apply rt_smallInt 2 hact (by decide) rfl
    apply rt_pick hcfg hact (by decide) rfl (fitsNum_small 2 (by decide)) (n := 2) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x48]) hcfg hact (by decide) rfl (by decide) (by decide); rw [hEnc72]
    apply rt_smallInt 5 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn69_SLICE24_PK17 hact (by decide) rfl hlk69 decode_mv3FnBody_69
      ⟨hcfg, htbl, rfl, rfl, rfl, zBuf, 72, _, fitsNum_small 72 (by decide), by omega, rfl, rfl⟩
    apply rt_smallInt 3 hact (by decide) rfl
    apply rt_invoke cert_mv3_fn36_MULE_PK hact (by decide) rfl hlk36 decode_mv3FnBody_36
      ⟨hcfg, rfl, rfl, rfl, hi2, z3, encodeScriptNum (pack17 lo8) :: zBuf :: rest, hhi2C, hz3, rfl, rfl⟩
    apply rt_add hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h1P (pack17_packedBound lo8 hlo8C))
      (mv3_fitsNum_packedBound h1P (pack17_packedBound hi3 hhi3C))
      (mv3_fitsNum_packedBound h2P (packedBound_mono (by decide) (mv2_packedBound_add (pack17_packedBound lo8 hlo8C) (pack17_packedBound hi3 hhi3C))))
    apply rt_nip hact (by decide) rfl
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans hC1 hC2)

/-! ## Section 3: `mv3FnBody_82` (`EVAL_SHIFT_T`, 80 ops) -/

private theorem mv3_shift_eqBit_props (r y : EF3) (hr : r.canonical) (hy : y.canonical) :
    let ry := EF3.mul r y
    let a := pack17 r - pack17 ry + P_PACKED
    let b := pack17 y - pack17 ry + P_PACKED
    let eq := P_PACKED * 4 + 1 - (a + b)
    PackedBound (2 * PNat) a ∧ unpack17 a = EF3.mul r (ef3OneMinus y) ∧
    PackedBound (2 * PNat) b ∧ unpack17 b = EF3.mul (ef3OneMinus r) y ∧
    PackedBound (4 * PNat) eq ∧ unpack17 eq = ef3EqBit r y := by
  have hryC : (EF3.mul r y).canonical := mv2_ef3_mul_canon r y
  have ⟨haBd, haU⟩ := mv3_sub_add_P_props r (EF3.mul r y) hr hryC
  have ⟨hbBd, hbU⟩ := mv3_sub_add_P_props y (EF3.mul r y) hy hryC
  have hmodEq : ∀ x y : Int, (x - y) % P = 0 → x % P = y % P := fun x y h => by
    have h0 := Int.emod_add_ediv (x - y) P; rw [h, Int.zero_add] at h0
    have hx : x = y + P * ((x - y) / P) := by omega
    rw [hx, Int.add_mul_emod_self_left]
  have haddP : ∀ x : Int, (x + P) % P = x % P := fun x => by
    rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
  have hmulR : ∀ (A B : EF3), A.canonical → B.canonical →
      EF3.sub A (EF3.mul A B) = EF3.mul A (ef3OneMinus B) := by
    intro A B hA hB
    unfold ef3OneMinus EF3.sub EF3.one EF3.mul fSub
    simp only [EF3.mk.injEq]
    have hmulP : ∀ u v : Int, (u * ((v + P) % P)) % P = (u * v) % P := fun u v => by
      rw [Int.mul_emod, Int.emod_emod, haddP, ← Int.mul_emod]
    have hsubM : ∀ x y : Int, (x - y % P + P) % P = (x - y) % P := fun x y => by
      rw [haddP, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    refine ⟨?_, ?_, ?_⟩
    · apply hmodEq
      have hinner : (A.c1 * ((0 - B.c2 + P) % P) + A.c2 * ((0 - B.c1 + P) % P)) % P =
          (A.c1 * (-B.c2) + A.c2 * (-B.c1)) % P := by
        rw [Int.add_emod, hmulP, hmulP, Int.zero_sub, Int.zero_sub, ← Int.add_emod]
      have ht : (A.c0 * ((1 - B.c0 + P) % P) + 7 * (A.c1 * ((0 - B.c2 + P) % P) + A.c2 * ((0 - B.c1 + P) % P))) % P =
          (A.c0 * (1 - B.c0) + 7 * (A.c1 * (-B.c2) + A.c2 * (-B.c1))) % P := by
        rw [Int.add_emod, hmulP, Int.mul_emod 7 _ P, hinner, ← Int.mul_emod 7 _ P, ← Int.add_emod]
      rw [Int.sub_emod, hsubM, ht, ← Int.sub_emod]
      have : A.c0 - (A.c0 * B.c0 + 7 * (A.c1 * B.c2 + A.c2 * B.c1)) -
             (A.c0 * (1 - B.c0) + 7 * (A.c1 * -B.c2 + A.c2 * -B.c1)) = 0 := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_neg]; omega
      rw [this, Int.zero_emod]
    · apply hmodEq
      have ht : (A.c0 * ((0 - B.c1 + P) % P) + A.c1 * ((1 - B.c0 + P) % P) + 7 * (A.c2 * ((0 - B.c2 + P) % P))) % P =
          (A.c0 * (-B.c1) + A.c1 * (1 - B.c0) + 7 * (A.c2 * (-B.c2))) % P := by
        have h12 : (A.c0 * ((0 - B.c1 + P) % P) + A.c1 * ((1 - B.c0 + P) % P)) % P =
            (A.c0 * (-B.c1) + A.c1 * (1 - B.c0)) % P := by
          rw [Int.add_emod, hmulP, hmulP, Int.zero_sub, ← Int.add_emod]
        rw [Int.add_emod, h12, Int.mul_emod 7 _ P, hmulP, Int.zero_sub, ← Int.mul_emod 7 _ P, ← Int.add_emod]
      rw [Int.sub_emod, hsubM, ht, ← Int.sub_emod]
      have : A.c1 - (A.c0 * B.c1 + A.c1 * B.c0 + 7 * (A.c2 * B.c2)) -
             (A.c0 * -B.c1 + A.c1 * (1 - B.c0) + 7 * (A.c2 * -B.c2)) = 0 := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_neg]; omega
      rw [this, Int.zero_emod]
    · apply hmodEq
      have ht : (A.c0 * ((0 - B.c2 + P) % P) + A.c1 * ((0 - B.c1 + P) % P) + A.c2 * ((1 - B.c0 + P) % P)) % P =
          (A.c0 * (-B.c2) + A.c1 * (-B.c1) + A.c2 * (1 - B.c0)) % P := by
        have h12 : (A.c0 * ((0 - B.c2 + P) % P) + A.c1 * ((0 - B.c1 + P) % P)) % P =
            (A.c0 * (-B.c2) + A.c1 * (-B.c1)) % P := by
          rw [Int.add_emod, hmulP, hmulP, Int.zero_sub, Int.zero_sub, ← Int.add_emod]
        rw [Int.add_emod, h12, hmulP, ← Int.add_emod]
      rw [Int.sub_emod, hsubM, ht, ← Int.sub_emod]
      have : A.c2 - (A.c0 * B.c2 + A.c1 * B.c1 + A.c2 * B.c0) -
             (A.c0 * -B.c2 + A.c1 * -B.c1 + A.c2 * (1 - B.c0)) = 0 := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_neg, Int.mul_neg]; omega
      rw [this, Int.zero_emod]
  have haU' : unpack17 (pack17 r - pack17 (EF3.mul r y) + P_PACKED) = EF3.mul r (ef3OneMinus y) :=
    haU.trans (hmulR r y hr hy)
  have hbU' : unpack17 (pack17 y - pack17 (EF3.mul r y) + P_PACKED) = EF3.mul (ef3OneMinus r) y := by
    rw [mv3_ef3_mul_comm (ef3OneMinus r) y]
    exact hbU.trans (by rw [mv3_ef3_mul_comm r y]; exact hmulR y r hy hr)
  -- Notice `P_PACKED * 4 + 1 - ((pack17 r - pack17 ry + P_PACKED) + (pack17 y - pack17 ry + P_PACKED)) = eqStepPkVal r y`!
  have heqId : P_PACKED * 4 + 1 - ((pack17 r - pack17 (EF3.mul r y) + P_PACKED) + (pack17 y - pack17 (EF3.mul r y) + P_PACKED)) =
      eqStepPkVal r y := by
    unfold eqStepPkVal; omega
  have ⟨heqBd, heqU⟩ := eqStepPkVal_props r y hr hy
  refine ⟨haBd, haU', hbBd, hbU', heqId ▸ heqBd, heqId ▸ heqU⟩

set_option maxHeartbeats 800000 in
/-- **Certified `mv3FnBody_82` (`EVAL_SHIFT_T`, 80 ops):**
    6-bit cyclic shift bijection × `eq(r[6], y[6])` matching `evalMinivmShiftTSpec`! -/
theorem cert_mv3_fn82_EVAL_SHIFT_T :
    FnSpec mv3FnOps_82 (fun _ _ cfg fn sin alt cost sout altOut fnOut =>
      OkCfg cfg ∧ HasMiniVmV3Table fn ∧ cost = 1329 ∧ altOut = alt ∧ fnOut = fn ∧
      ∃ (rBuf yBuf : ByteArray) (rest : List ByteArray),
        rBuf.size = 168 ∧ yBuf.size = 168 ∧
        (∀ i < 7, (decodeEF3_24 (rBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        (∀ i < 7, (decodeEF3_24 (yBuf.extract (24 * i) (24 * (i + 1)))).canonical) ∧
        let res := evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7)
        sin = yBuf :: rBuf :: rest ∧
        sout = encodeScriptNum res.c2 :: encodeScriptNum res.c1 :: encodeScriptNum res.c0 :: rest) := by
  intro tx idx cfg fn sin alt cost sout altOut fnOut
    ⟨hcfg, htbl, hcost, halt, hfn, rBuf, yBuf, rest, hrSz, hySz, hrCan, hyCan, hsin, hsout⟩ cs ctrl hact
  subst hcost; subst halt; subst hfn; subst hsin; subst hsout
  have hlk67 := mv3FnLookup_of_hasTable htbl mv3FnLookup_67
  have hlk36 := mv3_lk_small htbl 3 0x03 mv3FnBody_36 (mv3_enc_small 3 (by decide) (by decide)) mv3FnLookup_36
  have hlk56 := mv3_lk_small htbl 14 0x0e mv3FnBody_56 (mv3_enc_small 14 (by decide) (by decide)) mv3FnLookup_56
  have hlk70 := mv3FnLookup_of_hasTable htbl mv3FnLookup_70
  have hlk54 := mv3FnLookup_of_hasTable htbl mv3FnLookup_54
  have hlk71 := mv3FnLookup_of_hasTable htbl mv3FnLookup_71
  have hlk58 := mv3_lk_small htbl 7 0x07 mv3FnBody_58 (mv3_enc_small 7 (by decide) (by decide)) mv3FnLookup_58
  have hact1 : executionIsActive (.loop 2 false :: ctrl) = true := by simp [executionIsActive, hact]
  have h1P : PNat < 128 * 256 ^ 16 := by decide
  have h2P : 2 * PNat < 128 * 256 ^ 16 := by decide
  have h4P : 4 * PNat < 128 * 256 ^ 16 := by decide
  have h5P : 5 * PNat < 128 * 256 ^ 16 := by decide
  -- Combined sum-of-two-Kronecker-products fold helper for `acc * eq + carry * b`:
  have hSumFold : ∀ (acc carry : EF3) (eqVal bVal : Int) (eEq eB : EF3),
      acc.canonical → carry.canonical →
      PackedBound (4 * PNat) eqVal → unpack17 eqVal = eEq →
      PackedBound (2 * PNat) bVal → unpack17 bVal = eB →
      ∃ lo hi r0 r1 r2 : Nat,
        lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
        r0 < 128 * 256 ^ 16 ∧ r1 < 128 * 256 ^ 16 ∧ r2 < 128 * 256 ^ 16 ∧
        FitsNum (eqVal * pack17 acc) ∧ FitsNum (bVal * pack17 carry) ∧
        FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) ∧
        FitsNum (Int.ofNat lo + Int.ofNat hi * 7) ∧
        eqVal * pack17 acc + bVal * pack17 carry = Int.ofNat (lo + 256 ^ 51 * hi) ∧
        Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) ∧
        (⟨Int.ofNat r0 % P, Int.ofNat r1 % P, Int.ofNat r2 % P⟩ : EF3) =
          EF3.add (EF3.mul acc eEq) (EF3.mul carry eB) := by
    intro acc carry eqVal bVal eEq eB hacc hcar heqBd heqU hbBd hbU
    rcases heqBd with ⟨a0, a1, a2, ha0, ha1, ha2, rfl⟩
    rcases pack17_packedBound acc hacc with ⟨b0, b1, b2, hb0, hb1, hb2, haccE⟩
    rcases hbBd with ⟨c0, c1, c2, hc0', hc1', hc2', rfl⟩
    rcases pack17_packedBound carry hcar with ⟨d0, d1, d2, hd0, hd1, hd2, hcarE⟩
    have h1 := mule_fold85_algebra_4P1P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    have h24 : 2 * PNat ≤ 4 * PNat := by decide
    have h2 := mule_fold85_algebra_4P1P c0 c1 c2 d0 d1 d2
      (Nat.lt_of_lt_of_le hc0' h24) (Nat.lt_of_lt_of_le hc1' h24) (Nat.lt_of_lt_of_le hc2' h24) hd0 hd1 hd2
    rcases h1 with ⟨hlo1, hhi1, hr01, hr11, hr21, hprod1, hfold1, hc01, hc11, hc21⟩
    rcases h2 with ⟨hlo2, hhi2, hr02, hr12, hr22, hprod2, hfold2, hc02, hc12, hc22⟩
    let s0A := a0 * b0; let s1A := a0 * b1 + a1 * b0; let s2A := a0 * b2 + a1 * b1 + a2 * b0
    let s3A := a1 * b2 + a2 * b1; let s4A := a2 * b2
    let s0B := c0 * d0; let s1B := c0 * d1 + c1 * d0; let s2B := c0 * d2 + c1 * d1 + c2 * d0
    let s3B := c1 * d2 + c2 * d1; let s4B := c2 * d2
    let lo1 := s0A + 256 ^ 17 * (s1A + 256 ^ 17 * s2A); let hi1 := s3A + 256 ^ 17 * s4A
    let lo2 := s0B + 256 ^ 17 * (s1B + 256 ^ 17 * s2B); let hi2 := s3B + 256 ^ 17 * s4B
    have hsum12 : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h24lt : 24 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hm1 : ∀ x y : Nat, x < 4 * PNat → y < PNat → x * y < 4 * PNat ^ 2 := fun x y hx hy => by
      have h1' : x * y ≤ 4 * PNat * y := Nat.mul_le_mul_right y (Nat.le_of_lt hx)
      have h2' : 4 * PNat * y < 4 * PNat * PNat := Nat.mul_lt_mul_of_pos_left hy (by decide)
      have h3' : 4 * PNat * PNat = 4 * PNat ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
      omega
    have hlo12 : lo1 + lo2 < 128 * 256 ^ 50 := by
      have hs0 : s0A + s0B < 8 * PNat ^ 2 := by have := hm1 a0 b0 ha0 hb0; have := hm1 c0 d0 (by omega) hd0; omega
      have hs1 : s1A + s1B < 16 * PNat ^ 2 := by
        have := hm1 a0 b1 ha0 hb1; have := hm1 a1 b0 ha1 hb0
        have := hm1 c0 d1 (by omega) hd1; have := hm1 c1 d0 (by omega) hd0; omega
      have hs2 : s2A + s2B < 24 * PNat ^ 2 := by
        have := hm1 a0 b2 ha0 hb2; have := hm1 a1 b1 ha1 hb1; have := hm1 a2 b0 ha2 hb0
        have := hm1 c0 d2 (by omega) hd2; have := hm1 c1 d1 (by omega) hd1; have := hm1 c2 d0 (by omega) hd0; omega
      have hEqL : lo1 + lo2 = (s0A + s0B) + 256 ^ 17 * ((s1A + s1B) + 256 ^ 17 * (s2A + s2B)) := by
        dsimp [lo1, lo2]; simp only [Nat.mul_add]; omega
      rw [hEqL]
      have hpow : 128 * 256 ^ 50 = 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_left_comm, ← Nat.pow_add]
      rw [hpow]
      have h1' : (s1A + s1B) + 256 ^ 17 * (s2A + s2B) + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
        have := Nat.mul_le_mul_left (256 ^ 17) (by omega : s2A + s2B + 1 ≤ 128 * 256 ^ 16)
        rw [Nat.mul_succ] at this; omega
      have h2' := Nat.mul_le_mul_left (256 ^ 17) h1'
      rw [Nat.mul_succ] at h2'; omega
    have hhi12 : hi1 + hi2 < 128 * 256 ^ 33 := by
      have hs3 : s3A + s3B < 16 * PNat ^ 2 := by
        have := hm1 a1 b2 ha1 hb2; have := hm1 a2 b1 ha2 hb1
        have := hm1 c1 d2 (by omega) hd2; have := hm1 c2 d1 (by omega) hd1; omega
      have hs4 : s4A + s4B < 8 * PNat ^ 2 := by have := hm1 a2 b2 ha2 hb2; have := hm1 c2 d2 (by omega) hd2; omega
      have hEqH : hi1 + hi2 = (s3A + s3B) + 256 ^ 17 * (s4A + s4B) := by
        dsimp [hi1, hi2]; simp only [Nat.mul_add]; omega
      rw [hEqH]
      have hpow : 128 * 256 ^ 33 = 256 ^ 17 * (128 * 256 ^ 16) := by rw [Nat.mul_left_comm, ← Nat.pow_add]
      rw [hpow]
      have h1' := Nat.mul_le_mul_left (256 ^ 17) (by omega : s4A + s4B + 1 ≤ 128 * 256 ^ 16)
      rw [Nat.mul_succ] at h1'; omega
    have hfit85 : ∀ u v : Nat, u < 128 * 256 ^ 50 → v < 128 * 256 ^ 33 →
        FitsNum (Int.ofNat (u + 256 ^ 51 * v)) := fun u v hu hv => by
      have hlt : u + 256 ^ 51 * v < 256 ^ 85 := by
        have h1' : u < 256 ^ 51 := Nat.lt_trans hu (by rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
                                                       exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
        have h2' := Nat.mul_le_mul_left (256 ^ 51) (by omega : v + 1 ≤ 128 * 256 ^ 33)
        have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, show 256 ^ 85 = 256 * 256 ^ 84 by rw [Nat.pow_succ, Nat.mul_comm]]
          exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
        rw [Nat.mul_add, Nat.mul_one] at h2'; omega
      exact fitsNum_of_natAbs_lt _ 85 (by decide) hlt
    let r0 := (s0A + 7 * s3A) + (s0B + 7 * s3B)
    let r1 := (s1A + 7 * s4A) + (s1B + 7 * s4B)
    let r2 := s2A + s2B
    have hfold12 : Int.ofNat (lo1 + lo2) + Int.ofNat (hi1 + hi2) * 7 =
        Int.ofNat (r0 + 256 ^ 17 * (r1 + 256 ^ 17 * r2)) := by
      have hL : Int.ofNat (lo1 + lo2) + Int.ofNat (hi1 + hi2) * 7 =
          (Int.ofNat lo1 + Int.ofNat hi1 * 7) + (Int.ofNat lo2 + Int.ofNat hi2 * 7) := by
        simp only [Int.ofNat_eq_coe, Int.natCast_add]; omega
      rw [hL, hfold1, hfold2]
      change Int.ofNat _ = _
      apply congrArg Int.ofNat; dsimp [r0, r1, r2]; simp only [Nat.mul_add]; omega
    have h4Plt : 4 * PNat < 256 ^ 17 := by decide
    have hPlt : PNat < 256 ^ 17 := by decide
    have heEq' : (⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ : EF3) = eEq :=
      (unpack17_of_packed (by omega) (by omega) (by omega)).symm.trans heqU
    have haEq' : (⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ : EF3) = acc := by
      have h := unpack17_of_packed (Nat.lt_trans hb0 hPlt) (Nat.lt_trans hb1 hPlt) (Nat.lt_trans hb2 hPlt)
      rw [← haccE] at h; exact h.symm.trans (unpack17_pack17 acc hacc)
    have hbEq' : (⟨Int.ofNat c0 % P, Int.ofNat c1 % P, Int.ofNat c2 % P⟩ : EF3) = eB :=
      (unpack17_of_packed (by omega) (by omega) (by omega)).symm.trans hbU
    have hcEq' : (⟨Int.ofNat d0 % P, Int.ofNat d1 % P, Int.ofNat d2 % P⟩ : EF3) = carry := by
      have h := unpack17_of_packed (Nat.lt_trans hd0 hPlt) (Nat.lt_trans hd1 hPlt) (Nat.lt_trans hd2 hPlt)
      rw [← hcarE] at h; exact h.symm.trans (unpack17_pack17 carry hcar)
    refine ⟨lo1 + lo2, hi1 + hi2, r0, r1, r2, hlo12, hhi12, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega,
            by rw [haccE, hprod1]; exact hfit85 lo1 hi1 hlo1 hhi1,
            by rw [hcarE, hprod2]; exact hfit85 lo2 hi2 hlo2 hhi2,
            hfit85 (lo1 + lo2) (hi1 + hi2) hlo12 hhi12,
            by rw [hfold12]; exact mv3_fitsNum_packedBound (M := 120 * PNat ^ 2) hsum12 ⟨r0, r1, r2, by dsimp [r0]; omega, by dsimp [r1]; omega, by dsimp [r2]; omega, rfl⟩,
            by rw [haccE, hcarE, hprod1, hprod2]
               change Int.ofNat _ = _; apply congrArg Int.ofNat; simp only [Nat.mul_add]; omega,
            hfold12, ?_⟩
    unfold EF3.add fAdd; simp only [EF3.mk.injEq]
    rw [← heEq', ← haEq', ← hbEq', ← hcEq', mv3_ef3_mul_comm ⟨Int.ofNat b0 % P, _, _⟩, mv3_ef3_mul_comm ⟨Int.ofNat d0 % P, _, _⟩]
    rw [← hc01, ← hc11, ← hc21, ← hc02, ← hc12, ← hc22]
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [r0, r1, r2, s0A, s1A, s2A, s3A, s4A, s0B, s1B, s2B, s3B, s4B]
      simp only [Int.ofNat_eq_coe, Int.natCast_add]
      rw [Int.add_emod])
  -- Loop over `k = 6..1` remaining rounds (stopping when remaining `rTail.size = 24`)
  have hLoop : ∀ (k : Nat) (acc carry : EF3) (rB yB : ByteArray),
      1 ≤ k → k ≤ 6 → acc.canonical → carry.canonical →
      rB.size = 24 * (k + 1) → yB.size = 24 * (k + 1) →
      (∀ i < k + 1, (decodeEF3_24 (rB.extract (24 * i) (24 * (i + 1)))).canonical) →
      (∀ i < k + 1, (decodeEF3_24 (yB.extract (24 * i) (24 * (i + 1)))).canonical) →
      let (accE, carE) := shiftTLoop (decodeEF3List rB k) (decodeEF3List yB k) acc carry
      RunsTo (200 * k)
        { ops := mv3FnOps_82, ip := 3, codeSep := cs,
          stack := encodeScriptNum (pack17 carry) :: encodeScriptNum (pack17 acc) :: yB :: rB :: rest,
          altStack := altOut, controlStack := .loop 2 false :: ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
        { ops := mv3FnOps_82, ip := 65, codeSep := cs,
          stack := encodeScriptNum (pack17 carE) :: encodeScriptNum (pack17 accE) ::
                   yB.extract (24 * k) (24 * (k + 1)) :: rB.extract (24 * k) (24 * (k + 1)) :: rest,
          altStack := altOut, controlStack := ctrl,
          fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    intro k
    induction k with
    | zero => intro _ _ _ _ hk; omega
    | succ m ih =>
      intro acc carry rB yB _ hm hacc hcar hrB hyB hrC hyC
      let y0B := yB.extract 0 24; let yTail := yB.extract 24 yB.size
      let r0B := rB.extract 0 24; let rTail := rB.extract 24 rB.size
      let r0 := decodeEF3_24 r0B; let y0 := decodeEF3_24 y0B
      have hy0Sz : y0B.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
      have hr0Sz : r0B.size = 24 := by rw [ba_size_extract _ 0 24 (by omega)]; omega
      have hyTSz : yTail.size = 24 * (m + 1) := by rw [ba_size_extract _ 24 _ (by omega)]; omega
      have hrTSz : rTail.size = 24 * (m + 1) := by rw [ba_size_extract _ 24 _ (by omega)]; omega
      have hr0C : r0.canonical := by simpa [r0, r0B] using hrC 0 (by omega)
      have hy0C : y0.canonical := by simpa [y0, y0B] using hyC 0 (by omega)
      let ry := EF3.mul r0 y0
      have hryC : ry.canonical := mv2_ef3_mul_canon _ _
      let aVal := pack17 r0 - pack17 ry + P_PACKED
      let bVal := pack17 y0 - pack17 ry + P_PACKED
      let eqVal := P_PACKED * 4 + 1 - (aVal + bVal)
      have ⟨haBd, haU, hbBd, hbU, heqBd, heqU⟩ := mv3_shift_eqBit_props r0 y0 hr0C hy0C
      have h4Ppk : PackedBound (8 * PNat) (P_PACKED * 4) := by
        have h := mv2_packedBound_add (mv2_packedBound_add mv3_P_PACKED_bound mv3_P_PACKED_bound)
                    (mv2_packedBound_add mv3_P_PACKED_bound mv3_P_PACKED_bound)
        have hEq : P_PACKED + P_PACKED + (P_PACKED + P_PACKED) = P_PACKED * 4 := by omega
        rw [hEq] at h; exact packedBound_mono (by decide) h
      have h4Ppk1 : PackedBound (9 * PNat) (P_PACKED * 4 + 1) :=
        packedBound_mono (by decide)
          (mv2_packedBound_add h4Ppk (⟨1, 0, 0, by decide, by decide, by decide, by simp⟩ : PackedBound PNat 1))
      have h9P : 9 * PNat < 128 * 256 ^ 16 := by decide
      have hLsh2 : P_PACKED * Int.ofNat (2 ^ 2) = P_PACKED * 4 := rfl
      have ⟨lo, hi, q0, q1, q2, hlo, hhi, hq0, hq1, hq2, hF1, hF2, hFsum, hFfold, hSumE, hFoldE, hResE⟩ :=
        hSumFold acc carry eqVal bVal (ef3EqBit r0 y0) (EF3.mul (ef3OneMinus r0) y0) hacc hcar heqBd heqU hbBd hbU
      let acc' := (shiftTStep acc carry r0 y0).1
      let car' := (shiftTStep acc carry r0 y0).2
      have hacc'Eq : EF3.add (EF3.mul acc (ef3EqBit r0 y0)) (EF3.mul carry (EF3.mul (ef3OneMinus r0) y0)) = acc' := by
        dsimp [acc', shiftTStep]; rw [mv3_ef3_mul_assoc]
      have hcar'Eq : EF3.mul (EF3.mul r0 (ef3OneMinus y0)) carry = car' := by
        dsimp [car', shiftTStep]; rw [mv3_ef3_mul_comm, ← mv3_ef3_mul_assoc]
      have hacc'C : acc'.canonical := mv2_ef3_add_canon _ _
      have hcar'C : car'.canonical := mv2_ef3_mul_canon _ _
      have hStep : RunsTo 199
          { ops := mv3FnOps_82, ip := 3, codeSep := cs,
            stack := encodeScriptNum (pack17 carry) :: encodeScriptNum (pack17 acc) :: yB :: rB :: rest,
            altStack := altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          { ops := mv3FnOps_82, ip := 64, codeSep := cs,
            stack := encodeBool (decide (Int.ofNat rTail.size = 24)) ::
                     encodeScriptNum (pack17 car') :: encodeScriptNum (pack17 acc') :: yTail :: rTail :: rest,
            altStack := altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
        apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + (1 + (1 + (1 + 17 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 17 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 10 + (1 + (1 + 23 + (1 + (1 + (1 + (1 + 34 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide)
        apply rt_smallInt 2 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 2 (by decide)) (n := 2) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide); rw [mv3_enc_24]
        apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact1 (by decide) rfl hlk67 decode_mv3FnBody_67
          ⟨hcfg, rfl, rfl, rfl, y0B, _, hy0Sz, rfl, rfl⟩
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide); rw [mv3_enc_24]
        apply rt_split hcfg hact1 (by decide) rfl (fitsNum_small 24 (by decide)) (by omega)
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact1 (by decide) rfl hlk67 decode_mv3FnBody_67
          ⟨hcfg, rfl, rfl, rfl, r0B, _, hr0Sz, rfl, rfl⟩
        apply rt_2dup hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_invoke cert_mv3_fn36_MULE_PK hact1 (by decide) rfl hlk36 decode_mv3FnBody_36
          ⟨hcfg, rfl, rfl, rfl, y0, r0, _, hy0C, hr0C, rfl, by rw [mv3_ef3_mul_comm y0 r0]⟩
        apply rt_tuck hact1 (by decide) rfl
        apply rt_sub hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h1P (pack17_packedBound r0 hr0C))
          (mv3_fitsNum_packedBound h1P (pack17_packedBound ry hryC))
          (mv3_fitsNum_sub_canon r0 ry hr0C hryC)
        apply rt_smallInt 14 hact1 (by decide) rfl
        apply rt_invoke cert_mv3_fn56_P_PK hact1 (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
        apply rt_add hcfg hact1 (by decide) rfl
          (mv3_fitsNum_sub_canon r0 ry hr0C hryC)
          (mv3_fitsNum_packedBound h2P mv3_P_PACKED_bound)
          (mv3_fitsNum_packedBound h2P haBd)
        apply rt_rot hact1 (by decide) rfl
        apply rt_rot hact1 (by decide) rfl
        apply rt_sub hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h1P (pack17_packedBound y0 hy0C))
          (mv3_fitsNum_packedBound h1P (pack17_packedBound ry hryC))
          (mv3_fitsNum_sub_canon y0 ry hy0C hryC)
        apply rt_smallInt 14 hact1 (by decide) rfl
        apply rt_invoke cert_mv3_fn56_P_PK hact1 (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
        apply rt_add hcfg hact1 (by decide) rfl
          (mv3_fitsNum_sub_canon y0 ry hy0C hryC)
          (mv3_fitsNum_packedBound h2P mv3_P_PACKED_bound)
          (mv3_fitsNum_packedBound h2P hbBd)
        apply rt_2dup hact1 (by decide) rfl
        apply rt_add hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h2P haBd) (mv3_fitsNum_packedBound h2P hbBd)
          (mv3_fitsNum_packedBound h4P (packedBound_mono (by decide) (mv2_packedBound_add haBd hbBd)))
        apply rt_smallInt 14 hact1 (by decide) rfl
        apply rt_invoke cert_mv3_fn56_P_PK hact1 (by decide) rfl hlk56 decode_mv3FnBody_56 ⟨hcfg, rfl, rfl, rfl, rfl⟩
        apply rt_smallInt 2 hact1 (by decide) rfl
        apply rt_lshift hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h2P mv3_P_PACKED_bound) (fitsNum_small 2 (by decide)) (by decide)
          (by rw [hLsh2]; exact mv3_fitsNum_packedBound (by decide) h4Ppk)
        rw [hLsh2]
        apply rt_1add hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound (by decide) h4Ppk) (mv3_fitsNum_packedBound h9P h4Ppk1)
        apply rt_swap hact1 (by decide) rfl
        apply rt_sub hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h9P h4Ppk1)
          (mv3_fitsNum_packedBound h4P (packedBound_mono (by decide) (mv2_packedBound_add haBd hbBd)))
          (mv3_fitsNum_packedBound h4P heqBd)
        apply rt_smallInt 4 hact1 (by decide) rfl
        apply rt_roll hcfg hact1 (by decide) rfl (fitsNum_small 4 (by decide)) (n := 4) rfl
        apply rt_mul hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h4P heqBd) (mv3_fitsNum_packedBound h1P (pack17_packedBound acc hacc)) hF1
        apply rt_swap hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_pick hcfg hact1 (by decide) rfl (fitsNum_small 3 (by decide)) (n := 3) rfl
        apply rt_mul hcfg hact1 (by decide) rfl
          (mv3_fitsNum_packedBound h2P hbBd) (mv3_fitsNum_packedBound h1P (pack17_packedBound carry hcar)) hF2
        apply rt_add hcfg hact1 (by decide) rfl hF1 hF2 (by rw [hSumE]; exact hFsum)
        rw [hSumE]
        apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn70_FOLD17 hact1 (by decide) rfl hlk70 decode_mv3FnBody_70
          ⟨hcfg, rfl, rfl, rfl, lo, hi, _, hlo, hhi, hFfold, rfl, rfl⟩
        rw [hFoldE]
        apply rt_push (.direct 1) (ByteArray.mk #[0x19]) hcfg hact1 (by decide) rfl (by decide) (by decide)
        apply rt_invoke cert_mv3_fn54_CANON17 hact1 (by decide) rfl hlk54 decode_mv3FnBody_54
          ⟨hcfg, rfl, rfl, rfl, q0, q1, q2, _, hq0, hq1, hq2, rfl, by rw [hResE, hacc'Eq]⟩
        apply rt_rot hact1 (by decide) rfl
        apply rt_rot hact1 (by decide) rfl
        apply rt_smallInt 3 hact1 (by decide) rfl
        apply rt_invoke cert_mv3_fn36_MULE_PK_unred hact1 (by decide) rfl hlk36 decode_mv3FnBody_36
          ⟨hcfg, rfl, rfl, rfl, pack17 carry, aVal, encodeScriptNum (pack17 acc') :: rest,
           packedBound_mono (by decide) (pack17_packedBound carry hcar), haBd, rfl,
           by rw [unpack17_pack17 carry hcar, haU, mv3_ef3_mul_comm carry, hcar'Eq]⟩
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        apply rt_size hact1 (by decide) rfl
        apply rt_push (.direct 1) (ByteArray.mk #[0x18]) hcfg hact1 (by decide) rfl (by decide) (by decide); rw [mv3_enc_24]
        apply rt_numEq hcfg hact1 (by decide) rfl (fitsNum_small yTail.size (by omega)) (fitsNum_small 24 (by decide))
        rw [show yTail.size = rTail.size by omega]
        apply rt_toAlt hact1 (by decide) rfl
        apply rt_2swap hact1 (by decide) rfl
        apply rt_fromAlt hact1 (by decide) rfl
        exact runsTo_refl _
      -- Relate `decodeEF3List` head+tail
      have hDecCons : ∀ (bs : ByteArray), bs.size = 24 * (m + 2) →
          decodeEF3List bs (m + 1) =
            decodeEF3_24 (bs.extract 0 24) :: decodeEF3List (bs.extract 24 bs.size) m :=
        fun bs hbs => mv3_decodeEF3List_cons bs m (by omega)
      cases m with
      | zero =>
        have hEq24 : decide (Int.ofNat rTail.size = 24) = true := by rw [hrTSz]; decide
        rw [hEq24] at hStep
        have hunt := runsTo_until_exit
          { ops := mv3FnOps_82, ip := 64, codeSep := cs,
            stack := encodeBool true :: encodeScriptNum (pack17 car') :: encodeScriptNum (pack17 acc') :: yTail :: rTail :: rest,
            altStack := altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          2 ctrl (encodeBool true) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        dsimp only
        rw [hDecCons rB hrB, hDecCons yB hyB]
        simp only [decodeEF3List, shiftTLoop]
        have hrE : rTail = rB.extract (24 * 1) (24 * 2) := by dsimp [rTail]; rw [hrB]
        have hyE : yTail = yB.extract (24 * 1) (24 * 2) := by dsimp [yTail]; rw [hyB]
        rw [← hrE, ← hyE]
        exact rt_cast_cost (by omega) (runsTo_trans hStep hunt)
      | succ m' =>
        have hNe24 : decide (Int.ofNat rTail.size = 24) = false := by
          rw [hrTSz]; simp only [decide_eq_false_iff_not]
          intro h; change Int.ofNat (24 * (m' + 1 + 1)) = Int.ofNat 24 at h
          have h2 := Int.ofNat.inj h; omega
        rw [hNe24] at hStep
        have hunt := runsTo_until_continue
          { ops := mv3FnOps_82, ip := 64, codeSep := cs,
            stack := encodeBool false :: encodeScriptNum (pack17 car') :: encodeScriptNum (pack17 acc') :: yTail :: rTail :: rest,
            altStack := altOut, controlStack := .loop 2 false :: ctrl,
            fnTable := fnOut, tx := tx, inputIndex := idx, cfg := cfg, error := none }
          2 ctrl (encodeBool false) _ rfl hact (by dsimp; decide) rfl rfl rfl (by decide)
        have hrTC : ∀ i < m' + 2, (decodeEF3_24 (rTail.extract (24 * i) (24 * (i + 1)))).canonical := by
          intro i hi
          rw [show rTail.extract (24 * i) (24 * (i + 1)) = rB.extract (24 * (i + 1)) (24 * (i + 2)) from
                mv3_extract24_tail rB i (by omega)]
          exact hrC (i + 1) (by omega)
        have hyTC : ∀ i < m' + 2, (decodeEF3_24 (yTail.extract (24 * i) (24 * (i + 1)))).canonical := by
          intro i hi
          rw [show yTail.extract (24 * i) (24 * (i + 1)) = yB.extract (24 * (i + 1)) (24 * (i + 2)) from
                mv3_extract24_tail yB i (by omega)]
          exact hyC (i + 1) (by omega)
        have hrec := ih acc' car' rTail yTail (by omega) (by omega) hacc'C hcar'C hrTSz hyTSz hrTC hyTC
        dsimp only at hrec ⊢
        rw [hDecCons rB hrB, hDecCons yB hyB]
        simp only [shiftTLoop]
        have hrEx : rTail.extract (24 * (m' + 1)) (24 * (m' + 1 + 1)) = rB.extract (24 * (m' + 1 + 1)) (24 * (m' + 1 + 1 + 1)) := by
          have h := ba_extract_extract rB 24 rB.size (24 * (m' + 1)) 24 (by omega) (by omega)
          simpa [rTail, show 24 * (m' + 1) + 24 = 24 * (m' + 1 + 1) by omega,
                 show 24 + 24 * (m' + 1) = 24 * (m' + 1 + 1) by omega,
                 show 24 * (m' + 1 + 1) + 24 = 24 * (m' + 1 + 1 + 1) by omega] using h
        have hyEx : yTail.extract (24 * (m' + 1)) (24 * (m' + 1 + 1)) = yB.extract (24 * (m' + 1 + 1)) (24 * (m' + 1 + 1 + 1)) := by
          have h := ba_extract_extract yB 24 yB.size (24 * (m' + 1)) 24 (by omega) (by omega)
          simpa [yTail, show 24 * (m' + 1) + 24 = 24 * (m' + 1 + 1) by omega,
                 show 24 + 24 * (m' + 1) = 24 * (m' + 1 + 1) by omega,
                 show 24 * (m' + 1 + 1) + 24 = 24 * (m' + 1 + 1 + 1) by omega] using h
        rw [hrEx, hyEx] at hrec
        exact rt_cast_cost (by omega) (runsTo_trans (runsTo_trans hStep hunt) hrec)
  -- Init (`ips 0..2`)
  have hInit : RunsTo 3
      { ops := mv3FnOps_82, ip := 0, codeSep := cs,
        stack := yBuf :: rBuf :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_82, ip := 3, codeSep := cs,
        stack := encodeScriptNum (pack17 EF3.one) :: encodeScriptNum (pack17 EF3.zero) :: yBuf :: rBuf :: rest,
        altStack := altOut, controlStack := .loop 2 false :: ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1+(1+1)) (by decide)
    apply rt_push .op0 ByteArray.empty hcfg hact (by decide) rfl (by decide) (by decide)
    rw [show ByteArray.empty = encodeScriptNum (pack17 EF3.zero) from by rw [mv3_pack17_zero]; rfl]
    apply rt_smallInt 1 hact (by decide) rfl
    rw [show Int.ofNat 1 = pack17 EF3.one from mv3_pack17_one.symm]
    exact runsTo_begin _ rfl hact (by dsimp; decide) rfl
  have hMid := hLoop 6 EF3.zero EF3.one rBuf yBuf (by decide) (by decide) mv2_ef3_zero_canon mv3_ef3_one_canon
    hrSz hySz hrCan hyCan
  dsimp only at hMid
  let pE := shiftTLoop (decodeEF3List rBuf 6) (decodeEF3List yBuf 6) EF3.zero EF3.one
  have hpEC : pE.1.canonical ∧ pE.2.canonical := by
    have hgen : ∀ (xs ys : List EF3) (a c : EF3), a.canonical → c.canonical →
        (shiftTLoop xs ys a c).1.canonical ∧ (shiftTLoop xs ys a c).2.canonical := by
      intro xs; induction xs with
      | nil => intro _ a c ha hc; exact ⟨ha, hc⟩
      | cons x xs' ihx =>
        intro ys a c ha hc; cases ys with
        | nil => exact ⟨ha, hc⟩
        | cons y ys' => exact ihx ys' _ _ (mv2_ef3_add_canon _ _) (mv2_ef3_mul_canon _ _)
    exact hgen _ _ _ _ mv2_ef3_zero_canon mv3_ef3_one_canon
  let r6B := rBuf.extract 144 168; let y6B := yBuf.extract 144 168
  let r6 := decodeEF3_24 r6B; let y6 := decodeEF3_24 y6B
  have hr6Sz : r6B.size = 24 := by rw [ba_size_extract _ 144 168 (by decide)]; omega
  have hy6Sz : y6B.size = 24 := by rw [ba_size_extract _ 144 168 (by decide)]; omega
  have hr6C : r6.canonical := by simpa [r6, r6B] using hrCan 6 (by decide)
  have hy6C : y6.canonical := by simpa [y6, y6B] using hyCan 6 (by decide)
  have ⟨heq6Bd, heq6U⟩ := eqStepPkVal_props r6 y6 hr6C hy6C
  have hSumC : PackedBound (2 * PNat) (pack17 pE.1 + pack17 pE.2) :=
    packedBound_mono (by omega) (mv2_packedBound_add (pack17_packedBound pE.1 hpEC.1) (pack17_packedBound pE.2 hpEC.2))
  have hSumU : unpack17 (pack17 pE.1 + pack17 pE.2) = EF3.add pE.1 pE.2 := by
    rw [mv3_unpack17_add (by decide) (pack17_packedBound pE.1 hpEC.1) (pack17_packedBound pE.2 hpEC.2),
        unpack17_pack17 pE.1 hpEC.1, unpack17_pack17 pE.2 hpEC.2]
  -- Multiply `eqStepPkVal r6 y6` (`< 4*PNat`) by `pack17 pE.1 + pack17 pE.2` (`< 2*PNat`) -> `120 * PNat^2 < 128 * 256^16`!
  have hFinalMul : ∃ lo hi q0 q1 q2 : Nat,
      lo < 128 * 256 ^ 50 ∧ hi < 128 * 256 ^ 33 ∧
      q0 < 128 * 256 ^ 16 ∧ q1 < 128 * 256 ^ 16 ∧ q2 < 128 * 256 ^ 16 ∧
      FitsNum (Int.ofNat (lo + 256 ^ 51 * hi)) ∧
      FitsNum (Int.ofNat lo + Int.ofNat hi * 7) ∧
      eqStepPkVal r6 y6 * (pack17 pE.1 + pack17 pE.2) = Int.ofNat (lo + 256 ^ 51 * hi) ∧
      Int.ofNat lo + Int.ofNat hi * 7 = Int.ofNat (q0 + 256 ^ 17 * (q1 + 256 ^ 17 * q2)) ∧
      (⟨Int.ofNat q0 % P, Int.ofNat q1 % P, Int.ofNat q2 % P⟩ : EF3) =
        EF3.mul (ef3EqBit r6 y6) (EF3.add pE.1 pE.2) := by
    -- Direct clean split: `eqVal * (p1 + p2) = eqVal * p1 + eqVal * p2` using `mule_fold85_algebra_4P1P` twice!
    rcases heq6Bd with ⟨a0, a1, a2, ha0, ha1, ha2, heq6E⟩
    rcases pack17_packedBound pE.1 hpEC.1 with ⟨b0, b1, b2, hb0, hb1, hb2, hp1E⟩
    rcases pack17_packedBound pE.2 hpEC.2 with ⟨d0, d1, d2, hd0, hd1, hd2, hp2E⟩
    have h1 := mule_fold85_algebra_4P1P a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2
    have h2 := mule_fold85_algebra_4P1P a0 a1 a2 d0 d1 d2 ha0 ha1 ha2 hd0 hd1 hd2
    rcases h1 with ⟨hlo1, hhi1, hr01, hr11, hr21, hprod1, hfold1, hc01, hc11, hc21⟩
    rcases h2 with ⟨hlo2, hhi2, hr02, hr12, hr22, hprod2, hfold2, hc02, hc12, hc22⟩
    let s0A := a0 * b0; let s1A := a0 * b1 + a1 * b0; let s2A := a0 * b2 + a1 * b1 + a2 * b0
    let s3A := a1 * b2 + a2 * b1; let s4A := a2 * b2
    let s0B := a0 * d0; let s1B := a0 * d1 + a1 * d0; let s2B := a0 * d2 + a1 * d1 + a2 * d0
    let s3B := a1 * d2 + a2 * d1; let s4B := a2 * d2
    let lo1 := s0A + 256 ^ 17 * (s1A + 256 ^ 17 * s2A); let hi1 := s3A + 256 ^ 17 * s4A
    let lo2 := s0B + 256 ^ 17 * (s1B + 256 ^ 17 * s2B); let hi2 := s3B + 256 ^ 17 * s4B
    have h120lt : 120 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h24lt : 24 * PNat ^ 2 < 128 * 256 ^ 16 := by decide
    have h128lt : 128 * 256 ^ 16 < 256 ^ 17 := by decide
    have hm1 : ∀ x y : Nat, x < 4 * PNat → y < PNat → x * y < 4 * PNat ^ 2 := fun x y hx hy => by
      have h1' : x * y ≤ 4 * PNat * y := Nat.mul_le_mul_right y (Nat.le_of_lt hx)
      have h2' : 4 * PNat * y < 4 * PNat * PNat := Nat.mul_lt_mul_of_pos_left hy (by decide)
      have h3' : 4 * PNat * PNat = 4 * PNat ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
      omega
    have hlo12 : lo1 + lo2 < 128 * 256 ^ 50 := by
      have hs0 : s0A + s0B < 8 * PNat ^ 2 := by have := hm1 a0 b0 ha0 hb0; have := hm1 a0 d0 ha0 hd0; omega
      have hs1 : s1A + s1B < 16 * PNat ^ 2 := by
        have := hm1 a0 b1 ha0 hb1; have := hm1 a1 b0 ha1 hb0
        have := hm1 a0 d1 ha0 hd1; have := hm1 a1 d0 ha1 hd0; omega
      have hs2 : s2A + s2B < 24 * PNat ^ 2 := by
        have := hm1 a0 b2 ha0 hb2; have := hm1 a1 b1 ha1 hb1; have := hm1 a2 b0 ha2 hb0
        have := hm1 a0 d2 ha0 hd2; have := hm1 a1 d1 ha1 hd1; have := hm1 a2 d0 ha2 hd0; omega
      have hEqL : lo1 + lo2 = (s0A + s0B) + 256 ^ 17 * ((s1A + s1B) + 256 ^ 17 * (s2A + s2B)) := by
        dsimp [lo1, lo2]; simp only [Nat.mul_add]; omega
      rw [hEqL]
      have hpow : 128 * 256 ^ 50 = 256 ^ 17 * (256 ^ 17 * (128 * 256 ^ 16)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.mul_left_comm, ← Nat.pow_add]
      rw [hpow]
      have h1' : (s1A + s1B) + 256 ^ 17 * (s2A + s2B) + 1 ≤ 256 ^ 17 * (128 * 256 ^ 16) := by
        have := Nat.mul_le_mul_left (256 ^ 17) (by omega : s2A + s2B + 1 ≤ 128 * 256 ^ 16)
        rw [Nat.mul_succ] at this; omega
      have h2' := Nat.mul_le_mul_left (256 ^ 17) h1'
      rw [Nat.mul_succ] at h2'; omega
    have hhi12 : hi1 + hi2 < 128 * 256 ^ 33 := by
      have hs3 : s3A + s3B < 16 * PNat ^ 2 := by
        have := hm1 a1 b2 ha1 hb2; have := hm1 a2 b1 ha2 hb1
        have := hm1 a1 d2 ha1 hd2; have := hm1 a2 d1 ha2 hd1; omega
      have hs4 : s4A + s4B < 8 * PNat ^ 2 := by have := hm1 a2 b2 ha2 hb2; have := hm1 a2 d2 ha2 hd2; omega
      have hEqH : hi1 + hi2 = (s3A + s3B) + 256 ^ 17 * (s4A + s4B) := by
        dsimp [hi1, hi2]; simp only [Nat.mul_add]; omega
      rw [hEqH]
      have hpow : 128 * 256 ^ 33 = 256 ^ 17 * (128 * 256 ^ 16) := by rw [Nat.mul_left_comm, ← Nat.pow_add]
      rw [hpow]
      have h1' := Nat.mul_le_mul_left (256 ^ 17) (by omega : s4A + s4B + 1 ≤ 128 * 256 ^ 16)
      rw [Nat.mul_succ] at h1'; omega
    have hfit85 : FitsNum (Int.ofNat ((lo1 + lo2) + 256 ^ 51 * (hi1 + hi2))) := by
      have hlt : (lo1 + lo2) + 256 ^ 51 * (hi1 + hi2) < 256 ^ 85 := by
        have h1' : lo1 + lo2 < 256 ^ 51 := Nat.lt_trans hlo12 (by
          rw [show 256 ^ 51 = 256 * 256 ^ 50 by rw [Nat.pow_succ, Nat.mul_comm]]
          exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
        have h2' := Nat.mul_le_mul_left (256 ^ 51) (by omega : hi1 + hi2 + 1 ≤ 128 * 256 ^ 33)
        have h85 : 256 ^ 51 * (128 * 256 ^ 33) < 256 ^ 85 := by
          rw [Nat.mul_left_comm, ← Nat.pow_add, show 256 ^ 85 = 256 * 256 ^ 84 by rw [Nat.pow_succ, Nat.mul_comm]]
          exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
        rw [Nat.mul_add, Nat.mul_one] at h2'; omega
      exact fitsNum_of_natAbs_lt _ 85 (by decide) hlt
    let q0' := (s0A + 7 * s3A) + (s0B + 7 * s3B)
    let q1' := (s1A + 7 * s4A) + (s1B + 7 * s4B)
    let q2' := s2A + s2B
    have hfold12 : Int.ofNat (lo1 + lo2) + Int.ofNat (hi1 + hi2) * 7 =
        Int.ofNat (q0' + 256 ^ 17 * (q1' + 256 ^ 17 * q2')) := by
      have hL : Int.ofNat (lo1 + lo2) + Int.ofNat (hi1 + hi2) * 7 =
          (Int.ofNat lo1 + Int.ofNat hi1 * 7) + (Int.ofNat lo2 + Int.ofNat hi2 * 7) := by
        simp only [Int.ofNat_eq_coe, Int.natCast_add]; omega
      rw [hL, hfold1, hfold2]
      change Int.ofNat _ = _; apply congrArg Int.ofNat; dsimp [q0', q1', q2']; simp only [Nat.mul_add]; omega
    have h4Plt : 4 * PNat < 256 ^ 17 := by decide
    have hPlt : PNat < 256 ^ 17 := by decide
    have heq6A : (⟨Int.ofNat a0 % P, Int.ofNat a1 % P, Int.ofNat a2 % P⟩ : EF3) = ef3EqBit r6 y6 := by
      have h := unpack17_of_packed (by omega : a0 < 256 ^ 17) (by omega : a1 < 256 ^ 17) (by omega : a2 < 256 ^ 17)
      rw [← heq6E] at h; exact h.symm.trans heq6U
    have hp1A : (⟨Int.ofNat b0 % P, Int.ofNat b1 % P, Int.ofNat b2 % P⟩ : EF3) = pE.1 := by
      have h := unpack17_of_packed (Nat.lt_trans hb0 hPlt) (Nat.lt_trans hb1 hPlt) (Nat.lt_trans hb2 hPlt)
      rw [← hp1E] at h; exact h.symm.trans (unpack17_pack17 pE.1 hpEC.1)
    have hp2A : (⟨Int.ofNat d0 % P, Int.ofNat d1 % P, Int.ofNat d2 % P⟩ : EF3) = pE.2 := by
      have h := unpack17_of_packed (Nat.lt_trans hd0 hPlt) (Nat.lt_trans hd1 hPlt) (Nat.lt_trans hd2 hPlt)
      rw [← hp2E] at h; exact h.symm.trans (unpack17_pack17 pE.2 hpEC.2)
    refine ⟨lo1 + lo2, hi1 + hi2, q0', q1', q2', hlo12, hhi12, by dsimp [q0']; omega, by dsimp [q1']; omega, by dsimp [q2']; omega,
            hfit85,
            by rw [hfold12]; exact mv3_fitsNum_packedBound (M := 120 * PNat ^ 2) h120lt ⟨q0', q1', q2', by dsimp [q0']; omega, by dsimp [q1']; omega, by dsimp [q2']; omega, rfl⟩,
            by rw [heq6E, hp1E, hp2E, Int.mul_add, hprod1, hprod2]
               change Int.ofNat _ = _; apply congrArg Int.ofNat; simp only [Nat.mul_add]; omega,
            hfold12, ?_⟩
    rw [mv3_ef3_mul_add (ef3EqBit r6 y6) pE.1 pE.2, ← heq6A, ← hp1A, ← hp2A]
    unfold EF3.add fAdd; simp only [EF3.mk.injEq]
    rw [← hc01, ← hc11, ← hc21, ← hc02, ← hc12, ← hc22]
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [q0', q1', q2', s0A, s1A, s2A, s3A, s4A, s0B, s1B, s2B, s3B, s4B]
      simp only [Int.ofNat_eq_coe, Int.natCast_add]
      rw [Int.add_emod])
  obtain ⟨lo, hi, q0, q1, q2, hlo, hhi, hq0, hq1, hq2, hFprod, hFfold, hProdE, hFoldE, hResE⟩ := hFinalMul
  have hTake6 : ∀ (bs : ByteArray), (decodeEF3List bs 7).take 6 = decodeEF3List bs 6 := fun bs => by
    simp [decodeEF3List]
  have hGet6 : ∀ (bs : ByteArray), ef3Get (decodeEF3List bs 7) 6 = decodeEF3_24 (bs.extract 144 168) := fun bs => by
    simp [ef3Get, decodeEF3List]
  have hSpecEq : evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7) =
      EF3.mul (ef3EqBit r6 y6) (EF3.add pE.1 pE.2) := by
    unfold evalMinivmShiftTSpec
    rw [hTake6 rBuf, hTake6 yBuf, hGet6 rBuf, hGet6 yBuf]
  -- Tail (`ips 65..79`)
  have hTail : RunsTo 126
      { ops := mv3FnOps_82, ip := 65, codeSep := cs,
        stack := encodeScriptNum (pack17 pE.2) :: encodeScriptNum (pack17 pE.1) :: y6B :: r6B :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none }
      { ops := mv3FnOps_82, ip := mv3FnOps_82.size, codeSep := cs,
        stack := encodeScriptNum (evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7)).c2 ::
                 encodeScriptNum (evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7)).c1 ::
                 encodeScriptNum (evalMinivmShiftTSpec (decodeEF3List rBuf 7) (decodeEF3List yBuf 7)).c0 :: rest,
        altStack := altOut, controlStack := ctrl, fnTable := fnOut,
        tx := tx, inputIndex := idx, cfg := cfg, error := none } := by
    apply rt_cast_cost (c1 := 1 + (1 + (1 + (1 + 17 + (1 + (1 + (1 + 17 + (1 + (1 + 48 + (1 + (1 + (1 + (1 + 10 + (1 + (1 + 19 + (0)))))))))))))))) (by decide)
    apply rt_add hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h1P (pack17_packedBound pE.1 hpEC.1))
      (mv3_fitsNum_packedBound h1P (pack17_packedBound pE.2 hpEC.2))
      (mv3_fitsNum_packedBound h2P hSumC)
    apply rt_toAlt hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact (by decide) rfl hlk67 decode_mv3FnBody_67
      ⟨hcfg, rfl, rfl, rfl, y6B, r6B :: rest, hy6Sz, rfl, rfl⟩
    apply rt_swap hact (by decide) rfl
    apply rt_push (.direct 1) (ByteArray.mk #[0x13]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn67_PK24_TO_17 hact (by decide) rfl hlk67 decode_mv3FnBody_67
      ⟨hcfg, rfl, rfl, rfl, r6B, encodeScriptNum (pack17 y6) :: rest, hr6Sz, rfl, rfl⟩
    apply rt_push (.direct 1) (ByteArray.mk #[0x1a]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn71_EQ_STEP_PK hact (by decide) rfl hlk71 decode_mv3FnBody_71
      ⟨hcfg, htbl, rfl, rfl, rfl, y6, r6, rest, hy6C, hr6C, rfl,
       by have h : eqStepPkVal y6 r6 = eqStepPkVal r6 y6 := by
            unfold eqStepPkVal; rw [mv3_ef3_mul_comm y6 r6]; omega
          rw [h]⟩
    apply rt_fromAlt hact (by decide) rfl
    apply rt_mul hcfg hact (by decide) rfl
      (mv3_fitsNum_packedBound h4P heq6Bd) (mv3_fitsNum_packedBound h2P hSumC)
      (by rw [hProdE]; exact hFprod)
    rw [hProdE]
    apply rt_push (.direct 1) (ByteArray.mk #[0x22]) hcfg hact (by decide) rfl (by decide) (by decide)
    apply rt_invoke cert_mv3_fn70_FOLD17 hact (by decide) rfl hlk70 decode_mv3FnBody_70
      ⟨hcfg, rfl, rfl, rfl, lo, hi, rest, hlo, hhi, hFfold, rfl, rfl⟩
    rw [hFoldE]
    apply rt_smallInt 7 hact (by decide) rfl
    rw [hSpecEq]
    apply rt_invoke cert_mv3_fn58_UNPK_SK hact (by decide) rfl hlk58 decode_mv3FnBody_58
      ⟨hcfg, rfl, rfl, rfl, q0, q1, q2, rest, hq0, hq1, hq2, rfl,
       by rw [show Int.ofNat q2 % P = (EF3.mul (ef3EqBit r6 y6) (EF3.add pE.1 pE.2)).c2 from congrArg EF3.c2 hResE,
              show Int.ofNat q1 % P = (EF3.mul (ef3EqBit r6 y6) (EF3.add pE.1 pE.2)).c1 from congrArg EF3.c1 hResE,
              show Int.ofNat q0 % P = (EF3.mul (ef3EqBit r6 y6) (EF3.add pE.1 pE.2)).c0 from congrArg EF3.c0 hResE]⟩
    exact runsTo_refl _
  exact rt_cast_cost (by decide) (runsTo_trans (runsTo_trans hInit hMid) hTail)

end CashVM.MiniVmV3Cert
